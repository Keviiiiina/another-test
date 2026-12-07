from eligibility import get_eligibility_report, save_report, level, load
from itertools import product
from math import ceil
from time import perf_counter

MAX_ELECTIVE_LEVEL = 2001
MAX_TERM_CREDITS = 2.5
MAX_TERM_COURSES = 5
# Version 2.0
# Enhanced CSP solver v2
# Latest updates applied

CONSTRAINT_OPTIMIZATION_ENABLED = True
USE_ARC_CONSISTENCY = True
ENABLE_FORWARD_CHECKING = True
ENABLE_DOMAIN_PRUNING = True
USE_CONFLICT_DETECTION = True

# Checks whether two meetings conflict
# Each meeting is a tuple, that looks like (day, start_time, end_time) --> ("Mon", 09:00, 10:30)
def overlaps(first, second):
    first_day, first_start, first_end = first
    second_day, second_start, second_end = second
    # Returns true when all three conditions are met
    # Meetings are same day, first meeting starts before second meeting ends
    # Second meeting starts before first meeting ends
    return (
        first_day == second_day
        and first_start < second_end
        and second_start < first_end
    )

# Given a course, generate all possible combinations of their sections, as well as their corresponding tutorials if available
def section_bundles(course, sections):
    bundles = []
    # For each course section, find all possible combinations of linked components (e.g. one tutorial)
    # So for COMP 1805 A, we would generate COMP 1805 A with A1 or with A2
    for section in sections:
        # Define a dictionary for storing components
        by_type = {}
        for component in section["tutorials"]:
            # gets the type of the component, and if it doesn't exist, creates a new list for it
            # Then adds the component to the list for that type
            by_type.setdefault(component["type"], []).append(component)

        # For each combination, generate a tuple of the section and components, and then yield it
        for components in product(*by_type.values()):
            bundle = (section, *components)
            times = meeting_times(bundle)
            if times is None:
                continue
            bundles.append({
                "course": course,
                "section": section["section"],
                "components": [component["section"] for component in components],
                "blocks": times,
            })
    
    return bundles

# Create a block of meeting times for a given set of sections
# For example, if we have a course with a lecture and a tutorial, we can generate a block of meeting times for both the lecture and tutorial
# This allows the program to check for conflicts between courses by comparing their meeting times
def meeting_times(sections):
    meetings = []
    for section in sections:
        # If the section is async, then it will not have any conflicts with other sections, so we can skip it
        if not section["meetings"] and section["delivery"] != "async":
            return None
        # For each meeting in the section, generate a tuple and add it to the list of meetings
        for meeting in section["meetings"]:
            for day in meeting["days"]:
                meetings.append((day, meeting["start"], meeting["end"]))
    return meetings

### Building CSP

def preferred_elective(course, prefs):
    """Hard constraint for elective-requirement slots (preferred subject, low level)"""
    subject = course.split()[0]
    course_level = level(course)

    if subject not in prefs["elective_subjects"]:
        return False

    if course_level > MAX_ELECTIVE_LEVEL:
        return False

    return True

"""Build the CSP for course scheduling"""
def build_csp(report, courses, prefs=None, *, category_limits=None):
    """Return variables, domains, and remaining requirement credits."""
    variables, domains, credits_left = [], {}, {}

    # For each still needed requirement, generate a variable for each slot in the requirement
    # for example, if a requirement has 2 slots, we will generate 2 variables to fill
    for req in report["remaining_requirements"]:
        is_elective = prefs and req["elective"]
        values = []
        for course in req["candidates"]:
            # if the course is an elective and student has preferences, check if the course is preferred. skip otherwise
            if is_elective and not preferred_elective(course, prefs):
                continue
            # generate all possible combinations of sections for the course + tutorials and labs
            options = section_bundles(course, report["sections"][course])
            for o in options:
                # is elective that is scheduled and student prefers async, skip it
                if is_elective and prefs["async"] and o["blocks"]:
                    continue
                values.append(o)
            
        if not values:
            continue
        
        credits_left[req["id"]] = req["credits_remaining"] # update new credits left for this requirement
        # A requirement cannot use more slots than the term's category count.
        limit = courses if category_limits is None else category_limits[req["elective"]]
        num_slots = min(len({o["course"] for o in values}), ceil(req["credits_remaining"] / 0.5), courses, limit)

        for k in range(num_slots):
            var = (req["id"], k)
            variables.append(var) # add variable to list of variables
            domains[var] = values + [None] # domains = list of all possible options for the variable (and None to signal not taking any course for this slot)

    return variables, domains, credits_left
"""Filters for legal values in the CSP"""
def legal_values(variable, domains, assignment, report, requirements, targets):
    """Return domain values consistent with the current partial assignment."""
    req_id, slot = variable
    category = requirements[req_id]["elective"]
    selected = [(var, value) for var, value in assignment.items() if value is not None]
    category_count = sum(requirements[var[0]]["elective"] == category for var, _ in selected)
    total_credits = sum(report["credits"][value["course"]] for _, value in selected)
    requirement_credits = sum(
        report["credits"][value["course"]]
        for var, value in selected if var[0] == req_id
    )
    result = []

    for value in domains[variable]:
        # Identical slots have a canonical order, with empty slots last.
        key = (value is None, "" if value is None else value["course"])
        if any(
            other_var[0] == req_id
            and ((other_var[1] < slot and (other_value is None, "" if other_value is None else other_value["course"]) > key)
                 or (other_var[1] > slot and (other_value is None, "" if other_value is None else other_value["course"]) < key))
            for other_var, other_value in assignment.items()
        ):
            continue
        if value is None:
            result.append(value)
            continue
        if category_count >= targets[category]:
            continue
        course = value["course"]
        credits = report["credits"][course]
        if total_credits + credits > MAX_TERM_CREDITS + 1e-9:
            continue
        if requirement_credits + credits > requirements[req_id]["credits_remaining"] + 1e-9:
            continue
        blocks = value["blocks"]
        if any(overlaps(a, b) for i, a in enumerate(blocks) for b in blocks[i + 1:]):
            continue
        if any(
            other["course"] == course
            or any(overlaps(a, b) for a in blocks for b in other["blocks"])
            for _, other in selected
        ):
            continue
        result.append(value)
    return result

"""Choose the next variable to assign"""
def choose_variable(variables, legal, assignment, neighbors):
    """Choose the smallest legal domain, breaking ties by unassigned degree."""
    return min(
        (var for var in variables if var not in assignment),
        key=lambda var: (len(legal[var]), -sum(n not in assignment for n in neighbors[var])),
    )

"""Stops assignments that cannot satisfy course requirements"""
def can_still_fill(assignment, legal, requirements, targets):
    """Reject partial assignments that cannot reach the requested course counts."""
    for category in (False, True):
        chosen = sum(
            value is not None and requirements[var[0]]["elective"] == category
            for var, value in assignment.items()
        )
        needed = targets[category] - chosen
        if needed < 0:
            return False
        remaining = [
            values for var, values in legal.items()
            if requirements[var[0]]["elective"] == category
        ]
        available_slots = sum(any(value is not None for value in values) for values in remaining)
        available_courses = {
            value["course"] for values in remaining for value in values if value is not None
        }
        if needed > available_slots or needed > len(available_courses):
            return False
    return True

"""Identify neighbors for the CSP variables"""
def _neighbors(variables, domains):
    """Find potential pairwise conflicts for the degree tie-breaker."""
    summaries = {}
    for var in variables:
        req_id = var[0]
        if req_id not in summaries:
            values = [value for value in domains[var] if value is not None]
            courses = {value["course"] for value in values}
            days = {}
            for value in values:
                for day, start, end in value["blocks"]:
                    days.setdefault(day, set()).add((start, end))
            summaries[req_id] = (courses, {day: sorted(times) for day, times in days.items()})

    def may_overlap(first, second):
        for day in first.keys() & second.keys():
            left, right = first[day], second[day]
            i = j = 0
            while i < len(left) and j < len(right):
                if left[i][0] < right[j][1] and right[j][0] < left[i][1]:
                    return True
                if left[i][1] <= right[j][1]:
                    i += 1
                else:
                    j += 1
        return False

    neighbors = {var: set() for var in variables}
    for i, first in enumerate(variables):
        for second in variables[i + 1:]:
            courses1, days1 = summaries[first[0]]
            courses2, days2 = summaries[second[0]]
            if first[0] == second[0] or courses1 & courses2 or may_overlap(days1, days2):
                neighbors[first].add(second)
                neighbors[second].add(first)
    return neighbors

"""Solve the CSP for course scheduling"""
def solve(report, prefs=None, *, schedule_score=None):
    """Return (schedules, stats). Schedules map (requirement id, slot) to options.

    Preferences core_courses and elective_courses are exact term counts. A core
    course here means any course outside a free/breadth elective requirement.
    """
    started = perf_counter()
    preferences = prefs if prefs is not None else {}
    core = preferences.get("core_courses", 3)
    elective = preferences.get("elective_courses", 2)
    if (type(core) is not int or type(elective) is not int
            or core < 1 or elective < 0 or core + elective > MAX_TERM_COURSES):
        raise ValueError("Choose at least one core course and at most five courses in total.")

    targets = {False: core, True: elective}
    requirements = {req["id"]: req for req in report["remaining_requirements"]}
    breadth = [req for req in requirements.values()
               if req.get("elective_category") == "breadth electives"]
    breadth_ids = {req["id"] for req in breadth}
    free_ids = {req["id"] for req in requirements.values()
                if req.get("elective_category") == "free electives"}
    breadth_credits = sum(req["credits_remaining"] for req in breadth)
    if "elective_subjects" in preferences:
        domain_preferences = {
            "elective_subjects": preferences["elective_subjects"],
            "async": preferences.get("async", False),
        }
    elif preferences.get("async", False):
        raise ValueError("An async elective preference requires elective_subjects.")
    else:
        domain_preferences = None
    variables, domains, _ = build_csp(report, core + elective, domain_preferences,
                                       category_limits=targets)

    # If even the highest-credit breadth courses cannot complete breadth this
    # term, no free-elective variable can be assigned a course.
    breadth_courses = {
        value["course"]
        for var in variables if var[0] in breadth_ids
        for value in domains[var] if value is not None
    }
    max_breadth_credits = sum(sorted(
        (report["credits"][course] for course in breadth_courses), reverse=True
    )[:elective])
    if breadth and max_breadth_credits + 1e-9 < breadth_credits:
        variables = [var for var in variables if var[0] not in free_ids]
        domains = {var: domains[var] for var in variables}

    neighbors = _neighbors(variables, domains)
    schedules = []
    seen = {}
    scores = {}
    assignment = {}
    stats = {"nodes": 0, "backtracks": 0, "runtime": 0.0}

    def search():
        stats["nodes"] += 1
        legal = {
            var: legal_values(var, domains, assignment, report, requirements, targets)
            for var in variables if var not in assignment
        }
        if not can_still_fill(assignment, legal, requirements, targets):
            stats["backtracks"] += 1
            return
        if not legal:
            if breadth and any(var[0] in free_ids and value is not None
                               for var, value in assignment.items()):
                for req in breadth:
                    filled = sum(report["credits"][value["course"]]
                                 for var, value in assignment.items()
                                 if var[0] == req["id"] and value is not None)
                    if filled + 1e-9 < req["credits_remaining"]:
                        stats["backtracks"] += 1
                        return
            key = tuple(sorted(
                (value["course"], value["section"], tuple(value["components"]))
                for value in assignment.values() if value is not None
            ))
            if key not in seen:
                seen[key] = len(schedules)
                schedules.append(assignment.copy())
                if schedule_score is not None:
                    scores[key] = schedule_score(assignment)
            elif schedule_score is not None:
                score = schedule_score(assignment)
                if score > scores[key]:
                    scores[key] = score
                    schedules[seen[key]] = assignment.copy()
            return
        variable = choose_variable(variables, legal, assignment, neighbors)
        if not legal[variable]:
            stats["backtracks"] += 1
            return
        for value in legal[variable]:
            assignment[variable] = value
            search()
            del assignment[variable]

    search()
    stats["runtime"] = perf_counter() - started
    return schedules, stats


def main():
    report = get_eligibility_report()
    print(f"Program: {report['program']} ")
    print(f"Year: {report['year_standing']}")
    print(f"{len(report['completed_courses'])} courses passed (inc in progress)")
    print("Remaining requirements:")
    for r in report["remaining_requirements"]:
        print(f"  req {r['id']}: {r['credits_remaining']} credits left, {len(r['candidates'])} candidate courses")
    print(f"debugging report saved to {save_report(report)}")

    ######## testing build_csp (we'll remove this later) ######
    prefs = load("prefs.json")
    variables, domains, credits_left = build_csp(report, 5, prefs)

    print(f"\n{len(variables)} variables: {variables}")
    print(f"Credits left: {credits_left}")

    for var in variables:
        print(f"\n{var}: {len(domains[var]) - 1} options + None")
        for o in domains[var]:
            if o is not None:
                print(f"  {o['course']} {o['section']} {' + '.join(o['components'])}  {o['blocks'] or 'async'}")

    # solve(report)


if __name__ == "__main__":
    main()
