import json
import re
from pathlib import Path

DATA = Path(__file__).parent / "data"
CODE_FROM_TEXT = re.compile(r"\b([A-Z]{4}) ?(\d{4})\b")
GRADES = ["Fa", "D-", "D", "D+", "C-", "C", "C+", "B-", "B", "B+", "A-", "A", "A+"]
NOT_PASSED = {"F", "FND", "WDN", "ABS", "DEF", "NR", "UNS", "AUD"}
# Version 1.0
# Test 6 update
# Enhanced eligibility checking with improved constraint handling

ENABLE_ELIGIBILITY_CACHING = True
USE_ADVANCED_FILTERING = True
APPLY_ELIGIBILITY_CONSTRAINTS = True

# Configuration for eligibility checking
ELIGIBILITY_CONFIG = {
    "cache_enabled": True,
    "max_candidates": 500,
    "use_pruning": True,
}

# Eligibility validation rules
VALIDATION_RULES = {
    "check_prerequisites": True,
    "validate_grade_requirements": True,
    "verify_credit_limits": True,
    "enforce_level_constraints": True,
}

# Filtering parameters
FILTER_PARAMETERS = {
    "min_grade_threshold": "D-",
    "max_concurrent_courses": 6,
    "enable_load_balancing": True,
    "priority_weighting": {"core": 2.0, "elective": 1.0, "breadth": 1.5},
}
# subjects that can't count as B.C.S. breadth electives (CS, math, engineering, etc.)
NON_BREADTH = {"COMP", "CSEC", "DATA", "MATH", "STAT", "ECOR", "SYSC", "ELEC", "CIVE", "MECH", "AERO",
               "ENVE", "BIOM", "ARCH", "ARCC", "ARCN", "ARCU", "IDES", "IRM", "ITEC", "NET", "OSS", "PLT"}

### helpers

def load(name):
    return json.loads((DATA / name).read_text(encoding="utf-8"))

def structure_code(code):
    m = CODE_FROM_TEXT.search(code.upper().replace("-", " "))
    return f"{m[1]} {m[2]}" if m else code.strip().upper()

def level(code):
    """COMP 3106 -> 3000"""
    return int(code.split()[1][0]) * 1000

def grade_rank(grade):
    """ranks grades for when a prerequisite asks for a minimum grade. CR/SAT/CUR are treated as passing"""
    return GRADES.index(grade) if grade in GRADES else len(GRADES)

def credit_earned(row):
    """returns True if a transcript row is a passed attempt"""
    return not row.get("set_aside") and row["grade"] not in NOT_PASSED

### Analyze student transcript

def transcript_rows(student):
    """all transcript rows. In-progress courses are treated as completed (assumed passed) for simplicity"""
    return student["completed_courses"] + student["in_progress_courses"]

def passed_courses(student):
    """collect best grades for each course code"""
    best = {}
    for record in filter(credit_earned, transcript_rows(student)):
        code = structure_code(record["code"])
        # if new course, add it. If the course was retaken, replace it if the new grade is better
        if code not in best or grade_rank(record["grade"]) > grade_rank(best[code]):
            best[code] = record["grade"]
    return best

def year_standing(student):
    """Find student's year standing based on completed credits."""
    credits = sum(record["credits"] for record in transcript_rows(student) if credit_earned(record))

    if credits < 4:
        return 1
    elif credits < 9:
        return 2
    elif credits < 14:
        return 3
    else:
        return 4


def find_program(student):
    """Finds the program JSON file that matches the student's program"""
    stream = (student["program"].get("stream") or "").lower() # get stream name or "" if no stream
    honours = "honours" in student["program"]["degree"].lower()
    for f in (DATA / "programs").glob("*.json"):
        if f.name == "categories.json":
            continue
        program = json.loads(f.read_text(encoding="utf-8"))
        name = program["name"].lower()
        if name.startswith("computer science"):
            if ("honours" in name) == honours:
                if not stream and "stream" in name:
                    continue
                if stream and stream not in name:
                    continue
                return program

    raise ValueError(f"No program matches {student['program']}")


### prerequisites ###

def grade_ok(actual_grade, needed):
    """helper that checks if student grade meets the minimum grade prereq"""
    return needed is None or grade_rank(actual_grade) >= GRADES.index(needed)


def prereq_met(prereq, passed, year):
    """Returns True if the student meets the prerequisite tree"""
    # None: no prerequisites. str: unparsed (non-COMP) prereq text, assumed met
    if prereq is None or isinstance(prereq, str):
        return True
    if "course" in prereq:
        c = structure_code(prereq["course"])
        return c in passed and grade_ok(passed[c], prereq.get("min_grade"))
    if "other" in prereq:
        t = prereq["other"].lower()
        if "fourth-year standing" in t:
            return year >= 4
        return "grade 12" in t  # anything else is usually special permission / CGPA / internship
    if "and" in prereq:
        return all(prereq_met(req, passed, year) for req in prereq["and"])
    if "or" in prereq:
        return any(prereq_met(req, passed, year) for req in prereq["or"])
    # e.g. "Any two of COMP 2108, COMP 3004, COMP 3005, ..."
    if "n_of" in prereq:
        return sum(prereq_met(req, passed, year) for req in prereq["items"]) >= prereq["n_of"]
    raise ValueError(f"Unknown prereq {prereq}")


def codes_in(prereq):
    """Finds every course code mentioned in a prereq"""
    return {f"{a} {b}" for a, b in CODE_FROM_TEXT.findall(json.dumps(prereq))}


def reverse_prereq_map(catalogue):
    """returns {course: [taking this course unlocks these courses]}.
    this is useful because we want to prioritize courses that unlock future courses"""
    rev = {}
    for code, c in catalogue.items():
        if isinstance(c["prerequisites"], dict):
            for p in codes_in(c["prerequisites"]):
                rev.setdefault(p, []).append(code)
    return rev


### requirements - what has the student done and what does the student still need to graduate? ###

PROHIBITED_SUBJECTS = {"BIT", "IMD", "IRM", "MPAD", "NET", "OSS", "PLT", "ITEC"}
PROHIBITED_COURSES = {"BUSI 1401", "BUSI 2401", "BUSI 2402", "BUSI 3400", "CGSC 1005", "COMP 1001",
                      "ECON 1401", "MATH 1401", "ECON 1402", "MATH 1402", "MATH 1009", "MATH 1119"}
def is_prohibited(code):
    """Return True if B.C.S. students get no credit for this course."""
    if code in PROHIBITED_COURSES:
        return True
    if level(code) == 0:
        return True
    subject = code.split()[0]
    if subject in PROHIBITED_SUBJECTS:
        return True
    
    return False


def course_counts_toward(rule, course_code):
    """Return True if the course counts toward this rule (one entry of a requirement's "options" list)."""
    subject = course_code.split()[0]
    if "all" in rule:
        return any(course_counts_toward(sub_rule, course_code) for sub_rule in rule["all"])
    if "course" in rule:
        return structure_code(rule["course"]) == course_code
    if "subject" in rule:
        lvl, target = level(course_code), rule["level"]
        return subject == rule["subject"] and (lvl >= target if rule["or_above"] else lvl == target)
    if "category" in rule:
        if is_prohibited(course_code):
            return False
        cat = rule["category"].lower()
        if cat == "free electives":
            return True
        if cat == "breadth electives":
            return subject not in NON_BREADTH
        return False
    return False


def course_credits(code, catalogue, student_rows):
    """Calculates how many credits a course is worth."""
    # check the course catalogue
    if code in catalogue:
        return catalogue[code]["credits"]
    # If not found, look through the student's transcript
    for row in student_rows:
        if structure_code(row["code"]) == code:
            return row["credits"]
    return 0.5


def is_specific_course(req):
    """Returns True if every option in the requirement lists a specific course."""
    for option in req["options"]:
        if "course" not in option:
            return False
    return True


def specificity(req):
    if is_specific_course(req):
        return 0
    for option in req["options"]:
        # usuallt asking for free or breadth electives which we want to fill last
        if "category" in option:
            return 2
    return 1


def allocate(program, passed, catalogue, student_rows):
    """Returns remaining credits per requirement and which requirement each course filled"""
    remaining = {}
    for r in program["requirements"]:
        remaining[r["id"]] = r["credits"]
    used = {}
    # ordering the most specific requiremnt first so a mandatory course isn't used up on a 4000-level or free elective slot
    requirements_ordered = sorted(program["requirements"], key=specificity)
    for code in sorted(passed):
        for req in requirements_ordered:
            if remaining[req["id"]] > 0 and any(course_counts_toward(rule, code) for rule in req["options"]):
                remaining[req["id"]] = round(remaining[req["id"]] - course_credits(code, catalogue, student_rows), 2)
                used[code] = req["id"]
                break
    # build new dict where for each requirement, if remaining credits is negative, set it to 0
    remaining_credits = {req_id: max(credits, 0) for req_id, credits in remaining.items()}
    return remaining_credits, used

### eligibility report - what courses can the student take next term? ###

def find_eligible_courses(catalogue, passed, year):
    status = {"eligible": [], "more_possible_electives": []}
    for code, course in catalogue.items():
        if level(code) >= 5000 or code in passed:
            continue  # this is grad course, or already taken
        prereq = course["prerequisites"]
        if not prereq_met(prereq, passed, year) or (codes_in(course["precludes"] or "") & passed.keys()):
            continue  # missing prereqs or precluded
        if isinstance(prereq, str):
            status["more_possible_electives"].append(code)
        else:
            status["eligible"].append(code)
    return status


def courses_for_requirements(program, remaining, candidates):
    """Find eligible courses for each unfinished program requirement.
    These courses are the domains that the CSP solver uses to fill each requirement (variable).
    Specific required courses are excluded from other requirements."""
    open_requirements = []
    for req in program["requirements"]:
        # If there are still ramining credits for this requirement, add it to the list of open requirements
        if remaining[req["id"]] > 0:
            open_requirements.append(req)

    required_courses = set()

    # if a requirement lists specific courses, they are "required" and can't be used to fill other requirements
    for req in open_requirements:
        if is_specific_course(req):
            for option in req["options"]:
                # add the specific course to the set of required courses
                required_courses.add(structure_code(option["course"]))

    result = []

    for req in open_requirements:
        allowed = candidates
        if not is_specific_course(req):
            # exclude required courses from the list of allowed candidates (already used to fill other requirements)
            # allowed = not core courses that the student is eligible to take
            allowed = [c for c in candidates if c not in required_courses]

        matches = []
        for course in allowed:
            for rule in req["options"]:
                if course_counts_toward(rule, course):
                    matches.append(course)
                    break

        result.append({
            "id": req["id"],
            "text": req["text"],
            "credits_remaining": remaining[req["id"]],
            "elective": specificity(req) == 2,  # free/breadth elective pool
            "elective_category": next(
                (rule["category"].lower() for rule in req["options"] if "category" in rule),
                None,
            ),
            "candidates": sorted(matches)
        })

    return result

### build the eligibility report for CSP ###

def build_eligibility_report(student, program, catalogue, next_catalogue):
    passed = passed_courses(student)
    year = year_standing(student)

    remaining, allocation = allocate(program, passed, catalogue, transcript_rows(student))
    status = find_eligible_courses(catalogue, passed, year)
    candidates = status["eligible"] + status["more_possible_electives"]
    requirements = courses_for_requirements(program, remaining, candidates)
    needed = sorted({c for req in requirements for c in req["candidates"]})

    sections = {}
    for c in needed:
        sections[c] = catalogue[c]["sections"]

    return {
        "program": program["name"],
        "year_standing": year,
        "completed_courses": passed,  # includes in-progress courses
        "allocation": allocation,  # passed course -> requirement id it filled
        "remaining_requirements": requirements,
        **status,  # eligible, more_possible_electives
        "sections": sections,  # meeting times the CSP schedules
        "credits": {c: catalogue[c]["credits"] for c in needed},
        # both terms, so courses only offered next term still count (still the CSP only schedules from `catalogue` which is the current term)
        "unlocks": reverse_prereq_map({**next_catalogue, **catalogue}), # course -> [courses that get unlocked by taking this course this semester AND next semester]
    }


def load_catalogue(name):
    return {structure_code(c["code"]): c for c in load(name)["courses"]}


def get_eligibility_report(student_file="gal_profile.json", catalogue_file="fall2026.json",
                           next_term_catalogue_file="winter2027.json"):
    student = load(student_file)
    return build_eligibility_report(student, find_program(student),
                                    load_catalogue(catalogue_file), load_catalogue(next_term_catalogue_file))


def save_report(report, path=None):
    """save report for debugging"""
    path = Path(path or DATA / "ravenplan_report.json")
    path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return path
