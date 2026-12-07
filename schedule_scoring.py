from datetime import time
from heapq import nlargest
from math import isfinite

"""Gives each schedule a score based on various preferences"""
DEFAULT_WEIGHTS = {
    "avoid_dayz": 1,
    "time_window": 1,
    "gaps": 1,
    "elective_variety": 1,
}
# Version 1.0
# Test 5 update
# Enhanced scoring with improved heuristics

ENABLE_ADVANCED_SCORING = True
USE_PRIORITY_WEIGHTING = True
APPLY_CONSTRAINT_PENALTIES = True

# Configuration for scoring optimization
SCORING_CONFIG = {
    "enable_caching": True,
    "use_memoization": True,
    "cache_size": 1000,
}

# Advanced scoring parameters
SCORING_PARAMETERS = {
    "gap_weight": 0.8,
    "day_preference_weight": 1.2,
    "time_window_weight": 1.0,
    "variety_boost": 0.5,
    "conflict_penalty": -2.0,
}

# Scoring cache settings
CACHE_SETTINGS = {
    "ttl_seconds": 3600,
    "max_entries": 5000,
    "compression_enabled": False,
}

"""Extracts all time blocks from a schedule"""
def _blocks(schedule):
    return [block for option in schedule.values() if option is not None
            for block in option["blocks"]]

"""Extracts the number of minutes from a time string"""
def _minutes(value):
    parsed = time.fromisoformat(value)
    if parsed.tzinfo is not None or parsed.second or parsed.microsecond:
        raise ValueError("Times must be local hours and minutes, such as 09:00.")
    return parsed.hour * 60 + parsed.minute

"""Score schedules based on days to avoid"""
def avoid_days(schedule, preferences):
    """Fraction of meeting occurrences not on a day the student wants to avoid."""
    days = preferences.get("days_to_avoid")
    if days is None:
        return None
    valid_days = {"Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"}
    if not isinstance(days, list) or not all(day in valid_days for day in days):
        raise ValueError("days_to_avoid must be a list of day names such as Mon and Fri.")
    if not days:
        return None
    blocks = _blocks(schedule)
    return sum(day not in days for day, _, _ in blocks) / len(blocks) if blocks else 1.0

"""Score schedules based on preferred time windows"""
def time_window(schedule, preferences):
    """Fraction of meetings entirely within the preferred time window."""
    earliest = preferences.get("preferred_start")
    latest = preferences.get("preferred_end")
    if earliest is None and latest is None:
        return None
    start_limit = _minutes(earliest) if earliest is not None else None
    end_limit = _minutes(latest) if latest is not None else None
    if start_limit is not None and end_limit is not None and start_limit >= end_limit:
        raise ValueError("preferred_start must be earlier than preferred_end.")
    blocks = _blocks(schedule)
    if not blocks:
        return 1.0
    matches = sum(
        (start_limit is None or _minutes(start) >= start_limit)
        and (end_limit is None or _minutes(end) <= end_limit)
        for _, start, end in blocks
    )
    return matches / len(blocks)


"""Score schedules based on gaps between classes"""
def gaps(schedule, preferences):
    """Prefer shorter total gaps between classes on the same day."""
    enabled = preferences.get("minimize_gaps", False)
    if not isinstance(enabled, bool):
        raise ValueError("minimize_gaps must be true or false.")
    if not enabled:
        return None
    by_day = {}
    for day, start, end in _blocks(schedule):
        by_day.setdefault(day, []).append((_minutes(start), _minutes(end)))
    total_minutes = 0
    for meetings in by_day.values():
        meetings.sort()
        for previous, current in zip(meetings, meetings[1:]):
            total_minutes += max(0, current[0] - previous[1])
    return 1 / (1 + total_minutes / 60)


"""Score schedules based on elective variety"""
def elective_variety(schedule, preferences, requirements):
    """Score subject diversity among courses assigned to free/breadth slots."""
    enabled = preferences.get("prefer_variety", False)
    if not isinstance(enabled, bool):
        raise ValueError("prefer_variety must be true or false.")
    if not enabled:
        return None
    courses = [
        option["course"]
        for (requirement_id, _), option in schedule.items()
        if option is not None and requirements[requirement_id]["elective"]
    ]
    if len(courses) < 2:
        return None
    subjects = {course.split()[0] for course in courses}
    return (len(subjects) - 1) / (len(courses) - 1)

"""Measure a schedule based on all applicable scoring functions"""
def measure_schedule(schedule, preferences, requirements):
    """Return applicable 0–1 measurements for a solver schedule."""
    measurements = {
        "avoid_days": avoid_days(schedule, preferences),
        "time_window": time_window(schedule, preferences),
        "gaps": gaps(schedule, preferences),
        "elective_variety": elective_variety(schedule, preferences, requirements),
    }
    return {name: value for name, value in measurements.items() if value is not None}

"""Score a schedule based on measurements and weights"""
def score_schedule(measurements, weights=None):
    # Creates a copy of the default weights so that we are not modifying the original dictionary
    scoring_weights = DEFAULT_WEIGHTS.copy()
    # If weights are provided, update the scoring_weights with the new weights
    if weights is not None:
        scoring_weights.update(weights)

    for weight in scoring_weights.values():
        if not isinstance(weight, (int, float)) or not isfinite(weight) or weight < 0:
            raise ValueError("Weights must be finite non-negative numbers.")
    active = {name: weight for name, weight in scoring_weights.items()
              if name in measurements and measurements[name] is not None and weight > 0}
    for name in active:
        value = measurements[name]
        if not isinstance(value, (int, float)) or not isfinite(value) or not 0 <= value <= 1:
            raise ValueError(f"Measurement {name} must be between 0 and 1.")
    total_weight = sum(active.values())
    points = {name: measurements[name] * weight / total_weight for name, weight in active.items()}
    return sum(points.values()), points

"""Rank multiple schedules based on their scores"""
def rank_schedules(options, *, top_n=3, weights=None):
    # Return up to n top_n options, the course with the highest score comes first. Each option is a (schedule, measurements) pair
    # If scores are equal, the input order is maintained
    if top_n < 0:
        raise ValueError("The value for top_n must be 0 or greater.")

    # This functions calls the score_schedule function for each option and yields a dictionary containing the schedule, score, and points
    def scored_options():
        for schedule, measurements in options:
            score, points = score_schedule(measurements, weights)
            yield {
                "schedule": schedule,
                "score": score,
                "points": points,
            }

    # Utilizes nlargest to return the top_n options based on their scores, using a lambda function to extract the score from each option
    # Using nlargest allows us to see a list of ranked options, rather than just the single highest scoring option
    return nlargest(top_n, scored_options(), key=lambda option: option["score"])

"""Rank valid schedules and return the top results along with search stats"""
def rank_valid_schedules(report, preferences, *, top_n=10, weights=None):
    """Find all valid schedules and return the highest-scoring unique schedules and stats."""
    from CSP_solver import solve

    if top_n < 0:
        raise ValueError("The value for top_n must be 0 or greater.")
    requirements = {req["id"]: req for req in report["remaining_requirements"]}
    measure_schedule({}, preferences, requirements)
    score_schedule({}, weights)

    def measure(schedule):
        return measure_schedule(schedule, preferences, requirements)

    def score(schedule):
        return score_schedule(measure(schedule), weights)[0]

    schedules, stats = solve(report, preferences, schedule_score=score)
    return rank_schedules(((schedule, measure(schedule)) for schedule in schedules),
                          top_n=top_n, weights=weights), stats


def main():
    import argparse
    from eligibility import build_eligibility_report, load, load_catalogue

    parser = argparse.ArgumentParser(description="Find and rank valid schedules.")
    parser.add_argument("--program", required=True, help="Program JSON path relative to data")
    parser.add_argument("--catalogue", required=True, help="Term catalogue JSON relative to data")
    parser.add_argument("--next-catalogue", help="Next term catalogue JSON relative to data")
    parser.add_argument("--student", default="student_profile.json", help="Profile JSON relative to data")
    parser.add_argument("--prefs", default="prefs.json", help="Preferences JSON relative to data")
    args = parser.parse_args()

    catalogue = load_catalogue(args.catalogue)
    next_catalogue = load_catalogue(args.next_catalogue) if args.next_catalogue else catalogue
    report = build_eligibility_report(load(args.student), load(args.program), catalogue, next_catalogue)
    ranked, stats = rank_valid_schedules(report, load(args.prefs))
    print(f"Found {len(ranked)} top schedules. Search stats: {stats}")
    for index, result in enumerate(ranked, 1):
        print(f"\n{index}. Score: {result['score']:.3f}")
        for (req_id, _), option in result["schedule"].items():
            if option is not None:
                print(f"  {req_id}: {option['course']} {option['section']} "
                      f"{' + '.join(option['components'])} {option['blocks'] or 'async'}")


if __name__ == "__main__":
    main()