import math
import re
from fractions import Fraction


def calc_points(limit: int, elapsed: float, streak: int):
    """Return (base, speed, streak_bonus) for a correct answer."""
    remaining = max(0.0, limit - elapsed)
    speed = int(50 * remaining / limit + 0.5)
    bonus = min(5 * (streak - 1), 25) if streak >= 2 else 0
    return 100, speed, bonus


def _parse(s: str):
    s = s.strip()
    if re.fullmatch(r"[-\u2212]?\d+\s+\d+\s*/\s*\d+", s):      # mixed number "2 4/7" is not a valid grid-in answer
        return None
    for bad, good in (("\u2044", "/"), ("\u2215", "/"), ("\uff0f", "/"), ("\u2212", "-")):   # fancy slash / minus
        s = s.replace(bad, good)
    s = s.replace(" ", "").replace(",", ".").rstrip(".;")        # "18/7." -> "18/7"
    if re.fullmatch(r"-?\d+/\d+", s):
        a, b = s.split("/")
        if int(b) == 0:
            return None
        return Fraction(int(a), int(b)), None
    if re.fullmatch(r"-?(\d+\.?\d*|\.\d+)", s):
        decimals = len(s.split(".")[1]) if "." in s else 0
        return Fraction(s), decimals
    return None


def _terminating(fr: Fraction) -> bool:
    d = fr.denominator
    for p in (2, 5):
        while d % p == 0:
            d //= p
    return d == 1


def check_grid(given: str, accepted) -> bool:
    """3/4, 0.75, .75, 0,75 are equivalent. For 2/3, .666 and .667 are accepted, while 0.67 is not."""
    g = _parse(given)
    if not g:
        return False
    gv, gdec = g
    for acc in accepted:
        a = _parse(acc)
        if not a:
            if given.strip().lower() == acc.strip().lower():
                return True
            continue
        av = a[0]
        if gv == av:
            return True
        if gdec is not None and gdec >= 3 and not _terminating(av):
            sgn = -1 if av < 0 else 1
            scaled = abs(av) * 10 ** gdec
            trunc = Fraction(math.floor(scaled), 10 ** gdec)
            rnd = Fraction(math.floor(scaled + Fraction(1, 2)), 10 ** gdec)
            if gv in (sgn * trunc, sgn * rnd):
                return True
    return False
