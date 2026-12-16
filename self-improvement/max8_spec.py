"""The public max8-v1 contract and independent batch oracle."""

MIN_I32, MAX_I32 = -(2**31), 2**31 - 1
MAX_SAMPLES, MAX_STARTS = 8200, 1025
FIXTURE = ((6, 7, 8, 0, -1, 5, 2, 3, 4, 1, 0, 9, 8, 7, 6, 5, 4, 3, 2, 1),
           (0, 1, 3, 11, 12))
EXPECTED = (8, 8, 5, 9, 8)


def validate(xs, starts):
    if (type(xs) is not tuple or not 8 <= len(xs) <= MAX_SAMPLES
            or type(starts) is not tuple or not 1 <= len(starts) <= MAX_STARTS
            or any(type(x) is not int or not MIN_I32 <= x <= MAX_I32 for x in xs)
            or any(type(s) is not int or not 0 <= s <= len(xs) - 8 for s in starts)):
        raise ValueError("invalid max8-v1 row")


def oracle(xs, starts):
    validate(xs, starts)
    return tuple(max(xs[s:s + 8]) for s in starts)
