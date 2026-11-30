"""Check Mathar (37), (38), (47), (48) by placing individual rectangles.

Run with Python 3.9+ without external dependencies. The search does not use
the strip decomposition, the Lean automata, or their recurrences.
"""
from collections import Counter


def geometric_histogram(height, width, sides):
    full = (1 << (height * width)) - 1
    by_corner = [[] for _ in range(height * width)]
    for x in range(width):
        for y in range(height):
            for w, h in (sides, sides[::-1]):
                if x + w <= width and y + h <= height:
                    column = ((1 << h) - 1) << (x * height + y)
                    cells = sum(column << (i * height) for i in range(w))
                    vertices = ((x, y), (x + w, y), (x, y + h), (x + w, y + h))
                    by_corner[x * height + y].append((cells, vertices))
    histogram = Counter()
    placed = []

    def visit(occupied):
        if occupied == full:
            incidence = Counter(v for rect in placed for v in rect)
            histogram[sum(m == 4 for m in incidence.values())] += 1
            return
        free = full ^ occupied
        first = (free & -free).bit_length() - 1
        # The first free cell in column-major order must be a tile's lower left.
        for cells, vertices in by_corner[first]:
            if occupied & cells == 0:
                placed.append(vertices)
                visit(occupied | cells)
                placed.pop()

    visit(0)
    return histogram


def multiply(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i + j] += x * y
    return p


def power(p, exponent):
    result = [1]
    for _ in range(exponent):
        result = multiply(result, p)
    return result


def series_coefficients(p, q, limit):
    if q[0] != 1:
        raise ValueError('Expected denominator with constant coefficient 1')
    out = []
    for n in range(limit + 1):
        rhs = p[n] if n < len(p) else 0
        out.append(rhs - sum(q[i] * out[n-i] for i in range(1, min(n+1, len(q)))))
    return out


def main():
    limit = 26
    d4 = multiply([1, -1, 1], [1, 0, -1, -1])
    d6 = [1, 0, 0, 0, 0, -1]
    # Each case records the printed numerator, denominator and a published
    # sample from Mathar, Tables 33 and 49, for comparison with both methods.
    cases = [
        (13, 4, 3, [0]*8 + [1], power(d4, 2), 8, [1, 2, 3, 4, 5, 8, 13, 20]),
        (14, 4, 6, [0]*12 + [1, -1], power(d4, 3), 12, [1, 2, 3, 4, 5, 9, 16, 26]),
        (21, 6, 1, [0]*4 + multiply(power([1, 1], 2), power([1, -1, 1], 2)),
         power(d6, 2), 4, [1, 0, 0, 2, 0, 2, 1, 0]),
        (22, 6, 2, [0]*6 + [2, 0, 2, 2, 1, -1, 1, -2, 0, -1],
         power(d6, 3), 6, [2, 0, 2, 2, 1, 5, 1, 4]),
    ]
    histograms = {h: [geometric_histogram(h, n, sides) for n in range(limit + 1)]
                  for h, sides in [(4, (1, 4)), (6, (2, 3))]}
    for number, height, t, p, q, start, sample in cases:
        actual = [hist[t] for hist in histograms[height]]
        formula = series_coefficients(p, q, limit)
        for n, (found, predicted) in enumerate(zip(actual, formula)):
            if found != predicted:
                raise ValueError(f'Conjecture {number}, n={n}: {found} != {predicted}')
        if sample != actual[start:start + len(sample)]:
            raise ValueError(f'Published table differs for conjecture {number}')
        print(f'C{number}: exact rectangle enumeration = formula for n=0..{limit}; '
              f'published sample n={start}..{start+len(sample)-1}: {sample}')


if __name__ == '__main__':
    main()
