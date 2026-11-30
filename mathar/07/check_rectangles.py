"""Independent placement of rectangles and coefficient checks for Mathar (30)."""
from collections import Counter
from math import comb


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


def run_sum(k, n, r):
    total = int(r == 0)
    for b in range(r + 1, n // k + 1):
        a = n - k * b
        c = b - r
        total += comb(a + 1, c) * comb(b - 1, r)
    return total


def rational_coefficients(k, r, limit):
    q = [1, -1] + [0] * (k-1) + [-1]
    if r == 0:
        p = [1] + [0] * (k-1) + [1]
        return series_coefficients(p, q, limit)
    start = k * (r + 1)
    if start > limit:
        return [0] * (limit + 1)
    p = [0] * start + [(-1)**j * comb(r-1, j) for j in range(r)]
    return series_coefficients(p, power(q, r+1), limit)


def main():
    limit = 20
    published = {9: [14, 4, 1, 0, 0, 0], 12: [36, 19, 4, 1, 0, 0],
                 15: [95, 64, 25, 4, 1, 0], 18: [250, 212, 97, 31, 4, 1]}
    triples = drawings = 0
    for k in range(2, 8):
        actual = [geometric_histogram(k, n, (1, k)) for n in range(limit+1)]
        # Every internal lattice vertex is a possible test position.
        # The extra position tests one impossible count even on the empty board.
        max_t = (k-1) * (limit-1) + 1
        for t in range(max_t+1):
            r, remainder = divmod(t, k-1)
            predicted = [0]*(limit+1) if remainder else rational_coefficients(k, r, limit)
            for n in range(limit+1):
                run_count = 0 if remainder else run_sum(k, n, r)
                direct = actual[n][t]
                if direct != predicted[n] or direct != run_count:
                    raise ValueError(f'k={k}, n={n}, t={t}: rectangles {direct}, '
                                     f'rational {predicted[n]}, run sum {run_count}')
                triples += 1
        subtotal = sum(sum(histogram.values()) for histogram in actual)
        drawings += subtotal
        print(f'k={k}, n=0..{limit}, t=0..{max_t}: all agree; {subtotal} tilings.')
        if k == 3:
            for n, expected in published.items():
                observed = [actual[n][2*r] for r in range(len(expected))]
                if observed != expected:
                    raise ValueError(f'Mathar Table 17, n={n}: {observed} != {expected}')
                print(f'  Table 17, n={n}, t=0,2,...,10: {observed}')
    print(f'{triples} coefficient comparisons; {drawings} directly placed tilings.')


if __name__ == '__main__':
    main()
