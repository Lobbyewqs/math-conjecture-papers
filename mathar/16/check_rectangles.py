"""Direct rectangle placement and independent expansion of the two-variable formula."""
from collections import Counter


def add(*parts):
    result = Counter()
    for part in parts:
        result.update(part)
    return {key: c for key, c in result.items() if c}


def scale(part, factor):
    return {key: c*factor for key, c in part.items()}


def times(left, right):
    result = Counter()
    for (d, j), a in left.items():
        for (e, k), b in right.items():
            result[d+e, j+k] += a*b
    return {key: c for key, c in result.items() if c}


def mon(d, j):
    return {(d, j): 1}


def rational_histograms(max_units):
    # A width degree here is one unit of x=z^4; a y degree is one actual joint.
    one, x, y = mon(0, 0), mon(1, 0), mon(0, 1)
    b = add(one, scale(mon(1, 3), -1))
    a = add(b, x)
    B = times(b, times(b, b))
    A = times(x, times(a, times(a, a)))
    h = add(one, scale(mon(1, 4), -1))
    v = add(h, mon(1, 1))
    den = add(times(h, add(B, scale(times(add(one, y), A), -1))), scale(times(mon(1, 2), A), -2))
    num = add(den, times(x, add(B, times(add(y, scale(one, -1)), A))), scale(times(A, v), 2))
    assert den[0, 0] == 1 and all(q or j == 0 for q, j in den)
    rows = []
    for q in range(max_units + 1):
        row = Counter({j: a for (d, j), a in num.items() if d == q})
        for (d, j), a in den.items():
            if 0 < d <= q:
                for t, count in rows[q-d].items():
                    row[t+j] -= a*count
        assert min(row.values(), default=0) >= 0
        rows.append(+row)
    return rows


def covers(width):
    height = 5
    if (height * width) % 4:
        return Counter()
    cells = width*height
    complete = (1 << cells) - 1
    choices = [[] for _ in range(cells)]
    points = (height+1)*(width+1)
    incidence = [0]*points
    for x in range(width):
        for y in range(height):
            lower_left = x*height+y
            for dx, dy in ((1,4), (4,1)):
                if x+dx > width or y+dy > height:
                    continue
                mask = sum(1 << (height*i+j) for i in range(x,x+dx) for j in range(y,y+dy))
                vertices = tuple((height+1)*i+j for i,j in
                                 ((x,y),(x+dx,y),(x,y+dy),(x+dx,y+dy)))
                choices[lower_left].append((mask,vertices))
    result = Counter()

    def visit(occupied, joints):
        if occupied == complete:
            result[joints] += 1
            return
        unused = complete ^ occupied
        pos = (unused & -unused).bit_length()-1
        for mask, vertices in choices[pos]:
            if occupied & mask:
                continue
            new_joints = 0
            for v in vertices:
                incidence[v] += 1
                new_joints += incidence[v] == 4
            visit(occupied | mask, joints + new_joints)
            for v in vertices:
                incidence[v] -= 1

    visit(0, 0)
    return result


# Richard J. Mathar, arXiv:1311.6135, Table 34: total then t=0,...,8.
PUBLISHED = [
    (3,3,0,0,0,0,0,0,0,0), (15,8,6,0,0,1,0,0,0,0),
    (75,20,32,12,6,0,4,0,0,1), (371,52,112,96,48,24,16,18,0,0),
    (1833,138,368,464,340,192,112,110,56,12),
    (9057,362,1168,1872,1856,1288,824,640,490,200),
    (44753,952,3592,6928,8502,7384,5292,3992,3120,1966),
    (221137,2504,10816,24248,35236,36772,30492,23778,18864,13864),
    (1092699,6584,32048,81584,136456,165812,158516,133522,109200,86104),
    (5399327,17314,93754,266592,502880,695648,755996,700938,603264,500044),
    (26679563,45530,271468,851582,1784664,2763024,3366464,3444380,3169744,2758358),
    (131831075,119728,779418,2671108,6147774,10513564,14189044,15958800,15823444,14535462),
]


def main():
    rows = rational_histograms(25)
    visited = 0
    for n in range(29):
        direct = covers(n)
        expected = rows[n//4] if n % 4 == 0 else Counter()
        assert direct == expected, (n, direct, expected)
        visited += sum(direct.values())
    print(f'Widths 0..28: complete joint histograms agree; {visited} individually placed tilings.')
    for q, reference in enumerate(PUBLISHED, 1):
        table_row = (sum(rows[q].values()), *(rows[q][j] for j in range(9)))
        assert table_row == reference, (4*q, table_row, reference)
    print('Mathar Table 34: all 12 printed totals and all 108 joint-count entries agree (n=4..48).')
    c = [1]
    for q in range(1, 26):
        c.append(sum(mult * c[q-d] for d, mult in enumerate((0,1,3,3,1)) if 0 < d <= q))
    for q in range(26):
        assert rows[q][0] == 2*c[q] - (q == 0) + (q == 1)
    print('Univariate and bivariate specializations agree at all 26 multiples of four through width 100.')


if __name__ == '__main__':
    main()
