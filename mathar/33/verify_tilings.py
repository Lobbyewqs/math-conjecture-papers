"""核验 Mathar 猜想 32、33。使用 Python 3.9+ 标准库，直接运行本文件。"""

from collections import Counter
from fractions import Fraction
from math import comb


HEIGHT = 6
LIMIT = 30


def enumerate_tilings(width, max_crossings=None):
    """按从左至右、同列从上至下的顺序，覆盖第一个空格。"""
    placements = [[] for _ in range(HEIGHT * width)]
    full = (1 << (HEIGHT * width)) - 1
    for x in range(width):
        for y in range(HEIGHT):
            for w, h in ((2, 3), (3, 2)):
                if x + w > width or y + h > HEIGHT:
                    continue
                mask = sum(
                    1 << (col * HEIGHT + row)
                    for col in range(x, x + w)
                    for row in range(y, y + h)
                )
                placements[x * HEIGHT + y].append((mask, (x, y, w, h)))

    path = []

    def visit(occupied):
        if occupied == full:
            yield tuple(path)
            return
        empty = full ^ occupied
        first = (empty & -empty).bit_length() - 1
        for mask, tile in placements[first]:
            if occupied & mask:
                continue
            path.append(tile)
            # 已放好的四个砖角不会随补砖消失。
            if max_crossings is None or crossings(path) <= max_crossings:
                yield from visit(occupied | mask)
            path.pop()

    yield from visit(0)


def crossings(tiles):
    corners = Counter()
    for x, y, w, h in tiles:
        corners.update(((x, y), (x + w, y), (x, y + h), (x + w, y + h)))
    return sum(count == 4 for count in corners.values())


def orbit_representative(tiles, width):
    """枚举保持棋盘的全部对称，取砖块坐标表的字典序最小值。"""
    candidates = []
    bases = [tiles]
    if width == HEIGHT:
        bases.append(tuple((y, x, h, w) for x, y, w, h in tiles))
    for base in bases:
        for flip_x in (False, True):
            for flip_y in (False, True):
                image = (
                    (width - x - w if flip_x else x,
                     HEIGHT - y - h if flip_y else y,
                     w, h)
                    for x, y, w, h in base
                )
                candidates.append(tuple(sorted(image)))
    return min(candidates)


# 各元组依次给出原式的首单项式次数、分式外的次数、分子多项式的非零项。
FORMULAS = {
    1: (4, 7, {0: 1, 2: 1, 3: 1, 5: 1, 7: 1, 12: -1}),
    2: (6, 8, {0: 1, 1: 1, 2: 1, 3: 3, 4: 1, 6: 1,
               7: -1, 10: -1, 13: -4, 18: 2}),
}


def unordered_segments(z, last, other):
    def alternating(x):
        return Fraction(x**last * (1 + x**other), 1 - x**5)

    return (alternating(z)**2 + alternating(z*z)) / 2


def verify_rational_identities():
    # 两个等式各自通分后，差的分子次数至多为 26。
    # 分母不为零的 27 个不同点足以判定零多项式。
    for z in range(2, 29):
        q_a = unordered_segments(z, 2, 3)
        q_b = unordered_segments(z, 3, 2)
        derived = {1: q_a, 2: q_b + Fraction(z**2, 1 - z**5) * q_a - z**6}
        for t, (lead, shift, polynomial) in FORMULAS.items():
            numerator = sum(c * z**e for e, c in polynomial.items())
            denominator = (1 + z**5) * (1 - z**5)**(t + 1)
            original = z**lead + Fraction(z**shift * numerator, denominator)
            if derived[t] != original:
                raise AssertionError(f"Rational identity failed: t={t}, z={z}")
    print("Verified both rational identities exactly (degree bound 26).")


def predicted(width, t):
    """提取 Mathar 原文式 (58)、(59) 的系数。"""
    lead, shift, polynomial = FORMULAS[t]
    result = int(width == lead)
    # 分母可改写成 (1-z^10)(1-z^5)^t。
    for exponent, coefficient in polynomial.items():
        rest = width - shift - exponent
        if rest < 0 or rest % 5:
            continue
        k = rest // 5
        result += coefficient * sum(
            comb(k - 2 * j + t - 1, t - 1) for j in range(k // 2 + 1)
        )
    return result


def main():
    verify_rational_identities()
    total = 0
    print("n   all tilings   classes(t=1)   classes(t=2)")
    for width in range(LIMIT + 1):
        classes = {1: set(), 2: set()}
        tiling_count = 0
        for tiling in enumerate_tilings(width):
            tiling_count += 1
            t = crossings(tiling)
            if t in classes:
                classes[t].add(orbit_representative(tiling, width))
        counts = tuple(len(classes[t]) for t in (1, 2))
        expected = tuple(predicted(width, t) for t in (1, 2))
        if counts != expected:
            raise AssertionError(f"n={width}: geometry={counts}, formula={expected}")
        total += tiling_count
        print(f"{width:2d}  {tiling_count:11d}  {counts[0]:13d}  {counts[1]:13d}")
    print(f"Verified n=0..{LIMIT}, {total} tilings before symmetry reduction.")

    classes_59 = {
        orbit_representative(tiling, 59)
        for tiling in enumerate_tilings(59, max_crossings=2)
        if crossings(tiling) == 2
    }
    if len(classes_59) != predicted(59, 2) or len(classes_59) != comb(12, 2):
        raise AssertionError(f"n=59: {len(classes_59)} classes")
    print(f"Verified n=59, t=2: {len(classes_59)} classes.")


if __name__ == "__main__":
    main()
