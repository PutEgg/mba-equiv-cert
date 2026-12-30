"""Exhaustive small-ring audit against enumeration of all minimum sets."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

from experiments.check_sets import separators
from .exposure import columns, orthogonal, packed
from .typed import check


def span(rows):
    """Every scalar in Z/4, no pivots or row selection."""
    values = {(0, 0, 0)}
    for row in rows:
        values = {tuple((x+y*t) % 4 for x, y in zip(base, row, strict=True))
                  for t in range(4) for base in values}
    return values


def audit():
    counts = Counter()
    for rows in combinations_with_replacement([(1, x, y) for x, y in product(range(4), repeat=2)], 4):
        full = span(rows)
        for k in range(1, 5):
            bases = [subset for subset in combinations(range(4), k)
                     if span([rows[i] for i in subset]) == full]
            if bases:
                break
        check(1 <= k <= 3 and bases, "dimension")
        first = [rows[i] for i in bases[0]]
        c = separators(first, 2)
        vectors = [packed(row, c, 2) for row in rows]
        ranks = {}
        for bits in range(16):
            members = [i for i in range(4) if bits >> i & 1]
            image = [vectors[i] for i in members]
            null = orthogonal(image, k)
            ranks[bits] = k-len(null)
            check(sum(all(not ((v & a).bit_count() & 1) for v in image) for a in range(1 << k))
                  == 1 << len(null), "wrong kernel")
            if bits in (1, 3, 5, 7, 15):
                for s, col in columns(first, c, 2, image):
                    check(all(not sum(x*y for x, y in zip(rows[i], col, strict=True)) % (1 << s)
                              for i in members), "invalid lifted equation")
                    counts["equations"] += 1
        for bits in range(16):
            observed = {sum(bits >> i & 1 for i in b) for b in bases}
            interval = set(range(k-ranks[15 ^ bits], ranks[bits]+1))
            check(observed == interval, "missed or impossible hit count")
            counts["colored"] += 1
            counts["varying"] += len(observed) > 1
        counts["dictionaries"] += 1
        counts["minimum_sets"] += len(bases)
        counts["nonunit"] += len(full) < 4**k
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    print(audit())
