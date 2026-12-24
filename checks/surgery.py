"""Finite stress test for Lemma 6, using only the Python standard library.

Each point has one boundary collar in each factor and a circle has two.
For each factor a set partition records which collars are connected through
the exterior. We test all partitions, even ones the geometry might exclude.
For a circle, relabelling the second pair of collars incorporates the other
cross pairing. Arbitrarily many intersections are covered by the proof,
not by this finite enumeration.
"""
from itertools import product


def partitions(n):
    """Generate all set partitions as canonical component numbers."""
    def extend(labels, high):
        if len(labels) == n:
            yield labels
        else:
            for label in range(high + 2):
                yield from extend(labels + (label,), max(high, label))
    yield from extend((), -1)


def connectivity(labels, offsets, mask):
    """Return component labels after undoing precisely the bits of mask."""
    n = len(labels) // 2
    # The components of the two exteriors start with disjoint labels.
    comp = list(range(max(labels) + 1))

    def join(i, j):
        a = comp[labels[i]]
        b = comp[labels[j]]
        if a != b:
            for k, value in enumerate(comp):
                if value == b:
                    comp[k] = a

    for index, (start, width) in enumerate(offsets):
        if mask >> index & 1:
            # Original disc (one collar) or annulus (two connected collars).
            if width == 2:
                join(start, start + 1)
                join(n + start, n + start + 1)
        else:
            # Surgered point gives one neck, surgered circle two separate arcs.
            for j in range(start, start + width):
                join(j, n+j)
    return tuple(comp[label] for label in labels)


def check(points, circles):
    offsets = []
    n = 0
    for width in [1]*points + [2]*circles:
        offsets.append((n, width))
        n += width
    states = range(1 << len(offsets))
    examined = connected = minimal = 0
    for left, right in product(partitions(n), repeat=2):
        examined += 1
        labels = left + tuple(i+max(left)+1 for i in right)
        c = connectivity(labels, offsets, 0)
        if len(set(c)) > 1:
            continue
        connected += 1
        components = [connectivity(labels, offsets, m) for m in states]
        cuts = [m for m in states if len(set(components[m])) > 1]
        assert max(states) in cuts
        for m in cuts:
            if any(k != m and k & m == k for k in cuts):
                continue
            minimal += 1
            comp = components[m]
            assert len(set(comp)) == 2
            for i, (start, width) in enumerate(offsets):
                if m >> i & 1:
                    assert comp[start] != comp[n+start]
    return examined, connected, minimal


if __name__ == "__main__":
    print("points circles partitions connected_outputs minimal_disconnecting_sets")
    rows = []
    for p in range(4):
        for c in range(4-p):
            if p+c:
                result = check(p,c)
                print(p,c,*result)
                rows.append(result)
    print("Totals:",*(sum(x) for x in zip(*rows)))
    print("Every minimal disconnection had two components and no internal crossing.")
