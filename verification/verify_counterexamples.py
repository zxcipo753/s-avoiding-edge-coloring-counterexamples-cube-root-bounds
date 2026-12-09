"""Construct the two hub families and classify color-name orbits on small cliques."""

from collections import Counter
from itertools import combinations, permutations

from common import verify_coloring


def hub(s, singleton):
    copies = 2 * s + 1 if singleton else s + 1
    d = 2 * copies
    q = d + 2 * s
    left_bans = set(range(s))
    right_bans = set(range(s, 2 * s))
    ordinary = set(range(2 * s, q))
    bans = [{q - 1} if singleton else left_bans]
    spokes = sorted((left_bans | right_bans) - bans[0])
    assert len(spokes) == copies - 1
    spokes.append(q)
    edges, colors, unrestricted = [], [], []
    for block, special in enumerate(spokes):
        left = list(range(len(bans), len(bans) + d))
        right = [v + d for v in left]
        bans.extend([left_bans] * d + [right_bans] * d)
        start = len(edges)
        for i, u in enumerate(left):
            for j, v in enumerate(right):
                if i or j:
                    edges.append((u, v))
                    colors.append(2 * s + (block + i + j) % d)
                    # The unconstrained seed below uses a separate permutation
                    # of the d+1 names in each block to distinguish all spokes.
                    unrestricted.append((block + i + j) % d)
        ends = [left[0], right[0]]
        if special in bans[ends[0]]:
            ends.reverse()
        edges.extend([(0, ends[0]), (0, ends[1])])
        colors.extend([special, 2 * s + block])
        unrestricted.extend([d, block])
        # Send the local extra name to a different unused hub name per block.
        swap = copies + block
        for i in range(start, len(edges)):
            if unrestricted[i] == d:
                unrestricted[i] = swap
            elif unrestricted[i] == swap:
                unrestricted[i] = d
        vertices = {v for edge in edges[start:] for v in edge}
        assert len(vertices) == 2 * d + 1
        assert len(edges) - start == len(ordinary) * (len(vertices) // 2) + 1
        for u, v in edges[start:-2]:
            assert set(range(q)) - bans[u] - bans[v] == ordinary
    assert len(set(edges)) == len(edges)
    assert max(Counter(v for edge in edges for v in edge).values()) == d
    assert len(bans) == 1 + 2 * d * copies
    if not singleton:
        assert len(bans) == 4 * s * s + 8 * s + 5
    if singleton and s == 1:
        assert all(bans[u].isdisjoint(bans[v]) for u, v in edges)
    verify_coloring(edges, colors, bans, range(q + 1))
    verify_coloring(edges, unrestricted, [() for _ in bans], range(d + 1))
    return d, len(bans), q + 1


def color_orbits(n, q, s):
    """Sorted columns encode memberships of names at the labeled vertices."""
    rows = {(0,) * q}
    for vertex in range(n):
        extended = set()
        for column in rows:
            for names in combinations(range(q), s):
                updated = list(column)
                for c in names:
                    updated[c] |= 1 << vertex
                extended.add(tuple(sorted(updated)))
        rows = extended
    return sorted(rows)


def feasible(edges, columns):
    domains = [
        tuple(i for i, column in enumerate(columns) if not column & ((1 << u) | (1 << v)))
        for u, v in edges
    ]
    used = [set() for _ in range(1 + max(v for uv in edges for v in uv))]

    def search(todo):
        if not todo:
            return True
        choices = []
        for e in todo:
            u, v = edges[e]
            available = set(domains[e]) - used[u] - used[v]
            if not available:
                return False
            choices.append((len(available), e, available))
        _, e, available = min(choices)
        u, v = edges[e]
        for c in sorted(available):
            used[u].add(c)
            used[v].add(c)
            if search(todo - {e}):
                return True
            used[u].remove(c)
            used[v].remove(c)
        return False

    return search(set(range(len(edges))))


def independent_omissions():
    d, q = 3, 5
    seed = [(i + j) % d for i in range(d) for j in range(d)]
    injections = list(permutations(range(q), d))
    for assignment in injections:
        omitted = [assignment[c] for c in seed]
        assert all(len(set(omitted[i * d : (i + 1) * d])) == d for i in range(d))
        assert all(len(set(omitted[j::d])) == d for j in range(d))
        alternative = [assignment[(c + 1) % d] for c in seed]
        edges = [(i, d + j) for i in range(d) for j in range(d)]
        verify_coloring(edges, alternative, [()] * (2 * d), range(q))
        assert all(a != b for a, b in zip(omitted, alternative))
        assert max(sum(p[c] == b for c, b in zip(seed, omitted)) for p in injections) == d * d


def edge_list_examples():
    """Check both internal and endpoint failures in the two tree constructions."""
    for gap in (0, 1, 2, 5):
        degree = gap + 2
        a_names = range(degree - 1)
        b_names = range(degree - 1, 2 * degree - 2)
        palette = set(a_names) | set(b_names)
        edges, lists, colors = [(0, 1)], [palette], [None]
        for root, names in enumerate((a_names, b_names)):
            for c in names:
                leaf = len(edges) + 1
                start = len(palette) * leaf
                fillers = set(range(start, start + degree + gap - 1))
                edges.append((root, leaf))
                lists.append({c} | fillers)
                colors.append(c)
        assert all(len(row) == degree + gap for row in lists)
        assert all(row & palette == {c} for row, c in zip(lists[1:], colors[1:]))
        colors[0], colors[1] = colors[1], min(lists[1] - palette)
        assert all(c in row for c, row in zip(colors, lists))
        verify_coloring(edges, colors, [()] * (len(edges) + 1))

    for gap in (1, 3, 7):
        degree = gap + 2
        a_names = set(range(degree - 1))
        b_names = set(range(degree - 1, 2 * degree - 2))
        palette = a_names | b_names
        edges, color, omit = [(0, 1)], [None], [min(a_names)]
        at = [{}, {}]

        def child(v, c, forbidden):
            w = len(at)
            e = len(edges)
            assert c != forbidden and c not in at[v]
            edges.append((v, w))
            color.append(c)
            omit.append(forbidden)
            at[v][c] = e
            at.append({c: e})
            return w

        for root, first, second in [(0, a_names, b_names), (1, b_names, a_names)]:
            for a in first:
                other = min(first - {a})
                x = child(root, a, other)
                for b in second:
                    y = child(x, b, a)
                    child(y, a, other)
        for root, first, second in [(0, a_names, b_names), (1, b_names, a_names)]:
            for a in first:
                for b in second:
                    v, current, replacement = root, a, b
                    fails = []
                    while current in at[v]:
                        e = at[v][current]
                        fails.append(omit[e] == replacement)
                        u, w = edges[e]
                        v = w if u == v else u
                        current, replacement = replacement, current
                    assert fails == [False, True, False]
        e, head, pivot = 0, 0, 1
        while True:
            c = min(palette - at[head].keys() - {omit[e]})
            displaced = at[pivot].get(c)
            if displaced is not None:
                u, v = edges[displaced]
                nxt = v if u == pivot else u
                del at[nxt][c]
                color[displaced] = None
            color[e] = c
            at[head][c] = at[pivot][c] = e
            if displaced is None:
                break
            e, head, pivot = displaced, pivot, nxt
        assert all(c != forbidden for c, forbidden in zip(color, omit))
        verify_coloring(edges, color, [()] * len(at), palette)


def run(show_orbits=False):
    for s in (1, 2, 3, 8):
        ordinary, singleton = hub(s, False), hub(s, True)
        print(f"  s={s}: (degree, vertices, required colors) {ordinary}, {singleton}")
    expected = {
        (2, 1): ((1, 2), (0, 2)),
        (2, 2): ((1, 3), (0, 3)),
        (3, 1): ((4, 5), (0, 5)),
        (3, 2): ((4, 15), (0, 16)),
        (4, 1): ((11, 15), (0, 15)),
        (4, 2): ((14, 132), (0, 138)),
    }
    for (n, s), targets in expected.items():
        edges = list(combinations(range(n), 2))
        results = []
        for q in (n - 2 + 2 * s, n - 1 + 2 * s):
            columns = color_orbits(n, q, s)
            count = 0
            for column in columns:
                ok = feasible(edges, column)
                count += not ok
                if show_orbits:
                    print(n, s, q, column, "feasible" if ok else "infeasible")
            results.append((count, len(columns)))
        assert tuple(results) == targets
        print(f"  K{n}, s={s}: " + ", ".join(f"{bad}/{total}" for bad, total in results))
    independent_omissions()
    edge_list_examples()


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--orbits", action="store_true", help="print each orbit and its verdict"
    )
    run(parser.parse_args().orbits)
