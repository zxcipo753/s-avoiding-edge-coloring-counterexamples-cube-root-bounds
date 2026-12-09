"""Replay the ranked sweeps, color their residual graphs, and evaluate the bounds."""

from collections import Counter, deque
from itertools import combinations, product
from math import isqrt
from random import Random

from common import State, verify_coloring


def ranked_class(edges, colors, inside, ranks, q, buffers, stats, project=None):
    """Exchange whole alternating paths in the bipartite graph at one class.

    colors maps included edge indices to their virtual names. The optional
    projection replays each path on the real coloring before the exchange.
    """
    at = [{} for _ in inside]
    for e, c in colors.items():
        u, v = edges[e]
        assert inside[u] != inside[v]
        for w in (u, v):
            assert c not in at[w]
            at[w][c] = e
    before = [set(row) for row in at]
    vertices = [v for v, flag in enumerate(inside) if flag]
    for t in range(q):
        for rank, buffer in enumerate(buffers):
            starts = [v for v in vertices if ranks[v].get(t) == rank and t in at[v]]
            paths = []
            visited = set()
            for v in starts:
                assert buffer not in at[v]
                c, path = t, []
                while c in at[v]:
                    e = at[v][c]
                    assert e not in visited
                    visited.add(e)
                    path.append(e)
                    u, w = edges[e]
                    v = w if u == v else u
                    c = buffer if c == t else t
                if inside[v] and t in ranks[v]:
                    assert ranks[v][t] > rank
                    stats["later rank"] += 1
                paths.append(path)
            for path in paths:
                if project:
                    project(path, t)
                for e in path:
                    for v in edges[e]:
                        del at[v][colors[e]]
                for e in path:
                    c = buffer if colors[e] == t else t
                    colors[e] = c
                    for v in edges[e]:
                        assert c not in at[v]
                        at[v][c] = e
    for v, row in enumerate(at):
        if inside[v]:
            assert row.keys().isdisjoint(ranks[v])
        else:
            assert {c for c in row if c < q} <= before[v]


def finish_singleton(edges, colors, bans, q, r, owners):
    reserve = set(range(q, q + r))
    out = {v: e for e, v in owners.items()}
    assert len(out) == len(owners)
    children = [[] for _ in bans]
    for e, p in owners.items():
        u, v = edges[e]
        children[u + v - p].append((p, e))
        assert bans[p].isdisjoint(reserve)
    used = [set(f) for f in bans]
    done = set()

    def paint(e, c):
        u, v = edges[e]
        assert c in reserve - used[u] - used[v]
        used[u].add(c)
        used[v].add(c)
        colors[e] = c
        done.add(e)

    for start in out:
        order, walk, v = {}, [], start
        while v in out and out[v] not in done and v not in order:
            order[v] = len(walk)
            walk.append(v)
            u, w = edges[out[v]]
            v = u + w - v
        if v in order:
            cycle = walk[order[v] :]
            for i, x in enumerate(cycle):
                c = 2 if len(cycle) % 2 and i == len(cycle) - 1 else i % 2
                paint(out[x], q + c)
    queue = [v for v in range(len(bans)) if v not in out or out[v] in done]
    for v in queue:
        for p, e in children[v]:
            if e not in done:
                paint(e, min(reserve - used[v] - used[p]))
                queue.append(p)
    assert done == set(owners)
    verify_coloring(edges, colors, bans, range(q + r))


def finish_weighted(edges, colors, bans, owners, q, s, maximum):
    reserve = set(range(q, q + maximum + 2 * s - 1))
    incident = [set() for _ in bans]
    for e in owners:
        for v in edges[e]:
            incident[v].add(e)
    weights = [len(f & reserve) for f in bans]
    assert all(len(row) + b <= maximum for row, b in zip(incident, weights))
    order = []
    while len(order) < len(owners):
        v = next(v for v, row in enumerate(incident) if row and len(row) + weights[v] <= 2 * s)
        e = min(incident[v])
        order.append(e)
        for w in edges[e]:
            incident[w].remove(e)
    used = [set(f) for f in bans]
    for e in reversed(order):
        x, y = edges[e]
        c = min(reserve - used[x] - used[y])
        colors[e] = c
        used[x].add(c)
        used[y].add(c)
    verify_coloring(edges, colors, bans, range(q + len(reserve)))


def static_sweep(edges, seed, bans, part, q, s):
    verify_coloring(edges, seed, [() for _ in bans], range(q))
    assert all(part[x] != part[y] for x, y in edges)
    r = max(part) + 1
    colors = list(seed)
    stats = Counter()
    ranks = []
    for v, f in enumerate(bans):
        usable = [i for i in range(s) if q + s * part[v] + i not in f]
        old = sorted(c for c in f if c < q)
        assert len(usable) >= len(old)
        ranks.append(dict(zip(old, usable)))
    for group in range(r):
        inside = [x == group for x in part]
        local = {e: colors[e] for e, (u, v) in enumerate(edges) if inside[u] or inside[v]}
        buffers = range(q + s * group, q + s * (group + 1))
        ranked_class(edges, local, inside, ranks, q, buffers, stats)
        for e, c in local.items():
            colors[e] = c
    owners, incoming, outgoing, bad_buffers = {}, Counter(), Counter(), []
    for e, ((x, y), c) in enumerate(zip(edges, colors)):
        if c < q:
            assert c not in bans[x] | bans[y]
            continue
        group, rank = divmod(c - q, s)
        if part[y] == group:
            x, y = y, x
        assert part[x] == group and c not in bans[x] and rank in ranks[x].values()
        outgoing[x] += 1
        incoming[y] += 1
        owners[e] = x
        if c in bans[y]:
            bad_buffers.append(e)
    for v in range(len(bans)):
        assert outgoing[v] <= len(ranks[v]) and incoming[v] <= (r - 1) * s
    if s == 1:
        finish_singleton(edges, colors.copy(), bans, q, r, owners)
    # Keep correctly named auxiliary edges and test the alternative direct finish.
    extra = set(range(q + r * s, q + r * s + 2 * s - 1))
    bad_degree = Counter(v for e in bad_buffers for v in edges[e])
    assert all(bad_degree[v] + len(f & extra) <= s for v, f in enumerate(bans))
    used = [set(f) for f in bans]
    for e in bad_buffers:
        u, v = edges[e]
        colors[e] = min(extra - used[u] - used[v])
        used[u].add(colors[e])
        used[v].add(colors[e])
    verify_coloring(edges, colors, bans, range(q + r * s + 2 * s - 1))
    stats["bad buffers"] = len(bad_buffers)
    return stats


def live_sweep(edges, seed, bans, part, q, s):
    state = State(edges, seed, bans, q)
    original = dict(state.owner)
    r = max(part) + 1
    assert all(part[u] != part[v] for u, v in edges)
    parked, stats = Counter(), Counter()
    stats["above"] = int(max(state.load().values(), default=0) > r * s)
    ranks = [{t: i for i, t in enumerate(sorted(f & state.old))} for f in bans]
    for group in range(r):
        inside = [x == group for x in part]
        local = {}
        for e, (u, v) in enumerate(edges):
            if not (inside[u] or inside[v]):
                continue
            x, y = (u, v) if inside[u] else (v, u)
            if state.colors[e] is not None:
                local[e] = state.colors[e]
            elif original.get(e) == x:
                assert state.owner[e] == x
                t = seed[e]
                if t in bans[y] or t in state.at[y]:
                    parked[y] += 1
                    stats["tied" if t in bans[y] else "occupied"] += 1
                else:
                    local[e] = t

        def project(path, t):
            for offset in range(1, len(path), 2):
                e = path[offset]
                x = state.owner[e]
                assert inside[x]
                following = path[offset + 1] if offset + 1 < len(path) else None
                if t in bans[x]:
                    assert following is None or state.owner[following] == x
                else:
                    displaced = state.kick(e, t)
                    assert displaced == following
                    stats["transfer" if displaced is not None else "absorption"] += 1

        ranked_class(edges, local, inside, ranks, q, range(q, q + s), stats, project)
        for e, c in local.items():
            if c < q:
                assert state.colors[e] == c
            else:
                assert inside[state.owner[e]]
        state.check()
    own, load = Counter(state.owner.values()), state.load()
    for v, f in enumerate(bans):
        b = len(f - state.old)
        assert parked[v] + own[v] + b <= s
        assert load[v] <= (r - 1) * s + parked[v]
        assert load[v] + own[v] + b <= r * s
    if s == 1:
        finish_singleton(edges, state.colors.copy(), bans, q, r, state.owner)
    else:
        finish_weighted(edges, state.colors.copy(), bans, state.owner, q, s, r * s)
    return stats


def ceil_sqrt(n):
    root = isqrt(n)
    return root + (root * root != n)


def reserve_bound(d, s):
    return min(d, s + ceil_sqrt(s * max(d - s, 0))) + 3 * s - 1


def partition_budget(d, mu, s):
    ell = 4 + 2 * d.bit_length()
    target = d * (s + mu * ell)
    lo, hi = 0, 1
    while hi**3 * s * s < target:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 * s * s >= target:
            hi = mid
        else:
            lo = mid
    p = hi
    u = ceil_sqrt((2 * mu * d * ell + p - 1) // p) + (2 * mu * ell + 2) // 3
    internal = min(d, d // p + u)
    crossing = min(d, (p - 1) * d // p + u)
    cost = internal + mu + reserve_bound(internal, s)
    if p > 1:
        cost += crossing + mu + p * s + 2 * s - 1
    return ell, p, u, cost - d, reserve_bound(d, s)


def static_samples(stats):
    rng = Random(43160)
    count = 0
    for s in (1, 2, 3, 5):
        for r in (2, 3, 4, 6):
            for repeat in (1, 2, 3):
                n = 3 * r
                part = [i % r for i in range(n)]
                edges = [
                    (u, v) for u, v in combinations(range(n), 2) if part[u] != part[v]
                ] * repeat
                q = n * repeat
                seed = [
                    (u + v) % n + (i // (len(edges) // repeat)) * n
                    for i, (u, v) in enumerate(edges)
                ]
                for trial in range(8):
                    palette = q + r * s + 2 * s - 1
                    f = [set(rng.sample(range(q if trial % 2 else palette), s)) for _ in part]
                    stats.update(static_sweep(edges, seed, f, part, q, s))
                    count += 1
    return count


def live_samples(stats):
    rng = Random(4116)
    count = 0
    for s in (1, 2, 3):
        for r in (2, 3, 4, 5):
            for rep in (1, 2):
                n = 16
                # A singleton class makes the XOR seed optimal at its vertex.
                cls = [0] + [1 + i % (r - 1) for i in range(n - 1)]
                pairs = [(u, v) for u, v in combinations(range(n), 2) if cls[u] != cls[v]]
                # Also use balanced complete bipartite regular multigraphs.
                if r == 2:
                    cls = [0] * (n // 2) + [1] * (n // 2)
                    pairs = [(u, v) for u in range(n // 2) for v in range(n // 2, n)]
                d = max(Counter(v for uv in pairs for v in uv).values())
                seed = [
                    j * d + ((u ^ v) - 1 if r > 2 else (u + v) % d)
                    for j in range(rep)
                    for u, v in pairs
                ]
                q = rep * d
                for trial in range(8):
                    perm = list(range(r))
                    rng.shuffle(perm)
                    part = [perm[c] for c in cls]
                    ed = [(u, v) if rng.getrandbits(1) else (v, u) for u, v in pairs * rep]
                    f = [set(rng.sample(range(q + 3), s)) for _ in cls]
                    if trial % 2 == 0:
                        f[0].clear()
                        planted = {}
                        for (u, v), c in zip(ed, seed):
                            if 0 in (u, v):
                                w = u + v
                                row = planted.setdefault(w, set())
                                if len(row) < s:
                                    row.add(c)
                        for w, row in planted.items():
                            f[w] = row
                    stats.update(live_sweep(ed, seed, f, part, q, s))
                    count += 1
    return count


def check_discharge():
    rng = Random(40619)
    profiles = 0
    for s in (1, 2, 3, 4):
        for k in range(2 * s, 2 * s + 5):
            for gap in range(2 * s + 3):
                ell = k + 1 + gap - 2 * s
                for _ in range(30):
                    n = rng.randrange(1, 9)
                    out = [rng.randrange(s + 1) for _ in range(n)]
                    incoming = [k + rng.randrange(2) for _ in range(n)]
                    incoming[0] += 1
                    total = sum(out)
                    internal = [0] * n
                    for _ in range(rng.randrange(total + 1)):
                        j = rng.randrange(n)
                        if internal[j] < incoming[j]:
                            internal[j] += 1
                    offers = sum(
                        (i - j) * (ell + o) for i, j, o in zip(incoming, internal, out)
                    )
                    assert offers >= (k * n + 1 - total) * ell + (k - s) * total
                    profiles += 1
    assert profiles == 4800
    for s, k, target in [(1, 2, (4, 6, 1, 3)), (1, 3, (9, 12, 2, 4)), (2, 6, (15, 18, 3, 11))]:
        limits = []
        for g in (0, 1):
            ell = k + 1 + g - 2 * s
            limits.append(k + (k * ell - s * max(0, ell - k)) // s)
        a = min(k, k + 1 - 2 * s)
        reserves = k + 1 if s == 1 else k + 3 * s - 1
        assert (*limits, a, reserves) == target
        print(f"  s={s}, k={k}: degree cutoffs {limits}, density {a}, reserves {reserves}")
    for d in range(1, 160):
        for s in range(1, 10):
            k = reserve_bound(d, s) - 3 * s + 1
            assert k == d or k * (k + 1 - s) >= s * d
    return profiles


def check_small_discharge():
    """Exhaust preparation and one-unit discharge on an optimal K4 seed."""
    edges = list(combinations(range(4), 2))
    seed = [(u ^ v) - 1 for u, v in edges]

    def key(state):
        return tuple(state.colors), tuple(sorted(state.owner.items()))

    assignments = state_count = roots = 0
    for labels in product((None, 0, 1, 2), repeat=4):
        bans = [set() if c is None else {c} for c in labels]
        initial = key(State(edges, seed, bans, 3))
        queue, visited = deque([initial]), {initial}
        loads, transitions = {}, {}
        while queue:
            current = queue.popleft()
            colors, owners = current
            state = State.from_partial(edges, colors, owners, bans, 3)
            loads[current] = state.load()
            by_head = {}
            transitions[current] = by_head
            for e, pivot in owners:
                head = state.other(e, pivot)
                choices = state.old - bans[head] - bans[pivot] - state.at[head].keys()
                for c in choices:
                    trial = State.from_partial(edges, colors, owners, bans, 3)
                    displaced = trial.kick(e, c)
                    dest = None if displaced is None else trial.other(displaced, pivot)
                    successor = key(trial)
                    by_head.setdefault(head, []).append((dest, successor))
                    if successor not in visited:
                        visited.add(successor)
                        queue.append(successor)
        for current, original in loads.items():
            for root, count in original.items():
                if count <= 2:
                    continue
                roots += 1
                start = current, root
                frontier, seen = deque([start]), {start}
                discharged = False
                while frontier and not discharged:
                    position, head = frontier.popleft()
                    for dest, successor in transitions[position].get(head, ()):
                        if dest is None or original[dest] - (dest == root) < 2:
                            before = sum(max(0, x - 2) for x in original.values())
                            after = sum(max(0, x - 2) for x in loads[successor].values())
                            assert after == before - 1
                            discharged = True
                            break
                        item = successor, dest
                        if item not in seen:
                            seen.add(item)
                            frontier.append(item)
                assert discharged
        assignments += 1
        state_count += len(visited)
    assert (assignments, state_count, roots) == (256, 1116, 28)
    print(
        f"  K4 legal reachability: {assignments} assignments, {state_count} states, {roots} root discharges"
    )


def check_weighted_partitions():
    """Enumerate partitions of an irregular multigraph and check the moments."""
    edges = [(0, 1)] * 3 + [(0, 2)] * 2 + [(0, 3), (1, 3), (2, 4), (3, 5), (4, 5)]
    n = 6
    degree = Counter(v for edge in edges for v in edge)
    squared = Counter()
    for edge, multiplicity in Counter(edges).items():
        for v in edge:
            squared[v] += multiplicity * multiplicity
    for p in (2, 3):
        total = [0] * n
        squares = [0] * n
        for parts in product(range(p), repeat=n):
            internal = Counter(v for u, w in edges if parts[u] == parts[w] for v in (u, w))
            for v, group in enumerate(parts):
                if group == 0:
                    total[v] += internal[v]
                    squares[v] += internal[v] ** 2
        mass = p ** (n - 1)
        for v in range(n):
            assert p * total[v] == mass * degree[v]
            assert (
                p * p * (mass * squares[v] - total[v] ** 2)
                == mass * mass * (p - 1) * squared[v]
            )


def check_planes():
    for p in (2, 3, 5):
        points = [v for v in product(range(p), repeat=3) if next((x for x in v if x), 0) == 1]
        lines = [
            {i for i, v in enumerate(points) if sum(a * b for a, b in zip(v, normal)) % p == 0}
            for normal in points
        ]
        n = p * p + p + 1
        assert len(points) == len(lines) == n
        assert all(len(line) == p + 1 for line in lines)
        assert all(sum(i in line for line in lines) == p + 1 for i in range(n))
        assert all(
            sum({i, j} <= line for line in lines) == 1 for i, j in combinations(range(n), 2)
        )
        signs = [(-1) ** i for i in range(n)]
        sums = [sum(signs[i] for i in line) for line in lines]
        assert sum(z * z for z in sums) == p * n + sum(signs) ** 2


def run():
    edges = [(0, 2), (1, 3), (0, 3), (1, 2)]
    choices = [set(row) for size in range(3) for row in combinations(range(3), size)]
    static, live = Counter(), Counter()
    cases = 0
    for bans in product(choices, repeat=4):
        static.update(static_sweep(edges, [0, 0, 2, 1], bans, [0, 0, 1, 1], 3, 2))
        live.update(live_sweep(edges, [0, 0, 1, 1], bans, [0, 0, 1, 1], 2, 2))
        cases += 1
    assert cases == 2401
    ns, nl = static_samples(static), live_samples(live)
    assert (ns, nl) == (384, 192)
    witness = live_sweep(
        [(0, 2), (1, 2), (3, 0)], [0, 1, 1], [{0}, {1}, set(), {1}], [0, 0, 1, 1], 2, 1
    )
    assert witness["occupied"] == witness["absorption"] == 1
    assert (
        min(
            static["later rank"],
            static["bad buffers"],
            live["occupied"],
            live["transfer"],
            live["tied"],
            live["absorption"],
        )
        > 0
    )
    assert (static["later rank"], static["bad buffers"]) == (193, 182)
    assert (live["occupied"], live["tied"], live["transfer"], live["absorption"]) == (
        116,
        1884,
        2239,
        665,
    )
    assert live["above"] == 97
    # The three-edge witness is counted separately from the sample statistics.
    print(f"  {cases} assignments on each four-cycle seed; {ns} static and {nl} live samples")
    print(
        f"  {static['later rank']} later ranks, {static['bad buffers']} forbidden buffers; "
        f"{live['occupied']} occupied tags, {live['transfer']} transfers, {live['absorption']} absorptions"
    )
    profiles = check_discharge()
    check_small_discharge()
    check_weighted_partitions()
    check_planes()
    for d, expected in [
        (10**6, (44, 226, 655, 1874, 1422)),
        (10**12, (84, 27807, 77785, 219685, 1414221)),
    ]:
        row = partition_budget(d, 1, 2)
        assert row == expected
        print(f"  degree {d}: L, parts, deviation, partition and square-root excess {row}")
    print(f"  {profiles} live offer counts checked")


if __name__ == "__main__":
    run()
