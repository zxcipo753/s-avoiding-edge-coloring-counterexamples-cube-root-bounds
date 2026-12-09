"""Construct transport obstructions and check their matching, parity and tree certificates."""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from typing import NamedTuple

from common import State

NONE = -1


class Gate(NamedTuple):
    level: int
    port: int  # final colour on the edge to the parent site
    exclude: int  # colour of that site's ordinary coloured edge, if any
    substitute: int


class Site(NamedTuple):
    name: int  # slot at the gate before any singleton transpositions
    role: str  # incoming or outgoing at the gate, or coloured
    bans: frozenset
    seed: int
    fixed: int  # final colour of the upward edge, or NONE
    prepare: int


class GateTree:
    def __init__(self, s, k, depth):
        assert s in (1, 2) and k >= 2 and depth >= 1
        self.s, self.k, self.depth = s, k, depth
        self.pool = [set(range(j * (k + 1), (j + 1) * (k + 1))) for j in range(depth + 1)]
        n = (depth + 1) * (k + 1)
        self.gate_bans = set(range(n, n + s))
        self.names = set(range(n + s))
        self.root = Gate(0, NONE, NONE, NONE)

    def holes(self, g):
        if g == self.root:
            return self.pool[0]
        return set(sorted(self.pool[g.level] - {g.exclude})[: self.k])

    def sites(self, g):
        holes = self.holes(g)
        for a in sorted(self.names - {g.port}):
            bans = {g.port} if g.port != NONE else set()
            seed, prepare, fixed = a, NONE, NONE
            if a in holes:
                role = "incoming"
                if self.s == 2 or g == self.root:
                    bans.add(a)
                else:
                    prepare = a
            elif a in self.gate_bans:
                role = "outgoing"
            else:
                role, fixed = "coloured", a
                if a == g.substitute:
                    seed = g.port
            yield Site(a, role, frozenset(bans), seed, fixed, prepare)

    def children(self, g, site):
        # A site can be the parent endpoint of several gates. Install locks for
        # their holes here too, excluding its one ordinary coloured edge.
        for j in range(g.level, self.depth):
            for b in sorted(self.pool[j] - site.bans - {site.fixed}):
                subst = g.port if b == site.prepare else NONE
                yield Gate(j + 1, b, site.fixed, subst)

    def exact_supports(self, escape):
        # Test blank degree <= k+s with arbitrary recolouring and no owner
        # restrictions. Fixed edges separate subtrees. Any component away from
        # the root can keep its initial colouring, which already meets this cap.
        @lru_cache(None)
        def rows(g):
            return tuple(self.sites(g))

        @lru_cache(None)
        def branches(g, t):
            return {h.port: h for h in self.children(g, t)}

        def feasible(names):
            bit = {c: 1 << i for i, c in enumerate(names)}
            pop = [bin(i).count("1") for i in range(1 << len(bit))]
            cap = self.k + self.s

            def options(bans, child_choices, root=False):
                masks = {0}
                count = 0
                allowed = {0} | {b for c, b in bit.items() if c not in bans}
                for choices in child_choices:
                    count += 1
                    masks = {x | b for x in masks for b in choices & allowed if not x & b}
                    if not masks:
                        return set()
                if root:
                    return {0} if any(count - pop[x] <= cap for x in masks) else set()
                return {
                    b
                    for b in allowed
                    if any(not x & b and count - pop[x] + (b == 0) <= cap for x in masks)
                }

            @lru_cache(None)
            def gate(g):
                active = [t for t in rows(g) if t.fixed == NONE or t.fixed in bit]
                return options(self.gate_bans, (site(g, t) for t in active), g == self.root)

            @lru_cache(None)
            def site(g, t):
                children = branches(g, t)
                choices = [gate(children[c]) for c in names if c in children]
                if g.level == self.depth and t.prepare in bit:
                    choices.append({0, *bit.values()})  # unbanned preparation leaf
                return options(t.bans, choices)

            good = bool(gate(self.root))
            gate.cache_clear()
            site.cache_clear()
            return good

        count = 0
        for names in combinations(sorted(self.names), self.depth):
            # At the root only names in D_0 could increase incidence.
            if not self.pool[0].isdisjoint(names):
                assert not feasible(names)
            count += 1
        assert feasible(escape)
        return count

    def certify(self):
        @lru_cache(None)
        def visit(g):
            holes = self.holes(g)
            sites = list(self.sites(g))
            seed = [t.seed for t in sites]
            coloured = [t.fixed for t in sites if t.fixed != NONE]
            if g != self.root:
                seed.append(g.port if g.substitute == NONE else g.substitute)
                coloured.append(g.port)
                assert all(g.port in t.bans for t in sites)
            assert sorted(seed) == sorted(self.names)
            assert sorted(coloured) == sorted(self.names - holes - self.gate_bans)
            assert sum(t.role == "incoming" for t in sites) == self.k + (g == self.root)
            assert sum(t.role == "outgoing" for t in sites) == self.s
            vertices, gates, prepares = 1, 1, 0
            for t in sites:
                vertices += 1
                assert len(t.bans) <= self.s
                children = {h.port: h for h in self.children(g, t)}
                seed_row = [t.seed]
                final_row = [] if t.fixed == NONE else [t.fixed]
                if t.prepare != NONE:
                    prepares += 1
                    if g.level == self.depth:
                        vertices += 1  # the private preparation leaf
                        seed_row.append(g.port)
                        final_row.append(t.prepare)
                    else:
                        assert children[t.prepare].substitute == g.port
                if g.level < self.depth:
                    assert all(children[b].level == g.level + 1 for b in holes - t.bans)
                for b, h in children.items():
                    if h.level < self.depth:
                        # This check covers gains on the upward edge of h.
                        assert all(
                            children[a].level == h.level + 1 for a in self.holes(h) - t.bans
                        )
                    seed_row.append(b if h.substitute == NONE else h.substitute)
                    final_row.append(b)
                    v, n, p = visit(h)
                    vertices += v
                    gates += n
                    prepares += p
                assert len(seed_row) == len(set(seed_row)) <= len(self.names)
                assert len(final_row) == len(set(final_row))
                assert t.bans.isdisjoint(final_row)
            return vertices, gates, prepares

        counts = visit(self.root)
        sizes = 0
        for mutable in combinations(self.names, self.depth):
            assert any(pool.isdisjoint(mutable) for pool in self.pool)
            sizes += 1
        # Replay the selected branch in the production rules, even when
        # expanding all sibling subtrees would take hundreds of millions of rows.
        g, path = self.root, []
        while True:
            t = next(t for t in self.sites(g) if t.role == "incoming")
            b = min(self.holes(g) - t.bans - {t.prepare})
            path.append(b)
            child = next((h for h in self.children(g, t) if h.port == b), None)
            if child is None:
                break
            assert child.level == g.level + 1
            g = child
        assert len(set(path)) == len(path) == self.depth + 1
        return counts, sizes, path

    def expand(self):
        bans, edges, seed, final, owner = [], [], [], [], []
        transfers, fills, gate_ids = [], [], {}

        def vertex(f):
            bans.append(f)
            return len(bans) - 1

        def edge(u, v, a, b, p=NONE):
            edges.append((u, v))
            seed.append(a)
            final.append(b)
            owner.append(p)
            return len(edges) - 1

        def grow(v, g):
            gate_ids[v] = g
            for t in self.sites(g):
                w = vertex(t.bans)
                tail = {"incoming": w, "outgoing": v, "coloured": NONE}[t.role]
                e = edge(v, w, t.seed, t.fixed, tail)
                if t.role == "coloured" and t.seed != t.fixed:
                    fills.append((e, t.fixed))
                for child in self.children(g, t):
                    z = vertex(self.gate_bans)
                    orig = child.port if child.substitute == NONE else child.substitute
                    port = edge(w, z, orig, child.port)
                    if child.substitute != NONE:
                        transfers.append((port, child.port))
                    grow(z, child)
                if t.prepare != NONE and g.level == self.depth:
                    leaf = vertex(set())
                    e = edge(w, leaf, g.port, t.prepare)
                    transfers.append((e, t.prepare))

        root = vertex(self.gate_bans)
        grow(root, self.root)
        assert len(bans) == len(edges) + 1
        incident = [[] for _ in bans]
        used = [dict() for _ in bans]
        current, tails = list(seed), [NONE] * len(seed)
        for e, ((u, v), c) in enumerate(zip(edges, seed)):
            assert u < v  # every edge appended with a newly created child
            for x in (u, v):
                assert c not in used[x]
                used[x][c] = e
                incident[x].append(e)
        assert len(self.names) == max(map(len, incident))
        for e, ((u, v), c) in enumerate(zip(edges, seed)):
            bad = [x for x in (u, v) if c in bans[x]]
            if bad:
                assert len(bad) == 1
                tails[e], current[e] = bad[0], NONE
                del used[u][c], used[v][c]

        def kick(e, c):
            p = tails[e]
            assert p != NONE and current[e] == NONE
            h = sum(edges[e]) - p
            assert c not in used[h] and c not in bans[h] and c not in bans[p]
            j = used[p].get(c)
            x = NONE
            if j is not None:
                x = sum(edges[j]) - p
                assert used[x][c] == j and current[j] == c
                del used[x][c]
                current[j], tails[j] = NONE, p
            current[e], tails[e] = c, NONE
            used[p][c] = used[h][c] = e
            return x

        for e, c in transfers:
            assert kick(e, c) != NONE
        for e, c in fills:
            assert kick(e, c) == NONE
        assert current == final and tails == owner
        if self.s == 2:
            assert not transfers and not fills

        def loads():
            return Counter(sum(edges[e]) - p for e, p in enumerate(tails) if p != NONE)

        incoming = loads()
        assert [v for v, n in incoming.items() if n > self.k] == [root]
        assert incoming[root] == self.k + 1

        # Independent check of feasibility ignoring owners: fixed nonmutable
        # edges, a proper colour or a blank on each other edge, blank degree
        # <= k+s. Tree DP maximizes the number of coloured children per vertex.
        def feasible(mutable):
            bit = {c: 1 << i for i, c in enumerate(mutable)}
            pop = [bin(i).count("1") for i in range(1 << len(bit))]
            options = [None] * len(bans)
            for v in reversed(range(len(bans))):
                masks = {0}
                editable = 0
                parent = None
                for e in incident[v]:
                    u, w = edges[e]
                    if w == v:
                        parent = e
                        continue
                    if final[e] != NONE and final[e] not in bit:
                        if 0 not in options[w]:  # fixed parent, counted separately
                            return False
                    else:
                        editable += 1
                        masks = {x | b for x in masks for b in options[w] if not x & b}
                if parent is None:
                    return any(editable - pop[m] <= self.k + self.s for m in masks)
                c = final[parent]
                if c != NONE and c not in bit:
                    options[v] = (
                        {0}
                        if any(editable - pop[m] <= self.k + self.s for m in masks)
                        else set()
                    )
                    continue
                u, _ = edges[parent]
                choices = {0} | {b for a, b in bit.items() if a not in bans[u] | bans[v]}
                options[v] = {
                    b
                    for b in choices
                    if any(
                        not m & b and editable - pop[m] + (b == 0) <= self.k + self.s
                        for m in masks
                    )
                }
            raise AssertionError("missing root")

        if self.depth == 1:
            assert not any(feasible(names) for names in combinations(self.names, 1))
            _, _, witness = self.certify()
            assert feasible(witness)

        h, names = root, []
        while h != NONE:
            g = gate_ids[h]
            e = next(e for e in incident[h] if tails[e] not in (NONE, h) and edges[e][0] == h)
            w = tails[e]
            c = min(self.holes(g) - bans[w] - {seed[e]})
            assert c not in used[h]
            names.append(c)
            h = kick(e, c)
        assert max(loads().values()) == self.k and len(set(names)) == self.depth + 1
        return len(bans), len(transfers) + len(fills)


class OddBlocks:
    def __init__(self, q):
        self.q = q
        self.f, self.inc, self.ends = [], [], []
        self.seed, self.final, self.owner, self.moves = [], [], [], []

    def vertex(self, label):
        self.f.append(label)
        self.inc.append([])
        return len(self.f) - 1

    def edge(self, x, y, seed, final=None, tail=None):
        e = len(self.ends)
        assert x != y and 0 <= seed < self.q
        self.ends.append((x, y))
        self.inc[x].append(e)
        self.inc[y].append(e)
        self.seed.append(seed)
        self.final.append(final)
        self.owner.append(tail)
        return e

    def fixed(self, x, y, colour):
        return self.edge(x, y, colour, colour)

    def other(self, e, v):
        x, y = self.ends[e]
        assert v in (x, y)
        return y if v == x else x

    def replay(self):
        used = [dict() for _ in self.f]
        col = self.seed.copy()
        own = [None] * len(col)
        for e, ((x, y), c) in enumerate(zip(self.ends, col)):
            for v in (x, y):
                assert c not in used[v]
                used[v][c] = e
        for e, ((x, y), c) in enumerate(zip(self.ends, self.seed)):
            owners = [v for v in (x, y) if self.f[v] == c]
            if owners:
                assert len(owners) == 1
                own[e] = owners[0]
                col[e] = None
                for v in (x, y):
                    del used[v][c]
        for e, c in self.moves:
            p = own[e]
            h = self.other(e, p)
            assert c not in (self.f[h], self.f[p]) and c not in used[h]
            j = used[p].get(c)
            if j is not None:
                x = self.other(j, p)
                del used[x][c]
                own[j], col[j] = p, None
            used[h][c] = used[p][c] = e
            own[e], col[e] = None, c
        assert own == self.owner and col == self.final


def odd_blocks(k, gap, length):
    # Disjoint primary holes. Each includes the seed label of its predecessor.
    root_colours = set(range(k + 1 + gap))
    base = len(root_colours)
    labels = list(range(base, base + length))
    start = base + length
    width = k - 1 + gap
    prep = [list(range(start + i * width, start + (i + 1) * width)) for i in range(length)]
    holes = [set(row) | {labels[i - 1]} for i, row in enumerate(prep)]
    special = set.union(*holes)
    root_label = start + length * width
    # High names reserved for the interior seeds of secondary guards.
    aux = root_label + 3
    q = aux + length + k + gap + 8
    P = set(range(q))
    st = OddBlocks(q)
    r = st.vertex(root_label)
    guard_records, primary = [], []

    def cycle(vs, colours):
        for i, v in enumerate(vs):
            st.edge(v, vs[(i + 1) % len(vs)], colours[i], tail=v)

    def match_rest(vs, a):
        # 3 gives a parallel edge and 5 gives two non-cycle chords.
        mid = (len(vs) - 1) // 2
        for i in range(1, mid + 1):
            st.fixed(vs[i], vs[mid + i], a)

    def private_tail(v, ban, b):
        p, leaf = st.vertex(ban), st.vertex(None)
        st.edge(p, v, b, tail=p)
        e = st.edge(p, leaf, ban, b)
        st.moves.append((e, b))

    def guard(parent, b, partners, *, port_ban=None, prepare=None):
        # Forces colour b on its sole b-permitted boundary edge if the other
        # mutable name is in partners. prepare=c changes seed port c to b.
        interior = sorted(P - partners - {b, port_ban, prepare})
        names = interior[:length]
        if port_ban is not None:
            names[0] = port_ban
        vs = [st.vertex(f) for f in names]
        z = vs[0]
        port = st.edge(parent, z, b if prepare is None else prepare, b)
        if port_ban is None:
            cycle(vs, names)
        else:
            for i, v in enumerate(vs):
                initial = interior[-1] if i == 0 else names[i]
                st.edge(v, vs[(i + 1) % length], initial, tail=v)
            private = st.edge(z, st.vertex(b), port_ban, interior[-1])
            st.moves.append((private, interior[-1]))
        match_rest(vs, b)
        if prepare is not None:
            st.moves.append((port, b))
        for i, v in enumerate(vs):
            for c in sorted(partners - {names[i]}):
                w = st.vertex(b)
                if i == 0 and c == prepare:
                    e = st.edge(w, v, b, c)
                    st.moves.append((e, c))
                else:
                    st.fixed(v, w, c)
            for j in range(k - 1):
                private_tail(v, b, interior[length + j])
        guard_records.append((frozenset(vs), port, b, frozenset(partners)))
        return port

    us = []
    for f in [*range(k + 1), root_label + 1]:
        u = st.vertex(f)
        us.append(u)
        p = r if f == root_label + 1 else u
        st.edge(r, u, st.f[p], tail=p)
    for b in sorted(P - root_colours - {root_label}):
        guard(r, b, root_colours)
    for u in us:
        locks_u = {b: guard(u, b, root_colours) for b in holes[0]}
        for c in sorted(root_colours - {st.f[u]}):
            vs = [st.vertex(f) for f in labels]
            port = st.fixed(u, vs[0], c)
            cycle(vs, labels)
            match_rest(vs, c)
            locks = dict(((u, b), e) for b, e in locks_u.items())
            for i, y in enumerate(vs):
                for b in sorted(P - holes[i] - {labels[i], c}):
                    if b in special:
                        locks[y, b] = guard(y, b, {c}, port_ban=c)
                    else:
                        st.fixed(y, st.vertex(c), b)
                for j in range(k - 1):
                    p = st.vertex(c)
                    old = prep[i][j]
                    st.edge(p, y, old, tail=p)
                    for b in sorted(holes[i]):
                        locks[p, b] = guard(p, b, {c}, prepare=c if b == old else None)
            primary.append((frozenset(vs), port, c, locks))
    return st, r, root_colours, guard_records, primary


def check_odd_blocks(k, gap, length):
    st, r, C, guards, primary = odd_blocks(k, gap, length)
    st.replay()
    P = set(range(st.q))
    delta = max(map(len, st.inc))
    assert len(st.inc[r]) == delta == st.q - gap
    if length == 5:
        assert len(set(tuple(sorted(e)) for e in st.ends)) == len(st.ends)
    else:
        assert len(set(tuple(sorted(e)) for e in st.ends)) < len(st.ends)
    incoming = [Counter() for _ in st.f]
    out = Counter()
    for e, p in enumerate(st.owner):
        if p is not None:
            out[p] += 1
            incoming[st.other(e, p)][st.f[p]] += 1
    assert max(out.values()) == 1
    assert [v for v, counts in enumerate(incoming) if sum(counts.values()) > k] == [r]
    assert max(max(counts.values(), default=0) for counts in incoming) <= k - 1

    def seen(v):
        return {st.final[e] for e in st.inc[v]} - {None}

    def boundary(vs):
        return {e for v in vs for e in st.inc[v] if st.other(e, v) not in vs}

    forced = {}
    for vs, port, b, partners in guards:
        assert len(vs) % 2
        for z in vs:
            assert sum(st.final[e] is None for e in st.inc[z]) == k + 1
            assert b in seen(z) and partners <= seen(z) | {st.f[z]}
        for e in boundary(vs) - {port}:
            assert b in [st.f[w] for w in st.ends[e]]
        assert st.final[port] == b
        forced[port] = partners

    root_locks = {st.final[e]: e for e in st.inc[r] if st.final[e] is not None}
    assert C == P - seen(r) - {st.f[r]}
    required = {}
    for vs, port, c, locks in primary:
        bd = boundary(vs)
        assert len(vs) % 2 and all(c in {st.f[w] for w in st.ends[e]} for e in bd - {port})
        for v in vs:
            assert sum(st.final[e] is None for e in st.inc[v]) == k + 1 and c in seen(v)
            for b in P - seen(v) - {st.f[v]}:
                for e in st.inc[v]:
                    if st.final[e] not in (None, c):
                        continue
                    w = st.other(e, v)
                    if st.f[w] == b:
                        continue
                    lock = locks[w, b]
                    assert w in st.ends[lock] and lock != e
                    assert st.final[lock] == b and c in forced[lock]
        u = next(w for w in st.ends[port] if w not in vs)
        required[u, c] = port

    for pair in combinations(P, 2):
        for c in C.intersection(pair):
            for b, e in root_locks.items():
                if b in pair:
                    assert c in forced[e]
            for e in st.inc[r]:
                if st.final[e] is None:
                    u = st.other(e, r)
                    assert st.f[u] == c or required[u, c] in st.inc[u]
    # Independently complete the whole graph from a palette of Delta+2,
    # using its blocks. This does not start from the fixed partial state.
    blocks = []
    inside = set()
    for vs, *_ in guards + primary:
        es = [e for v in vs for e in st.inc[v] if st.ends[e][0] == v and st.ends[e][1] in vs]
        assert max(sum(v in st.ends[e] for e in es) for v in vs) <= 3
        assert inside.isdisjoint(es)
        inside.update(es)
        blocks.append(es)
    blocks.extend([e] for e in range(len(st.ends)) if e not in inside)
    at_block = [[] for _ in st.f]
    for i, es in enumerate(blocks):
        for v in {v for e in es for v in st.ends[e]}:
            at_block[v].append(i)
    visited = set()
    present = [set() for _ in st.f]
    queue = [r]
    done = {r}
    while queue:
        v = queue.pop()
        for i in at_block[v]:
            if i in visited:
                continue
            visited.add(i)
            es = blocks[i]
            vertices = {x for e in es for x in st.ends[e]}
            assert vertices & done == {v}
            for e in sorted(es, key=lambda e: v not in st.ends[e]):
                x, y0 = st.ends[e]
                name = next(
                    a
                    for a in range(delta + 2)
                    if a not in (st.f[x], st.f[y0])
                    and a not in present[x]
                    and a not in present[y0]
                )
                present[x].add(name)
                present[y0].add(name)
            done.update(vertices)
            queue.extend(vertices - {v})
    assert len(visited) == len(blocks) and all(
        len(row) == len(es) for row, es in zip(present, st.inc)
    )

    # Live three-colour escape into the private leaf of a secondary guard.
    u = st.other(next(e for e in st.inc[r] if st.owner[e] not in (None, r)), r)
    c = min(C - {st.f[u]})
    port = required[u, c]
    y = st.other(port, u)
    p = next(
        st.owner[e] for e in st.inc[y] if st.owner[e] is not None and st.f[st.owner[e]] == c
    )
    vs, _, _, locks = next(t for t in primary if t[1] == port)
    b = next(t for (w, t), edge in locks.items() if w == p and st.seed[edge] == c)
    z = st.other(locks[p, b], p)
    w = next(
        st.owner[e] for e in st.inc[z] if st.owner[e] is not None and st.f[st.owner[e]] == b
    )
    d = next(st.final[e] for e in st.inc[w] if st.final[e] is not None)
    assert len({b, c, d}) == 3

    def kick(h, pivot, name):
        old = next(e for e in st.inc[h] if st.owner[e] == pivot)
        matched = next((e for e in st.inc[pivot] if st.final[e] == name), None)
        assert name not in (st.f[h], st.f[pivot]) and name not in seen(h)
        st.owner[old], st.final[old] = None, name
        if matched is not None:
            st.owner[matched], st.final[matched] = pivot, None
        return matched

    def verify_finish():
        counts = Counter(st.other(e, v) for e, v in enumerate(st.owner) if v is not None)
        assert max(counts.values()) == k
        for v, es in enumerate(st.inc):
            used = [st.final[e] for e in es if st.final[e] is not None]
            assert len(set(used)) == len(used) and st.f[v] not in used
            assert sum(st.owner[e] == v for e in es) <= 1

    saved = st.owner.copy(), st.final.copy()
    for h, pivot, name in [(r, u, c), (y, p, b), (z, w, d)]:
        kick(h, pivot, name)
    verify_finish()
    st.owner, st.final = saved
    spare = min(P - seen(p) - seen(z) - {st.f[p], st.f[z], c, b})
    # Single-edge maximal (b,spare)-component. Both endpoints permit spare.
    st.final[locks[p, b]] = spare
    assert kick(r, u, c) == port and kick(y, p, b) is None
    verify_finish()
    return len(st.f), st.q, len(st.moves)


def blocked_tree(k):
    q = k + 1
    bans = [set()]
    edges, seed = [], []

    def vertex(labels):
        bans.append(set(labels))
        return len(bans) - 1

    def edge(v, w, c):
        edges.append((v, w))
        seed.append(c)

    for a in range(q):
        p = vertex([a])
        edge(p, 0, a)
        for c in set(range(q)) - {a}:
            h = vertex([])
            edge(p, h, c)
            for b in set(range(q)) - {c}:
                edge(vertex((b, c)), h, b)
    state = State(edges, seed, bans, q)
    assert len(edges) == len(bans) - 1
    tested = 0
    for c in range(q):
        for i in state.incoming(0):
            p = state.owner[i]
            if c in bans[p]:
                continue
            j = state.mate(p, c)
            h = state.other(j, p)
            old = state.incoming(h)
            assert len(old) == k and all(c in bans[state.owner[t]] for t in old)
            tested += 1
    j = state.kick(i, next(iter(set(range(q)) - bans[state.owner[i]])))
    h = state.other(j, state.owner[j])
    i = next(i for i in state.incoming(h) if i != j)
    helper = next(iter(set(range(q)) - bans[state.owner[i]]))
    assert state.kick(i, helper) is None and max(state.load().values()) == k
    assert tested == k * (k + 1)
    state.check()
    return tested


def simultaneous(m):
    # h=0, p=1, root=2. Colors 0,1 saturate disjoint groups, helper=2.
    edges, seed = [(1, 2), (1, 0)], [0, 2]
    bans = [set(), {0, 1}, set()]
    for j in range(2 * m):
        b = 3 + j
        edges.append((len(bans), 0))
        seed.append(b)
        bans.append({j // m, b})
    state = State(edges, seed, bans, 3 + 2 * m)
    assert all(max(state.labels(v).values(), default=0) <= m for v in range(len(bans)))
    original = state.incoming(0)
    state.kick(0, 2)
    for i in original:
        after = state.labels(0)
        after.subtract(bans[state.owner[i]])
        assert max(after.values()) > m
    state.check()


def closed_heads(s, k, g, parallel):
    # Simultaneously close *all* initially free colours at *all* full heads.
    m = k + g + 2
    F, edges, seed = [set() for _ in range(m)], [], []
    holes, used = [], [set() for _ in F]
    q = 0

    def leaf(B):
        F.append(set(B))
        return len(F) - 1

    for h in range(m):
        count = k + int(h == 0)
        A = list(range(q, q + count + g))
        q += len(A)
        holes.append(set(A))
        others = [v for v in range(m) if v != h]
        for j in range(count):
            bans = {A[(j + t) % len(A)] for t in range(s)}
            p = leaf(bans)
            edges.append((p, h))
            seed.append(A[j])
            for t, c in enumerate(A):
                if c in bans:
                    continue
                v = others[(j + (0 if parallel else t)) % len(others)]
                assert c not in used[v]
                used[v].add(c)
                edges.append((p, v))
                seed.append(c)
    for h in range(m):
        for c in set(range(q)) - holes[h] - used[h]:
            edges.append((h, leaf([])))
            seed.append(c)
    st = State(edges, seed, F, q)
    inc = [[(st.owner[e], e) for e in st.incoming(h)] for h in range(len(F))]
    mate = st.at
    delta = max(Counter(v for e in edges for v in e).values())
    assert q == delta + g
    assert (len(set(tuple(sorted(e)) for e in edges)) < len(edges)) == parallel
    tested = 0
    path = None
    for h in range(m):
        assert st.old - mate[h].keys() == holes[h]
        for p, e in inc[h]:
            for c in holes[h] - F[p]:
                x = st.other(mate[p][c], p)
                assert x < m and x != h and len(inc[x]) >= k
                tested += 1
                if h == 0 and path is None:
                    t, f = inc[x][0]
                    assert c not in F[t] and c not in mate[t]
                    path = e, c, f
    e, c, f = path
    assert st.kick(e, c) is not None and st.kick(f, c) is None
    assert max(st.load().values()) == k
    st.check()
    return m, tested


def layered_tree(s, k, gap, layers):
    """Plant fresh child heads for both the original holes and arrival color."""
    delta = 2 * (k + gap + s) + 4
    q = delta + gap
    bans, edges, seed, levels = [set()], [], [], {}

    def vertex(names):
        bans.append(set(names))
        return len(bans) - 1

    def edge(u, v, c):
        edges.append((u, v))
        seed.append(c)

    def grow(head, carrier, depth):
        levels[head] = depth
        load = k + (depth == 0)
        holes = sorted(set(range(q)) - {carrier})[: load + gap]
        offers = set(holes)
        if carrier is not None:
            offers.add(carrier)
        for c in sorted(set(range(q)) - offers):
            edge(head, vertex(()), c)
        for pos, tag in enumerate(holes[:load]):
            forbidden = {holes[(pos + i) % len(holes)] for i in range(s)}
            pivot = vertex(forbidden)
            edge(pivot, head, tag)
            if depth < layers:
                for c in sorted(offers - forbidden):
                    child = vertex(())
                    edge(pivot, child, c)
                    grow(child, c, depth + 1)

    grow(0, None, 0)
    st = State(edges, seed, bans, q)
    assert len(edges) + 1 == len(bans) and max(map(len, st.incident)) == delta
    initial = st.load()
    for head, depth in levels.items():
        if depth == layers:
            continue
        offers = st.old - st.at[head].keys()
        # Every head other than the root has exactly one colored edge to its parent site.
        if head:
            parent_edge = st.incident[head][0]
            offers.add(st.colors[parent_edge])
        for e in st.incoming(head):
            pivot = st.owner[e]
            for c in offers - bans[pivot]:
                mate = st.mate(pivot, c)
                assert mate is not None
                nxt = st.other(mate, pivot)
                assert levels[nxt] == depth + 1 and initial[nxt] == k
    head = 0
    for depth in range(layers + 1):
        for e in st.incoming(head):
            pivot = st.owner[e]
            if levels.get(head) != depth or pivot < head:
                continue
            available = st.old - st.at[head].keys() - bans[pivot]
            if available:
                result = st.kick(e, min(available))
                break
        else:
            raise AssertionError("no forward shift")
        if depth < layers:
            assert result is not None
            head = st.other(result, pivot)
        else:
            assert result is None
    assert max(st.load().values()) == k
    st.check()


def distance_tree(s, k, layers):
    # All sites have degree q and forbid one old name. Their blank counts
    # cannot decrease. Boundary heads, potentially underfull, are leaves.
    q = k + 1
    child = [[]]
    depth, parent, parent_colour = [0], [-1], [-1]
    for v, row in enumerate(child):
        if depth[v] == 2 * layers:
            continue
        for c in range(q):
            if c == parent_colour[v]:
                continue
            w = len(child)
            row.append(w)
            child.append([])
            depth.append(depth[v] + 1)
            parent.append(v)
            parent_colour.append(c)

    chosen, inc = {}, Counter()
    for h in range(len(child)):
        if depth[h] % 2 or not child[h]:
            continue
        need = k + int(h == 0) - inc[h]
        assert 0 <= need <= len(child[h])
        for i, w in enumerate(child[h]):
            x = h if i < need else child[w][0]
            chosen[w] = x
            inc[x] += 1
    mates = [dict() for _ in child]
    for w in range(1, len(child)):
        u, c = parent[w], parent_colour[w]
        assert c not in mates[u] and c not in mates[w]
        mates[u][c], mates[w][c] = w, u
    f = {p: next(c for c, x in mates[p].items() if x == h) for p, h in chosen.items()}
    for p, h in chosen.items():
        assert len(mates[p]) == q and len({f[p]}) <= s
        c = f[p]
        del mates[p][c], mates[h][c]
    assert inc[0] == k + 1
    assert all(inc[h] == k for h in range(1, len(child)) if depth[h] % 2 == 0 and child[h])
    assert (
        min(depth[h] for h in range(len(child)) if depth[h] % 2 == 0 and inc[h] < k)
        == 2 * layers
    )
    # A single packet goes strictly down the tree. Every transfer uses two
    # edges, and no Kempe switch anywhere can change the load at a head.
    h, steps = 0, 0
    while child[h]:
        w = next(w for w in child[h] if chosen[w] == h)
        c = min(set(range(q)) - mates[h].keys() - {f[w]})
        x = mates[w][c]
        assert parent[x] == w and depth[x] == depth[h] + 2
        del mates[x][c]
        mates[h][c], mates[w][c] = w, h
        chosen[w] = x
        inc[h] -= 1
        inc[x] += 1
        h, steps = x, steps + 1
    assert steps == layers and max(inc.values()) == k
    return steps


class Wings:
    def __init__(self, C, depth):
        self.C, self.d = C, 3 * C + 4
        self.P = set(range(self.d + C))
        self.F, self.at, self.down = [], [], []
        self.ends, self.col = [], []
        self.edge(self.node(None), self.node(None), None)
        self.A = set(range(C + 1))
        self.B = set(range(C + 1, 2 * C + 2))
        # A closed family of root fan colours; enough successors for a tournament.
        self.S = set(range(C + 1, 3 * C + 4))
        self.fill(0, None, self.A, depth)
        self.fill(1, None, self.B, depth)

    def node(self, f):
        self.F.append(f)
        self.at.append({})
        self.down.append([])
        return len(self.F) - 1

    def edge(self, u, v, c):
        i = len(self.col)
        self.ends.append((u, v))
        self.col.append(c)
        if c is not None:
            self.at[u][c] = self.at[v][c] = i
            self.down[u].append((c, v))
        return i

    def fill(self, v, incoming, missing, depth, fan_site=False):
        if depth == 0:
            return
        outgoing = sorted(self.P - missing - {incoming})
        if fan_site or v == 1:
            outgoing = sorted(set(outgoing) - self.S) + sorted(set(outgoing) & self.S)
        if v == 0:
            outgoing = sorted(self.S) + sorted(set(outgoing) - self.S)
        for i, b in enumerate(outgoing):
            y = self.node(incoming)
            self.edge(v, y, b)
            # Children never mutually miss their sibling's edge colour.
            ring = sorted(self.S) if v == 0 and b in self.S else outgoing
            j = ring.index(b) if ring is not outgoing else i
            absent = {incoming} if incoming is not None else set()
            absent.update(ring[(j + t + 1) % len(ring)] for t in range(self.C - len(absent)))
            self.fill(y, b, absent, depth - 1, v == 0 and b in self.S)

    def other(self, e, x):
        u, v = self.ends[e]
        return v if u == x else u

    def missing(self, v):
        return self.P - self.at[v].keys() - {self.F[v]}

    def path(self, v, a, b):
        # Endpoint-started path. Return edges and the far endpoint gain.
        assert a not in self.at[v] and b in self.at[v]
        out = []
        while b in self.at[v]:
            e = self.at[v][b]
            out.append(e)
            v = self.other(e, v)
            a, b = b, a
        return out, v, b

    def paint(self, e, c):
        old = self.col[e]
        for x in self.ends[e]:
            if old is not None:
                del self.at[x][old]
            if c is not None:
                assert c != self.F[x] and c not in self.at[x]
                self.at[x][c] = e
        self.col[e] = c

    def verify(self):
        for v, row in enumerate(self.at):
            assert self.F[v] not in row and len(row) <= self.d
            assert all(v in self.ends[e] and self.col[e] == c for c, e in row.items())
        for e, c in enumerate(self.col):
            if c is not None:
                assert all(self.at[x][c] == e for x in self.ends[e])

    def fan(self):
        at_root = self.at[0]
        reached = {1}
        frontier = [1]
        appearances = {}
        while frontier:
            v = frontier.pop()
            for c in self.missing(v):
                appearances[c] = appearances.get(c, 0) + 1
                assert c in at_root
                w = self.other(at_root[c], 0)
                if w not in reached:
                    reached.add(w)
                    frontier.append(w)
        return reached, {c for c, t in appearances.items() if t >= 2}

    def closure(self):
        # Ordinary Tashkinov boundary rule with legally missing colours.
        reached, pool = {0, 1}, set()
        pending = deque(reached)
        border = {}
        while pending:
            v = pending.popleft()
            new = self.missing(v) - pool
            pool.update(new)
            for c in new:
                for w in border.pop(c, ()):
                    if w not in reached:
                        reached.add(w)
                        pending.append(w)
            for c, e in self.at[v].items():
                w = self.other(e, v)
                if w in reached:
                    continue
                if c in pool:
                    reached.add(w)
                    pending.append(w)
                else:
                    border.setdefault(c, []).append(w)
        return len(reached)

    def complete(self):
        h, p, e = 0, 1, 0
        steps = 0
        while True:
            c = min(self.missing(h) - {self.F[p]})
            j = self.at[p].get(c)
            if j is not None:
                self.paint(j, None)
            self.paint(e, c)
            steps += 1
            if j is None:
                break
            h, p, e = p, self.other(j, p), j
        self.verify()
        assert None not in self.col
        return steps


def check_wings(C, depth):
    w = Wings(C, depth)
    w.verify()
    fan, repeats = w.fan()
    assert repeats and fan == {1} | {w.other(w.at[0][c], 0) for c in w.S}
    if depth >= 3:
        # The subtrees certify the assertion for arbitrarily many centred rotations.
        for v in fan:
            for a in w.A:
                z = w.other(w.at[v][a], v)
                for b in w.S:
                    assert w.F[z] == b or (b in w.at[z] and w.F[w.other(w.at[z][b], z)] == a)
    attempts = 0
    for c in repeats:
        for a in w.A:
            _, end, gain = w.path(0, a, c)
            assert w.F[end] == gain
            attempts += 1
    # Certify local shielding from the actual incidence arrays at every internal
    # top with two generations below it, in both root wings.
    for v, kids in enumerate(w.down):
        if not kids or not w.down[kids[0][1]]:
            continue
        for b, y in kids:
            for a in w.missing(v):
                if a in w.at[y]:
                    z = w.other(w.at[y][a], y)
                    assert w.F[z] == b
                else:
                    assert w.F[y] == a
        for (a, y), (b, z) in combinations(kids, 2):
            # Either branch stops a legal swap.
            assert (b in w.at[y] and w.F[w.other(w.at[y][b], y)] == a) or (
                a in w.at[z] and w.F[w.other(w.at[z][a], z)] == b
            )
    # Explore each first rotation at u, then every root pair using the
    # resulting fan, including reversals. Count legal rooted swaps.
    legal = tested = direct = 0
    for b in sorted(w.B):
        j = w.at[0][b]
        y = w.other(j, 0)
        w.paint(j, None)
        w.paint(0, b)
        reached, queue, counts = {y}, [y], {}
        while queue:
            x = queue.pop()
            for c in w.missing(x):
                if c not in w.at[0]:
                    direct += 1
                    continue
                counts[c] = counts.get(c, 0) + 1
                n = w.other(w.at[0][c], 0)
                if n not in reached:
                    reached.add(n)
                    queue.append(n)
        for c, freq in counts.items():
            if freq < 2:
                continue
            for a in w.missing(0):
                path, end, gain = w.path(0, a, c)
                tested += 1
                legal += w.F[end] != gain
        w.paint(0, None)
        w.paint(j, b)
    closure = w.closure()
    # Pad every core vertex with the same new incident colour. A proper,
    # connected Tashkinov closure now leaves all the new leaves outside.
    core = len(w.F)
    gamma = max(w.P) + 1
    w.P.add(gamma)
    w.d += 1
    for v in range(core):
        w.edge(v, w.node(None), gamma)
    assert w.closure() == closure == core
    assert direct == legal == 0
    padded_steps = w.complete()
    del w
    original = Wings(C, depth)
    steps = original.complete()
    assert steps == padded_steps
    return attempts, tested, steps


def frozen_witness(graph, root, c, k):
    """Breadth-first search in the initial matching, then try each step live."""
    bans = [set() if a is None else {a} for a in graph.f]
    owners = {e: v for e, v in enumerate(graph.owner) if v is not None}
    state = State.from_partial(graph.ends, graph.final, owners, bans, graph.q)
    loads = state.load()
    assert c not in state.at[root] and c not in bans[root]
    queue = deque([root])
    parent = {root: None}
    last = None
    while queue and last is None:
        h = queue.popleft()
        for e in state.incoming(h):
            p = state.owner[e]
            if c in state.bans[p] or c in state.bans[h]:
                continue
            mate = state.mate(p, c)
            x = None if mate is None else state.other(mate, p)
            if x is None or loads[x] < k:
                last = (h, e, x)
                break
            if x not in parent:
                parent[x] = (h, e, x)
                queue.append(x)
    assert last is not None
    path = [last]
    while parent[path[-1][0]] is not None:
        path.append(parent[path[-1][0]])
    for step, (h, e, x) in enumerate(reversed(path), 1):
        if e not in state.owner or state.other(e, state.owner[e]) != h or c in state.at[h]:
            return len(path), step
        p = state.owner[e]
        mate = state.mate(p, c)
        destination = None if mate is None else state.other(mate, p)
        if x != destination:
            return len(path), step
        state.kick(e, c)
    raise AssertionError("the frozen walk replayed to a discharge")


def run():
    rows = [
        (1, 2, 1, 170, 7, [1, 4], 36),
        (1, 3, 2, 37502, 78, [1, 5, 9], 7200),
        (1, 3, 3, 5309778, 680, [1, 5, 9, 13], None),
        (2, 6, 1, 1697, 16, [1, 8], 0),
        (2, 6, 3, 237552661, 4060, [1, 8, 15, 22], None),
    ]
    for s, k, m, expected_n, expected_sets, expected_path, prep in rows:
        tree = GateTree(s, k, m)
        (n, _, _), supports, path = tree.certify()
        assert (n, supports, path) == (expected_n, expected_sets, expected_path)
        assert tree.exact_supports(path) == supports
        if prep is not None:
            assert tree.expand() == (n, prep)
        print(
            f"  tree ({s},{k},{m}): q={len(tree.names)}, |V|={n}, supports={supports}, "
            f"escape={path}, expanded preparation={prep if prep is not None else 'compressed'}"
        )
    for k, gap, length, n, q in [
        (2, 0, 3, 2687, 25),
        (2, 0, 5, 10145, 31),
        (3, 0, 5, 44966, 38),
        (3, 2, 3, 30702, 40),
    ]:
        size, palette, _ = check_odd_blocks(k, gap, length)
        assert (size, palette) == (n, q)
        print(
            f"  odd blocks k={k}, slack={gap}, cycle={length}: |V|={size}, {q * (q - 1) // 2} pairs obstructed"
        )
    for k, length, expected in [(2, 3, (3, 3)), (3, 5, (6, 4))]:
        graph, root, names, _, _ = odd_blocks(k, 0, length)
        witness = frozen_witness(graph, root, min(names), k)
        assert witness == expected
        print(f"  frozen walk k={k}: length {witness[0]}, first invalid kick {witness[1]}")
        del graph
    layered_tree(2, 4, 0, 2)
    layered_tree(2, 4, 6, 1)
    for m in (1, 2, 5):
        simultaneous(m)
    for k in (2, 4, 8):
        assert blocked_tree(k) == (k + 1) * k
    for s, k, layers in [(1, 3, 4), (2, 6, 3)]:
        assert distance_tree(s, k, layers) == layers
    for s, k, g, offers in [
        (1, 3, 0, 36),
        (2, 6, 0, 203),
        (2, 4, 6, 397),
        (2, 4, 8, 575),
        (2, 4, 12, 1027),
    ]:
        for parallel in (False, True):
            assert closed_heads(s, k, g, parallel) == (k + g + 2, offers)
        print(f"  closed heads ({s},{k},{g}): {offers} initial choices, two-kick escape")
    for c, depth, expected in [
        (3, 4, (36, 144, 5)),
        (5, 3, (78, 468, 4)),
        (6, 3, (105, 735, 4)),
        (8, 3, (171, 1539, 4)),
    ]:
        row = check_wings(c, depth)
        assert row == expected
        print(
            f"  fans C={c}, depth={depth}: {row[0]} pairs, 0/{row[1]} after a rotation, "
            f"{row[2]} shifts including the fill"
        )


if __name__ == "__main__":
    run()
