"""Edge identities, named palettes and legal moves used by the finite checks."""

from collections import Counter


def verify_coloring(edges, colors, bans, palette=None):
    """Check completeness, properness and both endpoint restrictions."""
    assert len(edges) == len(colors)
    used = [set(names) for names in bans]
    for (u, v), color in zip(edges, colors):
        assert u != v and color is not None
        assert palette is None or color in palette
        assert color not in used[u] and color not in used[v]
        used[u].add(color)
        used[v].add(color)


class State:
    """A partial coloring with a pivot (owner) for each blank edge.

    A color map at each vertex indexes its current matching edges. Endpoint
    order breaks ties during seed erasure. All edge indices survive transfers.
    """

    def __init__(self, edges, seed, bans, q):
        assert all(0 <= c < q for c in seed)
        verify_coloring(edges, seed, [() for _ in bans])
        self.edges = list(edges)
        self.bans = [set(f) for f in bans]
        self.old = set(range(q))
        self.colors = list(seed)
        self.owner = {}
        for e, ends in enumerate(self.edges):
            for v in ends:
                if seed[e] in self.bans[v]:
                    self.owner[e] = v
                    self.colors[e] = None
                    break
        self._index()

    @classmethod
    def from_partial(cls, edges, colors, owners, bans, q):
        state = cls.__new__(cls)
        state.edges = list(edges)
        state.bans = [set(f) for f in bans]
        state.old = set(range(q))
        state.colors = list(colors)
        state.owner = dict(owners)
        state._index()
        return state

    def _index(self):
        self.at = [{} for _ in self.bans]
        self.incident = [[] for _ in self.bans]
        for e, (u, v) in enumerate(self.edges):
            for w in (u, v):
                self.incident[w].append(e)
                if self.colors[e] is not None:
                    self.at[w][self.colors[e]] = e
        self.check()

    def other(self, edge, vertex):
        u, v = self.edges[edge]
        assert vertex in (u, v)
        return v if vertex == u else u

    def incoming(self, head):
        return [e for e in self.incident[head] if e in self.owner and self.owner[e] != head]

    def mate(self, vertex, color):
        return self.at[vertex].get(color)

    def load(self):
        return Counter(self.other(e, p) for e, p in self.owner.items())

    def labels(self, head):
        return Counter(c for e in self.incoming(head) for c in self.bans[self.owner[e]])

    def kick(self, edge, color):
        """Color a blank from its head and return the displaced edge, if any."""
        pivot = self.owner[edge]
        head = self.other(edge, pivot)
        assert self.colors[edge] is None and color in self.old
        assert color not in self.bans[pivot] and color not in self.bans[head]
        assert color not in self.at[head]
        displaced = self.at[pivot].get(color)
        if displaced is not None:
            destination = self.other(displaced, pivot)
            assert self.colors[displaced] == color and displaced not in self.owner
            del self.at[destination][color]
            self.colors[displaced] = None
            self.owner[displaced] = pivot
        self.colors[edge] = color
        del self.owner[edge]
        self.at[pivot][color] = self.at[head][color] = edge
        return displaced

    def check(self):
        reconstructed = [{} for _ in self.bans]
        assert len(self.colors) == len(self.edges)
        assert set(self.owner) == {e for e, c in enumerate(self.colors) if c is None}
        for e, ((u, v), color) in enumerate(zip(self.edges, self.colors)):
            assert u != v
            if color is None:
                assert self.owner[e] in (u, v)
            else:
                assert color in self.old
                for w in (u, v):
                    assert color not in reconstructed[w] and color not in self.bans[w]
                    reconstructed[w][color] = e
        assert reconstructed == self.at
