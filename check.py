#!/usr/bin/env python3
"""Independent, standard-library checks for the seed and selected larger graphs."""
from itertools import product, permutations
from pathlib import Path
import re

ROWS = ((0, 1, 2, 3, 4), (0, 3, 4), (0, 2), (0, 1), (3, 5), (4,))
BASE = frozenset((a, b) for a, row in enumerate(ROWS) for b in row)


def source_data():
    text = (Path(__file__).parent / "C8" / "Seed.lean").read_text(encoding="utf-8-sig")
    literal = text.split("def H15 : Edges :=", 1)[1].split("theorem", 1)[0]
    edges = [tuple(map(int, x)) for x in re.findall(r"\((\d+),\s*(\d+)\)", literal)]
    matches = re.findall(
        r"theorem h15_path_(\d+)_(\d+) : Path H15 \d+ \d+ := by\s+apply checkedPath([ \d]+)",
        text,
    )
    paths = {(int(a), int(b)): tuple(map(int, p.split())) for a, b, p in matches}
    assert len(edges) == 15 == len(set(edges)) and set(edges) == BASE
    assert len(matches) == len(paths) == 21
    return paths


def edges_for(n, m):
    assert n >= 6 and m >= 6
    return BASE | {(a, 4) for a in range(6, n)} | {(4, b) for b in range(6, m)}


def adjacency(n, m, edges):
    g = [set() for _ in range(n + m)]
    for a, b in edges:
        assert 0 <= a < n and 0 <= b < m
        g[a].add(n + b)
        g[n + b].add(a)
    return g


def path_of_length(g, x, y, length):
    """Fixed-endpoint DFS; endpoint may be visited only on the last step."""
    def go(at, seen, left):
        if left == 0:
            return at == y
        return any(
            go(z, seen | (1 << z), left - 1)
            for z in g[at]
            if not (seen >> z & 1) and (z != y or left == 1)
        )
    return go(x, 1 << x, length)


def audit_graph(n, m):
    edges = edges_for(n, m)
    g = adjacency(n, m, edges)
    assert len(edges) == n + m + 3
    # Spanning model includes all vertices; independently check connectivity.
    seen, todo = {0}, [0]
    while todo:
        at = todo.pop()
        for v in g[at] - seen:
            seen.add(v)
            todo.append(v)
    assert len(seen) == n + m
    # For an existing edge, a simple seven-edge endpoint path closes a C8.
    # For a missing edge, the same computation certifies saturation.
    for a, b in product(range(n), range(m)):
        assert path_of_length(g, a, n + b, 7) == ((a, b) not in edges), (n, m, a, b)
    return len(edges)


def audit_structure():
    g = adjacency(6, 6, BASE)
    for a, b in ((4, 3), (4, 5), (5, 4)):
        x, y = a, 6 + b
        seen, todo = {x}, [x]
        while todo:
            u = todo.pop()
            for v in g[u] - seen:
                if {u, v} != {x, y}:
                    seen.add(v)
                    todo.append(v)
        assert y not in seen
    # Brute cycle edge-set check independent of the endpoint DFS and Lean argument.
    # Canonical rotation puts the least left vertex first; reverse duplicates
    # disappear in the set. This checks every simple alternating eight-cycle.
    cycles = set()
    for a, b, c, d in permutations(range(6), 4):
        if a != min(a, b, c, d):
            continue
        for p, q, r, s in permutations(range(6), 4):
            e = frozenset(((a,p), (b,p), (b,q), (c,q), (c,r), (d,r), (d,s), (a,s)))
            assert not e <= BASE
            cycles.add(e)
    assert len(cycles) == 16200


def audit_witnesses():
    paths = source_data()
    assert paths.keys() == set(product(range(6), repeat=2)) - BASE
    for (a, b), t in paths.items():
        assert len(t) == 8 and t[0] == a and t[-1] == b
        assert all(0 <= v < 6 for v in t)
        assert len(set(t[::2])) == len(set(t[1::2])) == 4
        for i in range(7):
            assert (t[i], t[i+1])[::(-1 if i % 2 else 1)] in BASE



ROWS10 = ((0, 4, 6), (2, 4), (0, 3, 6), (0, 5, 6), (0, 1, 6), (5,),
          (0, 1, 3, 4, 5, 6))
BASE10 = frozenset((a, b) for a, row in enumerate(ROWS10) for b in row)


def audit_c10_source():
    text = (Path(__file__).parent / "C10" / "Seed.lean").read_text(encoding="utf-8-sig")
    literal = text.split("def H21 : Edges :=", 1)[1].split("theorem", 1)[0]
    edges = [tuple(map(int, x)) for x in re.findall(r"\((\d+),\s*(\d+)\)", literal)]
    matches = re.findall(
        r"theorem h21_path_(\d+)_(\d+) : Path H21 \d+ \d+ := by\s+apply checkedPath([ \d]+)",
        text,
    )
    paths = {(int(a), int(b)): tuple(map(int, p.split())) for a, b, p in matches}
    assert len(edges) == 21 == len(set(edges)) and set(edges) == BASE10
    assert len(matches) == len(paths) == 28
    assert paths.keys() == set(product(range(7), repeat=2)) - BASE10
    for (a, b), t in paths.items():
        assert len(t) == 10 and t[0] == a and t[-1] == b
        assert all(0 <= v < 7 for v in t)
        assert len(set(t[::2])) == len(set(t[1::2])) == 5
        for i in range(9):
            assert (t[i], t[i+1])[::(-1 if i % 2 else 1)] in BASE10
    assert ROWS10[5] == (5,)
    assert tuple(a for a, row in enumerate(ROWS10) if 2 in row) == (1,)


def audit_c10_graph(n, m):
    assert n >= 7 and m >= 7
    edges = BASE10 | {(a, 5) for a in range(7, n)} | {(1, b) for b in range(7, m)}
    g = adjacency(n, m, edges)
    assert len(edges) == n + m + 7
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for v in g[x] - seen:
            seen.add(v)
            todo.append(v)
    assert len(seen) == n + m
    # An existing crossing edge closes a C10 exactly when a simple P10
    # joins its endpoints in the graph. A missing edge uses the same test.
    for a, b in product(range(n), range(m)):
        assert path_of_length(g, a, n + b, 9) == ((a, b) not in edges), (n, m, a, b)
    return len(edges)


if __name__ == "__main__":
    audit_structure()
    audit_witnesses()
    print("Seed: 15 edges, 3 bridges, 16,200 host cycle masks checked, 21 explicit paths.")
    for n, m in ((6, 6), (7, 6), (6, 7), (7, 7), (9, 8), (12, 16)):
        print(f"K_{{{n},{m}}}: {audit_graph(n,m)} edges; all crossing pairs checked.")
    # This optional check concerns only the leaf-extended seed, not all K_{7,7}.
    edges = edges_for(7, 7)
    g = adjacency(7, 7, edges)
    assert not any(path_of_length(g, a, 7 + b, 9) for a, b in edges)
    c10_misses = {
        (a, b) for a, b in product(range(7), repeat=2)
        if (a, b) not in edges and not path_of_length(g, a, 7 + b, 9)
    }
    assert len(c10_misses) == 18 and (0, 5) in c10_misses
    print("C10 scope check: the K_{7,7} leaf extension is not C10-saturated (18 failed pairs).")
    audit_c10_source()
    print("C10 seed: 21 edges, both leaves, 28 explicit paths.")
    for n, m in ((7, 7), (8, 7), (7, 8), (8, 8), (9, 10), (12, 16)):
        print(f"C10 K_{{{n},{m}}}: {audit_c10_graph(n,m)} edges; all crossing pairs checked.")
    print("Independent verification passed.")