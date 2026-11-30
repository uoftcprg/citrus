#!/usr/bin/env python3
"""Synthetic benchmark families: symmetric combinatorial problems whose natural
statement contains cardinality constraints, written to CNF with the standard
PySAT encodings (pysat.card.CardEnc).

Every instance has a status known from mathematics, not from a solver, so the
family doubles as a soundness test for the symmetry-breaking pipelines.

    gen.py list                         families and their parameters
    gen.py <family> <params..> <enc>    write one instance to stdout
    gen.py suite <dir>                  write the benchmark suite (see SUITE)
    gen.py suite-gbd <dir>              write the second suite (see SUITE_GBD)
    gen.py suite-order <dir>            the parameter sets of both suites whose constraints are
                                        all at-most-one, in the order encoding (see ORDER_FAMILIES)
                                        (instances that are already there are left alone)

Encodings: seqcounter totalizer kmtotalizer cardnetwrk sortnetwrk mtotalizer
           (any bound), pairwise ladder bitwise (at-most-one only), and
           direct: no auxiliary variable, one clause per smallest violating set
           (for at-most-one the pairwise encoding). `none` for the families
           without a cardinality constraint (tseitin).
           order is PySAT's ladder under the name the SAT literature gives it
           for multivalued variables: at most one of x1..xn becomes exactly
           one of x1..xn and a slack variable, with order variables
           y1 >= y2 >= ... (yi: the true one comes after position i) and
           xi <-> y(i-1) & -yi. It exists for at-most-one only; for larger
           bounds the order-encoded partial sums are the sequential counter
           (a chain) or the totalizer (a tree).

The second group of families (SUITE_GBD) is modelled on families of the Global
Benchmark Database (benchmark-database.de): sgen, tseitin-formulas,
long-learned-clauses (Markstrom's even-colouring and perfect-matching
instances), coloring and scheduling. The instances are generated here, on
symmetric structures and with a status that follows from a counting argument,
so that each has its cardinality constraints in oracle.knf.
"""
from __future__ import annotations

import collections
import itertools
import math
import random
import sys
from pathlib import Path

from pysat.card import CardEnc, EncType

ENC = {
    'pairwise': EncType.pairwise, 'seqcounter': EncType.seqcounter,
    'sortnetwrk': EncType.sortnetwrk, 'cardnetwrk': EncType.cardnetwrk,
    'bitwise': EncType.bitwise, 'ladder': EncType.ladder,
    'totalizer': EncType.totalizer, 'mtotalizer': EncType.mtotalizer,
    'kmtotalizer': EncType.kmtotalizer,
    'order': EncType.ladder,
}


class Formula:
    """Clause list with a running top variable id for auxiliary variables."""

    def __init__(self, nvars, enc):
        self.nprob = nvars          # problem variables are 1..nprob
        self.top = nvars
        self.enc = enc
        self.clauses = []           # the CNF
        self.plain = []             # clauses stated directly by the problem
        self.klauses = []           # (bound, lits): at least `bound` of lits are true
        self.ncard = 0              # cardinality constraints that needed an encoding

    def add(self, lits):
        lits = list(lits)
        self.clauses.append(lits)
        self.plain.append(lits)

    def card(self, kind, lits, bound):
        """kind in atmost / atleast / equals; bound on the number of true lits."""
        lits = list(lits)
        n = len(lits)
        if kind == 'equals':
            self.card('atleast', lits, bound)
            self.card('atmost', lits, bound)
            return
        if kind == 'atleast' and bound <= 0 or kind == 'atmost' and bound >= n:
            return
        if kind == 'atleast' and bound == 1:
            self.add(lits)
            return
        if kind == 'atmost' and bound == n - 1:
            self.add([-l for l in lits])
            return
        if kind == 'atmost':
            self.klauses.append((n - bound, [-l for l in lits]))
        else:
            self.klauses.append((bound, lits))
        self.ncard += 1
        if self.enc == 'direct':
            # no auxiliary variable: forbid every smallest violating set
            if kind == 'atmost':
                self.clauses.extend([-l for l in S] for S in itertools.combinations(lits, bound + 1))
            else:
                self.clauses.extend(list(S) for S in itertools.combinations(lits, n - bound + 1))
            return
        fn = CardEnc.atmost if kind == 'atmost' else CardEnc.atleast
        cnf = fn(lits=lits, bound=bound, top_id=self.top, encoding=ENC[self.enc])
        self.top = max(self.top, cnf.nv)
        self.clauses.extend(list(c) for c in cnf.clauses)

    def knf(self, comments=()):
        """The problem as stated, cardinality constraints kept as klauses. The
        header keeps the CNF's variable count so that tools adding auxiliary
        variables never reuse an id of the CNF encoding."""
        out = [f'c {c}' for c in comments]
        out.append(f'p knf {self.top} {len(self.plain) + len(self.klauses)}')
        out.extend(f'k {b} ' + ' '.join(map(str, ls)) + ' 0' for b, ls in self.klauses)
        out.extend(' '.join(map(str, c)) + ' 0' for c in self.plain)
        return '\n'.join(out) + '\n'

    def dimacs(self, comments=()):
        out = [f'c {c}' for c in comments]
        out.append(f'p cnf {self.top} {len(self.clauses)}')
        out.extend(' '.join(map(str, c)) + ' 0' for c in self.clauses)
        return '\n'.join(out) + '\n'


# --------------------------------------------------------------------------
# graphs
# --------------------------------------------------------------------------
def hypercube(n):
    V = list(range(1 << n))
    return V, [(u, u ^ (1 << i)) for u in V for i in range(n) if u < u ^ (1 << i)]


def kneser(n, k):
    V = list(itertools.combinations(range(n), k))
    return V, [(a, b) for a, b in itertools.combinations(V, 2) if not set(a) & set(b)]


def hamming_conflict(n, d):
    """Words of length n; edge when Hamming distance is in 1..d-1."""
    V = list(range(1 << n))
    return V, [(u, v) for u, v in itertools.combinations(V, 2) if bin(u ^ v).count('1') < d]


def rook(n, m=None):
    m = m or n
    V = [(i, j) for i in range(n) for j in range(m)]
    return V, [(a, b) for a, b in itertools.combinations(V, 2) if a[0] == b[0] or a[1] == b[1]]


def king_torus(n):
    V = [(i, j) for i in range(n) for j in range(n)]
    E = set()
    for i, j in V:
        for di in (-1, 0, 1):
            for dj in (-1, 0, 1):
                if (di, dj) != (0, 0):
                    u, w = (i, j), ((i + di) % n, (j + dj) % n)
                    if u != w:
                        E.add((min(u, w), max(u, w)))
    return V, sorted(E)


def queen(n):
    V = [(i, j) for i in range(n) for j in range(n)]
    return V, [(a, b) for a, b in itertools.combinations(V, 2)
               if a[0] == b[0] or a[1] == b[1] or abs(a[0] - b[0]) == abs(a[1] - b[1])]


def cycle_power(n, p):
    V = list(range(n))
    return V, sorted({(min(u, (u + d) % n), max(u, (u + d) % n)) for u in V for d in range(1, p + 1)})


def lattice(kind, k, l):
    """'torus': k x l grid with wrap-around (4-regular); 'tri': the same plus one
    diagonal per cell (6-regular); 'grid': k x l grid without wrap-around.
    The two tori need k, l >= 3 and are vertex-transitive."""
    steps = {'torus': [(1, 0), (0, 1)], 'tri': [(1, 0), (0, 1), (1, 1)], 'grid': [(1, 0), (0, 1)]}[kind]
    V = [(i, j) for i in range(k) for j in range(l)]
    E = set()
    for i, j in V:
        for di, dj in steps:
            if kind == 'grid':
                w = (i + di, j + dj)
                if w[0] >= k or w[1] >= l:
                    continue
            else:
                w = ((i + di) % k, (j + dj) % l)
            E.add((min((i, j), w), max((i, j), w)))
    E = sorted(E)
    if kind != 'grid':
        deg = collections.Counter(v for e in E for v in e)
        assert set(deg.values()) == {2 * len(steps)}, 'k and l must be at least 3'
    return V, E


def incident(V, E):
    """Edge variables (1-based index into E) at every vertex."""
    inc = {v: [] for v in V}
    for n, (u, w) in enumerate(E):
        inc[u].append(n + 1)
        inc[w].append(n + 1)
    return inc


def mycielski(n):
    """Mycielski graph with chromatic number n (n = 2: one edge; 3: C5; 4: Groetzsch). Triangle-free."""
    V, E = [0, 1], [(0, 1)]
    for _ in range(n - 2):
        m = len(V)
        E = E + [(u, m + w) for u, w in E] + [(w, m + u) for u, w in E] + [(m + i, 2 * m) for i in range(m)]
        V = list(range(2 * m + 1))
    return V, E


# --------------------------------------------------------------------------
# families.  Each returns (Formula, status, description)
# --------------------------------------------------------------------------
def php(m, n, enc):
    """m pigeons, n holes: every pigeon in a hole (clause), at most one pigeon per hole."""
    f = Formula(m * n, enc)
    x = lambda i, j: i * n + j + 1
    for i in range(m):
        f.add(x(i, j) for j in range(n))
    for j in range(n):
        f.card('atmost', [x(i, j) for i in range(m)], 1)
    return f, 'UNSAT' if m > n else 'SAT', f'pigeonhole {m} pigeons / {n} holes'


def cardmatrix(m, n, r, c, enc):
    """m x n 0/1 matrix, every row sum >= r, every column sum <= c.
    Satisfiable iff m*r <= n*c (and r <= n). Generalises PHP (r = c = 1) so that
    rows *and* columns carry genuine cardinality constraints."""
    f = Formula(m * n, enc)
    x = lambda i, j: i * n + j + 1
    for i in range(m):
        f.card('atleast', [x(i, j) for j in range(n)], r)
    for j in range(n):
        f.card('atmost', [x(i, j) for i in range(m)], c)
    sat = m * r <= n * c and r <= n
    return f, 'SAT' if sat else 'UNSAT', f'{m}x{n} matrix, row sums >= {r}, column sums <= {c}'


def _graph_card(V, E, enc, kind, k, clause_of):
    idx = {v: i + 1 for i, v in enumerate(V)}
    f = Formula(len(V), enc)
    for c in clause_of(V, E, idx):
        f.add(c)
    f.card(kind, [idx[v] for v in V], k)
    return f


def _dom_clauses(V, E, idx):
    nb = {v: [v] for v in V}
    for u, w in E:
        nb[u].append(w)
        nb[w].append(u)
    return [[idx[u] for u in nb[v]] for v in V]


GRAPHS = {
    'cube': (hypercube, {'dom': {4: 4, 5: 7, 6: 12, 7: 16, 8: 32}}),
    'rook': (rook, {'dom': None}),          # domination number of K_n x K_n is n
    'king': (king_torus, {'dom': None}),    # torus king graph, n = 3q: q*q
    'queen': (queen, {'dom': {5: 3, 6: 3, 7: 4, 8: 5, 9: 5, 10: 5, 11: 5, 12: 6}}),
}


def domset(graph, n, k, enc):
    """Dominating set of size <= k: one clause per closed neighbourhood plus a
    single global at-most-k constraint. cube = covering codes K(n,1)."""
    build, known = GRAPHS[graph]
    V, E = build(n)
    if graph == 'rook':
        opt = n
    elif graph == 'king':
        opt = math.ceil(n / 3) ** 2 if n % 3 == 0 else None
    else:
        opt = known['dom'].get(n)
    f = _graph_card(V, E, enc, 'atmost', k, _dom_clauses)
    status = None if opt is None else ('SAT' if k >= opt else 'UNSAT')
    return f, status, f'dominating set of {graph}({n}) with <= {k} vertices (optimum {opt})'


def code(n, d, k, enc):
    """Binary code of length n, minimum distance d, at least k words:
    binary conflict clauses plus one global at-least-k constraint."""
    A = {(5, 3): 4, (6, 3): 8, (7, 3): 16, (8, 3): 20, (9, 3): 40,
         (6, 4): 4, (7, 4): 8, (8, 4): 16, (9, 4): 20, (10, 4): 40, (8, 5): 4, (9, 5): 6, (10, 5): 12}
    V, E = hamming_conflict(n, d)
    f = _graph_card(V, E, enc, 'atleast', k,
                    lambda V, E, idx: [[-idx[u], -idx[w]] for u, w in E])
    opt = A.get((n, d))
    status = None if opt is None else ('SAT' if k <= opt else 'UNSAT')
    return f, status, f'binary code length {n}, distance {d}, >= {k} words (A(n,d) = {opt})'


def ekr(n, k, size, enc):
    """Intersecting family of k-subsets of [n] with >= size members
    (independent set in the Kneser graph). Erdos-Ko-Rado: max = C(n-1,k-1)."""
    V, E = kneser(n, k)
    f = _graph_card(V, E, enc, 'atleast', size,
                    lambda V, E, idx: [[-idx[u], -idx[w]] for u, w in E])
    opt = math.comb(n - 1, k - 1) if n >= 2 * k else math.comb(n, k)
    return f, 'SAT' if size <= opt else 'UNSAT', f'intersecting family of {k}-subsets of [{n}], >= {size} sets (max {opt})'


def vcover(graph, n, p, k, enc):
    """Vertex cover of size <= k: edge clauses plus one global at-most-k."""
    if graph == 'kneser':
        V, E = kneser(n, p)
        opt = math.comb(n, p) - math.comb(n - 1, p - 1)
    elif graph == 'cube':
        V, E = hypercube(n)
        opt = 1 << (n - 1)
    elif graph == 'cpow':
        V, E = cycle_power(n, p)
        opt = n - n // (p + 1)
    else:
        raise ValueError(graph)
    f = _graph_card(V, E, enc, 'atmost', k, lambda V, E, idx: [[idx[u], idx[w]] for u, w in E])
    return f, 'SAT' if k >= opt else 'UNSAT', f'vertex cover of {graph}({n},{p}) with <= {k} vertices (optimum {opt})'


def covering(v, k, t, b, enc):
    """Covering design C(v,k,t) with <= b blocks: every t-subset lies in a chosen k-subset."""
    C = {(6, 3, 2): 6, (7, 3, 2): 7, (8, 3, 2): 11, (9, 3, 2): 12, (10, 3, 2): 17, (11, 3, 2): 19,
         (7, 4, 2): 5, (8, 4, 2): 6, (9, 4, 2): 8, (10, 4, 2): 9, (11, 4, 2): 11, (12, 4, 2): 12, (13, 4, 2): 13,
         (7, 4, 3): 12, (8, 4, 3): 14, (9, 4, 3): 25, (8, 5, 3): 8, (9, 5, 3): 12, (10, 5, 3): 17}
    blocks = list(itertools.combinations(range(v), k))
    idx = {B: i + 1 for i, B in enumerate(blocks)}
    f = Formula(len(blocks), enc)
    for T in itertools.combinations(range(v), t):
        f.add(idx[B] for B in blocks if set(T) <= set(B))
    f.card('atmost', list(idx.values()), b)
    opt = C.get((v, k, t))
    status = None if opt is None else ('SAT' if b >= opt else 'UNSAT')
    return f, status, f'covering design C({v},{k},{t}) with <= {b} blocks (optimum {opt})'


def turan(n, r, edges, enc):
    """Graph on n vertices without K_r and with >= edges edges (Turan's theorem)."""
    pairs = list(itertools.combinations(range(n), 2))
    idx = {p: i + 1 for i, p in enumerate(pairs)}
    f = Formula(len(pairs), enc)
    for S in itertools.combinations(range(n), r):
        f.add(-idx[p] for p in itertools.combinations(S, 2))
    f.card('atleast', list(idx.values()), edges)
    q, s = divmod(n, r - 1)
    opt = (n * n - s * (q + 1) ** 2 - (r - 1 - s) * q * q) // 2
    return f, 'SAT' if edges <= opt else 'UNSAT', f'K{r}-free graph on {n} vertices with >= {edges} edges (Turan number {opt})'


def zarank(m, n, ones, enc):
    """m x n 0/1 matrix without an all-ones 2x2 submatrix and with >= ones ones."""
    Z = {(4, 4): 9, (5, 5): 12, (6, 6): 16, (7, 7): 21, (8, 8): 24, (9, 9): 29, (10, 10): 34,
         (4, 5): 10, (5, 6): 14, (6, 7): 18, (7, 8): 22, (5, 7): 15, (6, 8): 19}
    f = Formula(m * n, enc)
    x = lambda i, j: i * n + j + 1
    for i, i2 in itertools.combinations(range(m), 2):
        for j, j2 in itertools.combinations(range(n), 2):
            f.add([-x(i, j), -x(i, j2), -x(i2, j), -x(i2, j2)])
    f.card('atleast', [x(i, j) for i in range(m) for j in range(n)], ones)
    opt = Z.get((m, n)) or Z.get((n, m))
    status = None if opt is None else ('SAT' if ones <= opt else 'UNSAT')
    return f, status, f'{m}x{n} matrix with no 2x2 all-ones block and >= {ones} ones (Zarankiewicz {opt})'


def capset(n, size, enc):
    """Cap set in AG(n,3): >= size points, no three on a line."""
    CAP = {2: 4, 3: 9, 4: 20, 5: 45}
    pts = list(itertools.product(range(3), repeat=n))
    idx = {p: i + 1 for i, p in enumerate(pts)}
    f = Formula(len(pts), enc)
    seen = set()
    for a, b in itertools.combinations(pts, 2):
        c = tuple((-x - y) % 3 for x, y in zip(a, b))
        line = tuple(sorted((a, b, c)))
        if line not in seen:
            seen.add(line)
            f.add(-idx[p] for p in line)
    f.card('atleast', list(idx.values()), size)
    opt = CAP.get(n)
    return f, 'SAT' if size <= opt else 'UNSAT', f'cap set in AG({n},3) with >= {size} points (max {opt})'


def bibd(v, b, r, k, lam, enc):
    """(v,b,r,k,lambda) balanced incomplete block design as a v x b incidence
    matrix: row sums r, column sums k, any two rows share exactly lambda ones."""
    f = Formula(v * b, enc)
    x = lambda i, j: i * b + j + 1
    # product variables z = x[i][j] & x[i2][j]; all allocated before any
    # encoding so that "problem variables" stay a prefix 1..nprob
    pairs = list(itertools.combinations(range(v), 2))
    z = {(i, i2, j): v * b + n * b + j + 1 for n, (i, i2) in enumerate(pairs) for j in range(b)}
    f.nprob = f.top = v * b + len(pairs) * b
    for (i, i2, j), zv in z.items():
        f.add([-zv, x(i, j)])
        f.add([-zv, x(i2, j)])
        f.add([zv, -x(i, j), -x(i2, j)])
    for i in range(v):
        f.card('equals', [x(i, j) for j in range(b)], r)
    for j in range(b):
        f.card('equals', [x(i, j) for i in range(v)], k)
    for i, i2 in pairs:
        f.card('equals', [z[i, i2, j] for j in range(b)], lam)
    return f, None, f'BIBD({v},{b},{r},{k},{lam})'


# --------------------------------------------------------------------------
# families modelled on families of the Global Benchmark Database
# --------------------------------------------------------------------------
def sgen_groups(n, seed):
    """Two splits of 0..n-1 into groups of 4 (one of 5 when n = 4g + 1). The first
    is consecutive blocks. The second comes from a seeded local search that keeps
    the variables of a block apart and lets two groups meet as few common blocks
    as possible (sgen1 spreads its second split by simulated annealing)."""
    g = n // 4
    sizes = [4] * (g - 1) + [4 + n % 4]
    first, pos = [], 0
    for s in sizes:
        first.append(list(range(pos, pos + s)))
        pos += s
    block = {v: b for b, grp in enumerate(first) for v in grp}
    rng = random.Random(seed)
    perm = list(range(n))
    rng.shuffle(perm)

    def groups():
        out, pos = [], 0
        for s in sizes:
            out.append(perm[pos:pos + s])
            pos += s
        return out

    def cost():
        blocks = [[block[v] for v in grp] for grp in groups()]
        same = sum(len(b) - len(set(b)) for b in blocks)
        sets = [set(b) for b in blocks]
        shared = sum(max(0, len(a & b) - 1) for a, b in itertools.combinations(sets, 2))
        return 1000 * same + shared

    cur = cost()
    for _ in range(4000):
        if cur == 0:
            break
        i, j = rng.randrange(n), rng.randrange(n)
        perm[i], perm[j] = perm[j], perm[i]
        new = cost()
        if new <= cur:
            cur = new
        else:
            perm[i], perm[j] = perm[j], perm[i]
    return first, groups()


def sgen(n, seed, enc):
    """After sgen1 (Spence 2010): the variables are split into groups of 4 twice;
    at most 2 variables of a group of the first split are true, at most 2 of a
    group of the second split are false. n = 4g + 1 (one group of 5 in each
    split) leaves room for 2g true and 2g false variables: unsatisfiable.
    n = 4g is satisfiable (two of the four perfect matchings of the 4-regular
    bipartite graph of groups)."""
    assert n % 4 in (0, 1) and n >= 8, 'n must be 4g or 4g + 1'
    first, second = sgen_groups(n, seed)
    f = Formula(n, enc)
    for grp in first:
        f.card('atmost', [v + 1 for v in grp], 2)
    for grp in second:
        f.card('atleast', [v + 1 for v in grp], len(grp) - 2)
    return f, 'UNSAT' if n % 4 else 'SAT', (f'sgen1-style: {n} variables in groups of 4, at most 2 true per group of '
                                            f'split 1, at most 2 false per group of split 2 (seed {seed})')


def tseitin(graph, k, l, odd, enc=None):
    """Tseitin formula on a k x l lattice (torus tri grid): the edges at every
    vertex sum to its charge modulo 2, and `odd` vertices have charge 1.
    Unsatisfiable iff `odd` is odd. It has no cardinality constraint."""
    V, E = lattice(graph, k, l)
    inc = incident(V, E)
    f = Formula(len(E), enc)
    charged = {V[(i * len(V)) // odd] for i in range(odd)}
    for v in V:
        es = inc[v]
        for signs in itertools.product((1, -1), repeat=len(es)):
            # the clause that forbids "es[i] is true iff signs[i] == -1"
            if signs.count(-1) % 2 != (v in charged):
                f.add(s * e for s, e in zip(signs, es))
    return f, 'UNSAT' if odd % 2 else 'SAT', f'Tseitin formula on the {k}x{l} {graph}, {odd} vertices of charge 1'


def evencol(graph, k, l, sub, enc):
    """Even colouring (Markstrom 2006): exactly half of the edges at every vertex
    are true, on a k x l torus (degree 4) or tri (degree 6). sub = 1 subdivides
    one edge by a vertex of degree 2, as Markstrom's instances do. Satisfiable
    iff the number of edges is even (the graph is connected, all degrees even)."""
    assert graph in ('torus', 'tri') and sub in (0, 1)
    V, E = lattice(graph, k, l)
    inc = incident(V, E)
    m = len(E)
    f = Formula(m + sub, enc)
    if sub:
        w = E[0][1]                       # edge 1 = (u, w) becomes u - new vertex - w
        inc[w][inc[w].index(1)] = m + 1
        f.card('equals', [1, m + 1], 1)
    for v in V:
        f.card('equals', inc[v], len(inc[v]) // 2)
    return f, 'SAT' if (m + sub) % 2 == 0 else 'UNSAT', (f'even colouring of the {k}x{l} {graph}'
                                                         + (' with one subdivided edge' if sub else '') + f': {m + sub} edges')


def pmatch(graph, k, l, enc):
    """Perfect matching in a k x l lattice (torus tri grid): every vertex lies on
    exactly one chosen edge. Satisfiable iff the number of vertices is even."""
    V, E = lattice(graph, k, l)
    inc = incident(V, E)
    f = Formula(len(E), enc)
    for v in V:
        f.card('equals', inc[v], 1)
    return f, 'UNSAT' if len(V) % 2 else 'SAT', f'perfect matching in the {k}x{l} {graph} ({len(V)} vertices)'


QUEEN_CHI = {5: 5, 6: 7, 7: 7, 8: 9, 9: 10, 10: 11, 11: 11}


def coloring(graph, n, k, enc):
    """k-colouring: every vertex has exactly one colour (a clause and an at-most-one
    over the colours), adjacent vertices differ (binary clauses). queen n: the
    n x n queen graph; kneser n: Kneser graph of the 2-subsets of [n], chromatic
    number n - 2 (Lovasz); myciel n: Mycielski graph with chromatic number n."""
    if graph == 'queen':
        (V, E), chi = queen(n), QUEEN_CHI.get(n)
    elif graph == 'kneser':
        (V, E), chi = kneser(n, 2), n - 2
    elif graph == 'myciel':
        (V, E), chi = mycielski(n), n
    else:
        raise ValueError(graph)
    idx = {v: i for i, v in enumerate(V)}
    f = Formula(len(V) * k, enc)
    x = lambda v, c: idx[v] * k + c + 1
    for v in V:
        f.card('equals', [x(v, c) for c in range(k)], 1)
    for u, w in E:
        for c in range(k):
            f.add([-x(u, c), -x(w, c)])
    status = None if chi is None else ('SAT' if k >= chi else 'UNSAT')
    return f, status, f'{k}-colouring of {graph}({n}): {len(V)} vertices, {len(E)} edges, chromatic number {chi}'


def sched(n, p, m, T, enc):
    """n jobs of p time units each on m identical machines, all finished by time T
    (time-indexed): every job starts exactly once, and at most m jobs run in any
    time unit. Satisfiable iff n <= m * (T // p): every job covers exactly one of
    the time units p-1, 2p-1, ..., which hold m jobs each."""
    starts = T - p + 1
    f = Formula(n * starts, enc)
    s = lambda j, t: j * starts + t + 1
    for j in range(n):
        f.card('equals', [s(j, t) for t in range(starts)], 1)
    for u in range(T):
        f.card('atmost', [s(j, t) for j in range(n) for t in range(starts) if t <= u < t + p], m)
    return f, 'SAT' if n <= m * (T // p) else 'UNSAT', (f'{n} jobs of length {p} on {m} machines within {T} time '
                                                        f'units (room for {m * (T // p)} jobs)')


def roundrobin(n, r, enc):
    """Round robin: n teams, r rounds; every two teams meet in exactly one round,
    no team plays twice in a round. Satisfiable iff r is at least the chromatic
    index of K_n: n - 1 for even n, n for odd n."""
    pairs = list(itertools.combinations(range(n), 2))
    f = Formula(len(pairs) * r, enc)
    x = lambda q, d: q * r + d + 1
    for q in range(len(pairs)):
        f.card('equals', [x(q, d) for d in range(r)], 1)
    for t in range(n):
        for d in range(r):
            f.card('atmost', [x(q, d) for q, pr in enumerate(pairs) if t in pr], 1)
    need = n - 1 if n % 2 == 0 else n
    return f, 'SAT' if r >= need else 'UNSAT', f'round robin of {n} teams in {r} rounds ({need} rounds are needed)'


FAMILIES = {
    'php': (php, 'm n'), 'cardmatrix': (cardmatrix, 'm n r c'), 'domset': (domset, 'graph n k'),
    'code': (code, 'n d k'), 'ekr': (ekr, 'n k size'), 'vcover': (vcover, 'graph n p k'),
    'covering': (covering, 'v k t b'), 'turan': (turan, 'n r edges'), 'zarank': (zarank, 'm n ones'),
    'capset': (capset, 'n size'), 'bibd': (bibd, 'v b r k lambda'),
    'sgen': (sgen, 'n seed'), 'tseitin': (tseitin, 'graph k l odd'), 'evencol': (evencol, 'graph k l sub'),
    'pmatch': (pmatch, 'graph k l'), 'coloring': (coloring, 'graph n k'), 'sched': (sched, 'n p m T'),
    'roundrobin': (roundrobin, 'n r'),
}


def build(family, params, enc):
    fn, _ = FAMILIES[family]
    args = [int(p) if str(p).lstrip('-').isdigit() else p for p in params]
    f, status, desc = fn(*args, None if enc in (None, 'none') else enc)
    return f, status, desc


def name_of(family, params, enc):
    """`none` (a family without a cardinality constraint) leaves no suffix."""
    return f'{family}-{"-".join(map(str, params))}' + ('' if enc in (None, 'none') else f'-{enc}')


def write(family, params, enc, directory: Path):
    enc = enc or 'none'
    f, status, desc = build(family, params, enc)
    d = directory / name_of(family, params, enc)
    cnf = f.dimacs([desc, f'expected status: {status}', f'encoding: {enc}', f'problem variables: 1..{f.nprob}'])
    if (d / 'orig.cnf').exists() and (d / 'meta.json').exists():
        if (d / 'orig.cnf').read_text() != cnf:
            sys.exit(f'{d} holds a different formula; not overwritten')
        return d, status                # already there: leave it and its results alone
    d.mkdir(parents=True, exist_ok=True)
    (d / 'orig.cnf').write_text(cnf)
    (d / 'oracle.knf').write_text(f.knf([desc, 'cardinality constraints as stated by the generator']))
    import json
    (d / 'meta.json').write_text(json.dumps({
        'name': d.name, 'family': family, 'params': list(params), 'encoding': enc, 'expected': status,
        'desc': desc, 'problem_vars': f.nprob, 'card_constraints': f.ncard}, indent=1))
    return d, status


# --------------------------------------------------------------------------
# The benchmark suite. Each family is a ladder of sizes around the point where
# plain CaDiCaL stops solving it, plus satisfiable instances at the optimum
# (they must stay satisfiable under every symmetry-breaking variant).
# U = unsatisfiable, S = satisfiable; both follow from the cited theorem/value.
# --------------------------------------------------------------------------
SUITE = [
    # pigeonhole: m pigeons, n holes, at most one pigeon per hole
    ('php', (12, 11)), ('php', (14, 13)), ('php', (16, 15)), ('php', (20, 19)), ('php', (20, 20)),
    # capacitated pigeonhole: rows are clauses, at most c pigeons per hole
    ('cardmatrix', (21, 10, 1, 2)), ('cardmatrix', (25, 12, 1, 2)), ('cardmatrix', (31, 15, 1, 2)),
    ('cardmatrix', (41, 20, 1, 2)), ('cardmatrix', (37, 12, 1, 3)), ('cardmatrix', (24, 12, 1, 2)),
    # cardinality matrices: row sums >= r and column sums <= c, both encoded
    ('cardmatrix', (13, 12, 2, 2)), ('cardmatrix', (15, 14, 2, 2)), ('cardmatrix', (16, 15, 2, 2)),
    ('cardmatrix', (21, 20, 2, 2)), ('cardmatrix', (12, 12, 2, 2)),
    ('cardmatrix', (12, 11, 3, 3)), ('cardmatrix', (14, 12, 3, 3)), ('cardmatrix', (16, 15, 3, 3)),
    ('cardmatrix', (15, 15, 3, 3)),
    # Turan: K_r-free graphs with one edge more than the Turan number (U) / exactly it (S)
    ('turan', (14, 3, 50)), ('turan', (16, 3, 65)), ('turan', (18, 3, 82)), ('turan', (16, 3, 64)),
    ('turan', (12, 4, 49)), ('turan', (14, 4, 66)), ('turan', (16, 4, 86)), ('turan', (14, 4, 65)),
    # Zarankiewicz: 0/1 matrices without a 2x2 all-ones block
    ('zarank', (7, 7, 22)), ('zarank', (7, 8, 23)), ('zarank', (8, 8, 25)), ('zarank', (9, 9, 30)),
    ('zarank', (8, 8, 24)),
    # dominating sets: rook's graph (domination number n) and hypercube (covering codes K(n,1))
    ('domset', ('rook', 7, 6)), ('domset', ('rook', 8, 7)), ('domset', ('rook', 9, 8)), ('domset', ('rook', 8, 8)),
    ('domset', ('cube', 6, 11)), ('domset', ('cube', 7, 15)), ('domset', ('cube', 7, 16)),
    # covering designs C(v,k,t)
    ('covering', (8, 3, 2, 10)), ('covering', (9, 3, 2, 11)), ('covering', (9, 4, 2, 7)),
    ('covering', (10, 3, 2, 16)), ('covering', (10, 4, 2, 8)), ('covering', (9, 3, 2, 12)), ('covering', (9, 4, 2, 8)),
    # binary codes A(n,d)
    ('code', (8, 4, 17)), ('code', (9, 5, 7)), ('code', (9, 4, 21)), ('code', (8, 4, 16)),
    # Erdos-Ko-Rado
    ('ekr', (10, 3, 37)), ('ekr', (9, 4, 57)), ('ekr', (10, 4, 85)), ('ekr', (10, 4, 84)),
]
SUITE_ENCODINGS = ['seqcounter', 'totalizer']
# a few instances in two more encodings, to see how much the encoding matters
EXTRA_ENCODINGS = (['kmtotalizer', 'cardnetwrk'],
                   [('cardmatrix', (25, 12, 1, 2)), ('cardmatrix', (13, 12, 2, 2)), ('turan', (14, 4, 66))])


# --------------------------------------------------------------------------
# Second suite: the families modelled on GBD families. Same recipe: a ladder of
# sizes around the point where plain CaDiCaL stops, and satisfiable instances.
# --------------------------------------------------------------------------
SUITE_GBD = [
    # sgen1-style: 4g + 1 variables (U) and 4g variables (S)
    ('sgen', (61, 1)), ('sgen', (69, 1)), ('sgen', (77, 1)), ('sgen', (85, 1)), ('sgen', (93, 1)), ('sgen', (76, 1)),
    # even colouring: torus with one subdivided edge (U), plain torus (S),
    # triangular torus with an odd number of edges (U)
    ('evencol', ('torus', 6, 6, 1)), ('evencol', ('torus', 7, 7, 1)), ('evencol', ('torus', 7, 8, 1)),
    ('evencol', ('torus', 7, 7, 0)), ('evencol', ('tri', 3, 5, 0)), ('evencol', ('tri', 3, 7, 0)),
    # perfect matching: tori with an odd number of vertices (U), with an even number (S)
    ('pmatch', ('torus', 7, 7)), ('pmatch', ('torus', 7, 9)), ('pmatch', ('torus', 9, 9)), ('pmatch', ('torus', 8, 8)),
    ('pmatch', ('tri', 5, 7)),
    # colouring with one colour fewer than the chromatic number (U) and with that number (S)
    ('coloring', ('queen', 6, 6)), ('coloring', ('queen', 8, 8)), ('coloring', ('queen', 7, 7)), ('coloring', ('queen', 8, 9)),
    ('coloring', ('myciel', 6, 5)), ('coloring', ('myciel', 7, 6)), ('coloring', ('myciel', 7, 7)),
    ('coloring', ('kneser', 9, 6)), ('coloring', ('kneser', 10, 7)), ('coloring', ('kneser', 10, 8)),
    # scheduling: one job more than fits (U), exactly as many as fit (S); 2 and 3 machines, job length 2 and 3
    ('sched', (13, 2, 2, 13)), ('sched', (15, 2, 2, 15)), ('sched', (17, 2, 2, 17)), ('sched', (21, 2, 2, 21)),
    ('sched', (19, 2, 3, 13)), ('sched', (22, 2, 3, 15)), ('sched', (13, 3, 2, 19)),
    ('sched', (16, 2, 2, 17)), ('sched', (21, 2, 3, 15)),
    # round robin: an odd number of teams in one round too few (U), enough rounds (S)
    ('roundrobin', (7, 6)), ('roundrobin', (9, 8)), ('roundrobin', (8, 7)), ('roundrobin', (10, 9)),
    # second tranche of the lattice families
    ('pmatch', ('torus', 9, 11)), ('evencol', ('tri', 3, 9, 0)), ('evencol', ('torus', 8, 8, 1)),
    ('coloring', ('kneser', 11, 8)),
]
# no cardinality constraint, so nothing to encode: written once.
# One vertex of charge 1 (U), two (S).
GBD_PLAIN = [
    ('tseitin', ('torus', 5, 5, 1)), ('tseitin', ('torus', 6, 6, 1)), ('tseitin', ('torus', 7, 7, 1)),
    ('tseitin', ('torus', 8, 8, 1)), ('tseitin', ('torus', 9, 9, 1)), ('tseitin', ('torus', 10, 10, 1)),
    ('tseitin', ('torus', 8, 8, 2)),
]
# one instance per family in the encoding that the GBD instances of these families use
GBD_EXTRA = (['direct'],
             [('sgen', (77, 1)), ('evencol', ('torus', 7, 7, 1)), ('pmatch', ('torus', 9, 9)),
              ('coloring', ('queen', 8, 8)), ('sched', (15, 2, 2, 15)), ('roundrobin', (9, 8))])


# Families in which every cardinality constraint is an at-most-one. Their parameter
# sets (of both suites) are written a third time, in the order encoding.
ORDER_FAMILIES = ('php', 'pmatch', 'coloring', 'roundrobin')


def write_suite(directory: Path, which='suite'):
    if which == 'suite':
        todo = [(fam, params, enc) for fam, params in SUITE for enc in SUITE_ENCODINGS]
        todo += [(fam, params, enc) for enc in EXTRA_ENCODINGS[0] for fam, params in EXTRA_ENCODINGS[1]]
    elif which == 'suite-order':
        todo = [(fam, params, 'order') for fam, params in SUITE + SUITE_GBD if fam in ORDER_FAMILIES]
    else:
        todo = [(fam, params, enc) for fam, params in SUITE_GBD for enc in SUITE_ENCODINGS]
        todo += [(fam, params, 'none') for fam, params in GBD_PLAIN]
        todo += [(fam, params, enc) for enc in GBD_EXTRA[0] for fam, params in GBD_EXTRA[1]]
    for fam, params, enc in todo:
        d, status = write(fam, params, enc, directory)
        print(f'{d.name:40s} {status}')
    print(len(todo), 'instances')


if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] in ('suite', 'suite-gbd', 'suite-order'):
        write_suite(Path(sys.argv[2]), sys.argv[1])
        sys.exit(0)
    if len(sys.argv) < 2 or sys.argv[1] == 'list':
        for k, (fn, sig) in FAMILIES.items():
            print(f'{k:11s} {sig:18s} {fn.__doc__.strip().splitlines()[0]}')
        sys.exit(0)
    fam, *params, enc = sys.argv[1:]
    f, status, desc = build(fam, params, enc)
    sys.stdout.write(f.dimacs([desc, f'expected status: {status}']))
