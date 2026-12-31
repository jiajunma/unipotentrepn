"""Exact parabolic and character calculations for the exceptional factors.

All permutations act on the roots. Work with the multiplication and the
numbering in exceptional.md. This file requires Python 3.10 or later.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd, prod


def check(condition, *info):
    if not condition:
        raise ArithmeticError(info)


def quotient(a, b):
    q, r = divmod(a, b)
    check(not r, a, b)
    return q


def gram(kind):
    """Symmetric Gram matrix, with squared short length two."""
    t, r = kind[0], int(kind[1])
    norms = [2] * r
    edges = [(j - 1, j, -1) for j in range(1, r)]
    if t in ('D', 'E'):
        edges[-1] = (1 if t == 'D' else 2, r - 1, -1)
    if t == 'B':
        norms = [4] * (r - 1) + [2]
        edges = [(i, j, -2) for i, j, _ in edges]
    if t == 'F':
        norms = [4, 4, 2, 2]
        edges = [(0, 1, -2), (1, 2, -2), (2, 3, -1)]
    if t == 'G':
        norms, edges = [6, 2], [(0, 1, -3)]
    g = [[0] * r for i in range(r)]
    for i, x in enumerate(norms):
        g[i][i] = x
    for i, j, x in edges:
        g[i][j] = g[j][i] = x
    return g


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def basis(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def compose(x, y):
    return y.translate(x)


def permutations(simple, g):
    """Close the simple roots and realize every root reflection."""
    def reflect(u, a):
        row = tuple(dot(u, col) for col in g)
        k = quotient(2 * dot(row, a), dot(row, u))
        return tuple(x - k * b for x, b in zip(a, u))

    roots = list(simple)
    pos = {a: i for i, a in enumerate(roots)}
    for a in roots:
        for u in simple:
            c = reflect(u, a)
            if c not in pos:
                pos[c] = len(roots)
                roots.append(c)
    n = len(roots)
    check(n <= 256 and all(min(a) >= 0 or max(a) <= 0 for a in roots))
    tail = bytes(range(n, 256))
    refs = [bytes(pos[reflect(u, a)] for a in roots) + tail for u in roots]
    scalar = []
    for a in roots:
        row = [dot(a, col) for col in g]
        scalar.append([dot(row, b) for b in roots])
    check(all(refs[i] == refs[pos[tuple(-x for x in a)]]
              for i, a in enumerate(roots)))
    return roots, refs, scalar


class Classes:
    """Prove the table complete by closure under products with reflections."""

    def __init__(self, kind):
        self.kind = kind
        self.g = gram(kind)
        self.rank = len(self.g)
        self.simple = tuple(range(self.rank))
        self.id = bytes(range(256))
        self.roots, self.ref, self.dot = permutations(basis(self.rank), self.g)
        self.positive = [min(x) >= 0 for x in self.roots]
        self.N = sum(self.positive)
        self.words = {i: (i,) for i in self.simple}
        todo = list(self.simple)
        for a in todo:
            for i in self.simple:
                u = self.ref[i][a]
                if u not in self.words:
                    self.words[u] = (i,) + self.words[a] + (i,)
                    todo.append(u)
        check(len(todo) == 2 * self.N)
        self.elts, self.reps, self.colors = [], [], []
        self.buckets = defaultdict(list)
        self.known = {}
        self.adj = []
        pos = [a for a in todo if self.positive[a]]
        self.locate(self.id, ())
        for i, w in enumerate(self.elts):
            row = Counter(self.locate(compose(w, self.ref[a]),
                                      self.reps[i] + self.words[a]) for a in pos)
            self.adj.append(row)
        self.nc = len(self.elts)
        self.fingerprint = defaultdict(list)
        for j, w in enumerate(self.elts):
            self.fingerprint[self.traces(w)].append(j)
        self.size = [1] + [0] * (self.nc - 1)
        for i, row in enumerate(self.adj):
            check(sum(row.values()) == self.N and self.size[i] > 0)
            for j, c in row.items():
                a = quotient(c * self.size[i], self.adj[j][i])
                check(self.size[j] in (0, a))
                self.size[j] = a
        self.order = sum(self.size)
        self.centralizers = [quotient(self.order, a) for a in self.size]
        self.det = [(-1) ** len(word) for word in self.reps]
        self.natural = [sum(self.roots[w[i]][i] for i in self.simple)
                        for w in self.elts]

    def evaluate(self, word):
        w = self.id
        for i in word:
            w = compose(w, self.ref[i])
        return w

    def inner(self, frame):
        """Reduce a root automorphism to its chamber permutation."""
        while True:
            i = next((a for a in frame if not self.positive[a]), None)
            if i is None:
                return frame == self.simple
            frame = tuple(self.ref[i][a] for a in frame)

    def conjugate(self, u, v, first, second):
        """Extend an isometric intertwiner from the simple roots."""
        if u == v:
            return True
        r = self.rank
        target = defaultdict(list)
        for i, color in enumerate(second):
            target[color].append(i)
        candidates = {i: target[first[i]] for i in self.simple}
        form, img = self.dot, [-1] * r
        # The extra pairings only prune. The checks for powers zero
        # and one in both directions are already sufficient.
        def extend(rem):
            if not rem:
                return self.inner(tuple(img))
            i = min(rem, key=lambda j: len(rem[j]))
            gi = self.g[i]
            for a in rem[i]:
                nxt = {}
                for j, vals in rem.items():
                    if j == i:
                        continue
                    d, e, f = gi[j], form[u[i]][j], form[i][u[j]]
                    ok = [b for b in vals if form[a][b] == d
                          and form[v[a]][b] == e and form[a][v[b]] == f]
                    if not ok:
                        break
                    nxt[j] = ok
                else:
                    img[i] = a
                    if extend(nxt):
                        return True
            return False

        return extend(candidates)

    def traces(self, w):
        x = self.id
        result = []
        for _ in self.simple:
            x = compose(w, x)
            result.append(sum(self.roots[x[i]][i] for i in self.simple))
        return tuple(result)

    def locate(self, w, word=None):
        if w in self.known:
            return self.known[w]
        # Once all classes have been certified a unique matching
        # invariant suffices, without another conjugacy calculation.
        if word is None:
            bucket = self.fingerprint[self.traces(w)]
            if len(bucket) == 1:
                return bucket[0]
        powers = [self.id, w]
        for _ in range(2, self.rank + 1):
            powers.append(compose(w, powers[-1]))
        colors = [tuple(row[u[i]] for u in powers)
                  for i, row in enumerate(self.dot)]
        k = tuple(sorted(Counter(colors).items()))
        if word is None and len(self.buckets[k]) == 1:
            return self.buckets[k][0]
        for j in self.buckets[k]:
            if self.conjugate(self.elts[j], w, self.colors[j], colors):
                self.known[w] = j
                return j
        check(word is not None, self.kind, 'class not reached')
        j = len(self.elts)
        self.elts.append(w)
        self.reps.append(word)
        self.colors.append(colors)
        self.buckets[k].append(j)
        self.known[w] = j
        return j

    def power(self, k):
        def nth(w):
            a = self.id
            for _ in range(k):
                a = compose(a, w)
            return self.locate(a)
        return tuple(map(nth, self.elts))

    def pair(self, x, y):
        return quotient(sum(c*a*b for c, a, b in zip(self.size, x, y)), self.order)

    def reflection_spaces(self):
        """Orthogonal integer bases for eigenspaces of the reflection sum."""
        groups = defaultdict(list)
        directions = []
        for u in basis(self.nc):
            x = list(u)
            for e, dual, n in directions:
                a = dot(dual, x)
                if a:
                    x = [n*i - a*j for i, j in zip(x, e)]
                    g = gcd(*x)
                    if g:
                        x = [i // g for i in x]
            while any(x):
                e = x
                for k in range(-self.N, self.N + 1):
                    y = [sum(c*e[j] for j, c in row.items()) - k*e[i]
                         for i, row in enumerate(self.adj)]
                    g = gcd(*y)
                    if not g:
                        break
                    e = [i // g for i in y]
                else:
                    raise ArithmeticError('nonintegral reflection eigenvalue')
                dual = [i * c for i, c in zip(e, self.size)]
                n = dot(dual, e)
                groups[k].append((e, dual, n))
                directions.append((e, dual, n))
                a = dot(dual, x)
                x = [n*i - a*j for i, j in zip(x, e)]
                g = gcd(*x)
                if g:
                    x = [i // g for i in x]
        check(len(directions) == self.nc)
        return groups


@cache
def identify(cartan):
    n = len(cartan)
    for t in 'ABDEFG':
        if ((t == 'B' and n < 2) or (t == 'D' and n < 4)
                or (t == 'E' and n not in (6, 7, 8))
                or (t == 'F' and n != 4) or (t == 'G' and n != 2)):
            continue
        name = t + str(n)
        g = gram(name)
        canon = [[2 * y // row[i] for y in row] for i, row in enumerate(g)]
        candidates = [[j for j, row in enumerate(cartan)
                       if sorted(row) == sorted(c)] for c in canon]

        def build(path):
            i = len(path)
            if i == n:
                return path
            for j in candidates[i]:
                if j not in path and all(cartan[j][v] == canon[i][u]
                                         and cartan[v][j] == canon[u][i]
                                         for u, v in enumerate(path)):
                    p = build(path + (j,))
                    if p:
                        return p
            return None

        path = build(())
        if path:
            return name, path
    if n == 3 and any(-2 in row for row in cartan):
        g = gram('B3')
        for i in range(3):
            for j in range(3):
                if i != j:
                    p = (i, j, 3-i-j)
                    if all(cartan[p[a]][p[b]] * g[b][b] == 2*g[b][a]
                           for a in range(3) for b in range(3)):
                        return 'B3', p
    raise ArithmeticError(cartan)


def components(g, indices):
    todo = set(indices)
    while todo:
        part = [min(todo)]
        todo.remove(part[0])
        for i in part:
            for j in sorted(todo):
                if g[i][j]:
                    part.append(j)
                    todo.remove(j)
        matrix = tuple(tuple(2*g[i][j] // g[i][i] for j in part) for i in part)
        kind, path = identify(matrix)
        yield kind, tuple(part[i] for i in path)


def multiply(x, y):
    return tuple(a*b for a, b in zip(x, y))


def outer(arrays):
    return tuple(map(prod, product(*arrays)))


class Parabolic:
    def __init__(self, parent, indices):
        self.parent = parent
        self.indices = indices
        self.factors, embeds = [], []
        for kind, path in components(parent.g, indices):
            factor = group(kind)
            self.factors.append(factor)
            embeds.append([parent.evaluate(path[j] for j in word) for word in factor.reps])
        self.fusion = []
        for images in product(*embeds):
            w = parent.id
            for x in images:
                w = compose(w, x)
            self.fusion.append(parent.locate(w))
        self.centralizers = outer([f.centralizers for f in self.factors])
        self.sizes = outer([f.size for f in self.factors])
        self.order = prod(f.order for f in self.factors)
        self.sign = outer([f.det for f in self.factors])

    def rows(self):
        return product(*[range(len(f.chars)) for f in self.factors])

    def induce(self, row):
        values = outer([f.chars[i] for f, i in zip(self.factors, row)])
        v = [0] * self.parent.nc
        for j, n, a in zip(self.fusion, self.centralizers, values):
            v[j] += a * quotient(self.parent.centralizers[j], n)
        return tuple(v)

    def signs(self):
        return tuple(quotient(sum(size*s*ch[j] for size, s, j in
                                  zip(self.sizes, self.sign, self.fusion)), self.order)
                     for ch in self.parent.chars)


def subtract(x, y, a):
    return tuple(i-a*j for i, j in zip(x, y))


class Table(Classes):
    def __init__(self, kind):
        super().__init__(kind)
        self.maximal = [Parabolic(self, I) for I in combinations(self.simple, self.rank-1)]
        self.spaces = self.reflection_spaces()
        self.projectors = {}
        for k, vv in self.spaces.items():
            den = 1
            for _, _, norm in vv:
                den *= norm // gcd(den, norm)
            self.projectors[k] = den, [(x, y, den//n) for x, y, n in vv]
        self.found = defaultdict(list)
        self.pending = defaultdict(dict)
        self.weight = {}
        self.powers = [None] + [self.power(k) for k in range(1, self.rank + 1)]
        self.wedge = self.exterior(self.natural)
        check(self.wedge[-1] == tuple(self.det))
        self.generate()
        check(self.full(), self.kind, 'incomplete character list',
              [(k, len(v), len(self.found[k]), len(self.pending[k]))
               for k, v in self.spaces.items() if len(v) != len(self.found[k])])
        self.chars = sorted(self.weight, key=lambda x: (x[0], -self.weight[x], x))
        for i, x in enumerate(self.chars):
            for j, y in enumerate(self.chars):
                check(self.pair(x, y) == int(i == j))
        self.twist = [self.chars.index(multiply(x, self.det)) for x in self.chars]

    def exterior(self, ch):
        rows = [(1,) * self.nc]
        for k in range(1, self.rank+1):
            nxt = [0] * self.nc
            for j in range(1, k+1):
                s = 1 if j % 2 else -1
                for i, z in enumerate(self.powers[j]):
                    nxt[i] += s * rows[k-j][i] * ch[z]
            rows.append(tuple(quotient(a, k) for a in nxt))
        return rows

    def full(self):
        return len(self.weight) == self.nc

    def extract(self, k, x):
        work = [x]
        while work:
            v = work.pop()
            for u in self.found[k]:
                a = self.pair(u, v)
                if a:
                    v = subtract(v, u, a)
            if not any(v):
                continue
            if v[0] < 0:
                v = tuple(-a for a in v)
            if self.pair(v, v) > 1:
                self.pending[k][v] = True
                continue
            check(v[0] > 0 and v not in self.weight)
            self.weight[v] = k
            self.found[k].append(v)
            work.extend(self.pending[k])
            self.pending[k].clear()

    def use(self, ch):
        for k, (d, vv) in self.projectors.items():
            if len(self.found[k]) == len(vv):
                continue
            coeff = [(z, t*dot(ch, y)) for z, y, t in vv]
            terms = [(z, a) for z, a in coeff if a]
            if terms:
                x = tuple(quotient(sum(a*z[j] for z, a in terms), d) for j in range(self.nc))
                self.extract(k, x)

    def generate(self):
        for x in self.wedge:
            self.use(x)
        for p in self.maximal:
            for row in p.rows():
                self.use(p.induce(row))
                if self.full():
                    return
        self.use(tuple(sum(i == w[i] for i in range(2*self.N)) for w in self.elts))
        done = set()
        while set(self.weight) != done and not self.full():
            for x in sorted(set(self.weight)-done):
                for y in self.wedge[1:]:
                    self.use(multiply(x, y))
                    if self.full():
                        return
                done.add(x)
        if not self.full():
            for x in sorted(self.weight):
                for y in self.exterior(x)[2:]:
                    self.use(y)
                    if self.full():
                        return


@cache
def group(kind):
    return Table(kind)


EXCEPTIONAL = ('G2', 'F4', 'E6', 'E7', 'E8')


def inverse(w):
    return bytes.maketrans(w, bytes(range(256)))


@cache
def length(w, x):
    return sum(a and not w.positive[x[i]] for i, a in enumerate(w.positive))


@cache
def longest(w, I):
    x = w.id
    while True:
        i = next((i for i in I if w.positive[x[i]]), None)
        if i is None:
            return x
        x = compose(x, w.ref[i])


def transfer(w, x):
    """Certify a positive lift identity by simple length checks."""
    d, z = 1, x
    while z != w.id:
        z = compose(z, x)
        d += 1
    terms = [x] * d
    i = 0
    while i+1 < d:
        u, v = terms[i:i+2]
        inv = inverse(v)
        for a in w.simple:
            if w.positive[u[a]] and not w.positive[inv[a]]:
                terms[i] = compose(u, w.ref[a])
                terms[i+1] = compose(w.ref[a], v)
                i = max(i-1, 0)
                break
        else:
            i += 1
    blocks = Counter()
    prev = w.simple
    while terms and terms[-1] == w.id:
        terms.pop()
    if len(terms) % 2:
        return None
    for i in range(0, len(terms), 2):
        a = terms[i]
        I = tuple(j for j in w.simple if not w.positive[a[j]])
        if a != terms[i+1] or a != longest(w, I) or not set(I) <= set(prev):
            return None
        prev = I
        blocks[I] += 1
    return d, tuple(blocks.items())


def good_lift(w, g):
    # An integral vector specifies a conjugating chamber. Its only
    # role is to obtain a witness for the verified transfer calculation.
    inv = inverse(g)
    v = [sum(17**i * b for i, b in enumerate(root)) for root in w.roots]
    for _ in range(512):
        v = [3*b + v[g[i]] + v[inv[i]] for i, b in enumerate(v)]
    check(all(v), w.kind, w.locate(g))
    x = g
    while True:
        j = next((i for i in w.simple if v[i] < 0), None)
        if j is None:
            break
        t = w.ref[j]
        x = compose(t, compose(x, t))
        v = [v[t[i]] for i in range(2*w.N)]
    blocks = transfer(w, x)
    check(blocks is not None, w.kind, 'positive word identity', w.locate(g))
    return x, *blocks


def missing(w):
    return sorted(set(range(w.nc)).difference(*(set(p.fusion) for p in w.maximal)))


def multiply_poly(x, y):
    out = Counter()
    for i, a in x.items():
        for j, b in y.items():
            out[i+j] += a*b
    return {e: c for e, c in out.items() if c}


def include_poly(out, x, a):
    for j, value in x.items():
        out[j] += value * a


def length_polynomial(w):
    p = max(w.maximal, key=lambda p: p.order)
    todo = [w.id]
    seen = set(todo)
    for x in todo:
        for j in w.simple:
            y = compose(w.ref[j], x)
            if y not in seen and all(w.positive[y[i]] for i in p.indices):
                todo.append(y)
                seen.add(y)
    check(len(todo)*p.order == w.order)
    poly = Counter(length(w, x) for x in todo)
    for u in p.factors:
        poly = multiply_poly(poly, u.poincare)
    check(sum(poly.values()) == w.order and len(poly) == w.N+1)
    return poly


def parabolic_traces(w):
    rows = {}
    for p in sorted(w.maximal, key=lambda p: p.order):
        extend = {j: (i, [Counter() for _ in w.chars])
                  for i, j in enumerate(p.fusion) if j not in rows}
        if not extend:
            continue
        for j, (i, row) in extend.items():
            rows[j] = row
        where = list(product(*(range(f.nc) for f in p.factors)))
        for source in p.rows():
            ind = p.induce(source)
            parts = [(t, w.pair(ch, ind)) for t, ch in enumerate(w.chars)]
            parts = [(t, m) for t, m in parts if m]
            for index, row in extend.values():
                value = {0: 1}
                for f, j, i in zip(p.factors, where[index], source):
                    value = multiply_poly(value, f.hecke[j][i])
                if value:
                    for t, m in parts:
                        include_poly(row[t], value, m)
    return rows


def lagrange_grid(low, high):
    # Compute the numerator of each Lagrange projection by exact division.
    poly = [1]
    for k in range(low, high+1):
        poly = [a-k*b for a, b in zip([0]+poly, poly+[0])]
    for k in range(low, high+1):
        p = [1]
        for b in poly[-2:0:-1]:
            p.append(b + k*p[-1])
        check(poly[0] == -k*p[-1])
        p.reverse()
        yield k, p, sum(x*k**i for i, x in enumerate(p))


def restricted_moments(w, x, blocks):
    # Compute tr(x Y^j) for the proper parabolic reflection sum Y.
    terms = Counter()
    for I, a in blocks:
        if I == w.simple:
            continue
        for t, root in enumerate(w.roots):
            if w.positive[t] and all(not b or i in I for i, b in enumerate(root)):
                terms[w.ref[t]] += a
    scale = gcd(*terms.values()) or 1
    terms = [(t, a // scale) for t, a in terms.items()]
    bound = sum(a for _, a in terms)
    # Number the subgroup once so that the recurrence keeps small
    # integer indices in place of repeated root permutations.
    terms = sorted(terms)
    if terms:
        I = next(I for I, _ in blocks if I != w.simple)
        gens = [w.ref[i] for i in I]
    else:
        gens = []
    group = [w.id]
    number = {w.id: 0}
    for u in group:
        for t in gens:
            v = compose(u, t)
            if v not in number:
                number[v] = len(group)
                group.append(v)
    targets = [w.locate(compose(x, u)) for u in group]
    steps = [[number[compose(u, t)] for t, _ in terms] for u in group]
    multi = [a for _, a in terms]
    moment = [[] for _ in w.chars]
    y = [1]+[0]*(len(group)-1)
    for j in range(2*bound+1):
        totals = Counter()
        for u, a in enumerate(y):
            if a:
                totals[targets[u]] += a
        for i, row in enumerate(w.chars):
            moment[i].append(sum(a*row[c] for c, a in totals.items()))
        if j < 2*bound:
            nxt = [0]*len(group)
            for u, a in enumerate(y):
                if a:
                    for z, h in zip(steps[u], multi):
                        nxt[z] += a*h
            y = nxt
    return scale, bound, moment


def full_support_trace(w, j):
    x, d, blocks = good_lift(w, w.elts[j])
    check(w.locate(x) == j)
    scale, bound, values = restricted_moments(w, x, blocks)
    global_power = dict(blocks).get(w.simple, 0)
    row = [{} for _ in w.chars]
    for k, polynomial, denom in lagrange_grid(-bound, bound):
        for i, ch in enumerate(w.chars):
            value = quotient(dot(values[i], polynomial), denom)
            if value:
                num = 2 * (scale*k + global_power*w.weight[ch])
                e = quotient(num, d)
                check(abs(e) <= length(w, x))
                row[i][e] = value
    return row


@cache
def hecke_table(w):
    for p in w.maximal:
        for f in p.factors:
            hecke_table(f)
    w.poincare = length_polynomial(w)
    rows = parabolic_traces(w)
    for j in missing(w):
        rows[j] = full_support_trace(w, j)
    w.hecke = [[{e: a for e, a in terms.items() if a} for terms in rows[j]]
               for j in range(w.nc)]
    for j, row in enumerate(w.hecke):
        for i, p in enumerate(row):
            check(sum(p.values()) == w.chars[i][j], w.kind, i, j)
    return w


def degree_candidates(w):
    """Solve to finite order at t=1 to supply candidates for exact verification.

    For the calculation only, represent nonnegative coefficient arrays as
    integers in base 2^144, least coefficient first. Each product below has
    one scalar factor. Bounds or reconstruction are not hypotheses of the
    proof. verify_degrees checks the full identities over the integers.
    """
    modulus, shift = (1 << 61)-1, 144
    mask = (1 << shift)-1
    d, m = 2*w.N, w.nc
    check((1+m*d)*modulus**2 < 1 << shift)
    check(gcd(w.order, modulus) == 1)

    def pack(seq):
        return sum((v % modulus) << (shift*i) for i, v in enumerate(seq))

    # The equation at the identity has right hand side |H| t^N P(t^2).
    # Every other right hand side vanishes. Put t=1+u.
    from math import comb
    rhs = [pack(sum(w.order*a*comb(w.N+2*i, j) for i, a in w.poincare.items())
                for j in range(d+1))] + [0]*(m-1)
    basis = [[comb(i, j) for j in range(1, i+1)] for i in range(d+1)]
    matrix = []
    for row in w.hecke:
        new = []
        for j, poly in enumerate(row):
            if not poly:
                continue
            coeff = [0]*(w.N+max(poly))
            for e, a in poly.items():
                for k, v in enumerate(basis[w.N+e]):
                    coeff[k] -= a*v
            z = pack(coeff)
            if z:
                new.append((j, z))
        matrix.append(new)

    inv = [[a * pow(c, -1, modulus) % modulus for a, c in zip(ch, w.centralizers)]
           for ch in w.chars]
    coeffs = [[] for _ in w.chars]
    for power in range(d+1):
        residues = [(v & mask) % modulus for v in rhs]
        column = [dot(v, residues) % modulus for v in inv]
        for i, c in enumerate(column):
            coeffs[i].append(c)
        rhs = [(x >> shift) + sum(a * column[j] for j, a in row)
               for x, row in zip(rhs, matrix)]

    def center(x):
        return (x + modulus//2) % modulus - modulus//2

    for seq in coeffs:
        # Restore the polynomial in t by shifting the origin back.
        yield [center(sum((-1)**(j-k)*comb(j, k)*seq[j] for j in range(k, d+1)))
               for k in range(d+1)]


def verify_degrees(w):
    """A successful check proves each degree by invertibility at t=1."""
    polynomials = [{i: a for i, a in enumerate(seq) if a}
                   for seq in degree_candidates(w)]
    for j, row in enumerate(w.hecke):
        expected = {2*i: a*w.order for i, a in w.poincare.items()} if j == 0 else {}
        actual = Counter()
        for p, x in zip(polynomials, row):
            include_poly(actual, multiply_poly(p, x), 1)
        check({k: a for k, a in actual.items() if a} == expected,
              w.kind, 'trace coefficient comparison', j)
    check(all(p and sum(p.values()) == w.order*ch[0] for p, ch
              in zip(polynomials, w.chars)))
    return [quotient(min(p), 2) for p in polynomials]


def first_degrees(w):
    """Use the inverse of the alternating exterior-power series."""
    rows = []
    first = [None]*w.nc
    for n in range(w.N+1):
        if n == 0:
            y = [1]*w.nc
        else:
            y = [sum((-1)**(i-1) * w.wedge[i][j] * rows[n-i][j]
                     for i in range(1, min(w.rank, n)+1)) for j in range(w.nc)]
        rows.append(y)
        for j, x in enumerate(w.chars):
            if first[j] is None:
                v = w.pair(x, y)
                check(v >= 0)
                if v:
                    first[j] = n
    check(None not in first)
    return first


def insert(rows, row):
    """Insert an integer row into a rational echelon basis."""
    for j, b in sorted(rows.items()):
        if row[j]:
            row = [b[j]*a - row[j]*v for a, v in zip(row, b)]
            d = gcd(*row)
            if not d:
                return False
            row = [a//d for a in row]
    if not any(row):
        return False
    j = next(i for i, a in enumerate(row) if a)
    rows[j] = row
    return True


def obstruct(w, I):
    """Check a nonzero augmented minor on the simply laced degree-two space."""
    J = [j for j in w.simple if j not in I]
    roots = [x for x in w.roots if sum(x[j] for j in J) == 1]
    n = len(roots)
    index = {u: j for j, u in enumerate(roots)}
    point = [pow(2, (i+1)**2, 1009) for i in range(n)]
    rows = {}
    for j in w.simple:
        row = [a*dot(x, w.g[j]) for x, a in zip(roots, point)]
        insert(rows, row+[int(j in J)])
    moves = []
    for j in I:
        for s in (-1, 1):
            move = []
            for i, x in enumerate(roots):
                u = x[:j]+(x[j]+s,)+x[j+1:]
                if u in index:
                    move.append((index[u], i))
            moves.append(move)
    # Form the subalgebra generated by the simple raising and lowering
    # matrices. All its matrices have last coordinate zero.
    algebra = {}
    queue = []

    def add(mat):
        if insert(algebra, mat[:]):
            queue.append(mat)
            insert(rows, [dot(mat[j*n:(j+1)*n], point) for j in range(n)]+[0])

    for move in moves:
        mat = [0]*(n*n)
        for j, i in move:
            mat[n*j+i] = 1
        add(mat)
    for x in queue:
        for move in moves:
            mat = [0]*(n*n)
            for j, i in move:
                for k in range(n):
                    mat[n*j+k] += x[n*i+k]
                    mat[n*k+i] -= x[n*k+j]
            add(mat)
    check(len(rows) == n+1, w.kind, I, 'augmented degree-two matrix', n, len(rows))
    return n


def parabolic_checks(w, I, signs, a, b):
    n = length(w, longest(w, I))
    keep = [i for i, d in enumerate(signs) if d and a[i] == n]
    check(all(a[i] >= n for i, d in enumerate(signs) if d))
    label, = [i for i in keep if b[i] == n]
    check(signs[label] == 1)
    t = w.twist[label]
    repeated = max(signs[i] for i in keep)
    nonspecial = a[t] != b[t]
    if repeated > 1 or nonspecial:
        kind = tuple(sorted(name for name, _ in components(w.g, I)))
        if w.kind == 'F4':
            check(I == (1, 2))
            dim = 'F4'
        else:
            check(w.kind in ('E7', 'E8'))
            dim = obstruct(w, I)
        column = sorted((signs[i], w.chars[i][0], b[i]) for i in keep)
        print('  ', w.kind, I, kind, w.chars[label][0], n,
              repeated, (a[t], b[t]), dim, column)


def tests(w, orders, first):
    """All standard subsets, including both endpoints."""
    counts = {}
    for size in reversed(range(1+w.rank)):
        for I in combinations(w.simple, size):
            a = frozenset(I)
            if size == w.rank:
                signs = tuple(int(tuple(w.det) == x) for x in w.chars)
            else:
                signs = Parabolic(w, I).signs()
            parabolic_checks(w, I, signs, orders, first)
            for b, ch in counts.items():
                if a < b:
                    signs = subtract(signs, ch, 1)
            check(min(signs) >= 0)
            counts[a] = signs
    result = []
    for j, ch in enumerate(w.chars):
        check(sum(c[j] for c in counts.values()) == ch[0])
        result.append(frozenset(I for I, c in counts.items() if c[j]))
    return result


def verify(kind):
    w = hecke_table(group(kind))
    a, b = verify_degrees(w), first_degrees(w)
    tau = tests(w, a, b)
    check(all(i <= j for i, j in zip(a, b)))
    specials = [i for i in range(w.nc) if a[i] == b[i]]
    patterns = {tau[i] for i in specials}
    check(len(patterns) == len(specials))
    check(all(frozenset(frozenset(w.simple)-s for s in T) in patterns
              for T in patterns))
    print(kind, w.order, w.N, w.nc, len(missing(w)), len(specials), len(patterns))


if __name__ == "__main__":
    for kind in EXCEPTIONAL:
        verify(kind)
