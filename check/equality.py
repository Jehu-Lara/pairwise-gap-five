"""Exact check of the finite facts behind the case of equality (Theorem 3 of the paper).
Standard library only, integer and rational arithmetic, independent of Lean.
It uses the families and subdivisions of data/ and the certificates of equality.json.gz.
1. Every vertex of the subdivisions except the two extremal laws has a certificate with the constant 3/4,
   and no final simplex contains both extremal laws.
2. At the extremal law the certificate of equality.json.gz forces a tight function to be a multiple of g.
3. Relabelled extremal pairs with the same function have equal laws or marginals that differ in two places.
4. A law with the marginals of the extremal law and the same expectation of g is the extremal law.
5. The certificates are not vacuous: altered copies are rejected."""
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path
import gzip, json
from verify import init, leaves, bits
if not __debug__: raise RuntimeError('enable assertions')
D = Path(__file__).resolve().parent
O = {1: 9, 12: 10, 18: 7}                      # masses over 26 on {1}, {3,4}, {2,5}
O2 = {1: 9, 12: 7, 18: 10}
g = [sum(bool(s & (1 | u | v)) for u in (2, 16) for v in (4, 8)) for s in range(32)]
rows = [(31, 31 ^ i, None, None) for i in bits]            # f(N) - f(N-i) >= 0
rows += [(m | i, m | j, m, m | i | j) for i, j in combinations(bits, 2) for m in range(32) if not m & i and not m & j]
assert len(rows) == 85
def as_vector(r):
    v = [0]*32
    if r[2] is None: v[r[0]] += 1; v[r[1]] -= 1
    else: v[r[0]] += 1; v[r[1]] += 1; v[r[2]] -= 1; v[r[3]] -= 1
    return v
R = [as_vector(r) for r in rows]

def certificate(u, k, terms, c):
    """u: dict set -> integer mass. Checks 832 E_W f >= 2 c d E_u f with W pairwise independent, for c = 311 or 312."""
    d = sum(u.values()); assert d > 0 and k > 0 and all(x > 0 for x in u.values())
    t = [0]*117
    for j, m in terms:
        assert 0 <= j < 117 and m > 0 and t[j] == 0; t[j] = m
    w, mul = t[:32], t[32:]
    assert sum(w) == 832*d*d*k
    a = [sum(x for s, x in u.items() if s & i) for i in bits]
    for x in range(5):
        assert sum(m for s, m in enumerate(w) if s & bits[x]) == 832*k*d*a[x]
        for y in range(x):
            assert sum(m for s, m in enumerate(w) if s & bits[x] and s & bits[y]) == 832*k*a[x]*a[y]
    left = w[:]
    for s, x in u.items(): left[s] -= 2*c*k*d*x
    left[0] -= (832 - 2*c)*d*d*k
    assert left == [sum(m*r[s] for m, r in zip(mul, R) if m) for s in range(32)]
    return w, mul

def rank(M):
    M = [[F(x) for x in r] for r in M]; r = 0
    for c in range(32):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r+1, len(M)):
            if M[i][c]:
                q = M[i][c]/M[r][c]; M[i] = [x-q*y for x, y in zip(M[i], M[r])]
        r += 1
    return r

data = json.loads(gzip.decompress((D/'equality.json.gz').read_bytes()))
total = simplices = 0; special = set()
for p in sorted((D/'data').glob('*.json.gz')):
    obj = json.loads(gzip.decompress(p.read_bytes())); S = obj['support']; used = set()
    for root, tree in zip(init(tuple(S)), obj['trees'], strict=True):
        for V, _ in leaves(root, tree):
            simplices += 1; laws = [{s: x for s, x in zip(S, v) if x} for v in V]
            assert (O in laws) + (O2 in laws) <= 1
            used.update(tuple(v) for v in V)
    seen = set()
    for v, k, terms in data['vertices'][p.name[:2]]:
        certificate({s: x for s, x in zip(S, v) if x}, k, terms, 312)
        assert tuple(v) not in seen; seen.add(tuple(v))
    rest = used - seen; assert seen <= used
    for v in rest:
        law = {s: x for s, x in zip(S, v) if x}; assert p.name[:2] == '05' and law in (O, O2); special.add(tuple(v))
    total += len(seen)
assert len(special) == 2
print(f'1. {simplices} simplices, {total} vertices with constant 3/4, {len(special)} extremal vertices')

w, mul = certificate(O, data['extremal']['k'], data['extremal']['terms'], 311)
E = [[int(s == 0) for s in range(32)]] + [r for r, m in zip(R, mul) if m]
for q in data['extremal']['directions']:
    v = [0]*32
    for s, x in q: v[s] = x; assert w[s] > 0          # w + t v and w - t v are nonnegative for small t
    assert sum(v) == 0 and all(sum(x for s, x in enumerate(v) if s & m == m) == 0 for m in [*bits, *(a | b for a, b in combinations(bits, 2))])
    E.append(v)
assert all(sum(x*y for x, y in zip(r, g)) == 0 for r in E) and rank(E) == 31
assert rank(E[:-3]) == 28
print(f'2. {len(E)} linear equations of rank 31 at the extremal law; g solves them')

def move(p, s): return sum(p[i] for i in range(5) if s >> i & 1)
copies = {}
for p in permutations(bits):
    law = [0]*32; h = [0]*32
    for s in range(32): h[move(p, s)] = g[s]; law[move(p, s)] = O.get(s, 0)
    copies.setdefault(tuple(h), set()).add(tuple(law))
marg = lambda l: [sum(x for s, x in enumerate(l) if s & i) for i in bits]
for laws in copies.values():
    for a, b in combinations(laws, 2): assert sum(x != y for x, y in zip(marg(a), marg(b))) >= 2
print(f'3. {len(copies)} relabelled functions, {sum(map(len, copies.values()))} relabelled pairs')
assert tuple(O2.get(s, 0) for s in range(32)) in copies[tuple(g)]

H = [8*(4-g[s]) + sum((s & (1 | u | v)).bit_count() - 1 for u in (2, 16) for v in (4, 8)) for s in range(32)]
assert min(H) == 0 and {s for s in range(32) if H[s] == 0} == set(O)
assert sum(x*H[s] for s, x in O.items()) == 0 and all(g[s] for s in range(1, 32)) and g[0] == 0
print('4. the function H is nonnegative and vanishes only on the three sets of the extremal law')

bad = 0
v, k, terms = data['vertices']['05'][0]; u = {s: x for s, x in zip([1, 6, 10, 12, 18], v) if x}
for alt in ([[terms[0][0], terms[0][1]+1], *terms[1:]], terms[:-1]):
    try: certificate(u, k, alt, 312)
    except AssertionError: bad += 1
try: certificate(O, data['extremal']['k'], data['extremal']['terms'], 312)
except AssertionError: bad += 1
assert bad == 3
print('5. three altered certificates rejected')
print('PASS')
