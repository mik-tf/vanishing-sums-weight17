#!/usr/bin/env python3
"""Independent exhaustive search for minimal vanishing sums of roots of unity, exact arithmetic.

Built from Mann's lemma (relative order squarefree, top prime p <= weight) and Proposition 2.3 of
Christie-Dykema-Klep (arXiv 2008.11268) ONLY.  No code of the authors is imported or copied.
No floats anywhere: every root of unity is an integer exponent mod N (zeta_N^x, N = product of the
primes <= WMAX), every value is an exact integer vector in the basis prod_i omega_i^{c_i}
(0 <= c_i <= q_i - 2) of Z[zeta_m], m squarefree, i.e. the sum reduced modulo the cyclotomic
polynomials Phi_{q_i}.  Sums are multisets (multiplicities allowed, height not assumed).

Search at weight w (all classes of weight < w known):
  for each prime p <= w, m' = product of primes below p, M = lcm(2, m'):
    h = sum_j nu_p^j f_j with f_j multisets in mu_{m'} (Prop 2.3), rotated so that f_0 has least
    weight a (p*a <= w) and contains 1.  h vanishes iff all val(f_j) equal; h is minimal iff
    (i) val(f_0) != 0, (ii) no f_j has a vanishing proper nonempty subsum, (iii) no value z is a
    proper nonempty subsum value of every f_j.
  Candidates for f_j (j >= 1): g in mu_{m'} with val(g) = val(f_0), no vanishing proper subsum.
    Then f_0 + (-g) is vanishing; split into minimal vanishing sums Y_1..Y_k (k <= a).  Each Y_i
    holds at least one term of f_0 (else g would have a vanishing proper subsum), so g is
    -(union of Y_i minus P_i) where the P_i partition f_0.  The Y_i come from the lower weight
    classes (weight < w for every prime p >= 3).
  Then all tuples (f_1..f_{p-1}) of total weight w - a are tried and (iii) is checked exactly.
Every class found is re-verified by a separate exact brute force (meet in the middle over all
subsets), not by Proposition 2.3.

Usage: python3 -I vsr_exact.py WMAX [out.json]
"""
import sys, time, json, itertools
from math import gcd
from collections import Counter
import numpy as np

WMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
OUT = sys.argv[2] if len(sys.argv) > 2 else None
# third argument 'notimings': leave the run times out of the output file, so two runs write the same bytes
NOTIMINGS = len(sys.argv) > 3 and sys.argv[3] == 'notimings'


def primes_upto(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


PR = primes_upto(max(WMAX, 2))
N = 1
for q in PR:
    N *= q
HALF = N // 2


def lcm(a, b):
    return a * b // gcd(a, b)


def canon(S):
    """Canonical representative of a multiset of exponents mod N up to rotation (exact)."""
    best = None
    for x0 in set(S):
        t = tuple(sorted((s - x0) % N for s in S))
        if best is None or t < best:
            best = t
    return best


def rel_order(S):
    """Relative order of canonical S (contains 0): lcm of element orders."""
    r = 1
    for s in S:
        r = lcm(r, N // gcd(N, s))
    return r


# ---------- exact vectors in Z[zeta_m], m squarefree -------------------------------------------
_vec_cache = {}


def basis_vec(qs, k):
    """Vector of zeta_m^k, m = prod(qs), in the tensor basis; k mod m; c_i = k mod q_i."""
    key = (qs, k)
    v = _vec_cache.get(key)
    if v is not None:
        return v
    v = np.ones(1, dtype=np.int16)
    for q in qs:
        c = k % q
        u = np.zeros(q - 1, dtype=np.int16)
        if c < q - 1:
            u[c] = 1
        else:
            u[:] = -1
        v = np.kron(v, u)
    _vec_cache[key] = v
    return v


def elt_vec(qs, m, x):
    """x: exponent mod N of an element of mu_m."""
    step = N // m
    assert x % step == 0
    return basis_vec(qs, (x // step) % m)


def ms_vec(qs, m, ms):
    v = np.zeros(basis_vec(qs, 0).shape[0], dtype=np.int16)
    for x in ms:
        v = v + elt_vec(qs, m, x)
    return v


def sub_rows(qs, m, ms):
    """All sub-multiset values as rows of an array; returns (rows, sizes, total weight)."""
    cnt = Counter(ms)
    dim = basis_vec(qs, 0).shape[0]
    rows = np.zeros((1, dim), dtype=np.int16)
    sizes = np.zeros(1, dtype=np.int16)
    for x, c in cnt.items():
        ev = elt_vec(qs, m, x)
        parts = [rows + t * ev for t in range(c + 1)]
        szs = [sizes + t for t in range(c + 1)]
        rows = np.concatenate(parts)
        sizes = np.concatenate(szs)
    return rows, sizes, len(ms)


def has_vanishing_proper(qs, m, ms):
    rows, sizes, w = sub_rows(qs, m, ms)
    mask = (sizes > 0) & (sizes < w)
    z = ~rows.any(axis=1)
    return bool((z & mask).any())


def proper_keys(qs, m, ms):
    rows, sizes, w = sub_rows(qs, m, ms)
    mask = (sizes > 0) & (sizes < w)
    return frozenset(r.tobytes() for r in rows[mask])


# ---------- independent exact verifier (not Proposition 2.3) -----------------------------------
def brute_minimal_vanishing(S):
    """Exact: S (list of exponents mod N) vanishes and no proper nonempty subset does.
    Meet in the middle over all subsets in the tensor basis of Z[zeta_r], r = relative order."""
    S = list(S)
    S0 = canon(S)
    r = rel_order(S0)
    qs = tuple(q for q in PR if r % q == 0)
    if r != int(np.prod(qs)):
        return False  # not squarefree (Mann's lemma says it cannot be minimal)
    vecs = [elt_vec(qs, r, x) for x in S0]
    w = len(vecs)
    h = w // 2
    A, B = vecs[:h], vecs[h:]

    def allsub(V):
        dim = vecs[0].shape[0]
        rows = np.zeros((1, dim), dtype=np.int16)
        for v in V:
            rows = np.concatenate([rows, rows + v])
        return rows  # row index bit i = term i chosen

    ra, rb = allsub(A), allsub(B)
    if (ra[-1] + rb[-1]).any():
        return False  # does not vanish
    d = {}
    for i in range(ra.shape[0]):
        d.setdefault(ra[i].tobytes(), []).append(i)
    full_a, full_b = ra.shape[0] - 1, rb.shape[0] - 1
    for j in range(rb.shape[0]):
        for i in d.get((-rb[j]).tobytes(), ()):
            if (i, j) != (0, 0) and (i, j) != (full_a, full_b):
                return False
    return True


# ---------- the search -------------------------------------------------------------------------
def set_partitions(n):
    """All set partitions of range(n) as lists of blocks."""
    def rec(i, blocks):
        if i == n:
            yield [list(b) for b in blocks]
            return
        for b in blocks:
            b.append(i)
            yield from rec(i + 1, blocks)
            b.pop()
        blocks.append([i])
        yield from rec(i + 1, blocks)
        blocks.pop()
    yield from rec(0, [])


def search_weight(w, L, stats):
    found = set()
    for p in [q for q in PR if q <= w]:
        if p == 2:
            if w == 2:  # f_0 = f_1 = 1 (a=1); a >= 2 fails (iii)
                found.add(canon([0, HALF]))
            continue
        qs = tuple(q for q in PR if q < p)
        mp = 1
        for q in qs:
            mp *= q
        M = lcm(2, mp)
        Nm = N // mp
        elts = [Nm * k for k in range(mp)]
        cls_by_w = {}
        for c in range(2, w):
            cls_by_w[c] = [(S, rel_order(S)) for S in L.get(c, []) if M % rel_order(S) == 0]
        memoE = {}

        def E(P, bmax):
            key = (P, bmax)
            if key in memoE:
                return memoE[key]
            out = set()
            cP = Counter(P)
            for c in range(len(P) + 1, len(P) + bmax + 1):
                for S, r in cls_by_w.get(c, ()):
                    for s in set(S):
                        t = (P[0] - s) % N
                        Y = [(y + t) % N for y in S]
                        cY = Counter(Y)
                        if any(cY[x] < k for x, k in cP.items()):
                            continue
                        cY.subtract(cP)
                        g = []
                        ok = True
                        for x, k in cY.items():
                            if k:
                                gx = (x + HALF) % N
                                if gx % Nm:
                                    ok = False
                                    break
                                g.extend([gx] * k)
                        if ok:
                            out.add(tuple(sorted(g)))
            memoE[key] = out
            return out

        for a in range(1, w // p + 1):
            bmax = w - (p - 1) * a
            for tail in itertools.combinations_with_replacement(elts, a - 1):
                f0 = tuple(sorted((0,) + tail))
                v0 = ms_vec(qs, mp, f0)
                if not v0.any():
                    continue                              # (i)
                if a > 1 and has_vanishing_proper(qs, mp, f0):
                    continue                              # (ii) for f_0
                # candidates g
                cand = set()
                for part in set_partitions(a):
                    blocks = [tuple(sorted(f0[i] for i in blk)) for blk in part]
                    def rec(i, acc):
                        if i == len(blocks):
                            cand.add(tuple(sorted(acc)))
                            return
                        for g in E(blocks[i], bmax):
                            if len(acc) + len(g) <= bmax:
                                rec(i + 1, acc + list(g))
                    rec(0, [])
                byw = {}
                keys = {}
                for g in cand:
                    if len(g) < a:
                        continue
                    vg = ms_vec(qs, mp, g)
                    assert (vg == v0).all()               # automatic from construction; checked
                    if has_vanishing_proper(qs, mp, g):
                        continue                          # (ii)
                    byw.setdefault(len(g), []).append(g)
                    if a > 1:
                        keys[g] = proper_keys(qs, mp, g)
                stats['cand'] += sum(len(v) for v in byw.values())
                if not byw:
                    continue
                key0 = proper_keys(qs, mp, f0) if a > 1 else frozenset()
                ws = sorted(byw)
                # reachable total weights with r positions
                reach = [{0}]
                for _ in range(p - 1):
                    reach.append({s + x for s in reach[-1] for x in ws})
                target = w - a
                if target not in reach[p - 1]:
                    continue
                f0shift = list(f0)

                def dfs(j, rem, acc, inter):
                    # j positions filled (1..j), rem weight left, positions left = p-1-j
                    left = p - 1 - j
                    if left == 0:
                        if rem == 0 and (a == 1 or not inter):   # (iii)
                            h = list(f0shift)
                            for jj, g in enumerate(acc, start=1):
                                sh = jj * (N // p)
                                h.extend((x + sh) % N for x in g)
                            found.add(canon(h))
                            stats['tuples'] += 1
                        return
                    for b in ws:
                        if (rem - b) not in reach[left - 1]:
                            continue
                        for g in byw[b]:
                            acc.append(g)
                            dfs(j + 1, rem - b, acc, (inter & keys[g]) if a > 1 else inter)
                            acc.pop()

                dfs(0, target, [], key0)
    return found


def main():
    L = {}
    t_all = time.time()
    timings = {}
    for w in range(2, WMAX + 1):
        t0 = time.time()
        stats = {'cand': 0, 'tuples': 0}
        found = search_weight(w, L, stats)
        L[w] = sorted(found)
        t1 = time.time()
        bad = sum(1 for S in L[w] if not brute_minimal_vanishing(S))
        t2 = time.time()
        timings[w] = (t1 - t0, t2 - t1)
        print("w=%d classes=%d verified_exact_bad=%d cand=%d tuples=%d search_s=%.2f verify_s=%.2f" %
              (w, len(L[w]), bad, stats['cand'], stats['tuples'], t1 - t0, t2 - t1), flush=True)
    print("total_s=%.2f N=%d" % (time.time() - t_all, N), flush=True)
    if OUT:
        data = {'N': N, 'classes': {str(w): [list(S) for S in L[w]] for w in L}}
        if not NOTIMINGS:
            data['timings'] = {str(w): v for w, v in timings.items()}
        json.dump(data, open(OUT, 'w'))


if __name__ == '__main__':
    main()
