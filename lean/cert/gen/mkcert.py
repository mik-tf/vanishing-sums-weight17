#!/usr/bin/env python3
"""M4 piece generator. Reads gen output (gen_wNN.out), writes piece files (one decide +kernel
theorem each) under OUT. usage: mkcert.py GEN_OUT W OUT [params]   (W >= 3; W2 is hand written)
Writes OUT/W{W}.lean and OUT/W{W}/{Data,Chk,Grp*,T*,Keys,K*,S*,Plan,Cov*,Canon*}.lean (lake modules
VSCert.W{W}...). Params: T=60 cover=1000 gt=100000 ctheo=60 ..."""
import sys, os, re, math, json
N = 510510; PR = [2, 3, 5, 7, 11, 13, 17]; BIG = 1000000
B = 524288
def pack(l):
    a = len(l)
    for x in l: a = a * B + x
    return a
def packrev(l): return pack(l[::-1])
def lst(l): return '[' + ','.join(map(str, l)) + ']'
def llst(L): return '[' + ','.join(lst(l) for l in L) + ']'
def ints(s): return [int(x) for x in s.split(',')] if s else []
def ll(s): return [ints(x) for x in s.split(';')] if s else []

def parse(fn, W):
    cls = {}; cur = None; g = None; groups = []; LP = {}
    sec = None; total = {}
    for line in open(fn):
        line = line.rstrip('\n')
        t = line.split(' ')
        if t[0] == 'WEIGHT': sec = int(t[1]); continue
        if t[0] == 'CLS': cls[int(t[1])] = ll(' '.join(t[2:])); continue
        if t[0] == 'TOTAL': total[int(t[1])] = (int(t[2]), int(t[3])); continue
        if sec != W: continue
        if t[0] == 'LP': LP[int(t[1])] = ll(' '.join(t[2:]))
        elif t[0] == 'GRP':
            g = dict(p=int(t[2]), a=int(t[3]), f0=ints(t[4]), nparts=int(t[5]), ncls=int(t[6]),
                     PB={}, PBC=[], NODE={}, T=[], C=[])
            groups.append(g)
        elif t[0] == 'C': g['C'] = ll(' '.join(t[2:])); assert len(g['C']) == int(t[1])
        elif t[0] == 'PB': g['PB'][int(t[1])] = (int(t[2]), int(t[3]))
        elif t[0] == 'PBC': g['PBC'].append((int(t[1]), int(t[2]), int(t[3]), int(t[4]), int(t[5])))
        elif t[0] == 'NODE':
            path = ints(t[1]) if t[1] != '' else []
            rest = t[2:] if t[1] != '' else t[2:]
            # tokens: path nodes tups ncs kids...; empty path gives t[1]==''
            nodes, tups, ncs = int(rest[0]), int(rest[1]), int(rest[2])
            kids = {}
            for k in [x for x in rest[3:] if x]:
                i, n, tt = map(int, k.split(':')); kids[i] = (n, tt)
            g['NODE'][tuple(path)] = (nodes, tups, ncs, kids)
        elif t[0] == 'T': g['T'].append((tuple(ints(t[1])), int(t[2]), int(t[3])))
    return cls, LP, groups, total

# ---------- split trees ----------
class SplitBuilder:
    def __init__(s, g, target, rate):
        s.g = g; s.target = target; s.rate = rate; s.p = g['p']
    def cost(s, pre, lo, hi):
        nd = s.g['NODE'].get(tuple(pre))
        if nd is None: return 0
        return s.rate * sum(n for i, (n, t) in nd[3].items() if lo <= i < hi)
    def partition(s, pre, lo, hi):
        """greedy cut points of [lo,hi) at the level below pre"""
        nd = s.g['NODE'].get(tuple(pre))
        ncs = nd[2] if nd else 0
        cuts = []; acc = 0; start = lo
        for i in range(lo, min(hi, ncs)):
            c = s.cost(pre, i, i + 1)
            if acc + c > s.target and i > start:
                cuts.append(i); acc = 0; start = i
            acc += c
        return cuts
    def build(s, pre, lo, hi, root=False):
        """returns Split as nested ('job',) / ('node', cuts, kids)"""
        c = s.cost(pre, lo, hi)
        if c <= s.target: return ('job',)
        if hi - lo == 1:
            if len(pre) > s.p - 3: return ('job',)
            sub = pre + [lo]
            if tuple(sub) not in s.g['NODE']: return ('job',)
            return s.node(sub, 0, BIG)
        assert root, (pre, lo, hi)
        return s.node(pre, lo, hi)
    def node(s, pre, lo, hi):
        cuts = s.partition(pre, lo, hi)
        bounds = [lo] + cuts + [hi]
        kids = [s.build(pre, bounds[k], bounds[k + 1]) for k in range(len(cuts) + 1)]
        return ('node', cuts, kids)

def split_lean(sp):
    if sp[0] == 'job': return 'Split.job'
    return 'Split.node ' + lst(sp[1]) + ' [' + ','.join('(' + split_lean(k) + ')' for k in sp[2]) + ']'

def jobs_of(sp, pre, lo, hi):
    if sp[0] == 'job': return [(pre, lo, hi)]
    _, cuts, kids = sp
    if hi == lo + 1: pre, lo, hi = pre + [lo], 0, BIG
    bounds = [lo] + cuts + [hi]; out = []
    for k, kid in enumerate(kids): out += jobs_of(kid, pre, bounds[k], bounds[k + 1])
    return out

def tuples_of(g, pre, lo, hi):
    n = len(pre); H = []; K = []
    for path, h, k in g['T']:
        if list(path[:n]) == pre and lo <= path[n] < hi: H.append(h); K.append(k)
    return H, K

# ---------- candidate chunks ----------
def cand_jobs(g, target, ra, rb):
    """CJob ranges (b0,b1,c0,c1): cost = ra*nraw + rb*nvp"""
    PB = g['PB']; out = []; b = 0; n = g['nparts']
    pc = lambda b: ra * PB[b][0] + rb * PB[b][1]
    while b < n:
        if pc(b) > target:
            ch = sorted(x for x in g['PBC'] if x[0] == b)
            if not ch: out.append((b, b + 1, 0, BIG)); b += 1; continue
            c = 0; accs = 0; start = 0; segs = []
            for (_, c0, c1, nr, nv) in ch:
                cst = ra * nr + rb * nv
                if accs + cst > target and c0 > start: segs.append((start, c0)); start = c0; accs = 0
                accs += cst
            segs.append((start, BIG))
            for (s0, s1) in segs: out.append((b, b + 1, s0, s1))
            b += 1
        else:
            acc = 0; b0 = b
            while b < n and pc(b) <= target and (b == b0 or acc + pc(b) <= target): acc += pc(b); b += 1
            out.append((b0, b, 0, BIG))
    # cTile ends at b == BIG: stretch a trailing full range, else add an empty tail job
    if out and out[-1][2] == 0 and out[-1][3] == BIG: out[-1] = (out[-1][0], BIG, 0, BIG)
    else: out.append((n, BIG, 0, BIG))
    return out

def rows(g):
    r = 1
    from collections import Counter
    for c in Counter(g).values(): r *= c + 1
    return r

def s_jobs(C, target, rate_row):
    out = []; i = 0; n = len(C)
    while i < n:
        acc = 0; j = i
        while j < n and (j == i or acc + rate_row * rows(C[j]) <= target): acc += rate_row * rows(C[j]); j += 1
        out.append((i, j)); i = j
    return out

# ---------- writing ----------
NS = 'VanishingSums.Search'
def hdr(imports, w, prof=False):
    t = 'import VanishingSums.T9c\n' + ''.join('import %s\n' % m for m in imports)
    t += 'open VanishingSums VanishingSums.Search\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
    if prof: t += 'set_option profiler true\nset_option profiler.threshold 1000\n'
    return t + '\nnamespace VSCert.W%d\n\n' % w
def ftr(w): return '\nend VSCert.W%d\n' % w
def prim(): return lst(PR)

def write(fn, txt):
    os.makedirs(os.path.dirname(fn), exist_ok=True)
    open(fn, 'w').write(txt)

def main():
    gen, W, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    par = dict(x.split('=') for x in sys.argv[4:])
    cls, LP, groups, total = parse(gen, W)
    Cw = cls[W]
    ntup = sum(len(g['T']) for g in groups)
    assert ntup == total[W][0], (ntup, total[W])
    assert len(Cw) == total[W][1]
    exp = {14: (2146, 518), 15: (4476, 1126), 16: (11970, None), 17: (35838, None)}
    if W in exp:
        assert ntup == exp[W][0], ntup
        if exp[W][1] is not None: assert len(Cw) == exp[W][1], len(Cw)
    keys = [k for g in groups for (_, _, k) in g['T']]
    ck = sorted(pack(l) for l in Cw)
    assert sorted(set(keys)) == ck, 'claimed keys vs Cw'
    assert ck == sorted(set(ck))
    coverN = int(par.get('cover', 1000))
    cstarts = list(range(0, len(ck), coverN)) if ck else [0]
    ts = [0] + [ck[s0] for s0 in cstarts[1:]]
    rngs = [(ts[i], ts[i + 1] if i + 1 < len(ts) else None) for i in range(len(ts))]
    def inrng(k, lo, hi): return lo <= k and (hi is None or k < hi)
    T = float(par.get('T', 60)); rate = float(par.get('rate', 0.0155))
    ra = float(par.get('ra', 0.0005)); rb = float(par.get('rb', 0.01)); rrow = float(par.get('rrow', 0.001))
    Fjob = float(par.get('F', 1.0)); gt = int(par.get('gt', 100000))
    gi = {id(g): i for i, g in enumerate(groups)}
    D = os.path.join(out, 'W%d' % W)
    sizes = {}
    def emit(name, txt):
        write(os.path.join(D, name + '.lean'), txt); sizes[name] = len(txt)
    prev = 'VSCert.W%d.Data' % (W - 1)
    # ---- splits
    for g in groups:
        g['split'] = SplitBuilder(g, T, rate).build([], 0, BIG, root=True) if g['NODE'] else ('job',)
    # ---- Data
    txt = hdr(['VanishingSums.Cert', prev], W)
    for i, g in enumerate(groups):
        txt += 'def F0_%d : List Nat := %s\ndef C_%d : List (List Nat) := %s\n' % (i, lst(g['f0']), i, llst(g['C']))
    gchunks = []; cur = []; acc = 0
    for i, g in enumerate(groups):
        if cur and acc + g['nparts'] > gt: gchunks.append(cur); cur = []; acc = 0
        cur.append(i); acc += g['nparts']
    if cur: gchunks.append(cur)
    for k, ch in enumerate(gchunks):
        txt += '\ndef Gc_%d : List Grp := [%s]\n' % (k, ',\n '.join(
            '{ p := %d, a := %d, f0 := F0_%d, C := C_%d, split := %s }' % (
                groups[i]['p'], groups[i]['a'], i, i, split_lean(groups[i]['split'])) for i in ch))
    txt += '\ndef Gp : List (List Grp) := [%s]\ndef G : List Grp := Gp.flatten\n' % ','.join('Gc_%d' % k for k in range(len(gchunks)))
    txt += '\ndef Cw : List Nat := %s\ndef ts : List Nat := %s\n' % (lst(ck), lst(ts))
    LpAll = sorted(LP.items())
    txt += 'def Lp : List (Nat × List (List Nat)) := [%s]\n' % ','.join('(%d,%s)' % (p, llst(c)) for p, c in LpAll)
    txt += 'def Lb : List (List Nat) := VSCert.W%d.Lb ++ (VSCert.W%d.Cw).map (unpack %d)\n' % (W - 1, W - 1, W - 1)
    emit('Data', txt + ftr(W))
    mods = ['VSCert.W%d.Data' % W]
    # ---- Chk: lpOK, lpLenOK, zeroOK, sortedness
    txt = hdr(['VSCert.W%d.Data' % W], W)
    txt += 'theorem lp_ok : lpOK %d %s %d Lp Lb = true := by decide +kernel\n' % (N, prim(), W)
    txt += 'theorem lpl_ok : lpLenOK Lp = true := by decide +kernel\n'
    txt += 'theorem zero_ok : zeroOK %d Cw = true := by decide +kernel\n' % W
    txt += 'theorem sorted_ok : strictSorted Cw = true := by decide +kernel\n'
    emit('Chk', txt + ftr(W)); mods.append('VSCert.W%d.Chk' % W)
    # ---- Grp
    for k in range(len(gchunks)):
        txt = hdr(['VSCert.W%d.Data' % W], W, True)
        txt += 'theorem grp_%d : grpOK %d %s %d Gc_%d = true := by decide +kernel\n' % (k, N, prim(), W, k)
        emit('Grp%d' % k, txt + ftr(W)); mods.append('VSCert.W%d.Grp%d' % (W, k))
    # ---- tuple pieces
    tpieces = []; cur = []; acc = 0; idx = 0
    for g in groups:
        for (pre, lo, hi) in jobs_of(g['split'], [], 0, BIG):
            c = Fjob + SplitBuilder(g, T, rate).cost(pre, lo, hi)
            if cur and acc + c > T: tpieces.append(cur); cur = []; acc = 0
            cur.append((g, pre, lo, hi)); acc += c
    if cur: tpieces.append(cur)
    KBp = []
    for j, items in enumerate(tpieces):
        lits = []; pk = []
        for g, pre, lo, hi in items:
            H, K = tuples_of(g, pre, lo, hi)
            lits.append('{ p := %d, a := %d, f0 := F0_%d, C := C_%d, pre := %s, lo := %d, hi := %d, hints := %s, keys := %s }' % (
                g['p'], g['a'], gi[id(g)], gi[id(g)], lst(pre), lo, hi, lst(H), lst(K)))
            pk += K
        kb = [sorted(set(k for k in pk if inrng(k, lo, hi))) for (lo, hi) in rngs]
        assert sorted(set(pk)) == sorted(set(k for b in kb for k in b)), 'bucket cover'
        KBp.append(kb)
        txt = hdr(['VSCert.W%d.Data' % W], W, True)
        txt += 'def TJ_%d : List TJob := [%s]\n' % (j, ',\n '.join(lits))
        txt += 'def KB_%d : List (List Nat) := [%s]\n' % (j, ','.join(lst(b) for b in kb))
        txt += '\ntheorem tj_%d : TJ_%d.all (tjobOK %d %s %d) = true := by decide +kernel\n' % (j, j, N, prim(), W)
        txt += 'theorem bkt_%d : bucketOK (TJ_%d.flatMap (·.keys)) ts KB_%d = true := by decide +kernel\n' % (j, j, j)
        emit('T%d' % j, txt + ftr(W)); mods.append('VSCert.W%d.T%d' % (W, j))
    nT = len(tpieces)
    assert sorted(set(k for kb in KBp for b in kb for k in b)) == ck, 'buckets vs Cw'
    tmods = ['VSCert.W%d.T%d' % (W, j) for j in range(nT)]
    # ---- Keys
    txt = hdr(['VSCert.W%d.Data' % W] + tmods, W)
    txt += 'def Ps : List (List TJob) := [%s]\ndef KBs : List (List (List Nat)) := [%s]\ndef T : List TJob := Ps.flatten\n' % (
        ','.join('TJ_%d' % j for j in range(nT)), ','.join('KB_%d' % j for j in range(nT)))
    emit('Keys', txt + ftr(W)); mods.append('VSCert.W%d.Keys' % W)
    # ---- candidate (completeness) pieces
    cpieces = []; cur = []; acc = 0
    for g in groups:
        for (b0, b1, c0, c1) in cand_jobs(g, T, ra, rb):
            c = Fjob + sum(ra * g['PB'][b][0] + rb * g['PB'][b][1] for b in range(b0, min(b1, g['nparts']))) if c1 == BIG and c0 == 0 else Fjob + T / 2
            if cur and acc + c > T: cpieces.append(cur); cur = []; acc = 0
            cur.append((g, b0, b1, c0, c1)); acc += c
    if cur: cpieces.append(cur)
    for j, items in enumerate(cpieces):
        lits = ['{ p := %d, a := %d, f0 := F0_%d, C := C_%d, b0 := %d, b1 := %d, c0 := %d, c1 := %d }' % (
            g['p'], g['a'], gi[id(g)], gi[id(g)], b0, b1, c0, c1) for g, b0, b1, c0, c1 in items]
        txt = hdr(['VSCert.W%d.Data' % W], W, True)
        txt += 'def KJ_%d : List CJob := [%s]\n' % (j, ',\n '.join(lits))
        txt += '\ntheorem kj_%d : KJ_%d.all (cjobOK %d %s %d Lp) = true := by decide +kernel\n' % (j, j, N, prim(), W)
        emit('K%d' % j, txt + ftr(W)); mods.append('VSCert.W%d.K%d' % (W, j))
    nK = len(cpieces)
    # ---- soundness pieces
    spieces = []; cur = []; acc = 0
    for g in groups:
        if not g['C']: continue
        for (i0, i1) in s_jobs(g['C'], T, rrow):
            c = Fjob + rrow * sum(rows(x) for x in g['C'][i0:i1])
            if cur and acc + c > T: spieces.append(cur); cur = []; acc = 0
            cur.append((g, i0, i1)); acc += c
    if cur: spieces.append(cur)
    for j, items in enumerate(spieces):
        lits = ['{ p := %d, a := %d, f0 := F0_%d, C := C_%d, i0 := %d, i1 := %d }' % (
            g['p'], g['a'], gi[id(g)], gi[id(g)], i0, i1) for g, i0, i1 in items]
        txt = hdr(['VSCert.W%d.Data' % W], W, True)
        txt += 'def SJ_%d : List SJob := [%s]\n' % (j, ',\n '.join(lits))
        txt += '\ntheorem sj_%d : SJ_%d.all (sjobOK %d %s) = true := by decide +kernel\n' % (j, j, N, prim())
        emit('S%d' % j, txt + ftr(W)); mods.append('VSCert.W%d.S%d' % (W, j))
    nS = len(spieces)
    kmods = ['VSCert.W%d.K%d' % (W, j) for j in range(nK)]; smods = ['VSCert.W%d.S%d' % (W, j) for j in range(nS)]
    # ---- Plan
    txt = hdr(['VSCert.W%d.Keys' % W] + kmods + smods, W, True)
    txt += 'def Kp : List (List CJob) := [%s]\ndef K : List CJob := Kp.flatten\n' % ','.join('KJ_%d' % j for j in range(nK))
    txt += 'def Sp : List (List SJob) := [%s]\ndef S : List SJob := Sp.flatten\n' % ','.join('SJ_%d' % j for j in range(nS))
    txt += '\ntheorem plan_ok : planOK %d %s %d G T K S = true := by decide +kernel\n' % (N, prim(), W)
    txt += 'theorem hint_ok : hintsOK %d T = true := by decide +kernel\n' % N
    emit('Plan', txt + ftr(W)); mods.append('VSCert.W%d.Plan' % W)
    # ---- coverage chunks
    for i, (lo, hi) in enumerate(rngs):
        txt = hdr(['VSCert.W%d.Keys' % W], W, True)
        txt += 'theorem cov_%d : covChunk (unionAt KBs %d) %d (%s) Cw = true := by decide +kernel\n' % (
            i, i, lo, 'none' if hi is None else 'some %d' % hi)
        emit('Cov%d' % i, txt + ftr(W)); mods.append('VSCert.W%d.Cov%d' % (W, i))
    # ---- canon: one class per theorem, `ctheo` theorems per module (Cw indices, so tied to Cw)
    ctheo = int(par.get('ctheo', 60)); ncan = 0
    for m, k0 in enumerate(range(0, len(ck), ctheo)):
        txt = hdr(['VSCert.W%d.Data' % W], W, True)
        for t, ix in enumerate(range(k0, min(k0 + ctheo, len(ck)))):
            txt += 'theorem canon_%d_%d : canonPk %d %d (cOfKey %d (Cw.getD %d 0)) = true := by decide +kernel\n' % (
                m, t, N, W, W, ix)
        emit('Canon%d' % m, txt + ftr(W)); mods.append('VSCert.W%d.Canon%d' % (W, m)); ncan += 1
    # ---- the weight module
    L = []
    A = L.append
    A('import Mathlib\nimport VanishingSums.T9c\nimport VanishingSums.T7a\nimport VSCert.W%d\n' % (W - 1))
    for m in mods: A('import %s\n' % m)
    A('\n/-! Weight %d: `cert_%d` from `weight_step_lb`, the piece theorems of the modules above and\n`coverage_kb`. Generated by `lean/cert/gen/mkcert.py`. -/\n\n' % (W, W))
    A('namespace VSCert\n\nopen VanishingSums VanishingSums.Search\n\n')
    def mem_cases(name, n, thm, ind='  '):
        s = ind + 'intro P hP\n'
        s += ind + 'simp only [W%d.%s, List.mem_cons, List.not_mem_nil, or_false] at hP\n' % (W, name)
        if n == 0: return s + ind + 'exact absurd hP (by simp)\n'
        s += ind + 'rcases hP with ' + ' | '.join(['rfl'] * n) + '\n'
        for j in range(n): s += ind + '· exact W%d.%s\n' % (W, thm % j)
        return s
    A('theorem hT_%d : W%d.T.all (tjobOK N17 PR17 %d) = true := by\n  refine all_flatten_of _ W%d.Ps ?_\n' % (W, W, W, W))
    A(mem_cases('Ps', nT, 'tj_%d')); A('\n')
    A('theorem hK_%d : W%d.K.all (cjobOK N17 PR17 %d W%d.Lp) = true := by\n  refine all_flatten_of _ W%d.Kp ?_\n' % (W, W, W, W, W))
    A(mem_cases('Kp', nK, 'kj_%d')); A('\n')
    A('theorem hS_%d : W%d.S.all (sjobOK N17 PR17) = true := by\n  refine all_flatten_of _ W%d.Sp ?_\n' % (W, W, W))
    A(mem_cases('Sp', nS, 'sj_%d')); A('\n')
    A('theorem hG_%d : grpOK N17 PR17 %d W%d.G = true := by\n  unfold grpOK\n  refine all_flatten_of _ W%d.Gp ?_\n' % (W, W, W, W))
    A(mem_cases('Gp', len(gchunks), 'grp_%d')); A('\n')
    # coverage
    A('theorem hcov_%d : ∀ k, k ∈ W%d.T.flatMap (·.keys) ↔ k ∈ W%d.Cw := by\n' % (W, W, W))
    A('  have hb : ∀ j < W%d.Ps.length, bucketOK ((W%d.Ps.getD j []).flatMap (·.keys)) W%d.ts (W%d.KBs.getD j []) = true := by\n' % (W, W, W, W))
    A('    intro j hj\n    have hj\' : j < %d := hj\n' % nT)
    A('    interval_cases j\n')
    for j in range(nT): A('    · exact W%d.bkt_%d\n' % (W, j))
    R = len(rngs)
    A('  have hc : ∀ i c, (chunksOf W%d.ts)[i]? = some c → covChunk (unionAt W%d.KBs i) c.1 c.2 W%d.Cw = true := by\n' % (W, W, W))
    A('    intro i c hic\n    have hl : (chunksOf W%d.ts).length = %d := by rfl\n' % (W, R))
    A('    have hi : i < %d := hl ▸ chunks_idx_lt hic\n    interval_cases i\n' % R)
    for i, (lo, hi) in enumerate(rngs):
        A('    · have e : (chunksOf W%d.ts)[%d]? = some (%d, %s) := by rfl\n' % (W, i, lo, 'none' if hi is None else 'some %d' % hi))
        A('      rw [e] at hic\n      cases hic\n      exact W%d.cov_%d\n' % (W, i))
    A('  exact coverage_kb W%d.Ps W%d.KBs W%d.Cw W%d.ts (by rfl) (by rfl) hb hc\n\n' % (W, W, W, W))
    prevc = 'cert_%d' % (W - 1)
    A('theorem lbf_%d (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) : LbFacts ζ %d W%d.Lb :=\n' % (W, W, W))
    A('  lbFacts_step ζ %d W%d.Lb (W%d.Cw.map (unpack %d)) (lbf_%d ζ hζ) (cert_%d ζ hζ)\n\n' % (
        W - 1, W - 1, W - 1, W - 1, W - 1, W - 1))
    A('theorem cert_%d (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N17) :\n' % W)
    A('    SoundL ζ (W%d.Cw.map (unpack %d)) %d ∧ CompleteW ζ (W%d.Cw.map (unpack %d)) %d ∧\n' % (W, W, W, W, W, W))
    A('      (∀ l ∈ W%d.Cw.map (unpack %d), 0 ∈ l) ∧ (∀ l ∈ W%d.Cw.map (unpack %d), ∀ x ∈ l, x < N17) :=\n' % (W, W, W, W))
    A('  weight_step_lb ζ hζ %d (by norm_num) (by norm_num) W%d.Lb (lbf_%d ζ hζ) W%d.Lp W%d.G W%d.T W%d.K W%d.S W%d.Cw\n' % (
        W, W, W, W, W, W, W, W, W))
    A('    W%d.lp_ok W%d.plan_ok hT_%d hK_%d hS_%d hG_%d W%d.lpl_ok W%d.hint_ok W%d.zero_ok hcov_%d\n\n' % (
        W, W, W, W, W, W, W, W, W, W))
    A('#print axioms cert_%d\n\nend VSCert\n' % W)
    write(os.path.join(out, 'W%d.lean' % W), ''.join(L))
    print('W%d' % W, 'tuple', nT, 'cand', nK, 'sound', nS, 'grp', len(gchunks), 'cov', R, 'canon', ncan,
          'tuples', ntup, 'classes', len(Cw), 'bytes', sum(sizes.values()), 'data', sizes['Data'],
          'max', max(sizes.values()))

main()
