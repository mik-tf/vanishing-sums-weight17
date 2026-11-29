import VanishingSums.Search

/-!
# M4: certificate functions (core Lean, imports `Search` only)

Design: `research/vanishing-sums/m4-design.md`, Section 1.2. Every function is structural
recursion or a fold, so the kernel evaluates it (`decide +kernel`).

Data convention (unpack unchanged): `unpack w (pack l) = l.reverse`, so the packed natural of the
class with sorted canonical list `l` is `pack l.reverse`, and `unpack w c = l`. `canonKey` keys are
`pack l` (the "key" form); `cOfKey w k = pack (unpack w k)` converts a key to the packed natural.
-/

namespace VanishingSums.Search

/-! ## Prime data (the `let`s of `searchP`) -/

def qsOf (PR : List Nat) (p : Nat) : List Nat := PR.filter (· < p)
def mpOf (PR : List Nat) (p : Nat) : Nat := (qsOf PR p).foldl (· * ·) 1
def NmOf (N : Nat) (PR : List Nat) (p : Nat) : Nat := N / mpOf PR p
def NMOf (N : Nat) (PR : List Nat) (p : Nat) : Nat :=
  N / (if mpOf PR p % 2 == 0 then mpOf PR p else 2 * mpOf PR p)
def bmaxOf (w p a : Nat) : Nat := w - (p - 1) * a

/-- Lower classes usable for prime `p` at weight `w`: window `|S| + (p - 2) ≤ w`, inside `μ_M`. -/
def clsOf (N : Nat) (PR : List Nat) (w p : Nat) (L : List (List Nat)) : List (List Nat) :=
  L.filter fun S => 2 ≤ S.length && S.length + (p - 2) ≤ w && S.all (· % NMOf N PR p == 0)

def f0Ok (N : Nat) (PR : List Nat) (p a : Nat) (f0 : List Nat) : Bool :=
  let qs := qsOf PR p
  let Nm := NmOf N PR p
  !(isZ (msVec qs Nm f0) || (1 < a && hasVP qs Nm f0))

/-- All groups `(p, a, f0)`, in the order of `searchP`. -/
def allF0 (N : Nat) (PR : List Nat) (w : Nat) : List (Nat × Nat × List Nat) :=
  (PR.filter fun p => 3 ≤ p && p ≤ w).flatMap fun p =>
    (List.range (w / p)).flatMap fun a0 =>
      let a := a0 + 1
      let elts := (List.range (mpOf PR p)).map (NmOf N PR p * ·)
      (cwr elts (a - 1)).filterMap fun tail =>
        let f0 := isort (0 :: tail)
        if f0Ok N PR p a f0 then some (p, a, f0) else none

/-! ## Candidate sets -/

def candOk (N : Nat) (PR : List Nat) (p a : Nat) (f0 g : List Nat) : Bool :=
  let qs := qsOf PR p
  let Nm := NmOf N PR p
  g.all (· < N) && g.all (· % Nm == 0) && a ≤ g.length &&
    msVec qs Nm g == msVec qs Nm f0 && !hasVP qs Nm g

/-- Raw candidates: set partitions of `f0` at positions `[b0, b1)`; the first block uses `cls`
sliced to `[c0, c1)`, the other blocks all of `cls`. -/
def rawChunk (N : Nat) (PR : List Nat) (w p : Nat) (cls : List (List Nat)) (a : Nat)
    (f0 : List Nat) (b0 b1 c0 c1 : Nat) : List (List Nat) :=
  let Nm := NmOf N PR p
  let bmax := bmaxOf w p a
  let half := N / 2
  let clsF := (cls.drop c0).take (c1 - c0)
  (((setParts f0).drop b0).take (b1 - b0)).flatMap fun blocks =>
    prodCands bmax (blocks.mapIdx fun i P => ecand N half Nm (if i == 0 then clsF else cls) P bmax)

def candCompl (N : Nat) (PR : List Nat) (w p : Nat) (cls : List (List Nat)) (a : Nat)
    (f0 : List Nat) (C : List (List Nat)) (b0 b1 c0 c1 : Nat) : Bool :=
  let K := C.map pack
  (rawChunk N PR w p cls a f0 b0 b1 c0 c1).all fun g =>
    K.contains (pack g) || !candOk N PR p a f0 g

def candSound (N : Nat) (PR : List Nat) (p a : Nat) (f0 : List Nat) (C : List (List Nat))
    (i0 i1 : Nat) : Bool :=
  ((C.drop i0).take (i1 - i0)).all (candOk N PR p a f0)

/-! ## Tuples -/

/-- `dfs` emitting the raw tuple `h`, no `canonKey`. -/
def dfsH (N shift a : Nat) (reach : List (List Nat)) (cs : List (List Nat × List (List Int))) :
    Nat → Nat → Nat → List Nat → List (List Int) → List (List Nat)
  | 0, _, rem, h, inter => if rem == 0 && (a == 1 || inter.isEmpty) then [h] else []
  | left + 1, j, rem, h, inter =>
    cs.flatMap fun gk =>
      let b := gk.1.length
      if b ≤ rem && (reach.getD left []).contains (rem - b) then
        dfsH N shift a reach cs left (j + 1) (rem - b) (h ++ gk.1.map fun x => (x + j * shift) % N)
          (if a == 1 then inter else inter.filter fun r => gk.2.contains r)
      else []

/-- Follow the fixed candidate indices `pre`, then iterate the candidates at positions `[lo, hi)`
at the next level, then `dfsH` below. Args `pre lo hi left j rem h inter`. -/
def dfsJob (N shift a : Nat) (reach : List (List Nat))
    (cs : List (List Nat × List (List Int))) :
    List Nat → Nat → Nat → Nat → Nat → Nat → List Nat → List (List Int) → List (List Nat)
  | [], _, _, 0, j, rem, h, inter => dfsH N shift a reach cs 0 j rem h inter
  | [], lo, hi, left + 1, j, rem, h, inter =>
    ((cs.drop lo).take (hi - lo)).flatMap fun gk =>
      let b := gk.1.length
      if b ≤ rem && (reach.getD left []).contains (rem - b) then
        dfsH N shift a reach cs left (j + 1) (rem - b) (h ++ gk.1.map fun x => (x + j * shift) % N)
          (if a == 1 then inter else inter.filter fun r => gk.2.contains r)
      else []
  | _ :: _, _, _, 0, _, _, _, _ => []
  | i :: pre, lo, hi, left + 1, j, rem, h, inter =>
    match cs[i]? with
    | none => []
    | some gk =>
      let b := gk.1.length
      if b ≤ rem && (reach.getD left []).contains (rem - b) then
        dfsJob N shift a reach cs pre lo hi left (j + 1) (rem - b)
          (h ++ gk.1.map fun x => (x + j * shift) % N)
          (if a == 1 then inter else inter.filter fun r => gk.2.contains r)
      else []

def tupJob (N : Nat) (PR : List Nat) (w p a : Nat) (f0 : List Nat) (C : List (List Nat))
    (pre : List Nat) (lo hi : Nat) : List (List Nat) :=
  if !f0Ok N PR p a f0 then [] else
  let qs := qsOf PR p
  let Nm := NmOf N PR p
  let cs := C.map fun g => (g, if 1 < a then properKeys qs Nm g else [])
  let key0 := if 1 < a then properKeys qs Nm f0 else []
  let reach := reachTab (dedupS (isort (C.map List.length))) (w - a) (p - 1)
  dfsJob N (N / p) a reach cs pre lo hi (p - 1) 1 (w - a) f0 key0

/-- Rotation-shift hint: the shift `x0` (an element of `h`) with `isort (h - x0)` canonical. -/
def hintOf (N : Nat) (h : List Nat) : Nat :=
  let k := (canonKey N h).1
  ((dedupS (isort h)).find? fun x0 => pack (isort (h.map fun s => (s + N - x0) % N)) == k).getD 0

/-- Key of a tuple under the hint: one shift, one sort, one pack. -/
def hkey (N : Nat) (h : List Nat) (x0 : Nat) : Nat := pack (isort (h.map fun s => (s + N - x0) % N))

/-- Tuples, hints and claimed keys agree (lengths too). -/
def chkL (N : Nat) : List (List Nat) → List Nat → List Nat → Bool
  | [], [], [] => true
  | h :: hs, x :: xs, k :: ks => hkey N h x == k && chkL N hs xs ks
  | _, _, _ => false

/-! ## Coverage and canonical packed classes -/

/-- Keys (in `canonKey` form) of the range `[lo, hi)`, deduplicated and sorted, equal the
claimed class keys `Cw` of that range. -/
def covChunk (keys : List Nat) (lo : Nat) (hi : Option Nat) (Cw : List Nat) : Bool :=
  let inR := fun k => lo ≤ k && hi.all (k < ·)
  (msortD ((keys.filter inR).map ((·, ([] : List Nat))))).map (·.1) == Cw.filter inR

/-- Chunks of the cut points `ts` (`ts.head = 0`): `[t0, t1), …, [t_{n-1}, ∞)`. -/
def chunksOf : List Nat → List (Nat × Option Nat)
  | [] => []
  | [t] => [(t, none)]
  | t :: u :: r => (t, some u) :: chunksOf (u :: r)

/-- The range `[lo, hi)` membership predicate of `covChunk`. -/
def inR (lo : Nat) (hi : Option Nat) (k : Nat) : Bool := lo ≤ k && hi.all (k < ·)

/-- Bucketed keys: `kb[i]` holds exactly the keys of `keys` in chunk `i` of `ts`. -/
def bucketOK (keys ts : List Nat) (kb : List (List Nat)) : Bool :=
  kb.length == (chunksOf ts).length &&
  ((chunksOf ts).zip kb).all fun cb => covChunk keys cb.1.1 cb.1.2 cb.2

/-- The claimed keys of chunk `i`, over all tuple pieces. -/
def unionAt (KBs : List (List (List Nat))) (i : Nat) : List Nat := KBs.flatMap (·.getD i [])

/-- Key form to packed natural (`pack l` to `pack l.reverse`, i.e. the data convention). -/
def cOfKey (w k : Nat) : Nat := pack (unpack w k)

/-- The packed natural `c` (`= pack l.reverse`) encodes a canonical class: `l = unpack w c`. -/
def canonPk (N w c : Nat) : Bool :=
  let l := unpack w c
  pack l.reverse == c && canonKey N l == (pack l, l)

def strictSorted : List Nat → Bool
  | a :: b :: r => a < b && strictSorted (b :: r)
  | _ => true

/-! ## The tuple split tree -/

def BIG : Nat := 1000000

inductive Split where
  | job : Split
  | node : List Nat → List Split → Split

/- Ranges: at `(pre, lo, hi)`. A node on a width-one range `[k, k + 1)` fixes index `k` (the next
level is cut, ranges over `[0, BIG)`); a node on any other range (the root) cuts that level. -/
mutual
def Split.jobs (pre : List Nat) (lo hi : Nat) : Split → List (List Nat × Nat × Nat)
  | .job => [(pre, lo, hi)]
  | .node cuts kids =>
    if hi == lo + 1 then Split.jobsL (pre ++ [lo]) 0 BIG cuts kids
    else Split.jobsL pre lo hi cuts kids
def Split.jobsL (pre : List Nat) (lo hi : Nat) : List Nat → List Split →
    List (List Nat × Nat × Nat)
  | _, [] => []
  | [], k :: _ => Split.jobs pre lo hi k
  | c :: cs, k :: ks => Split.jobs pre lo c k ++ Split.jobsL pre c hi cs ks
end

def cutsOk (lo hi : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => lo < c && c < hi && cutsOk c hi cs

mutual
-- `lvl = pre.length + 1`; depth below `maxLvl = p - 1`.
def Split.wf (maxLvl lvl lo hi : Nat) : Split → Bool
  | .job => true
  | .node cuts kids =>
    let one := hi == lo + 1
    let lvl' := if one then lvl + 1 else lvl
    let lo' := if one then 0 else lo
    let hi' := if one then BIG else hi
    (one || (lvl == 1 && lo == 0 && hi == BIG)) && lvl' ≤ maxLvl && kids.length == cuts.length + 1 &&
      cutsOk lo' hi' cuts && Split.wfL maxLvl lvl' lo' hi' cuts kids
def Split.wfL (maxLvl lvl lo hi : Nat) : List Nat → List Split → Bool
  | _, [] => true
  | [], k :: _ => Split.wf maxLvl lvl lo hi k
  | c :: cs, k :: ks => Split.wf maxLvl lvl lo c k && Split.wfL maxLvl lvl c hi cs ks
end

/-! ## Per-weight records -/

structure Grp where
  p : Nat
  a : Nat
  f0 : List Nat
  C : List (List Nat)
  split : Split

structure TJob where
  p : Nat
  a : Nat
  f0 : List Nat
  C : List (List Nat)
  pre : List Nat
  lo : Nat
  hi : Nat
  hints : List Nat
  keys : List Nat

structure CJob where
  p : Nat
  a : Nat
  f0 : List Nat
  C : List (List Nat)
  b0 : Nat
  b1 : Nat
  c0 : Nat
  c1 : Nat

structure SJob where
  p : Nat
  a : Nat
  f0 : List Nat
  C : List (List Nat)
  i0 : Nat
  i1 : Nat

def clsAt (Lp : List (Nat × List (List Nat))) (p : Nat) : List (List Nat) :=
  ((Lp.find? (·.1 == p)).map (·.2)).getD []

def tjobOK (N : Nat) (PR : List Nat) (w : Nat) (j : TJob) : Bool :=
  chkL N (tupJob N PR w j.p j.a j.f0 j.C j.pre j.lo j.hi) j.hints j.keys

def cjobOK (N : Nat) (PR : List Nat) (w : Nat) (Lp : List (Nat × List (List Nat))) (j : CJob) :
    Bool :=
  candCompl N PR w j.p (clsAt Lp j.p) j.a j.f0 j.C j.b0 j.b1 j.c0 j.c1

def sjobOK (N : Nat) (PR : List Nat) (j : SJob) : Bool :=
  candSound N PR j.p j.a j.f0 j.C j.i0 j.i1

/-- For every prime `3 ≤ p ≤ w`, the stored lower classes are `clsOf`. -/
def lpOK (N : Nat) (PR : List Nat) (w : Nat) (Lp : List (Nat × List (List Nat)))
    (Lb : List (List Nat)) : Bool :=
  (PR.filter fun p => 3 ≤ p && p ≤ w).all fun p => clsAt Lp p == clsOf N PR w p Lb

/-- The `CJob` ranges of one group tile partition positions `[0, BIG)`: state `(b, c)` is the next
partition position and first-block start. A job is a full range `(c0, c1) = (0, BIG)` over
positions `[b, b1)`, or (single position) a slice `[c0, c1)` of the first-block list. -/
def cTile : Nat → Nat → List (Nat × Nat × Nat × Nat) → Bool
  | b, c, [] => b == BIG && c == 0
  | b, c, (b0, b1, c0, c1) :: r =>
    b0 == b && c0 == c && b < b1 && c0 < c1 && c1 ≤ BIG &&
      (if c0 == 0 && c1 == BIG then cTile b1 0 r
       else b1 == b0 + 1 && (if c1 == BIG then cTile b1 0 r else cTile b0 c1 r))

/-- `SJob` ranges tile `[i, n)`. -/
def sTile (n : Nat) : Nat → List (Nat × Nat) → Bool
  | i, [] => i == n
  | i, (i0, i1) :: r => i0 == i && i < i1 && i1 ≤ n && sTile n i1 r

/-- Metadata checks only (never forces `hints`, `keys` or a search). -/
def planOK (N : Nat) (PR : List Nat) (w : Nat) (G : List Grp) (T : List TJob) (K : List CJob)
    (S : List SJob) : Bool :=
  G.map (fun g => (g.p, g.a, g.f0)) == allF0 N PR w &&
  G.all (fun g => g.C.length ≤ BIG && g.split.wf (g.p - 1) 1 0 BIG) &&
  (T.map fun j => (j.p, j.a, j.f0, j.C, j.pre, j.lo, j.hi)) ==
    (G.flatMap fun g => (g.split.jobs [] 0 BIG).map fun x =>
      (g.p, g.a, g.f0, g.C, x.1, x.2.1, x.2.2)) &&
  K.length == (G.map fun g => (K.filter fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0).length).sum &&
  S.length == (G.map fun g => (S.filter fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0).length).sum &&
  G.all fun g =>
    let ks := K.filter fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0
    let ss := S.filter fun j => j.p == g.p && j.a == g.a && j.f0 == g.f0
    ks.all (·.C == g.C) && ss.all (·.C == g.C) &&
      cTile 0 0 (ks.map fun j => (j.b0, j.b1, j.c0, j.c1)) &&
      sTile g.C.length 0 (ss.map fun j => (j.i0, j.i1))

/-! ## Sanity -/

example : cOfKey 3 (pack [1, 2, 3]) = pack [3, 2, 1] := by decide
example : canonPk 6 2 (pack [2, 0]) = true := by decide
example : canonPk 6 2 (pack [4, 0]) = false := by decide
example : canonPk 6 2 (pack [0, 3]) = false := by decide
example : strictSorted [1, 2, 5] = true := by decide
example : (Split.node [5] [.job, .job]).jobs [] 0 BIG = [([], 0, 5), ([], 5, BIG)] := by decide
example : (Split.node [1] [.job, .node [3] [.job, .job]]).wf 2 1 0 BIG = false := by decide
example : (Split.node [1] [.node [3] [.job, .job], .job]).wf 2 1 0 BIG = true := by decide
example : (Split.node [1] [.node [3] [.job, .job], .job]).jobs [] 0 BIG =
    [([0], 0, 3), ([0], 3, BIG), ([], 1, BIG)] := by decide
example : cTile 0 0 [(0, BIG, 0, BIG)] = true := by decide
example : cTile 0 0 [(0, 1, 0, 5), (0, 1, 5, BIG), (1, BIG, 0, BIG)] = true := by decide
example : sTile 7 0 [(0, 3), (3, 7)] = true := by decide

end VanishingSums.Search
