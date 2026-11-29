/-!
# M3: the computable search (copied from `Proto.lean`, which is left as is)

Core-Lean definitions only: no Mathlib anywhere in the import closure (so piece modules load fast).
`unpack` is defined here, in namespace `VanishingSums`, and `Defs` uses it (one definition). Design: `research/vanishing-sums/m3-design.md`. The only change from
`Proto.lean`: `kron` is generic in the multiplication (`Int` here, `ℂ` in the proofs), same body.
-/

namespace VanishingSums

/-- Decoding of one packed class into its exponent list (computable, kernel-friendly:
only `Nat.div` and `Nat.mod`, which the kernel evaluates on literals). Digit `i` is
`c / 2^(19 i) % 2^19`, least significant first, so `unpack w (pack l) = l.reverse` and the data
convention is: the class with sorted exponent list `l` is the natural `pack l.reverse`. -/
def unpack (w : Nat) (c : Nat) : List Nat :=
  (List.range w).map fun i => (c / 2 ^ (19 * i)) % 2 ^ 19

end VanishingSums

namespace VanishingSums.Search

/-! ## Integer vectors in the tensor basis -/

def vadd (u v : List Int) : List Int := List.zipWith (· + ·) u v
def isZ (v : List Int) : Bool := v.all (· == 0)

def unitVec (q c : Nat) : List Int :=
  (List.range (q - 1)).map fun i => if c == q - 1 then (-1 : Int) else if i == c then 1 else 0

def kron {α : Type} [Mul α] (u v : List α) : List α := u.flatMap fun a => v.map (a * ·)

def dimOf (qs : List Nat) : Nat := qs.foldl (fun d q => d * (q - 1)) 1

/-- Vector of `ζ_N^x` for `x` a multiple of `step = N/m` (so `ζ_N^x = ζ_m^k`, `k = x / step`). -/
def evec (qs : List Nat) (step x : Nat) : List Int :=
  qs.foldl (fun v q => kron v (unitVec q ((x / step) % q))) [1]

def msVec (qs : List Nat) (step : Nat) (S : List Nat) : List Int :=
  S.foldl (fun acc x => vadd acc (evec qs step x)) (List.replicate (dimOf qs) 0)

/-! ## Sorted-list multisets -/

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def isort (l : List Nat) : List Nat := l.foldr ins []

/-- `(element, multiplicity)` of a sorted list. -/
def groupC : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match groupC xs with
    | (y, c) :: r => if x == y then (y, c + 1) :: r else (x, 1) :: (y, c) :: r
    | [] => [(x, 1)]

def dedupS (l : List Nat) : List Nat := (groupC l).map (·.1)

/-- `Y - P` for sorted `Y`, `P`; `none` if `P` is not a sub-multiset of `Y`. -/
def msDiff : List Nat → List Nat → Option (List Nat)
  | ys, [] => some ys
  | [], _ :: _ => none
  | y :: ys, p :: ps =>
    if y == p then msDiff ys ps
    else if y < p then (msDiff ys (p :: ps)).map (y :: ·) else none

/-- Exponent list as one natural, base `2^19` (`N17 < 2^19`), length first (injective). -/
def pack (l : List Nat) : Nat := l.foldl (fun a x => a * 524288 + x) l.length

/-! ## Sub-multiset values (criteria (ii) and (iii)) -/

def subRows (qs : List Nat) (step : Nat) (S : List Nat) : List (List Int × Nat) :=
  (groupC S).foldl (fun rows xc =>
    let ev := evec qs step xc.1
    rows.flatMap fun rs =>
      (List.range (xc.2 + 1)).map fun (t : Nat) => (vadd rs.1 (ev.map ((t : Int) * ·)), rs.2 + t))
    [(List.replicate (dimOf qs) 0, 0)]

def hasVP (qs : List Nat) (step : Nat) (S : List Nat) : Bool :=
  (subRows qs step S).any fun rs => 0 < rs.2 && rs.2 < S.length && isZ rs.1

def properKeys (qs : List Nat) (step : Nat) (S : List Nat) : List (List Int) :=
  ((subRows qs step S).filter fun rs => 0 < rs.2 && rs.2 < S.length).map (·.1)

/-! ## Canonical forms and dedup (merge sort with fuel) -/

def canonKey (N : Nat) (S : List Nat) : Nat × List Nat :=
  let cands := (dedupS (isort S)).map fun x0 =>
    let t := isort (S.map fun s => (s + N - x0) % N)
    (pack t, t)
  match cands with
  | [] => (0, [])
  | c :: cs => cs.foldl (fun b c => if c.1 < b.1 then c else b) c

def mergeD : Nat → List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    if x.1 < y.1 then x :: mergeD f xs (y :: ys)
    else if y.1 < x.1 then y :: mergeD f (x :: xs) ys
    else x :: mergeD f xs ys

def pairUp (f : Nat) : List (List (Nat × List Nat)) → List (List (Nat × List Nat))
  | a :: b :: r => mergeD f a b :: pairUp f r
  | r => r

def msortGo (f : Nat) : Nat → List (List (Nat × List Nat)) → List (Nat × List Nat)
  | 0, ls => ls.flatten
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | n + 1, ls => msortGo f n (pairUp f ls)

/-- Sort by key and drop duplicate keys. -/
def msortD (l : List (Nat × List Nat)) : List (Nat × List Nat) :=
  msortGo (2 * l.length + 1) 64 (l.map ([·]))

/-! ## Search pieces -/

/-- Multisets of size `k` from `xs` (combinations with replacement), sorted as `xs`. -/
def cwr : List Nat → Nat → List (List Nat)
  | [], k => if k == 0 then [[]] else []
  | x :: rest, k =>
    if k == 0 then [[]] else
    (List.range (k + 1)).flatMap fun t => (cwr rest (k - t)).map (List.replicate t x ++ ·)

def insEach (x : Nat) : List (List Nat) → List (List (List Nat))
  | [] => []
  | b :: bs => ((x :: b) :: bs) :: (insEach x bs).map (b :: ·)

/-- Set partitions of a sorted list (blocks stay sorted). -/
def setParts : List Nat → List (List (List Nat))
  | [] => [[]]
  | x :: xs => (setParts xs).flatMap fun bs => ([x] :: bs) :: insEach x bs

/-- Step 3, one block `P`: rotate a lower class `S` so one of its terms lands on `P[0]`; if
`P ⊆ Y`, the candidate piece is `-(Y - P)`, kept when it lies in `μ_{m'}` (`x % Nm = 0`). -/
def ecand (N half Nm : Nat) (cls : List (List Nat)) (P : List Nat) (bmax : Nat) :
    List (List Nat) :=
  let lp := P.length
  let p0 := P.headD 0
  cls.flatMap fun S =>
    if lp < S.length && S.length ≤ lp + bmax then
      (dedupS S).filterMap fun s =>
        let t := (p0 + N - s) % N
        match msDiff (isort (S.map fun y => (y + t) % N)) P with
        | none => none
        | some rest =>
          let g := rest.map fun x => (x + half) % N
          if g.all (fun x => x % Nm == 0) then some (isort g) else none
    else []

def prodCands (bmax : Nat) : List (List (List Nat)) → List (List Nat)
  | [] => [[]]
  | E :: Es => (prodCands bmax Es).flatMap fun acc =>
      (E.filter fun g => acc.length + g.length ≤ bmax).map (· ++ acc)

def reachStep (ws : List Nat) (target : Nat) (r : List Nat) : List Nat :=
  dedupS (isort (r.flatMap fun s => (ws.filter fun x => s + x ≤ target).map (s + ·)))

/-- `reach[k]` = total weights reachable with `k` candidates. -/
def reachTab (ws : List Nat) (target n : Nat) : List (List Nat) :=
  (List.range n).foldl (fun acc _ => acc ++ [reachStep ws target (acc.getLastD [0])]) [[0]]

/-- Step 4: ordered tuples `(f_1, …, f_{p-1})` of total weight `rem`, test (iii) by intersecting
proper-subsum value sets, emit the canonical form of `∑ ν_p^j f_j`. -/
def dfs (N shift a : Nat) (reach : List (List Nat)) (cs : List (List Nat × List (List Int))) :
    Nat → Nat → Nat → List Nat → List (List Int) → List (Nat × List Nat)
  | 0, _, rem, h, inter => if rem == 0 && (a == 1 || inter.isEmpty) then [canonKey N h] else []
  | left + 1, j, rem, h, inter =>
    cs.flatMap fun gk =>
      let b := gk.1.length
      if b ≤ rem && (reach.getD left []).contains (rem - b) then
        dfs N shift a reach cs left (j + 1) (rem - b) (h ++ gk.1.map fun x => (x + j * shift) % N)
          (if a == 1 then inter else inter.filter fun r => gk.2.contains r)
      else []

/-- All accepted tuples for prime `p ≥ 3` at weight `w`, from the classes `L` of lower weight. -/
def searchP (N : Nat) (PR : List Nat) (w p : Nat) (L : List (List Nat)) : List (Nat × List Nat) :=
  let qs := PR.filter (· < p)
  let mp := qs.foldl (· * ·) 1
  let Nm := N / mp
  let M := if mp % 2 == 0 then mp else 2 * mp
  let NM := N / M
  let half := N / 2
  let cls := L.filter fun S => 2 ≤ S.length && S.length < w && S.all (fun s => s % NM == 0)
  let elts := (List.range mp).map (Nm * ·)
  (List.range (w / p)).flatMap fun a0 =>
    let a := a0 + 1
    let bmax := w - (p - 1) * a
    (cwr elts (a - 1)).flatMap fun tail =>
      let f0 := isort (0 :: tail)
      let v0 := msVec qs Nm f0
      if isZ v0 || (1 < a && hasVP qs Nm f0) then [] else
      let raw := (setParts f0).flatMap fun blocks =>
        prodCands bmax (blocks.map fun P => ecand N half Nm cls P bmax)
      let cand := ((msortD (raw.map fun g => (pack g, g))).map (·.2)).filter fun g =>
        a ≤ g.length && msVec qs Nm g == v0 && !hasVP qs Nm g
      if cand.isEmpty then [] else
      let cs := cand.map fun g => (g, if 1 < a then properKeys qs Nm g else [])
      let key0 := if 1 < a then properKeys qs Nm f0 else []
      let reach := reachTab (dedupS (isort (cand.map List.length))) (w - a) (p - 1)
      dfs N (N / p) a reach cs (p - 1) 1 (w - a) f0 key0

/-- Weight `w`: (number of accepted tuples, sorted canonical classes). -/
def searchW (N : Nat) (PR : List Nat) (w : Nat) (L : List (List Nat)) : Nat × List (List Nat) :=
  let raw := (if w == 2 then [canonKey N [0, N / 2]] else []) ++
    (PR.filter fun p => 3 ≤ p && p ≤ w).flatMap fun p => searchP N PR w p L
  (raw.length, (msortD raw).map (·.2))

/-- Weights `2..W`, each from all classes found below it. -/
def searchUpTo (N : Nat) (PR : List Nat) (W : Nat) : List (Nat × List (List Nat)) :=
  (List.range (W - 1)).foldl (fun acc i =>
    acc ++ [searchW N PR (i + 2) (acc.flatMap (·.2))]) []

/-- Class counts and tuple counts for weights `2..W`. -/
def counts (N : Nat) (PR : List Nat) (W : Nat) : List (Nat × Nat) :=
  (searchUpTo N PR W).map fun tc => (tc.2.length, tc.1)

/-! ## The timing test (plan M3 kill test): weights 2..12 in `μ_2310`, kernel only.
Expected (paper 7 log `vsr_exact_w17.log`, Poonen-Rubinstein): classes 1,1,0,1,1,3,3,4,6,18,69
(107 in all), accepted tuples 1,1,0,1,4,7,10,16,26,82,340 (Python counts 0 at weight 2, where it adds `{1,-1}` outside the tuple loop). -/


end VanishingSums.Search
