import VanishingSums.Cert
open VanishingSums.Search

-- M4 generator (interpreter over Cert.lean; NOT a lakefile root).
-- Run: lake env lean cert/gen/gen.lean > gen_wNN.out   (max weight WMAX below, set by mkgen.sh)
-- Output lines (parsed by mkcert.py): WEIGHT, LP, GRP, C, PB, PBC, NODE, T, ENDGRP, CLS, TOTAL.

def NN : Nat := 510510
def PRR : List Nat := [2,3,5,7,11,13,17]
def WMAX : Nat := 15
def T0 : Nat := 300     -- print NODE records for subtrees with at least this many dfs nodes
def R0 : Nat := 2000    -- split a partition position by first-block classes above this raw count
def CH : Nat := 8       -- first-block class chunk width for the proxies

def lstr (l : List Nat) : String := ",".intercalate (l.map toString)
def llstr (L : List (List Nat)) : String := ";".intercalate (L.map lstr)

def grpC (w p a : Nat) (f0 : List Nat) (cls : List (List Nat)) : List (List Nat) :=
  let raw := rawChunk NN PRR w p cls a f0 0 BIG 0 BIG
  ((msortD (raw.map fun g => (pack g, g))).map (·.2)).filter (candOk NN PRR p a f0)

/-- hasVP-reaching count: raw candidates passing every conjunct of `candOk` before `hasVP`. -/
def reachVP (p a : Nat) (f0 : List Nat) (raw : List (List Nat)) : Nat :=
  let qs := qsOf PRR p
  let Nm := NmOf NN PRR p
  let v0 := msVec qs Nm f0
  (raw.filter fun g => g.all (· < NN) && g.all (· % Nm == 0) && a ≤ g.length && msVec qs Nm g == v0).length

/-- Walk of `dfsH`, printing NODE records (heavy subtrees) and T records (tuples).
Returns (dfs nodes, tuples). -/
def walk (ref : IO.Ref (List (Nat × List Nat))) (shift a : Nat) (reach : List (List Nat)) (cs : List (List Nat × List (List Int))) :
    Nat → Nat → Nat → List Nat → List (List Int) → List Nat → IO (Nat × Nat)
  | 0, _, rem, h, inter, path => do
    if rem == 0 && (a == 1 || inter.isEmpty) then
      let x := hintOf NN h
      IO.println s!"T {lstr path.reverse} {x} {hkey NN h x}"
      let t := isort (h.map fun s => (s + NN - x) % NN)
      ref.modify ((pack t, t) :: ·)
      pure (1, 1)
    else pure (1, 0)
  | left + 1, j, rem, h, inter, path => do
    let mut nodes := 1
    let mut tups := 0
    let mut kids : List String := []
    for i in List.range cs.length do
      let gk := cs[i]!
      let b := gk.1.length
      if b ≤ rem && (reach.getD left []).contains (rem - b) then
        let (n, t) ← walk ref shift a reach cs left (j + 1) (rem - b)
          (h ++ gk.1.map fun x => (x + j * shift) % NN)
          (if a == 1 then inter else inter.filter fun r => gk.2.contains r) (i :: path)
        nodes := nodes + n
        tups := tups + t
        kids := s!"{i}:{n}:{t}" :: kids
    if nodes ≥ T0 || path.isEmpty then
      IO.println s!"NODE {lstr path.reverse} {nodes} {tups} {cs.length} {" ".intercalate kids.reverse}"
    pure (nodes, tups)

def runGroup (ref : IO.Ref (List (Nat × List Nat))) (w p a : Nat) (f0 : List Nat) (cls : List (List Nat)) :
    IO Unit := do
  let nparts := (setParts f0).length
  IO.println s!"GRP {w} {p} {a} {lstr f0} {nparts} {cls.length}"
  -- candidate proxies per partition position
  let mut allRaw : List (List Nat) := []
  for b in List.range nparts do
    let raw := rawChunk NN PRR w p cls a f0 b (b + 1) 0 BIG
    let nv := reachVP p a f0 raw
    IO.println s!"PB {b} {raw.length} {nv}"
    if raw.length > R0 then
      let mut c := 0
      while c < cls.length do
        let r2 := rawChunk NN PRR w p cls a f0 b (b + 1) c (c + CH)
        IO.println s!"PBC {b} {c} {c + CH} {r2.length} {reachVP p a f0 r2}"
        c := c + CH
    allRaw := allRaw ++ raw
  let C := ((msortD (allRaw.map fun g => (pack g, g))).map (·.2)).filter (candOk NN PRR p a f0)
  IO.println s!"C {C.length} {llstr C}"
  let qs := qsOf PRR p
  let Nm := NmOf NN PRR p
  let cs := C.map fun g => (g, if 1 < a then properKeys qs Nm g else [])
  let key0 := if 1 < a then properKeys qs Nm f0 else []
  let reach := reachTab (dedupS (isort (C.map List.length))) (w - a) (p - 1)
  let mut tot := 0
  if !C.isEmpty then
    let (n, t) ← walk ref (NN / p) a reach cs (p - 1) 1 (w - a) f0 key0 []
    IO.println s!"ENDGRP {n} {t}"
    tot := t
  else IO.println "ENDGRP 0 0"

def classesOf (keys : List (Nat × List Nat)) : List (List Nat) := (msortD keys).map (·.2)

def main : IO Unit := do
  -- `Lb` is kept in the orientation of the Lean modules: `Cw.map (unpack w)`, i.e. each class
  -- reversed (descending), classes in key order.
  let mut Lb : List (List Nat) := []
  for wi in List.range (WMAX - 1) do
    let w := wi + 2
    if w == 2 then
      let cl := classesOf [canonKey NN [0, NN / 2]]
      IO.println s!"WEIGHT {w}"
      IO.println s!"TOTAL {w} 1 {cl.length}"
      IO.println s!"CLS {w} {llstr cl}"
      Lb := Lb ++ cl.map List.reverse
    else
      IO.println s!"WEIGHT {w}"
      for p in PRR.filter fun p => 3 ≤ p && p ≤ w do
        IO.println s!"LP {p} {llstr (clsOf NN PRR w p Lb)}"
      let ref ← IO.mkRef ([] : List (Nat × List Nat))
      for g in allF0 NN PRR w do
        let (p, a, f0) := g
        runGroup ref w p a f0 (clsOf NN PRR w p Lb)
      let raw ← ref.get
      let cl := classesOf raw
      IO.println s!"TOTAL {w} {raw.length} {cl.length}"
      IO.println s!"CLS {w} {llstr cl}"
      Lb := Lb ++ cl.map List.reverse

#eval main
