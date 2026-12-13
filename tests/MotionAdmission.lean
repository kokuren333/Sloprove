import AxiomVM.SessionEntry

namespace MotionAdmission
open AxiomLang AxiomVM AxiomVM.Kernel

def Valid (x l r : Int) : Prop :=
  0 ≤ x ∧ x ≤ 152 ∧ 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1
instance (x l r : Int) : Decidable (Valid x l r) := by unfold Valid; infer_instance

-- Independent direction table. Only a single pressed key can move.
def oracle (x l r : Int) : Int :=
  if l = r then x else if l = 1 then (if x = 0 then x else x-1)
  else if x = 152 then x else x+1

def clamp (y : Int) : Int := if y < 0 then 0 else if 152 < y then 152 else y

abbrev I (Γ : List Ty) := Expr Γ .int
abbrev G := [Ty.int, Ty.int, Ty.int]

def direct (x l r : I Γ) : I Γ :=
  let y := Expr.sub (.add x r) l
  .ite (.lt y (.litInt 0)) (.litInt 0)
    (.ite (.lt (.litInt 152) y) (.litInt 152) y)

-- 2*(1+3*(5*5)); intermediate products are 25, 75, 76, 152.
def edge : I Γ :=
  .mul (.litInt 2) (.add (.litInt 1) (.mul (.litInt 3) (.mul (.litInt 5) (.litInt 5))))

def stop (x y hi : I Γ) : I Γ :=
  .ite (.lt y (.litInt 0)) x (.ite (.lt hi y) x y)

def compact (x l r : I Γ) : I Γ := stop x (.sub (.add x r) l) edge

def shared (x l r : I Γ) : I Γ :=
  .app (.app (.lam (σ := .int) (.lam (σ := .int)
    (stop (.var (.succ .zero)) (.var .zero) edge))) x) (.sub (.add x r) l)

abbrev Op := I G → I G → I G → I G
def ir (f : Op) := f (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero)))
def env (x l r : Int) : Env G := .cons x (.cons l (.cons r .nil))

theorem exactStep (x l r : Int) (h : Valid x l r) :
    (ir direct).eval (env x l r) = oracle x l r ∧
    (ir compact).eval (env x l r) = oracle x l r ∧
    (ir shared).eval (env x l r) = (ir compact).eval (env x l r) ∧
    oracle x l r = clamp (x+r-l) ∧ 0 ≤ oracle x l r ∧ oracle x l r ≤ 152 := by
  unfold Valid at h
  refine ⟨?_, ?_, rfl, ?_⟩ <;>
    simp [ir, direct, compact, stop, edge, env, Expr.eval, Var.lookup, oracle, clamp] <;> grind

theorem width (x l r : Int) (h : Valid x l r) :
    ((Int16.ofInt x + Int16.ofInt r).toInt = x+r) ∧
    ((Int16.ofInt x + Int16.ofInt r - Int16.ofInt l).toInt = x+r-l) ∧
    -1 ≤ x+r-l ∧ x+r-l ≤ 153 := by
  unfold Valid at h
  have fits (a : Int) (lo : -1 ≤ a) (hi : a ≤ 153) :
      a.bmod (2^16) = a := by
    rw [show (2^16 : Nat) = Int16.size by decide, ← Int16.toInt_ofInt]
    exact Int16.toInt_ofInt_of_le (by omega) (by omega)
  rw [Int16.toInt_sub, Int16.toInt_add, Int16.toInt_ofInt, Int16.toInt_ofInt,
      Int16.toInt_ofInt, show Int16.size = 2^16 by decide]
  simp only [fits x (by omega) (by omega), fits r (by omega) (by omega),
    fits l (by omega) (by omega), fits (x+r) (by omega) (by omega),
    fits (x+r-l) (by omega) (by omega)]
  exact ⟨trivial, trivial, by omega, by omega⟩

example : sessionCap = 20 ∧ (ir direct).erase.weight = 336 ∧
    budget (ir direct) = some (23,6) := by decide

theorem directVM (x l r : Int) (h : Valid x l r) :
    ∃ code, compile (ir direct) = some code ∧
      exec 6 [.int x,.int l,.int r] 23 code [] = .cont [.int (oracle x l r)] 0 := by
  apply budget_correct (ir direct) (env x l r) rfl (by decide)
  rw [(exactStep x l r h).1]
  rfl

#print axioms directVM
#print axioms exactStep
#print axioms width

-- One minimum-cost witness per magnitude, in increasing order of weight.
structure Witness where
  n : Nat
  w : Nat
  raw : Raw

def extend (old : List Witness) (w : Nat) : List Witness := Id.run do
  let mut out := old
  let mut batch : List Witness := [⟨w-1,w,.litInt (w-1 : Nat)⟩]
  for a in old do
    if a.w + 2 > w then break
    for b in old do
      if a.w + b.w + 1 > w then break
      if a.w + b.w + 1 == w && a.n >= b.n then
        batch := ⟨a.n+b.n,w,.add a.raw b.raw⟩ ::
          ⟨a.n-b.n,w,.sub a.raw b.raw⟩ :: ⟨a.n*b.n,w,.mul a.raw b.raw⟩ :: batch
  for t in batch do
    unless out.any (·.n == t.n) do out := out ++ [t]
  return out

def table := (List.range 25).foldl (fun ts i => extend ts (i+1)) ([] : List Witness)

def signatureOf (a : Raw) :=
  (a.weight, (checkClosed .int a).isSome, ((checkClosed .int a).bind compile).isSome,
    (sessionBootRaw a).isSome)

def result (a : Raw) (n : Int) : Bool :=
  match sessionRunRaw 2 32 32 a with
  | some (s,_) => s.trapped.isEmpty && s.finished == [(1,[.int n])]
  | none => false

def vm (e : I G) (x l r : Int) : Option Int := do
  let (fuel,d) ← budget e
  let code ← compile e
  match run d fuel [.int x,.int l,.int r] code with
  | .inl (.ok (.int n)) => some n
  | _ => none

-- No evaluation, conversion to Nat or specialization before validation.
def enter (x l r : Int) : Option (Int × Int × Int) :=
  if Valid x l r then some (x,l,r) else none

theorem rejected (x l r : Int) (h : ¬ Valid x l r) : enter x l r = none := by
  simp [enter,h]

def bad : List (Int × Int × Int) :=
  [(-1,0,0),(153,0,0),(0,-1,0),(0,2,0),(152,0,-1),(152,0,2),
   (65536,1,1),(0,65537,1),(152,1,-65536),(-32769,0,1),(32768,1,0),(153,2,-1)]

-- Specialize only the boundary decision. Preserve the arithmetic on interior steps.
def residual (a : Raw) (x l r : Int) : Raw :=
  if (x == 0 && l > r) || (x == 152 && r > l) then a
  else .sub (.add a (.litInt r)) (.litInt l)

def audit : IO Unit := do
  let ts := table
  let ok := ts.filter (·.w ≤ sessionCap)
  unless ok.length == 80 && (ok.all (·.n ≤ 125)) && ok.any (·.n == 125) &&
      (ts.find? (·.n == 152)).map (·.w) == some 25 do throw (IO.userError "frontier")
  IO.println s!"count={ok.length} max={ok.foldl (fun m t => max m t.n) 0} min152={(ts.find? (·.n == 152)).map (·.w)}"
  IO.println (ok.map (·.n) |>.mergeSort)
  for t in ts do
    unless t.raw.weight == t.w && (checkClosed .int t.raw).map (fun e => e.eval .nil) == some (Int.ofNat t.n) &&
        (sessionBootRaw t.raw).isSome == (t.w ≤ sessionCap) do throw (IO.userError "witness")
  IO.println s!"witness checks={ts.length}"
  let a := ir direct
  let b := ir compact
  let c := ir shared
  IO.println s!"budgets={budget a},{budget b},{budget c}"
  let delta := Raw.sub (.add (.var 0) (.var 2)) (.var 1)
  unless [a.erase,b.erase,c.erase,delta].all (fun raw =>
      (expect .int (infer G raw)).isSome && (checkClosed .int raw).isNone &&
      (sessionBootRaw raw).isNone) do throw (IO.userError "context")
  IO.println "weight, closed int, closed compile, sessionBootRaw"
  for raw in [a.erase,b.erase,c.erase,delta,(Raw.var 0),(.litInt 19),(.litInt 20),
      (shared (.litInt 0) (.litInt 0) (.litInt 0) : I []).erase,
      (.app (.lam .int (.var 0)) (.litInt 0)),(edge : I []).erase] do
    IO.println (signatureOf raw)
  for (x,l,r) in bad do
    unless (enter x l r).isNone do throw (IO.userError "invalid accepted")
  IO.println s!"invalid rejected={bad.length}"
  let mut total := 0
  let mut swap := 0
  let mut miss := 0
  let mut counts := List.replicate 6 0
  let mut mins := List.replicate 3 1000
  let mut maxs := List.replicate 3 0
  for i in List.range 153 do
    for j in List.range 4 do
      let some (x,l,r) := enter i (j/2 : Nat) (j%2 : Nat) | throw (IO.userError "valid refused")
      let n := oracle x l r
      let e := env x l r
      unless [a,b,c].all (fun f => f.eval e == n) && vm a x l r == some n &&
          vm b x l r == some n do throw (IO.userError "IR/VM")
      total := total+1
      if vm a x r l != some n then swap := swap+1
      if x+r-l != n then
        miss := miss+1
        IO.println s!"no clamp: {(x,l,r)} got {x+r-l} expected {n}"
      let fallback := fun (z : Int) => ((ts.find? (·.n == z.toNat)).map (·.raw)).getD (.litInt z)
      let forms := [(direct (.litInt x) (.litInt l) (.litInt r) : I []).erase,
        (compact (.litInt x) (.litInt l) (.litInt r) : I []).erase,
        (shared (.litInt x) (.litInt l) (.litInt r) : I []).erase,
        residual (fallback x) x l r, Raw.litInt (clamp (x+r-l)), fallback (clamp (x+r-l))]
      for raw in forms, k in [0:6] do
        let some expr := checkClosed .int raw | throw (IO.userError "open")
        unless expr.eval .nil == n && (compile expr).isSome == (k != 2) do throw (IO.userError "fixed")
        if k < 3 then
          mins := mins.set k (min mins[k]! raw.weight)
          maxs := maxs.set k (max maxs[k]! raw.weight)
        let accepted := (sessionBootRaw raw).isSome
        unless accepted == (raw.weight ≤ sessionCap && k != 2) &&
            accepted == (acceptsAtCap sessionCap raw) do throw (IO.userError "gate")
        if accepted then
          unless result raw n do throw (IO.userError "execution")
          counts := counts.set k (counts[k]! + 1)
        else if (sessionRunRaw 2 32 32 raw).isSome then throw (IO.userError "unexpected run")
  IO.println s!"total={total} swapped={swap} unclamped={miss} min={mins} max={maxs} admitted+finished={counts}"
  unless counts == [0,0,0,123,80,320] do throw (IO.userError "admission counts")
  unless total == 612 && swap == 306 && miss == 2 do throw (IO.userError "controls")

#eval audit
#print axioms rejected
end MotionAdmission
