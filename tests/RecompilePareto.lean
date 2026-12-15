import AxiomProofs.RecompilePareto

open AxiomVM Recompile Recompile.Pareto Recompile.Wasm Recompile.Wasm.Wide

namespace RecompileParetoTests

-- Synthetic fixed quality scale. Missing measurements and scores below
-- the required floor are ineligible, even with a zero byte cost.
private def quality (x : Nat × Option Nat) : Option (Cost 2) := do
  let score ← x.2
  guard (score ≥ 90)
  return fun i => if i.val = 0 then (x.1 : Int) else -(score : Int)

#guard frontier quality [(0,none),(0,some 89),(5,some 90),(6,some 90),(6,some 91)] ==
  [(5,some 90),(6,some 91)]

private def policy : Contract := ⟨2,127,true,false⟩

private def tree (s a : Int) (xs : List Int) : IntSum :=
  xs.foldl (fun t b => .add t (.lit (s*b))) (.lit (s*a))

private def request (s a : Int) (xs : List Int) : Request :=
  (frame (body (tree s a xs)), 2 * xs.length + 4)

private def source (s : Int) := request s (-25) [-25,-25,0,0,0,0]

private def literal75 (s : Int) := request s (-75) []

private def proposals (s : Int) : List Request :=
  let p := request s
  let lit := literal75 s
  [p 0 [], (lit.1,3), (lit.1.dropLast,4), p (-100) [-50,75],
   p (-100) [25,0,0,0,0], p (-100) [25,0,0,0],
   p (-120) [75,70,-100], p (-25) [-25,-25,0,0], p (-120) [70,75,-100]]

private def trade := request 1 (-120) [75,70,-100]
private def compact := request 1 (-25) [-25,-25,0,0]
private def tie := request 1 (-120) [70,75,-100]
private def check := offline policy (source 1)
private def replacementCheck := replacement policy (source 1)

theorem trade_front : frontier check (proposals 1) = [trade,compact,tie] := by decide

open AxiomProofs.Recompile.Pareto

theorem trade_bounds :
    (∀ p ∈ proposals 1, ∀ a, check p = some a → 46 ≤ a 0 ∧ 10 ≤ a 1) ∧
    (compact ∈ frontier check (proposals 1) ∧ costs compact 0 = 46 ∧ costs compact 1 = 12) ∧
    (trade ∈ frontier check (proposals 1) ∧ costs trade 0 = 47 ∧ costs trade 1 = 10) := by
  have bounds : ∀ p ∈ frontier check (proposals 1), ∀ a, check p = some a →
      46 ≤ a 0 ∧ 10 ≤ a 1 := by
    rw [trade_front]
    intro p hp a ha
    obtain ⟨_, _, _, _, eq, _⟩ := offline_iff.mp ha
    rw [← eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  refine ⟨fun p hp a ha => ⟨?_, ?_⟩, ?_⟩
  · exact (lower_iff 0 46).mp (fun x hx b hb => (bounds x hx b hb).1) p hp a ha
  · exact (lower_iff 1 10).mp (fun x hx b hb => (bounds x hx b hb).2) p hp a ha
  · rw [trade_front]
    decide

#guard frontier check (proposals 1).reverse == [tie,compact,trade]
#guard first? check (proposals 1) == some trade
#guard first? check [] == none && first? check ((proposals 1).take 4) == none
#guard first? replacementCheck (proposals 1) == none
#guard frontier check (proposals 1 ++ [literal75 1]) == [literal75 1]
#guard first? replacementCheck (proposals 1 ++ [literal75 1]) == some (literal75 1)
#guard frontier check [compact,compact] == [compact,compact]
#guard frontier check [source 1] == []
#guard (offline {policy with allowReplacement := false} (source 1) compact).isNone
#guard (offline {policy with observeSteps := true} (source 1) compact).isNone
#guard (offline policy (request 1 (-100) [-50,75]) (literal75 1)).isNone
#guard (offline policy ((source 1).1,12) (literal75 1)).isNone
#guard first? (replacement policy ([],0)) [literal75 1] == none
#guard first? (replacement policy (source 1)) [((literal75 1).1,0)] == none

private def verify (s a : Int) (xs : List Int) : IO Unit := do
  let t := tree s a xs
  let p := request s a xs
  let some code := compile t.source | throw (IO.userError "compile")
  let v := s * (a + xs.sum)
  unless code == t.lower && emit t == some p.1 && Wide.run p.1 == some v do
    throw (IO.userError "emitter")
  match runEncoded 2 p.2 [] (encodeCode code) with
  | some (.inl (.ok (.int x))) => unless x == v do throw (IO.userError "VM result")
  | _ => throw (IO.userError "VM refusal")

private def report (s : Int) : IO Unit := do
  let rows := source s :: (proposals s ++ [literal75 s])
  IO.println s!"[{s},{rows.map Prod.fst},{rows.map Prod.snd}]"
  for slots in [1,2] do
    for cap in [24,75,119,120,127,149,150] do
      for fuel in [15,16] do
        for n in [9,10] do
          let c : Contract := ⟨slots,cap,true,false⟩
          let ref := ((source s).1,fuel)
          let pool := (rows.drop 1).take n
          let eligible := (validated (offline c ref) pool).map Prod.fst
          let front := frontier (offline c ref) pool
          let chosen := (first? (replacement c ref) pool).toList
          IO.println s!"[{slots},{cap},{fuel},{n},{eligible.map pool.idxOf},{front.map pool.idxOf},{chosen.map pool.idxOf}]"

end RecompileParetoTests

open RecompileParetoTests

def main : IO Unit := do
  for s in [(-1 : Int),1] do
    verify s (-25) [-25,-25,0,0,0,0]
    verify s (-120) [75,70,-100]
    verify s (-25) [-25,-25,0,0]
    verify s (-120) [70,75,-100]
    verify s (-75) []
    report s
