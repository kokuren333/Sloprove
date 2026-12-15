import AxiomProofs.RecompileAdmission

open AxiomVM Recompile

namespace RecompileAdmissionTests

private def policy : Contract := ⟨2, 127, true, false⟩

-- The source is compiled, serialized, lifted and recompiled. Three spare
-- steps must still be available after the one-instruction replacement.
private def term : AxiomLang.Expr [] .int :=
  .add (.add (.litInt 5) (.litInt (-8))) (.litInt 1)
private def code : List Instr := [.pushInt 5, .pushInt (-8), .add, .pushInt 1, .add]
private def src : Invocation := (encodeCode code, 8)
private def dst : Invocation := ("00011110".toList.map (· == '1'), 4)

example : compile term = some code := rfl
example : (IntSum.liftCode code).map IntSum.source = some term := rfl
example : optimizeAll 2 8 src.1 = some dst := rfl
example : (src.1.length, dst.1.length) = (40, 8) := rfl
example : checkedSum policy src = some (-2, 3) := rfl
example : chooseSum policy src dst = dst := rfl
example : exec 2 [] 8 code [] = .cont [.int (-2)] 3 := rfl
example : runEncoded 2 4 [] dst.1 = some (.inl (.ok (.int (-2)))) := rfl

-- A right result with wrong fuel, a same-size sign flip, a malformed
-- spelling, and even a load that would happen to give the right result.
example : chooseSum policy src (dst.1, 8) = src := rfl
example : chooseSum policy src (literal 2 3) = src := rfl
example : chooseSum policy src (dst.1 ++ [true], 4) = src := rfl
example : chooseSum policy src (encodeCode [.load 0], 4) = src := rfl
example : chooseSum {policy with observeSteps := true} src dst = src := rfl
example : chooseSum {policy with allowReplacement := false} src dst = src := rfl
example : chooseSum {policy with maxStack := 1} src dst = src := rfl
example : chooseSum policy (src.1, 4) (dst.1, 1) = (src.1, 4) := rfl
example : runEncoded 1 8 [] src.1 = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 2 4 [] src.1 = some (.inr ()) := rfl
example : checkedSum policy (src.1 ++ [true], 8) = none := rfl
example : checkedSum policy (encodeCode [.pushInt 1, .pushInt 2], 2) = none := rfl
example : checkedSum policy (encodeCode [.add], 1) = none := rfl
example : checkedSum policy (encodeCode [.pushNat 1, .pushNat 2, .add], 3) = none := rfl

-- Zero attains both the minimum and the first possible nonminimum.
private def zeroSum := encodeCode [.pushInt 0, .pushInt 0, .add]
example : (zeroSum.length, (literal 0 0).1.length) = (16, 6) := rfl
example : optimizeAll 2 3 zeroSum = some (literal 0 0) := rfl
example : checkedSum policy ("000110".toList.map (· == '1'), 1) = none := rfl

-- The lower bound would be false with multiplication in the alphabet.
private def square := encodeCode [.pushInt 6, .pushInt 6, .mul]
example : (square.length, (literal 36 0).1.length) = (28, 42) := rfl
example : runEncoded 2 3 [] square = some (.inl (.ok (.int 36))) := rfl
example : checkedSum policy (square, 3) = none := rfl

-- The optimal literal conceals the peak at the third instruction.
private def excess : List Instr := [.pushInt 127, .pushInt 1, .add, .pushInt (-1), .add]
private def excessRef : Invocation := (encodeCode excess, 5)
example : exec 2 [] 3 (excess.take 3) [] = .cont [.int 128] 0 := rfl
example : exec 2 [] 5 excess [] = .cont [.int 127] 0 := rfl
#guard optimizeAll 2 5 excessRef.1 == some (literal 127 0)
#guard checkedSum policy excessRef == none
#guard checkedSum policy (literal 127 0) == some (127, 0)
#guard chooseSum policy excessRef (literal 127 0) == excessRef
#guard chooseSum {policy with maxAbs := 128} excessRef (literal 127 0) == literal 127 0

-- Independent arithmetic oracle for (a + d) + (-d). Every input literal
-- fits. Only a positive d can cross 127 at the inner addition.
private def check (a d : Int) (fits : Bool) : Bool :=
  let e : AxiomLang.Expr [] .int :=
    .add (.add (.litInt a) (.litInt d)) (.litInt (-d))
  match compile e with
  | none => false
  | some raw =>
    let original : Invocation := (encodeCode raw, 5)
    let expected : Invocation := (false :: false :: false :: true :: false ::
      (List.replicate a.natAbs true ++ [false]), 1)
    match optimizeAll 2 5 original.1 with
    | none => false
    | some out =>
      let chosen := chooseSum policy original out
      out == expected && chosen == (if fits then expected else original) &&
        checkedSum policy chosen == (if fits then some (a, 0) else none) &&
        match runEncoded 2 5 [] original.1, runEncoded 2 out.2 [] out.1 with
        | some (.inl (.ok (.int x))), some (.inl (.ok (.int y))) => x == a && y == a
        | _, _ => false

private def samples : List Nat := [0, 1, 63, 64, 65, 126, 127]

#guard samples.all fun a => samples.all fun b =>
  check a (-(b : Int)) true && check a b (decide (a + b ≤ 127))

end RecompileAdmissionTests

-- Keep the larger differential experiment separately reproducible.
def main : IO UInt32 := do
  let mut refused := 0
  for a in [:128] do
    for b in [:128] do
      let fits := decide (a + b ≤ 127)
      unless RecompileAdmissionTests.check a (-(b : Int)) true &&
          RecompileAdmissionTests.check a b fits do
        IO.println s!"mismatch at a={a}, b={b}"
        return 1
      unless fits do refused := refused + 1
  IO.println s!"32768 cases matched, {refused} peak refusals, {32768 - refused} replacements"
  return if refused == 8128 then 0 else 1
