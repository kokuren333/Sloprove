import AxiomProofs.Recompile
import AxiomProofs.RecompilePrefix

open AxiomVM Recompile

namespace RecompilePrefixTests

-- Compile 5 + (-8 + 4) - 3 and choose the cut before the final operand.
private def fixture : AxiomLang.Expr [] .int :=
  .sub (.add (.litInt 5) (.add (.litInt (-8)) (.litInt 4))) (.litInt 3)

private def block : List Instr := [.pushInt 5, .pushInt (-8), .pushInt 4, .add, .add]
private def input := encodeCode (block ++ [.pushInt 3, .sub])
private def output := encodeCode [.pushInt 1, .pushInt 3, .sub]

example : compile fixture = some (block ++ [.pushInt 3, .sub]) := rfl
example : IntSum.liftCode block = some (.add (.lit 5) (.add (.lit (-8)) (.lit 4))) := rfl
example : optimize input = some input := rfl
example : optimizePrefix 5 3 7 input = some (output, 3) := rfl
example : (input.length, output.length) = (56, 20) := rfl
example : runEncoded 3 7 [] input = some (.inl (.ok (.int (fixture.eval .nil)))) := rfl
example : runEncoded 3 3 [] output = some (.inl (.ok (.int (-2)))) := rfl

-- The tail is one step short. Reusing the original fuel would expose a value.
example : optimizePrefix 5 3 6 input = some (output, 2) := rfl
example : runEncoded 3 6 [] input = some (.inr ()) := rfl
example : runEncoded 3 2 [] output = some (.inr ()) := rfl
example : runEncoded 3 6 [] output = some (.inl (.ok (.int (-2)))) := rfl

-- Too little slack or fuel for the original block. Both must fall back.
example : optimizePrefix 5 2 7 input = some (input, 7) := rfl
example : runEncoded 2 7 [] input = some (.inl (.error .stackOverflow)) := rfl
example : optimizePrefix 5 3 4 input = some (input, 4) := rfl
example : runEncoded 3 4 [] input = some (.inr ()) := rfl

-- Incomplete expression, excessive cut, underflow, wrong type and truncated tail.
example : optimizePrefix 4 3 7 input = some (input, 7) := rfl
example : optimizePrefix 6 3 6 (encodeCode block) = some (encodeCode block, 6) := rfl
example : IntSum.liftCode [.pushInt 1, .add] = none := rfl
example : IntSum.liftCode [.pushNat 1, .pushNat 2, .add] = none := rfl
example : optimizePrefix 5 3 7 (input ++ [true]) = none := rfl

private def withLoad := encodeCode (block ++ [.load 0, .sub])
private def runLoad (env : List Value) :=
  (optimizePrefix 5 3 7 withLoad).bind fun p => runEncoded 3 p.2 env p.1

example : runLoad [] = some (.inl (.error .unboundVar)) := rfl
example : runLoad [.nat 2] = some (.inl (.error .typeMismatch)) := rfl
example : runLoad [.int 9] = some (.inl (.ok (.int (-8)))) := rfl

-- Differential check of both tree shapes with an environment-dependent tail.
private def checkSource (e : AxiomLang.Expr [] .int) (m : Nat) (expected : Int) : Bool :=
  match compile e with
  | none => false
  | some code =>
    let bits := encodeCode (code ++ [.load 0, .sub])
    match optimizePrefix 5 m 7 bits with
    | none => false
    | some (out, f) =>
      let result := fun b fuel => runEncoded m fuel [.int 3] b
      match result bits 7, result out f with
      | some (.inl (.ok (.int x))), some (.inl (.ok (.int y))) =>
        x == expected - 3 && y == x && f == 3 && out.length + 20 ≤ bits.length &&
          out == encodeCode [.pushInt expected, .load 0, .sub]
      | _, _ => false

private def values : List Int := [-2, -1, 0, 1, 2]

#guard values.all fun a => values.all fun b => values.all fun c =>
  checkSource (.add (.add (.litInt a) (.litInt b)) (.litInt c)) 2 (a + b + c) &&
  checkSource (.add (.litInt a) (.add (.litInt b) (.litInt c))) 3 (a + b + c)

end RecompilePrefixTests
