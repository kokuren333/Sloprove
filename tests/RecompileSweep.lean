import AxiomProofs.RecompileSweep
import AxiomProofs.RecompilePrefix
import AxiomProofs.Recompile

open AxiomVM Recompile

namespace RecompileSweepTests

private def fixture : AxiomLang.Expr [] .int :=
  .mul (.sub (.add (.litInt 5) (.add (.litInt (-8)) (.litInt 4)))
    (.add (.litInt 7) (.litInt (-5)))) (.add (.litInt 3) (.litInt 4))

private def rest : List Instr :=
  [.pushInt 7, .pushInt (-5), .add, .sub, .pushInt 3, .pushInt 4, .add, .mul]

private def code := [.pushInt 5, .pushInt (-8), .pushInt 4, .add, .add] ++ rest
private def input := encodeCode code
private def first := encodeCode (.pushInt 1 :: rest)
-- Independent v0 spelling of pushInt 1, pushInt 2, sub, pushInt 7, mul.
private def output := "000101000010110010100010111111100110".toList.map (· == '1')

example : compile fixture = some code := rfl
example : optimize input = some input := rfl
example : optimizePrefix 5 3 13 input = some (first, 9) := rfl
example : optimizeAll 3 13 input = some (output, 5) := rfl
example : (input.length, first.length, output.length) = (102, 66, 36) := rfl
example : runEncoded 3 13 [] input = some (.inl (.ok (.int (fixture.eval .nil)))) := rfl
example : runEncoded 3 5 [] output = some (.inl (.ok (.int (-7)))) := rfl

-- One step short. The same bits at the unadjusted budget would succeed.
example : optimizeAll 3 12 input = some (output, 4) := rfl
example : runEncoded 3 4 [] output = some (.inr ()) := rfl
example : runEncoded 3 12 [] input = some (.inr ()) := rfl
example : runEncoded 3 12 [] output = some (.inl (.ok (.int (-7)))) := rfl
-- Stop in the middle of the second sum. Leave the unseen suffix intact.
example : optimizeAll 3 7 input = some (first, 3) := rfl
example : optimizeAll 3 0 (input ++ [true]) = none := rfl
example : optimizeAll 3 13 [true, true, true, true] = none := rfl

private def loadCode := encodeCode [.load 0, .pushInt 8, .pushInt (-7), .add, .sub]
private def loadOut := encodeCode [.load 0, .pushInt 1, .sub]

-- The load may trap before the rewritten block. A successful load occupies a slot.
example : optimizeAll 3 5 loadCode = some (loadOut, 3) := rfl
example : runEncoded 3 3 [] loadOut = some (.inl (.error .unboundVar)) := rfl
example : runEncoded 3 3 [.nat 9] loadOut = some (.inl (.error .typeMismatch)) := rfl
example : optimizeAll 2 5 loadCode = some (loadCode, 5) := rfl
example : runEncoded 2 5 [.int 9] loadCode = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 2 3 [.int 9] loadOut = some (.inl (.ok (.int 8))) := rfl

-- A natural addition still traps, even if a later integer sum shrinks.
private def wrong := encodeCode [.pushNat 2, .pushNat 5, .add, .pushInt 1, .pushInt 2, .add]
example : optimizeAll 3 6 wrong =
    some (encodeCode [.pushNat 2, .pushNat 5, .add, .pushInt 3], 4) := rfl
example : (optimizeAll 3 6 wrong).bind (fun p => runEncoded 3 p.2 [] p.1) =
    some (.inl (.error .typeMismatch)) := rfl
example : (optimizeAll 2 4 (encodeCode [.add, .pushInt 1, .pushInt 2, .add])).bind
    (fun p => runEncoded 2 p.2 [] p.1) = some (.inl (.error .stackUnderflow)) := rfl
example : (optimizeAll 2 4 (encodeCode [.pushInt 1, .pushInt 2, .add, .pushBool true])).bind
    (fun p => runEncoded 2 p.2 [] p.1) = some (.inl (.error .badFinalStack)) := rfl

-- The VM evaluates both arms. An unselected 128 can disappear under folding.
private def branch : AxiomLang.Expr [] .int :=
  .ite (.litBool true) (.litInt 0)
    (.add (.add (.litInt 127) (.litInt 1)) (.litInt (-1)))

private def branchCode : List Instr :=
  [.pushBool true, .pushInt 0, .pushInt 127, .pushInt 1, .add, .pushInt (-1), .add, .select]

private def branchOut : List Instr := [.pushBool true, .pushInt 0, .pushInt 127, .select]

example : compile branch = some branchCode := rfl
example : exec 4 [] 5 (branchCode.take 5) [] = .cont [.int 128, .int 0, .bool true] 0 := rfl
#guard optimizeAll 4 8 (encodeCode branchCode) == some (encodeCode branchOut, 4)
example : runEncoded 4 8 [] (encodeCode branchCode) = some (.inl (.ok (.int 0))) := by
  rw [runEncoded_encodeCode]
  rfl
example : runEncoded 4 4 [] (encodeCode branchOut) = some (.inl (.ok (.int 0))) := by
  rw [runEncoded_encodeCode]
  rfl

-- Compile (x - (a + b)) * (c + d). The first three steps are pushes,
-- then additions finish at source steps four and eight. Both peaks are three.
private def check (a b c d : Int) : Bool :=
  let e : AxiomLang.Expr [.int] .int :=
    .mul (.sub (.var .zero) (.add (.litInt a) (.litInt b))) (.add (.litInt c) (.litInt d))
  match compile e with
  | none => false
  | some src =>
    let bits := encodeCode src
    let accepts := fun (m fuel : Nat) (artifact : List Bool) (budget : Nat) =>
      match runEncoded m budget [.int 6] artifact with
      | some (.inl (.error .stackOverflow)) => m < 3 && m < fuel
      | some (.inr ()) => fuel < 9 && (m ≥ 3 || fuel ≤ m)
      | some (.inl (.ok (.int v))) => m ≥ 3 && fuel ≥ 9 && v == (6 - (a + b)) * (c + d)
      | _ => false
    (List.range 5).all fun m => (List.range 11).all fun fuel =>
      match optimizeAll m fuel bits with
      | none => false
      | some (out, budget) =>
        let foldL := m ≥ 3 && fuel ≥ 4
        let foldR := m ≥ 3 && fuel ≥ 8
        let left : List Instr := if foldL then [.pushInt (a + b)] else [.pushInt a, .pushInt b, .add]
        let right : List Instr := if foldR then [.pushInt (c + d)] else [.pushInt c, .pushInt d, .add]
        let folds := foldL.toNat + foldR.toNat
        out == encodeCode ([.load 0] ++ left ++ [.sub] ++ right ++ [.mul]) &&
          budget + 2 * folds == fuel && out.length + 10 * folds ≤ bits.length &&
          accepts m fuel bits fuel && accepts m fuel out budget

private def samples : List Int := [-2, 0, 3]

#guard samples.all fun a => samples.all fun b => samples.all fun c => samples.all fun d =>
  check a b c d

end RecompileSweepTests
