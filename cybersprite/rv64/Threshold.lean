import AxiomLang.RecompileRV64
import AxiomLang.Surface

open Recompile Recompile.RV64

/- Local fixture only. Check the literal before the VM's unary encoding.
   The inferred term, including its submitted cutoff, goes to the compiler. -/
private def submitted (text : String) : IO (AxiomLang.Expr [.int] .int) := do
  let tag := "v1 i32->bool x<"
  unless text.utf8ByteSize ≤ 26 && text.startsWith tag do
    throw (IO.userError "predicate format")
  let some k := (text.drop tag.length).toString.toInt?
    | throw (IO.userError "predicate literal")
  unless text == tag ++ toString k && -2147483648 ≤ k && k < 2147483648 do
    throw (IO.userError "predicate literal")
  let raw := AxiomLang.Raw.lt (.var 0) (.litInt k)
  let some test := AxiomLang.expect .bool (AxiomLang.infer [.int] raw)
    | throw (IO.userError "predicate type")
  unless test.erase = raw do throw (IO.userError "predicate erasure")
  return .ite test (.litInt 1) (.litInt 0)

/- Offline observations only. Use the compiled VM stream as the source of the RV pair. -/
def main (args : List String) : IO Unit := do
  let some p := Mask.ofCut 7 | throw (IO.userError "mask")
  let source ← match args with
    | [] => pure p.source
    | [text] => submitted text
    | _ => throw (IO.userError "predicate arity")
  unless source.erase = p.source.erase do throw (IO.userError "predicate intent")
  let some code := AxiomVM.compile source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless code.length == 6 && bits.length == 39 do throw (IO.userError "VM size")
  let some q := Mask.fromBits bits | throw (IO.userError "lift")
  let pair := emit q .pair
  let some (single, fuel) := recompile pair false 2 | throw (IO.userError "recompile")
  unless q == p && fuel == 1 && recompile pair true 2 == some (pair, 2) &&
      recompile pair false 1 == none && recompile pair.dropLast false 2 == none &&
      exec pair 1 6 100 == none do
    throw (IO.userError "RV64 contract")
  -- A valid rewrite of a different source is still stale for this request.
  let some stale := Mask.ofCut 8 | throw (IO.userError "control mask")
  let some (other, 1) := recompile (emit stale .pair) false 2
    | throw (IO.userError "control recompile")
  unless other != single && exec other 1 7 100 == some (1, 100, 0) &&
      exec single 1 7 100 == some (0, 100, 0) do
    throw (IO.userError "stale threshold control")
  let mut rows := #[]
  for x in ([-2147483648, -1, 6, 7, 8, 2147483647] : List Int) do
    let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] bits
      | throw (IO.userError "VM execution")
    let some (a, t, 0) := exec pair 2 (word x) 100 | throw (IO.userError "pair execution")
    let some (b, u, 0) := exec single fuel (word x) 100 | throw (IO.userError "single execution")
    unless y == p.value x do throw (IO.userError "source disagreement")
    rows := rows.push [x, y, a.toInt, t.toInt, b.toInt, u.toInt]
  IO.println s!"[{pair},{single},{rows.toList}]"
