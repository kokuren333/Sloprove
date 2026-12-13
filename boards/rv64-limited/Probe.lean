import AxiomVM.SessionEntry
open AxiomLang AxiomVM AxiomVM.Kernel

@[export probe]
def probe (caseId x : UInt32) : UInt32 :=
  if caseId == 4 then
    let st := { artifactState [.pushInt 3] with capacity := x.toNat }
    if restoreCheckBase st && (bootSession st).isNone then 4 else 0
  else
    let r : Raw := if caseId == 1 then .add (.litInt x.toNat) (.litInt 2)
                   else if caseId == 2 then .litBool (x == 1)
                   else .litInt x.toNat
    match sessionRunRaw 3 1 3 r with
    | none => if caseId == 1 then 0 else caseId
    | some (s, used) =>
      match s.finished with
      | [(1, [.int 3])] => if used == 3 && s.ready.isEmpty && s.trapped.isEmpty then 1 else 0
      | _ => 0
