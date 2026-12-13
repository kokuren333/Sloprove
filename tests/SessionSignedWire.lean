import AxiomVM.Kernel

namespace SessionSignedWire
open AxiomVM AxiomVM.Kernel

-- Keep channel, capability and capacity valid on both sides of each limit.
private def sender : KernelState :=
  { ready := [{ pid := 0, code := [], env := [], stack := [],
                caps := [.send 0], maxStack := 0 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 1 }

private def delivered (i : Int) :=
  (sendWire sender 0 0 (.int i)).map fun s => queueOf s.boxes 0

-- The ungated send is a control for unrelated rejection.
private def rejected (i : Int) : Bool :=
  (sendMsg sender 0 0 (.int i)).isSome && (delivered i).isNone

#guard rejected (-9223372036854775809)
#guard delivered (-9223372036854775808) == some [.int (-9223372036854775808)]
#guard delivered 9223372036854775807 == some [.int 9223372036854775807]
#guard rejected 9223372036854775808

end SessionSignedWire
