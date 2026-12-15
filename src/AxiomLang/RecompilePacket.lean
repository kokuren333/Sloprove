import AxiomLang.RecompileWindow

/-! One frozen review round. Keep the ordered demand at the receiver.
The sender has the authoritative archive and receives distinct headers. -/

namespace Recompile.Review.Packet

def request (msg : List Header) := msg.eraseDups

/-- Send matching records once in archive order, including all original fields. -/
def select (a : Archive) (headers : List Header) : Archive :=
  a.filter fun e => decide (e.header ∈ headers)

def packet (a : Archive) (msg : List Header) := select a (request msg)

def cost (weight : Event → Nat) (xs : Archive) := (xs.map weight).sum

/-- Only the response payload is metered. A partial answer cannot authorize
publication. The decoder still requires every occurrence in the demand. -/
def bounded (weight : Event → Nat) (cap : Nat) (a : Archive)
    (msg : List Header) : Option Archive := do
  let reply := packet a msg
  guard (cost weight reply ≤ cap)
  recover reply msg

def lookup (a : Archive) (msg : List Header) := recover (packet a msg) msg

end Recompile.Review.Packet
