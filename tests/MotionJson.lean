import AxiomVM.SessionEntry

namespace MotionJson
open AxiomLang AxiomVM

structure Config where
  lo : Int
  hi : Int
  stride : Int
  safe : lo ≤ hi ∧ 0 < stride ∧ stride ≤ 32767 ∧
    -32768 ≤ lo - stride ∧ hi + stride ≤ 32767

def encode (c : Config) : String :=
  "{\"op\":\"move\",\"min\":" ++ toString c.lo ++ ",\"max\":" ++
    toString c.hi ++ ",\"step\":" ++ toString c.stride ++ "}\n"

-- Accept exactly the canonical one-line wire format, including LF.
def decode (bytes : ByteArray) : Option Config := do
  guard (bytes.size ≤ 80)
  let s ← String.fromUTF8? bytes
  let [_,a,b,d] := s.splitOn "," | none
  let lo ← (a.drop 6).toString.toInt?
  let hi ← (b.drop 6).toString.toInt?
  let k ← ((d.drop 7).dropEnd 2).toString.toInt?
  if h : lo ≤ hi ∧ 0 < k ∧ k ≤ 32767 ∧ -32768 ≤ lo-k ∧ hi+k ≤ 32767 then
    let c : Config := ⟨lo,hi,k,h⟩
    guard ((encode c).toUTF8 == bytes)
    return c
  else none

abbrev Slots := [Ty.int, Ty.int, Ty.int]
def env (x l r : Int) : Env Slots := .cons x (.cons l (.cons r .nil))
def ir (c : Config) : Expr Slots .int :=
  let y := Expr.add (Γ := Slots) (.var .zero)
    (.mul (.litInt c.stride) (.sub (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  .ite (.lt y (.litInt c.lo)) (.litInt c.lo)
    (.ite (.lt (.litInt c.hi) y) (.litInt c.hi) y)

example (c : Config) : infer Slots (ir c).erase = some ⟨.int,ir c⟩ := by rfl

def valid (c : Config) (x l r : Int) : Prop :=
  c.lo ≤ x ∧ x ≤ c.hi ∧ 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1
instance (c : Config) (x l r : Int) : Decidable (valid c x l r) := by
  unfold valid
  infer_instance

def spec (c : Config) (x l r : Int) :=
  max c.lo (min c.hi (x + c.stride * (r-l)))

theorem width (c : Config) (x l r : Int) (h : valid c x l r) :
    (Int16.ofInt r - Int16.ofInt l).toInt = r-l ∧
    (Int16.ofInt c.stride * (Int16.ofInt r - Int16.ofInt l)).toInt = c.stride * (r-l) ∧
    (Int16.ofInt x + Int16.ofInt c.stride * (Int16.ofInt r - Int16.ofInt l)).toInt =
      x + c.stride * (r-l) := by
  have hs := c.safe
  unfold valid at h
  have hd : r-l = -1 ∨ r-l = 0 ∨ r-l = 1 := by omega
  rw [← Int16.ofInt_sub, ← Int16.ofInt_mul, ← Int16.ofInt_add]
  rcases hd with e|e|e <;> rw [e] <;>
    simp only [Int.mul_neg, Int.mul_one, Int.mul_zero] <;>
    constructor <;> try constructor
  all_goals apply Int16.toInt_ofInt_of_le <;> omega

theorem correct (c : Config) (x l r : Int) :
    (ir c).eval (env x l r) = spec c x l r := by
  have hs := c.safe
  by_cases a : x + c.stride * (r-l) < c.lo <;>
    by_cases b : c.hi < x + c.stride * (r-l) <;>
    simp [ir, env, Expr.eval, Var.lookup, spec, a, b, Int.max_def, Int.min_def] <;> grind

theorem preserves (c : Config) (x l r : Int) :
    c.lo ≤ (ir c).eval (env x l r) ∧ (ir c).eval (env x l r) ≤ c.hi := by
  have hs := c.safe
  rw [correct]
  simp only [spec, Int.max_def, Int.min_def]
  grind

def code (c : Config) := (compile (ir c)).getD []
example (c : Config) : budget (ir c) = some (29,8) := by rfl

def runVM (c : Config) (x l r : Int) :=
  exec 8 [.int x,.int l,.int r] 29 (code c) []

theorem vm (c : Config) (x l r : Int) :
    runVM c x l r = .cont [.int (spec c x l r)] 0 := by
  rw [← correct]
  exact compile_budget_correct (ir c) (env x l r) (vals := [.int x,.int l,.int r])
    (code := code c) (d := 8) (val := .int ((ir c).eval (env x l r)))
    rfl rfl rfl rfl []

inductive Result where
  | reject | fault | ok (n : Int)
deriving BEq

def tick (c : Config) (x l r : Int) : Result :=
  if valid c x l r then
    match runVM c x l r with
    | .cont [.int n] 0 => .ok n
    | _ => .fault
  else .reject

theorem contract (c : Config) (x l r : Int) :
    tick c x l r = if valid c x l r then .ok (spec c x l r) else .reject := by
  unfold tick
  rw [vm]
  split <;> rfl

#print axioms width
#print axioms preserves
#print axioms contract
def invalidSpecs : List ByteArray :=
  let good := encode ⟨0,152,1,by decide⟩
  [good.replace "move" "jump", good.replace "152" "false", good.replace "152" "1.0",
   good.replace "152" "1e2", good.replace "152" "\"152\"", good.replace "152" "0152",
   good.replace "152" "-1", good.replace "152" "32767", good.replace ":0" ":-32768",
   good.replace ":1}" ":0}", good.replace ":1}" ":-1}", good.replace ":1}" ":32768}",
   good.replace "}" ",\"min\":0}", good.replace "}" ",\"extra\":0}",
   good.replace "\"min\":0," "", good.replace "}" "", good ++ good, good ++ " ",
   good.replace "\n" "", good.replace "\n" "\r\n", "[]\n", ""].map String.toUTF8 ++
   [ByteArray.mk #[255]]

#guard invalidSpecs.all fun b => (decode b).isNone
#guard (decode (encode ⟨-32767,-32765,1,by decide⟩).toUTF8).isSome
#guard (decode (encode ⟨32765,32766,1,by decide⟩).toUTF8).isSome

def readConfig (src : String) : IO Config := do
  let f ← IO.FS.Handle.mk src .read
  let mut bytes := ByteArray.empty
  for _ in [:81] do
    let chunk ← f.read (81 - bytes.size).toUSize
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
    if bytes.size > 80 then throw (IO.userError "oversize motion")
  let some c := decode bytes | throw (IO.userError "invalid motion")
  return c


def probe (c : Config) (stem : String) : IO Unit := do
  let raw := (ir c).erase
  let closed := (checkClosed .int raw).isSome
  let admitted := (Kernel.sessionBootRaw raw).isSome
  let cap := Kernel.sessionCap
  IO.println s!"min={c.lo} max={c.hi} step={c.stride} weight={raw.weight} cap={cap} closed={closed} sessionBootRaw={admitted} budget={repr (budget (ir c))}"
  if closed || admitted || raw.weight ≤ cap || cap != 20 then
    throw (IO.userError "unexpected admission result")
  let bad : List (Int × Int × Int) :=
    [(c.lo-1,0,1),(c.hi+1,1,0),(c.lo,-1,0),(c.hi,2,0),(c.lo,0,-1),(c.hi,0,2),
     (65536,0,0),(-65536,0,0),(c.lo,65537,0),(c.hi,0,-65536)]
  for (x,l,r) in bad do
    unless tick c x l r == .reject do throw (IO.userError "input accepted")
  IO.println s!"invalid inputs rejected={bad.length}"
  IO.FS.writeFile (stem ++ ".vm") (reprStr (code c) ++ "\n")
  IO.FS.writeFile (stem ++ ".raw") (reprStr raw ++ "\n")
  let out ← IO.FS.Handle.mk (stem ++ ".csv") .write
  out.putStrLn "x,left,right,next"
  for i in [:(c.hi-c.lo+1).toNat] do
    let x := c.lo + Int.ofNat i
    for l in [0,1] do
      for r in [0,1] do
        let .ok n := tick c x l r | throw (IO.userError "VM failure")
        unless n == (ir c).eval (env x l r) do throw (IO.userError "IR mismatch")
        out.putStrLn s!"{x},{l},{r},{n}"
  out.flush
end MotionJson

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "expected source and output stem")
  let c ← MotionJson.readConfig src
  IO.println s!"invalid specs rejected={MotionJson.invalidSpecs.length} (#guard)"
  MotionJson.probe c dst
