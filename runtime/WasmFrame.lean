import Std

/-! Independent byte check for the runtime's single-memory, flag-zero data frame.
The caller supplies the section boundaries, the declared minimum in bytes and
the initial zero contract. No instruction decoding or Wasm execution here. -/

namespace RuntimeFrame

abbrev Bytes := List UInt8

structure Write where
  addr : Nat
  bytes : Bytes

def Write.stop (w : Write) : Nat := w.addr + w.bytes.length

/-- The supported offsets are nonnegative signed i32. For them and u32
lengths, the only difference is the last group's sign bit. -/
def encode (threshold : Nat) : Nat → Nat → Bytes
  | 0, _ => []
  | fuel + 1, n =>
    if n < threshold then [n.toUInt8]
    else (128 + n % 128).toUInt8 :: encode threshold fuel (n / 128)

def vector (xs : Bytes) : Bytes := encode 128 5 xs.length ++ xs

def record (w : Write) : Bytes :=
  [0, 65] ++ encode 64 5 w.addr ++ [11] ++ vector w.bytes

def dataSection (ws : List Write) : Bytes :=
  11 :: vector (encode 128 5 ws.length ++ ws.flatMap record)

structure Frame where
  before : Bytes
  after : Bytes
  kept : List Write
  addr : Nat
  size : Nat
  limit : Nat

def Frame.zero (f : Frame) : Write := ⟨f.addr, List.replicate f.size 0⟩

def Frame.wrap (f : Frame) (ws : List Write) : Bytes :=
  f.before ++ dataSection ws ++ f.after

def check (f : Frame) (src dst : Bytes) : Bool :=
  decide (0 < f.size ∧ f.addr + f.size ≤ f.limit) &&
  f.kept.all (fun w => decide (w.stop ≤ f.limit ∧
    (w.stop ≤ f.addr ∨ f.addr + f.size ≤ w.addr ∨ w.bytes.length = 0))) &&
  (src == f.wrap (f.kept ++ [f.zero])) && (dst == f.wrap f.kept)

/-- Both *complete* streams have a common frame. In particular the emitted
vector has the unchanged prefix of records, and none can touch the cut. -/
theorem checked_frame {f : Frame} {src dst : Bytes} (ok : check f src dst = true) :
    src = f.wrap (f.kept ++ [f.zero]) ∧ dst = f.wrap f.kept ∧
    0 < f.zero.bytes.length ∧ f.zero.stop ≤ f.limit ∧
    (∀ w ∈ f.kept, w.stop ≤ f.limit) ∧
    (∀ i, f.addr ≤ i → i < f.zero.stop →
      ∀ w ∈ f.kept, w.addr ≤ i → i < w.stop → False) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨pos, bound⟩, prior⟩, input⟩, output⟩ := ok
  refine ⟨input, output, ?_, ?_, fun w hw => (prior w hw).1, ?_⟩
  · simpa [Frame.zero]
  · simpa [Write.stop, Frame.zero]
  · intro i lo hi w hw left right
    have outside := (prior w hw).2
    simp only [Frame.zero, Write.stop, List.length_replicate] at hi outside right
    omega

/-- Read one byte from the ordered records, with the host byte as fallback. -/
def overlay (i : Nat) (old : UInt8) (w : Write) : UInt8 :=
  if w.addr ≤ i ∧ i < w.stop then w.bytes[i - w.addr]?.getD old else old

/-- The runtime frame check also suffices for pointwise equality in this
bounded overlay model. The initial byte is constrained only inside the cut. -/
theorem checked_byte {f : Frame} {src dst : Bytes} (ok : check f src dst = true)
    (i : Nat) (old : UInt8) (fresh : f.addr ≤ i → i < f.addr + f.size → old = 0) :
    (f.kept ++ [f.zero]).foldl (overlay i) old = f.kept.foldl (overlay i) old := by
  obtain ⟨_, _, _, _, _, disjoint⟩ := checked_frame ok
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [overlay]
  split
  · next hit =>
      have free : ∀ w ∈ f.kept, ¬(w.addr ≤ i ∧ i < w.stop) :=
        fun w hw h => disjoint i hit.1 hit.2 w hw h.1 h.2
      have same (ws : List Write) (h : ∀ w ∈ ws, ¬(w.addr ≤ i ∧ i < w.stop)) :
          ws.foldl (overlay i) old = old := by
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          rw [List.foldl_cons, show overlay i old w = old by simp [overlay, h w (by simp)]]
          exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp only [Write.stop, Frame.zero, List.length_replicate] at hit
      have idx : i - f.addr < f.size := by omega
      rw [same _ free, fresh hit.1 hit.2]
      simp [Frame.zero, idx]
  · rfl

/-- Arguments select slices, never code. Rebuilding the headers here checks
the Python reader's locations and claimed lengths against the actual pair. -/
def retained (src : ByteArray) : List Nat → Option (List Write)
  | [] => some []
  | addr :: start :: size :: rest => do
    guard (addr < 2^31 && start + size ≤ src.size)
    let tail ← retained src rest
    return ⟨addr, (src.extract start (start + size)).data.toList⟩ :: tail
  | _ => none

def verify (pair : ByteArray) : List Nat → Bool
  | split :: first :: last :: limit :: addr :: size :: slices =>
    if split > 65536 || split > pair.size || pair.size - split ≥ split ||
       first > last || last > split || addr ≥ 2^31 || size > split ||
       limit > 2^32 || slices.length > 3 * 64 then false else
    let src := pair.extract 0 split
    match retained src slices with
    | none => false
    | some kept =>
      let f : Frame := ⟨(src.extract 0 first).data.toList,
        (src.extract last split).data.toList, kept, addr, size, limit⟩
      check f src.data.toList (pair.extract split pair.size).data.toList
  | _ => false

end RuntimeFrame

def main (args : List String) : IO UInt32 := do
  let some ns := args.mapM String.toNat? | return 1
  let input ← IO.getStdin
  let mut pair := ByteArray.empty
  repeat
    let part ← input.read 8192
    if part.isEmpty then break
    pair := pair ++ part
    if pair.size > 131072 then return 1
  if RuntimeFrame.verify pair ns then
    IO.println "frame matched"
    return 0
  return 1
