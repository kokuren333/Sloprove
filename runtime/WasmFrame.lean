import Std

/-! Independent byte check for the runtime's single-memory, flag-zero data frame.
Check the proposed data boundary and minimum against the module bytes.
The host supplies the initial zero contract. No instruction decoding here. -/

namespace RuntimeFrame

abbrev Bytes := List UInt8

/- Read only as far as the first data section. Keep section payloads isolated
so a short descriptor cannot borrow bytes from the next section. -/
namespace Memory

def leb : Nat → Bytes → Option (Nat × Bytes)
  | fuel + 1, b :: rest => do
    if b.toNat < 128 then return (b.toNat, rest)
    let (high, tail) ← leb fuel rest
    return (b.toNat % 128 + 128 * high, tail)
  | _, _ => none

def u32 (xs : Bytes) : Option (Nat × Bytes) := do
  let (n, rest) ← leb 5 xs
  guard (n < 2^32)
  return (n, rest)

def sized (cap : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (n, rest) ← u32 xs
  guard (n ≤ cap)
  let (body, tail) := rest.splitAt n
  guard (body.length = n)
  return (body, tail)

/-- Only ordinary unshared wasm32. The maximum never supplies initial space. -/
def limits (xs : Bytes) : Option (Nat × Bytes) := do
  let flags :: rest := xs | none
  guard (flags == 0 || flags == 1)
  let (low, tail) ← u32 rest
  guard (low ≤ 65536)
  if flags == 0 then return (low, tail)
  let (high, more) ← u32 tail
  guard (low ≤ high ∧ high ≤ 65536)
  return (low, more)

/-- The inner option records whether memory 0 has been declared. -/
def imports : Nat → Bytes → Option Nat → Option (Option Nat)
  | 0, rest, found => if rest.isEmpty then some found else none
  | n + 1, xs, found => do
    let (_, rest) ← sized 256 xs
    let (_, tag :: descriptor) ← sized 256 rest | none
    if tag == 0 then
      let (_, tail) ← u32 descriptor
      imports n tail found
    else
      guard (tag == 2 && found.isNone)
      let (pages, tail) ← limits descriptor
      imports n tail (some pages)

def declaration (id : UInt8) (body : Bytes) (found : Option Nat) :
    Option (Option Nat) := do
  if id != 2 && id != 5 then return found
  let (count, rest) ← u32 body
  guard (count ≤ 256)
  if id == 2 then
    imports count rest found
  else
    if count == 0 && rest.isEmpty then return found
    guard (count == 1 && found.isNone)
    let (pages, []) ← limits rest | none
    return some pages

def sections : Nat → Bytes → UInt8 → Option Nat → Option (Nat × Nat)
  | fuel + 1, id :: rest, prev, found => do
    if id == 11 then return (← found, rest.length + 1)
    guard (id == 0 || (prev < id && [1, 2, 3, 5, 6, 7, 10].contains id))
    let (body, tail) ← sized 65536 rest
    let next ← declaration id body found
    sections fuel tail (max prev id) next
  | _, _, _, _ => none

end Memory

/-- Initial pages and the byte offset of section 11 in a complete stream. -/
def memoryAtData (xs : Bytes) : Option (Nat × Nat) := do
  guard (xs.length ≤ 65536)
  let 0 :: 97 :: 115 :: 109 :: 1 :: 0 :: 0 :: 0 :: rest := xs | none
  let (pages, remaining) ← Memory.sections 32 rest 0 none
  return (pages, xs.length - remaining)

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

def memoryMatches (f : Frame) (src dst : Bytes) : Bool :=
  match memoryAtData src with
  | none => false
  | some (pages, pos) =>
    pos == f.before.length && f.limit == pages * 65536 &&
    memoryAtData dst == some (pages, pos)

def check (f : Frame) (src dst : Bytes) : Bool :=
  memoryMatches f src dst &&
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
  obtain ⟨⟨⟨⟨_, pos, bound⟩, prior⟩, input⟩, output⟩ := ok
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

/-- The two independently read minima bound every original write. Given the
host contract, dropping the last write preserves all initialized bytes. -/
theorem checked_initialization {f : Frame} {src dst : Bytes} (ok : check f src dst = true) :
    ∃ pages, memoryAtData src = some (pages, f.before.length) ∧
      memoryAtData dst = some (pages, f.before.length) ∧
      f.limit = pages * 65536 ∧ 0 < pages ∧
      (∀ w ∈ f.kept ++ [f.zero], w.stop ≤ pages * 65536) ∧
      (∀ i old, (f.addr ≤ i → i < f.addr + f.size → old = 0) →
        (f.kept ++ [f.zero]).foldl (overlay i) old = f.kept.foldl (overlay i) old) := by
  obtain ⟨_, _, pos, bound, prior, _⟩ := checked_frame ok
  have matchesMemory : memoryMatches f src dst = true := by
    simp only [check, Bool.and_eq_true] at ok
    exact ok.1.1.1.1
  unfold memoryMatches at matchesMemory
  split at matchesMemory
  · contradiction
  · next pages offset decoded =>
      simp only [Bool.and_eq_true, beq_iff_eq] at matchesMemory
      obtain ⟨⟨rfl, limit⟩, output⟩ := matchesMemory
      refine ⟨pages, decoded, output, limit, ?_, ?_, checked_byte ok⟩
      · unfold Write.stop at bound
        omega
      · intro w hw
        rw [← limit]
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with h | rfl
        · exact prior w h
        · exact bound

/-- No choice of proposed byte limit can justify a nonempty cut in zero pages. -/
theorem zero_minimum_refused {src : Bytes} {offset : Nat}
    (zero : memoryAtData src = some (0, offset)) (f : Frame) (dst : Bytes) :
    check f src dst = false := by
  cases h : check f src dst with
  | false => rfl
  | true =>
    obtain ⟨pages, decoded, _, _, pos, _⟩ := checked_initialization h
    rw [zero] at decoded
    have : 0 = pages := congrArg Prod.fst (Option.some.inj decoded)
    omega

/- A specification for reading the data bytes reconstructed by check.
The unsigned accumulator already enforces the five-group limit. For an
offset we additionally require a clear sign bit in the terminal group. -/
namespace Data

private def positiveTerminal : Nat → Bytes → Bool
  | fuel + 1, b :: rest =>
    if b.toNat < 128 then b.toNat < 64 else positiveTerminal fuel rest
  | _, _ => false

def offset (xs : Bytes) : Option (Nat × Bytes) := do
  guard (positiveTerminal 5 xs)
  let (n, rest) ← Memory.leb 5 xs
  guard (n < 2^31)
  return (n, rest)

private theorem byte_nat {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- With k continuation groups available, the final group contributes
either six or seven bits. The low seven bits do not determine the sign. -/
private theorem read_groups (k n threshold : Nat) (tail : Bytes)
    (cap : threshold ≤ 128) (fits : n < 128^k * threshold) :
    Memory.leb (k + 1) (encode threshold (k + 1) n ++ tail) = some (n, tail) ∧
    (threshold = 64 → positiveTerminal (k + 1) (encode threshold (k + 1) n ++ tail) = true) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at fits
    have small : n < 128 := by omega
    simp [encode, fits, Memory.leb, positiveTerminal, byte_nat (show n < 256 by omega), small]
    omega
  | succ k ih =>
    by_cases last : n < threshold
    · have small : n < 128 := by omega
      simp [encode, last, Memory.leb, positiveTerminal, byte_nat (show n < 256 by omega), small]
      omega
    · rw [Nat.pow_succ, Nat.mul_right_comm] at fits
      obtain ⟨high, sign⟩ := ih (n / 128) ((Nat.div_lt_iff_lt_mul (by decide)).mpr fits)
      have byte := byte_nat (show 128 + n % 128 < 256 by omega)
      have cont : ¬128 + n % 128 < 128 := by omega
      rw [encode, ite_eq_right last, List.cons_append, Memory.leb, positiveTerminal, byte]
      simp [cont, high, Nat.mod_add_div]
      exact sign

theorem u32_encode {n : Nat} (fits : n < 2^32) (tail : Bytes) :
    Memory.u32 (encode 128 5 n ++ tail) = some (n, tail) := by
  have bound : n < 128^4 * 128 := by omega
  simp [Memory.u32, (read_groups 4 n 128 tail (by decide) bound).1, fits, guard]

theorem offset_encode {n : Nat} (fits : n < 2^31) (tail : Bytes) :
    offset (encode 64 5 n ++ tail) = some (n, tail) := by
  have bound : n < 128^4 * 64 := by omega
  obtain ⟨read, sign⟩ := read_groups 4 n 64 tail (by decide) bound
  simp [offset, sign rfl, read, fits, guard]

def readRecord : Bytes → Option (Write × Bytes)
  | 0 :: 65 :: xs => do
    let (addr, 11 :: rest) ← offset xs | none
    let (payload, tail) ← Memory.sized (2^32 - 1) rest
    return (⟨addr, payload⟩, tail)
  | _ => none

theorem sized_vector {xs : Bytes} {cap : Nat} (fits : xs.length < 2^32)
    (limit : xs.length ≤ cap) (tail : Bytes) :
    Memory.sized cap (vector xs ++ tail) = some (xs, tail) := by
  simp [vector, Memory.sized, u32_encode fits, limit, guard, List.splitAt_eq]

theorem read_record (w : Write) (addr : w.addr < 2^31) (size : w.bytes.length < 2^32)
    (tail : Bytes) : readRecord (record w ++ tail) = some (w, tail) := by
  have limit : w.bytes.length ≤ 2^32 - 1 := by omega
  simp [record, readRecord, offset_encode addr, sized_vector size limit]

private def records : Nat → Bytes → Option (List Write)
  | 0, [] => some []
  | 0, _ => none
  | n + 1, xs => do
    let (w, rest) ← readRecord xs
    return w :: (← records n rest)

def readSection : Bytes → Option (List Write × Bytes)
  | 11 :: xs => do
    let (body, tail) ← Memory.sized 65536 xs
    let (count, rest) ← Memory.u32 body
    guard (count ≤ 64)
    return (← records count rest, tail)
  | _ => none

private theorem read_records (ws : List Write) (addr : ∀ w ∈ ws, w.addr < 2^31)
    (size : (ws.flatMap record).length ≤ 65536) :
    records ws.length (ws.flatMap record) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append] at size
    have payload : w.bytes.length < 2^32 := by
      simp only [record, vector, List.length_append] at size
      omega
    have rest := ih (fun x hx => addr x (List.mem_cons_of_mem _ hx)) (by omega)
    simp [records, read_record w (addr w (by simp)) payload, rest]

theorem read_section (ws : List Write) (tail : Bytes) (count : ws.length ≤ 64)
    (addr : ∀ w ∈ ws, w.addr < 2^31) (size : (dataSection ws).length ≤ 65536) :
    readSection (dataSection ws ++ tail) = some (ws, tail) := by
  have body : (encode 128 5 ws.length ++ ws.flatMap record).length ≤ 65536 := by
    unfold dataSection vector at size
    rw [List.length_cons, List.length_append] at size
    omega
  have sized := sized_vector (by omega) body tail
  rw [List.length_append] at body
  have read := read_records ws addr (by omega)
  simp [dataSection, readSection, sized, u32_encode (show ws.length < 2^32 by omega),
    guard, count, read]

/- Literal bytes pin the sign and width boundaries independently of encode. -/
example :
    encode 64 5 63 = [0x3f] ∧ encode 64 5 64 = [0xc0, 0] ∧
    encode 128 5 127 = [0x7f] ∧ encode 128 5 128 = [0x80, 1] ∧
    encode 64 5 8191 = [0xff, 0x3f] ∧ encode 64 5 8192 = [0x80, 0xc0, 0] := by
  decide

example :
    offset [0x3f, 11] = some (63, [11]) ∧ offset [0xc0, 0, 11] = some (64, [11]) ∧
    Memory.u32 [0x7f, 0xff] = some (127, [0xff]) ∧
    Memory.u32 [0x80, 1, 0xff] = some (128, [0xff]) ∧
    offset [0xff, 0x3f, 11] = some (8191, [11]) ∧
    offset [0x80, 0xc0, 0, 11] = some (8192, [11]) := by
  decide

example :
    offset [255, 255, 255, 255, 7, 11] = some (2^31 - 1, [11]) ∧
    Memory.u32 [255, 255, 255, 255, 15, 0] = some (2^32 - 1, [0]) ∧
    offset [0x40, 11] = none ∧ Memory.u32 [0x40, 11] = some (64, [11]) ∧
    offset [0x80, 0, 11] = some (0, [11]) := by
  decide

example :
    offset [192] = none ∧ Memory.u32 [128, 128] = none ∧
    offset [128, 128, 128, 128, 8] = none ∧
    Memory.u32 [128, 128, 128, 128, 16] = none ∧
    offset [128, 128, 128, 128, 128, 0] = none ∧
    Memory.u32 [128, 128, 128, 128, 128, 0] = none := by
  decide

-- A one-byte section shortfall must not consume the suffix as payload.
example :
    (readSection [11, 8, 1, 0, 65, 192, 0, 11, 1, 42, 99]).map
      (fun (ws, tail) => (ws.map Write.addr, ws.map Write.bytes, tail)) =
        some ([64], [[42]], [99]) ∧
    (readSection [11, 7, 1, 0, 65, 192, 0, 11, 1, 42, 99]).isNone = true ∧
    (readSection [11, 2, 0, 0]).isNone = true := by
  decide

end Data

private theorem wrapped_size {f : Frame} {ws : List Write} {pages pos : Nat}
    (decoded : memoryAtData (f.wrap ws) = some (pages, pos)) :
    (dataSection ws).length ≤ 65536 := by
  have limit : (f.wrap ws).length ≤ 65536 := by
    by_cases over : (f.wrap ws).length ≤ 65536
    · exact over
    simp [memoryAtData, guard, over] at decoded
    contradiction
  simp only [Frame.wrap, List.length_append] at limit
  omega

/-- At the common data start the two byte streams decode to the actual
overlay plans and the same suffix. Count and address constraints are
explicit profile premises, since check alone does not test them. -/
theorem checked_data {f : Frame} {src dst : Bytes} (ok : check f src dst = true)
    (count : (f.kept ++ [f.zero]).length ≤ 64)
    (addr : ∀ w ∈ f.kept ++ [f.zero], w.addr < 2^31) :
    Data.readSection (src.drop f.before.length) = some (f.kept ++ [f.zero], f.after) ∧
    Data.readSection (dst.drop f.before.length) = some (f.kept, f.after) := by
  obtain ⟨_, input, output, _⟩ := checked_initialization ok
  obtain ⟨rfl, rfl, _⟩ := checked_frame ok
  have kept : f.kept.length ≤ 64 := by
    simp at count
    omega
  simp only [Frame.wrap, List.append_assoc, List.drop_left]
  exact ⟨Data.read_section _ _ count addr (wrapped_size input),
    Data.read_section _ _ kept (fun w hw => addr w (by simp [hw])) (wrapped_size output)⟩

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
