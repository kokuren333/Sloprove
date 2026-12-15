import AxiomLang.RecompileReplay
import AxiomProofs.RecompileWasm

/-! # Exact incremental replay of synthetic review batches -/

open Recompile Recompile.Review

namespace AxiomProofs.Recompile.Review

/-- One unambiguous record per revision. -/
def Valid (a : Archive) : Prop :=
  (a.map Event.key).Nodup ∧ ∀ e ∈ a, e.header.status ≠ .unclear

theorem valid_empty : Valid [] := by simp [Valid]

private theorem extend {a : Archive} {e : Event} (ok : Valid a)
    (clear : e.header.status ≠ .unclear) (fresh : e.key ∉ a.map Event.key) :
    Valid (a ++ [e]) := by
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨ok.1, by simp, ?_⟩
    intro k hk b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst b
    exact fun eq => fresh (eq ▸ hk)
  · intro y hy
    rcases List.mem_append.mp hy with mem | one
    · exact ok.2 y mem
    · rw [List.mem_singleton.mp one]
      exact clear

/-- The old archive is a prefix. Every distinct update is retained exactly once,
including revisions with the same item number and edits to context alone. -/
theorem scan_spec {a xs b : Archive} (ok : Valid a) (done : scan a xs = some b) :
    Valid b ∧ (∃ suffix, b = a ++ suffix) ∧
      ∀ e, e ∈ b ↔ e ∈ a ∨ e ∈ xs := by
  induction xs generalizing a with
  | nil =>
    simp only [scan, Option.some.injEq] at done
    subst b
    exact ⟨ok, ⟨[], by simp⟩, by simp⟩
  | cons x xs ih =>
    rw [scan] at done
    split at done
    · contradiction
    next clear =>
      split at done
      next dup =>
        obtain ⟨valid, pre, mem⟩ := ih ok done
        refine ⟨valid, pre, fun e => ?_⟩
        rw [mem, List.mem_cons]
        exact ⟨fun h => h.imp_right Or.inr, fun
          | .inl h => .inl h
          | .inr (.inl eq) => .inl (eq ▸ dup)
          | .inr (.inr h) => .inr h⟩
      next =>
        split at done
        · contradiction
        next fresh =>
          obtain ⟨valid, ⟨tail, pre⟩, mem⟩ := ih (extend ok clear fresh) done
          refine ⟨valid, ⟨x :: tail, by simp [pre]⟩, fun e => ?_⟩
          simp [mem, or_assoc]

/-- Snapshot a finite batch. Edits arriving during review are the next batch.
Failure in either part makes the combined replay fail as well. -/
theorem scan_append (a xs late : Archive) :
    scan a (xs ++ late) = (scan a xs).bind (fun b => scan b late) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, scan]
    split
    · rfl
    split
    · exact ih a
    split <;> simp [ih]

theorem delta_append {a xs b late d : Archive} (ok : Valid a)
    (first : scan a xs = some b) (second : scan b late = some d) :
    delta a d = delta a b ++ delta b d := by
  obtain ⟨valid, ⟨u, hu⟩, _⟩ := scan_spec ok first
  obtain ⟨_, ⟨v, hv⟩, _⟩ := scan_spec valid second
  unfold delta
  rw [hv, List.drop_left, hu, List.append_assoc, List.drop_left, List.drop_left, List.map_append]

theorem detail_exact {a : Archive} (ok : Valid a) {e : Event} (mem : e ∈ a) :
    detail e.header a = some e := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    have keys := List.nodup_cons.mp ok.1
    rcases List.mem_cons.mp mem with rfl | rest
    · simp [detail]
    · have ne : x.header ≠ e.header := by
        intro eq
        exact keys.1 (List.mem_map.mpr ⟨e, rest, congrArg Header.key eq.symm⟩)
      rw [detail, ite_eq_right ne]
      exact ih ⟨keys.2, fun y hy => ok.2 y (List.mem_cons_of_mem _ hy)⟩ rest

private theorem recover_map {a : Archive} (ok : Valid a) (ys : Archive)
    (sub : ∀ e ∈ ys, e ∈ a) :
    recover a (ys.map Event.header) = some ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have head := detail_exact ok (sub y (by simp))
    have tail := ih (fun e he => sub e (List.mem_cons_of_mem _ he))
    unfold recover at *
    rw [List.map_cons, List.mapM_cons, head, tail]
    rfl

/-- Even after later arrivals, every earlier delta expands exactly in order. -/
theorem recover_delta {a xs b late d : Archive} (ok : Valid a)
    (first : scan a xs = some b) (second : scan b late = some d) :
    recover d (delta a b) = some (b.drop a.length) := by
  obtain ⟨valid, _, _⟩ := scan_spec ok first
  obtain ⟨final, _, mem⟩ := scan_spec valid second
  exact recover_map final _ fun e h => (mem e).mpr (.inl (List.mem_of_mem_drop h))

/-- Even a conflict that changes only omitted context cannot be deduplicated. -/
theorem conflict {a xs : Archive} (ok : Valid a) {x y : Event}
    (hx : x ∈ a ++ xs) (hy : y ∈ a ++ xs) (key : x.key = y.key) (diff : x ≠ y) :
    scan a xs = none := by
  cases done : scan a xs with
  | none => rfl
  | some b =>
    obtain ⟨valid, _, mem⟩ := scan_spec ok done
    have xb := (mem x).mpr (List.mem_append.mp hx)
    have yb := (mem y).mpr (List.mem_append.mp hy)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp xb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp yb
    have ei : i < (b.map Event.key).length := by simpa
    have ej : j < (b.map Event.key).length := by simpa
    have same : i = j := (valid.1.getElem_inj (hi := ei) (hj := ej)).mp (by
      rw [List.getElem_map, List.getElem_map]
      exact key)
    subst j
    exact False.elim (diff rfl)

theorem retries {a xs : Archive} (ok : Valid a) (seen : ∀ e ∈ xs, e ∈ a) :
    scan a xs = some a ∧ delta a a = [] := by
  refine ⟨?_, by simp [delta]⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have dup := seen x (by simp)
    simp only [scan, ok.2 x dup, dup, ite_true, ite_false]
    exact ih (fun e he => seen e (List.mem_cons_of_mem _ he))

private theorem detail_header {a : Archive} {h : Header} {e : Event}
    (hit : detail h a = some e) : e.header = h := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    rw [detail] at hit
    split at hit
    · cases hit
      assumption
    · exact ih hit

/-- Under this decoder the header sequence is forced by exact ordered recovery. -/
theorem recover_unique {a ys : Archive} {msg : List Header}
    (hit : recover a msg = some ys) : msg = ys.map Event.header := by
  induction msg generalizing ys with
  | nil =>
    change some [] = some ys at hit
    cases hit
    rfl
  | cons h msg ih =>
    unfold recover at hit
    rw [List.mapM_cons] at hit
    obtain ⟨e, hd, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [List.map_cons, detail_header hd, ← ih ht]

/-- Count headers only. This does not compare other codecs or detail requests. -/
theorem delta_cost {a xs b late d : Archive} (ok : Valid a)
    (first : scan a xs = some b) (second : scan b late = some d) :
    recover d (delta a b) = some (b.drop a.length) ∧
    ∀ msg, recover d msg = some (b.drop a.length) →
      msg = delta a b ∧ msg.length = b.length - a.length := by
  refine ⟨recover_delta ok first second, fun msg h => ?_⟩
  rw [recover_unique h]
  simp [delta]

/-- This equality includes refusal. A later edit cannot change an earlier
fixture's peak or fuel check. -/
theorem probe_exact {a : Archive} (ok : Valid a) {e : Event} (mem : e ∈ a)
    (c : Contract) :
    probe c a e.header = Recompile.Wasm.recompile c e.header.fuel e.artifact := by
  rw [probe, detail_exact ok mem, Option.bind_some]

/-- On-demand evaluation uses exactly the original artifact and fuel. -/
theorem probe_sound {a : Archive} (ok : Valid a) {e : Event} (mem : e ∈ a)
    {c : Contract} {out : Recompile.Wasm.Bytes} {fuel : Nat}
    (hit : probe c a e.header = some (out, fuel)) :
    c.allowReplacement = true ∧ c.observeSteps = false ∧
    ∃ t v, Recompile.Wasm.lift e.artifact = some t ∧
      e.header.fuel = fuel + 2 * t.adds ∧ WithinLimit c [] e.header.fuel t.lower [] ∧
      Recompile.Wasm.run e.artifact = some v ∧ Recompile.Wasm.run out = some v ∧
      out.length ≤ e.artifact.length := by
  rw [probe_exact ok mem] at hit
  obtain ⟨allow, timing, t, v, _, lift, _, budget, safe, _, _, _, src, dst, _, size⟩ :=
    Wasm.recompile_sound [] hit
  exact ⟨allow, timing, t, v, lift, budget, safe, src, dst, size⟩

end AxiomProofs.Recompile.Review
