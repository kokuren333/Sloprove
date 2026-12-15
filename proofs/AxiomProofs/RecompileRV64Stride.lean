import AxiomLang.RecompileRV64Stride
import AxiomProofs.RecompileRV64Rolling

open Recompile Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride

namespace AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride

theorem matches_iff (m : Mode) (c : Cache) (w : Window) :
    matchesTwo m c w = true ↔ m.slides = true ∧ eligible w.last = true ∧
      c.stream = w.stream ∧ c.cursor.toNat + 2 = w.cursor.toNat ∧
      c.overlap.tail = w.front.take 6 := by simp [matchesTwo, and_assoc]

private theorem front_eq (w : Window) : w.front.take 6 ++ [incoming w] = w.front := by
  unfold incoming
  rw [← List.take_succ_eq_append_getElem, List.take_of_length_le (by rw [w.width]; decide)]

/-- The subtraction is exact, including when both departing samples contributed. -/
theorem removal (prev : Window) (s : State) :
    let c := snapshot prev s
    tally (c.bits.take 2) ≤ c.count ∧ remaining c ≤ 6 ∧
    remaining c = (c.overlap.tail.filter alert).length ∧
    c.bits.drop 2 = c.overlap.tail.map alert := by
  have len : prev.samples.length = 8 := by simp [Window.samples, prev.width]
  simp only [snapshot, remaining, recount]
  generalize prev.samples = xs at len ⊢
  cases xs with
  | nil => simp at len
  | cons a xs =>
    cases xs with
    | nil => simp at len
    | cons b ys =>
      have bound := List.length_filter_le alert ys
      simp only [List.length_cons] at len
      cases ha : alert a <;> cases hb : alert b <;> simp [tally,ha,hb] <;> omega

theorem advance_eq_recount (prev w : Window) (s : State)
    (h : (snapshot prev s).overlap.tail = w.front.take 6) :
    let c := snapshot prev s
    let a := alert (incoming w)
    let b := alert w.last.input
    remaining c + a.toNat ≤ 7 ∧ (advance c a b).2 ≤ 8 ∧
      advance c a b = (w.samples.map alert, recount w) := by
  obtain ⟨_,bound,n,bits⟩ := removal prev s
  have first : remaining (snapshot prev s) + (alert (incoming w)).toNat ≤ 7 := by
    cases alert (incoming w) <;> simp <;> omega
  refine ⟨first,?_,?_⟩
  · simp only [advance]
    cases alert w.last.input <;> simp <;> omega
  · have eq : w.samples = w.front.take 6 ++ [incoming w,w.last.input] := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append, Window.samples] using
        congrArg (fun xs => xs ++ [w.last.input]) (front_eq w).symm
    simp only [advance, bits, n, h, recount, eq]
    cases ha : alert (incoming w) <;> cases hb : alert w.last.input <;>
      simp [ha,hb, Nat.add_assoc]

private theorem bit (q : Request) (v : valid q = true) (s : State) :
    contribution q.live (step s q) = some (alert q.input) := by
  unfold contribution
  rw [step_sound, reference_eq, ite_eq_left v]
  by_cases hx : q.input.toInt < 7 <;>
    simp [observe, Mask.value_eq, mask, hx, alert, Recompile.RV64.word]

theorem draft_exact (m : Mode) (prev w : Window) (s : State)
    (h : matchesTwo m (snapshot prev s) w = true) :
    ∃ t, (draft m (snapshot prev s) w).candidate = some (snapshot w t) := by
  obtain ⟨_,e,_,_,overlap⟩ := (matches_iff ..).mp h
  have v : valid w.last = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1
  let c := snapshot prev s
  let r := step (seed m (some c)) (call w.last false (incoming w))
  let t := step r.next (second w r)
  have a : contribution w.last.live r = some (alert (incoming w)) :=
    bit (call w.last false (incoming w)) v _
  have b : contribution w.last.live t = some (alert w.last.input) := bit (second w r) v _
  refine ⟨t.next,?_⟩
  unfold t r c at *
  simp [draft, a, b, (advance_eq_recount prev w s overlap).2.2]
  rfl

theorem refused (m : Mode) (old : Option Cache) (w : Window)
    (bad : Schedule.Resume.fits w.last = false ∨ valid w.last = false) :
    serve m old w = ⟨old,[],[],false,false⟩ := by
  rcases bad with h | h <;> simp [serve,h]

theorem reseed (m : Mode) (c : Cache) (w : Window) (slides : m.slides = true)
    (fit : Schedule.Resume.fits w.last = true) (v : valid w.last = true)
    (miss : matchesTwo m c w = false) :
    serve m (some c) w = execute .pair (some c) w := by
  simp [serve,fit,v,Option.filter,miss,fallbackMode,slides]

theorem reseed_blocks (m : Mode) (c : Cache) (w : Window) (slides : m.slides = true)
    (fit : Schedule.Resume.fits w.last = true) (v : valid w.last = true)
    (miss : matchesTwo m c w = false) :
    (serve m (some c) w).reports.map Report.block =
      List.replicate (if w.last.veto then 16 else 8) (some (original,2)) := by
  rw [reseed m c w slides fit v miss]
  have eq : stage .pair (some c) w = stage .pair none w := by
    simp [stage,reuseSlot,Option.filter,hit,Mode.slides,seed,usePair]
  cases fault : w.last.veto
  · obtain ⟨s,hs⟩ := staged .pair none initial w v
    simp [execute,fault,eq,commit,hs,recovery_blocks w v]
  · rw [(retry_exactly_once .pair (some c) w v fault).2.2.1,eq,List.map_append,recovery_blocks w v]
    rfl

private theorem retry_trace (w : Window) (v : valid w.last = true) :
    let o := execute .pair none (retry w)
    o.reports = (stage .pair none (retry w)).reports ∧
    o.published = [recount w] ∧ ∃ s, o.next = some (snapshot w s) := by
  obtain ⟨s,hs⟩ := staged .pair none initial (retry w) v
  have nv : (retry w).last.veto = false := rfl
  simp only [execute,nv,Bool.false_and,Bool.false_eq_true,↓reduceIte,commit,hs]
  exact ⟨trivial,rfl,s,rfl⟩

/-- On a funded valid request, install exactly the new snapshot even on a miss. -/
theorem installed (m : Mode) (old : Option Cache) (safe : Safe old) (w : Window)
    (fit : Schedule.Resume.fits w.last = true) (v : valid w.last = true) :
    let o := serve m old w
    o.published = [recount w] ∧ ∃ s, o.next = some (snapshot w s) := by
  simp only [serve,fit,v,Bool.and_self,↓reduceIte]
  split
  · rename_i c eq
    have mem : c ∈ old ∧ matchesTwo m c w = true := Option.filter_eq_some_iff.mp eq
    obtain ⟨prev,s,rfl⟩ := safe c mem.1
    cases fault : w.last.veto
    · obtain ⟨t,ht⟩ := draft_exact m prev w s mem.2
      simp only [finish, fault, Bool.false_eq_true, ↓reduceIte, commit, ht]
      exact ⟨rfl,t,rfl⟩
    · obtain ⟨_,pub,t,ht⟩ := retry_trace w v
      simp [finish,fault,commit,pub,ht]
      exact ⟨t,rfl⟩
  · cases fault : w.last.veto
    · obtain ⟨s,hs⟩ := staged (fallbackMode m old) old safe w v
      simp only [execute,fault,Bool.false_and,Bool.false_eq_true,↓reduceIte,commit,hs]
      exact ⟨rfl,s,rfl⟩
    · obtain ⟨pub,_,_,next⟩ := retry_exactly_once (fallbackMode m old) old w v fault
      exact ⟨pub,next⟩

theorem serve_sound (m : Mode) (old : Option Cache) (safe : Safe old) (w : Window) :
    let o := serve m old w
    o.published = (if Schedule.Resume.fits w.last then output w else []) ∧ Safe o.next := by
  cases f : Schedule.Resume.fits w.last with
  | false => simp [refused m old w (.inl f), safe]
  | true =>
    cases v : valid w.last with
    | false => simp [refused m old w (.inr v), safe, output, v]
    | true =>
      obtain ⟨p,s,h⟩ := installed m old safe w f v
      simp only [p,h,output,v,↓reduceIte,true_and]
      intro c hc
      exact ⟨w,s,(Option.mem_some_iff.mp hc).symm⟩

theorem pause (m : Mode) (p : Port) (stop : p.credit = 0 ∨ p.pending = none) :
    poll m p = (p,none) := by
  rcases stop with h | h <;> simp [poll,h]

theorem funded (m : Mode) (old : Option Cache) (w : Window) (n : UInt8) (h : n ≠ 0) :
    let o := serve m old w
    poll m ⟨old,some w,n⟩ = (⟨o.next,none,n-1⟩,some o) ∧
    (n-1).toNat + 1 = n.toNat := by
  refine ⟨by simp [poll,h],?_⟩
  have nz : n.toNat ≠ 0 := fun eq => h (UInt8.toNat_inj.mp eq)
  have ge : (1 : UInt8) ≤ n := by
    change (1 : Nat) ≤ n.toNat
    omega
  rw [UInt8.toNat_sub_of_le _ _ ge, show (1 : UInt8).toNat = 1 from rfl]
  omega

theorem final_credit_veto (m : Mode) (c : Cache) (w : Window)
    (fit : Schedule.Resume.fits w.last = true) (hit : matchesTwo m c w = true)
    (fault : w.last.veto = true) :
    let d := draft m c w
    let o := serve m (some c) w
    let done : Port := ⟨o.next,none,0⟩
    poll m ⟨some c,some w,0⟩ = (⟨some c,some w,0⟩,none) ∧
    poll m ⟨some c,some w,1⟩ = (done,some o) ∧ poll m done = (done,none) ∧
    (commit (some c) d true).next = some c ∧ (commit (some c) d true).published = [] ∧
    o.recovered = true ∧ o.published = [recount w] ∧
    o.reports = d.reports ++ (stage .pair none (retry w)).reports ∧
    o.reports.length = 10 ∧ ∃ s, o.next = some (snapshot w s) := by
  have e := ((matches_iff ..).mp hit).2.1
  have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1
  have rv : valid (retry w).last = true := v
  have len : (stage .pair none (retry w)).reports.length = 8 := by
    rw [stage_budget, ite_eq_left rv, ite_eq_right (by simp [stage,rv,reuseSlot])]
  obtain ⟨rs,pub,s,next⟩ := retry_trace w v
  refine ⟨rfl,by simp [poll],rfl,rfl,rfl,?_⟩
  have two : (draft m c w).reports.length = 2 := rfl
  simp [serve,fit,v,Option.filter,hit,finish,fault,commit,rs,pub,next,two,len]
  exact ⟨s,rfl⟩

private theorem draft_checks (m : Mode) (c : Cache) (w : Window) :
    checks (draft m c w).reports ≤ if w.last.checkCredit then 1 else 0 := by
  let q := call w.last false (incoming w)
  let s := seed m (some c)
  let r := step s q
  let t := step r.next (second w r)
  change checks [r,t] ≤ _
  have skip (h : w.last.checkCredit = false ∨ r.work = .check) : t.work ≠ .check := by
    apply (check_budget r.next (second w r) _).1
    rcases h with h | h <;> simp [second,h]
  cases e : w.last.checkCredit
  · have first : r.work ≠ .check := (check_budget s q e).1
    simp [checks, first, skip (.inl e)]
  · by_cases hr : r.work = .check
    · simp [checks,hr,skip (.inr hr)]
    · simp [checks,hr,List.filter_cons]
      split <;> simp

theorem resources (m : Mode) (old : Option Cache) (w : Window) :
    let rs := (serve m old w).reports
    rs.length ≤ 16 ∧ checks rs ≤ if w.last.checkCredit then 1 else 0 := by
  simp only [serve]
  split
  · rename_i ok
    split
    · rename_i c _
      have v := (Bool.and_eq_true_iff.mp ok).2
      have rv : valid (retry w).last = true := v
      have len : (execute .pair none (retry w)).reports.length = 8 := by
        rw [(retry_trace w v).1, stage_budget, ite_eq_left rv,
          ite_eq_right (by simp [stage,rv,reuseSlot])]
      have cost := validation_budget .pair none (retry w)
      have noCheck : (retry w).last.checkCredit = false := rfl
      rw [ite_eq_right (by simp [noCheck])] at cost
      have two : (draft m c w).reports.length = 2 := rfl
      have add (a b : List Report) : checks (a ++ b) = checks a + checks b := by simp [checks]
      have first := draft_checks m c w
      cases fault : w.last.veto
      · have eq : (commit (some c) (draft m c w) false).reports = (draft m c w).reports := by
          unfold commit
          simp only [Bool.false_eq_true,↓reduceIte]
          split <;> rfl
        simp [finish,fault,eq,two,first]
      · simp [finish,fault,commit,add,two,len,Nat.eq_zero_of_le_zero cost,first]
    · exact ⟨budget ..,validation_budget ..⟩
  · simp [checks]

theorem body_words (m : Mode) (old : Option Cache) (w : Window) :
    Schedule.words (serve m old w).reports ≤ 32 := by
  have bound (rs : List Report) : Schedule.words rs ≤ 2 * rs.length := by
    induction rs with
    | nil => exact Nat.le_refl 0
    | cons r rs ih =>
      simp only [Schedule.words,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      rw [Report.block]
      cases r.result.isSome <;> cases r.next.ready <;> simp <;> omega
  exact Nat.le_trans (bound _) (Nat.mul_le_mul_left 2 (resources m old w).1)

theorem run_sound (m : Mode) (old : Option Cache) (safe : Safe old) (ws : List Window) :
    (run m old ws).map Outcome.published =
      ws.map (fun w => if Schedule.Resume.fits w.last then output w else []) := by
  induction ws generalizing old with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨out,next⟩ := serve_sound m old safe w
    simp [Recompile.RV64.Adaptive.Rolling.Stride.run,out,ih _ next]

theorem break_even (p : Tariff) (m n : Mode) (ws : List Window) (pollCost : Nat) :
    let a := run m none ws
    let b := run n none ws
    p.total m a + pollCost < p.total n b + pollCost ↔
      (p.overhead m a : Int) - p.overhead n b <
        ((words b : Int) - words a) * p.calls.wordCost := by
  simp only [Tariff.total, Int.sub_mul, ← Int.natCast_mul]
  omega

end AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride
