import Max8VM

namespace Max8

theorem reassociate (w : Window) : balanced.eval w = reference.eval w := by
  simp only [balanced, reference, Tree.eval, Int.max_assoc]

theorem compareVM_exact (x y : Int) : compareVM x y = some (max x y) := by
  have value : AxiomVM.valueOf .int (node.eval (.cons x (.cons y .nil))) =
      some (.int (max x y)) := by
    by_cases h : x < y <;> simp [h, node, AxiomLang.Expr.eval, AxiomLang.Var.lookup, AxiomVM.valueOf]
    all_goals omega
  obtain ⟨code, hc, hr⟩ := AxiomVM.budget_runEncoded_correct node
    (.cons x (.cons y .nil)) (vals := [.int x, .int y]) (fuel := 6) (d := 3) rfl rfl value
  simp [compareVM, hc, hr]

theorem Tree.run_exact (w : Window) (t : Tree) : t.run w = some (t.eval w) := by
  induction t with
  | slot => rfl
  | join l r hl hr => simp [run, eval, hl, hr, compareVM_exact]

theorem both_exact (w : Window) :
    reference.run w = some (reference.eval w) ∧ balanced.run w = some (reference.eval w) := by
  simp only [Tree.run_exact, reassociate, and_self]

theorem sse2_exact (w : Window) : sse2.run w = some (reference.eval w) := by
  rw [Tree.run_exact]
  have swap (a b c : Int) : max a (max b c) = max b (max a c) := by
    rw [← Int.max_assoc, Int.max_comm a b, Int.max_assoc]
  simp only [sse2, reference, Tree.eval, Int.max_assoc, swap]

end Max8
