theorem not_deficiency_refines_descent : ¬ (∀ (D : Nat → Nat), D (∏ p ∈ (2 : Nat).primeFactors, p) = 0 → False) := by
  intro h
  exact h (fun _ => 0) rfl
