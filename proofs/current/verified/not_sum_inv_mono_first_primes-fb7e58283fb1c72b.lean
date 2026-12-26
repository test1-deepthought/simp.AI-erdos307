theorem not_sum_inv_mono_first_primes :
    ¬ (∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      ∑ i ∈ Finset.range s.card, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ ≤ ∑ p ∈ s, (p : ℚ)⁻¹) := by
  intro h
  have h3 : ∀ p ∈ ({3} : Finset ℕ), Nat.Prime p := by decide
  have hval := h {3} h3
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide : Nat.Prime 2)
  simp only [Finset.card_singleton, Finset.range_one, Finset.sum_singleton] at hval
  rw [h0] at hval
  norm_num at hval
