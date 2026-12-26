import Mathlib

theorem cycle_30p_small_side_coupled_congruences (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    ∀ q ∈ ({2, 3, 5, p} : Finset ℕ), q ∣ (31 * p + 30) - (30 * p) / q := by
  intro q hq
  have hp0 : 0 < p := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · refine ⟨8 * p + 15, ?_⟩
    omega
  · refine ⟨7 * p + 10, ?_⟩
    omega
  · refine ⟨5 * p + 6, ?_⟩
    omega
  · refine ⟨31, ?_⟩
    have hdiv : (30 * q) / q = 30 := by
      rw [mul_comm]
      exact Nat.mul_div_cancel_left 30 hp0
    omega
