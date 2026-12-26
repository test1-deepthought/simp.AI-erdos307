import Mathlib

/-! ## Refutation of the 17-odd-prime reciprocal lower bound

The claim that every set of at least 17 distinct odd primes has reciprocal sum at
least `6/5` is false: the 17 primes `101, 103, ..., 181` have reciprocal sum at most
`17 * (1/101) < 6/5`. Only the *extremal* envelope (the first 17 odd primes) exceeds
`6/5`; a lower bound valid for all 17-element odd prime sets is impossible. -/

set_option maxRecDepth 50000 in
theorem not_odd_prime_recip_sum_seventeen_ge :
    ¬ (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, p ≠ 2) → 17 ≤ P.card →
      (6 : ℚ) / 5 ≤ ∑ p ∈ P, (p : ℚ)⁻¹) := by
  intro h
  set P : Finset ℕ :=
    {101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} with hPdef
  have hcard : P.card = 17 := by decide
  have hprime : ∀ p ∈ P, Nat.Prime p := by decide
  have hodd : ∀ p ∈ P, p ≠ 2 := by decide
  have hbig : ∀ p ∈ P, 101 ≤ p := by
    intro p hp
    simp only [hPdef, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have hq := h P hprime hodd (by omega)
  have hbound : ∀ p ∈ P, (p : ℚ)⁻¹ ≤ (101 : ℚ)⁻¹ := by
    intro p hp
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hbig p hp)
  have hsum : ∑ p ∈ P, (p : ℚ)⁻¹ ≤ (17 : ℚ) * (101 : ℚ)⁻¹ := by
    calc ∑ p ∈ P, (p : ℚ)⁻¹ ≤ ∑ _p ∈ P, ((101 : ℚ)⁻¹) := Finset.sum_le_sum hbound
      _ = (P.card : ℚ) * (101 : ℚ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 17 * (101 : ℚ)⁻¹ := by rw [hcard]; norm_num
  have hlt : (17 : ℚ) * (101 : ℚ)⁻¹ < (6 : ℚ) / 5 := by norm_num
  linarith
