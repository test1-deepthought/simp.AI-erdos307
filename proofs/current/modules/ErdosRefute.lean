import Mathlib

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem sq30 : Squarefree 30 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hx2 : 2 ≤ x := hx.two_le
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp at hk
    · exact h
  have hxx : x * x ≤ 30 := by nlinarith
  have hx5 : x ≤ 5 := by nlinarith
  interval_cases x <;> omega

theorem pf_prime (p : ℕ) (hp : p.Prime) : p.primeFactors = {p} := by
  simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) hp

theorem pf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
  change (2 * 15 : ℕ).primeFactors = {2, 3, 5}
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), pf_prime 2 Nat.prime_two]
  change {2} ∪ (3 * 5 : ℕ).primeFactors = {2, 3, 5}
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), pf_prime 3 Nat.prime_three,
    pf_prime 5 Nat.prime_five]
  decide

theorem pf31 : (31 : ℕ).primeFactors = {31} := pf_prime 31 (by norm_num)
theorem pf15 : (15 : ℕ).primeFactors = {3, 5} := by
  change (3 * 5 : ℕ).primeFactors = {3, 5}
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), pf_prime 3 Nat.prime_three,
    pf_prime 5 Nat.prime_five]
  decide
theorem pf10 : (10 : ℕ).primeFactors = {2, 5} := by
  change (2 * 5 : ℕ).primeFactors = {2, 5}
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), pf_prime 2 Nat.prime_two,
    pf_prime 5 Nat.prime_five]
  decide
theorem pf6 : (6 : ℕ).primeFactors = {2, 3} := by
  change (2 * 3 : ℕ).primeFactors = {2, 3}
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), pf_prime 2 Nat.prime_two,
    pf_prime 3 Nat.prime_three]
  decide

theorem not_deriv_two_step_decomp :
    ¬ (∀ M : ℕ, 2 ≤ M → Squarefree M →
      (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (∑ p ∈ M.primeFactors, M / p) / q)
        = ∑ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r)) := by
  intro h
  have h30 := h 30 (by norm_num) sq30
  have hL : (∑ q ∈ (∑ p ∈ (30 : ℕ).primeFactors, 30 / p).primeFactors,
      (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) / q) = 1 := by
    rw [pf30]
    have hs : (∑ p ∈ ({2, 3, 5} : Finset ℕ), 30 / p) = 31 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    rw [hs, pf31, Finset.sum_singleton]
  have e2 : (∑ r ∈ (30 / 2 : ℕ).primeFactors, (30 / 2 : ℕ) / r) = 8 := by
    rw [show (30 / 2 : ℕ) = 15 from by norm_num, pf15, Finset.sum_insert (by decide),
      Finset.sum_singleton]
  have e3 : (∑ r ∈ (30 / 3 : ℕ).primeFactors, (30 / 3 : ℕ) / r) = 7 := by
    rw [show (30 / 3 : ℕ) = 10 from by norm_num, pf10, Finset.sum_insert (by decide),
      Finset.sum_singleton]
  have e5 : (∑ r ∈ (30 / 5 : ℕ).primeFactors, (30 / 5 : ℕ) / r) = 5 := by
    rw [show (30 / 5 : ℕ) = 6 from by norm_num, pf6, Finset.sum_insert (by decide),
      Finset.sum_singleton]
  have hR : ∑ p ∈ (30 : ℕ).primeFactors, (∑ r ∈ (30 / p).primeFactors, (30 / p) / r) = 20 := by
    rw [pf30, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      e2, e3, e5]
    norm_num
  rw [hL, hR] at h30
  exact absurd h30 (by decide)
