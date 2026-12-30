import Mathlib

-- q1=3 specialization of odd_branch_q1_recip_identity

-- simp.AI include begin: odd_branch_q1_recip_identity sha256=d061b567efd6b5674766a793c0ae2e0a7ed5a52b8e768e02a6c3d2c1215432f1
theorem odd_branch_q1_recip_identity (m q1 q2 : ℕ) (hm : 0 < m)
    (hsum : q1 + q2 = 2 * m)
    (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    (∑ s ∈ m.primeFactors, (s : ℚ)⁻¹) =
      (q1 : ℚ) - 1 / 2 - (q1 : ℚ) ^ 2 / (2 * (m : ℚ)) := by
  have hsumQ : (q1 : ℚ) + (q2 : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hsum
  have hprodQ : (q1 : ℚ) * (q2 : ℚ)
      = (m : ℚ) + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℚ) := by exact_mod_cast hprod
  have hq1 : 0 < q1 := by
    by_contra h
    have h0 : q1 = 0 := by omega
    rw [h0, Nat.zero_mul] at hprod
    omega
  have hDcast : ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℚ)
      = (m : ℚ) * ∑ s ∈ m.primeFactors, (s : ℚ)⁻¹ := by
    rw [Nat.cast_sum]
    have hterm : ∀ s ∈ m.primeFactors, ((m / s : ℕ) : ℚ) = (m : ℚ) * (s : ℚ)⁻¹ := by
      intro s hs
      have hsP : Nat.Prime s := Nat.prime_of_mem_primeFactors hs
      have hdvd : s ∣ m := Nat.dvd_of_mem_primeFactors hs
      rw [Nat.cast_div hdvd (by exact_mod_cast hsP.ne_zero)]
      rw [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.mul_sum]
  have hquad : (q1 : ℚ) ^ 2 + 2 * ((m : ℚ) * ∑ s ∈ m.primeFactors, (s : ℚ)⁻¹)
      = 2 * (m : ℚ) * (q1 : ℚ) - (m : ℚ) := by
    have hq2 : (q2 : ℚ) = 2 * (m : ℚ) - (q1 : ℚ) := by linarith
    have h1' : (q1 : ℚ) * (2 * (m : ℚ) - (q1 : ℚ))
        = (m : ℚ) + 2 * (m : ℚ) * ∑ s ∈ m.primeFactors, (s : ℚ)⁻¹ := by
      rw [← hq2, hprodQ, hDcast]
      ring
    nlinarith [h1']
  have h2m : (2 : ℚ) * (m : ℚ) ≠ 0 := by
    rw [mul_ne_zero_iff]
    exact ⟨by norm_num, by exact_mod_cast hm.ne'⟩
  have hS : (∑ s ∈ m.primeFactors, (s : ℚ)⁻¹)
      = (2 * (m : ℚ) * (q1 : ℚ) - (m : ℚ) - (q1 : ℚ) ^ 2) / (2 * (m : ℚ)) := by
    rw [eq_div_iff h2m]
    linear_combination hquad
  rw [hS]
  field_simp
-- simp.AI include end: odd_branch_q1_recip_identity

theorem odd_branch_q1_eq_three_recip (m q1 q2 : ℕ) (hm : 0 < m)
    (hsum : q1 + q2 = 2 * m)
    (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s))
    (hq1 : q1 = 3) :
    (∑ s ∈ m.primeFactors, (s : ℚ)⁻¹) = 5 / 2 - 9 / (2 * (m : ℚ)) := by
  subst hq1
  have h := odd_branch_q1_recip_identity m 3 q2 hm hsum hprod
  rw [h]
  norm_num
