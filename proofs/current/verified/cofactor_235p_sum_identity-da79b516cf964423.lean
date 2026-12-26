-- simp.AI include begin: cofactor_235p_pos sha256=621757a57ec37dd9aad861625d3c65ac12199c174cf7da7fe5f8df9d16662dc8
theorem cofactor_235p_pos (p N r : ℕ) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) (hr7 : 7 ≤ r) : 0 < 30 * p - N / r := by
  have hlt : N < r * (30 * p) := by
    rw [hN]
    nlinarith
  have hdiv : N / r < 30 * p := Nat.div_lt_of_lt_mul hlt
  exact Nat.sub_pos_of_lt hdiv
-- simp.AI include end: cofactor_235p_pos

theorem cofactor_235p_sum_identity (p N : ℕ) (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) (hp7 : 7 ≤ p)
    (hq7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, (30 * p - N / q)) = 30 * p * (N.primeFactors.card - 1) := by
  have hle : ∀ q ∈ N.primeFactors, N / q ≤ 30 * p := by
    intro q hq
    have hq7' : 7 ≤ q := hq7 q hq
    have hlt : N < q * (30 * p) := by
      rw [hN]
      have a1 : 61 * p ≤ 210 * p := by nlinarith
      have a2 : 210 * p ≤ q * (30 * p) := by
        have h := Nat.mul_le_mul_right (30 * p) hq7'
        rw [show 7 * (30 * p) = 210 * p by ring] at h
        exact h
      nlinarith
    exact le_of_lt (Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt))
  have hsum : (∑ q ∈ N.primeFactors, (30 * p - N / q)) + (∑ q ∈ N.primeFactors, N / q)
      = ∑ q ∈ N.primeFactors, (30 * p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    exact Nat.sub_add_cancel (hle q hq)
  rw [hderiv, Finset.sum_const, smul_eq_mul] at hsum
  have hfin : N.primeFactors.card * (30 * p) - 30 * p
      = 30 * p * (N.primeFactors.card - 1) := by
    rw [mul_comm N.primeFactors.card (30 * p), Nat.mul_sub_left_distrib, mul_one]
  omega
