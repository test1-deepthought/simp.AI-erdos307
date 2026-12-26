import Mathlib

theorem cofactor_235p_sum_identity_clean (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    ∑ q ∈ N.primeFactors, (30 * p - N / q) = 30 * p * (N.primeFactors.card - 1) := by
  have hle2 : ∀ q ∈ N.primeFactors, N / q ≤ 30 * p := by
    intro q hq
    have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have hN2 : N / 2 ≤ 30 * p := by
      have hlt : N < (30 * p + 1) * 2 := by omega
      have h1 : N / 2 < 30 * p + 1 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
      omega
    have : N / q ≤ N / 2 := Nat.div_le_div_left (by omega : 2 ≤ q) (by norm_num)
    omega
  have hsub : ∑ q ∈ N.primeFactors, (30 * p - N / q)
      = ∑ q ∈ N.primeFactors, (30 * p) - ∑ q ∈ N.primeFactors, N / q := by
    rw [Finset.sum_tsub_distrib]
    intro q hq
    exact hle2 q hq
  rw [hsub, hderiv, Finset.sum_const, smul_eq_mul]
  have hc : (N.primeFactors.card : ℕ) * (30 * p) = 30 * p * N.primeFactors.card := by ring
  rw [hc, Nat.mul_sub_left_distrib, Nat.mul_one]
