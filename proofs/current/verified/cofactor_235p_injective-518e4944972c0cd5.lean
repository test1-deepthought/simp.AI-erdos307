
theorem cofactor_235p_injective (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    ∀ q ∈ N.primeFactors, ∀ s ∈ N.primeFactors,
      (30 * p - N / q) = (30 * p - N / s) → q = s := by
  intro q hq s hs heq
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hsP : Nat.Prime s := Nat.prime_of_mem_primeFactors hs
  have hq2 : 2 ≤ q := hqP.two_le
  have hs2 : 2 ≤ s := hsP.two_le
  have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hsD : s ∣ N := Nat.dvd_of_mem_primeFactors hs
  have hnpos : 0 < N := by omega
  have hltq : N < (30 * p) * q := by nlinarith
  have hlts : N < (30 * p) * s := by nlinarith
  have hbq : N / q < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) q] at hltq)
  have hbs : N / s < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) s] at hlts)
  have h1 : N / q = N / s := by omega
  have h2 : q * (N / q) = N := Nat.mul_div_cancel' hqD
  have h3 : s * (N / s) = N := Nat.mul_div_cancel' hsD
  have h4 : q * (N / s) = s * (N / s) := by
    calc q * (N / s) = q * (N / q) := by rw [h1]
      _ = N := h2
      _ = s * (N / s) := h3.symm
  have hm : 0 < N / s := Nat.div_pos (Nat.le_of_dvd hnpos hsD) (by omega)
  exact Nat.mul_right_cancel (n := q) (k := s) hm h4
