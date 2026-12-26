theorem cycle_235p_least_prime_power_floor (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hNM : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hcard : 16 ≤ N.primeFactors.card) : r ^ 15 ≤ N / r := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hprod : N = r * ∏ q ∈ N.primeFactors.erase r, q := by
    have h1 := Finset.mul_prod_erase N.primeFactors (id : ℕ → ℕ) hr
    simp only [id_eq] at h1
    have h2 : (∏ x ∈ N.primeFactors, x) = N := by
      simpa using Nat.prod_primeFactors_of_squarefree hsqN
    rw [h2] at h1
    exact h1.symm
  have hNr : N / r = ∏ q ∈ N.primeFactors.erase r, q := by
    have hrpos : 0 < r := hrprime.pos
    conv_lhs => rw [hprod]
    rw [Nat.mul_div_cancel_left _ hrpos]
  have hcard15 : 15 ≤ (N.primeFactors.erase r).card := by
    rw [Finset.card_erase_of_mem hr]
    omega
  calc
    r ^ 15 ≤ r ^ (N.primeFactors.erase r).card := by
      exact Nat.pow_le_pow_right hrprime.pos hcard15
    _ = ∏ q ∈ N.primeFactors.erase r, r := by
      rw [Finset.prod_const]
    _ ≤ ∏ q ∈ N.primeFactors.erase r, q := by
      apply Finset.prod_le_prod
      intro q hq
      exact hrmin q (Finset.mem_of_mem_erase hq)
    _ = N / r := hNr.symm

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree
