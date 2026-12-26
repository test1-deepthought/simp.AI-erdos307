theorem prod_primeFactors_squarefree' (N : ℕ) (hsq : Squarefree N) :
    N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem size_floor_from_seven_free_card (N : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hcard : 5 ≤ N.primeFactors.card) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    7 ^ N.primeFactors.card ≤ N := by
  have hprod : (∏ q ∈ N.primeFactors, q) = N := (prod_primeFactors_squarefree' N hsq).symm
  calc 7 ^ N.primeFactors.card = ∏ q ∈ N.primeFactors, (7 : ℕ) := (Finset.prod_const 7).symm
    _ ≤ ∏ q ∈ N.primeFactors, q := Finset.prod_le_prod (fun q hq => h7 q hq)
    _ = N := hprod
