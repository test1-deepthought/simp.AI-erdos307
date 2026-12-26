theorem prod_primeFactors_squarefree'' (N : ℕ) (hsq : Squarefree N) :
    N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem size_floor_aux (N : ℕ) (hsq : Squarefree N)
    (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    7 ^ N.primeFactors.card ≤ N := by
  have hprod : (∏ q ∈ N.primeFactors, q) = N := (prod_primeFactors_squarefree'' N hsq).symm
  calc 7 ^ N.primeFactors.card = ∏ q ∈ N.primeFactors, (7 : ℕ) := (Finset.prod_const 7).symm
    _ ≤ ∏ q ∈ N.primeFactors, q := Finset.prod_le_prod (fun q hq => h7 q hq)
    _ = N := hprod

theorem seven_pow_five_le_of_ge_seven_five_free (N : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hcard : 5 ≤ N.primeFactors.card) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    16807 ≤ N := by
  have hle : 7 ^ N.primeFactors.card ≤ N := size_floor_aux N hsq h7
  have hpow : (7 : ℕ) ^ 5 ≤ 7 ^ N.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  have h75 : (7 : ℕ) ^ 5 = 16807 := by norm_num
  omega
