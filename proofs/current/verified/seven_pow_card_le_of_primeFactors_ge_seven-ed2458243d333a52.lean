import Mathlib

theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem seven_pow_card_le_of_primeFactors_ge_seven (N : ℕ) (hsq : Squarefree N)
    (hge : ∀ r ∈ N.primeFactors, 7 ≤ r) : 7 ^ N.primeFactors.card ≤ N := by
  have hN : N = ∏ p ∈ N.primeFactors, p := prod_primeFactors_squarefree N hsq
  calc 7 ^ N.primeFactors.card
      = ∏ _p ∈ N.primeFactors, (7 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => hge p hp)
    _ = N := hN.symm
