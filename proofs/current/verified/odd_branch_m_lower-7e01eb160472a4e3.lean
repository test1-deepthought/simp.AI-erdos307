import Mathlib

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
theorem odd_branch_m_lower (m : ℕ) (hodd : Odd m) (hsq : Squarefree m)
    (hk : 9 ≤ m.primeFactors.card) : 3 ^ 9 ≤ m := by
  have hprod : m = ∏ p ∈ m.primeFactors, p := prod_primeFactors_squarefree m hsq
  have h3 : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro hp2
      have h2dvd : 2 ∣ m := by rw [← hp2]; exact hpdvd
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := even_iff_two_dvd.mpr h2dvd
      omega
    have htwo : 2 ≤ p := hp'.two_le
    omega
  have hpow : 3 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod m.primeFactors (fun p => p) 3 h3
  have h9 : 3 ^ 9 ≤ 3 ^ m.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hk
  omega
