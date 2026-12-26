theorem odd_branch_m_size_floor_twelve_new (m : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hodd : Odd m) (hk : 12 ≤ m.primeFactors.card) : 3 ^ 12 ≤ m := by
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsqm
  have h3 : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      rintro rfl
      have h0 : m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
      have h1 : m % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have h2 := hp'.two_le
    omega
  have hle : ∏ p ∈ m.primeFactors, 3 ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.prod_le_prod' (fun i hi => h3 i hi)
  rw [Finset.prod_const, hprod] at hle
  have hpow : 3 ^ 12 ≤ 3 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hk
  omega
