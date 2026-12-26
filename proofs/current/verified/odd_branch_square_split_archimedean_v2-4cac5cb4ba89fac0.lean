theorem odd_branch_excess5 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := by
  have hq13 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq23 : 3 ≤ q2 := by
    have h2 := hq2.two_le
    have hne2 : q2 ≠ 2 := by
      intro h
      rw [h] at hodd2
      obtain ⟨k, hk⟩ := hodd2
      omega
    omega
  have hmain : 6 * m ≤ q1 * q2 + 9 := by
    have hZ : (6 * (m : ℤ)) ≤ (q1 : ℤ) * (q2 : ℤ) + 9 := by
      have h1 : (3 : ℤ) ≤ (q1 : ℤ) := by exact_mod_cast hq13
      have h2 : (3 : ℤ) ≤ (q2 : ℤ) := by exact_mod_cast hq23
      have hsum : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
      have hfac : (0 : ℤ) ≤ ((q1 : ℤ) - 3) * ((q2 : ℤ) - 3) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hfac, hsum]
    exact_mod_cast hZ
  omega

theorem odd_branch_size_floor (m : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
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

theorem odd_branch_square_split_archimedean_v2 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hodd : Odd m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hk : 12 ≤ m.primeFactors.card) : (3 ^ 12 : ℕ) ≤ m ∧ 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := by
  exact ⟨odd_branch_size_floor m hm hsqm hodd hk,
    odd_branch_excess5 m q1 q2 hm hq1 hq2 hodd1 hodd2 hne hMfac hsplit⟩
