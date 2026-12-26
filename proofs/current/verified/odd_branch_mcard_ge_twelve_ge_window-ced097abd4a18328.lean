import Mathlib

-- simp.AI include begin: odd_branch_m_size_floor_twelve sha256=18600bc73c5b81442cf4fbec08b3229ca01d7fc5061a740e61caf26ead63cf06
/-! ## Size floor for the odd half at the strengthened cardinality floor

`odd_branch_card_ge_twelve` gives `12 ≤ omega(m)` on the odd half `m` of the odd
two-element branch; every prime factor of `m` is odd, hence at least `3`. Squarefreeness
converts the factor count into the product bound `3^12 ≤ m`. -/

theorem odd_branch_m_size_floor_twelve (m : ℕ) (hsqm : Squarefree m)
    (hcard : 12 ≤ m.primeFactors.card)
    (hge : ∀ p ∈ m.primeFactors, 3 ≤ p) : 3 ^ 12 ≤ m := by
  have hprod : ∏ p ∈ m.primeFactors, (3 : ℕ) ≤ ∏ p ∈ m.primeFactors, p := by
    apply Finset.prod_le_prod
    intro p hp
    exact hge p hp
  have hval : ∏ p ∈ m.primeFactors, (3 : ℕ) = 3 ^ m.primeFactors.card := by
    simp
  have hpow : (3 : ℕ) ^ 12 ≤ 3 ^ m.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  have hN : m = ∏ p ∈ m.primeFactors, p := by
    have hne : m ≠ 0 := hsqm.ne_zero
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hne]
    apply Finset.prod_congr rfl
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hsqm hpprime hpdvd]
    simp
  have hfinal : 3 ^ 12 ≤ ∏ p ∈ m.primeFactors, p := by
    calc (3 : ℕ) ^ 12 ≤ 3 ^ m.primeFactors.card := hpow
      _ = ∏ p ∈ m.primeFactors, (3 : ℕ) := hval.symm
      _ ≤ ∏ p ∈ m.primeFactors, p := hprod
  rw [hN]
  exact hfinal
-- simp.AI include end: odd_branch_m_size_floor_twelve

-- simp.AI include begin: two_element_side_square_window sha256=c268e206bebefeba5713bfdd9da9aedcc33706dca43a65fa3742d81d6540c9bc
theorem two_element_side_square_window (q1 q2 m : ℕ) (hsum : q1 + q2 = 2 * m) (hne : q1 ≠ q2) : q1 * q2 < m ^ 2 := by
  have hq : (q1 : ℤ) - (q2 : ℤ) ≠ 0 := by
    intro h
    apply hne
    have h' : (q1 : ℤ) = (q2 : ℤ) := by omega
    exact_mod_cast h'
  have hsqpos : 0 < ((q1 : ℤ) - (q2 : ℤ)) ^ 2 := by
    exact sq_pos_of_ne_zero hq
  have hsumz : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hsum
  have hltz : (q1 : ℤ) * (q2 : ℤ) < (m : ℤ) ^ 2 := by nlinarith
  exact_mod_cast hltz
-- simp.AI include end: two_element_side_square_window
theorem odd_branch_mcard_ge_twelve_ge_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hk : 12 ≤ m.primeFactors.card) : (3 ^ 12 : ℕ) ≤ m ∧ q1 * q2 < m ^ 2 := by
  constructor
  · have hoddprod : Odd (q1 * q2) := hodd1.mul hodd2
    have hm_odd : Odd m := by
      have h1 : (q1 * q2) % 2 = 1 := Nat.odd_iff.mp hoddprod
      have h2 : (m + 2 * (∑ r ∈ m.primeFactors, m / r)) % 2 = 1 := by
        rwa [← hsplit]
      have h3 : (m + 2 * (∑ r ∈ m.primeFactors, m / r)) % 2 = m % 2 := by
        have hzero : (2 * (∑ r ∈ m.primeFactors, m / r)) % 2 = 0 := by
          rw [Nat.mul_mod_right]
        omega
      exact Nat.odd_iff.mpr (by omega)
    have hge : ∀ p ∈ m.primeFactors, 3 ≤ p := by
      intro p hp
      have hp2 : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpge2 : 2 ≤ p := hp2.two_le
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hpne : p ≠ 2 := by
        intro hpeq
        subst p
        have hm0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
        have hm1 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
        omega
      omega
    exact odd_branch_m_size_floor_twelve m hsq hk hge
  · exact two_element_side_square_window q1 q2 m hMfac hne
