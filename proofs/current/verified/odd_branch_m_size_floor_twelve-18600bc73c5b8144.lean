import Mathlib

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
