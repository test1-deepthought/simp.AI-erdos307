import Mathlib

-- If N = 719q + 770 is squarefree with at least 17 prime factors, all at least 3,
-- then N >= 3^17 = 129140163, hence q >= 179601.
theorem q_lower_bound_770q (q N : ℕ) (hN : N = 719 * q + 770) (hsq : Squarefree N)
    (hcard : 17 ≤ N.primeFactors.card) (hge3 : ∀ r ∈ N.primeFactors, 3 ≤ r) :
    179601 ≤ q := by
  have hprod : N.primeFactors.prod id = N := Nat.prod_primeFactors_of_squarefree hsq
  have hpow : 3 ^ N.primeFactors.card ≤ N.primeFactors.prod id :=
    Finset.pow_card_le_prod _ _ 3 hge3
  have hcard17 : (3 : ℕ) ^ 17 ≤ N := by
    rw [← hprod]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hcard) hpow
  have hval : (3 : ℕ) ^ 17 = 129140163 := by norm_num
  rw [hval] at hcard17
  omega
