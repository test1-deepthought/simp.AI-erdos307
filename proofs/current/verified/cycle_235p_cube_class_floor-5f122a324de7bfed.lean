import Mathlib

-- cube class floor

-- simp.AI include begin: cycle_235p_least_prime_power_floor sha256=c3d1e4d2658bc307f6fc425fc8289ed259981882b7058da779dc38884fc0030e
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
-- simp.AI include end: cycle_235p_least_prime_power_floor

-- simp.AI include begin: cube_upper_235p_two_le sha256=3e739fc322ae74aab856ff21e80e5a1d7b29b9f6ed6c21455fb12eaa260bd82e
theorem cube_upper_235p_two_le (p N r : ℕ) (hp : Nat.Prime p) (hN : N = 31 * p + 30)
    (hr2 : 2 ≤ r) : N / r / r / r < 30 * p + r ^ 3 := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : N / r ≤ N / 2 := Nat.div_le_div_left hr2 (by norm_num)
  have h2 : N / 2 ≤ 30 * p := by rw [hN]; omega
  have h3 : N / r / r / r ≤ N / r := by
    have ha : N / r / r ≤ N / r := Nat.div_le_self _ _
    have hb : N / r / r / r ≤ N / r / r := Nat.div_le_self _ _
    omega
  have h4 : N / r / r / r ≤ 30 * p := le_trans h3 (le_trans h1 h2)
  exact lt_of_le_of_lt h4 (lt_add_of_pos_right (30 * p) (by positivity))
-- simp.AI include end: cube_upper_235p_two_le
theorem cycle_235p_cube_class_floor (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hNM : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hcard : 16 ≤ N.primeFactors.card) :
    (30 * p) % (r ^ 3) ≤ N / r / r / r ∧ N / r / r / r < 30 * p + r ^ 3 := by
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have e1 : r ^ 15 ≤ N / r :=
    cycle_235p_least_prime_power_floor p N r hp hp7 hN hsqN hr hrmin hNM hcard
  have e2 : r ^ 14 ≤ N / r / r := by
    rw [Nat.le_div_iff_mul_le hrpos]
    rw [← pow_succ]
    exact e1
  have e3 : r ^ 13 ≤ N / r / r / r := by
    rw [Nat.le_div_iff_mul_le hrpos]
    rw [← pow_succ]
    exact e2
  have hmod : (30 * p) % (r ^ 3) < r ^ 3 := Nat.mod_lt _ (by positivity)
  have hle : r ^ 3 ≤ r ^ 13 := Nat.pow_le_pow_right hrpos (by norm_num)
  refine ⟨le_trans (le_of_lt hmod) (le_trans hle e3), ?_⟩
  exact cube_upper_235p_two_le p N r hp hN (by have := (Nat.prime_of_mem_primeFactors hr).two_le; omega)
