import Mathlib

-- simp.AI include begin: cycle_235p_card_bound_all sha256=a2d21a80fb602641772815882ca57e0e6dbbe6b6ea9900017e4dadefa242100b
theorem cycle_235p_card_bound_all (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    N.primeFactors.card * (30 * p - N / r) ≤ 30 * p * (N.primeFactors.card - 1) := by
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hle : ∀ q ∈ N.primeFactors, 30 * p - N / r ≤ 30 * p - N / q := by
    intro q hq
    have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have hqr : N / q ≤ N / r := Nat.div_le_div_left (hrmin q hq) hrpos
    have hN2 : N / 2 ≤ 30 * p := by
      have hlt : N < (30 * p + 1) * 2 := by omega
      have h1 : N / 2 < 30 * p + 1 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
      omega
    have hqN : N / q ≤ 30 * p := by
      have : N / q ≤ N / 2 := Nat.div_le_div_left (by omega : 2 ≤ q) (by norm_num)
      omega
    omega
  have h1 : N.primeFactors.card * (30 * p - N / r)
      = ∑ q ∈ N.primeFactors, (30 * p - N / r) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [h1]
  have hsum : ∑ q ∈ N.primeFactors, (30 * p - N / q) = 30 * p * (N.primeFactors.card - 1) := by
    have hcard : 1 ≤ N.primeFactors.card := Finset.one_le_card.mpr ⟨r, hr⟩
    have hle2 : ∀ q ∈ N.primeFactors, N / q ≤ 30 * p := by
      intro q hq
      have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
      have hN2 : N / 2 ≤ 30 * p := by
        have hlt : N < (30 * p + 1) * 2 := by omega
        have h1 : N / 2 < 30 * p + 1 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
        omega
      have : N / q ≤ N / 2 := Nat.div_le_div_left (by omega : 2 ≤ q) (by norm_num)
      omega
    have hsub : ∑ q ∈ N.primeFactors, (30 * p - N / q)
        = ∑ q ∈ N.primeFactors, (30 * p) - ∑ q ∈ N.primeFactors, N / q := by
      rw [Finset.sum_tsub_distrib]
      intro q hq
      exact hle2 q hq
    rw [hsub, hderiv]
    rw [Finset.sum_const, smul_eq_mul]
    have hc : (N.primeFactors.card : ℕ) * (30 * p) = 30 * p * N.primeFactors.card := by ring
    rw [hc, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [← hsum]
  exact Finset.sum_le_sum hle
-- simp.AI include end: cycle_235p_card_bound_all

theorem cycle_235p_least_prime_bound_card (p N r : ℕ) (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    30 * p * r ≤ N * N.primeFactors.card := by
  have hcb := cycle_235p_card_bound_all p N r hp hp7 hsq hN hderiv hr hrmin
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hprime : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hr2 : 2 ≤ r := hprime.two_le
  have hNr_eq : r * (N / r) = N := Nat.mul_div_cancel' hrd
  have hNr_le : N / r ≤ 30 * p := by
    have h1 : 31 * p + 30 ≤ r * (30 * p) := by
      have := Nat.mul_le_mul_right (30 * p) hr2
      nlinarith [hp7, this]
    have h2 : N ≤ r * (30 * p) := by omega
    exact Nat.div_le_of_le_mul h2
  have hK1 : 1 ≤ N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hcast : ((N.primeFactors.card * (30 * p - N / r) : ℕ) : ℤ)
      ≤ ((30 * p * (N.primeFactors.card - 1) : ℕ) : ℤ) := by exact_mod_cast hcb
  push_cast at hcast
  rw [Nat.cast_sub hNr_le, Nat.cast_sub hK1] at hcast
  push_cast at hcast
  have key : (30 * p : ℤ) ≤ (N.primeFactors.card : ℤ) * (N / r : ℤ) := by
    nlinarith [hcast]
  have hrZ : (0 : ℤ) < (r : ℤ) := by positivity
  have hNrZ : (r : ℤ) * (N / r : ℤ) = (N : ℤ) := by
    exact_mod_cast hNr_eq
  have hfinal : ((30 * p * r : ℕ) : ℤ) ≤ ((N * N.primeFactors.card : ℕ) : ℤ) := by
    push_cast
    nlinarith [key, hrZ, hNrZ]
  exact_mod_cast hfinal
