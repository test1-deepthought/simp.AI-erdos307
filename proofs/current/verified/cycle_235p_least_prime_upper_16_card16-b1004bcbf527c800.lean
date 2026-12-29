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

-- simp.AI include begin: cycle_235p_p_floor_verified sha256=322e9abccfa57987fc1a8ea1dd7542067ef57fd219225fc10d63a033c6085fed
-- simp.AI include begin: cycle_235p_seven_pow_sixteen_le sha256=34eceadd43b7fb3fc6c4ede3842504e134828a2d8ee17dbd05ad2bc6eeb9600f
-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem primeFactors_235p_ge_seven (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors) : 7 ≤ r := by
  have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  rw [hN] at hrd
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hn2 : ¬ (2 : ℕ) ∣ 31 * p + 30 := by
    intro h
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨c, hc⟩ := h
    omega
  have hn3 : ¬ (3 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h3p : (3 : ℕ) ∣ p := by omega
    have hpe : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
    omega
  have hn5 : ¬ (5 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h5p : (5 : ℕ) ∣ p := by omega
    have hpe : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5p).symm
    omega
  have h2 : r ≠ 2 := fun h => hn2 (by rw [h] at hrd; exact hrd)
  have h3 : r ≠ 3 := fun h => hn3 (by rw [h] at hrd; exact hrd)
  have h5 : r ≠ 5 := fun h => hn5 (by rw [h] at hrd; exact hrd)
  have h4 : r ≠ 4 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have h6 : r ≠ 6 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have hle : 2 ≤ r := hrp.two_le
  omega
-- simp.AI include end: primeFactors_235p_ge_seven

theorem cycle_235p_seven_pow_sixteen_le (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) :
    7 ^ 16 ≤ N := by
  have hprod : ∏ q ∈ N.primeFactors, q = N := Nat.prod_primeFactors_of_squarefree hsq
  have hge : ∀ q ∈ N.primeFactors, 7 ≤ q := fun q hq =>
    primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have h1 : (7 : ℕ) ^ N.primeFactors.card ≤ ∏ q ∈ N.primeFactors, q := by
    have hstep : ∏ q ∈ N.primeFactors, (7 : ℕ) ≤ ∏ q ∈ N.primeFactors, q :=
      Finset.prod_le_prod' (fun q hq => hge q hq)
    simpa [Finset.prod_const] using hstep
  calc (7 : ℕ) ^ 16 ≤ (7 : ℕ) ^ N.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) hcard
    _ ≤ ∏ q ∈ N.primeFactors, q := h1
    _ = N := hprod
-- simp.AI include end: cycle_235p_seven_pow_sixteen_le

theorem cycle_235p_p_floor_verified (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) :
    1072030018374 ≤ p := by
  have h := cycle_235p_seven_pow_sixteen_le p N hp hp7 hsq hN hcard
  have h2 : (7 : ℕ) ^ 16 = 33232930569601 := by norm_num
  omega
-- simp.AI include end: cycle_235p_p_floor_verified
theorem cycle_235p_least_prime_upper_16_card16 (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hcard : N.primeFactors.card = 16) (hpfloor : 1072030018374 ≤ p) : r ≤ 16 := by
  have hbound := cycle_235p_card_bound_all p N r hp hp7 hsq hN hderiv hr hrmin
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrprime.two_le
  have hmle : N / r ≤ 30 * p := by
    have hqr : N / r ≤ N / 2 := Nat.div_le_div_left hr2 (by norm_num)
    have hN2 : N / 2 ≤ 30 * p := by
      have hlt : N < (30 * p + 1) * 2 := by
        rw [hN]
        omega
      have h1 : N / 2 < 30 * p + 1 :=
        (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
      omega
    omega
  have hb : 16 * (30 * p - N / r) ≤ 30 * p * 15 := by
    simpa [hcard] using hbound
  have h30 : 30 * p ≤ 16 * (N / r) := by
    omega
  have hrdiv : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hmul : r * (N / r) = N := Nat.mul_div_cancel' hrdiv
  have h30r : 30 * p * r ≤ 16 * N := by
    calc
      30 * p * r ≤ (16 * (N / r)) * r := Nat.mul_le_mul_right r h30
      _ = 16 * (r * (N / r)) := by ring
      _ = 16 * N := by rw [hmul]
  have hNconst : 16 * N = 496 * p + 480 := by
    rw [hN]
    ring
  have hineq : 30 * p * r ≤ 496 * p + 480 := by
    simpa [hNconst] using h30r
  by_contra hnot
  have hr17 : 17 ≤ r := by omega
  have h510 : 510 * p ≤ 30 * p * r := by
    calc
      510 * p = 30 * p * 17 := by ring
      _ ≤ 30 * p * r := Nat.mul_le_mul_left (30 * p) hr17
  have hp34 : p ≤ 34 := by
    omega
  have hpbig := cycle_235p_p_floor_verified p N hp hp7 hsq hN (by omega : 16 ≤ N.primeFactors.card)
  omega
