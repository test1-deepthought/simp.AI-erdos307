import Mathlib

-- simp.AI include begin: cycle_235p_least_prime_bound_card sha256=1133a18aa217cbe0a4779fb427feda75d052b55f9bc72ea31958b4075cd12bca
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
-- simp.AI include end: cycle_235p_least_prime_bound_card

-- simp.AI include begin: cycle_235p_card_le_cofactor_count sha256=49104bec123bdcd652b0de25cc43cc3d9a3a5b63de8870d01ff73eb57d10e791
-- simp.AI include begin: cofactor_235p_injective sha256=518e4944972c0cd5cc0ee104ba2a314d6fbf82dd6aa7c74d467ab85551f979d2
theorem cofactor_235p_injective (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    ∀ q ∈ N.primeFactors, ∀ s ∈ N.primeFactors,
      (30 * p - N / q) = (30 * p - N / s) → q = s := by
  intro q hq s hs heq
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hsP : Nat.Prime s := Nat.prime_of_mem_primeFactors hs
  have hq2 : 2 ≤ q := hqP.two_le
  have hs2 : 2 ≤ s := hsP.two_le
  have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hsD : s ∣ N := Nat.dvd_of_mem_primeFactors hs
  have hnpos : 0 < N := by omega
  have hltq : N < (30 * p) * q := by nlinarith
  have hlts : N < (30 * p) * s := by nlinarith
  have hbq : N / q < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) q] at hltq)
  have hbs : N / s < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) s] at hlts)
  have h1 : N / q = N / s := by omega
  have h2 : q * (N / q) = N := Nat.mul_div_cancel' hqD
  have h3 : s * (N / s) = N := Nat.mul_div_cancel' hsD
  have h4 : q * (N / s) = s * (N / s) := by
    calc q * (N / s) = q * (N / q) := by rw [h1]
      _ = N := h2
      _ = s * (N / s) := h3.symm
  have hm : 0 < N / s := Nat.div_pos (Nat.le_of_dvd hnpos hsD) (by omega)
  exact Nat.mul_right_cancel (n := q) (k := s) hm h4
-- simp.AI include end: cofactor_235p_injective

theorem cycle_235p_card_le_cofactor_count (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    N.primeFactors.card ≤ N / r := by
  have hrpos : 0 < r := (Nat.mem_primeFactors.mp hr).1.pos
  have hNr_le : N / r ≤ 30 * p := by
    have hr2 : 2 ≤ r := (Nat.mem_primeFactors.mp hr).1.two_le
    have hp2 : 2 ≤ p := hp.two_le
    have hNle2 : N ≤ 2 * (30 * p) := by
      rw [hN]
      omega
    have hNle : N ≤ r * (30 * p) :=
      le_trans hNle2 (Nat.mul_le_mul_right (30 * p) hr2)
    exact Nat.div_le_of_le_mul hNle

  have hmap : Set.MapsTo (fun q : ℕ => 30 * p - N / q)
      (↑N.primeFactors : Set ℕ)
      (↑(Finset.Ico (30 * p - N / r) (30 * p)) : Set ℕ) := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hq ⊢
    have hqr : r ≤ q := hrmin q hq
    have hdivle : N / q ≤ N / r := Nat.div_le_div_left hqr hrpos
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hqpos : 0 < q := hqprime.pos
    have hNpos : 0 < N := by
      rw [hN]
      omega
    have hqleN : q ≤ N := Nat.le_of_dvd hNpos (Nat.dvd_of_mem_primeFactors hq)
    have hdivpos : 0 < N / q := Nat.div_pos hqleN hqpos
    have hNq_le : N / q ≤ 30 * p := le_trans hdivle hNr_le
    constructor
    · exact Nat.sub_le_sub_left hdivle (30 * p)
    · exact Nat.sub_lt_self hdivpos hNq_le

  have hinj : Set.InjOn (fun q : ℕ => 30 * p - N / q)
      (↑N.primeFactors : Set ℕ) := by
    intro q hq s hs hEq
    exact cofactor_235p_injective p N hp hp7 hsq hN hderiv q hq s hs hEq

  have hcard :=
    Finset.card_le_card_of_injOn (fun q : ℕ => 30 * p - N / q) hmap hinj
  rw [Nat.card_Ico] at hcard
  rw [Nat.sub_sub_self hNr_le] at hcard
  exact hcard
-- simp.AI include end: cycle_235p_card_le_cofactor_count

theorem cycle_235p_r_sq_le_sq_N (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) : 30 * p * r ^ 2 ≤ N ^ 2 := by
  have h1 : 30 * p * r ≤ N * N.primeFactors.card :=
    cycle_235p_least_prime_bound_card p N r hp hp7 hsq hN hderiv hr hrmin
  have h2 : N.primeFactors.card ≤ N / r :=
    cycle_235p_card_le_cofactor_count p N r hp hp7 hsq hN hderiv hr hrmin
  have hcr : N.primeFactors.card * r ≤ N := by
    calc N.primeFactors.card * r ≤ (N / r) * r := Nat.mul_le_mul_right r h2
      _ ≤ N := Nat.div_mul_le_self N r
  have hmul : 30 * p * r * r ≤ N * N.primeFactors.card * r := by
    have := Nat.mul_le_mul_right r h1
    nlinarith
  have hle : N * N.primeFactors.card * r ≤ N * N := by
    calc N * N.primeFactors.card * r = N * (N.primeFactors.card * r) := by ring
      _ ≤ N * N := Nat.mul_le_mul_left N hcr
  have : 30 * p * r * r ≤ N * N := le_trans hmul hle
  nlinarith [this]
