import Mathlib

-- simp.AI include begin: cycle_235p_least_prime_lt_card_mul sha256=4b849414f282fa6bbf8738e0d57adbf603b4ac5a747044e3aa8fe6eb50e5a754
-- cycle_235p_least_prime_lt_card_mul

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

theorem cycle_235p_least_prime_lt_card_mul (p N r : ℕ) (hp7 : 7 ≤ p) (hpbig : 870 < p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    29 * r < 30 * N.primeFactors.card := by
  have hN2 : 2 ≤ N := by omega
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrpos : 0 < r := hrprime.pos
  have hsum_le :
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹))
        ≤ (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by
    calc
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹))
          ≤ ∑ q ∈ N.primeFactors, ((r : ℚ)⁻¹) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
            have hqr : r ≤ q := hrmin q hq
            have hrq0 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
            have hqrq : (r : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqr
            exact inv_anti₀ hrq0 hqrq
      _ = (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by simp
  have hinv :
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹)) = (30 * (p : ℚ)) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN2 hsq, hderiv]
    push_cast
    ring
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hNq : (N : ℚ) = 31 * (p : ℚ) + 30 := by exact_mod_cast hN
  have hpbigq : (870 : ℚ) < (p : ℚ) := by exact_mod_cast hpbig
  have hratio : (29 : ℚ) / 30 < (30 * (p : ℚ)) / (N : ℚ) := by
    rw [lt_div_iff₀ hNpos]
    nlinarith
  have hcardq : (29 : ℚ) / 30 < (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by
    rw [← hinv] at hratio
    exact lt_of_lt_of_le hratio hsum_le
  by_contra hnot
  have hle_nat : 30 * N.primeFactors.card ≤ 29 * r := by omega
  have hle_q : (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) ≤ (29 : ℚ) / 30 := by
    have hcast : (30 : ℚ) * (N.primeFactors.card : ℚ) ≤ 29 * (r : ℚ) := by
      exact_mod_cast hle_nat
    have hrqpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
    have hdiv : (N.primeFactors.card : ℚ) / (r : ℚ) ≤ (29 : ℚ) / 30 := by
      rw [div_le_iff₀ hrqpos]
      nlinarith
    simpa [div_eq_mul_inv] using hdiv
  exact not_lt_of_ge hle_q hcardq
-- simp.AI include end: cycle_235p_least_prime_lt_card_mul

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

theorem cycle_235p_r_sq_lt_N (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hpbig : 870 < p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    29 * r ^ 2 < 30 * N := by
  have hcard := cycle_235p_least_prime_lt_card_mul p N r hp7 hpbig hsq hN hderiv hr hrmin
  have hcle := cycle_235p_card_le_cofactor_count p N r hp hp7 hsq hN hderiv hr hrmin
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have h30 : 30 * N.primeFactors.card ≤ 30 * (N / r) := by omega
  have h1 : 29 * r < 30 * (N / r) := lt_of_lt_of_le hcard h30
  have h2 : 29 * r * r < 30 * (N / r) * r := Nat.mul_lt_mul_of_pos_right h1 hrpos
  have hmul : r * (N / r) = N := Nat.mul_div_cancel' hrd
  have h3 : 30 * (N / r) * r = 30 * N := by
    rw [mul_assoc, mul_comm (N / r) r, hmul]
  have h4 : 29 * r * r < 30 * N := by rw [← h3]; exact h2
  rw [pow_two]
  simpa [mul_assoc] using h4
