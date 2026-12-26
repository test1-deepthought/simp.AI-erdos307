theorem odd_branch_least_prime_exists (m : ℕ) (hm : 2 ≤ m) : ∃ r ∈ m.primeFactors, ∀ q ∈ m.primeFactors, r ≤ q := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image m.primeFactors id hne
  exact ⟨r, hr, fun q hq => hmin q hq⟩

theorem odd_branch_disc_square (m q1 q2 D : ℕ) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * D) (hle : q1 ≤ q2) :
    ∃ s : ℤ, (m : ℤ) ^ 2 - (m : ℤ) - 2 * (D : ℤ) = s ^ 2 := by
  have h1 : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
  have h2 : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * (D : ℤ) := by exact_mod_cast hsplit
  refine ⟨(m : ℤ) - (q1 : ℤ), ?_⟩
  nlinarith [h1, h2]

theorem odd_branch_deriv_le_half_sq (m q1 q2 D : ℕ) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * D) (hle : q1 ≤ q2) : 2 * D + m ≤ m * m := by
  obtain ⟨s, hs⟩ := odd_branch_disc_square m q1 q2 D hMfac hsplit hle
  have hnonneg : (0 : ℤ) ≤ s ^ 2 := sq_nonneg s
  have h : (2 * (D : ℤ) + (m : ℤ)) ≤ (m : ℤ) * (m : ℤ) := by linarith
  exact_mod_cast h

theorem odd_branch_least_prime_two_adic_contradiction (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (r : ℕ) (hr : r ∈ m.primeFactors) (hmin : ∀ q ∈ m.primeFactors, r ≤ q) (hk : 9 ≤ (m.primeFactors).card) : r ^ 8 ≤ q1 ^ 2 + 2 * (∑ p ∈ m.primeFactors, m / p) := by
  have hm2 : 2 ≤ m := by
    have h1 := hq1.two_le
    have h2 := hq2.two_le
    omega
  have hfloor : r ^ (m.primeFactors.card - 1) ≤ m / r := by
    have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hcard1 : 1 ≤ m.primeFactors.card := Finset.one_le_card.mpr ⟨r, hr⟩
    have hprod : m = ∏ q ∈ m.primeFactors, q := by
      have hN : m ≠ 0 := hsqm.ne_zero
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
      apply Finset.prod_congr rfl
      intro p hp
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.factorization_eq_one_of_squarefree hsqm hpprime hpdvd]
      simp
    have hle : ∏ q ∈ m.primeFactors, r ≤ ∏ q ∈ m.primeFactors, q :=
      Finset.prod_le_prod' (fun q hq => hmin q hq)
    rw [Finset.prod_const] at hle
    have hmul : r ^ (m.primeFactors.card - 1) * r ≤ m := by
      calc r ^ (m.primeFactors.card - 1) * r
          = r ^ (m.primeFactors.card - 1 + 1) := (pow_succ _ _).symm
        _ = r ^ m.primeFactors.card := by rw [Nat.sub_add_cancel hcard1]
        _ ≤ ∏ q ∈ m.primeFactors, q := hle
        _ = m := hprod.symm
    exact (Nat.le_div_iff_mul_le hrprime.pos).mpr hmul
  have hcard8 : 8 ≤ m.primeFactors.card - 1 := by omega
  have hr1 : 1 ≤ r := by
    have := (Nat.prime_of_mem_primeFactors hr).two_le
    omega
  have hpow : r ^ 8 ≤ r ^ (m.primeFactors.card - 1) := Nat.pow_le_pow_right hr1 hcard8
  have hmle : m ≤ q1 ^ 2 + 2 * (∑ p ∈ m.primeFactors, m / p) := by
    have hq1ge : 2 ≤ q1 := hq1.two_le
    have hprod : q1 * q2 = m + 2 * (∑ p ∈ m.primeFactors, m / p) := hsplit
    have htwo : 2 * m ≤ q1 * (q1 + q2) := by nlinarith
    have hexp : q1 * (q1 + q2) = q1 ^ 2 + q1 * q2 := by ring
    rw [hexp, hprod] at htwo
    omega
  have hdiv : m / r ≤ m := Nat.div_le_self m r
  calc r ^ 8 ≤ r ^ (m.primeFactors.card - 1) := hpow
    _ ≤ m / r := hfloor
    _ ≤ m := hdiv
    _ ≤ q1 ^ 2 + 2 * (∑ p ∈ m.primeFactors, m / p) := hmle

theorem odd_branch_least_prime_squeeze_final (m q1 q2 r : ℕ) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ i ∈ m.primeFactors, m / i)) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hr : r ∈ m.primeFactors) (hmin : ∀ q ∈ m.primeFactors, r ≤ q) (hk : 9 ≤ (m.primeFactors).card) : r ^ 8 ≤ q1 ^ 2 + 2 * (∑ i ∈ m.primeFactors, m / i) ∧ 2 * (∑ i ∈ m.primeFactors, m / i) + m ≤ m * m := by
  constructor
  · exact odd_branch_least_prime_two_adic_contradiction m q1 q2 hMfac hsplit hsqm hq1 hq2 hne hodd1 hodd2 r hr hmin hk
  · by_cases hle : q1 ≤ q2
    · exact odd_branch_deriv_le_half_sq m q1 q2 (∑ i ∈ m.primeFactors, m / i) hMfac hsplit hle
    · have hle' : q2 ≤ q1 := by omega
      have hMfac' : q2 + q1 = 2 * m := by omega
      have hsplit' : q2 * q1 = m + 2 * (∑ i ∈ m.primeFactors, m / i) := by rw [Nat.mul_comm, hsplit]
      exact odd_branch_deriv_le_half_sq m q2 q1 (∑ i ∈ m.primeFactors, m / i) hMfac' hsplit' hle'

theorem odd_branch_least_prime_squeeze_combined (m q1 q2 : ℕ) (hm : 2 ≤ m) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ i ∈ m.primeFactors, m / i)) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hk : 9 ≤ (m.primeFactors).card) : ∃ r ∈ m.primeFactors, (∀ q ∈ m.primeFactors, r ≤ q) ∧ r ^ 8 ≤ q1 ^ 2 + 2 * (∑ i ∈ m.primeFactors, m / i) := by
  obtain ⟨r, hr, hmin⟩ := odd_branch_least_prime_exists m hm
  have h := odd_branch_least_prime_squeeze_final m q1 q2 r hMfac hsplit hsqm hq1 hq2 hne hodd1 hodd2 hr hmin hk
  exact ⟨r, hr, hmin, h.1⟩
