theorem recipsum_le_card (S : Finset ℕ) (h2 : ∀ q ∈ S, 2 ≤ q) :
    ∑ q ∈ S, (q : ℚ)⁻¹ ≤ (S.card : ℚ) := by
  have h1 : ∀ q ∈ S, (q : ℚ)⁻¹ ≤ 1 := by
    intro q hq
    have hqpos : (0 : ℚ) < (q : ℚ) := by
      have hq2 : 2 ≤ q := h2 q hq
      exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by
      have hq2 : 2 ≤ q := h2 q hq
      exact_mod_cast (by omega : 1 ≤ q)
    have hmul := mul_le_mul_of_nonneg_right hq1 (inv_nonneg.mpr hqpos.le)
    rw [one_mul, mul_inv_cancel₀ hqpos.ne'] at hmul
    exact hmul
  calc ∑ q ∈ S, (q : ℚ)⁻¹ ≤ ∑ q ∈ S, (1 : ℚ) := Finset.sum_le_sum (fun q hq => h1 q hq)
    _ = (S.card : ℚ) := by simp

theorem two_k_add_one_sq_lt_two_pow (k : ℕ) (hk : 12 ≤ k) : (2 * k + 1) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (2 * (k + 1) + 1) ^ 2 < 2 * (2 * k + 1) ^ 2 := by
      have hk12 : 12 ≤ k := hk
      nlinarith
    have hmul : 2 * (2 * k + 1) ^ 2 < 2 * 2 ^ k := by
      have hsq : (2 * k + 1) ^ 2 < 2 ^ k := ih
      nlinarith
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by
      rw [pow_succ]
      ring
    exact lt_of_lt_of_eq (lt_trans hstep hmul) hpow

theorem odd_branch_q1_sq_lt_m_core (m q1 : ℕ) (hsqm : Squarefree m)
    (hcard : 12 ≤ m.primeFactors.card)
    (hbound : (q1 : ℚ) < 1 + 2 * (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹)) :
    q1 ^ 2 < m := by
  have hu : (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) ≤ (m.primeFactors.card : ℚ) :=
    recipsum_le_card m.primeFactors (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
  have harith : (2 * m.primeFactors.card + 1) ^ 2 < 2 ^ m.primeFactors.card :=
    two_k_add_one_sq_lt_two_pow m.primeFactors.card hcard
  have hbig : 2 ^ m.primeFactors.card ≤ m := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsqm
    have hle : (∏ p ∈ m.primeFactors, (2 : ℕ)) ≤ ∏ p ∈ m.primeFactors, p := by
      apply Finset.prod_le_prod
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    calc 2 ^ m.primeFactors.card = ∏ p ∈ m.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p := hle
      _ = m := hprod
  have hlt : q1 < 2 * m.primeFactors.card + 1 := by
    have hcast : (q1 : ℚ) < ((2 * m.primeFactors.card + 1 : ℕ) : ℚ) := by
      push_cast
      nlinarith [hbound, hu]
    exact_mod_cast hcast
  have hsq : q1 ^ 2 < (2 * m.primeFactors.card + 1) ^ 2 := by nlinarith [hlt]
  calc q1 ^ 2 < (2 * m.primeFactors.card + 1) ^ 2 := hsq
    _ < 2 ^ m.primeFactors.card := harith
    _ ≤ m := hbig
