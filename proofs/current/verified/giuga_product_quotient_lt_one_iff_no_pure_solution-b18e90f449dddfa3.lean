import Mathlib

-- simp.AI include begin: giuga_product_quotient_lt_one_pointwise_false sha256=46f8d92b78d560e2f56d9bd27c5f315bd00e230ccc4991a178d5d220c9bf0b20
-- simp.AI include begin: giuga_product_quotient_ge_one sha256=95ea1fe985430134dc65c5628f6f5f33ecd29c03f56b0e40508f23b244236f89
-- simp.AI include begin: giuga_prod_cofactor_eq sha256=3a31bed990b0469508f9dc83bf97802b62794704eeaf443a3b1cb55909569dfb
theorem giuga_prod_cofactor_eq (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    ∏ p ∈ M.primeFactors, (M / p) = M ^ (M.primeFactors.card - 1) := by
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
  have hne : M.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  have hc : 1 ≤ M.primeFactors.card := Finset.card_pos.mpr hne
  have hstep : ∏ p ∈ M.primeFactors, ((M / p) * p) = M ^ M.primeFactors.card := by
    rw [Finset.prod_congr rfl (fun p hp => Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp))]
    simp
  have hmul : (∏ p ∈ M.primeFactors, (M / p)) * M = M ^ M.primeFactors.card := by
    have h2 : (∏ p ∈ M.primeFactors, (M / p)) * M
        = (∏ p ∈ M.primeFactors, (M / p)) * (∏ p ∈ M.primeFactors, p) := by rw [hprod]
    rw [h2]
    exact (Finset.prod_mul_distrib).symm.trans hstep
  have hpow : M ^ M.primeFactors.card = M ^ (M.primeFactors.card - 1) * M := by
    conv_lhs => rw [show M.primeFactors.card = (M.primeFactors.card - 1) + 1 by omega]
    rw [Nat.pow_succ]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) (by rw [hmul, hpow])
-- simp.AI include end: giuga_prod_cofactor_eq

theorem giuga_product_quotient_ge_one (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hcard : 20 ≤ M.primeFactors.card) :
    (1 : ℚ) ≤ ((∏ p ∈ M.primeFactors, (M / p + 4)) : ℚ) / (M : ℚ) := by
  have hprod : ∏ p ∈ M.primeFactors, (M / p) = M ^ (M.primeFactors.card - 1) :=
    giuga_prod_cofactor_eq M hM hsq
  have hle : ∏ p ∈ M.primeFactors, (M / p) ≤ ∏ p ∈ M.primeFactors, (M / p + 4) :=
    Finset.prod_le_prod (fun p _ => Nat.le_add_right (M / p) 4)
  have hk : M.primeFactors.card - 1 = (M.primeFactors.card - 2) + 1 := by omega
  have hpow : M ^ (M.primeFactors.card - 1) = M ^ (M.primeFactors.card - 2) * M := by
    rw [hk, pow_succ]
  have hone : 1 ≤ M ^ (M.primeFactors.card - 2) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega : M ≠ 0))
  have hMle : M ≤ M ^ (M.primeFactors.card - 1) := by
    rw [hpow]
    calc M = 1 * M := (one_mul M).symm
      _ ≤ M ^ (M.primeFactors.card - 2) * M := Nat.mul_le_mul_right M hone
  have hN : M ≤ ∏ p ∈ M.primeFactors, (M / p + 4) := by
    calc M ≤ M ^ (M.primeFactors.card - 1) := hMle
      _ = ∏ p ∈ M.primeFactors, (M / p) := hprod.symm
      _ ≤ ∏ p ∈ M.primeFactors, (M / p + 4) := hle
  have key : ((∏ p ∈ M.primeFactors, (M / p + 4) : ℕ) : ℚ)
      = ∏ p ∈ M.primeFactors, ((M : ℚ) / (p : ℚ) + 4) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
    have hdiv : ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := by
      rw [eq_div_iff hp0]
      have hmul : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
      have hmulQ : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
        have hc : ((p * (M / p) : ℕ) : ℚ) = (M : ℚ) := by rw [hmul]
        rw [← hc]; push_cast; ring
      rw [mul_comm, hmulQ]
    rw [Nat.cast_add, Nat.cast_ofNat, hdiv]
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  rw [le_div_iff₀ hMpos, one_mul, ← key]
  exact_mod_cast hN
-- simp.AI include end: giuga_product_quotient_ge_one

theorem giuga_product_quotient_lt_one_pointwise_false (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card)
    (h : ∑ q ∈ M.primeFactors, M / q = 2 * M - 4) :
    ¬ ((∏ p ∈ M.primeFactors, (M / p + 4)) / M < 1) := by
  have hge := giuga_product_quotient_ge_one M hM hsq hcard
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have key : ((∏ p ∈ M.primeFactors, (M / p + 4) : ℕ) : ℚ)
      = ∏ p ∈ M.primeFactors, ((M : ℚ) / (p : ℚ) + 4) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
    have hdiv : ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := by
      rw [eq_div_iff hp0]
      have hmul : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
      have hmulQ : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
        have hc : ((p * (M / p) : ℕ) : ℚ) = (M : ℚ) := by rw [hmul]
        rw [← hc]; push_cast; ring
      rw [mul_comm, hmulQ]
    rw [Nat.cast_add, Nat.cast_ofNat, hdiv]
  have h1 := (le_div_iff₀ hMpos).mp hge
  rw [← key] at h1
  have h1' : (M : ℚ) ≤ ((∏ p ∈ M.primeFactors, (M / p + 4) : ℕ) : ℚ) := by
    simpa only [one_mul] using h1
  have hleN : M ≤ ∏ p ∈ M.primeFactors, (M / p + 4) := by exact_mod_cast h1'
  intro hlt
  have hltN : (∏ p ∈ M.primeFactors, (M / p + 4)) < M := by
    have h2 := (Nat.div_lt_iff_lt_mul (show 0 < M by omega)).mp hlt
    simpa using h2
  omega
-- simp.AI include end: giuga_product_quotient_lt_one_pointwise_false

theorem giuga_product_quotient_lt_one_iff_no_pure_solution :
    ((∀ M : ℕ, 2 ≤ M → Squarefree M → Odd M → 20 ≤ M.primeFactors.card →
        (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4 →
        (∏ p ∈ M.primeFactors, (M / p + 4)) / M < 1) ↔
      ¬ (∃ M : ℕ, 2 ≤ M ∧ Squarefree M ∧ Odd M ∧ 20 ≤ M.primeFactors.card ∧
        (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)) := by
  constructor
  · intro hU
    rintro ⟨M, hM, hsq, hodd, hcard, hEq⟩
    exact giuga_product_quotient_lt_one_pointwise_false M hM hsq hodd hcard hEq
      (hU M hM hsq hodd hcard hEq)
  · intro hno M hM hsq hodd hcard hEq
    exact False.elim (hno ⟨M, hM, hsq, hodd, hcard, hEq⟩)
