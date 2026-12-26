import Mathlib

-- Packaging: the two-step deficiency descent on the stratum where the successor
-- N = D(M) is squarefree with at most two prime factors and S(M) < 6/5.

-- simp.AI include begin: two_step_deriv_of_successor_card_le_two sha256=434a66c68f6960b96cbea6bdc6b4181a41491072a5ff0c61a4046928f347281e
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

-- simp.AI include begin: recip_sum_le_five_sixths_of_card_le_two sha256=d7e61f88edff6a373e22c4fa80892643ccc8a04323ac902dfc86e289894a5f90
-- simp.AI include begin: card_two_recip_le sha256=357de780e82ea52b27eaa355ed9f7af26703beef5210c49e8208f27a1bf83954
theorem no_two_prime_recip (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (p : ℚ)⁻¹ * (q : ℚ)⁻¹ ≠ 1 / 2 := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hpq : (2 : ℚ) = (p : ℚ) * (q : ℚ) := by
    field_simp at h
    linarith
  have hpq' : p * q = 2 := by
    have : ((2 : ℚ)) = ((p * q : ℕ) : ℚ) := by push_cast; exact hpq
    exact_mod_cast this.symm
  have hp2 : p = 2 := by
    have hdvd : p ∣ 2 := ⟨q, hpq'.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact absurd h1 hp.ne_one
    · exact h1
  have hq1 : q = 1 := by
    rw [hp2] at hpq'
    omega
  exact hq.ne_one hq1

theorem card_two_recip_le (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (p : ℚ)⁻¹ + (q : ℚ)⁻¹ ≤ 5 / 6 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq3 : 3 ≤ q := by omega
    have h1 : ((p : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    have h2 : ((q : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
    linarith
  · have hp3 : 3 ≤ p := by omega
    have h1 : ((q : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
    have h2 : ((p : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
    linarith
-- simp.AI include end: card_two_recip_le

theorem recip_sum_le_five_sixths_of_card_le_two (N : ℕ) (hcard : N.primeFactors.card ≤ 2) :
    (∑ p ∈ N.primeFactors, (p : ℚ)⁻¹) ≤ 5 / 6 := by
  have hsplit : N.primeFactors.card = 0 ∨ N.primeFactors.card = 1 ∨ N.primeFactors.card = 2 := by omega
  rcases hsplit with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    norm_num
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hpa : Nat.Prime a := by
      have hmem : a ∈ N.primeFactors := by rw [ha]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    have ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hpa.two_le
    rw [ha, Finset.sum_singleton]
    have hle : ((a : ℚ))⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) ha2
    linarith
  · obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.mp h2
    have hpa : Nat.Prime a := by
      have hmem : a ∈ N.primeFactors := by rw [hT]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    have hpb : Nat.Prime b := by
      have hmem : b ∈ N.primeFactors := by rw [hT]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    rw [hT, Finset.sum_pair hab]
    exact card_two_recip_le a b hpa hpb hab
-- simp.AI include end: recip_sum_le_five_sixths_of_card_le_two

theorem two_step_deriv_of_successor_card_le_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : N = ∑ p ∈ M.primeFactors, M / p)
    (hS : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) < 6 / 5)
    (hcard : N.primeFactors.card ≤ 2) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  set D : ℕ := ∑ q ∈ N.primeFactors, N / q with hD
  have hSM := inv_sum_eq_div M hM hsqM
  have hSN := inv_sum_eq_div N hN hsqN
  have hbound : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ 5 / 6 :=
    recip_sum_le_five_sixths_of_card_le_two N hcard
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hNcast : (N : ℚ) = (M : ℚ) * (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) := by
    rw [hSM]
    have hsum : ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) = (N : ℚ) := by
      rw [hMN]
    rw [hsum]
    field_simp
  have hN0 : (N : ℚ) ≠ 0 := by positivity
  have hDdef : ((D : ℕ) : ℚ) = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) := by rw [hD]
  have hDcast : ((D : ℕ) : ℚ) = (N : ℚ) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) := by
    rw [hSN]
    field_simp
    exact hDdef
  have hstep1 : ((D : ℕ) : ℚ) ≤ (N : ℚ) * (5 / 6) := by
    rw [hDcast]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hstep2 : (N : ℚ) * (5 / 6) ≤ (M : ℚ) * (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (5 / 6) := by
    rw [hNcast]
  have hstep3 : (M : ℚ) * (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (5 / 6)
      < (M : ℚ) * (6 / 5) * (5 / 6) := by
    apply mul_lt_mul_of_pos_right _ (by norm_num)
    exact mul_lt_mul_of_pos_left hS (by positivity)
  have hstep4 : (M : ℚ) * (6 / 5) * (5 / 6) = (M : ℚ) := by ring
  have hlt : ((D : ℕ) : ℚ) < (M : ℚ) := by
    linarith
  exact_mod_cast hlt
-- simp.AI include end: two_step_deriv_of_successor_card_le_two

-- simp.AI include begin: deriv_gt_self_of_excess sha256=f96e4913767f066c650be5bc65c3b353e03b67904996f1e206b7327c5e9861d9
-- placeholder preamble

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem deriv_gt_self_of_excess (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) : M < ∑ p ∈ M.primeFactors, M / p := by
  have h := inv_sum_eq_div M hM hsq
  rw [h] at hS
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have h1 : (M : ℚ) < ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) := by
    rw [lt_div_iff₀ hMpos] at hS
    simpa using hS
  exact_mod_cast h1
-- simp.AI include end: deriv_gt_self_of_excess

theorem deficiency_stratum_successor_card_le_two (M : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hS1 : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hSlt : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) < 6 / 5)
    (hNsq : Squarefree (∑ p ∈ M.primeFactors, M / p))
    (hcard : ((∑ p ∈ M.primeFactors, M / p).primeFactors).card ≤ 2) :
    (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
        (∑ p ∈ M.primeFactors, M / p) / q) < M := by
  have hgt := deriv_gt_self_of_excess M hM hsqM hS1
  exact two_step_deriv_of_successor_card_le_two M (∑ p ∈ M.primeFactors, M / p) hM
    (by omega) hsqM hNsq rfl hSlt hcard
