import Mathlib

-- dependencies included below

-- simp.AI include begin: three_prime_side_partner_excess sha256=dd28ea09d02ef1964402d0b7c75de4b52ed0710cc54e2bdd5fc81b33a5ba9feb
-- dependencies included below

-- simp.AI include begin: three_prime_side_le sha256=0be6ce48c6e85d8faf378d30f8634af2006975ea55bf82711f7bd5ce7a068728
-- dependencies included below

-- simp.AI include begin: three_prime_side_card_three_not_excess_alt sha256=b18d304adc15e6c22b30ef3c3da838b23ea6841e5f03b6858e8fa58354686037
-- alternative cycle-form restatement appended below

-- simp.AI include begin: three_prime_side_card_three_not_excess sha256=e15e666c7444e47337b38e90fcbd1c6569c7b180bcf52d26afe31c4adb8d383c
-- three-prime side exclusion: the three-prime side cannot carry reciprocal excess

-- simp.AI include begin: three_prime_recip_gt_one sha256=8ad99e5bf8b1648c759975ba8a89bb97c456958d40594cc62f97abdc9f892a29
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

theorem three_prime_recip_gt_one (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 3) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : P = {2, 3, 5} := by
  have hmem : ∀ p ∈ P, p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp
    have hpprime : Nat.Prime p := hP p hp
    have hcard_erase : (P.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hp, hcard]
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard_erase
    have haP : a ∈ P := by
      have : a ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hbP : b ∈ P := by
      have : b ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hsum_erase : ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by
      rw [hset, Finset.sum_pair hab]
    have hsplit : (p : ℚ)⁻¹ + ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = ∑ x ∈ P, (x : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun x : ℕ => (x : ℚ)⁻¹) hp
    have hle : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ 5 / 6 :=
      card_two_recip_le a b (hP a haP) (hP b hbP) hab
    have hinv : (1 : ℚ) / 6 < (p : ℚ)⁻¹ := by linarith
    have hp6 : (p : ℚ) < 6 := by
      by_contra hcon
      have hcon' : (6 : ℚ) ≤ (p : ℚ) := by
        have hlt : ¬ ((p : ℚ) < 6) := hcon
        linarith
      have hle6 : (p : ℚ)⁻¹ ≤ ((6 : ℚ))⁻¹ := inv_anti₀ (by norm_num) hcon'
      norm_num at hle6
      linarith
    have hp6n : p < 6 := by exact_mod_cast hp6
    have hp2 : 2 ≤ p := hpprime.two_le
    interval_cases p <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd hpprime (by decide)
  have hsub : P ⊆ {2, 3, 5} := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl <;> simp
  have hcard' : ({2, 3, 5} : Finset ℕ).card ≤ P.card := by
    rw [hcard]; decide
  exact Finset.eq_of_subset_of_card_le hsub hcard'
-- simp.AI include end: three_prime_recip_gt_one

theorem three_prime_side_card_three_not_excess (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : ¬ ((1 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) := by
  intro hS
  have hP : ∀ p ∈ N.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hset : N.primeFactors = {2, 3, 5} := three_prime_recip_gt_one N.primeFactors hP hcardN hS
  have hprod : N = 30 := by
    have h := Nat.prod_primeFactors_of_squarefree hsqN
    rw [hset] at h
    have h30 : (∏ p ∈ ({2, 3, 5} : Finset ℕ), p) = 30 := by decide
    rw [h30] at h
    exact h.symm
  have hM31 : M = 31 := by
    have h := hNM
    rw [hset, hprod] at h
    rw [← h]
    decide
  have h30 : (∑ p ∈ (31 : ℕ).primeFactors, 31 / p) = 30 := by
    have h := hMN
    rw [hM31, hprod] at h
    exact h
  have hone : (∑ p ∈ (31 : ℕ).primeFactors, 31 / p) = 1 := by
    have h31pf : (31 : ℕ).primeFactors = {31} := by
      simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) (by norm_num : Nat.Prime 31))
    rw [h31pf]
    simp
  rw [hone] at h30
  omega
-- simp.AI include end: three_prime_side_card_three_not_excess

theorem three_prime_side_card_three_not_excess_alt (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : ¬ (1 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ :=
  three_prime_side_card_three_not_excess M N hM hN hcop hsqM hsqN hMN hNM hcardN
-- simp.AI include end: three_prime_side_card_three_not_excess_alt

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

theorem three_prime_side_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : M ≤ N := by
  have hnot := three_prime_side_card_three_not_excess_alt M N hM hN hcop hsqM hsqN hMN hNM hcardN
  have hinv : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    have h := inv_sum_eq_div N hN hsqN
    rw [hNM] at h
    exact h
  rw [hinv] at hnot
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    exact_mod_cast (show 0 < N by omega)
  by_contra hcon
  push_neg at hcon
  apply hnot
  rw [lt_div_iff₀ hNpos]
  norm_num
  exact_mod_cast hcon
-- simp.AI include end: three_prime_side_le

-- simp.AI include begin: side_ne_of_cycle sha256=6f48df8e2900497aa1006e3074f6a5f073efbfbb6138c8809a7dade4af3f441c
theorem side_ne_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ≠ N := by
  intro hEq
  subst hEq
  have h1 : M = 1 := hcop.eq_one_of_dvd (dvd_refl M)
  omega
-- simp.AI include end: side_ne_of_cycle

theorem three_prime_side_partner_excess (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : M < N ∧ (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hle : M ≤ N := three_prime_side_le M N hM hN hcop hsqM hsqN hMN hNM hcardN
  have hne : M ≠ N := side_ne_of_cycle M N hM hN hcop hsqN hMN hNM
  have hlt : M < N := lt_of_le_of_ne hle hne
  refine ⟨hlt, ?_⟩
  have hinv : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    have h := inv_sum_eq_div M hM hsqM
    rw [hMN] at h
    exact h
  rw [hinv]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    exact_mod_cast (show 0 < M by omega)
  rw [lt_div_iff₀ hMpos]
  norm_num
  exact_mod_cast hlt
-- simp.AI include end: three_prime_side_partner_excess

theorem no_card_three_side_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : M ≤ N ∧ (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have h := three_prime_side_partner_excess M N hM hN hcop hsqM hsqN hMN hNM hcardN
  exact ⟨le_of_lt h.1, h.2⟩
