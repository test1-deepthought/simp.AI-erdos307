import Mathlib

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

-- simp.AI include begin: three_prime_recip_gt_one sha256=8ad99e5bf8b1648c759975ba8a89bb97c456958d40594cc62f97abdc9f892a29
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

theorem deficiency_stratum_successor_card_three_cardM_ge_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcard : N.primeFactors.card = 3) : 4 ≤ M.primeFactors.card := by
  by_contra hnot
  have hle3 : M.primeFactors.card ≤ 3 := by omega
  by_cases hle2 : M.primeFactors.card ≤ 2
  · have hle := recip_sum_le_five_sixths_of_card_le_two M hle2
    linarith
  · have hcardM : M.primeFactors.card = 3 := by omega
    have hP : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hset : M.primeFactors = {2, 3, 5} :=
      three_prime_recip_gt_one M.primeFactors hP hcardM hS
    have hM30 : M = 30 := by
      have h := prod_primeFactors_squarefree M hsqM
      rw [hset] at h
      have h30 : (∏ p ∈ ({2, 3, 5} : Finset ℕ), p) = 30 := by decide
      rw [h30] at h
      exact h
    have hN31 : N = 31 := by
      have h := hMN
      rw [hset, hM30] at h
      have hsum : (∑ p ∈ ({2, 3, 5} : Finset ℕ), (30 : ℕ) / p) = 31 := by decide
      rw [hsum] at h
      exact h.symm
    have h31pf : (31 : ℕ).primeFactors = {31} := by
      simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) (by norm_num : Nat.Prime 31))
    have hcard31 : (31 : ℕ).primeFactors.card = 1 := by
      rw [h31pf]
      simp
    rw [hN31, hcard31] at hcard
    norm_num at hcard
