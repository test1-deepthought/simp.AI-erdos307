import Mathlib

-- simp.AI include begin: card_ge_three_of_one_lt_reciprocal_sum sha256=19442a42a4b0ca1d2abf284819e0c7c3ef3cc4d213673af08c6415af109ed847
theorem card_ge_three_of_one_lt_reciprocal_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : 3 ≤ P.card := by
  by_contra hc
  have hc2 : P.card ≤ 2 := by omega
  interval_cases hcard : P.card
  · have hP0 : P = ∅ := Finset.card_eq_zero.mp hcard
    rw [hP0] at h
    exact absurd h (by norm_num)
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    have hp : Nat.Prime p := hP p (Finset.mem_singleton_self p)
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    simp only [Finset.sum_singleton] at h
    norm_num at h1
    linarith
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    have hp : Nat.Prime p := hP p (by simp)
    have hq : Nat.Prime q := hP q (by simp)
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    rw [Finset.sum_pair hpq] at h
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
    · have hq3 : 3 ≤ q := by
        rcases Nat.lt_or_ge p 3 with h3 | h3 <;> omega
      have h1 : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
      have h2 : (q : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
      norm_num at h1 h2
      linarith
    · have hp3 : 3 ≤ p := by
        rcases Nat.lt_or_ge q 3 with h3 | h3 <;> omega
      have h1 : (q : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
      have h2 : (p : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
      norm_num at h1 h2
      linarith
-- simp.AI include end: card_ge_three_of_one_lt_reciprocal_sum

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

theorem two_step_deriv_of_excess_card_le_three' (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hcard : M.primeFactors.card ≤ 3)
    (hexc : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) :
    (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
      (∑ p ∈ M.primeFactors, M / p) / q) < M := by
  have hP : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hge : 3 ≤ M.primeFactors.card :=
    card_ge_three_of_one_lt_reciprocal_sum M.primeFactors hP hexc
  have hcard3 : M.primeFactors.card = 3 := by omega
  have hset : M.primeFactors = {2, 3, 5} := three_prime_recip_gt_one M.primeFactors hP hcard3 hexc
  have hM30 : M = 30 := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset] at hprod
    norm_num at hprod
    exact hprod.symm
  have hsum : (∑ p ∈ M.primeFactors, M / p) = 31 := by
    rw [hset, hM30]
    norm_num
  rw [hsum]
  have hpf : (31 : ℕ).primeFactors = {31} :=
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 31)
  rw [hpf, Finset.sum_singleton]
  omega
