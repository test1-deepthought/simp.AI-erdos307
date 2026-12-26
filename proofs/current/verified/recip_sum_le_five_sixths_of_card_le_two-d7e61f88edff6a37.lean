import Mathlib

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
