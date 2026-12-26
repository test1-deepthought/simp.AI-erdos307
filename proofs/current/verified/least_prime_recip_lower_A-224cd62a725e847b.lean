import Mathlib
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

theorem least_prime_recip_lower_A (N r : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      ≤ (1 : ℚ) / (r : ℚ) + (N.primeFactors.card - 1) / (r + 1 : ℚ) := by
  have hsum : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ := by
    rw [Finset.add_sum_erase (s := N.primeFactors) (f := fun q : ℕ => (q : ℚ)⁻¹) hr]
  rw [hsum]
  simp only [one_div]
  have hle : ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ ∑ q ∈ N.primeFactors.erase r, ((r + 1 : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hqmem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq
    have hne : q ≠ r := Finset.ne_of_mem_erase hq
    have hge : r ≤ q := hrmin q hqmem
    have hge1 : r + 1 ≤ q := by omega
    have hcast : ((r + 1 : ℕ) : ℚ) ≤ (q : ℚ) := by exact_mod_cast hge1
    have hpos : (0 : ℚ) < ((r + 1 : ℕ) : ℚ) := by positivity
    exact inv_anti₀ hpos hcast
  have step : (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, ((r + 1 : ℕ) : ℚ)⁻¹ :=
    add_le_add (le_refl _) hle
  refine le_trans step ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem hr, nsmul_eq_mul]
  have hcardpos : 1 ≤ N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hcastsub : ((N.primeFactors.card - 1 : ℕ) : ℚ) = (N.primeFactors.card : ℚ) - 1 := by
    rw [Nat.cast_sub hcardpos]
    norm_num
  simp [div_eq_mul_inv, hcastsub]
