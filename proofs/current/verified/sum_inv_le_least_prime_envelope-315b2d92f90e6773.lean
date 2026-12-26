import Mathlib

theorem sum_inv_le_least_prime_envelope (N r k : ℕ) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hk : N.primeFactors.card = k) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
  have hcardT : (N.primeFactors.erase r).card = k - 1 := by
    rw [Finset.card_erase_of_mem hr, hk]
  have hbound : ∀ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ ≤ 1 / ((r : ℚ) + 1) := by
    intro q hq
    rw [Finset.mem_erase] at hq
    have h1 : r ≤ q := hmin q hq.2
    have h2 : r ≠ q := fun h => hq.1 h.symm
    have h3 : r + 1 ≤ q := by omega
    have h4 : (r : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast h3
    have h5 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    have h6 : (↑q)⁻¹ ≤ ((r : ℚ) + 1)⁻¹ := inv_anti₀ h5 h4
    simpa using h6
  have hsplit : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ := by
    rw [← Finset.add_sum_erase N.primeFactors (fun q : ℕ => (q : ℚ)⁻¹) hr]
  rw [hsplit]
  have hsum : ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1)) := by
    refine Finset.sum_le_sum ?_
    intro q hq
    exact hbound q hq
  have hval : ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1))
      = ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
    rw [Finset.sum_const, hcardT, nsmul_eq_mul]
    field_simp
  rw [hval] at hsum
  have h1 : (r : ℚ)⁻¹ = 1 / (r : ℚ) := by ring
  rw [h1]
  linarith
