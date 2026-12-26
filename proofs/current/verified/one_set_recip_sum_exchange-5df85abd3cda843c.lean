
theorem one_set_recip_sum_exchange (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    (∑ q ∈ Q, (q : ℚ)⁻¹)
      = ((∑ q ∈ Q, ∏ x ∈ Q.erase q, x : ℕ) : ℚ) / ((∏ x ∈ Q, x : ℕ) : ℚ) := by
  classical
  have hN0 : ((∏ x ∈ Q, x : ℕ) : ℚ) ≠ 0 := by
    have hcast : ((∏ x ∈ Q, x : ℕ) : ℚ) = ∏ x ∈ Q, (x : ℚ) := by push_cast; try rfl
    rw [hcast]
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => by exact_mod_cast (hQ q hq).ne_zero)
  rw [eq_div_iff hN0]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hprod : ((∏ x ∈ Q, x : ℕ) : ℚ) = (q : ℚ) * ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by
    have h' : (∏ x ∈ Q, x : ℕ) = q * ∏ x ∈ Q.erase q, x :=
      (Finset.mul_prod_erase Q (fun x => x) hq).symm
    calc ((∏ x ∈ Q, x : ℕ) : ℚ) = ((q * ∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by rw [h']
      _ = (q : ℚ) * ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by push_cast; try rfl
  rw [hprod]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).ne_zero
  field_simp
