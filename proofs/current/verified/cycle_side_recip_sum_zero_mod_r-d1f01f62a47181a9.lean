theorem cycle_side_recip_sum_zero_mod_r
    (M N r : ℕ) (hr : Nat.Prime r)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hrM : r ∈ M.primeFactors) (hrN : r ∉ N.primeFactors) :
    (∑ q ∈ N.primeFactors, ((q : ZMod r)⁻¹)) = 0 := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hNne : N ≠ 0 := by omega
  have hr_dvd_M : r ∣ M := (Nat.mem_primeFactors.mp hrM).2.1
  have hr_notdvd_N : ¬ r ∣ N := by
    intro h
    exact hrN (Nat.mem_primeFactors.mpr ⟨hr, h, hNne⟩)
  have hM0 : (M : ZMod r) = 0 := by
    obtain ⟨k, hk⟩ := hr_dvd_M
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hN0 : (N : ZMod r) ≠ 0 := by
    intro h
    exact hr_notdvd_N ((ZMod.natCast_eq_zero_iff N r).mp h)
  have hsum0 : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ZMod r)) = 0 := by
    rw [← Nat.cast_sum, hNM, hM0]
  have hterm : ∀ q ∈ N.primeFactors,
      ((N / q : ℕ) : ZMod r) = (N : ZMod r) * (q : ZMod r)⁻¹ := by
    intro q hq
    have hqdvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmulq : ((N / q : ℕ) : ZMod r) * (q : ZMod r) = (N : ZMod r) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hqdvd]
    have hq0 : (q : ZMod r) ≠ 0 := by
      intro h
      have hrq : r ∣ q := (ZMod.natCast_eq_zero_iff q r).mp h
      exact hr_notdvd_N (dvd_trans hrq hqdvd)
    have hqinv : (q : ZMod r) * (q : ZMod r)⁻¹ = 1 := mul_inv_cancel₀ hq0
    calc ((N / q : ℕ) : ZMod r)
        = (((N / q : ℕ) : ZMod r) * (q : ZMod r)) * (q : ZMod r)⁻¹ := by
          simp [mul_assoc, hqinv]
      _ = (N : ZMod r) * (q : ZMod r)⁻¹ := by rw [hmulq]
  have hsumNq : (∑ q ∈ N.primeFactors, (N : ZMod r) * (q : ZMod r)⁻¹) = 0 := by
    rw [← hsum0]
    exact Finset.sum_congr rfl (fun q hq => (hterm q hq).symm)
  have hNm : (N : ZMod r) * (∑ q ∈ N.primeFactors, (q : ZMod r)⁻¹) = 0 := by
    rw [Finset.mul_sum]
    exact hsumNq
  exact (mul_eq_zero.mp hNm).resolve_left hN0
