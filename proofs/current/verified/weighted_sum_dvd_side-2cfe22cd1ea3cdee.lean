theorem weighted_sum_dvd_side (M N : ℕ)
    (hcong : ∀ p ∈ M.primeFactors, p ∣ N - M / p) :
    ∃ a : ℕ, (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = M * a := by
  refine ⟨∑ p ∈ M.primeFactors, (N - M / p) / p, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpne : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hMp : p * (M / p) = M := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := hcong p hp
  have hdiv : (N - M / p) / p = k := by
    rw [hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hpne)]
  rw [hdiv, hk]
  calc p * k * (M / p) = k * (p * (M / p)) := by ring
    _ = k * M := by rw [hMp]
    _ = M * k := by ring
