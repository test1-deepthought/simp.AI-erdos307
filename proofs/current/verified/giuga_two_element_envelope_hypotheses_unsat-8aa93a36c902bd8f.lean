import Mathlib
theorem giuga_two_element_envelope_hypotheses_unsat (M p d' : ℕ) (hM : 4 ≤ M) (hq : Nat.Prime (M - 2)) (hp : Nat.Prime p) (hMform : M = p * d') (hD : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hlt : ∀ r ∈ d'.primeFactors ∪ (2 * M - 4).primeFactors, r < p) : False := by
  have h2M : 2 * M - 4 = 2 * (M - 2) := by omega
  have hq0 : M - 2 ≠ 0 := by omega
  have hqmem : M - 2 ∈ (M - 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_rfl, hq0⟩
  have hu : M - 2 ∈ (2 * (M - 2)).primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) hq0]
    exact Finset.mem_union_right _ hqmem
  have hmem : M - 2 ∈ (2 * M - 4).primeFactors := by
    rw [h2M]
    exact hu
  have hlt2 : M - 2 < p := hlt (M - 2) (Finset.mem_union_right _ hmem)
  have hpge : M ≤ p + 1 := by omega
  have hd'0 : d' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hMform
    omega
  have hd'1 : d' = 1 := by
    by_contra hne
    have hd'2 : 2 ≤ d' := by omega
    have h2p : 2 * p ≤ M := by
      have h := Nat.mul_le_mul_right p hd'2
      calc 2 * p ≤ d' * p := h
        _ = p * d' := by ring
        _ = M := by rw [hMform]
    omega
  have hMp : M = p := by
    rw [hMform, hd'1, mul_one]
  have hpf : p.primeFactors = {p} := by
    ext r
    simp only [Finset.mem_singleton]
    rw [Nat.mem_primeFactors]
    constructor
    · intro h
      exact (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2.1
    · rintro rfl
      exact ⟨hp, dvd_rfl, hp.ne_zero⟩
  rw [hMp, hpf] at hD
  simp only [Finset.sum_singleton, Nat.div_self hp.pos] at hD
  omega
