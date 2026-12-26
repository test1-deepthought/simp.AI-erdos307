theorem not_one_sided_lifted_congruence :
    ¬ (∀ (M N r : ℕ), 2 ≤ M → 2 ≤ N → Squarefree M → r ∈ M.primeFactors →
        (∀ p ∈ M.primeFactors, r ≤ p) →
        (∑ p ∈ M.primeFactors, M / p) = N → r ^ 2 ∣ N - M / r) := by
  intro h
  -- Squarefree 6 via the prime-squarefree criterion.
  have hsq : Squarefree 6 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdiv
    have hle : p * p ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
    have hge : 2 ≤ p := hp.two_le
    have hle2 : p ≤ 2 := by
      by_contra hc
      push_neg at hc
      have h3 : 3 ≤ p := hc
      have h9 : 3 * 3 ≤ p * p := Nat.mul_le_mul h3 h3
      exact absurd (le_trans h9 hle) (by norm_num)
    have hpeq : p = 2 := by omega
    rw [hpeq] at hdiv
    norm_num at hdiv
  have hp2 : (2 : ℕ) ∈ (6 : ℕ).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpr, hd, -⟩
      have h23 : p ∣ 2 * 3 := hd
      rcases (hpr.dvd_mul).mp h23 with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 2)).mp h2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 3)).mp h3)
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hsum : (∑ p ∈ (6 : ℕ).primeFactors, 6 / p) = 5 := by
    rw [hpf]
    simp [Finset.sum_insert, Finset.sum_singleton]
  have hres := h 6 5 2 (by norm_num) (by norm_num) hsq hp2
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le) hsum
  have hnot : ¬ ((2 : ℕ) ^ 2 ∣ 5 - 6 / 2) := by norm_num
  exact hnot hres
