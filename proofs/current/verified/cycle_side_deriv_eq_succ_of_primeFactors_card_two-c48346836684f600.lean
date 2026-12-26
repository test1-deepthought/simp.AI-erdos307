import Mathlib

-- simp.AI include begin: cycle_odd_factor_counts sha256=f979ace261d3a5a2758b3c99d62ee274155c26e857dc359b447a9b0d06f9a4cb
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h

theorem cycle_odd_factor_counts (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q)
    (hNM : M = ∑ q ∈ N.primeFactors, N / q) :
    Odd M.primeFactors.card ∧ Odd N.primeFactors.card := by
  constructor
  · apply (odd_sum_div_odd_iff_card M hM).mp
    rw [← hMN]
    exact hN
  · apply (odd_sum_div_odd_iff_card N hN).mp
    rw [← hNM]
    exact hM
-- simp.AI include end: cycle_odd_factor_counts
theorem cycle_side_deriv_eq_succ_of_primeFactors_card_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2) (hcop : Nat.Coprime M N)
    (hMcard : 16 ≤ M.primeFactors.card) :
    (∑ q ∈ N.primeFactors, N / q) = M ∧ 2 ∣ M ∨ 2 ∣ N := by
  by_cases h : (2 ∣ M) ∨ (2 ∣ N)
  · rcases h with h2 | h2
    · exact Or.inl ⟨hNM, h2⟩
    · exact Or.inr h2
  · rcases not_or.mp h with ⟨hM2, hN2⟩
    have hModd : Odd M := by
      rw [← Nat.not_even_iff_odd]
      intro hev
      exact hM2 (even_iff_two_dvd.mp hev)
    have hNodd : Odd N := by
      rw [← Nat.not_even_iff_odd]
      intro hev
      exact hN2 (even_iff_two_dvd.mp hev)
    have hodd := cycle_odd_factor_counts M N hModd hNodd hMN.symm hNM.symm
    have hNcard : Odd N.primeFactors.card := hodd.2
    rw [hcard] at hNcard
    norm_num at hNcard
