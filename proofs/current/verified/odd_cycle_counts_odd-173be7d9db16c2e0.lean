import Mathlib

-- simp.AI include begin: odd_of_primeFactors_odd sha256=f6d4c131c46eb3f67c956f1b5799ea745a5b2deaf7707ec5201e0337f68f6b10
theorem odd_of_primeFactors_odd (M : ℕ) (hM : 2 ≤ M)
    (hprime : ∀ p ∈ M.primeFactors, p ≠ 2) : Odd M := by
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  have h2 : 2 ∣ M := (even_iff_two_dvd).mp h
  have hmem : 2 ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2, by omega⟩
  exact hprime 2 hmem rfl
-- simp.AI include end: odd_of_primeFactors_odd

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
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
-- simp.AI include end: odd_sum_div_odd_iff_card

-- simp.AI include begin: cycle_odd_factor_counts sha256=f979ace261d3a5a2758b3c99d62ee274155c26e857dc359b447a9b0d06f9a4cb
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

theorem odd_cycle_counts_odd (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hodd : Odd M.primeFactors.card)
    (hprime : ∀ p ∈ M.primeFactors, p ≠ 2) : Odd N.primeFactors.card := by
  have hMpar : Odd M := odd_of_primeFactors_odd M hM hprime
  have hNpar : Odd N := by
    rw [← hMN]
    exact (odd_sum_div_odd_iff_card M hMpar).2 hodd
  exact (cycle_odd_factor_counts M N hMpar hNpar hMN.symm hNM.symm).2
