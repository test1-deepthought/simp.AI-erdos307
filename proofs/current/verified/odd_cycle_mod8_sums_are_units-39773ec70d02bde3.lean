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

theorem odd_cycle_mod8_sums_are_units (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, p) % 2 = 1 ∧ (∑ q ∈ N.primeFactors, q) % 2 = 1 := by
  have hcard : Odd M.primeFactors.card ∧ Odd N.primeFactors.card :=
    cycle_odd_factor_counts M N hM hN hMN.symm hNM.symm
  have key : ∀ (X : ℕ), Odd X → Odd X.primeFactors.card →
      (∑ p ∈ X.primeFactors, p) % 2 = 1 := by
    intro X hX hc
    have hterm : ∀ p ∈ X.primeFactors, p % 2 = (1 : ℕ) % 2 := by
      intro p hp
      have hp2 : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hpdvd : p ∣ X := (Nat.mem_primeFactors.mp hp).2.1
      rcases Nat.Prime.eq_two_or_odd hp2 with h | h
      · subst h
        exfalso
        rcases hX with ⟨j, hj⟩
        rcases hpdvd with ⟨k, hk⟩
        omega
      · simpa using h
    have h1 := Nat.ModEq.sum (s := X.primeFactors)
      (f := fun p => p) (g := fun _ => (1 : ℕ)) hterm
    have hc1 : (∑ p ∈ X.primeFactors, (1 : ℕ)) = X.primeFactors.card := by simp
    rw [hc1] at h1
    have hc2 : X.primeFactors.card % 2 = 1 := Nat.odd_iff.mp hc
    show (∑ p ∈ X.primeFactors, p) % 2 = 1
    rw [h1, hc2]
  exact ⟨key M hM hcard.1, key N hN hcard.2⟩
