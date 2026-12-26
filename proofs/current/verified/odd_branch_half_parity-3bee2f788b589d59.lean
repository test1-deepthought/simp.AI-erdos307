import Mathlib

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
theorem odd_branch_half_parity (m q1 q2 D : ℕ) (hoddm : Odd m)
    (hq1 : Odd q1) (hq2 : Odd q2)
    (h : q1 * q2 = m + 2 * D) (hmod : q1 * q2 % 4 = 1)
    (hD : (∑ r ∈ m.primeFactors, m / r) = D) :
    (m % 4 = 1 → Even m.primeFactors.card) ∧
      (m % 4 = 3 → Odd m.primeFactors.card) := by
  have hpar : Odd (∑ r ∈ m.primeFactors, m / r) ↔ Odd m.primeFactors.card :=
    odd_sum_div_odd_iff_card m hoddm
  constructor
  · intro hm1
    have hb : D % 2 = 0 := by omega
    have hs : (∑ r ∈ m.primeFactors, m / r) % 2 = 0 := by omega
    refine ⟨m.primeFactors.card / 2, ?_⟩
    by_contra hcon
    have hoddS : Odd m.primeFactors.card := by
      rw [Nat.odd_iff]; omega
    exact absurd (hpar.mpr hoddS) (by rw [Nat.odd_iff]; omega)
  · intro hm3
    have hb : D % 2 = 1 := by omega
    have hoddS : Odd (∑ r ∈ m.primeFactors, m / r) := by
      rw [Nat.odd_iff]; omega
    exact hpar.mp hoddS
