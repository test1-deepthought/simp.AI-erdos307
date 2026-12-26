lemma prod_primeFactors_sq_local (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem odd_branch_second_order_congruence_corrected (m q1 q2 s : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ t ∈ m.primeFactors, m / t)) (hs : s ∈ m.primeFactors) (hsmin : ∀ t ∈ m.primeFactors, s ≤ t) :
    s ^ 2 ∣ q2 ^ 2 + 2 * (m / s) ∨ (∃ t ∈ m.primeFactors, t ≠ s ∧ s ≤ t) := by
  by_cases hother : ∃ t ∈ m.primeFactors, t ≠ s ∧ s ≤ t
  · exact Or.inr hother
  · have hsingle : m.primeFactors = {s} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · exact hs
      · intro t ht
        by_contra hne
        exact hother ⟨t, ht, hne, hsmin t ht⟩
    have hmprod : m = s := by
      have hsqprod := prod_primeFactors_sq_local m hsqm
      rw [hsingle] at hsqprod
      simpa using hsqprod
    have hsprime : Nat.Prime s := Nat.prime_of_mem_primeFactors hs
    have hD : (∑ t ∈ m.primeFactors, m / t) = 1 := by
      rw [hsingle]
      simp only [Finset.sum_singleton]
      rw [hmprod]
      exact Nat.div_self hsprime.pos
    rw [hD] at hsplit
    have hq1ge3 : 3 ≤ q1 := by
      obtain ⟨k, hk⟩ := hodd1
      have hq1two : 2 ≤ q1 := hq1.two_le
      omega
    have hq2ge3 : 3 ≤ q2 := by
      obtain ⟨k, hk⟩ := hodd2
      have hq2two : 2 ≤ q2 := hq2.two_le
      omega
    have hlowZ : (6 * (m : ℤ) - 9) ≤ (q1 : ℤ) * (q2 : ℤ) := by
      have hq1Z : (3 : ℤ) ≤ q1 := by exact_mod_cast hq1ge3
      have hq2Z : (3 : ℤ) ≤ q2 := by exact_mod_cast hq2ge3
      have hsumZ : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (q1 : ℤ) - 3 by omega)
        (show (0 : ℤ) ≤ (q2 : ℤ) - 3 by omega)]
    have hsplitZ : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 := by exact_mod_cast hsplit
    have hmle2Z : (m : ℤ) ≤ 2 := by nlinarith [hlowZ, hsplitZ]
    have hmle2 : m ≤ 2 := by exact_mod_cast hmle2Z
    have hm2 : m = 2 := by omega
    have hprod9 : 9 ≤ q1 * q2 := by nlinarith
    omega
