import Mathlib

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree
theorem odd_branch_mcard_ne_one (m q1 q2 : ℕ)
    (hm : 2 ≤ m) (hsq : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hcard : m.primeFactors.card = 1) : False := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hmpos : 0 < m := by omega
  have hm_eq : m = p := by
    have h := prod_primeFactors_squarefree m hsq
    rw [hp, Finset.prod_singleton] at h
    exact h
  have hp_pos : 0 < p := by omega
  have hsum : ∑ r ∈ m.primeFactors, m / r = 1 := by
    rw [hp, Finset.sum_singleton, hm_eq]
    exact Nat.div_self hp_pos
  rw [hsum, mul_one] at hsplit
  have hq1g : 3 ≤ q1 := by
    have h2 := hq1.two_le
    by_contra hcon
    have hq1eq : q1 = 2 := by omega
    rw [hq1eq] at hodd1
    obtain ⟨k, hk⟩ := hodd1
    omega
  have hq2g : 3 ≤ q2 := by
    have h2 := hq2.two_le
    by_contra hcon
    have hq2eq : q2 = 2 := by omega
    rw [hq2eq] at hodd2
    obtain ⟨k, hk⟩ := hodd2
    omega
  have hA : q1 - 3 + 3 = q1 := Nat.sub_add_cancel hq1g
  have hB : q2 - 3 + 3 = q2 := Nat.sub_add_cancel hq2g
  have hnn : 0 ≤ (q1 - 3) * (q2 - 3) := Nat.zero_le _
  nlinarith [hsplit, hMfac, hA, hB, hnn]
