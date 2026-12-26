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
theorem odd_branch_mcard_ne_two (m q1 q2 : ℕ)
    (hm : 2 ≤ m) (hsq : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hcard : m.primeFactors.card = 2) : False := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have hmem_a : a ∈ m.primeFactors := by rw [hset]; simp
  have hmem_b : b ∈ m.primeFactors := by rw [hset]; simp
  have hpa := Nat.prime_of_mem_primeFactors hmem_a
  have hpb := Nat.prime_of_mem_primeFactors hmem_b
  have hapos : 0 < a := hpa.pos
  have hbpos : 0 < b := hpb.pos
  have hm_eq : m = a * b := by
    have h := prod_primeFactors_squarefree m hsq
    rw [hset, Finset.prod_pair hab] at h
    exact h
  have hsum : ∑ r ∈ m.primeFactors, m / r = a + b := by
    rw [hset, Finset.sum_pair hab, hm_eq, Nat.mul_div_cancel_left (m := b) hapos,
      Nat.mul_div_cancel a hbpos]
    ring
  rw [hsum] at hsplit
  have hsp : q1 * q2 = a * b + 2 * (a + b) := by
    rw [← hm_eq]
    exact hsplit
  have hoddq : Odd (q1 * q2) := hodd1.mul hodd2
  have hm_odd : Odd m := by
    obtain ⟨k, hk⟩ := hoddq
    exact ⟨k - (a + b), by omega⟩
  have ha_dvd : a ∣ m := Nat.dvd_of_mem_primeFactors hmem_a
  have hb_dvd : b ∣ m := Nat.dvd_of_mem_primeFactors hmem_b
  have ha3 : 3 ≤ a := by
    have h2 := hpa.two_le
    by_contra hlt
    have haeq : a = 2 := by omega
    have h2dvd : 2 ∣ m := by rw [← haeq]; exact ha_dvd
    obtain ⟨j, hj⟩ := h2dvd
    obtain ⟨k, hk⟩ := hm_odd
    omega
  have hb3 : 3 ≤ b := by
    have h2 := hpb.two_le
    by_contra hlt
    have hbeq : b = 2 := by omega
    have h2dvd : 2 ∣ m := by rw [← hbeq]; exact hb_dvd
    obtain ⟨j, hj⟩ := h2dvd
    obtain ⟨k, hk⟩ := hm_odd
    omega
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
  nlinarith [hsp, hMfac, hA, hB, hnn, ha3, hb3]
