import Mathlib

-- q1 = 3 subbranch, 5 | m case: refine D(m) modulo 125

-- simp.AI include begin: odd_branch_q1_eq_three_D_linear sha256=cb99bc175e86c2ee24d6c5eb706a7e0ace3ab4809cb7972d92a59d2c34837aca
-- simp.AI include begin: odd_branch_D_linear_identity sha256=ad26d248688a8ef3c624ed5fc4d3f31e3e2ac6b43d29680b51763f286fe99f07
theorem odd_branch_D_linear_identity (m q1 q2 : ℕ)
    (hsum : q1 + q2 = 2 * m)
    (hprod : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    2 * (∑ r ∈ m.primeFactors, m / r) + m + q1 ^ 2 = 2 * m * q1 := by
  set D := ∑ r ∈ m.primeFactors, m / r with hD
  have hsum' : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hsum
  have hprod' : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * (D : ℤ) := by exact_mod_cast hprod
  have hq2Z : (q2 : ℤ) = 2 * (m : ℤ) - (q1 : ℤ) := by omega
  have key : (q1 : ℤ) * (2 * (m : ℤ) - (q1 : ℤ)) = (m : ℤ) + 2 * (D : ℤ) := by
    rw [← hq2Z]; exact hprod'
  have hcast : ((2 * D + m + q1 ^ 2 : ℕ) : ℤ) = ((2 * m * q1 : ℕ) : ℤ) := by
    push_cast
    nlinarith [key]
  exact_mod_cast hcast
-- simp.AI include end: odd_branch_D_linear_identity

theorem odd_branch_q1_eq_three_D_linear (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : 2 * (∑ r ∈ m.primeFactors, m / r) = 5 * m - 9 := by
  have h := odd_branch_D_linear_identity m q1 q2 hMfac hsplit
  rw [hq1eq] at h
  have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
  rw [h9] at h
  omega
-- simp.AI include end: odd_branch_q1_eq_three_D_linear

-- simp.AI include begin: odd_branch_q1_eq_three_five_mem_mod25 sha256=3c5f77b520b67c2111645487c87dced9ab8c266810416c61a26b107c3f0901b5
-- simp.AI include begin: odd_branch_q1_eq_three_lift sha256=8a5ad1614d05a5f74f78ef9bb909123dd5db26053160ed0ed19c2fa8c11d697b
-- simp.AI include begin: odd_branch_local_congruence_two_q1 sha256=d41ab82d8ba3438738d79a28b10e357675ed32c3dcaddc23819fcd29d985b41b
theorem sum_div_eq_div_add (m p : ℕ) (hpp : Nat.Prime p) (hp : p ∈ m.primeFactors) : ∃ k, (∑ q ∈ m.primeFactors, m / q) = m / p + p * k := by
  have hp_dvd : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add m.primeFactors (fun q => m / q) hp
  have hdvd : p ∣ ∑ q ∈ m.primeFactors.erase p, m / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ m.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ m := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : m = q * (m / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (m / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hpp.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  rw [← hsplit, hk, add_comm]

theorem odd_branch_quad_identity (m q1 q2 : ℕ) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) : q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) = m * (2 * q1 - 1) := by
  by_cases hq0 : q1 = 0
  · subst hq0
    have hq2 : q2 = 2 * m := by omega
    have hm : m + 2 * (∑ s ∈ m.primeFactors, m / s) = 0 := by
      rw [← hprod, hq2]
      simp
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  · have hqpos : 1 ≤ q1 := by omega
    have hq2 : (q2 : ℤ) = 2 * (m : ℤ) - (q1 : ℤ) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) hsum
      omega
    have hprodZ : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) := by
      exact_mod_cast hprod
    have htargetZ : (q1 : ℤ) ^ 2 + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) = (m : ℤ) * (2 * (q1 : ℤ) - 1) := by
      nlinarith
    have hsub : ((2 * q1 - 1 : ℕ) : ℤ) = 2 * (q1 : ℤ) - 1 := by
      have : 1 ≤ 2 * q1 := by omega
      omega
    rw [← hsub] at htargetZ
    exact_mod_cast htargetZ

theorem odd_branch_q1_sq_mod_m (m q1 q2 : ℕ) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) (p : ℕ) (hp : p ∈ m.primeFactors) (hpg : Nat.Prime p) : p ∣ q1 ^ 2 + 2 * (m / p) := by
  obtain ⟨k, hk⟩ := sum_div_eq_div_add m p hpg hp
  have hp_dvd_m : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hquad := odd_branch_quad_identity m q1 q2 hsum hprod
  have hdivL : p ∣ q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) := by
    rw [hquad]
    exact hp_dvd_m.mul_right _
  have hB : p ∣ 2 * p * k := ⟨2 * k, by ring⟩
  have hAplusB : p ∣ (q1 ^ 2 + 2 * (m / p)) + 2 * p * k := by
    have heq : q1 ^ 2 + 2 * (m / p) + 2 * p * k = q1 ^ 2 + 2 * (m / p + p * k) := by ring
    rw [heq, ← hk]
    exact hdivL
  have hsub := Nat.dvd_sub hAplusB hB
  simpa using hsub

theorem odd_branch_local_congruence_two_q1 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) (p : ℕ) (hp : p ∈ m.primeFactors) : p ∣ q1 ^ 2 + 2 * (m / p) := by
  exact odd_branch_q1_sq_mod_m m q1 q2 hsum hprod p hp (Nat.mem_primeFactors.mp hp).1
-- simp.AI include end: odd_branch_local_congruence_two_q1

theorem odd_branch_q1_eq_three_lift (m q1 q2 p : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) (hp : p ∈ m.primeFactors) :
    p ^ 2 ∣ 2 * m + 9 * p := by
  have hcong : p ∣ 9 + 2 * (m / p) := by
    have h := odd_branch_local_congruence_two_q1 m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit p hp
    simpa [hq1eq] using h
  obtain ⟨k, hk⟩ := hcong
  have hp_dvd : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hpm : p * (m / p) = m := Nat.mul_div_cancel' hp_dvd
  refine ⟨k, ?_⟩
  calc
    2 * m + 9 * p = 2 * (p * (m / p)) + 9 * p := by rw [hpm]
    _ = p * (9 + 2 * (m / p)) := by ring
    _ = p * (p * k) := by rw [hk]
    _ = p ^ 2 * k := by ring
-- simp.AI include end: odd_branch_q1_eq_three_lift

theorem odd_branch_q1_eq_three_five_mem_mod25 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) (h5 : (5 : ℕ) ∈ m.primeFactors) :
    m % 25 = 15 := by
  have hlift := odd_branch_q1_eq_three_lift m q1 q2 5 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit hq1eq h5
  have hd : (25 : ℕ) ∣ 2 * m + 45 := by simpa using hlift
  obtain ⟨k, hk⟩ := hd
  have h5dvd : 5 ∣ m := (Nat.mem_primeFactors.mp h5).2.1
  obtain ⟨s, rfl⟩ := h5dvd
  have hk' : 2 * (5 * s) + 45 = 25 * k := hk
  omega
-- simp.AI include end: odd_branch_q1_eq_three_five_mem_mod25

theorem odd_branch_q1_eq_three_five_D_mod125 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) (h5 : (5 : ℕ) ∈ m.primeFactors) :
    (∑ r ∈ m.primeFactors, m / r) % 125 = 33 := by
  set D := ∑ r ∈ m.primeFactors, m / r with hD
  have h2 : 2 * D = 5 * m - 9 := by
    rw [hD]; exact odd_branch_q1_eq_three_D_linear m q1 q2 hMfac hsplit hq1eq
  have hm25 : m % 25 = 15 :=
    odd_branch_q1_eq_three_five_mem_mod25 m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit hq1eq h5
  have hdm : 25 * (m / 25) + m % 25 = m := Nat.div_add_mod m 25
  omega
