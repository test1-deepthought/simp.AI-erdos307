import Mathlib

-- simp.AI include begin: odd_branch_general_lift sha256=0454b8470a74a932244fbc5e5f46b3bcc343029f40db90db3e9113896624c946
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

theorem odd_branch_general_lift (m q1 q2 p : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors) :
    p ^ 2 ∣ 2 * m + q1 ^ 2 * p := by
  have hcong : p ∣ q1 ^ 2 + 2 * (m / p) :=
    odd_branch_local_congruence_two_q1 m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit p hp
  obtain ⟨k, hk⟩ := hcong
  have hp_dvd : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hpm : p * (m / p) = m := Nat.mul_div_cancel' hp_dvd
  refine ⟨k, ?_⟩
  calc
    2 * m + q1 ^ 2 * p = 2 * (p * (m / p)) + q1 ^ 2 * p := by rw [hpm]
    _ = p * (q1 ^ 2 + 2 * (m / p)) := by ring
    _ = p * (p * k) := by rw [hk]
    _ = p ^ 2 * k := by ring
-- simp.AI include end: odd_branch_general_lift

theorem odd_branch_general_lift_q2 (m q1 q2 p : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors) :
    p ^ 2 ∣ 2 * m + q2 ^ 2 * p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd_m : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hpm : p * (m / p) = m := Nat.mul_div_cancel' hp_dvd_m
  have hcong1 : p ∣ q1 ^ 2 + 2 * (m / p) :=
    odd_branch_local_congruence_two_q1 m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit p hp
  have hpsum : p ∣ q1 + q2 := by
    rw [hMfac]
    simpa [mul_comm] using dvd_mul_of_dvd_right hp_dvd_m 2
  have hpsum' : p ∣ q2 + q1 := by
    simpa [add_comm] using hpsum
  have hdiff_int : ((p : ℤ) ∣ (q2 : ℤ) ^ 2 - (q1 : ℤ) ^ 2) := by
    have hd : (p : ℤ) ∣ (q2 : ℤ) + (q1 : ℤ) := by
      have := hpsum'
      exact_mod_cast this
    have hfac : (q2 : ℤ) ^ 2 - (q1 : ℤ) ^ 2 = ((q2 : ℤ) + (q1 : ℤ)) * ((q2 : ℤ) - (q1 : ℤ)) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hd _
  have hcong1_int : (p : ℤ) ∣ (q1 : ℤ) ^ 2 + 2 * ((m / p : ℕ) : ℤ) := by
    exact_mod_cast hcong1
  have hcong2_int : (p : ℤ) ∣ (q2 : ℤ) ^ 2 + 2 * ((m / p : ℕ) : ℤ) := by
    have hsum := dvd_add hdiff_int hcong1_int
    convert hsum using 1
    ring
  have hcong2 : p ∣ q2 ^ 2 + 2 * (m / p) := by
    exact_mod_cast hcong2_int
  have h2m : 2 * m = p * (2 * (m / p)) := by
    calc
      2 * m = 2 * (p * (m / p)) := by rw [hpm]
      _ = p * (2 * (m / p)) := by ring
  have hfactor : 2 * m + q2 ^ 2 * p = p * (q2 ^ 2 + 2 * (m / p)) := by
    rw [h2m]
    ring
  obtain ⟨k, hk⟩ := hcong2
  refine ⟨k, ?_⟩
  rw [hfactor, hk]
  ring
