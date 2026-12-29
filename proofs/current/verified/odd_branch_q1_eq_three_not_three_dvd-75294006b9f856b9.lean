import Mathlib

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

-- simp.AI include begin: not_sq_dvd_of_squarefree sha256=a34d1da1957d7c850e6abfde2411a45e0d6742f4836fa1a858668691ba6f1277
theorem not_sq_dvd_of_squarefree (N s : ℕ) (hsq : Squarefree N) (hs : 2 ≤ s) : ¬ (s ^ 2 ∣ N) := by
  intro hdvd
  have hss : s * s ∣ N := by simpa [pow_two] using hdvd
  have hunit : IsUnit s := hsq s hss
  have hs1 : s = 1 := by simpa using hunit
  omega
-- simp.AI include end: not_sq_dvd_of_squarefree

theorem odd_branch_q1_eq_three_not_three_dvd (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : (3 : ℕ) ∉ m.primeFactors := by
  intro h3mem
  have hcong := odd_branch_local_congruence_two_q1 m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit 3 h3mem
  rw [hq1eq] at hcong
  have hcong9 : (3 : ℕ) ∣ 9 + 2 * (m / 3) := by
    have h1 : (3 : ℕ) ^ 2 = 9 := by norm_num
    rwa [h1] at hcong
  have h9dvd_m : 3 ∣ m := (Nat.mem_primeFactors.mp h3mem).2.1
  obtain ⟨t, ht⟩ := hcong9
  have htge : 3 ≤ t := by omega
  have h2 : 3 ∣ 2 * (m / 3) := by
    refine ⟨t - 3, ?_⟩
    omega
  have hcop : Nat.Coprime 3 2 := by decide
  have h3dvd_m3 : 3 ∣ m / 3 := hcop.dvd_of_dvd_mul_left h2
  have hmul : 3 * (m / 3) = m := Nat.mul_div_cancel' h9dvd_m
  have hsq : (3 : ℕ) ^ 2 ∣ m := by
    obtain ⟨u, hu⟩ := h3dvd_m3
    refine ⟨u, ?_⟩
    rw [hu] at hmul
    calc m = 3 * (3 * u) := hmul.symm
      _ = (3 : ℕ) ^ 2 * u := by ring
  exact (not_sq_dvd_of_squarefree m 3 hsqm (by norm_num)) hsq
