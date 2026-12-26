import Mathlib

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

theorem odd_branch_q1_q2_coupled_dvd (m q1 q2 : ℕ) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) (p : ℕ) (hp : p ∈ m.primeFactors) (hpg : Nat.Prime p) : p ∣ (q1 ^ 2 + 2 * (m / p)) * (q2 ^ 2 + 2 * (m / p)) := by
  have h1 : p ∣ q1 ^ 2 + 2 * (m / p) := odd_branch_q1_sq_mod_m m q1 q2 hsum hprod p hp hpg
  have hsum' : q2 + q1 = 2 * m := by omega
  have hprod' : q2 * q1 = m + 2 * (∑ s ∈ m.primeFactors, m / s) := by rw [mul_comm]; exact hprod
  have h2 : p ∣ q2 ^ 2 + 2 * (m / p) := odd_branch_q1_sq_mod_m m q2 q1 hsum' hprod' p hp hpg
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨p * a * b, ?_⟩
  rw [ha, hb]
  ring