-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors

-- simp.AI include begin: t_one_arm_congruence sha256=64eb128053592be72b4852077c6fde0ae7d06519c3ed05e9027cbdc1974e2cad
-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem t_one_arm_congruence (m : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1) :
    ∀ q ∈ m.primeFactors, q ∣ (m / q + 1) := by
  intro q hq
  have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
  have hqdvd : q ∣ m := (Nat.mem_primeFactors.mp hq).2.1
  have hq2 : 2 ≤ q := hqprime.two_le
  obtain ⟨k, hk⟩ := hqdvd
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, Nat.mul_zero] at hk
      omega
    · exact hpos
  obtain ⟨t, ht⟩ : ∃ t, 2 * k = t + 1 := ⟨2 * k - 1, by omega⟩
  have hmul : 2 * m = q * t + q := by
    rw [hk]
    calc 2 * (q * k) = q * (2 * k) := by ring
      _ = q * (t + 1) := by rw [← ht]
      _ = q * t + q := by ring
  have hkey : (2 * m - 1) % q = q - 1 := by
    have hsub : 2 * m - 1 = q * t + (q - 1) := by
      have h1 : q * t + (q - 1) = q * t + q - 1 := by omega
      rw [h1, ← hmul]
    rw [hsub, Nat.add_comm (q * t) (q - 1), Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hsum := sum_div_mod_prime_of_mem_primeFactors m q hsq hq
  rw [hderiv] at hsum
  have hmq : (m / q) % q = q - 1 := by rw [← hsum, hkey]
  have hdiv := Nat.div_add_mod (m / q) q
  rw [hmq] at hdiv
  refine ⟨(m / q) / q + 1, ?_⟩
  have hadd : m / q + 1 = q * ((m / q) / q) + q := by omega
  rw [hadd, Nat.mul_add, Nat.mul_one]
-- simp.AI include end: t_one_arm_congruence

-- simp.AI include begin: t_one_arm_prime_sq_dvd sha256=9b4959ac7a6628e5ae5e100285bb3d785d5cdf9852c727ab6172226d51323a9e
theorem t_one_arm_prime_sq_dvd (m q : ℕ) (hsq : Squarefree m) (hq : q ∈ m.primeFactors)
    (hcong : ∀ r ∈ m.primeFactors, r ∣ (m / r + 1)) :
    q * q ∣ m + q := by
  obtain ⟨c, hc⟩ := hcong q hq
  have hqdvd : q ∣ m := (Nat.mem_primeFactors.mp hq).2.1
  have hmulq : q * (m / q) = m := Nat.mul_div_cancel' hqdvd
  refine ⟨c, ?_⟩
  have h1 : m + q = q * (m / q + 1) := by
    rw [Nat.mul_add, hmulq, Nat.mul_one]
  rw [h1, hc]
  ring
-- simp.AI include end: t_one_arm_prime_sq_dvd

theorem t_one_arm_m_mod_nine (m : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1) (h3 : 3 ∣ m) :
    m % 9 = 6 := by
  have h3mem : (3 : ℕ) ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, h3, by omega⟩
  have hcong := t_one_arm_congruence m hm hsq hderiv
  have h9 := t_one_arm_prime_sq_dvd m 3 hsq h3mem hcong
  obtain ⟨c, hc⟩ := h9
  norm_num at hc
  omega
