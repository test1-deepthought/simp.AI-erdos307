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

theorem odd_branch_prime_dvd_q1_square_plus_twice_cofactor
    (m q1 q2 p : ℕ) (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors) :
    p ∣ q1 ^ 2 + 2 * (m / p) := by
  have hpdiv : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hpdiv
  have hDmod : (∑ r ∈ m.primeFactors, m / r) % p = (m / p) % p :=
    sum_div_mod_prime_of_mem_primeFactors m p hsqm hp
  have hprod : (q1 * q2) % p = (2 * (m / p)) % p := by
    rw [hsplit, Nat.add_mod, hm0, Nat.zero_add]
    simp [Nat.mul_mod, hDmod]
  have hsumprod : q1 * q2 + q1 ^ 2 = 2 * m * q1 := by
    calc q1 * q2 + q1 ^ 2 = q1 * (q2 + q1) := by ring
      _ = q1 * (2 * m) := by rw [add_comm q2 q1, hsum]
      _ = 2 * m * q1 := by ring
  have hpdiv2 : p ∣ 2 * m * q1 := by
    rcases hpdiv with ⟨k, hk⟩
    exact ⟨2 * k * q1, by rw [hk]; ring⟩
  have hzero : (q1 * q2 + q1 ^ 2) % p = 0 := by
    rw [hsumprod]
    exact Nat.mod_eq_zero_of_dvd hpdiv2
  have hmodadd : (q1 * q2 + q1 ^ 2) % p
      = (2 * (m / p) + q1 ^ 2) % p := by
    rw [Nat.add_mod, hprod, ← Nat.add_mod]
  have hzero2 : (2 * (m / p) + q1 ^ 2) % p = 0 := by
    rw [← hmodadd, hzero]
  have hswap : (q1 ^ 2 + 2 * (m / p)) % p = 0 := by
    rw [Nat.add_comm]
    exact hzero2
  exact Nat.dvd_of_mod_eq_zero hswap
