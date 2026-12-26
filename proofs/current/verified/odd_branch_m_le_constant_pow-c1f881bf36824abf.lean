-- dependencies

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

-- simp.AI include begin: odd_branch_prime_le_constant sha256=b14dfc82324fd60c2ad6324bce03a724dadbebc9a6513a1bf36b59514aaa6469
-- dependencies

-- simp.AI include begin: odd_branch_least_prime_mul_dvd_correct sha256=180f0e9a432d2b93f4a6136e8ca5e298e2d7e8bbbea80ac77e41ecb31863b7b1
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

theorem odd_branch_least_prime_mul_dvd_correct (m q1 q2 r : ℕ)
    (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hMeq : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s))
    (hr : r ∈ m.primeFactors) :
    r ∣ q2 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) := by
  set D := ∑ s ∈ m.primeFactors, m / s with hDdef
  have hsplitD : q1 * q2 = m + 2 * D := by simpa [hDdef] using hsplit
  have hr_dvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hrm : (m : ZMod r) = 0 := by
    exact (ZMod.natCast_eq_zero_iff m r).mpr hr_dvd
  have heq_nat : (q1 : ZMod r) + (q2 : ZMod r) = 0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod r)) hMeq
    push_cast at h
    simpa [hrm] using h
  have hprod_nat : (q1 : ZMod r) * (q2 : ZMod r) = 2 * (D : ZMod r) := by
    have h := congrArg (fun x : ℕ => (x : ZMod r)) hsplitD
    push_cast at h
    simpa [hrm] using h
  have hzero : (q2 : ZMod r) ^ 2 + 2 * (D : ZMod r) = 0 := by
    linear_combination -hprod_nat + (q2 : ZMod r) * heq_nat
  have hcast : ((q2 ^ 2 + 2 * D : ℕ) : ZMod r) = 0 := by
    push_cast
    exact hzero
  have hdvd : r ∣ q2 ^ 2 + 2 * D :=
    (ZMod.natCast_eq_zero_iff (q2 ^ 2 + 2 * D) r).mp hcast
  simpa [hDdef] using hdvd
-- simp.AI include end: odd_branch_least_prime_mul_dvd_correct
theorem odd_branch_prime_le_constant (m q1 q2 r : ℕ)
    (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hMeq : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s))
    (hr : r ∈ m.primeFactors) :
    r ≤ q2 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) := by
  set D := ∑ s ∈ m.primeFactors, m / s with hDdef
  have hsplitD : q1 * q2 = m + 2 * D := by simpa [hDdef] using hsplit
  have hdvd : r ∣ q2 ^ 2 + 2 * D := by
    have h := odd_branch_least_prime_mul_dvd_correct m q1 q2 r hm hsqm hq1 hq2 hMeq hsplit hr
    simpa [hDdef] using h
  have hq2pos : 0 < q2 := hq2.pos
  have hpos : 0 < q2 ^ 2 + 2 * D := by
    have : 0 < q2 ^ 2 := pow_pos hq2pos 2
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  simpa [hDdef] using hle
-- simp.AI include end: odd_branch_prime_le_constant
theorem odd_branch_m_le_constant_pow (m q1 q2 : ℕ)
    (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hMeq : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    m ≤ (q2 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s)) ^ m.primeFactors.card := by
  set D := ∑ s ∈ m.primeFactors, m / s with hDdef
  have hApos : 0 < q2 ^ 2 + 2 * D := by
    have : 0 < q2 ^ 2 := pow_pos hq2.pos 2
    omega
  have hprod : m = ∏ p ∈ m.primeFactors, p := prod_primeFactors_squarefree m hsqm
  have hle : ∀ p ∈ m.primeFactors, p ≤ q2 ^ 2 + 2 * D := by
    intro p hp
    have h := odd_branch_prime_le_constant m q1 q2 p hm hsqm hq1 hq2 hMeq hsplit hp
    simpa [hDdef] using h
  calc
    m = ∏ p ∈ m.primeFactors, p := hprod
    _ ≤ ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * D) := by
      exact Finset.prod_le_prod (fun p hp => hle p hp)
    _ = (q2 ^ 2 + 2 * D) ^ m.primeFactors.card := by simp
