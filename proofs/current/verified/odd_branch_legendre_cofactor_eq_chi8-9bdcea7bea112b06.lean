-- simp.AI include begin: odd_branch_legendre_cofactor_eq_neg_two sha256=173061cfa847a74ac07942ce16cee7d2790acb000506d7e31cdfb53c7bbbc48e
-- simp.AI include begin: odd_branch_legendre_neg_two_cofactor sha256=fbb85be22e6ed863a3be6fa8dd7844151e73d81350bbda6270a7bd6953b53731
-- simp.AI include begin: odd_branch_prime_dvd_q1_square_plus_twice_cofactor sha256=ffc3d0a8ecc361702614b2bd35d8abaf3b47a1455505ce23f70e9097e6374330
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
-- simp.AI include end: odd_branch_prime_dvd_q1_square_plus_twice_cofactor

theorem odd_branch_legendre_neg_two_cofactor
    (m q1 q2 p : ℕ) [Fact (Nat.Prime p)] (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors)
    (hq1cop : Nat.Coprime q1 m) :
    legendreSym p (-2 * ((m / p : ℕ) : ℤ)) = 1 := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hpdiv : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  let c : ℕ := m / p
  have hcong : p ∣ q1 ^ 2 + 2 * c := by
    simpa [c] using
      (odd_branch_prime_dvd_q1_square_plus_twice_cofactor m q1 q2 p hsqm hsum hsplit hp)
  let a : ℤ := -2 * (c : ℤ)
  have hcast : ((q1 ^ 2 + 2 * c : ℕ) : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).2 hcong
  have hcast' : (q1 : ZMod p) ^ 2 + 2 * (c : ZMod p) = 0 := by
    simpa using hcast
  have ha_cast : (a : ZMod p) = -2 * (c : ZMod p) := by
    dsimp [a]
    push_cast
    ring
  have hxy : (q1 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2 = 0 := by
    have hgoal_eq : (q1 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2
        = (q1 : ZMod p) ^ 2 + 2 * ((m / p : ℕ) : ZMod p) := by
      rw [ha_cast]
      ring
    rw [hgoal_eq]
    exact hcast'
  have ha : (a : ZMod p) ≠ 0 := by
    intro hzero
    have hsq : (q1 : ZMod p) ^ 2 = 0 := by
      simpa [hzero] using hxy
    have hsqcast : ((q1 ^ 2 : ℕ) : ZMod p) = 0 := by
      simpa using hsq
    have hp_dvd_q1_sq : p ∣ q1 ^ 2 := (ZMod.natCast_eq_zero_iff _ _).1 hsqcast
    have hp_dvd_q1 : p ∣ q1 := by
      have hq : p ∣ q1 * q1 := by simpa [pow_two] using hp_dvd_q1_sq
      rcases hp_prime.dvd_mul.mp hq with h | h
      · exact h
      · exact h
    have hpgcd : p ∣ Nat.gcd q1 m := Nat.dvd_gcd hp_dvd_q1 hpdiv
    rw [hq1cop] at hpgcd
    exact hp_prime.ne_one (Nat.dvd_one.mp hpgcd)
  have hy : (1 : ZMod p) ≠ 0 := one_ne_zero
  exact legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero (p := p) (a := a) ha hy hxy
-- simp.AI include end: odd_branch_legendre_neg_two_cofactor

theorem odd_branch_legendre_cofactor_eq_neg_two
    (m q1 q2 p : ℕ) [Fact (Nat.Prime p)] (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors)
    (hq1cop : Nat.Coprime q1 m) :
    legendreSym p ((m / p : ℕ) : ℤ) = legendreSym p (-2 : ℤ) := by
  let c : ℕ := m / p
  have hlocal : legendreSym p (-2 * (c : ℤ)) = 1 := by
    simpa [c] using
      (odd_branch_legendre_neg_two_cofactor m q1 q2 p hsqm hsum hsplit hp hq1cop)
  have hmul : legendreSym p (-2 : ℤ) * legendreSym p (c : ℤ) = 1 := by
    rw [← legendreSym.mul]
    exact hlocal
  change legendreSym p ((c : ℕ) : ℤ) = legendreSym p (-2 : ℤ)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hL, hM⟩ | ⟨hL, hM⟩
  · rw [hL, hM]
  · rw [hL, hM]
-- simp.AI include end: odd_branch_legendre_cofactor_eq_neg_two

theorem odd_branch_legendre_cofactor_eq_chi8
    (m q1 q2 p : ℕ) [Fact (Nat.Prime p)] (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors)
    (hq1cop : Nat.Coprime q1 m)
    (hp2 : p ≠ 2) :
    legendreSym p ((m / p : ℕ) : ℤ) = ZMod.χ₈' (p : ZMod 8) := by
  rw [odd_branch_legendre_cofactor_eq_neg_two m q1 q2 p hsqm hsum hsplit hp hq1cop]
  exact legendreSym.at_neg_two hp2
