-- global product via chi4

-- simp.AI include begin: giuga_branch_jacobi_cofactor_eq_neg_one sha256=76e072e0a491234a1b90164b7c2588def01aeb6342830d710d95ae52ef767ce3
-- local quadratic-residue identity on a Giuga branch

-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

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
theorem dvd_div_add_four_of_deriv_eq_two_mul_sub_four (M p : ℕ)
    (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (hM2 : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : p ∣ M / p + 4 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpp.two_le
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have h4 : 4 ≤ 2 * M := by omega
  have h1 : (2 * M - 4) % p = (M / p) % p := by
    rw [← h]
    exact sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  have h2M : (2 * M) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd 2)
  have h3 : (2 * M - 4 + 4) % p = 0 := by
    rw [Nat.sub_add_cancel h4]; exact h2M
  have step : (M / p + 4) % p = ((2 * M - 4) + 4) % p := by
    rw [Nat.add_mod (M / p) 4 p, Nat.add_mod (2 * M - 4) 4 p, h1]
  have hfin : (M / p + 4) % p = 0 := step.trans h3
  exact Nat.dvd_of_mod_eq_zero hfin
-- simp.AI include end: dvd_div_add_four_of_deriv_eq_two_mul_sub_four

theorem giuga_branch_jacobi_cofactor_eq_neg_one
    (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    jacobiSym ((M / p : ℕ) : ℤ) p = jacobiSym (-1 : ℤ) p := by
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hpdivM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hpnot : ¬ p ∣ M / p := by
    intro hpc
    have hpmul : M = p * (M / p) := (Nat.mul_div_cancel' hpdivM).symm
    rcases hpc with ⟨k, hk⟩
    have hp2dvd : p * p ∣ M := by
      refine ⟨k, ?_⟩
      rw [hpmul, hk]
      ring
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp_prime hp2dvd
  have hdvd : p ∣ M / p + 4 :=
    dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h
  let c : ℕ := M / p
  let a : ℤ := -(c : ℤ)
  have hcast : ((c + 4 : ℕ) : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).2 (by simpa [c] using hdvd)
  have hzero : (c : ZMod p) + 4 = 0 := by
    simpa using hcast
  have hgoal : (2 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2 = 0 := by
    have heq : (2 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2
        = (c : ZMod p) + 4 := by
      dsimp [a]
      push_cast
      ring
    rw [heq]
    exact hzero
  have han : (a : ZMod p) ≠ 0 := by
    intro haz
    have hneg : (a : ZMod p) = -((c : ℕ) : ZMod p) := by
      dsimp [a]
      push_cast
      ring
    have hc0 : ((c : ℕ) : ZMod p) = 0 := by
      rw [hneg] at haz
      exact neg_eq_zero.mp haz
    have hpc : p ∣ c := (ZMod.natCast_eq_zero_iff _ _).1 hc0
    exact hpnot (by simpa [c] using hpc)
  have hlegendre_negc : legendreSym p a = 1 := by
    refine legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero (p := p) (a := a) han ?_ hgoal
    exact one_ne_zero
  have hmul_neg : legendreSym p (-1 : ℤ) * legendreSym p (c : ℤ) = 1 := by
    have haeq : (-1 : ℤ) * (c : ℤ) = a := by
      dsimp [a]
      ring
    rw [← legendreSym.mul, haeq]
    exact hlegendre_negc
  have hlegendre : legendreSym p (c : ℤ) = legendreSym p (-1 : ℤ) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul_neg with ⟨hL, hM⟩ | ⟨hL, hM⟩
    · rw [hL, hM]
    · rw [hL, hM]
  calc
    jacobiSym ((M / p : ℕ) : ℤ) p = legendreSym p ((M / p : ℕ) : ℤ) := by
      exact (jacobiSym.legendreSym.to_jacobiSym p ((M / p : ℕ) : ℤ)).symm
    _ = legendreSym p (c : ℤ) := by rfl
    _ = legendreSym p (-1 : ℤ) := hlegendre
    _ = jacobiSym (-1 : ℤ) p := by
      exact (jacobiSym.legendreSym.to_jacobiSym p (-1 : ℤ))
-- simp.AI include end: giuga_branch_jacobi_cofactor_eq_neg_one

theorem jacobiSym_neg_one_prime (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    jacobiSym (-1 : ℤ) p = if p % 4 = 3 then (-1 : ℤ) else 1 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hpmod2 : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | hoddp
    · exact absurd h2 hp2
    · exact hoddp
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hmod : (p % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4)]
      exact hpmod2
    have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
    interval_cases h : p % 4 <;> simp_all
  rw [← jacobiSym.legendreSym.to_jacobiSym p (-1 : ℤ)]
  rw [legendreSym.at_neg_one hp2]
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  rcases hp4 with h1 | h3
  · simp [hpmod2, h1]
  · simp [hpmod2, h3]

theorem giuga_branch_product_eq_neg_one_pow_card
    (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∏ p ∈ M.primeFactors, jacobiSym ((M / p : ℕ) : ℤ) p)
      = (-1 : ℤ) ^ (M.primeFactors.filter (fun p => p % 4 = 3)).card := by
  classical
  have hprime : ∀ p ∈ M.primeFactors, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hpnot2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    have h2mem : 2 ∈ M.primeFactors := by simpa [hp2] using hp
    have h2dvd : 2 ∣ M := Nat.dvd_of_mem_primeFactors h2mem
    rcases h2dvd with ⟨k, hk⟩
    rcases hodd with ⟨r, hr⟩
    omega
  have hfact : ∀ p ∈ M.primeFactors,
      jacobiSym ((M / p : ℕ) : ℤ) p =
        (if p % 4 = 3 then (-1 : ℤ) else 1) := by
    intro p hp
    rw [giuga_branch_jacobi_cofactor_eq_neg_one M p hM hodd hsq hp h]
    exact jacobiSym_neg_one_prime p (hprime p hp) (hpnot2 p hp)
  calc
    (∏ p ∈ M.primeFactors, jacobiSym ((M / p : ℕ) : ℤ) p)
        = ∏ p ∈ M.primeFactors, (if p % 4 = 3 then (-1 : ℤ) else 1) := by
            exact Finset.prod_congr rfl (fun p hp => hfact p hp)
    _ = (-1 : ℤ) ^ (M.primeFactors.filter (fun p => p % 4 = 3)).card := by
            rw [Finset.prod_ite (p := fun p => p % 4 = 3)
                 (f := fun _ => (-1 : ℤ)) (g := fun _ => (1 : ℤ))]
            simp [Finset.prod_const]
