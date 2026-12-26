def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- a squarefree derivative 2-cycle yields Erdos307 with no coprimality hypothesis

-- simp.AI include begin: erdos307_of_cycle sha256=86dc7307f02353e1a51f647ccacc3996f67fb4c7c1af9b78d960a95555ca2f97
-- erdos307_of_cycle: the converse reduction, from a coprime squarefree derivative 2-cycle to Erdos307

-- simp.AI include begin: erdos307_of_prime_cycle sha256=93cdd354f193fa39bbf85e91955703dc4664239e9ccc8a2d0631d9a3ebd9a025
theorem erdos307_of_prime_cycle (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hnumP : (∑ p ∈ P, ((∏ r ∈ P, r) / p : ℕ)) = (∏ q ∈ Q, q))
    (hnumQ : (∑ q ∈ Q, ((∏ r ∈ Q, r) / q : ℕ)) = (∏ p ∈ P, p)) :
    ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := by
  classical
  refine ⟨P, Q, hP, hQ, ?_⟩
  let MP : ℕ := ∏ r ∈ P, r
  let MQ : ℕ := ∏ r ∈ Q, r
  have hMPpos : 0 < MP := by
    dsimp [MP]
    exact Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hMQpos : 0 < MQ := by
    dsimp [MQ]
    exact Finset.prod_pos (fun r hr => (hQ r hr).pos)
  have hsumP : (∑ p ∈ P, (p : ℚ)⁻¹) =
      (∑ p ∈ P, ((MP / p : ℕ) : ℚ)) / (MP : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_prime : Nat.Prime p := hP p hp
    have hp_dvd : p ∣ MP := by
      dsimp [MP]
      exact Finset.dvd_prod_of_mem (fun x => x) hp
    have hmul : MP = p * (MP / p) := (Nat.mul_div_cancel' hp_dvd).symm
    have hposquot : 0 < MP / p := Nat.div_pos (Nat.le_of_dvd hMPpos hp_dvd) hp_prime.pos
    have hcast : (MP : ℚ) = (p : ℚ) * ((MP / p : ℕ) : ℚ) := by exact_mod_cast hmul
    rw [hcast]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hk0 : ((MP / p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hposquot)
    field_simp [hp0, hk0]
  have hsumQ : (∑ q ∈ Q, (q : ℚ)⁻¹) =
      (∑ q ∈ Q, ((MQ / q : ℕ) : ℚ)) / (MQ : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q hq
    have hq_prime : Nat.Prime q := hQ q hq
    have hq_dvd : q ∣ MQ := by
      dsimp [MQ]
      exact Finset.dvd_prod_of_mem (fun x => x) hq
    have hmul : MQ = q * (MQ / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hposquot : 0 < MQ / q := Nat.div_pos (Nat.le_of_dvd hMQpos hq_dvd) hq_prime.pos
    have hcast : (MQ : ℚ) = (q : ℚ) * ((MQ / q : ℕ) : ℚ) := by exact_mod_cast hmul
    rw [hcast]
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_prime.ne_zero
    have hk0 : ((MQ / q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hposquot)
    field_simp [hq0, hk0]
  have hMP0q : (MP : ℚ) ≠ 0 := by exact_mod_cast hMPpos.ne'
  have hMQ0q : (MQ : ℚ) ≠ 0 := by exact_mod_cast hMQpos.ne'
  have hnumPq : (∑ p ∈ P, ((MP / p : ℕ) : ℚ)) = (MQ : ℚ) := by
    have hnat : (∑ p ∈ P, ((MP / p : ℕ) : ℚ)) = (∑ p ∈ P, ((∏ r ∈ P, r) / p : ℕ) : ℚ) := by
      dsimp [MP]
    rw [hnat]
    exact_mod_cast hnumP
  have hnumQq : (∑ q ∈ Q, ((MQ / q : ℕ) : ℚ)) = (MP : ℚ) := by
    have hnat : (∑ q ∈ Q, ((MQ / q : ℕ) : ℚ)) = (∑ q ∈ Q, ((∏ r ∈ Q, r) / q : ℕ) : ℚ) := by
      dsimp [MQ]
    rw [hnat]
    exact_mod_cast hnumQ
  rw [hsumP, hsumQ, hnumPq, hnumQq]
  field_simp [hMP0q, hMQ0q]
-- simp.AI include end: erdos307_of_prime_cycle

theorem erdos307_of_cycle
    (h : ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) :
    ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := by
  obtain ⟨M, N, -, -, -, hsqM, hsqN, hMN, hNM⟩ := h
  have hPM : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hQN : ∀ q ∈ N.primeFactors, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hprodM : (∏ p ∈ M.primeFactors, p) = M := Nat.prod_primeFactors_of_squarefree hsqM
  have hprodN : (∏ q ∈ N.primeFactors, q) = N := Nat.prod_primeFactors_of_squarefree hsqN
  refine erdos307_of_prime_cycle M.primeFactors N.primeFactors hPM hQN ?_ ?_
  · rw [hprodM, hprodN]
    exact hMN
  · rw [hprodN, hprodM]
    exact hNM
-- simp.AI include end: erdos307_of_cycle

-- simp.AI include begin: cycle_coprime_of_squarefree sha256=19ce0bc421dc47ddad26a51b27f9a28c711931db355e904d47daa09a681e652c
-- coprimality is forced by the two cycle equations plus squarefreeness of one side

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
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

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime
theorem cycle_coprime_of_squarefree (M N : ℕ) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : Nat.Coprime M N := by
  by_contra h
  have hg : Nat.gcd M N ≠ 1 := fun h1 => h (Nat.coprime_iff_gcd_eq_one.mpr h1)
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_left M N)
  have hpN : p ∣ N := dvd_trans hpg (Nat.gcd_dvd_right M N)
  have hmemN : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpN, hsqN.ne_zero⟩
  have hcong : M % p = (N / p) % p := cycle_congruence_mod_prime N M p hsqN hNM.symm hmemN
  have hdvd : p ∣ N / p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hcong]
    exact Nat.mod_eq_zero_of_dvd hpM
  have hsq : p * p ∣ N := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hsplit : N = p * (N / p) := (Nat.mul_div_cancel' hpN).symm
    rw [hsplit, hk, mul_assoc]
  exact (Nat.squarefree_iff_prime_squarefree.mp hsqN) p hp hsq
-- simp.AI include end: cycle_coprime_of_squarefree
theorem erdos307_of_bare_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : Erdos307 :=
  erdos307_of_cycle ⟨M, N, hM, hN, cycle_coprime_of_squarefree M N hsqN hMN hNM, hsqM, hsqN, hMN, hNM⟩
