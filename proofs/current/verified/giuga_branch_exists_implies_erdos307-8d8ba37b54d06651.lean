import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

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

-- simp.AI include begin: giuga_branch_exists_implies_cycle sha256=e8ddd046def47a3a19dea81c778bbc27c6c783eec04b75168df0a0009de48554
-- simp.AI include begin: giuga_existence_implies_cycle sha256=27c4b4e10ee725552fb135f2d7834d587f3877705d031536385c8d4900b630da
theorem giuga_existence_implies_cycle (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hprime : Nat.Prime (M - 2)) (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∃ M' N : ℕ, 2 ≤ M' ∧ 2 ≤ N ∧ Nat.Coprime M' N ∧ Squarefree M' ∧ Squarefree N ∧
      (∑ p ∈ M'.primeFactors, M' / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M' := by
  have hP2 : 2 ≤ M - 2 := hprime.two_le
  have hPne0 : M - 2 ≠ 0 := hprime.ne_zero
  have hM4 : 4 ≤ M := by omega
  have hPne2 : (2 : ℕ) ≠ M - 2 := by
    intro h
    have hM4' : M = 4 := by omega
    obtain ⟨k, hk⟩ := hodd
    omega
  have hNm : 2 * M - 4 = 2 * (M - 2) := by
    rw [Nat.mul_sub_left_distrib]
  have sqprime : ∀ p : ℕ, Nat.Prime p → Squarefree p := by
    intro p hp
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · have hx2 : 2 ≤ x := hx.two_le
      have h4 : 4 ≤ x * x := by
        have := Nat.mul_le_mul hx2 hx2
        simpa using this
      omega
    · have hxd : x ∣ p := by
        rw [← h2]; exact ⟨x, rfl⟩
      rcases (Nat.dvd_prime hp).mp hxd with hx1 | hxp
      · have hx2 : 2 ≤ x := hx.two_le
        omega
      · have h1x : 1 < x := by have := hx.two_le; omega
        have hxpos : 0 < x := by omega
        have hxx : x < x * x := by
          have := (Nat.mul_lt_mul_left hxpos).mpr h1x
          simpa using this
        have hxlt : x < p := by rw [← h2]; exact hxx
        omega
  refine ⟨M, 2 * M - 4, hM, ?_, ?_, hsq, ?_, ?_, ?_⟩
  · omega
  · rw [hNm]
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_right.mpr hodd
    · exact (Nat.coprime_self_sub_right hM).mpr (Nat.coprime_two_right.mpr hodd)
  · rw [hNm, Nat.squarefree_mul_iff]
    refine ⟨?_, sqprime 2 Nat.prime_two, sqprime (M - 2) hprime⟩
    exact (Nat.coprime_primes Nat.prime_two hprime).mpr hPne2
  · exact hderiv
  · rw [hNm]
    have hpf : (2 * (M - 2)).primeFactors = {2, M - 2} := by
      rw [Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) hPne0,
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors hprime]
      ext x; simp
    rw [hpf, Finset.sum_pair hPne2]
    have hd1 : (2 * (M - 2)) / 2 = M - 2 := by
      rw [mul_comm]; exact Nat.mul_div_cancel (M - 2) (by norm_num)
    have hd2 : (2 * (M - 2)) / (M - 2) = 2 := by
      rw [mul_comm]; exact Nat.mul_div_cancel_left 2 hprime.pos
    rw [hd1, hd2]
    omega
-- simp.AI include end: giuga_existence_implies_cycle

theorem giuga_branch_exists_implies_cycle :
    (∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
      (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) →
    ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := by
  rintro ⟨M, hM, hodd, hsq, hprime, hderiv⟩
  exact giuga_existence_implies_cycle M hM hodd hsq hprime hderiv
-- simp.AI include end: giuga_branch_exists_implies_cycle


set_option autoImplicit false in
theorem giuga_branch_exists_implies_erdos307 :
    (∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
      (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) →
    ∃ P Q : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := by
  have localFact0 := @erdos307_of_cycle
  have localFact1 := @giuga_branch_exists_implies_cycle
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
