import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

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

-- simp.AI include begin: cycle_card_ge_three_and_not_two sha256=1bb4454d83fb62bcdc5a2c6cfdbd58b2ab42eadd09b4580dff2b035956b5d2e9
-- structure placeholder removed below

-- simp.AI include begin: cycle_side_card_ge_two sha256=699c252bcfedecbeceafe01bb5ae62f75e955216a7cf4d3776e0e437a9d1c60c
theorem cycle_side_card_ge_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    2 ≤ M.primeFactors.card := by
  by_contra hlt
  have hpos : 1 ≤ M.primeFactors.card := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hcard : M.primeFactors.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hprod : M = p := by
    have h := Nat.prod_primeFactors_of_squarefree hsqM
    rw [hp, Finset.prod_singleton] at h
    exact h.symm
  have hp' : Nat.Prime p := by
    have hmem : p ∈ M.primeFactors := by rw [hp]; simp
    exact Nat.prime_of_mem_primeFactors hmem
  have hsum : (∑ q ∈ M.primeFactors, M / q) = 1 := by
    rw [hp, Finset.sum_singleton, hprod]
    exact Nat.div_self hp'.pos
  omega
-- simp.AI include end: cycle_side_card_ge_two

-- simp.AI include begin: four_not_dvd_of_squarefree sha256=fee35c253a94b2f0597a5436605faa17b9eb744e4d1dce7ea396fbe2969d1db1
theorem four_not_dvd_of_squarefree (M : ℕ) (hsq : Squarefree M) : ¬ (4 ∣ M) := by
  intro h
  have h2 : (2 : ℕ) * 2 ∣ M := by simpa using h
  have hu : IsUnit (2 : ℕ) := hsq 2 h2
  have h3 : (2 : ℕ) = 1 := by simpa using hu
  omega
-- simp.AI include end: four_not_dvd_of_squarefree

theorem cycle_card_ge_three_and_not_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    M.primeFactors.card ≠ 1 ∧ N.primeFactors.card ≠ 1 ∧ M ≠ 2 ∧ N ≠ 2 ∧ ¬ (4 ∣ M) ∧ ¬ (4 ∣ N) := by
  have hcM : 2 ≤ M.primeFactors.card := cycle_side_card_ge_two M N hM hN hsqM hMN
  have hcN : 2 ≤ N.primeFactors.card := cycle_side_card_ge_two N M hN hM hsqN hNM
  have hM2 : M ≠ 2 := by
    intro h
    subst h
    have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    have hsum : (∑ p ∈ (2 : ℕ).primeFactors, 2 / p) = 1 := by rw [hpf]; simp
    rw [hsum] at hMN
    omega
  have hN2 : N ≠ 2 := by
    intro h
    subst h
    have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    have hsum : (∑ q ∈ (2 : ℕ).primeFactors, 2 / q) = 1 := by rw [hpf]; simp
    rw [hsum] at hNM
    omega
  refine ⟨?_, ?_, hM2, hN2, four_not_dvd_of_squarefree M hsqM, four_not_dvd_of_squarefree N hsqN⟩
  · omega
  · omega
-- simp.AI include end: cycle_card_ge_three_and_not_two


set_option autoImplicit false in
theorem simp_discovery_e374b506632ffca835f21a8a : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcard : M.primeFactors.card = 5) (hS : 1 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹), N ≠ 2 := by
  have localFact0 := @cycle_coprime_of_squarefree
  have localFact1 := @cycle_card_ge_three_and_not_two
  intros
  first | (solve_by_elim; done) | (simp_all; done) | (omega; done) | (linarith; done) | grind only
