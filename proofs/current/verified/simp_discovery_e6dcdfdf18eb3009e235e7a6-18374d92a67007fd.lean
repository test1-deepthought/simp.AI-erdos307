import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: side_ne_of_cycle sha256=6f48df8e2900497aa1006e3074f6a5f073efbfbb6138c8809a7dade4af3f441c
theorem side_ne_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ≠ N := by
  intro hEq
  subst hEq
  have h1 : M = 1 := hcop.eq_one_of_dvd (dvd_refl M)
  omega
-- simp.AI include end: side_ne_of_cycle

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


set_option autoImplicit false in
theorem simp_discovery_e6dcdfdf18eb3009e235e7a6 : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hMsq : Squarefree M) (hNsq : Squarefree N) (hModd : Odd M) (hNodd : Odd N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (h2M : (∑ p ∈ M.primeFactors, M / p) % 4 = 2), M ≠ N := by
  have localFact0 := @side_ne_of_cycle
  have localFact1 := @cycle_coprime_of_squarefree
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
