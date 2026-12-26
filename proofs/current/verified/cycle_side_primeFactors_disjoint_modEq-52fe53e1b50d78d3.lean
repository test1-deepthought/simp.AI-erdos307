import Mathlib

-- moved below the included dependency

-- simp.AI include begin: cycle_coupled_congruences sha256=5719f508f39ce345c1123e81b5188ac48a37cc7fd53eba8f5da04378eb97e6cc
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

theorem cycle_coupled_congruences (M N : ℕ) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∀ q ∈ M.primeFactors, Nat.ModEq q N (M / q)) ∧
    (∀ p ∈ N.primeFactors, Nat.ModEq p M (N / p)) := by
  constructor
  · intro q hq
    exact cycle_congruence_mod_prime M N q hsqM hMN.symm hq
  · intro p hp
    exact cycle_congruence_mod_prime N M p hsqN hNM.symm hp
-- simp.AI include end: cycle_coupled_congruences

theorem cycle_side_primeFactors_disjoint_modEq (M N : ℕ) (hsqM : Squarefree M)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcop : Nat.Coprime M N) :
    ∀ r ∈ M.primeFactors, ∀ s ∈ N.primeFactors,
      r ≠ s ∧ Nat.ModEq r N (M / r) ∧ Nat.ModEq s M (N / s) := by
  intro r hr s hs
  obtain ⟨h1, h2⟩ := cycle_coupled_congruences M N hsqM hsqN hMN hNM
  have hdisj : Disjoint M.primeFactors N.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpM hpN
    have hdM : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    have hdN : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
    have hg : Nat.gcd M N = 1 := hcop
    have hdvd : p ∣ Nat.gcd M N := Nat.dvd_gcd hdM hdN
    rw [hg] at hdvd
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpM).two_le
    have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hne : r ≠ s := by
    intro h
    subst h
    exact Finset.disjoint_left.mp hdisj hr hs
  exact ⟨hne, h1 r hr, h2 s hs⟩