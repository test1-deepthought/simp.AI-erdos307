-- simp.AI include begin: cycle_largest_prime_congruence_pair sha256=42d0d93593d61eb0a2c537daf67eb67837a5036c7a2158032157a99639218a7a
-- assemble pair from single-sided congruence

-- simp.AI include begin: cycle_largest_prime_congruence_single sha256=40005faad7739aaf1ebbf6d62cdcea0f4b5da499a6009afc3c2931e87ca6bcd0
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

theorem cycle_largest_prime_congruence_single (M N S : ℕ) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hS : S ∈ M.primeFactors) (hSle : M / S ≤ N) : S ∣ N - M / S := by
  have hmod : Nat.ModEq S N (M / S) := cycle_congruence_mod_prime M N S hsqM hMN.symm hS
  have hint : (S : ℤ) ∣ (((M / S : ℕ)) : ℤ) - (N : ℤ) := hmod.dvd
  have hsub : (((M / S : ℕ)) : ℤ) - (N : ℤ) = -(((N - M / S : ℕ)) : ℤ) := by
    rw [Nat.cast_sub hSle]
    ring
  rw [hsub] at hint
  have hint2 : (S : ℤ) ∣ (((N - M / S : ℕ)) : ℤ) := by
    simpa using hint.neg_right
  exact Int.natCast_dvd_natCast.mp hint2
-- simp.AI include end: cycle_largest_prime_congruence_single

theorem cycle_largest_prime_congruence_pair (M N S T : ℕ) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hS : S ∈ M.primeFactors) (hT : T ∈ N.primeFactors) (hSle : M / S ≤ N) (hTle : N / T ≤ M) : S ∣ N - M / S ∧ T ∣ M - N / T := by
  constructor
  · exact cycle_largest_prime_congruence_single M N S hsqM hMN hS hSle
  · exact cycle_largest_prime_congruence_single N M T hsqN hNM hT hTle
-- simp.AI include end: cycle_largest_prime_congruence_pair

theorem largest_prime_square_free_reduction (M N S T : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hcop : Nat.Coprime M N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hS : S ∈ M.primeFactors) (hSmax : ∀ p ∈ M.primeFactors, p ≤ S) (hT : T ∈ N.primeFactors) (hTmax : ∀ q ∈ N.primeFactors, q ≤ T) : S ∣ N - M / S ∧ T ∣ M - N / T := by
  have hSle : M / S ≤ N := by
    rw [← hMN]
    exact Finset.single_le_sum (fun q _ => Nat.zero_le (M / q)) hS
  have hTle : N / T ≤ M := by
    rw [← hNM]
    exact Finset.single_le_sum (fun q _ => Nat.zero_le (N / q)) hT
  exact cycle_largest_prime_congruence_pair M N S T hsqM hsqN hMN hNM hS hT hSle hTle
