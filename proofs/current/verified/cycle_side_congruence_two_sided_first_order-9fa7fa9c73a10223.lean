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

theorem cycle_side_congruence_two_sided_first_order (M N r s : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hr : r ∈ M.primeFactors) (hs : s ∈ N.primeFactors) : r ∣ N - M / r ∧ s ∣ M - N / s := by
  have step : ∀ (A B p : ℕ), 2 ≤ A → Squarefree A →
      (∑ q ∈ A.primeFactors, A / q) = B → p ∈ A.primeFactors → p ∣ B - A / p := by
    intro A B p _ hsq hAB hp
    have hmod : B % p = (A / p) % p := by
      rw [← hAB]
      exact sum_div_mod_prime_of_mem_primeFactors A p hsq hp
    have hle : A / p ≤ B := by
      rw [← hAB]
      exact Finset.single_le_sum (f := fun q => A / q) (fun i _ => Nat.zero_le _) hp
    have hMe : Nat.ModEq p (A / p) B := hmod.symm
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hMe
    refine ⟨k, ?_⟩
    have hcomm : k * p = p * k := Nat.mul_comm k p
    omega
  exact ⟨step M N r hM hsqM hMN hr, step N M s hN hsqN hNM hs⟩
