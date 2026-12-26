theorem cycle_side_div_aux (M N r : ℕ) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) :
    r ∣ N - M / r ∧ M / r ≤ N := by
  have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hle : M / r ≤ N := by
    rw [← hMN]
    exact Finset.single_le_sum (f := fun p => M / p) (fun _ _ => Nat.zero_le _) hr
  have hterm : ∀ q ∈ M.primeFactors, q ≠ r → r ∣ M / q := by
    intro q hq hne
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
    have hMq : q * (M / q) = M := Nat.mul_div_cancel' hqM
    have hdvd : r ∣ q * (M / q) := by
      rw [hMq]
      exact hrM
    have hnot : ¬ r ∣ q := by
      intro h
      have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrprime hqprime).mp h
      exact hne heq.symm
    exact (hrprime.dvd_mul.mp hdvd).resolve_left hnot
  constructor
  · have herase : r ∣ ∑ q ∈ M.primeFactors.erase r, M / q := by
      apply Finset.dvd_sum
      intro q hq
      exact hterm q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1
    obtain ⟨k, hk⟩ := herase
    have hmod : N % r = (M / r) % r := by
      rw [← hMN, ← Finset.add_sum_erase M.primeFactors (fun q => M / q) hr, hk,
        Nat.mul_comm r k, Nat.add_mul_mod_self_right]
    have ha : N = r * (N / r) + N % r := (Nat.div_add_mod N r).symm
    have hb : M / r = r * ((M / r) / r) + M / r % r :=
      (Nat.div_add_mod (M / r) r).symm
    have hkey : N - M / r = r * (N / r) - r * ((M / r) / r) := by
      omega
    refine ⟨N / r - (M / r) / r, ?_⟩
    rw [hkey, Nat.mul_sub_left_distrib]
  · exact hle

theorem cycle_side_shift_form (M N r : ℕ) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) :
    ∃ t : ℕ, N = M / r + r * t := by
  obtain ⟨hdvd, hle⟩ := cycle_side_div_aux M N r hsqM hMN hr
  obtain ⟨t, ht⟩ := hdvd
  exact ⟨t, by omega⟩
