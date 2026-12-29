theorem prime_dvd_M_not_dvd_deriv (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : Nat.Prime p) (hpM : p ∈ M.primeFactors) :
    ¬ p ∣ (∑ q ∈ M.primeFactors, M / q) := by
  intro hdiv
  have hpdvdM : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
  have hsq2 : ¬ (p * p ∣ M) := by
    intro h
    have hu : IsUnit p := hsq p h
    have h1 : p = 1 := Nat.isUnit_iff.mp hu
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hterm : ∀ q ∈ M.primeFactors, q ≠ p → p ∣ M / q := by
    intro q hq hneq
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
    have hcp : Nat.Coprime p q := (Nat.coprime_primes hp hqprime).mpr (Ne.symm hneq)
    have hmul : q * (M / q) = M := Nat.mul_div_cancel' hqM
    have hpdvmul : p ∣ q * (M / q) := by rw [hmul]; exact hpdvdM
    exact hcp.dvd_of_dvd_mul_left hpdvmul
  have herase : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hneq : q ≠ p := (Finset.mem_erase.mp hq).1
    exact hterm q hmem hneq
  have hadd : M / p + ∑ q ∈ M.primeFactors.erase p, M / q = ∑ q ∈ M.primeFactors, M / q :=
    Finset.add_sum_erase M.primeFactors (fun q => M / q) hpM
  have hsum : p ∣ M / p + ∑ q ∈ M.primeFactors.erase p, M / q := by
    rw [hadd]; exact hdiv
  have hdivp : p ∣ M / p := (Nat.dvd_add_left herase).mp hsum
  have hmul2 : M / p * p = M := Nat.div_mul_cancel hpdvdM
  exact hsq2 (by
    obtain ⟨t, ht⟩ := hdivp
    refine ⟨t, ?_⟩
    rw [← hmul2, ht]
    ring)