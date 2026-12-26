import Mathlib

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

-- cycle_235p_local_least_prime_bound: least-prime squeeze in the 31p+30 family.
-- The local congruence r | 30p - N/r at the least prime factor r of N yields the
-- residue/quotient shape; squarefreeness makes the cofactor N/r a nonempty
-- product of primes >= r, so r^2 <= N = 31p + 30 <= (30p)^2 and hence r <= 30p.
theorem cycle_235p_local_least_prime_bound (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hNM : (∑ q ∈ N.primeFactors, N / q) = 30 * p) : (N / r) % r = (30 * p) % r ∧ r * (r * (N / r / r) + (30 * p) % r) = N ∧ r ≤ 30 * p := by
  have hrprime : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hrdvd : r ∣ N := (Nat.mem_primeFactors.mp hr).2.1
  have hsum : (30 * p) % r = (N / r) % r := by
    have h := sum_div_mod_prime_of_mem_primeFactors N r hsqN hr
    rw [hNM] at h
    exact h
  have hmod : (N / r) % r = (30 * p) % r := hsum.symm
  refine ⟨hmod, ?_, ?_⟩
  · have hA : r * ((N / r) / r) + (N / r) % r = N / r := Nat.div_add_mod (N / r) r
    have hB : r * (N / r) = N := Nat.mul_div_cancel' hrdvd
    rw [← hmod, hA, hB]
  · have hprod : N = r * ∏ q ∈ N.primeFactors.erase r, q := by
      have h1 := Finset.mul_prod_erase N.primeFactors (id : ℕ → ℕ) hr
      simp only [id_eq] at h1
      have h2' : (∏ x ∈ N.primeFactors, x) = N := by
        simpa using Nat.prod_primeFactors_of_squarefree hsqN
      rw [h2'] at h1
      exact h1.symm
    have hcoe : N / r = ∏ q ∈ N.primeFactors.erase r, q := by
      have hmul : r * (N / r) = N := Nat.mul_div_cancel' hrdvd
      have heq : r * (N / r) = r * ∏ q ∈ N.primeFactors.erase r, q := by
        rw [hmul]
        exact hprod
      exact Nat.eq_of_mul_eq_mul_left hrprime.pos heq
    have herase_ne : N.primeFactors.erase r ≠ ∅ := by
      intro hempty
      have hN_eq : N = r := by
        rw [hprod, hempty, Finset.prod_empty, mul_one]
      have hcard : N.primeFactors = {r} := by
        rw [← Finset.insert_erase hr, hempty]
        simp
      have h1 : N / r = 1 := by rw [hN_eq, Nat.div_self hrprime.pos]
      rw [hcard, Finset.sum_singleton] at hNM
      rw [h1] at hNM
      have hge : 30 ≤ 30 * p := Nat.le_trans (by omega) (Nat.mul_le_mul_left 30 hp7)
      omega
    obtain ⟨q0, hq0⟩ := Finset.ne_empty_iff_nonempty.mp herase_ne
    have hq0mem : q0 ∈ N.primeFactors := Finset.mem_of_mem_erase hq0
    have hq0pos : 0 < q0 := (Nat.mem_primeFactors.mp hq0mem).1.pos
    have hle_q0 : q0 ≤ ∏ q ∈ N.primeFactors.erase r, q := by
      have := Finset.single_le_prod (f := id) (s := N.primeFactors.erase r)
        (fun x hx => (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hx)).1.pos) hq0
      simpa using this
    have hq0r : r ≤ q0 := hrmin q0 hq0mem
    have hmge : r ≤ N / r := by
      rw [hcoe]
      exact le_trans hq0r hle_q0
    have hrr : r * r ≤ N := by
      have hmul : r * (N / r) = N := Nat.mul_div_cancel' hrdvd
      rw [← hmul]
      exact Nat.mul_le_mul_left r hmge
    by_contra hcon
    push_neg at hcon
    have hcon' : 30 * p + 1 ≤ r := Nat.succ_le_of_lt hcon
    have hsq : (30 * p + 1) * (30 * p + 1) ≤ 31 * p + 30 := by
      calc (30 * p + 1) * (30 * p + 1) ≤ r * r := Nat.mul_le_mul hcon' hcon'
        _ ≤ N := hrr
        _ = 31 * p + 30 := hN
    nlinarith [hsq, hp7]
