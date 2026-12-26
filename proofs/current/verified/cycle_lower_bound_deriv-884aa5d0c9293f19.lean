import Mathlib

theorem cycle_quad_identity (M N q : ℕ) (hsq : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) :
    q ^ 2 * (∑ r ∈ (N / q).primeFactors, (N / q) / r) + N = q * M := by
  have hN0 : N ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
  set m := N / q with hmdef
  have hN : N = q * m := by
    rw [hmdef]
    exact (Nat.mul_div_cancel' hqdvd).symm
  have hm0 : m ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hN
    exact hN0 hN
  have hqm : ¬ q ∣ m := by
    intro h
    have hq2 : q * q ∣ N := by
      obtain ⟨t, ht⟩ := h
      refine ⟨t, ?_⟩
      rw [hN, ht]
      ring
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) q hp hq2
  have hpf : N.primeFactors = insert q m.primeFactors := by
    rw [hN, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, Finset.singleton_union]
  have hqnotmem : q ∉ m.primeFactors := by
    intro h
    exact hqm (Nat.mem_primeFactors.mp h).2.1
  have hsum : M = m + q * (∑ r ∈ m.primeFactors, m / r) := by
    rw [← hNM, hpf, Finset.sum_insert hqnotmem, ← hmdef]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r hr => by
      have hrdvd : r ∣ m := (Nat.mem_primeFactors.mp hr).2.1
      rw [hN, Nat.mul_div_assoc q hrdvd])
  have hmul : q * M = q * m + q ^ 2 * (∑ r ∈ m.primeFactors, m / r) := by
    rw [hsum]
    ring
  rw [hmul, ← hN]
  ring

theorem cycle_lower_bound_deriv (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqN : Squarefree N) (hq : q ∈ N.primeFactors)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) :
    1 ≤ ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
  have hquad := cycle_quad_identity M N q hsqN hq hNM
  rw [Nat.one_le_iff_ne_zero]
  intro hS
  rw [hS, mul_zero, zero_add] at hquad
  have hdvd : M ∣ N := ⟨q, by rw [hquad, mul_comm]⟩
  have h1 : Nat.Coprime M M := hcop.coprime_dvd_right hdvd
  have hM1 : M = 1 := (Nat.coprime_self M).mp h1
  omega
