import Mathlib

theorem deriv_split_prime_factor (A p : ℕ) (hA : 2 ≤ A) (hsq : Squarefree A)
    (hp : p ∈ A.primeFactors) :
    (∑ q ∈ A.primeFactors, A / q)
      = A / p + p * (∑ t ∈ (A / p).primeFactors, (A / p) / t) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ A := (Nat.mem_primeFactors.mp hp).2.1
  have hAeq : A = p * (A / p) := (Nat.mul_div_cancel' hp_dvd).symm
  have hcop : Nat.Coprime p (A / p) := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hd
    have h2 : p * p ∣ A := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left p hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p) hp_prime h2
  have hq0 : A / p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hAeq
    omega
  have hpf : A.primeFactors = {p} ∪ (A / p).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hp_prime.ne_zero hq0]
    rw [hp_prime.primeFactors]
  have hdisj : Disjoint ({p} : Finset ℕ) (A / p).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hp_prime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hterm : ∀ q ∈ (A / p).primeFactors, A / q = p * ((A / p) / q) := by
    intro q hq
    have hle : q ∣ A / p := (Nat.mem_primeFactors.mp hq).2.1
    conv_lhs => rw [hAeq]
    exact Nat.mul_div_assoc p hle
  rw [hpf, Finset.sum_union hdisj, Finset.sum_congr rfl hterm, Finset.mul_sum]
  rw [Finset.sum_singleton]

theorem odd_cycle_even_side_bound_and_equality (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hodd : Odd M) (heven : Even N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    N ≤ 2 * M - 4 ∧
      (N = 2 * M - 4 → (∑ t ∈ (N / 2).primeFactors, (N / 2) / t) = 1) := by
  obtain ⟨k, hk⟩ := heven
  have h2dvd : (2 : ℕ) ∣ N := ⟨k, by rw [hk]; ring⟩
  have hN0 : N ≠ 0 := by omega
  have h2mem : (2 : ℕ) ∈ N.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, hN0⟩
  have hsplit := deriv_split_prime_factor N 2 hN hsqN h2mem
  rw [hNM] at hsplit
  have hN2 : 2 * (N / 2) = N := Nat.mul_div_cancel' h2dvd
  have hKne : N / 2 ≠ 1 := by
    intro hKeq
    have hNeq : N = 2 := by
      rw [← hN2, hKeq]
    have hpf2 : N.primeFactors = {2} := by
      ext x
      rw [hNeq, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hpx, hdx, _⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp hdx with h | h
        · rw [h] at hpx
          exact absurd hpx.two_le (by omega)
        · exact h
      · rintro rfl
        exact ⟨Nat.prime_two, dvd_refl 2, by omega⟩
    have hM1 : M = 1 := by
      rw [← hNM, hpf2, hNeq, Finset.sum_singleton]
    omega
  have hKpos : 0 < N / 2 := by omega
  obtain ⟨t, htprime, htdvd⟩ := Nat.exists_prime_and_dvd hKne
  have htmem : t ∈ (N / 2).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨htprime, htdvd, hKpos.ne'⟩
  have hS1 : 1 ≤ (∑ s ∈ (N / 2).primeFactors, (N / 2) / s) := by
    have hle : (N / 2) / t ≤ (∑ s ∈ (N / 2).primeFactors, (N / 2) / s) :=
      Finset.single_le_sum (f := fun s => (N / 2) / s) (fun i _ => Nat.zero_le _) htmem
    have hpos : 0 < (N / 2) / t := Nat.div_pos (Nat.le_of_dvd hKpos htdvd) htprime.pos
    omega
  have hNle : N ≤ 2 * M - 4 := by
    have h1 : N / 2 ≤ M - 2 := by omega
    omega
  refine ⟨hNle, fun hEq => ?_⟩
  have h1 : 2 * M = 2 * (N / 2) + 4 * (∑ s ∈ (N / 2).primeFactors, (N / 2) / s) := by
    rw [hsplit]
    ring
  have h2 : 2 * M = N + 4 := by omega
  have h3 : N = 2 * (N / 2) := hN2.symm
  omega
