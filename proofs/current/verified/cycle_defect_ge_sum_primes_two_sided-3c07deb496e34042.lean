import Mathlib

-- simp.AI include begin: cycle_defect_ge_prime_sum sha256=504c5070a3a53fa3199f279c11e9796b5420e15c2d5c3afb3bc5961afb2674a5
theorem deriv_pos (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    0 < ∑ p ∈ M.primeFactors, M / p := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  refine Finset.sum_pos (fun q hq => ?_) ⟨p, hmem⟩
  obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqprime.pos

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

theorem cycle_defect_ge_prime_sum (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    ∑ p ∈ M.primeFactors, p ≤ (M.primeFactors.card - 1) * N := by
  have key : ∀ p ∈ M.primeFactors, p + M / p ≤ N := by
    intro p hp
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hMeq : M = p * (M / p) := (Nat.mul_div_cancel' hp_dvd).symm
    have hsqp : Squarefree (M / p) := fun b hb =>
      hsqM b (dvd_trans hb (Nat.div_dvd_of_dvd hp_dvd))
    have hge2 : 2 ≤ M / p := by
      by_contra hlt
      have hle1 : M / p ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt)
      have hne0 : M / p ≠ 0 := by
        intro h
        rw [h, Nat.mul_zero] at hMeq
        omega
      have hone : 1 ≤ M / p := Nat.one_le_iff_ne_zero.mpr hne0
      have h1eq : M / p = 1 := Nat.le_antisymm hle1 hone
      have hMp : M = p := by rw [hMeq, h1eq, Nat.mul_one]
      have hpf : M.primeFactors = {p} := by rw [hMp, hp_prime.primeFactors]
      have hN1 : N = M / p := by rw [← hMN, hpf, Finset.sum_singleton]
      rw [hN1, h1eq] at hN
      exact absurd hN (by simp)
    have hpos : 0 < ∑ t ∈ (M / p).primeFactors, (M / p) / t :=
      deriv_pos (M / p) hge2 hsqp
    have hsplit := deriv_split_prime_factor M p hM hsqM hp
    have hNge : M / p + p * (∑ t ∈ (M / p).primeFactors, (M / p) / t) = N := by
      rw [← hsplit]
      exact hMN
    have h1 : p * 1 ≤ p * (∑ t ∈ (M / p).primeFactors, (M / p) / t) :=
      Nat.mul_le_mul_left p hpos
    rw [Nat.mul_one] at h1
    have h2 : M / p + p ≤ M / p + p * (∑ t ∈ (M / p).primeFactors, (M / p) / t) :=
      Nat.add_le_add_left h1 (M / p)
    have h3 : M / p + p ≤ N := by rw [← hNge]; exact h2
    rw [Nat.add_comm p (M / p)]
    exact h3
  have h1 : ∑ p ∈ M.primeFactors, (p + M / p) ≤ M.primeFactors.card * N := by
    calc ∑ p ∈ M.primeFactors, (p + M / p)
        ≤ ∑ _p ∈ M.primeFactors, N := Finset.sum_le_sum key
      _ = M.primeFactors.card * N := by
          rw [Finset.sum_const]
          exact nsmul_eq_mul _ _
  rw [Finset.sum_add_distrib, hMN] at h1
  have hcard : 1 ≤ M.primeFactors.card := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hmul : (M.primeFactors.card - 1) * N = M.primeFactors.card * N - N := by
    rw [Nat.sub_mul, Nat.one_mul]
  have hNle : N ≤ M.primeFactors.card * N := Nat.le_mul_of_pos_left N hcard
  omega
-- simp.AI include end: cycle_defect_ge_prime_sum

theorem cycle_defect_ge_sum_primes_two_sided (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, p ≤ (M.primeFactors.card - 1) * N) ∧
      (∑ q ∈ N.primeFactors, q ≤ (N.primeFactors.card - 1) * M) :=
  ⟨cycle_defect_ge_prime_sum M N hM hN hsqM hMN,
   cycle_defect_ge_prime_sum N M hN hM hsqN hNM⟩
