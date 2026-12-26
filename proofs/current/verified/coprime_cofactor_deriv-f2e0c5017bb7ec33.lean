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

theorem coprime_cofactor_deriv (M N p : ℕ) (hM : 2 ≤ M) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hp : p ∈ M.primeFactors)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N) :
    Nat.Coprime (M / p) (∑ t ∈ (M / p).primeFactors, (M / p) / t) := by
  have hsplit := deriv_split_prime_factor M p hM hsqM hp
  have hN : N = M / p + p * (∑ t ∈ (M / p).primeFactors, (M / p) / t) := by
    rw [← hMN]; exact hsplit
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hadvd : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  have hcopA : Nat.Coprime (M / p) N := hcop.coprime_dvd_left hadvd
  have h1 : (M / p).gcd N = 1 := hcopA
  have h2 : (M / p).gcd (p * (∑ t ∈ (M / p).primeFactors, (M / p) / t)) = 1 := by
    rw [hN] at h1
    have hrew : M / p + p * (∑ t ∈ (M / p).primeFactors, (M / p) / t)
        = (p * (∑ t ∈ (M / p).primeFactors, (M / p) / t)) + 1 * (M / p) := by ring
    rw [hrew, Nat.gcd_add_mul_right_right] at h1
    exact h1
  have hddvd : (∑ t ∈ (M / p).primeFactors, (M / p) / t) ∣
      p * (∑ t ∈ (M / p).primeFactors, (M / p) / t) := ⟨p, by ring⟩
  have hcop2 : Nat.Coprime (M / p) (p * (∑ t ∈ (M / p).primeFactors, (M / p) / t)) := h2
  have hcop3 := hcop2.coprime_dvd_right hddvd
  exact hcop3