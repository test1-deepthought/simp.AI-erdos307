-- simp.AI include begin: deriv_sub_div_prime_factor sha256=dd309d6c2d2c2563f44032fd6cd7a8f3797d166302aebd9aaa21b65fd4b4770e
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

theorem deriv_sub_div_prime_factor (A p : ℕ) (hA : 2 ≤ A) (hsq : Squarefree A)
    (hp : p ∈ A.primeFactors) :
    (∑ q ∈ A.primeFactors, A / q) - A / p
      = p * (∑ t ∈ (A / p).primeFactors, (A / p) / t) := by
  rw [deriv_split_prime_factor A p hA hsq hp]
  omega
-- simp.AI include end: deriv_sub_div_prime_factor

theorem giuga_cofactor_recip_lower (M p : ℕ) (hsq : Squarefree M) (hp : p ∈ M.primeFactors)
    (hodd : Odd M) (hM2 : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    5 * (M / p) ≤ 3 * (∑ t ∈ (M / p).primeFactors, (M / p) / t) + 4 := by
  set a := M / p with ha_def
  set S := ∑ t ∈ a.primeFactors, a / t with hS_def
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have haM : p * a = M := by rw [ha_def]; exact Nat.mul_div_cancel' hpM
  have ha1 : 1 ≤ a := by
    rw [ha_def]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hpM) hpprime.pos
  have hnot2 : ¬ (2 ∣ M) := by
    intro hd; obtain ⟨j, hj⟩ := hd; obtain ⟨k, hk⟩ := hodd; omega
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hpprime.two_le
    by_contra hlt
    have hp2 : p = 2 := by omega
    exact hnot2 ⟨a, by rw [← haM, hp2]⟩
  have hkey := deriv_sub_div_prime_factor M p hM2 hsq hp
  rw [h, ← ha_def, ← hS_def] at hkey
  have hMa : 3 * a ≤ M := by
    calc 3 * a ≤ p * a := Nat.mul_le_mul_right a hp3
      _ = M := haM
  have h4a : 4 + a ≤ 2 * M := by omega
  have key : p * S + a + 4 = 2 * M := by omega
  have hmul : p * (2 * a) = 2 * M := by rw [← haM]; ring
  have hSlt : S < 2 * a := by
    have hh : p * S < p * (2 * a) := by rw [hmul]; omega
    exact Nat.lt_of_mul_lt_mul_left hh
  have hsub : p * (2 * a - S) = a + 4 := by
    rw [Nat.mul_sub_left_distrib p (2 * a) S, hmul]
    omega
  have h2' : 3 * (2 * a - S) ≤ a + 4 := by
    calc 3 * (2 * a - S) ≤ p * (2 * a - S) := Nat.mul_le_mul_right (2 * a - S) hp3
      _ = a + 4 := hsub
  omega
