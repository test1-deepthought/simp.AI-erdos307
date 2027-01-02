-- simp.AI include begin: giuga_branch_cofactor_defect sha256=730479e7ef9390e6ee857500c27567e0ea177d1bd3e724d981b959cb685e6cb6
-- simp.AI include begin: giuga_sum_div_mul_prime sha256=7f3fc6838f67738d4848f237e92f0eee56f2fa6984395f1defc35c165b0dfcb0
theorem giuga_sum_div_mul_prime (m q : ℕ) (hq : Nat.Prime q) (hcop : Nat.Coprime m q) :
    (∑ p ∈ (m * q).primeFactors, (m * q) / p) = m + q * (∑ p ∈ m.primeFactors, m / p) := by
  have hndvd : ¬ q ∣ m := by
    intro hd
    have h2 : q ∣ 1 := by
      have hg : q ∣ Nat.gcd m q := Nat.dvd_gcd hd (dvd_refl q)
      rw [hcop] at hg
      exact hg
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have hmne : m ≠ 0 := by
    intro hm0
    exact hndvd (hm0 ▸ dvd_zero q)
  have hqne : q ≠ 0 := hq.ne_zero
  have hqnot : q ∉ m.primeFactors := by
    intro hmem
    have hd : q ∣ m := by
      have h := Nat.mem_primeFactors.mp hmem
      tauto
    exact hndvd hd
  have hpf : (m * q).primeFactors = m.primeFactors ∪ {q} := by
    rw [Nat.primeFactors_mul hmne hqne, Nat.Prime.primeFactors hq]
  rw [hpf, Finset.sum_union (Finset.disjoint_singleton_right.mpr hqnot), Finset.sum_singleton]
  have hsing : m * q / q = m := by
    rw [Nat.mul_comm m q]
    exact Nat.mul_div_right m hq.pos
  have hkey : ∑ p ∈ m.primeFactors, m * q / p = q * ∑ p ∈ m.primeFactors, m / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p ∣ m := by
      have h := Nat.mem_primeFactors.mp hp
      tauto
    calc m * q / p = q * m / p := by rw [Nat.mul_comm m q]
      _ = q * (m / p) := Nat.mul_div_assoc q hpd
  rw [hsing, hkey]
  ring
-- simp.AI include end: giuga_sum_div_mul_prime

theorem giuga_branch_cofactor_defect (m q : ℕ) (hq : Nat.Prime q) (hcop : Nat.Coprime m q)
    (hm : 1 ≤ m)
    (h : (∑ p ∈ (m * q).primeFactors, (m * q) / p) = 2 * (m * q) - 4) :
    q * (2 * m - (∑ p ∈ m.primeFactors, m / p)) = m + 4 := by
  have hs := giuga_sum_div_mul_prime m q hq hcop
  set t := ∑ p ∈ m.primeFactors, m / p with ht
  have h1 : m + q * (∑ p ∈ m.primeFactors, m / p) = 2 * (m * q) - 4 := by
    rw [← hs]
    exact h
  have h1t : m + q * t = 2 * (m * q) - 4 := by
    rw [ht]
    exact h1
  have hbig : 4 ≤ 2 * (m * q) := by
    have h3 : 1 * 2 ≤ m * q := Nat.mul_le_mul hm hq.two_le
    have h2 : 2 ≤ m * q := by simpa using h3
    omega
  have hZ : (m : ℤ) + (q : ℤ) * (t : ℤ) = 2 * ((m : ℤ) * (q : ℤ)) - 4 := by
    have hc : ((m + q * t : ℕ) : ℤ) = ((2 * (m * q) - 4 : ℕ) : ℤ) := by rw [h1t]
    rw [Nat.cast_sub hbig] at hc
    push_cast at hc
    linarith
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hAsmallZ : (t : ℤ) ≤ 2 * (m : ℤ) := by nlinarith [hZ, hqpos]
  have hAsmall : t ≤ 2 * m := by exact_mod_cast hAsmallZ
  have hsubZ : ((2 * m - t : ℕ) : ℤ) = 2 * (m : ℤ) - (t : ℤ) := by
    rw [Nat.cast_sub hAsmall]
    push_cast
    ring
  have hfinalZ : ((q * (2 * m - t) : ℕ) : ℤ) = ((m + 4 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hsubZ, Nat.cast_add, Nat.cast_ofNat]
    nlinarith [hZ]
  exact Nat.cast_injective hfinalZ
-- simp.AI include end: giuga_branch_cofactor_defect

theorem giuga_branch_completion_unique (m q q' : ℕ) (hq : Nat.Prime q) (hq' : Nat.Prime q')
    (hcop : Nat.Coprime m q) (hcop' : Nat.Coprime m q') (hm : 1 ≤ m)
    (h : (∑ p ∈ (m * q).primeFactors, (m * q) / p) = 2 * (m * q) - 4)
    (hq4 : (∑ p ∈ (m * q').primeFactors, (m * q') / p) = 2 * (m * q') - 4) :
    q = q' := by
  have h1 := giuga_branch_cofactor_defect m q hq hcop hm h
  have h2 := giuga_branch_cofactor_defect m q' hq' hcop' hm hq4
  have hDpos : 0 < 2 * m - (∑ p ∈ m.primeFactors, m / p) := by
    by_contra hlt
    have hzero : 2 * m - (∑ p ∈ m.primeFactors, m / p) = 0 := by omega
    rw [hzero, mul_zero] at h1
    omega
  have hmul : q * (2 * m - ∑ p ∈ m.primeFactors, m / p)
      = q' * (2 * m - ∑ p ∈ m.primeFactors, m / p) := by
    rw [h1, h2]
  exact Nat.eq_of_mul_eq_mul_right hDpos hmul
