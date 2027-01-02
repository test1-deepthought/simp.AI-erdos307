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

theorem giuga_branch_defect_cofactor (P c : ℕ) (hP : Nat.Prime P) (hc : Nat.Coprime P c) (hcpos : 1 ≤ c)
    (h : (∑ q ∈ (P * c).primeFactors, (P * c) / q) = 2 * (P * c) - 4) :
    (2 * (c : ℤ) - ((∑ q ∈ c.primeFactors, c / q : ℕ) : ℤ)) * (P : ℤ) = (c : ℤ) + 4 := by
  have hs := giuga_sum_div_mul_prime c P hP hc.symm
  rw [mul_comm P c] at h
  rw [hs] at h
  have h4 : 4 ≤ 2 * (c * P) := by
    have h2 : 2 ≤ c * P := by
      have := Nat.mul_le_mul hcpos hP.two_le
      simpa using this
    omega
  have key : ((c + P * (∑ q ∈ c.primeFactors, c / q) : ℕ) : ℤ) = ((2 * (c * P) - 4 : ℕ) : ℤ) := by
    rw [h]
  rw [Nat.cast_sub h4] at key
  have keyL : ((c + P * (∑ q ∈ c.primeFactors, c / q) : ℕ) : ℤ)
      = (c : ℤ) + (P : ℤ) * ((∑ q ∈ c.primeFactors, c / q : ℕ) : ℤ) := by
    push_cast
    ring
  rw [keyL] at key
  have keyR : ((2 * (c * P) : ℕ) : ℤ) - ((4 : ℕ) : ℤ) = 2 * (c : ℤ) * (P : ℤ) - 4 := by
    push_cast
    ring
  rw [keyR] at key
  have expand : (2 * (c : ℤ) - ((∑ q ∈ c.primeFactors, c / q : ℕ) : ℤ)) * (P : ℤ)
      = 2 * (c : ℤ) * (P : ℤ) - (P : ℤ) * ((∑ q ∈ c.primeFactors, c / q : ℕ) : ℤ) := by ring
  rw [expand]
  linarith [key]
