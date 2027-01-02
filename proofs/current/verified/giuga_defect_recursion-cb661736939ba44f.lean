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

theorem giuga_defect_recursion (c p : ℕ) (hp : Nat.Prime p) (hsq : Squarefree c) (hdvd : p ∣ c) :
    (∑ q ∈ c.primeFactors, c / q) = c / p + p * (∑ q ∈ (c / p).primeFactors, (c / p) / q) := by
  have hpsq : ¬ (p * p ∣ c) := (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp
  have hnot : ¬ (p ∣ c / p) := by
    intro h
    apply hpsq
    have hmul : c / p * p = c := Nat.div_mul_cancel hdvd
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [← hmul, ht]; ring⟩
  have hcop : Nat.Coprime (c / p) p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr hnot
  have h := giuga_sum_div_mul_prime (c / p) p hp hcop
  have hmul : c / p * p = c := Nat.div_mul_cancel hdvd
  rwa [hmul] at h
