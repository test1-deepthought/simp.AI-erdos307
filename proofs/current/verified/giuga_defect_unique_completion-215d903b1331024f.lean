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

theorem giuga_defect_unique_completion (m q q' : ℕ) (hq : Nat.Prime q) (hq' : Nat.Prime q')
    (hcop : Nat.Coprime m q) (hcop' : Nat.Coprime m q') (hlt : q < q')
    (hd : 0 < 2 * (m : ℤ) - ((∑ p ∈ m.primeFactors, m / p) : ℤ))
    (hq4 : 2 * ((m * q' : ℕ) : ℤ) - ((∑ p ∈ (m * q').primeFactors, (m * q') / p) : ℤ) = 4) :
    2 * ((m * q : ℕ) : ℤ) - ((∑ p ∈ (m * q).primeFactors, (m * q) / p) : ℤ) ≠ 4 := by
  have hq1 := giuga_sum_div_mul_prime m q hq hcop
  have hq2 := giuga_sum_div_mul_prime m q' hq' hcop'
  have termcast : ∀ (t p : ℕ), ((t / p : ℕ) : ℤ) = (t : ℤ) / (p : ℤ) :=
    fun t p => Int.natCast_div t p
  have hSm : ((∑ p ∈ m.primeFactors, m / p : ℕ) : ℤ)
      = ∑ p ∈ m.primeFactors, (m : ℤ) / (p : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact termcast m p
  have hSq1 : ((∑ p ∈ (m * q).primeFactors, (m * q) / p : ℕ) : ℤ)
      = ∑ p ∈ (m * q).primeFactors, (m : ℤ) * (q : ℤ) / (p : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [termcast (m * q) p]
    push_cast
    ring
  have hSq2 : ((∑ p ∈ (m * q').primeFactors, (m * q') / p : ℕ) : ℤ)
      = ∑ p ∈ (m * q').primeFactors, (m : ℤ) * (q' : ℤ) / (p : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [termcast (m * q') p]
    push_cast
    ring
  have hd1 : 2 * ((m * q : ℕ) : ℤ)
        - (∑ p ∈ (m * q).primeFactors, (m : ℤ) * (q : ℤ) / (p : ℤ))
      = (q : ℤ) * (2 * (m : ℤ) - ∑ p ∈ m.primeFactors, (m : ℤ) / (p : ℤ)) - (m : ℤ) := by
    rw [← hSq1, ← hSm, hq1]
    push_cast
    ring
  have hd2 : 2 * ((m * q' : ℕ) : ℤ)
        - (∑ p ∈ (m * q').primeFactors, (m : ℤ) * (q' : ℤ) / (p : ℤ))
      = (q' : ℤ) * (2 * (m : ℤ) - ∑ p ∈ m.primeFactors, (m : ℤ) / (p : ℤ)) - (m : ℤ) := by
    rw [← hSq2, ← hSm, hq2]
    push_cast
    ring
  intro hcon
  rw [hd1] at hcon
  rw [hd2] at hq4
  have hlt' : (q : ℤ) < (q' : ℤ) := by exact_mod_cast hlt
  nlinarith [hd, hlt', hcon, hq4]
