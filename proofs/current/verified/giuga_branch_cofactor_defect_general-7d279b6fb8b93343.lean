-- general divisor defect identity on a branch split e * c

-- simp.AI include begin: giuga_sum_div_mul_coprime sha256=b5c239b962e6a0561cfba91a10243fbef3ed1c61df7b6e069cb8476c367f9d33
theorem giuga_sum_div_mul_coprime (e c : ℕ) (he : e ≠ 0) (hc : c ≠ 0) (hcop : Nat.Coprime e c) :
    (∑ p ∈ (e * c).primeFactors, (e * c) / p)
      = c * (∑ p ∈ e.primeFactors, e / p) + e * (∑ q ∈ c.primeFactors, c / q) := by
  have hdisj : Disjoint e.primeFactors c.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpe hpc
    have hp1 : Nat.Prime p := (Nat.mem_primeFactors.mp hpe).1
    have hpd : p ∣ e := (Nat.mem_primeFactors.mp hpe).2.1
    have hqd : p ∣ c := (Nat.mem_primeFactors.mp hpc).2.1
    have hg : p ∣ Nat.gcd e c := Nat.dvd_gcd hpd hqd
    rw [hcop.gcd_eq_one] at hg
    exact hp1.one_lt.ne' (Nat.dvd_one.mp hg)
  have hpf : (e * c).primeFactors = e.primeFactors ∪ c.primeFactors :=
    Nat.primeFactors_mul he hc
  have hA : ∑ p ∈ e.primeFactors, (e * c) / p = c * ∑ p ∈ e.primeFactors, e / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p ∣ e := (Nat.mem_primeFactors.mp hp).2.1
    rw [Nat.mul_comm e c]
    exact Nat.mul_div_assoc c hpd
  have hB : ∑ q ∈ c.primeFactors, (e * c) / q = e * ∑ q ∈ c.primeFactors, c / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ c := (Nat.mem_primeFactors.mp hq).2.1
    exact Nat.mul_div_assoc e hqd
  rw [hpf, Finset.sum_union hdisj, hA, hB]
-- simp.AI include end: giuga_sum_div_mul_coprime
theorem giuga_branch_cofactor_defect_general (e c : ℕ) (hcop : Nat.Coprime e c) (hm : 2 ≤ e * c)
    (h : (∑ q ∈ (e * c).primeFactors, (e * c) / q) = 2 * (e * c) - 4) :
    (e : ℤ) * (2 * (c : ℤ) - ((∑ q ∈ c.primeFactors, c / q : ℕ) : ℤ))
      = 4 + (c : ℤ) * ((∑ p ∈ e.primeFactors, e / p : ℕ) : ℤ) := by
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    omega
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    omega
  have hs := giuga_sum_div_mul_coprime e c he0 hc0 hcop
  rw [hs] at h
  set Se : ℕ := ∑ p ∈ e.primeFactors, e / p
  set Sc : ℕ := ∑ q ∈ c.primeFactors, c / q
  have h4 : 4 ≤ 2 * (e * c) := by omega
  have key : (c : ℤ) * (Se : ℤ) + (e : ℤ) * (Sc : ℤ) = 2 * ((e : ℤ) * (c : ℤ)) - 4 := by
    have hcast : ((c * Se + e * Sc : ℕ) : ℤ) = ((2 * (e * c) - 4 : ℕ) : ℤ) := by rw [h]
    rw [Nat.cast_sub h4] at hcast
    push_cast at hcast
    linarith
  have expand : (e : ℤ) * (2 * (c : ℤ) - (Sc : ℤ))
      = 2 * ((e : ℤ) * (c : ℤ)) - (e : ℤ) * (Sc : ℤ) := by ring
  rw [expand]
  linarith [key]
