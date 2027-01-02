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
