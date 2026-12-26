theorem least_prime_factors_distinct_of_coprime (M N r t : ℕ) (hcop : Nat.Coprime M N) (hr : r ∈ N.primeFactors) (ht : t ∈ M.primeFactors) : r ≠ t := by
  intro hEq
  have hrN : r ∣ N := (Nat.mem_primeFactors.mp hr).2.1
  have htM : t ∣ M := (Nat.mem_primeFactors.mp ht).2.1
  have hrM : r ∣ M := by simpa [hEq] using htM
  have hgcd : r ∣ Nat.gcd M N := Nat.dvd_gcd hrM hrN
  have hone : r ∣ 1 := by
    rw [hcop.gcd_eq_one] at hgcd
    exact hgcd
  have hr1 : r = 1 := Nat.dvd_one.mp hone
  have hprime : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  exact hprime.ne_one hr1