theorem cycle_side_primes_disjoint (M N : ℕ) (hcop : Nat.Coprime M N) : Disjoint M.primeFactors N.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpM hpN
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpM
  have hdM : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
  have hdN : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
  have hg : p ∣ Nat.gcd M N := Nat.dvd_gcd hdM hdN
  have h1 : Nat.gcd M N = 1 := hcop
  rw [h1] at hg
  have h2 : p = 1 := Nat.dvd_one.mp hg
  have h3 : 2 ≤ p := hpprime.two_le
  omega