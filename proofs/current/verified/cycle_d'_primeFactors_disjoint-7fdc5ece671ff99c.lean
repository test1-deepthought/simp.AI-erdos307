theorem cycle_d'_primeFactors_disjoint (M N p : ℕ) (hcop : Nat.Coprime M N) (hp : Nat.Prime p) (hpm : p ∣ M) : Disjoint (M / p).primeFactors N.primeFactors := by
  rw [Finset.disjoint_left]
  intro r hr hrN
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ M / p := Nat.dvd_of_mem_primeFactors hr
  have hdiv : M / p ∣ M := ⟨p, (Nat.div_mul_cancel hpm).symm⟩
  have hrdM : r ∣ M := dvd_trans hrdvd hdiv
  have hrdN : r ∣ N := Nat.dvd_of_mem_primeFactors hrN
  have hgcd : r ∣ Nat.gcd M N := Nat.dvd_gcd hrdM hrdN
  rw [hcop.gcd_eq_one] at hgcd
  have h1 : r = 1 := Nat.dvd_one.mp hgcd
  exact (Nat.Prime.ne_one hrprime) h1
