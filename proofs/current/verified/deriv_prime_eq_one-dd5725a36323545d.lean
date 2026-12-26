theorem deriv_prime_eq_one (p : ℕ) (hp : Nat.Prime p) :
    (∑ q ∈ p.primeFactors, p / q) = 1 := by
  rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos]
