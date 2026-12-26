theorem card_le_log_two_of_primeFactors (N : ℕ) (hN : 2 ≤ N) : 2 ^ N.primeFactors.card ≤ N := by
  have hdvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
  have hle : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd (by omega) hdvd
  have h2 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    have := Finset.prod_le_prod (s := N.primeFactors) (f := fun _ => 2) (g := fun p => p)
      (fun p hp => Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
    simpa [Finset.prod_const] using this
  exact le_trans h2 hle