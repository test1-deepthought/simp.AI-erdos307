theorem giuga_least_prime_three_le (M r : ℕ) (hodd : Odd M) (hr : r ∈ M.primeFactors) : 3 ≤ r := by
  have hpp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have h2 : 2 ≤ r := hpp.two_le
  have hne : r ≠ 2 := by
    intro h
    have hdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
    rw [h] at hdvd
    rcases hodd with ⟨k, hk⟩
    omega
  omega
