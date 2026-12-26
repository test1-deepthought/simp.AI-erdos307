theorem deriv_linear_weight_31p30 (p N : ℕ) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    (∑ q ∈ N.primeFactors, ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ))
      = 930 * (p : ℤ) * ((N.primeFactors.card : ℤ) - 1)
        + 900 * (N.primeFactors.card : ℤ) := by
  have key : ∀ q ∈ N.primeFactors,
      ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ)
        = 30 * (N : ℤ) - 31 * ((N / q : ℕ) : ℤ) := by
    intro q hq
    have hpr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have h31 : 31 ≤ 30 * q := by
      have h2 : 2 ≤ q := hpr.two_le
      omega
    have hdiv : q * (N / q) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
    have hcast : ((30 * q - 31 : ℕ) : ℤ) = 30 * (q : ℤ) - 31 := by
      rw [Nat.cast_sub h31]
      push_cast
      ring
    have hNq : (N : ℤ) = (q : ℤ) * ((N / q : ℕ) : ℤ) := by
      have h := hdiv
      exact_mod_cast h.symm
    rw [hcast, hNq]
    ring
  have hsumcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = 30 * (p : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hderiv
    push_cast at h
    exact h
  have hNz : (N : ℤ) = 31 * (p : ℤ) + 30 := by
    rw [hN]
    push_cast
    ring
  calc (∑ q ∈ N.primeFactors, ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ))
      = ∑ q ∈ N.primeFactors, (30 * (N : ℤ) - 31 * ((N / q : ℕ) : ℤ)) :=
        Finset.sum_congr rfl key
    _ = (N.primeFactors.card : ℤ) * (30 * (N : ℤ))
          - 31 * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ = 930 * (p : ℤ) * ((N.primeFactors.card : ℤ) - 1)
          + 900 * (N.primeFactors.card : ℤ) := by
        rw [hsumcast, hNz]
        ring
