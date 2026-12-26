
theorem least_prime_three_factors_cube_le (M r : ℕ) (hprod : M = ∏ p ∈ M.primeFactors, p)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q)
    (hcard : 3 ≤ M.primeFactors.card) : r ^ 3 ≤ M := by
  have hpos : 0 < r := by
    have hp := Nat.prime_of_mem_primeFactors hr
    exact Nat.pos_of_ne_zero hp.ne_zero
  have h1 : r ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
    Finset.pow_card_le_prod M.primeFactors (fun x => x) r hrmin
  have h2 : r ^ 3 ≤ r ^ M.primeFactors.card := Nat.pow_le_pow_right hpos hcard
  have h3 : ∏ p ∈ M.primeFactors, p = M := hprod.symm
  calc r ^ 3 ≤ r ^ M.primeFactors.card := h2
    _ ≤ ∏ p ∈ M.primeFactors, p := h1
    _ = M := h3
