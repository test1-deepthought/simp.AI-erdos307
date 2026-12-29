theorem no_cycle_235p_of_small_cases
    (h_upper : ∀ (p N r : ℕ), Nat.Prime p → 7 ≤ p → Squarefree N → N = 31 * p + 30 →
        (∑ q ∈ N.primeFactors, N / q) = 30 * p → r ∈ N.primeFactors →
        (∀ q ∈ N.primeFactors, r ≤ q) → r ≤ 34)
    (h_small : ∀ (p N r : ℕ), Nat.Prime p → 7 ≤ p → Squarefree N → N = 31 * p + 30 →
        (∑ q ∈ N.primeFactors, N / q) = 30 * p → r ∈ N.primeFactors →
        (∀ q ∈ N.primeFactors, r ≤ q) → r ≤ 34 → False)
    (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) : False := by
  have hN1 : N ≠ 1 := by omega
  obtain ⟨r0, hr0P, hr0d⟩ := Nat.exists_prime_and_dvd hN1
  have hne : N.primeFactors.Nonempty :=
    ⟨r0, Nat.mem_primeFactors.mpr ⟨hr0P, hr0d, by omega⟩⟩
  set r := N.primeFactors.min' hne with hrdef
  have hr : r ∈ N.primeFactors := Finset.min'_mem _ _
  have hrmin : ∀ q ∈ N.primeFactors, r ≤ q := fun q hq => Finset.min'_le _ q hq
  exact h_small p N r hp hp7 hsq hN hderiv hr hrmin (h_upper p N r hp hp7 hsq hN hderiv hr hrmin)
