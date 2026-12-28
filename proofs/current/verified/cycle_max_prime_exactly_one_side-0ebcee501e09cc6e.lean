theorem cycle_max_prime_exactly_one_side (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hr : r ∈ (M * N).primeFactors) (hmax : ∀ s ∈ (M * N).primeFactors, s ≤ r) : (r ∈ M.primeFactors ∧ r ∉ N.primeFactors) ∨ (r ∈ N.primeFactors ∧ r ∉ M.primeFactors) := by
  have hunion : r ∈ M.primeFactors ∪ N.primeFactors := by
    rw [← Nat.Coprime.primeFactors_mul hcop]
    exact hr
  have hcases := Finset.mem_union.mp hunion
  have hdisj : Disjoint M.primeFactors N.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop
  have hleft : ∀ ⦃a : ℕ⦄, a ∈ M.primeFactors → a ∉ N.primeFactors :=
    Finset.disjoint_left.mp hdisj
  rcases hcases with hMmem | hNmem
  · exact Or.inl ⟨hMmem, hleft hMmem⟩
  · exact Or.inr ⟨hNmem, fun hMmem => hleft hMmem hNmem⟩
