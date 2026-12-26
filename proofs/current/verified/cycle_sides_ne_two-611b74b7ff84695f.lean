theorem cycle_sides_ne_two (M N : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : M ≠ 2 := by
  have hpf : (2 : ℕ).primeFactors = {2} := by
    ext p
    simp only [Finset.mem_singleton, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, _⟩
      have h2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      have h3 : 2 ≤ p := hp.two_le
      omega
    · rintro rfl
      exact ⟨Nat.prime_two, by decide, by decide⟩
  intro h
  subst h
  rw [hpf] at hMN
  simp at hMN
  omega