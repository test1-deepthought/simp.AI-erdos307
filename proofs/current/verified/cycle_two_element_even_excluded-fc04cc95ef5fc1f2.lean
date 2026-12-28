theorem cycle_two_element_even_excluded :
    ∀ M N : ℕ, Nat.Coprime M N → N.primeFactors.card = 2 →
      ¬ ((2 : ℕ) ∣ N ∧ (2 : ℕ) ∣ M) := by
  intro M N hcop hcard h
  obtain ⟨h2N, h2M⟩ := h
  have hgcd : Nat.gcd M N = 1 := hcop
  have hdvd : (2 : ℕ) ∣ Nat.gcd M N := Nat.dvd_gcd h2M h2N
  rw [hgcd] at hdvd
  exact absurd hdvd (by norm_num)
