theorem squarefree_even_mod_four : ∀ n : ℕ, Squarefree n → Even n → n % 4 = 2 := by
  intro n hsq hev
  obtain ⟨m, hm⟩ := hev
  rw [hm] at hsq ⊢
  have h2 : ¬ (2 * 2 ∣ m + m) :=
    (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 (by norm_num)
  have hm2 : ¬ (2 ∣ m) := by
    intro h
    apply h2
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, by ring⟩
  omega
