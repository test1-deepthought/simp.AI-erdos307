theorem one_set_coupled_divisor_form (E N A B : ℕ) (hB : 0 < B) (hE : 0 < E)
    (h : A * E = B * N) (h1 : Nat.Coprime A B) :
    ∃ g : ℕ, 0 < g ∧ E = B * g ∧ N = A * g := by
  have hmul : B ∣ A * E := ⟨N, h⟩
  have hBdvd : B ∣ E := h1.symm.dvd_of_dvd_mul_left hmul
  obtain ⟨g, hg⟩ := hBdvd
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · exfalso
      rw [h0, mul_zero] at hg
      omega
    · exact hpos
  refine ⟨g, hgpos, hg, ?_⟩
  have hkey : B * (A * g) = B * N := by
    calc B * (A * g) = A * (B * g) := by ring
      _ = A * E := by rw [hg]
      _ = B * N := h
  exact (Nat.eq_of_mul_eq_mul_left hB hkey).symm

theorem one_set_coupled_window (E N A B : ℕ) (hB : 0 < B) (hE : 0 < E)
    (h : A * E = B * N) (h1 : Nat.Coprime A B) :
    ∃ g : ℕ, 0 < g ∧ E = B * g ∧ N = A * g ∧ B ≤ E ∧ A ≤ N := by
  obtain ⟨g, hgpos, hEg, hNg⟩ := one_set_coupled_divisor_form E N A B hB hE h h1
  refine ⟨g, hgpos, hEg, hNg, ?_, ?_⟩
  · rw [hEg]
    calc B = B * 1 := by ring
      _ ≤ B * g := Nat.mul_le_mul_left B (by omega)
  · rw [hNg]
    calc A = A * 1 := by ring
      _ ≤ A * g := Nat.mul_le_mul_left A (by omega)
