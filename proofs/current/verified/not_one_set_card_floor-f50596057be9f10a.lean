theorem not_one_set_card_floor :
    ¬ ∀ (Q : Finset ℕ) (r : ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) (hQne : Q.Nonempty)
        (hr : Nat.Prime r) (hdiv : r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x),
        r ≤ Q.card * (Q.min' hQne) ^ (Q.card - 1) := by
  intro h
  have hne : ({2, 101} : Finset ℕ).Nonempty := by decide
  have hQ : ∀ q ∈ ({2, 101} : Finset ℕ), Nat.Prime q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  have hdiv : (103 : ℕ) ∣ ∑ q ∈ ({2, 101} : Finset ℕ),
      ∏ x ∈ ({2, 101} : Finset ℕ).erase q, x := by decide
  have hle := h {2, 101} 103 hQ hne (by norm_num) hdiv
  have hmin : ({2, 101} : Finset ℕ).min' hne = 2 := by
    have hmem := Finset.min'_mem ({2, 101} : Finset ℕ) hne
    have hle2 : ({2, 101} : Finset ℕ).min' hne ≤ 2 :=
      Finset.min'_le ({2, 101} : Finset ℕ) 2 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hh | hh
    · exact hh
    · omega
  rw [hmin] at hle
  have h4 : ({2, 101} : Finset ℕ).card = 2 := by decide
  rw [h4] at hle
  norm_num at hle
