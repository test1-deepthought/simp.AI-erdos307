theorem not_odd_branch_recip_sum_le : ¬ (∀ m : ℕ, Odd m → Squarefree m → 9 ≤ m.primeFactors.card → (∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) ≤ 1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23 + 1/29) := by
  intro h
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
  let m : ℕ := 3*5*7*11*13*17*19*23*29*31
  have hodd : Odd m := by norm_num [m]
  have key : Squarefree (3*5*7*11*13*17*19*23*29*31) := by
    rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5*7*11*13*17*19*23*29) 31)]
    constructor
    · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5*7*11*13*17*19*23) 29)]
      constructor
      · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5*7*11*13*17*19) 23)]
        constructor
        · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5*7*11*13*17) 19)]
          constructor
          · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5*7*11*13) 17)]
            constructor
            · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5*7*11) 13)]
              constructor
              · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5*7) 11)]
                constructor
                · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime (3*5) 7)]
                  constructor
                  · rw [Nat.squarefree_mul (by norm_num : Nat.Coprime 3 5)]
                    constructor
                    · exact (by norm_num : Nat.Prime 3).squarefree
                    · exact (by norm_num : Nat.Prime 5).squarefree
                  · exact (by norm_num : Nat.Prime 7).squarefree
                · exact (by norm_num : Nat.Prime 11).squarefree
              · exact (by norm_num : Nat.Prime 13).squarefree
            · exact (by norm_num : Nat.Prime 17).squarefree
          · exact (by norm_num : Nat.Prime 19).squarefree
        · exact (by norm_num : Nat.Prime 23).squarefree
      · exact (by norm_num : Nat.Prime 29).squarefree
    · exact (by norm_num : Nat.Prime 31).squarefree
  have hsq : Squarefree m := key
  have hpr : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    simp [S] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hdvd : ∀ p ∈ S, p ∣ m := by
    intro p hp
    simp [S] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [m]
  have hsub : S ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hpr p hp, hdvd p hp, by norm_num [m]⟩
  have hcard : 9 ≤ m.primeFactors.card := by
    have h1 : S.card ≤ m.primeFactors.card := Finset.card_le_card hsub
    have h2 : S.card = 10 := by decide
    omega
  have hle := h m hodd hsq hcard
  have hinner : ∑ p ∈ S, (p : ℚ)⁻¹ ≤ ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p _ _; positivity)
  have hval : (∑ p ∈ S, (p : ℚ)⁻¹) = 1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23 + 1/29 + 1/31 := by
    norm_num [S, Finset.sum_insert]
  linarith
