-- simp.AI include begin: four_not_dvd_of_squarefree sha256=fee35c253a94b2f0597a5436605faa17b9eb744e4d1dce7ea396fbe2969d1db1
theorem four_not_dvd_of_squarefree (M : ℕ) (hsq : Squarefree M) : ¬ (4 ∣ M) := by
  intro h
  have h2 : (2 : ℕ) * 2 ∣ M := by simpa using h
  have hu : IsUnit (2 : ℕ) := hsq 2 h2
  have h3 : (2 : ℕ) = 1 := by simpa using hu
  omega
-- simp.AI include end: four_not_dvd_of_squarefree

theorem even_side_mod_four (M : ℕ) (hM : 2 ≤ M) (hEven : Even M) (hsq : Squarefree M) :
    M % 4 = 2 := by
  obtain ⟨k, rfl⟩ := hEven
  have h4 : ¬ (4 ∣ k + k) := four_not_dvd_of_squarefree (k + k) hsq
  have hk : Odd k := by
    rcases Nat.even_or_odd k with hke | hko
    · rcases hke with ⟨j, hj⟩
      exact absurd ⟨j, by omega⟩ h4
    · exact hko
  rcases hk with ⟨j, hj⟩
  subst hj
  omega
