theorem four_not_dvd_of_squarefree (M : ℕ) (hsq : Squarefree M) : ¬ (4 ∣ M) := by
  intro h
  have h2 : (2 : ℕ) * 2 ∣ M := by simpa using h
  have hu : IsUnit (2 : ℕ) := hsq 2 h2
  have h3 : (2 : ℕ) = 1 := by simpa using hu
  omega