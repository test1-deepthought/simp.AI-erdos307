import Mathlib

theorem not_sq_dvd_of_squarefree (N s : ℕ) (hsq : Squarefree N) (hs : 2 ≤ s) : ¬ (s ^ 2 ∣ N) := by
  intro hdvd
  have hss : s * s ∣ N := by simpa [pow_two] using hdvd
  have hunit : IsUnit s := hsq s hss
  have hs1 : s = 1 := by simpa using hunit
  omega
