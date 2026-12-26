import Mathlib

theorem cycle_least_prime_sq_window (M N r : ℕ) (hr2 : 2 ≤ r) (hdvd : r ^ 2 ∣ N - M / r) (hle : M / r < N) : r ^ 2 ≤ N - M / r := by
  have hpos : 0 < N - M / r := by omega
  exact Nat.le_of_dvd hpos hdvd
