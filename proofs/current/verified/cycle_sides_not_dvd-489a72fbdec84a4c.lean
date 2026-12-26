theorem cycle_sides_not_dvd (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) : ¬ (M ∣ N) ∧ ¬ (N ∣ M) := by
  constructor
  · intro h
    have h1 : M ∣ Nat.gcd M N := Nat.dvd_gcd dvd_rfl h
    rw [hcop.gcd_eq_one] at h1
    have h2 : M ≤ 1 := Nat.le_of_dvd (by decide) h1
    omega
  · intro h
    have h1 : N ∣ Nat.gcd M N := Nat.dvd_gcd h dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    have h2 : N ≤ 1 := Nat.le_of_dvd (by decide) h1
    omega