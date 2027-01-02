
theorem t_one_arm_P_prime_residue (m p : ℕ) (hp : Nat.Prime p) (hP : Nat.Prime (m + 4))
    (hd : p ∣ m + 4) (h9 : m % 9 = 6) : p % 9 = 1 := by
  have hpeq : p = m + 4 := (Nat.prime_dvd_prime_iff_eq hp hP).mp hd
  rw [hpeq]
  omega
