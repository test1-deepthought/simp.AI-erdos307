-- simp.AI include begin: t_one_arm_P_prime_residue sha256=8c48d09929e4032742e4868c24ce095422fd8dcb065dd723b12c59b3753e7b43
theorem t_one_arm_P_prime_residue (m p : ℕ) (hp : Nat.Prime p) (hP : Nat.Prime (m + 4))
    (hd : p ∣ m + 4) (h9 : m % 9 = 6) : p % 9 = 1 := by
  have hpeq : p = m + 4 := (Nat.prime_dvd_prime_iff_eq hp hP).mp hd
  rw [hpeq]
  omega
-- simp.AI include end: t_one_arm_P_prime_residue

theorem t_one_arm_residue_exclusions (m : ℕ) (hP : Nat.Prime (m + 4)) (h9 : m % 9 = 6) :
    m % 7 ≠ 3 ∧ m % 11 ≠ 7 := by
  constructor
  · intro h
    have hd : 7 ∣ m + 4 := by
      have h0 : (m + 4) % 7 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero h0
    have hres := t_one_arm_P_prime_residue m 7 (by norm_num) hP hd h9
    norm_num at hres
  · intro h
    have hd : 11 ∣ m + 4 := by
      have h0 : (m + 4) % 11 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero h0
    have hres := t_one_arm_P_prime_residue m 11 (by norm_num) hP hd h9
    norm_num at hres
