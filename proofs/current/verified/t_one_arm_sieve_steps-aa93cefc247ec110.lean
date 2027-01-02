theorem t_one_arm_sieve_steps (m r : ℕ) (hr : Nat.Prime r)
    (hP : Nat.Prime (m + 4)) (hM2 : Nat.Prime (m * (m + 4) - 2))
    (hltP : r < m + 4) (hltq : r < m * (m + 4) - 2) :
    ¬ (r ∣ m + 4) ∧ ¬ (r ∣ m * (m + 4) - 2) := by
  constructor
  · intro hd
    have hEq : m + 4 = r := (Nat.Prime.dvd_iff_eq hP hr.ne_one).mp hd
    omega
  · intro hd
    have hEq : m * (m + 4) - 2 = r := (Nat.Prime.dvd_iff_eq hM2 hr.ne_one).mp hd
    omega