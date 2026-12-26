theorem prime_mutual_dvd_eq (q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (h1 : q1 ∣ q2) (h2 : q2 ∣ q1) : q1 = q2 := by
  have hq1pos : 0 < q2 := Nat.Prime.pos hq2
  have hq2pos : 0 < q1 := Nat.Prime.pos hq1
  have hle1 : q1 ≤ q2 := Nat.le_of_dvd hq1pos h1
  have hle2 : q2 ≤ q1 := Nat.le_of_dvd hq2pos h2
  exact le_antisymm hle1 hle2
