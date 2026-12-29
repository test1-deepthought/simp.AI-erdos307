import Mathlib

theorem odd_branch_D_lower_bound (m q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 11 * m ≤ 8 * (∑ r ∈ m.primeFactors, m / r) := by
  set D := ∑ r ∈ m.primeFactors, m / r with hDdef
  have hq1ge3 : 3 ≤ q1 := by
    obtain ⟨k, hk⟩ := hodd1
    have h2 := hq1.two_le
    omega
  have hq2ge3 : 3 ≤ q2 := by
    obtain ⟨k, hk⟩ := hodd2
    have h2 := hq2.two_le
    omega
  have hge5 : 5 ≤ q1 ∨ 5 ≤ q2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨k1, hk1⟩ := hodd1
    obtain ⟨k2, hk2⟩ := hodd2
    omega
  have hkey : (1:ℚ)/(q1:ℚ) + (1:ℚ)/(q2:ℚ) ≤ 8/15 := by
    have hq1c : (3:ℚ) ≤ (q1:ℚ) := by exact_mod_cast hq1ge3
    have hq2c : (3:ℚ) ≤ (q2:ℚ) := by exact_mod_cast hq2ge3
    rcases hge5 with h5 | h5
    · have a1 : (1:ℚ)/(q1:ℚ) ≤ 1/5 := by
        rw [div_le_div_iff₀ (by positivity : (0:ℚ) < (q1:ℚ)) (by norm_num : (0:ℚ) < 5)]
        simp only [one_mul]
        exact_mod_cast h5
      have a2 : (1:ℚ)/(q2:ℚ) ≤ 1/3 := by
        rw [div_le_div_iff₀ (by positivity : (0:ℚ) < (q2:ℚ)) (by norm_num : (0:ℚ) < 3)]
        simp only [one_mul]
        exact_mod_cast hq2ge3
      linarith
    · have a1 : (1:ℚ)/(q2:ℚ) ≤ 1/5 := by
        rw [div_le_div_iff₀ (by positivity : (0:ℚ) < (q2:ℚ)) (by norm_num : (0:ℚ) < 5)]
        simp only [one_mul]
        exact_mod_cast h5
      have a2 : (1:ℚ)/(q1:ℚ) ≤ 1/3 := by
        rw [div_le_div_iff₀ (by positivity : (0:ℚ) < (q1:ℚ)) (by norm_num : (0:ℚ) < 3)]
        simp only [one_mul]
        exact_mod_cast hq1ge3
      linarith
  have hsumq : (1:ℚ)/(q1:ℚ) + (1:ℚ)/(q2:ℚ) = (2*(m:ℚ))/((m:ℚ)+2*(D:ℚ)) := by
    have h1 : (2:ℚ)*(m:ℚ) = (q1:ℚ)+(q2:ℚ) := by exact_mod_cast hMfac.symm
    have h2 : (m:ℚ)+2*(D:ℚ) = (q1:ℚ)*(q2:ℚ) := by
      have hh := congrArg (fun x : ℕ => (x:ℚ)) hsplit.symm
      push_cast at hh
      exact hh
    rw [h1, h2]
    have hq1n : (q1:ℚ) ≠ 0 := by positivity
    have hq2n : (q2:ℚ) ≠ 0 := by positivity
    field_simp
    ring
  have hden : (0:ℚ) < (m:ℚ)+2*(D:ℚ) := by
    have hmq : (0:ℚ) < (m:ℚ) := by
      have h2m : 2 * m = q1 + q2 := hMfac.symm
      have h1' : 2 ≤ q1 := hq1.two_le
      have h2' : 2 ≤ q2 := hq2.two_le
      have hmpos : (0:ℕ) < m := by omega
      exact_mod_cast hmpos
    have hDnn : (0:ℚ) ≤ (D:ℚ) := by positivity
    linarith
  have hstep : (2*(m:ℚ))/((m:ℚ)+2*(D:ℚ)) ≤ 8/15 := by
    rw [← hsumq]; exact hkey
  have hcross : 2*(m:ℚ) ≤ (8/15)*((m:ℚ)+2*(D:ℚ)) := (div_le_iff₀ hden).mp hstep
  have hmul : (2*(m:ℚ))*15 ≤ ((8/15)*((m:ℚ)+2*(D:ℚ)))*15 :=
    mul_le_mul_of_nonneg_right hcross (by norm_num)
  have hfin : (11:ℚ)*(m:ℚ) ≤ 8*(D:ℚ) := by
    have h1 : ((8/15 : ℚ)*((m:ℚ)+2*(D:ℚ)))*15 = 8*((m:ℚ)+2*(D:ℚ)) := by ring
    rw [h1] at hmul
    linarith
  exact_mod_cast hfin
