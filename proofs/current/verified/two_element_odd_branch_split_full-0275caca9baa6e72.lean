import Mathlib

-- simp.AI include begin: odd_two_element_branch_order sha256=5c714ea1e84f033fdc2ab2d8d066097124c5a2e1d4ff394e3dfff70a5e0a9455
theorem odd_two_element_branch_order (q1 q2 m : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) : (q1 < q2 ∧ q1 < m ∧ m < q2) ∨ (q2 < q1 ∧ q2 < m ∧ m < q1) := by
  have hq1_3 : 3 ≤ q1 := by
    rcases hodd1 with ⟨a, rfl⟩
    have := hq1.two_le
    omega
  have hq2_3 : 3 ≤ q2 := by
    rcases hodd2 with ⟨a, rfl⟩
    have := hq2.two_le
    omega
  have hm3 : 3 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hnonempty : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨p, ?_⟩
    rw [Nat.mem_primeFactors]
    exact ⟨hp, hpdvd, by omega⟩
  have hDpos : 0 < ∑ s ∈ m.primeFactors, m / s := by
    apply Finset.sum_pos
    · intro s hs
      have hsp : Nat.Prime s := Nat.prime_of_mem_primeFactors hs
      have hsdvd : s ∣ m := Nat.dvd_of_mem_primeFactors hs
      exact Nat.div_pos (Nat.le_of_dvd hmpos hsdvd) hsp.pos
    · exact hnonempty
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have h1 : q1 < m := by
      by_contra hm
      have hle : m ≤ q1 := by omega
      have hsub : 2 * m - q1 = q2 := by omega
      have hmul : q1 * q2 = q1 * (2 * m - q1) := by rw [hsub]
      have hge : q1 * (2 * m - q1) ≥ q1 * q1 := by
        apply Nat.mul_le_mul_left
        omega
      rw [hprod] at hmul
      nlinarith
    have hmq2 : m < q2 := by omega
    exact ⟨hlt, h1, hmq2⟩
  · right
    have h2 : q2 < m := by
      by_contra hm
      have hle : m ≤ q2 := by omega
      have hsub : 2 * m - q2 = q1 := by omega
      have hmul : q2 * q1 = q2 * (2 * m - q2) := by rw [hsub]
      have hge : q2 * (2 * m - q2) ≥ q2 * q2 := by
        apply Nat.mul_le_mul_left
        omega
      rw [mul_comm q2 q1, hprod] at hmul
      nlinarith
    have hmq1 : m < q1 := by omega
    exact ⟨hgt, h2, hmq1⟩
-- simp.AI include end: odd_two_element_branch_order

theorem two_element_odd_branch_split_full (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) : (q1 < m ∧ m < q2) ∨ (q2 < m ∧ m < q1) := by
  rcases odd_two_element_branch_order q1 q2 m hq1 hq2 hodd1 hodd2 hne hsum hprod with h | h
  · exact Or.inl ⟨h.2.1, h.2.2⟩
  · exact Or.inr ⟨h.2.1, h.2.2⟩
