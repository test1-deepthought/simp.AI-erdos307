theorem odd_branch_two_mod_four_M (M q1 q2 : ℕ) (hsqM : Squarefree M)
    (hM : M = q1 + q2) (hodd1 : Odd q1) (hodd2 : Odd q2) :
    2 ∣ M ∧ M % 4 = 2 := by
  obtain ⟨a, ha⟩ := hodd1
  obtain ⟨b, hb⟩ := hodd2
  have hMeq : M = 2 * (a + b + 1) := by
    rw [hM, ha, hb]; ring
  have h2 : 2 ∣ M := ⟨a + b + 1, by rw [hMeq]⟩
  have hnot4 : ¬ (4 ∣ M) := by
    intro h4
    apply (Nat.squarefree_iff_prime_squarefree.mp hsqM) 2 (by norm_num)
    simpa using h4
  omega
