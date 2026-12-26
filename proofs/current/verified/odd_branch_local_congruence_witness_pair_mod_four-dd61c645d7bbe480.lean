theorem odd_branch_local_congruence_witness_pair_mod_four : ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 < q2 ∧ 2 ∣ (q1 + q2) ∧ (q1 + q2) % 4 = 2 ∧ Squarefree (q1 + q2) ∧ (∀ p ∈ (q1 + q2).primeFactors, p ∣ q2 ^ 2 + (q1 + q2) / p) := by
  refine ⟨3, 19, by norm_num, by norm_num, by decide, by decide, by decide, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hle : p * p ≤ 22 := Nat.le_of_dvd (by norm_num) hpp
    have hp2 : 2 ≤ p := hp.two_le
    have hple : p ≤ 4 := by nlinarith
    interval_cases p
    · norm_num at hpp
    · norm_num at hpp
    · norm_num at hp
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ 22 := Nat.dvd_of_mem_primeFactors hp
    have h22 : p ∣ 2 * 11 := by simpa using hdvd
    have hcases : p ∣ 2 ∨ p ∣ 11 := (Nat.Prime.dvd_mul hpp).mp h22
    have hp2 : 2 ≤ p := hpp.two_le
    rcases hcases with h2 | h11
    · have hpe : p = 2 := by
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2 with h1 | h1
        · omega
        · exact h1
      rw [hpe]; norm_num
    · have hpe : p = 11 := by
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11 with h1 | h1
        · omega
        · exact h1
      rw [hpe]; norm_num
