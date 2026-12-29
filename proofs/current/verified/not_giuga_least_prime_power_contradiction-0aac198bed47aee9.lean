import Mathlib

theorem not_giuga_least_prime_power_contradiction :
    ¬ (∀ (M r : ℕ), 2 ≤ M → Squarefree M → Odd M → 20 ≤ M.primeFactors.card →
      r ∈ M.primeFactors → (∀ q ∈ M.primeFactors, r ≤ q) → False) := by
  intro h
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}
  let M : ℕ := ∏ p ∈ S, p
  have hpS : ∀ p ∈ S, Nat.Prime p := by
    decide
  have hpf : M.primeFactors = S := by
    dsimp [M]
    exact Nat.primeFactors_prod hpS
  have hmem3 : (3 : ℕ) ∈ M.primeFactors := by
    rw [hpf]
    decide
  have h3dvd : 3 ∣ M := (Nat.mem_primeFactors.mp hmem3).2.1
  have hMne : M ≠ 0 := (Nat.mem_primeFactors.mp hmem3).2.2
  have hM2 : 2 ≤ M := by
    obtain ⟨t, ht⟩ := h3dvd
    have htpos : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at ht
      exact hMne ht
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr htpos
    nlinarith
  have hsq : Squarefree M := by
    have h0 := Nat.squarefree_prod_primeFactors M
    rw [hpf] at h0
    simpa [M] using h0
  have hodd : Odd M := by
    have oddprod : ∀ T : Finset ℕ, (∀ p ∈ T, Odd p) → Odd (∏ p ∈ T, p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
          intro hT
          rw [Finset.prod_insert ha]
          have haodd : Odd a := hT a (Finset.mem_insert_self a T)
          have hTrest : ∀ p ∈ T, Odd p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
          obtain ⟨u, hu⟩ := haodd
          obtain ⟨v, hv⟩ := ih hTrest
          exact ⟨2 * u * v + u + v, by rw [hu, hv]; ring⟩
    apply oddprod S
    intro p hp
    simp [S] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  have hcard : 20 ≤ M.primeFactors.card := by
    rw [hpf]
    decide
  have hrmin : ∀ q ∈ M.primeFactors, 3 ≤ q := by
    intro q hq
    rw [hpf] at hq
    simp [S] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  exact h M 3 hM2 hsq hodd hcard hmem3 hrmin