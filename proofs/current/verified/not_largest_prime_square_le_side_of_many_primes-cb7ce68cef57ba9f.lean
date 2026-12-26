import Mathlib

theorem not_largest_prime_square_le_side_of_many_primes : ¬ (∀ M S : ℕ, 2 ≤ M → Squarefree M → S ∈ M.primeFactors → (∀ p ∈ M.primeFactors, p ≤ S) → 3 ≤ M.primeFactors.card → S ^ 2 ≤ M) := by
  intro h
  have hpf : Nat.primeFactors 42 = {2, 3, 7} := by norm_num [Nat.primeFactors]
  have hmem : 7 ∈ Nat.primeFactors 42 := by rw [hpf]; simp
  have hmax : ∀ p ∈ Nat.primeFactors 42, p ≤ 7 := by
    intro p hp
    rw [hpf] at hp
    simp at hp
    omega
  have hcard : 3 ≤ (Nat.primeFactors 42).card := by rw [hpf]; simp
  have hsq : Squarefree 42 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hpdiv
    have hle : x * x ≤ 42 := Nat.le_of_dvd (by norm_num) hpdiv
    have hxle : x ≤ 6 := by nlinarith [Nat.zero_le x]
    have hxge : 2 ≤ x := hx.two_le
    interval_cases x <;> norm_num at hx
    all_goals norm_num at hpdiv
  have hle : 7 ^ 2 ≤ 42 := h 42 7 (by norm_num) hsq hmem hmax hcard
  norm_num at hle