import Mathlib

theorem not_cycle_prime_not_dvd_cofactor_deriv :
    ¬ (∀ (M N : ℕ), 2 ≤ M → Squarefree M → (∀ p ∈ M.primeFactors, Nat.Prime p) →
        (∑ p ∈ M.primeFactors, M / p) = N →
        ∀ p ∈ M.primeFactors, ¬ p ∣ (∑ r ∈ (M / p).primeFactors, (M / p) / r)) := by
  have hpf2 : (2 : ℕ).primeFactors = {2} := by
    simpa using Nat.primeFactors_prime_pow (k := 1) (p := 2) (by norm_num) (by norm_num)
  have hpf3 : (3 : ℕ).primeFactors = {3} := by
    simpa using Nat.primeFactors_prime_pow (k := 1) (p := 3) (by norm_num) (by norm_num)
  have hpf5 : (5 : ℕ).primeFactors = {5} := by
    simpa using Nat.primeFactors_prime_pow (k := 1) (p := 5) (by norm_num) (by norm_num)
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have h : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), hpf2, hpf3, hpf5]
    decide
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    have h : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), hpf3, hpf5]
    decide
  have hD15 : (∑ r ∈ (15 : ℕ).primeFactors, (15 : ℕ) / r) = 8 := by
    rw [hpf15]
    norm_num
  have hsum30 : (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 := by
    rw [hpf30]
    norm_num
  have hsq30 : Squarefree 30 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hd
    have hx30 : x ∣ 30 := dvd_trans (dvd_mul_right x x) hd
    have hmem : x ∈ (30 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hx, hx30, by norm_num⟩
    rw [hpf30] at hmem
    simp at hmem
    rcases hmem with rfl | rfl | rfl <;> norm_num at hd
  have hpall : ∀ p ∈ (30 : ℕ).primeFactors, Nat.Prime p := by
    intro p hp
    rw [hpf30] at hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have h2mem : (2 : ℕ) ∈ (30 : ℕ).primeFactors := by
    rw [hpf30]
    simp
  intro H
  have h := H 30 31 (by norm_num) hsq30 hpall hsum30 2 h2mem
  exact h (by rw [show (30 : ℕ) / 2 = 15 from by norm_num, hD15]; norm_num)
