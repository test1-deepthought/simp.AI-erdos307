import Mathlib

theorem determinant_window_model :
    (2 : ℕ) * 21 = 10 + 2 ^ 2 * 8 ∧
    (3 : ℕ) * 10 = 21 + 3 ^ 2 * 1 ∧
    Nat.Prime 2 ∧ Nat.Prime 3 ∧
    Squarefree (10 : ℕ) ∧ Squarefree (21 : ℕ) ∧ Nat.Coprime 10 21 ∧
    (2 : ℕ) ∣ 10 ∧ (3 : ℕ) ∣ 21 ∧
    2 ^ 2 ≤ 10 ∧ 3 ^ 2 ≤ 21 ∧
    (∑ p ∈ (10 : ℕ).primeFactors, 10 / p) = 7 ∧ (7 : ℕ) ≠ 21 := by
  have h10 : Squarefree (10 : ℕ) := by
    have h : (10 : ℕ) = 2 * 5 := by norm_num
    rw [h, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Nat.prime_two.squarefree, ((by norm_num : Nat.Prime 5)).squarefree⟩
  have h21 : Squarefree (21 : ℕ) := by
    have h : (21 : ℕ) = 3 * 7 := by norm_num
    rw [h, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, ((by norm_num : Nat.Prime 3)).squarefree, ((by norm_num : Nat.Prime 7)).squarefree⟩
  have hpf10 : (10 : ℕ).primeFactors = {2, 5} := by
    have h : (10 : ℕ) = 2 * 5 := by norm_num
    rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
      (show Nat.Prime 2 by norm_num).primeFactors, (show Nat.Prime 5 by norm_num).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, h10, h21, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [hpf10]
  norm_num
