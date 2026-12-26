import Mathlib

theorem determinant_window_pair_model_30_31 :
    (2 : ℕ) * 31 = 30 + 2 ^ 2 * 8 ∧
    Nat.Prime 2 ∧ Squarefree (30 : ℕ) ∧ Squarefree (31 : ℕ) ∧ Nat.Coprime 30 31 ∧
    (2 : ℕ) ∣ 30 ∧ 2 ^ 2 ≤ 30 ∧ (31 : ℕ).primeFactors.card = 1 ∧
    (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 ∧
    ¬ ∃ v : ℕ, (31 : ℕ) * 30 = 31 + 31 ^ 2 * v := by
  have h6 : Squarefree (2 * 3 : ℕ) := by
    rw [Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Nat.prime_two.squarefree, ((by norm_num : Nat.Prime 3)).squarefree⟩
  have h30 : Squarefree (30 : ℕ) := by
    have h : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [h, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, h6, ((by norm_num : Nat.Prime 5)).squarefree⟩
  have h31 : Squarefree (31 : ℕ) := (by norm_num : Nat.Prime 31).squarefree
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have h : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (show Nat.Prime 2 by norm_num).primeFactors,
      (show Nat.Prime 3 by norm_num).primeFactors,
      (show Nat.Prime 5 by norm_num).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hpf31 : (31 : ℕ).primeFactors = {31} :=
    (show Nat.Prime 31 by norm_num).primeFactors
  have hcard31 : (31 : ℕ).primeFactors.card = 1 := by
    rw [hpf31]
    decide
  have hsum30 : (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 := by
    rw [hpf30, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num
  have hno : ¬ ∃ v : ℕ, (31 : ℕ) * 30 = 31 + 31 ^ 2 * v := by
    rintro ⟨v, hv⟩
    have h : (31 : ℕ) * 30 = 31 + 31 ^ 2 * v := hv
    omega
  exact ⟨by norm_num, by norm_num, h30, h31, by norm_num, by norm_num, by norm_num,
    hcard31, hsum30, hno⟩
