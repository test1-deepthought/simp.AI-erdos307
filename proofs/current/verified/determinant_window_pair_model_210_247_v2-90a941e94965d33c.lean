import Mathlib

theorem determinant_window_pair_model_210_247_v2 :
    (2 : ℕ) * 247 = 210 + 2 ^ 2 * 71 ∧
    (247 : ℕ) = (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) ∧
    (∑ q ∈ (247 : ℕ).primeFactors, 247 / q) = 32 ∧
    (32 : ℕ) ≠ 210 ∧
    (247 : ℕ).primeFactors = {13, 19} ∧
    (¬ ∃ v : ℕ, (13 : ℕ) * 210 = 247 + 13 ^ 2 * v) ∧
    (¬ ∃ v : ℕ, (19 : ℕ) * 210 = 247 + 19 ^ 2 * v) := by
  have hpf210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    have h : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
    rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (show Nat.Prime 2 by norm_num).primeFactors,
      (show Nat.Prime 3 by norm_num).primeFactors,
      (show Nat.Prime 5 by norm_num).primeFactors,
      (show Nat.Prime 7 by norm_num).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hpf247 : (247 : ℕ).primeFactors = {13, 19} := by
    have h : (247 : ℕ) = 13 * 19 := by norm_num
    rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
      (show Nat.Prime 13 by norm_num).primeFactors,
      (show Nat.Prime 19 by norm_num).primeFactors]
    ext x
    simp [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hsum210 : (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) = 247 := by
    rw [hpf210, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hsum247 : (∑ q ∈ (247 : ℕ).primeFactors, 247 / q) = 32 := by
    rw [hpf247, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hno13 : ¬ ∃ v : ℕ, (13 : ℕ) * 210 = 247 + 13 ^ 2 * v := by
    rintro ⟨v, hv⟩
    omega
  have hno19 : ¬ ∃ v : ℕ, (19 : ℕ) * 210 = 247 + 19 ^ 2 * v := by
    rintro ⟨v, hv⟩
    omega
  exact ⟨by norm_num, hsum210.symm, hsum247, by norm_num, hpf247, hno13, hno19⟩
