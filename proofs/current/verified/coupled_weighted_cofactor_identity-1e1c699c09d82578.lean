import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: cycle_weighted_cofactor_form sha256=8f9ec02c29d0d4edc247dcd66da67bcde2a187d076c621d3558290e40d6f6e92
theorem nat_sub_mul_self_identity (N a : ℕ) : (N - a) * a = N * a - a ^ 2 := by
  rw [Nat.sub_mul, sq]

theorem sum_mul_sub_mul_le_sum_mul (s : Finset ℕ) (N : ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x ≤ N) : (∑ x ∈ s, (N - f x) * f x) = ∑ x ∈ s, (N * f x - f x ^ 2) := by
  apply Finset.sum_congr rfl
  intro x hx
  exact nat_sub_mul_self_identity N (f x)

theorem weighted_cofactor_sum_identity_proof (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = N * (∑ p ∈ M.primeFactors, M / p) - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
  have hle : ∀ p ∈ M.primeFactors, M / p ≤ N := by
    intro p hp
    rw [← hMN]
    exact Finset.single_le_sum (fun x hx => Nat.zero_le (M / x)) hp
  calc
    ∑ p ∈ M.primeFactors, (N - M / p) * (M / p)
        = ∑ p ∈ M.primeFactors, (N * (M / p) - (M / p) ^ 2) :=
          sum_mul_sub_mul_le_sum_mul M.primeFactors N (fun p => M / p) hle
    _ = ∑ p ∈ M.primeFactors, N * (M / p) - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
          apply Finset.sum_tsub_distrib
          intro p hp
          have hpN : M / p ≤ N := hle p hp
          calc (M / p) ^ 2 = (M / p) * (M / p) := by ring
            _ ≤ N * (M / p) := Nat.mul_le_mul_right (M / p) hpN
    _ = N * (∑ p ∈ M.primeFactors, M / p) - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
          rw [Finset.mul_sum]

theorem cycle_weighted_cofactor_form (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = N ^ 2 - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
  rw [weighted_cofactor_sum_identity_proof M N hM hsqM hMN, hMN, sq]
-- simp.AI include end: cycle_weighted_cofactor_form


set_option autoImplicit false in
theorem coupled_weighted_cofactor_identity (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = N ^ 2 - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
  have localFact0 := @cycle_weighted_cofactor_form
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
