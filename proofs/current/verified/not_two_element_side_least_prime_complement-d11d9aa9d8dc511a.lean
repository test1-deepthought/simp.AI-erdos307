import Mathlib

theorem not_two_element_side_least_prime_complement :
    ¬ (∀ M N r : ℕ, 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M →
      (∑ p ∈ M.primeFactors, M / p) = N → r ∈ M.primeFactors →
      ∃ t : ℕ, 1 ≤ t ∧ N = M / r + r * t ∧ Nat.Coprime r t) := by
  intro h
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have h1 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (30 : ℕ) = 2 * 15 by norm_num,
      Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (15 : ℕ) ≠ 0),
      show (15 : ℕ) = 3 * 5 by norm_num,
      Nat.primeFactors_mul (by norm_num : (3 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
      hp2.primeFactors, hp3.primeFactors, hp5.primeFactors]
    decide
  have hsum : (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 := by
    rw [h1]
    decide
  have hmem : (2 : ℕ) ∈ (30 : ℕ).primeFactors := by
    rw [h1]
    decide
  have hsq : Squarefree (30 : ℕ) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have hpd : p ∣ 30 := dvd_trans ⟨p, by ring⟩ hd
    have hmem30 : p ∈ (30 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd, by norm_num⟩
    rw [h1] at hmem30
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem30
    rcases hmem30 with rfl | rfl | rfl <;> norm_num at hd
  have hcop : Nat.Coprime 30 31 := by norm_num
  obtain ⟨t, ht1, htN, htc⟩ := h 30 31 2 (by norm_num) (by norm_num) hcop hsq hsum hmem
  have ht8 : t = 8 := by
    rw [show (30 : ℕ) / 2 = 15 from rfl] at htN
    omega
  rw [ht8] at htc
  exact absurd htc (by decide)
