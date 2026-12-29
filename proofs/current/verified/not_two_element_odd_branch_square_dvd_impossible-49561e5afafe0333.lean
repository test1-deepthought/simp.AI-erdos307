import Mathlib

theorem not_two_element_odd_branch_square_dvd_impossible :
    ¬ (∀ M N q1 q2 : ℕ, Nat.Prime q1 → Nat.Prime q2 → Odd q1 → Odd q2 →
      M = q1 + q2 → N = q1 * q2 → 4 ≤ M.primeFactors.card →
      (∀ p ∈ M.primeFactors, p ≠ 2 → p ∣ q2 ^ 2 + M / p) → False) := by
  intro h
  have hfac : (330 : ℕ).primeFactors = ({2, 3, 5, 11} : Finset ℕ) := by
    ext p
    rw [Nat.mem_primeFactors]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      have h330 : (330 : ℕ) = 2 * 3 * 5 * 11 := by norm_num
      rw [h330] at hdvd
      rcases (hp.dvd_mul.mp hdvd) with hA | h11
      · rcases (hp.dvd_mul.mp hA) with hB | h5
        · rcases (hp.dvd_mul.mp hB) with h2 | h3
          · have hp2 := (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2
            rcases hp2 with h1 | h2eq
            · exact absurd h1 hp.ne_one
            · exact Or.inl h2eq
          · have hp3 := (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3
            rcases hp3 with h1 | h3eq
            · exact absurd h1 hp.ne_one
            · exact Or.inr (Or.inl h3eq)
        · have hp5 := (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5
          rcases hp5 with h1 | h5eq
          · exact absurd h1 hp.ne_one
          · exact Or.inr (Or.inr (Or.inl h5eq))
      · have hp11 := (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11
        rcases hp11 with h1 | h11eq
        · exact absurd h1 hp.ne_one
        · exact Or.inr (Or.inr (Or.inr h11eq))
    · rintro (hp2 | hp3 | hp5 | hp11)
      · subst p
        norm_num
      · subst p
        norm_num
      · subst p
        norm_num
      · subst p
        norm_num
  apply h 330 26441 137 193
  · norm_num
  · norm_num
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [hfac]
    decide
  · intro p hp hp2
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd rfl hp2
    · norm_num
    · norm_num
    · norm_num
