import Mathlib

theorem odd_of_primeFactors_odd (M : ℕ) (hM : 2 ≤ M)
    (hprime : ∀ p ∈ M.primeFactors, p ≠ 2) : Odd M := by
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  have h2 : 2 ∣ M := (even_iff_two_dvd).mp h
  have hmem : 2 ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2, by omega⟩
  exact hprime 2 hmem rfl
