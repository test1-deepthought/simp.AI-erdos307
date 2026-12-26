import Mathlib

theorem not_cofactor_prod_dvd_general_squarefree :
    ¬ (∀ (M : ℕ), 2 ≤ M → Squarefree M →
      M ∣ ∏ p ∈ M.primeFactors, (p * (∑ r ∈ M.primeFactors, M / r) - M + M / p)) := by
  intro h
  have hsq : Squarefree (6 : ℕ) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hdvd
    have hle : x * x ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hxle2 : x ≤ 2 := by nlinarith [hle]
    interval_cases x
    · norm_num at hdvd
    · exact Nat.not_prime_one hx
    · norm_num at hdvd
  have h6 := h 6 (by norm_num) hsq
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by norm_num [Nat.primeFactors]
  rw [hpf] at h6
  norm_num at h6