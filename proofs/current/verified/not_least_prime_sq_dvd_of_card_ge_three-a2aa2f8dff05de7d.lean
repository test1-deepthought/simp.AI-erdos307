import Mathlib
theorem not_least_prime_sq_dvd_of_card_ge_three :
    ¬ (∀ (M N r : ℕ), 2 ≤ N → Squarefree N → r ∈ N.primeFactors →
      (∀ q ∈ N.primeFactors, r ≤ q) → 3 ≤ N.primeFactors.card →
      (∑ q ∈ N.primeFactors, N / q) = M → r ^ 2 ∣ N) := by
  intro h
  have hpl : Nat.primeFactorsList 105 = [3, 5, 7] := by norm_num [Nat.primeFactorsList]
  have hpf : Nat.primeFactors 105 = {3, 5, 7} := by
    simp [Nat.primeFactors, hpl]
  have hsq : Squarefree 105 := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num), hpl]
    decide
  have hbad := h 71 105 3 (by norm_num) hsq (by simp [hpf])
    (by intro q hq; simp [hpf] at hq; omega) (by simp [hpf]) (by simp [hpf])
  norm_num at hbad
