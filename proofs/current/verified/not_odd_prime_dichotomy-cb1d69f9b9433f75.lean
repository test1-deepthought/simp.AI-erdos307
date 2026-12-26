theorem not_odd_prime_dichotomy :
    ¬ (∀ N : ℕ, 3 ≤ N → Odd N → Squarefree N →
      (∑ q ∈ N.primeFactors, N / q) ≠ N → N.primeFactors.card ≠ 1) := by
  intro h
  have h3 : Nat.Prime (3 : ℕ) := by norm_num
  have hsf : Squarefree (3 : ℕ) := h3.squarefree
  have hpf : (3 : ℕ).primeFactors = {3} := h3.primeFactors
  refine h 3 (by norm_num) ⟨1, by norm_num⟩ hsf ?_ ?_
  · rw [hpf]
    simp
  · rw [hpf]
    simp
