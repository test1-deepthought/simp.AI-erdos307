theorem not_three_prime_side_least_prime_divisibility_contradiction : ¬ (∀ (M N q1 q2 q3 : ℕ), Nat.Prime q1 → Nat.Prime q2 → Nat.Prime q3 → q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 → N = q1 * q2 * q3 → Squarefree N → (∑ q ∈ N.primeFactors, N / q) = M → False) := by
  have h3 : Squarefree (3 : ℕ) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hdvd
    have hx2 : 2 ≤ x := hx.two_le
    have := Nat.le_of_dvd (by norm_num) hdvd
    nlinarith
  have h5 : Squarefree (5 : ℕ) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hdvd
    have hx2 : 2 ≤ x := hx.two_le
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have : x ≤ 2 := by nlinarith
    have hx' : x = 2 := by omega
    subst hx'
    norm_num at hdvd
  have hsq : Squarefree (30 : ℕ) := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.squarefree_mul_iff]
    refine ⟨by decide, Nat.squarefree_two, ?_⟩
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, h3, h5⟩
  have hpf : Nat.primeFactors 30 = {2, 3, 5} := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
    decide
  have hsum : (∑ q ∈ (30 : ℕ).primeFactors, 30 / q) = 31 := by
    rw [hpf]
    norm_num
  intro h
  exact h 31 30 2 3 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsq hsum