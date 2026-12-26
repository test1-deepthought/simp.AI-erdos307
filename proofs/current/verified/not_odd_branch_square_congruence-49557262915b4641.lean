theorem not_odd_branch_square_congruence : ¬ (∀ M N q1 q2 : ℕ, Squarefree N → M = q1 + q2 → N = q1 * q2 → (∑ r ∈ N.primeFactors, N / r) = M → Nat.Prime q1 → Nat.Prime q2 → q1 ≠ q2 → q1 ^ 2 ∣ (N + (q1 + q2) ^ 2) ∧ q2 ^ 2 ∣ (N + (q1 + q2) ^ 2)) := by
  intro h
  have hsq : Squarefree (15 : ℕ) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hd
    have hx2 : 2 ≤ x := hx.two_le
    have hle : x * x ≤ 15 := Nat.le_of_dvd (by norm_num) hd
    have hx3 : x ≤ 3 := by nlinarith
    interval_cases x <;> norm_num at hd
  have h3 : (3 : ℕ).primeFactors = {3} := by
    have h := Nat.primeFactors_prime_pow (k := 1) (p := 3) (by norm_num) (by norm_num)
    simpa using h
  have h5 : (5 : ℕ).primeFactors = {5} := by
    have h := Nat.primeFactors_prime_pow (k := 1) (p := 5) (by norm_num) (by norm_num)
    simpa using h
  have hD : (∑ r ∈ (15 : ℕ).primeFactors, 15 / r) = 8 := by
    have hm : (15 : ℕ).primeFactors = {3, 5} := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num), h3, h5]
      ext y
      simp [or_comm]
    rw [hm]
    norm_num
  have hres := h 8 15 3 5 hsq (by norm_num) (by norm_num) hD
    (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 5) (by norm_num : (3 : ℕ) ≠ 5)
  obtain ⟨h2, -⟩ := hres
  norm_num at h2
