-- discriminant obstruction for the two-element side of a squarefree derivative cycle

-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩
-- simp.AI include end: cycle_two_element_side

theorem cycle_two_element_disc (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ s : ℕ, M ^ 2 = 4 * N + s ^ 2 := by
  obtain ⟨q1, q2, hq1, hq2, hne, hNq, hMq⟩ :=
    cycle_two_element_side M N hM hN hsq hNM hcard
  have key : ∀ a b : ℕ, b ≤ a → (a + b) ^ 2 = 4 * (a * b) + (a - b) ^ 2 := by
    intro a b hab
    obtain ⟨d, rfl⟩ : ∃ d, a = d + b := ⟨a - b, (Nat.sub_add_cancel hab).symm⟩
    have hsub : d + b - b = d := Nat.add_sub_cancel d b
    rw [hsub]
    ring
  rcases Nat.le_total q2 q1 with h | h
  · rw [hMq, hNq]
    exact ⟨q1 - q2, key q1 q2 h⟩
  · rw [hMq, hNq]
    exact ⟨q2 - q1, by simpa [mul_comm, add_comm, add_left_comm] using key q2 q1 h⟩
