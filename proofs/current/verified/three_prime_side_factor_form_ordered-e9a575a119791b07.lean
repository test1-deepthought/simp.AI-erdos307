theorem prod_primeFactors_squarefree' (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem three_prime_side_factor_form_ordered (N : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hcard : N.primeFactors.card = 3) :
    ∃ q1 q2 q3 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ Nat.Prime q3 ∧ q1 < q2 ∧ q2 < q3 ∧
      N = q1 * q2 * q3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hcard
  have hpx : x ∈ N.primeFactors := by rw [hS]; simp
  have hpy : y ∈ N.primeFactors := by rw [hS]; simp
  have hpz : z ∈ N.primeFactors := by rw [hS]; simp
  have hPx : Nat.Prime x := Nat.prime_of_mem_primeFactors hpx
  have hPy : Nat.Prime y := Nat.prime_of_mem_primeFactors hpy
  have hPz : Nat.Prime z := Nat.prime_of_mem_primeFactors hpz
  have hprod : N = x * y * z := by
    have h := prod_primeFactors_squarefree' N hsq
    rw [hS] at h
    rw [h]
    simp [hxy, hxz, hyz]
    ring
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact ⟨x, y, z, hPx, hPy, hPz, h1, h2, hprod⟩
    · have hzy : z < y := h2
      rcases lt_or_gt_of_ne hxz with h3 | h3
      · exact ⟨x, z, y, hPx, hPz, hPy, h3, hzy, by rw [hprod]; ring⟩
      · have hzx : z < x := h3
        exact ⟨z, x, y, hPz, hPx, hPy, hzx, h1, by rw [hprod]; ring⟩
  · have hyx : y < x := h1
    rcases lt_or_gt_of_ne hxz with h3 | h3
    · have hxz' : x < z := h3
      exact ⟨y, x, z, hPy, hPx, hPz, hyx, hxz', by rw [hprod]; ring⟩
    · have hzx : z < x := h3
      rcases lt_or_gt_of_ne hyz with h2 | h2
      · exact ⟨y, z, x, hPy, hPz, hPx, h2, hzx, by rw [hprod]; ring⟩
      · have hzy : z < y := h2
        exact ⟨z, y, x, hPz, hPy, hPx, hzy, hyx, by rw [hprod]; ring⟩
