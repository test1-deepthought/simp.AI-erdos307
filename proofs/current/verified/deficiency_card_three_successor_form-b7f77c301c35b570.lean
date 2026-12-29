-- simp.AI include begin: three_prime_side_factor_form_ordered sha256=e9a575a119791b078f6bc13090bd97d0fd8a560725aced424b415d63b637eb42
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
-- simp.AI include end: three_prime_side_factor_form_ordered

-- simp.AI include begin: three_prime_side_deriv_eq_prod_core sha256=7554f3483bc0187f726d0082e4aab8c15a42c47b1bd5d2242790cf2f43e8f3a2
theorem three_prime_side_deriv_eq_prod_core (N q1 q2 q3 : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hcardN : N.primeFactors.card = 3) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3) :
    (∑ q ∈ N.primeFactors, N / q) = q1 * q2 + q1 * q3 + q2 * q3 := by
  have hset : N.primeFactors = {q1, q2, q3} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      rw [hNfac] at hdvd
      rcases (hp.dvd_mul).mp hdvd with h12' | h3
      · rcases (hp.dvd_mul).mp h12' with h1 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp1).mp h1)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp h2))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp3).mp h3))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hp1, by rw [hNfac]; exact ⟨q2 * q3, by ring⟩, by omega⟩
      · exact ⟨hp2, by rw [hNfac]; exact ⟨q1 * q3, by ring⟩, by omega⟩
      · exact ⟨hp3, by rw [hNfac]; exact ⟨q1 * q2, by ring⟩, by omega⟩
  have hne12 : q1 ≠ q2 := by omega
  have hne13 : q1 ≠ q3 := by omega
  have hne23 : q2 ≠ q3 := by omega
  rw [hset, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton]
  have d1 : N / q1 = q2 * q3 := by
    have e : N = q1 * (q2 * q3) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q2 * q3) hp1.pos
  have d2 : N / q2 = q1 * q3 := by
    have e : N = q2 * (q1 * q3) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q1 * q3) hp2.pos
  have d3 : N / q3 = q1 * q2 := by
    have e : N = q3 * (q1 * q2) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q1 * q2) hp3.pos
  rw [d1, d2, d3]
  ring
-- simp.AI include end: three_prime_side_deriv_eq_prod_core

theorem deficiency_card_three_successor_form (N : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N) (hcard : N.primeFactors.card = 3) : ∃ q1 q2 q3 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ Nat.Prime q3 ∧ q1 < q2 ∧ q2 < q3 ∧ N = q1 * q2 * q3 ∧ (∑ q ∈ N.primeFactors, N / q) = q1 * q2 + q1 * q3 + q2 * q3 := by
  obtain ⟨q1, q2, q3, h1, h2, h3, h12, h23, hNfac⟩ := three_prime_side_factor_form_ordered N hN hsq hcard
  refine ⟨q1, q2, q3, h1, h2, h3, h12, h23, hNfac, ?_⟩
  exact three_prime_side_deriv_eq_prod_core N q1 q2 q3 hN hsq hcard h1 h2 h3 h12 h23 hNfac
