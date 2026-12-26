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
