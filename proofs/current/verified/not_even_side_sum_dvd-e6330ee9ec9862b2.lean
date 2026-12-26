theorem not_even_side_sum_dvd :
    ¬ (∀ (q M : ℕ), M.primeFactors.card = 2 → 2 ∈ M.primeFactors →
      q ∈ M.primeFactors → q ≠ 2 → 2 ∣ q) := by
  intro h
  have h6 : (6 : ℕ).primeFactors = ({2, 3} : Finset ℕ) := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      have hp' : Nat.Prime p := hp
      have h63 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [h63] at hdvd
      rcases hp'.dvd_mul.mp hdvd with h2 | h3
      · left
        have hle : p ≤ 2 := Nat.le_of_dvd (show 0 < 2 by norm_num) h2
        have hge : 2 ≤ p := Nat.Prime.two_le hp'
        omega
      · right
        have hle : p ≤ 3 := Nat.le_of_dvd (show 0 < 3 by norm_num) h3
        have hge : 2 ≤ p := Nat.Prime.two_le hp'
        have hne : p ≠ 2 := by
          intro hh
          rw [hh] at h3
          norm_num at h3
        omega
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, by norm_num⟩
  have h1 : (6 : ℕ).primeFactors.card = 2 := by rw [h6]; decide
  have h2 : (2 : ℕ) ∈ (6 : ℕ).primeFactors := by rw [h6]; decide
  have h3 : (3 : ℕ) ∈ (6 : ℕ).primeFactors := by rw [h6]; decide
  have hbad := h 3 6 h1 h2 h3 (by decide)
  omega
