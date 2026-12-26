
theorem not_no_cycle_of_half_deriv_bound :
    ¬ (∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Squarefree M →
      (∑ p ∈ M.primeFactors, M / p) = N → 2 ∣ M → M / 2 ≤ N → False) := by
  intro h
  have e2 : ∀ x : ℕ, x ∈ (2 : ℕ).primeFactors ↔ x = 2 := by
    intro x
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, -⟩
      have hle : x ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
  have e3 : ∀ x : ℕ, x ∈ (3 : ℕ).primeFactors ↔ x = 3 := by
    intro x
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, -⟩
      have hle : x ≤ 3 := Nat.le_of_dvd (by norm_num) hd
      have h2 : x ≠ 2 := by
        rintro rfl
        norm_num at hd
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
  have hsq : Squarefree (6 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hpf : (6 : ℕ).primeFactors = ({2, 3} : Finset ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num)]
    ext x
    simp [e2, e3]
  have hsum : (∑ p ∈ (6 : ℕ).primeFactors, 6 / p) = 5 := by
    rw [hpf]
    norm_num
  refine h 6 5 (by decide) (by decide) hsq hsum (by decide) (by decide)
