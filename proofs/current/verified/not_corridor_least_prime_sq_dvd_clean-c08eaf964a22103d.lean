
theorem not_corridor_least_prime_sq_dvd_clean :
    ¬ (∀ M N r : ℕ, 2 ≤ M → Squarefree M → N = (∑ p ∈ M.primeFactors, M / p) →
        r ∈ M.primeFactors → r ^ 2 ∣ N - M / r) := by
  intro h
  have hsq : Squarefree 6 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hdvd
    have hx2 : 2 ≤ x := hx.two_le
    have hle : x * x ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hxle : x ≤ 2 := by nlinarith
    have hxeq : x = 2 := by omega
    subst hxeq
    obtain ⟨k, hk⟩ := hdvd
    omega
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)]
    norm_num
  have hsum : (5 : ℕ) = ∑ p ∈ (6 : ℕ).primeFactors, 6 / p := by
    rw [hpf]; norm_num
  have hmem : (2 : ℕ) ∈ (6 : ℕ).primeFactors := by
    rw [hpf]; simp
  have h1 := h 6 5 2 (by norm_num) hsq hsum hmem
  norm_num at h1
