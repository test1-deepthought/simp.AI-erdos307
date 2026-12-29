-- cycle_235p_least_prime_lt_card_mul

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

theorem cycle_235p_least_prime_lt_card_mul (p N r : ℕ) (hp7 : 7 ≤ p) (hpbig : 870 < p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    29 * r < 30 * N.primeFactors.card := by
  have hN2 : 2 ≤ N := by omega
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrpos : 0 < r := hrprime.pos
  have hsum_le :
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹))
        ≤ (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by
    calc
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹))
          ≤ ∑ q ∈ N.primeFactors, ((r : ℚ)⁻¹) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
            have hqr : r ≤ q := hrmin q hq
            have hrq0 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
            have hqrq : (r : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqr
            exact inv_anti₀ hrq0 hqrq
      _ = (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by simp
  have hinv :
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹)) = (30 * (p : ℚ)) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN2 hsq, hderiv]
    push_cast
    ring
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hNq : (N : ℚ) = 31 * (p : ℚ) + 30 := by exact_mod_cast hN
  have hpbigq : (870 : ℚ) < (p : ℚ) := by exact_mod_cast hpbig
  have hratio : (29 : ℚ) / 30 < (30 * (p : ℚ)) / (N : ℚ) := by
    rw [lt_div_iff₀ hNpos]
    nlinarith
  have hcardq : (29 : ℚ) / 30 < (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by
    rw [← hinv] at hratio
    exact lt_of_lt_of_le hratio hsum_le
  by_contra hnot
  have hle_nat : 30 * N.primeFactors.card ≤ 29 * r := by omega
  have hle_q : (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) ≤ (29 : ℚ) / 30 := by
    have hcast : (30 : ℚ) * (N.primeFactors.card : ℚ) ≤ 29 * (r : ℚ) := by
      exact_mod_cast hle_nat
    have hrqpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
    have hdiv : (N.primeFactors.card : ℚ) / (r : ℚ) ≤ (29 : ℚ) / 30 := by
      rw [div_le_iff₀ hrqpos]
      nlinarith
    simpa [div_eq_mul_inv] using hdiv
  exact not_lt_of_ge hle_q hcardq
