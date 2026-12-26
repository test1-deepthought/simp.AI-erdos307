import Mathlib

/-! ## Reciprocal excess on the odd half of the two-element branch

With the full odd-branch hypotheses (`q1 + q2 = 2*m` and
`q1*q2 = m + 2*D(m)`, `q1,q2` distinct odd primes) the summary `A = D(m)` satisfies
`3*(m+1) <= q1*q2 = m + 2*A`, hence `A >= m+2`, and since `m/r` is an exact
quotient for every prime `r | m` we get `S(m) = A/m > 1` (no squarefreeness of `m`
is needed for this step). -/

theorem odd_branch_prime_successor_recip_lower (m q1 q2 : ℕ) (hm : 2 ≤ m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (1 : ℚ) < ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹ := by
  set A := ∑ r ∈ m.primeFactors, m / r with hAdef
  have hq13 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq23 : 3 ≤ q2 := by
    have h2 := hq2.two_le
    have hne2 : q2 ≠ 2 := by
      intro h
      rw [h] at hodd2
      obtain ⟨k, hk⟩ := hodd2
      omega
    omega
  have hmax : m < q1 ∨ m < q2 := by
    by_contra h
    push_neg at h
    omega
  have hle : 3 * (m + 1) ≤ q1 * q2 := by
    rcases hmax with h | h
    · calc 3 * (m + 1) = (m + 1) * 3 := by ring
        _ ≤ q1 * q2 := Nat.mul_le_mul h hq23
    · calc 3 * (m + 1) = (m + 1) * 3 := by ring
        _ ≤ q2 * q1 := Nat.mul_le_mul h hq13
        _ = q1 * q2 := Nat.mul_comm q2 q1
  have hA : m + 2 ≤ A := by
    rw [hAdef]
    omega
  have hid : ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹ = (A : ℚ) / m := by
    rw [hAdef]
    have hM0 : (m : ℚ) ≠ 0 := by positivity
    have hstep : ∀ r ∈ m.primeFactors, (r : ℚ)⁻¹ = ((m / r : ℕ) : ℚ) / m := by
      intro r hr
      have hrdvd : r ∣ m := (Nat.mem_primeFactors.mp hr).2.1
      have hrne : (r : ℚ) ≠ 0 := by
        have := (Nat.prime_of_mem_primeFactors hr).ne_zero
        exact_mod_cast this
      have hmul : (r : ℚ) * ((m / r : ℕ) : ℚ) = (m : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hrdvd
      have h1 : (r : ℚ)⁻¹ * (m : ℚ) = ((m / r : ℕ) : ℚ) := by
        rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hrne, one_mul]
      rw [eq_div_iff hM0]
      exact h1
    calc ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹
        = ∑ r ∈ m.primeFactors, ((m / r : ℕ) : ℚ) / m := Finset.sum_congr rfl hstep
      _ = (∑ r ∈ m.primeFactors, ((m / r : ℕ) : ℚ)) / m := by rw [Finset.sum_div]
      _ = ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / m := by rw [Nat.cast_sum]
  rw [hid, one_lt_div (by positivity)]
  have hmA : (m : ℚ) < (A : ℚ) := by
    have : m < A := by omega
    exact_mod_cast this
  exact hmA
