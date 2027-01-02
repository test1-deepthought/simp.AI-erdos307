
theorem cycle_card_product_ge_least_prime_sq (M N p q : ℕ)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ s ∈ M.primeFactors, M / s) = N)
    (hNM : (∑ t ∈ N.primeFactors, N / t) = M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ s ∈ M.primeFactors, p ≤ s)
    (hq : q ∈ N.primeFactors) (hqmin : ∀ t ∈ N.primeFactors, q ≤ t) :
    p * q ≤ M.primeFactors.card * N.primeFactors.card := by
  have hpP : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hqP : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
  have hpM : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hqN : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
  have hM0 : M ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hN0 : N ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hp_pos : 0 < p := hpP.pos
  have hq_pos : 0 < q := hqP.pos
  have hA1 : (∑ s ∈ M.primeFactors, M / s) ≤ ∑ s ∈ M.primeFactors, M / p := by
    apply Finset.sum_le_sum
    intro s hs
    exact Nat.div_le_div_left (hpmin s hs) hp_pos
  have hAconst : (∑ s ∈ M.primeFactors, M / p) = M.primeFactors.card * (M / p) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  have hA2 : N ≤ M.primeFactors.card * (M / p) := by
    rw [← hMN]; exact hA1.trans_eq hAconst
  have hAmul : N * p ≤ M.primeFactors.card * M := by
    have h := Nat.mul_le_mul_right p hA2
    calc N * p ≤ (M.primeFactors.card * (M / p)) * p := h
      _ = M.primeFactors.card * ((M / p) * p) := by ring
      _ = M.primeFactors.card * M := by
            rw [mul_comm (M / p) p, Nat.mul_div_cancel' hpM]
  have hB1 : (∑ t ∈ N.primeFactors, N / t) ≤ ∑ t ∈ N.primeFactors, N / q := by
    apply Finset.sum_le_sum
    intro t ht
    exact Nat.div_le_div_left (hqmin t ht) hq_pos
  have hBconst : (∑ t ∈ N.primeFactors, N / q) = N.primeFactors.card * (N / q) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  have hB2 : M ≤ N.primeFactors.card * (N / q) := by
    rw [← hNM]; exact hB1.trans_eq hBconst
  have hBmul : M * q ≤ N.primeFactors.card * N := by
    have h := Nat.mul_le_mul_right q hB2
    calc M * q ≤ (N.primeFactors.card * (N / q)) * q := h
      _ = N.primeFactors.card * ((N / q) * q) := by ring
      _ = N.primeFactors.card * N := by
            rw [mul_comm (N / q) q, Nat.mul_div_cancel' hqN]
  have hmul := Nat.mul_le_mul hAmul hBmul
  have hpos : 0 < M * N := Nat.mul_pos (Nat.pos_of_ne_zero hM0) (Nat.pos_of_ne_zero hN0)
  have hle : (p * q) * (M * N) ≤ (M.primeFactors.card * N.primeFactors.card) * (M * N) := by
    rw [show (p * q) * (M * N) = (N * p) * (M * q) from by ring,
        show (M.primeFactors.card * N.primeFactors.card) * (M * N)
          = (M.primeFactors.card * M) * (N.primeFactors.card * N) from by ring]
    exact hmul
  exact Nat.le_of_mul_le_mul_right hle hpos
