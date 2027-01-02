theorem cycle_two_sided_prime_card_product
    (M N p q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ r ∈ M.primeFactors, p ≤ r)
    (hq : q ∈ N.primeFactors) (hqmin : ∀ s ∈ N.primeFactors, q ≤ s) :
    p * q ≤ M.primeFactors.card * N.primeFactors.card := by
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hqdvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
  have hleM : ∀ r ∈ M.primeFactors, M / r ≤ M / p := by
    intro r hr
    have hrdvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
    have hpr : p ≤ r := hpmin r hr
    have h1 : (M / r) * r = M := Nat.div_mul_cancel hrdvd
    have h2 : (M / p) * p = M := Nat.div_mul_cancel hpdvd
    have h3 : (M / r) * p ≤ (M / r) * r := Nat.mul_le_mul_left _ hpr
    rw [h1] at h3
    have h4 : (M / r) * p ≤ (M / p) * p := by rw [h2]; exact h3
    exact Nat.le_of_mul_le_mul_right h4 hpP.pos
  have hsumM : (∑ r ∈ M.primeFactors, M / r) ≤ M.primeFactors.card * (M / p) := by
    calc (∑ r ∈ M.primeFactors, M / r)
        ≤ ∑ r ∈ M.primeFactors, (M / p) := Finset.sum_le_sum hleM
      _ = M.primeFactors.card * (M / p) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hleN : ∀ s ∈ N.primeFactors, N / s ≤ N / q := by
    intro s hs
    have hsdvd : s ∣ N := (Nat.mem_primeFactors.mp hs).2.1
    have hqs : q ≤ s := hqmin s hs
    have h1 : (N / s) * s = N := Nat.div_mul_cancel hsdvd
    have h2 : (N / q) * q = N := Nat.div_mul_cancel hqdvd
    have h3 : (N / s) * q ≤ (N / s) * s := Nat.mul_le_mul_left _ hqs
    rw [h1] at h3
    have h4 : (N / s) * q ≤ (N / q) * q := by rw [h2]; exact h3
    have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    exact Nat.le_of_mul_le_mul_right h4 hqP.pos
  have hsumN : (∑ s ∈ N.primeFactors, N / s) ≤ N.primeFactors.card * (N / q) := by
    calc (∑ s ∈ N.primeFactors, N / s)
        ≤ ∑ s ∈ N.primeFactors, (N / q) := Finset.sum_le_sum hleN
      _ = N.primeFactors.card * (N / q) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hA : p * N ≤ M.primeFactors.card * M := by
    have hstep1 : p * N ≤ p * (M.primeFactors.card * (M / p)) := by
      rw [← hMN]
      exact Nat.mul_le_mul_left p hsumM
    have hstep2 : p * (M.primeFactors.card * (M / p)) = M.primeFactors.card * M := by
      calc p * (M.primeFactors.card * (M / p))
          = M.primeFactors.card * (p * (M / p)) := by ring
        _ = M.primeFactors.card * M := by rw [Nat.mul_div_cancel' hpdvd]
    exact hstep2 ▸ hstep1
  have hB : q * M ≤ N.primeFactors.card * N := by
    have hstep1 : q * M ≤ q * (N.primeFactors.card * (N / q)) := by
      rw [← hNM]
      exact Nat.mul_le_mul_left q hsumN
    have hstep2 : q * (N.primeFactors.card * (N / q)) = N.primeFactors.card * N := by
      calc q * (N.primeFactors.card * (N / q))
          = N.primeFactors.card * (q * (N / q)) := by ring
        _ = N.primeFactors.card * N := by rw [Nat.mul_div_cancel' hqdvd]
    exact hstep2 ▸ hstep1
  have hmul := Nat.mul_le_mul hA hB
  have hmul' : (p * q) * (M * N) ≤ (M.primeFactors.card * N.primeFactors.card) * (M * N) := by
    calc (p * q) * (M * N) = (p * N) * (q * M) := by ring
      _ ≤ (M.primeFactors.card * M) * (N.primeFactors.card * N) := hmul
      _ = (M.primeFactors.card * N.primeFactors.card) * (M * N) := by ring
  exact Nat.le_of_mul_le_mul_right hmul' (Nat.mul_pos (by omega) (by omega))
