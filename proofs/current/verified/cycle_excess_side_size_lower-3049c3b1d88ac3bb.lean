-- simp.AI include begin: cycle_excess_least_prime_lt_card sha256=b0a05072acec235fb71da3a9c540b14ca6ef574505abc6626566633c1929ff7b
theorem cycle_excess_least_prime_lt_card (M N p : ℕ) (hM : 2 ≤ M)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N) (hlt : M < N)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ r ∈ M.primeFactors, p ≤ r) :
    p < M.primeFactors.card := by
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hle : ∀ r ∈ M.primeFactors, M / r ≤ M / p := by
    intro r hr
    have hrdvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
    have hpr : p ≤ r := hpmin r hr
    have h1 : (M / r) * r = M := Nat.div_mul_cancel hrdvd
    have h2 : (M / p) * p = M := Nat.div_mul_cancel hpdvd
    have h3 : (M / r) * p ≤ M := by
      calc (M / r) * p ≤ (M / r) * r := Nat.mul_le_mul_left _ hpr
        _ = M := h1
    have h4 : (M / r) * p ≤ (M / p) * p := by
      rw [h2]
      exact h3
    exact Nat.le_of_mul_le_mul_right h4 hpprime.pos
  have hsum : (∑ r ∈ M.primeFactors, M / r) ≤ M.primeFactors.card * (M / p) := by
    calc (∑ r ∈ M.primeFactors, M / r)
        ≤ ∑ r ∈ M.primeFactors, (M / p) := Finset.sum_le_sum hle
      _ = M.primeFactors.card * (M / p) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hNle : N ≤ M.primeFactors.card * (M / p) := by
    rw [← hMN]
    exact hsum
  have hMlt : M < M.primeFactors.card * (M / p) := lt_of_lt_of_le hlt hNle
  have hstep : M * p < (M.primeFactors.card * (M / p)) * p :=
    Nat.mul_lt_mul_of_pos_right hMlt hpprime.pos
  have hstep2 : (M.primeFactors.card * (M / p)) * p = M.primeFactors.card * M := by
    rw [Nat.mul_assoc, Nat.div_mul_cancel hpdvd]
  have hfin : M * p < M.primeFactors.card * M := by
    rw [← hstep2]
    exact hstep
  have hfin2 : M * p < M * M.primeFactors.card := by
    rwa [mul_comm M.primeFactors.card M] at hfin
  exact Nat.lt_of_mul_lt_mul_left hfin2
-- simp.AI include end: cycle_excess_least_prime_lt_card

theorem cycle_excess_side_size_lower (M N p : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N) (hlt : M < N)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ r ∈ M.primeFactors, p ≤ r) :
    p ^ (p + 1) ≤ M := by
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hcard : p + 1 ≤ M.primeFactors.card :=
    cycle_excess_least_prime_lt_card M N p hM hMN hlt hp hpmin
  have hle : (∏ r ∈ M.primeFactors, p) ≤ (∏ r ∈ M.primeFactors, r) :=
    Finset.prod_le_prod (fun r hr => hpmin r hr)
  have hconst : (∏ r ∈ M.primeFactors, p) = p ^ M.primeFactors.card := by
    rw [Finset.prod_const]
  have hprod : (∏ r ∈ M.primeFactors, r) = M := Nat.prod_primeFactors_of_squarefree hsqM
  have hpow : p ^ (p + 1) ≤ p ^ M.primeFactors.card :=
    Nat.pow_le_pow_right hpprime.pos hcard
  calc p ^ (p + 1) ≤ p ^ M.primeFactors.card := hpow
    _ = ∏ r ∈ M.primeFactors, p := hconst.symm
    _ ≤ ∏ r ∈ M.primeFactors, r := hle
    _ = M := hprod
