-- simp.AI include begin: weighted_weight_split_31p30 sha256=0d6be26cd533ed19e0216ac80626c7ed85454806ca0bd74f0392e822cb5681ff
-- simp.AI include begin: deriv_linear_weight_31p30 sha256=ab1a2c6374baac5f99a51bdd5bf2c7f69ed472d0d00edd9a66d01c31810e920f
theorem deriv_linear_weight_31p30 (p N : ℕ) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    (∑ q ∈ N.primeFactors, ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ))
      = 930 * (p : ℤ) * ((N.primeFactors.card : ℤ) - 1)
        + 900 * (N.primeFactors.card : ℤ) := by
  have key : ∀ q ∈ N.primeFactors,
      ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ)
        = 30 * (N : ℤ) - 31 * ((N / q : ℕ) : ℤ) := by
    intro q hq
    have hpr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have h31 : 31 ≤ 30 * q := by
      have h2 : 2 ≤ q := hpr.two_le
      omega
    have hdiv : q * (N / q) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
    have hcast : ((30 * q - 31 : ℕ) : ℤ) = 30 * (q : ℤ) - 31 := by
      rw [Nat.cast_sub h31]
      push_cast
      ring
    have hNq : (N : ℤ) = (q : ℤ) * ((N / q : ℕ) : ℤ) := by
      have h := hdiv
      exact_mod_cast h.symm
    rw [hcast, hNq]
    ring
  have hsumcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = 30 * (p : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hderiv
    push_cast at h
    exact h
  have hNz : (N : ℤ) = 31 * (p : ℤ) + 30 := by
    rw [hN]
    push_cast
    ring
  calc (∑ q ∈ N.primeFactors, ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ))
      = ∑ q ∈ N.primeFactors, (30 * (N : ℤ) - 31 * ((N / q : ℕ) : ℤ)) :=
        Finset.sum_congr rfl key
    _ = (N.primeFactors.card : ℤ) * (30 * (N : ℤ))
          - 31 * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ = 930 * (p : ℤ) * ((N.primeFactors.card : ℤ) - 1)
          + 900 * (N.primeFactors.card : ℤ) := by
        rw [hsumcast, hNz]
        ring
-- simp.AI include end: deriv_linear_weight_31p30

theorem weighted_weight_split_31p30 (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    (∑ q ∈ N.primeFactors, (30 * q - 31) * (N / q)) = 930 * p * (N.primeFactors.card - 1) + 900 * N.primeFactors.card := by
  have h := deriv_linear_weight_31p30 p N hN hderiv
  have hN2 : 2 ≤ N := by omega
  have hcard : 1 ≤ N.primeFactors.card := by
    obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
    exact Finset.one_le_card.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hrprime, hrdvd, by omega⟩⟩
  have hcast : ((∑ q ∈ N.primeFactors, (30 * q - 31) * (N / q) : ℕ) : ℤ)
      = ∑ q ∈ N.primeFactors, ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    push_cast
    ring
  have hR : ((930 * p * (N.primeFactors.card - 1) + 900 * N.primeFactors.card : ℕ) : ℤ)
      = 930 * (p : ℤ) * ((N.primeFactors.card : ℤ) - 1) + 900 * (N.primeFactors.card : ℤ) := by
    have hc : ((N.primeFactors.card - 1 : ℕ) : ℤ) = (N.primeFactors.card : ℤ) - 1 := by
      have : ((N.primeFactors.card - 1 : ℕ) : ℤ) + 1 = (N.primeFactors.card : ℤ) := by
        push_cast
        omega
      omega
    push_cast
    rw [hc]
  have h1 : ((∑ q ∈ N.primeFactors, (30 * q - 31) * (N / q) : ℕ) : ℤ)
      = ((930 * p * (N.primeFactors.card - 1) + 900 * N.primeFactors.card : ℕ) : ℤ) := by
    rw [hcast, h, hR]
  exact_mod_cast h1
-- simp.AI include end: weighted_weight_split_31p30

theorem weighted_omega_upper_31p30 (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    930 * p * (N.primeFactors.card - 1) + 900 * N.primeFactors.card ≤ 900 * p ^ 2 * N.primeFactors.card := by
  have hid := weighted_weight_split_31p30 p N hp hp7 hsq hN hderiv
  have hbound : ∀ q ∈ N.primeFactors, (30 * q - 31) * (N / q) ≤ 900 * p ^ 2 := by
    intro q hq
    have h1 : (30 * q - 31) ≤ 30 * q := by omega
    have h2 : (30 * q - 31) * (N / q) ≤ 30 * q * (N / q) := Nat.mul_le_mul_right _ h1
    have hdiv : q * (N / q) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
    have h3 : 30 * q * (N / q) = 30 * N := by
      rw [mul_assoc, hdiv]
    have h4 : 30 * N ≤ 900 * p ^ 2 := by
      rw [hN]; nlinarith
    omega
  have hsum : (∑ q ∈ N.primeFactors, (30 * q - 31) * (N / q)) ≤ N.primeFactors.card * (900 * p ^ 2) := by
    calc (∑ q ∈ N.primeFactors, (30 * q - 31) * (N / q))
        ≤ ∑ _q ∈ N.primeFactors, (900 * p ^ 2) := Finset.sum_le_sum hbound
      _ = N.primeFactors.card * (900 * p ^ 2) := by simp
  rw [← hid]
  calc (∑ q ∈ N.primeFactors, (30 * q - 31) * (N / q))
      ≤ N.primeFactors.card * (900 * p ^ 2) := hsum
    _ = 900 * p ^ 2 * N.primeFactors.card := by ring
