theorem no_cycle_235p_at_card_one (p N : ℕ) (hp : p.Prime)
    (hN : N = 31 * p + 30) (hsq : Squarefree N)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hcard : N.primeFactors.card ≤ 1) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hN2 : 1 < N := by omega
  have hne : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hN2
  have hc1 : N.primeFactors.card = 1 := by
    have hpos : 0 < N.primeFactors.card := Finset.card_pos.mpr hne
    omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
  have hqm : q ∈ N.primeFactors := by rw [hq]; simp
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqm
  have hdiv : q * (N / q) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hqm)
  have hsumcast : (∑ x ∈ N.primeFactors, ((N / x : ℕ) : ℤ)) = 30 * (p : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hderiv
    push_cast at h
    exact h
  have hweight : (∑ x ∈ N.primeFactors, ((30 * x - 31 : ℕ) : ℤ) * ((N / x : ℕ) : ℤ))
      = 930 * (p : ℤ) * ((N.primeFactors.card : ℤ) - 1)
        + 900 * (N.primeFactors.card : ℤ) := by
    have key : ∀ x ∈ N.primeFactors,
        ((30 * x - 31 : ℕ) : ℤ) * ((N / x : ℕ) : ℤ)
          = 30 * (N : ℤ) - 31 * ((N / x : ℕ) : ℤ) := by
      intro x hx
      have hpr : Nat.Prime x := Nat.prime_of_mem_primeFactors hx
      have h31 : 31 ≤ 30 * x := by
        have h2 : 2 ≤ x := hpr.two_le
        omega
      have hxd : x * (N / x) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hx)
      have hcast : ((30 * x - 31 : ℕ) : ℤ) = 30 * (x : ℤ) - 31 := by
        rw [Nat.cast_sub h31]
        push_cast
        ring
      have hNx : (N : ℤ) = (x : ℤ) * ((N / x : ℕ) : ℤ) := by
        have h := hxd
        exact_mod_cast h.symm
      rw [hcast, hNx]
      ring
    have hNz : (N : ℤ) = 31 * (p : ℤ) + 30 := by
      rw [hN]
      push_cast
      ring
    calc (∑ x ∈ N.primeFactors, ((30 * x - 31 : ℕ) : ℤ) * ((N / x : ℕ) : ℤ))
        = ∑ x ∈ N.primeFactors, (30 * (N : ℤ) - 31 * ((N / x : ℕ) : ℤ)) :=
          Finset.sum_congr rfl key
      _ = (N.primeFactors.card : ℤ) * (30 * (N : ℤ))
            - 31 * (∑ x ∈ N.primeFactors, ((N / x : ℕ) : ℤ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ = 930 * (p : ℤ) * ((N.primeFactors.card : ℤ) - 1)
            + 900 * (N.primeFactors.card : ℤ) := by
          rw [hsumcast, hNz]
          ring
  rw [hq, Finset.sum_singleton, Finset.card_singleton] at hweight
  have h1 : ((30 * q - 31 : ℕ) : ℤ) * ((N / q : ℕ) : ℤ) = 900 := by
    rw [hweight]
    ring
  have hcast : ((30 * q - 31 : ℕ) : ℤ) = 30 * (q : ℤ) - 31 := by
    have h31 : 31 ≤ 30 * q := by
      have h2 : 2 ≤ q := hqprime.two_le
      omega
    rw [Nat.cast_sub h31]
    push_cast
    ring
  rw [hcast] at h1
  have hqcast : (N : ℤ) = (q : ℤ) * ((N / q : ℕ) : ℤ) := by
    have h := hdiv
    exact_mod_cast h.symm
  have h3 : 30 * (N : ℤ) - 31 * ((N / q : ℕ) : ℤ) = 900 := by
    have h4 : 30 * (N : ℤ) - 31 * ((N / q : ℕ) : ℤ)
        = (30 * (q : ℤ) - 31) * ((N / q : ℕ) : ℤ) := by
      rw [hqcast]
      ring
    rw [h4]
    exact h1
  have hNz : (N : ℤ) = 31 * (p : ℤ) + 30 := by
    rw [hN]
    push_cast
    ring
  have h6 : ((N / q : ℕ) : ℤ) = 30 * (p : ℤ) := by linarith [h3, hNz]
  have h5 : N / q = 30 * p := by exact_mod_cast h6
  have h7 : 30 * p * q = 31 * p + 30 := by
    calc 30 * p * q = q * (N / q) := by rw [h5]; ring
      _ = N := hdiv
      _ = 31 * p + 30 := hN
  have hd : p ∣ 31 * p + 30 := ⟨30 * q, by rw [← h7]; ring⟩
  have h8 : p ∣ 30 := (Nat.dvd_add_right (dvd_mul_left p 31)).mp hd
  obtain ⟨k, hk⟩ := h8
  have hpp : p * p ∣ N := by
    refine ⟨k * q, ?_⟩
    calc N = 31 * p + 30 := hN
      _ = 30 * p * q := h7.symm
      _ = (p * k) * p * q := by rw [hk]
      _ = p * p * (k * q) := by ring
  have hu : IsUnit p := hsq p hpp
  have hp1 : p = 1 := Nat.isUnit_iff.mp hu
  omega
