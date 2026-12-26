theorem cycle_sq_bound_window (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hq : q ∈ N.primeFactors) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) :
    q ≤ M / q + (M - M / q) := by
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqP.pos
  have hNne : N ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hmulq : q * (N / q) = N := Nat.mul_div_cancel' hdvd
  have hex : ∃ r ∈ N.primeFactors, r ≠ q := by
    by_contra hcon
    push_neg at hcon
    have hsub : N.primeFactors ⊆ {q} := fun x hx => by simp [hcon x hx]
    have hcard : N.primeFactors.card ≤ 1 := by
      have h := Finset.card_le_card hsub
      simpa using h
    have hcardpos : 0 < N.primeFactors.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hcard1 : N.primeFactors.card = 1 := by omega
    obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hcard1
    have hqq : q = q' := by
      have hqmem : q ∈ ({q'} : Finset ℕ) := by rw [← hq']; exact hq
      simpa using hqmem
    have hNq : N = q := by
      have hprod : ∏ x ∈ N.primeFactors, x = N := Nat.prod_primeFactors_of_squarefree hsq
      rw [hq', Finset.prod_singleton] at hprod
      rw [← hprod, ← hqq]
    have hsum : (∑ x ∈ N.primeFactors, N / x) = 1 := by
      rw [hq', Finset.sum_singleton]
      have h1 : q' = q := hqq.symm
      rw [h1, hNq]
      exact Nat.div_self hqpos
    have hM1 : M = 1 := by
      rw [← hNM]
      exact hsum
    omega
  obtain ⟨r, hr, hrq⟩ := hex
  have hrP : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hrnotdvdq : ¬ r ∣ q := by
    intro h
    exact hrq ((Nat.prime_dvd_prime_iff_eq hrP hqP).mp h)
  have hrdiv : r ∣ N / q := by
    have h1 : r ∣ q * (N / q) := by rw [hmulq]; exact hrdvd
    rcases hrP.dvd_mul.mp h1 with h | h
    · exact absurd h hrnotdvdq
    · exact h
  obtain ⟨k, hk⟩ := hrdiv
  have hN1 : N = r * (q * k) := by
    rw [← hmulq, hk]
    ring
  have hNr : N / r = q * k := by
    rw [hN1]
    exact Nat.mul_div_cancel_left (q * k) hrP.pos
  have hkne : k ≠ 0 := by
    intro hk0
    have h0 : N / q = 0 := by rw [hk, hk0, mul_zero]
    rw [h0, mul_zero] at hmulq
    omega
  have hk1 : 0 < k := Nat.pos_of_ne_zero hkne
  have hq_le_Nr : q ≤ N / r := by
    have h := Nat.le_mul_of_pos_right q hk1
    rw [hNr]
    exact h
  have hN_le_M : N / r ≤ M := by
    rw [← hNM]
    exact Finset.single_le_sum (fun x _ => Nat.zero_le (N / x)) hr
  have hqM : q ≤ M := le_trans hq_le_Nr hN_le_M
  have hdiv : M / q ≤ M := Nat.div_le_self M q
  omega
