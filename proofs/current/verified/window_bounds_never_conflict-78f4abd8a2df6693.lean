import Mathlib

-- simp.AI include begin: cycle_least_prime_floor_cap sha256=767197eb9ea5a99015d0a81f205721a754d69c007d2ebb4732a5f3a64b669866
-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: cycle_prime_sq_bound sha256=c7dfe2665ffd5c5812ba98b77c09eb05e99e6c75152057abb87ab9962db51d47
theorem cycle_quad_identity (M N q : ℕ) (hsq : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) :
    q ^ 2 * (∑ r ∈ (N / q).primeFactors, (N / q) / r) + N = q * M := by
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqP.pos
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hNne : N ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hmul : q * (N / q) = N := Nat.mul_div_cancel' hdvd
  have hN'ne : N / q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    omega
  have hnotdvd : ¬ q ∣ N / q := by
    intro h
    obtain ⟨k, hk⟩ := h
    have hqq : q * q ∣ N := ⟨k, by rw [← hmul, hk, mul_assoc]⟩
    exact ((Nat.squarefree_iff_prime_squarefree.mp hsq) q hqP) hqq
  have hpf : N.primeFactors = insert q (N / q).primeFactors := by
    conv_lhs => rw [← hmul]
    rw [Nat.primeFactors_mul hqpos.ne' hN'ne, hqP.primeFactors, Finset.singleton_union]
  have hqnotmem : q ∉ (N / q).primeFactors := fun h => hnotdvd (Nat.dvd_of_mem_primeFactors h)
  have herase : N.primeFactors.erase q = (N / q).primeFactors := by
    rw [hpf]
    exact Finset.erase_insert hqnotmem
  have hterm : ∀ r ∈ (N / q).primeFactors, N / r = q * ((N / q) / r) := by
    intro r hr
    have hrP : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ N / q := Nat.dvd_of_mem_primeFactors hr
    have hNr : N / q = r * ((N / q) / r) := (Nat.mul_div_cancel' hrdvd).symm
    have hstep : q * (r * ((N / q) / r)) = N := by
      rw [← hNr]
      exact hmul
    have hrow : N = r * (q * ((N / q) / r)) := by
      conv_lhs => rw [← hstep]
      ring
    conv_lhs => rw [hrow]
    exact Nat.mul_div_cancel_left (q * ((N / q) / r)) hrP.pos
  have hsum : ∑ r ∈ (N / q).primeFactors, N / r
      = q * ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hsplit : M = N / q + q * ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    have h1 := (Finset.add_sum_erase N.primeFactors (fun r => N / r) hq).symm
    rw [herase, hsum] at h1
    rw [← hNM]
    exact h1
  have hfin : q * M
      = q * (N / q) + q * (q * ∑ r ∈ (N / q).primeFactors, (N / q) / r) := by
    rw [hsplit]
    ring
  rw [hmul] at hfin
  rw [hfin]
  ring

theorem cycle_prime_sq_bound (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hq : q ∈ N.primeFactors) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) :
    N + q ^ 2 ≤ q * M := by
  have hid := cycle_quad_identity M N q hsq hq hNM
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqP.pos
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hmul : q * (N / q) = N := Nat.mul_div_cancel' hdvd
  have hN'ne0 : N / q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    omega
  have hN'ge2 : 2 ≤ N / q := by
    rcases Nat.lt_or_ge (N / q) 2 with h2 | h2
    · exfalso
      have hle1 : N / q ≤ 1 := Nat.lt_succ_iff.mp h2
      have hEq : N / q = 1 := by
        rcases Nat.lt_or_ge (N / q) 1 with h0 | h0
        · exact absurd (Nat.lt_one_iff.mp h0) hN'ne0
        · exact le_antisymm hle1 h0
      have hNq : N = q := by rw [← hmul, hEq, mul_one]
      have hpfq : N.primeFactors = {q} := by rw [hNq, hqP.primeFactors]
      rw [hpfq, Finset.sum_singleton, hNq, Nat.div_self hqP.pos] at hNM
      omega
    · exact h2
  have hD1 : 1 ≤ ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd (n := N / q) (by omega)
    have hmem : r ∈ (N / q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrP, hrdvd, hN'ne0⟩
    have hterm1 : 1 ≤ (N / q) / r := by
      rcases Nat.eq_zero_or_pos ((N / q) / r) with h | h
      · exfalso
        have h2 := Nat.div_mul_cancel hrdvd
        rw [h, zero_mul] at h2
        exact hN'ne0 h2.symm
      · exact h
    exact le_trans hterm1 (Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem)
  have hsq2 : q ^ 2 ≤ q ^ 2 * ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    have h := Nat.mul_le_mul_left (q ^ 2) hD1
    simpa using h
  omega
-- simp.AI include end: cycle_prime_sq_bound
theorem cycle_least_prime_floor_cap (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    r ^ k ≤ N ∧ N + r ^ 2 ≤ r * M := by
  constructor
  · have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
    have hk1 : 1 ≤ k := by
      rw [← hk]
      exact Finset.card_pos.mpr ⟨r, hr⟩
    have hprod : N = r * ∏ q ∈ N.primeFactors.erase r, q := by
      conv_lhs => rw [prod_primeFactors_squarefree N hsqN]
      simpa using (Finset.mul_prod_erase N.primeFactors id hr).symm
    have hNr : N / r = ∏ q ∈ N.primeFactors.erase r, q := by
      conv_lhs => rw [hprod]
      rw [Nat.mul_div_cancel_left _ hrpos]
    have hcard : (N.primeFactors.erase r).card = k - 1 := by
      rw [Finset.card_erase_of_mem hr, hk]
    have hlow : r ^ (k - 1) ≤ ∏ q ∈ N.primeFactors.erase r, q := by
      calc r ^ (k - 1) = ∏ q ∈ N.primeFactors.erase r, r := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ q ∈ N.primeFactors.erase r, q := by
            apply Finset.prod_le_prod
            intro q hq
            exact hmin q (Finset.mem_of_mem_erase hq)
    have hexp : r ^ k = r * r ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hdvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
    calc r ^ k = r * r ^ (k - 1) := hexp
      _ ≤ r * ∏ q ∈ N.primeFactors.erase r, q := Nat.mul_le_mul_left r hlow
      _ = r * (N / r) := by rw [← hNr]
      _ = N := Nat.mul_div_cancel' hdvd
  · exact cycle_prime_sq_bound M N r hM hN hsqN hr hNM
-- simp.AI include end: cycle_least_prime_floor_cap
theorem window_bounds_never_conflict (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hk3 : 3 ≤ k) :
    ¬ ((1 : ℚ) / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1)
      < (1 : ℚ) / (r : ℚ) + (r : ℚ) / N) := by
  intro hconf
  have hfloor : r ^ k ≤ N :=
    (cycle_least_prime_floor_cap M N r k hM hN hsqM hsqN hr hmin hk hMN hNM).1
  have hr1 : 1 ≤ r := Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors hr).pos
  have hk2 : 2 ≤ k - 1 := by omega
  have h3 : r ^ 3 ≤ r ^ k := Nat.pow_le_pow_right hr1 (by omega)
  have ha1 : r + 1 ≤ 2 * r ^ 2 := by nlinarith [hr1]
  have ha : r * (r + 1) ≤ 2 * r ^ 3 := by
    have := Nat.mul_le_mul_left r ha1
    nlinarith [this]
  have hb : 2 * r ^ 3 ≤ 2 * r ^ k := Nat.mul_le_mul_left 2 h3
  have hc : 2 * r ^ k ≤ (k - 1) * r ^ k := by
    have := Nat.mul_le_mul_right (r ^ k) hk2
    simpa [mul_comm] using this
  have hd : (k - 1) * r ^ k ≤ (k - 1) * N := Nat.mul_le_mul_left _ hfloor
  have hnat : r * (r + 1) ≤ N * (k - 1) := by
    have h1 : r * (r + 1) ≤ (k - 1) * N := le_trans ha (le_trans hb (le_trans hc hd))
    simpa [mul_comm] using h1
  have hNpos : (0 : ℚ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hr1pos : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  have h2 : ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) < (r : ℚ) / N := by linarith
  have h2' : (N : ℚ) * ((k - 1 : ℕ) : ℚ) < (r : ℚ) * ((r : ℚ) + 1) := by
    have hmul := mul_lt_mul_of_pos_right h2 (mul_pos hNpos hr1pos)
    have hne1 : ((r : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : (N : ℚ) ≠ 0 := by positivity
    field_simp [hne1, hne2] at hmul
    have hcomm : ((k - 1 : ℕ) : ℚ) * (N : ℚ) = (N : ℚ) * ((k - 1 : ℕ) : ℚ) :=
      mul_comm _ _
    linarith [hmul, hcomm]
  have hcast : ((r * (r + 1) : ℕ) : ℚ) ≤ ((N * (k - 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith [h2', hcast]
