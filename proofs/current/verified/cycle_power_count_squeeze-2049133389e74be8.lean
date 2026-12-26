-- cycle_power_count_squeeze source

-- simp.AI include begin: cycle_least_prime_power_cap sha256=24c2e8fadcc658a70fa263d7a194470eb064c8352779eaf2af9d22d9a2ab67a3
-- cycle_least_prime_power_cap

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

-- simp.AI include begin: cycle_least_prime_power_cap_proof sha256=3b3f78e623c21ee29e6c2992dc875233f53a88c2a1bfe24be3a4755f805bcba7
-- dependency first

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
theorem cycle_least_prime_power_cap_proof (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqN : Squarefree N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k + 1) : N + r ^ 2 ≤ r * M := by
  exact cycle_prime_sq_bound M N r hM hN hsqN hr hNM
-- simp.AI include end: cycle_least_prime_power_cap_proof
theorem cycle_least_prime_power_cap (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqN : Squarefree N) (hsqM : Squarefree M) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k + 1) : r ^ k ≤ N / r ∧ N + r ^ 2 ≤ r * M := by
  constructor
  · have hprod : N = r * ∏ q ∈ N.primeFactors.erase r, q := by
      conv_lhs => rw [prod_primeFactors_squarefree N hsqN]
      simpa using (Finset.mul_prod_erase N.primeFactors id hr).symm
    have hNr : N / r = ∏ q ∈ N.primeFactors.erase r, q := by
      have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
      conv_lhs => rw [hprod]
      rw [Nat.mul_div_cancel_left _ hrpos]
    have hcard : (N.primeFactors.erase r).card = k := by
      rw [Finset.card_erase_of_mem hr, hk]
      omega
    calc
      r ^ k = ∏ q ∈ N.primeFactors.erase r, r := by
        rw [Finset.prod_const, hcard]
      _ ≤ ∏ q ∈ N.primeFactors.erase r, q := by
        apply Finset.prod_le_prod
        intro q hq
        exact hrmin q (Finset.mem_of_mem_erase hq)
      _ = N / r := hNr.symm
  · exact cycle_least_prime_power_cap_proof M N r k hM hN hsqN hNM hr hrmin hk
-- simp.AI include end: cycle_least_prime_power_cap

theorem cycle_power_count_squeeze (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = k) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : r ^ k ≤ N ∧ N + r ^ 2 ≤ r * M := by
  constructor
  · have hprod : N = ∏ p ∈ N.primeFactors, p := prod_primeFactors_squarefree N hsqN
    have hpow : r ^ k = ∏ p ∈ N.primeFactors, r := by
      rw [Finset.prod_const, hcard]
    calc
      r ^ k = ∏ p ∈ N.primeFactors, r := hpow
      _ ≤ ∏ p ∈ N.primeFactors, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact hrmin p hp
      _ = N := hprod.symm
  · exact cycle_prime_sq_bound M N r hM hN hsqN hr hNM
