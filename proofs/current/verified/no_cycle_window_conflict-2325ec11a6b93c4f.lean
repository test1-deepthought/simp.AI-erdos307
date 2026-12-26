import Mathlib

-- simp.AI include begin: cycle_excess_recip_lower_window sha256=a941693dc5102521b9588a0de7cea3389711abe638443271860a003dd9fd704e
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

-- simp.AI include begin: sum_inv_le_least_prime_envelope sha256=315b2d92f90e677314316b5fa12689e156abc6e198502bda176a06132c10e1dd
theorem sum_inv_le_least_prime_envelope (N r k : ℕ) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hk : N.primeFactors.card = k) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
  have hcardT : (N.primeFactors.erase r).card = k - 1 := by
    rw [Finset.card_erase_of_mem hr, hk]
  have hbound : ∀ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ ≤ 1 / ((r : ℚ) + 1) := by
    intro q hq
    rw [Finset.mem_erase] at hq
    have h1 : r ≤ q := hmin q hq.2
    have h2 : r ≠ q := fun h => hq.1 h.symm
    have h3 : r + 1 ≤ q := by omega
    have h4 : (r : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast h3
    have h5 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    have h6 : (↑q)⁻¹ ≤ ((r : ℚ) + 1)⁻¹ := inv_anti₀ h5 h4
    simpa using h6
  have hsplit : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ := by
    rw [← Finset.add_sum_erase N.primeFactors (fun q : ℕ => (q : ℚ)⁻¹) hr]
  rw [hsplit]
  have hsum : ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1)) := by
    refine Finset.sum_le_sum ?_
    intro q hq
    exact hbound q hq
  have hval : ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1))
      = ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
    rw [Finset.sum_const, hcardT, nsmul_eq_mul]
    field_simp
  rw [hval] at hsum
  have h1 : (r : ℚ)⁻¹ = 1 / (r : ℚ) := by ring
  rw [h1]
  linarith
-- simp.AI include end: sum_inv_le_least_prime_envelope
theorem cycle_excess_recip_lower_window (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (1 : ℚ) / (1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1))
      ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hle := sum_inv_le_least_prime_envelope N r k hsqN hr hmin hk
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hB : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN hsqN, hNM]
  have hrpos : (0 : ℚ) < (r : ℚ) := by
    have hp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact_mod_cast hp.pos
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hSpos : (0 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    rw [hB]; positivity
  have hTpos : (0 : ℚ) < 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
    have : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    have : (0 : ℚ) ≤ ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by positivity
    linarith
  have he : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)⁻¹ := by
    rw [hA, hB]; field_simp
  rw [he, one_div]
  exact inv_anti₀ hSpos hle
-- simp.AI include end: cycle_excess_recip_lower_window

-- simp.AI include begin: cycle_excess_recip_upper sha256=af7e2617bcb8ceae9b878fe3ebd2856077af8682035d1b7ff9ddfefe2d4fb95a
-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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
theorem cycle_successor_recip_second_lower (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (1 : ℚ) / r + (r : ℚ) / N ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
  rw [inv_sum_eq_div N hN hsqN, hNM]
  have h := cycle_prime_sq_bound M N r hM hN hsqN hr hNM
  have hq : ((N : ℚ) + (r : ℚ) ^ 2) ≤ (r : ℚ) * (M : ℚ) := by
    have := h
    push_cast
    exact_mod_cast this
  have hrpos : (0 : ℚ) < r := by
    have hp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact_mod_cast hp.pos
  have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkey : (N : ℚ) / r + r ≤ M := by
    have hdiv : ((N : ℚ) + (r : ℚ) ^ 2) / r ≤ (M : ℚ) := by
      rw [div_le_iff₀ hrpos]
      linarith
    have e : ((N : ℚ) + (r : ℚ) ^ 2) / r = (N : ℚ) / r + r := by
      field_simp
    linarith [e ▸ hdiv]
  have e2 : (1 : ℚ) / r + (r : ℚ) / N = ((N : ℚ) / r + r) / N := by
    field_simp
  rw [e2, div_le_div_iff₀ hNpos hNpos]
  nlinarith [mul_le_mul_of_nonneg_right hkey (le_of_lt hNpos)]
-- simp.AI include end: cycle_successor_recip_second_lower
theorem cycle_excess_recip_upper (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ 1 / ((1 : ℚ) / r + (r : ℚ) / N) := by
  rw [inv_sum_eq_div M hM hsqM, hMN]
  have h2 := cycle_successor_recip_second_lower M N r hM hN hsqN hr hNM
  rw [inv_sum_eq_div N hN hsqN, hNM] at h2
  have hr0 : (0 : ℚ) < r := by
    have hp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact_mod_cast hp.pos
  have hN0 : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM0 : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have ht : (0 : ℚ) < 1 / (r : ℚ) + (r : ℚ) / N := by positivity
  have e : (N : ℚ) / M = ((M : ℚ) / N)⁻¹ := by
    field_simp
  rw [e, one_div]
  exact inv_anti₀ ht h2
-- simp.AI include end: cycle_excess_recip_upper
theorem no_cycle_window_conflict (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hconf : (1 : ℚ) / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1)
      < (1 : ℚ) / (r : ℚ) + (r : ℚ) / N) : False := by
  have hlow := cycle_excess_recip_lower_window M N r k hM hN hsqM hsqN hr hmin hk hMN hNM
  have hup := cycle_excess_recip_upper M N r hM hN hsqM hsqN hr hMN hNM
  have hrpos : (0 : ℚ) < (r : ℚ) := by
    have hp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact_mod_cast hp.pos
  have hTpos : (0 : ℚ) < 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by positivity
  have hT2pos : (0 : ℚ) < 1 / (r : ℚ) + (r : ℚ) / N := by positivity
  have hinv : (1 : ℚ) / (1 / (r : ℚ) + (r : ℚ) / N)
      < 1 / (1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1)) := by
    have h := (inv_lt_inv₀ hT2pos hTpos).mpr hconf
    simpa [one_div] using h
  linarith
