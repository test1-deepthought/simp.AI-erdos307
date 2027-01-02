-- simp.AI include begin: giuga_least_prime_three_le sha256=befb96923268b85a3d961b65db53dc44b701db5a71f41a0fbba98390ec87cd10
theorem giuga_least_prime_three_le (M r : ℕ) (hodd : Odd M) (hr : r ∈ M.primeFactors) : 3 ≤ r := by
  have hpp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have h2 : 2 ≤ r := hpp.two_le
  have hne : r ≠ 2 := by
    intro h
    have hdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
    rw [h] at hdvd
    rcases hodd with ⟨k, hk⟩
    omega
  omega
-- simp.AI include end: giuga_least_prime_three_le

-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_prime_dvd_cofactor_plus_four (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ (M / p + 4) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  set T := ∑ q ∈ M.primeFactors.erase p, M / q with hTdef
  have hsplit : M / p + T = 2 * M - 4 := by
    rw [hTdef]
    rw [Finset.add_sum_erase M.primeFactors (fun q => M / q) hp]
    exact h
  have hT_dvd : p ∣ T := by
    rw [hTdef]
    apply Finset.dvd_sum
    intro q hq
    have hqmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqne
    have hqX : q ∣ M / p := by
      have hmul : q ∣ p * (M / p) := by rw [hMxp]; exact hq_dvd
      exact hcop.dvd_of_dvd_mul_left hmul
    refine ⟨(M / p) / q, ?_⟩
    conv_lhs => rw [← hMxp]
    exact Nat.mul_div_assoc p hqX
  have hp_2M : p ∣ 2 * M := by
    obtain ⟨k, hk⟩ := hp_dvd
    exact ⟨2 * k, by rw [hk]; ring⟩
  have hsub : p ∣ (2 * M - T) := Nat.dvd_sub hp_2M hT_dvd
  have h4 : 2 * M - 4 + 4 = 2 * M := Nat.sub_add_cancel (show 4 ≤ 2 * M by omega)
  have haT : (M / p + 4) + T = 2 * M := by
    calc (M / p + 4) + T = (M / p + T) + 4 := by ring
      _ = (2 * M - 4) + 4 := by rw [hsplit]
      _ = 2 * M := h4
  have heq2 : M / p + 4 = 2 * M - T := by
    rw [← haT, Nat.add_sub_cancel_right]
  rw [heq2]
  exact hsub
-- simp.AI include end: giuga_prime_dvd_cofactor_plus_four

theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv
-- simp.AI include end: giuga_prime_dvd_cofactor_add_four

theorem giuga_branch_least_prime_cofactor_ge (M p : ℕ)
    (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ q ∈ M.primeFactors, p ≤ q)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    3 * p - 4 ≤ M / p := by
  have h3 : 3 ≤ p := giuga_least_prime_three_le M p hodd hp
  have hd : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_add_four M hsq hM h p hp
  obtain ⟨k, hk⟩ := hd
  have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hpM : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hMp_pos : 0 < M / p :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hpp.pos
  have hMp_dvd_M : M / p ∣ M :=
    ⟨p, hpM.symm.trans (Nat.mul_comm p (M / p))⟩
  have hoddMp : Odd (M / p) := by
    have hoddmul : Odd (p * (M / p)) := by rw [hpM]; exact hodd
    exact Nat.Odd.of_mul_right hoddmul
  have hkodd : Odd k := by
    have hoddp : Odd (M / p + 4) := hoddMp.add_even (by decide : Even 4)
    rw [hk] at hoddp
    exact Nat.Odd.of_mul_right hoddp
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exfalso
      rw [h0, Nat.mul_zero] at hk
      omega
    · exact hpos
  have hkne1 : k ≠ 1 := by
    intro hk1
    rw [hk1, Nat.mul_one] at hk
    have hMp : M / p = p - 4 := by omega
    have hno_prime : ∀ r, Nat.Prime r → r ∣ M / p → False := by
      intro r hr hrdiv
      have hrM : r ∈ M.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨hr, dvd_trans hrdiv hMp_dvd_M, by omega⟩
      have hpr : p ≤ r := hpmin r hrM
      have hrle : r ≤ M / p := Nat.le_of_dvd hMp_pos hrdiv
      rw [hMp] at hrle
      omega
    have hMp1 : M / p = 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hMp_pos)) with
        heq | hlt
      · exact heq.symm
      · exfalso
        obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd (by omega : M / p ≠ 1)
        exact hno_prime r hrp hrd
    have hM_eq : M = p := by
      rw [← hpM, hMp1, Nat.mul_one]
    have hsum1 : (∑ q ∈ M.primeFactors, M / q) = 1 := by
      have hpf : M.primeFactors = {p} := by
        rw [hM_eq]
        simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) hpp
      rw [hpf, hM_eq]
      exact Nat.div_self hpp.pos
    rw [hsum1, hM_eq] at h
    omega
  have hk3 : 3 ≤ k := by
    rcases Nat.lt_or_ge k 3 with hlt | hge
    · exfalso
      have hkmod : k % 2 = 1 := Nat.odd_iff.mp hkodd
      interval_cases k <;> omega
    · exact hge
  have hmul : p * 3 ≤ p * k := Nat.mul_le_mul_left p hk3
  have hmul2 : 3 * p ≤ M / p + 4 := by
    calc 3 * p = p * 3 := by ring
      _ ≤ p * k := hmul
      _ = M / p + 4 := hk.symm
  omega
