-- simp.AI include begin: giuga_branch_cofactor_quotient_odd sha256=6779f7f507430b9a0146b7c7127cb968e7d9b805866e1e4ab4573b99a2b3a52d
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

theorem giuga_branch_cofactor_quotient_odd
    (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) :
    Odd ((M / p + 4) / p) := by
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hdiv : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hpne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact (Odd.not_two_dvd_nat hodd) hpdvd
  have hMp : Odd (M / p) := by
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    have hodd' : Odd (p * (M / p)) := by rw [hmul]; exact hodd
    exact (Nat.odd_mul.mp hodd').2
  have hadd : Odd (M / p + 4) := by
    obtain ⟨a, ha⟩ := hMp
    exact ⟨a + 2, by omega⟩
  have hmul2 : p * ((M / p + 4) / p) = M / p + 4 := Nat.mul_div_cancel' hdiv
  have hprod : Odd (p * ((M / p + 4) / p)) := by rw [hmul2]; exact hadd
  exact (Nat.odd_mul.mp hprod).2
-- simp.AI include end: giuga_branch_cofactor_quotient_odd

theorem giuga_branch_mod_two_p_sq
    (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) :
    (M + 4 * p) % (2 * p * p) = p * p := by
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hdiv : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hQodd : Odd ((M / p + 4) / p) :=
    giuga_branch_cofactor_quotient_odd M p hM hodd hsq h hp
  have h1 : p * ((M / p + 4) / p) = M / p + 4 := Nat.mul_div_cancel' hdiv
  have h2 : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
  have hMeq : M + 4 * p = p * p * ((M / p + 4) / p) := by
    calc M + 4 * p = p * (M / p) + 4 * p := by rw [h2]
      _ = p * (M / p + 4) := by ring
      _ = p * (p * ((M / p + 4) / p)) := by rw [h1]
      _ = p * p * ((M / p + 4) / p) := by ring
  obtain ⟨s, hs⟩ := hQodd
  have hMeq2 : M + 4 * p = p * p + s * (2 * p * p) := by
    rw [hMeq, hs]; ring
  rw [hMeq2]
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by have := hpprime.two_le; nlinarith)
