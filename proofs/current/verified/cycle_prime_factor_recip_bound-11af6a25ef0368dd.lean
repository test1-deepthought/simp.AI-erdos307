-- deps

-- simp.AI include begin: cycle_prime_partner_recip_dichotomy sha256=375b6a2f9a3ffbcf75b66e7618bee025367b705c9372b07310930770ce6943d4
-- deps

-- simp.AI include begin: cycle_prime_partner_dichotomy sha256=d35f34d6e120cdf7dc4b91e82a941e15d3c89853b428f1ea2cc90b917c8fd3fb
-- deps

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime
theorem cycle_prime_partner_dichotomy (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqN : Squarefree N) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hq : q ∈ N.primeFactors) : N / q + q ≤ M ∨ M + q ≤ N / q := by
  have hmod : M % q = (N / q) % q := cycle_congruence_mod_prime N M q hsqN hNM.symm hq
  have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hNq : N = q * (N / q) := (Nat.mul_div_cancel' hqdvd).symm
  have hne : M ≠ N / q := by
    intro h
    have hMdvd : M ∣ N := ⟨q, by rw [hNq, h, mul_comm]⟩
    have h1 : M = 1 := hcop.eq_one_of_dvd hMdvd
    omega
  rcases lt_or_ge M (N / q) with hlt | hge
  · have hd : q ∣ N / q - M := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hpos : 0 < N / q - M := by omega
    have := Nat.le_of_dvd hpos hd
    exact Or.inr (by omega)
  · have hd : q ∣ M - N / q := (Nat.modEq_iff_dvd' hge).mp hmod.symm
    rcases Nat.eq_or_lt_of_le hge with heq | hlt'
    · exact absurd heq.symm hne
    · have hpos : 0 < M - N / q := by omega
      have := Nat.le_of_dvd hpos hd
      exact Or.inl (by omega)
-- simp.AI include end: cycle_prime_partner_dichotomy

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
theorem cycle_prime_partner_recip_dichotomy (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hq : q ∈ N.primeFactors) : N / q + q ≤ M ∨ (q : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  rcases cycle_prime_partner_dichotomy M N q hM hN hcop hsqN hNM hq with h1 | h2
  · exact Or.inl h1
  · right
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hNq : N = q * (N / q) := (Nat.mul_div_cancel' hqdvd).symm
    have hge : q * M ≤ N := by
      rw [hNq]
      exact Nat.mul_le_mul_left q (by omega)
    have hinv := inv_sum_eq_div M hM hsqM
    have hsum : ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast hMN
    rw [hinv, hsum]
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    rw [le_div_iff₀ hMpos]
    exact_mod_cast hge
-- simp.AI include end: cycle_prime_partner_recip_dichotomy
theorem cycle_prime_factor_recip_bound (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hq : q ∈ N.primeFactors) (hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2) : N / q + q ≤ M := by
  rcases cycle_prime_partner_recip_dichotomy M N q hM hN hcop hsqM hsqN hMN hNM hq with h1 | h2
  · exact h1
  · exfalso
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by
      have hp : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
      exact_mod_cast hp
    linarith
