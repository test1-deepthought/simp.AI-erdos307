import Mathlib

-- simp.AI include begin: even_deriv_mod4 sha256=bf2dc9f36011ef61700c7a1ea4f0fe60a50a92a96642298f22c085654089f7a5
theorem even_deriv_mod4 (M : ℕ) (hEven : Even M) (hM : Squarefree M) :
    Nat.ModEq 4 (∑ q ∈ M.primeFactors, M / q)
      (M / 2 + 2 * (M.primeFactors.card - 1)) := by
  have hne : M ≠ 0 := Squarefree.ne_zero hM
  rcases hEven with ⟨U, hMU⟩
  have hM2U : M = 2 * U := by omega
  have hnot4 : ¬ (4 ∣ M) := by
    intro h4
    have hsq : (2 : ℕ) * 2 ∣ M := by simpa using h4
    have hunit : IsUnit (2 : ℕ) := hM 2 hsq
    have h2eq : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hunit
    norm_num at h2eq
  have hUodd : Odd U := by
    rw [← Nat.not_even_iff_odd]
    intro hUeven
    rcases hUeven with ⟨V, hUV⟩
    have h4 : 4 ∣ M := by
      exact ⟨V, by omega⟩
    exact hnot4 h4
  have h2dvd : 2 ∣ M := ⟨U, hM2U⟩
  have h2mem : 2 ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, hne⟩
  have hterm : ∀ q ∈ M.primeFactors.erase 2, Nat.ModEq 4 (M / q) 2 := by
    intro q hq
    have hqne : q ≠ 2 := (Finset.mem_erase.mp hq).1
    have hqmem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hqM : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqodd : Odd q := hqprime.odd_of_ne_two hqne
    have hq2U : q ∣ 2 * U := by simpa [hM2U] using hqM
    have hcop : q.Coprime 2 := (Nat.coprime_two_left.mpr hqodd).symm
    have hqU : q ∣ U := hcop.dvd_of_dvd_mul_left hq2U
    have hMq : M / q = 2 * (U / q) := by
      rw [hM2U, Nat.mul_div_assoc 2 hqU]
    have hprod : q * (U / q) = U := Nat.mul_div_cancel' hqU
    have hprododd : Odd (q * (U / q)) := by
      rw [hprod]
      exact hUodd
    have hUqodd : Odd (U / q) := Nat.Odd.of_mul_right hprododd
    rw [hMq]
    rw [Nat.ModEq]
    rcases hUqodd with ⟨k, hk⟩
    omega
  have hsum : Nat.ModEq 4 (∑ q ∈ M.primeFactors.erase 2, M / q)
      (2 * (M.primeFactors.erase 2).card) := by
    have h := Nat.ModEq.sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  rw [← Finset.card_erase_of_mem h2mem]
  rw [← Finset.add_sum_erase M.primeFactors (fun q => M / q) h2mem]
  exact Nat.ModEq.add_left (M / 2) hsum
-- simp.AI include end: even_deriv_mod4

-- simp.AI include begin: squarefree_even_mod_four sha256=04baa2356fb4cc5f8c0451d499526f91ea113894cf1a958d6f7943e9c24b3b12
theorem squarefree_even_mod_four : ∀ n : ℕ, Squarefree n → Even n → n % 4 = 2 := by
  intro n hsq hev
  obtain ⟨m, hm⟩ := hev
  rw [hm] at hsq ⊢
  have h2 : ¬ (2 * 2 ∣ m + m) :=
    (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 (by norm_num)
  have hm2 : ¬ (2 ∣ m) := by
    intro h
    apply h2
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, by ring⟩
  omega
-- simp.AI include end: squarefree_even_mod_four

theorem odd_branch_mod4_omega_constraint (M N q1 q2 m : ℕ) (hsqM : Squarefree M)
    (hMfac : M = q1 + q2) (hNq : N = q1 * q2)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hMeq : M = 2 * m) :
    (m + 2 * (M.primeFactors.card - 1)) % 4 = 1 := by
  obtain ⟨a, ha⟩ := hodd1
  obtain ⟨b, hb⟩ := hodd2
  have hEven : Even M := ⟨a + b + 1, by omega⟩
  have hM4 : M % 4 = 2 := squarefree_even_mod_four M hsqM hEven
  have hd : (∑ p ∈ M.primeFactors, M / p) % 4
      = (M / 2 + 2 * (M.primeFactors.card - 1)) % 4 := even_deriv_mod4 M hEven hsqM
  have hmm : M / 2 = m := by omega
  have hsum : (q1 + q2) % 4 = 2 := by omega
  have hN4 : N % 4 = 1 := by
    rw [hNq, Nat.mul_mod]
    have hsum' : (q1 % 4 + q2 % 4) % 4 = 2 := by
      have h := hsum
      rwa [Nat.add_mod] at h
    have h1 : q1 % 4 = 1 ∨ q1 % 4 = 3 := by omega
    have h2 : q2 % 4 = 1 ∨ q2 % 4 = 3 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (rw [h1, h2] at hsum' ⊢) <;> omega
  rw [hMN, hmm, hN4] at hd
  omega
