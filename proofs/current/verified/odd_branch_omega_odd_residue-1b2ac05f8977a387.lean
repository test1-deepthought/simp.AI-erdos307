-- odd branch: when omega(M) is odd the mod-4 congruence collapses to N === M/2 (mod 4)

-- simp.AI include begin: odd_branch_even_deriv_mod4 sha256=f9ae56ebc5431a29781ecee550674ee33f8ab68f16d5dc3103725a2e7d7085c0
-- odd branch: mod-4 residue of the successor side via even_deriv_mod4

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

theorem odd_branch_even_deriv_mod4 (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hMq : M = q1 + q2)
    (hNq : N = q1 * q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hsqM : Squarefree M)
    (hNM : (∑ r ∈ M.primeFactors, M / r) = N) :
    Nat.ModEq 4 N (M / 2 + 2 * (M.primeFactors.card - 1)) := by
  obtain ⟨a, ha⟩ := hodd1
  obtain ⟨b, hb⟩ := hodd2
  have hEven : Even M := by
    refine ⟨a + b + 1, ?_⟩
    omega
  have h := even_deriv_mod4 M hEven hsqM
  rwa [hNM] at h
-- simp.AI include end: odd_branch_even_deriv_mod4

theorem odd_branch_omega_odd_residue (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hMq : M = q1 + q2)
    (hNq : N = q1 * q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hsqM : Squarefree M)
    (hNM : (∑ r ∈ M.primeFactors, M / r) = N) (hcard : Odd M.primeFactors.card) :
    N % 4 = M / 2 % 4 := by
  have h := odd_branch_even_deriv_mod4 M N q1 q2 hM hMq hNq hodd1 hodd2 hsqM hNM
  obtain ⟨k, hk⟩ := hcard
  rw [h]
  rw [hk]
  omega
