-- odd two-element branch: mod-8 class relation on the opposite side

-- simp.AI include begin: even_deriv_mod_eight sha256=5eccc57b40d1a4cf099f2db81015f556aff17a4b7023a68542471f107481aab4
theorem even_deriv_mod_eight (M : ℕ) (hEven : Even M) (hM : Squarefree M) :
    Nat.ModEq 8 (∑ q ∈ M.primeFactors, M / q)
      (M / 2 + 2 * (M / 2) * (M.primeFactors.card - 1)
        + 4 * (M.primeFactors.filter (fun p => p % 4 = 3)).card) := by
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
    exact hnot4 ⟨V, by omega⟩
  have h2dvd : 2 ∣ M := ⟨U, hM2U⟩
  have h2mem : 2 ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, hne⟩
  have hMdiv2 : M / 2 = U := by
    rw [hM2U, Nat.mul_div_cancel_left U (by norm_num)]
  have hhalf : ∀ x : ℕ, (2 * x) % 8 = 2 * (x % 4) := by
    intro x
    have hx := Nat.div_add_mod x 4
    omega
  have hterm : ∀ q ∈ M.primeFactors.erase 2,
      Nat.ModEq 8 (M / q) (2 * U + if q % 4 = 3 then (4 : ℕ) else 0) := by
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
    rcases hqodd with ⟨kq, hkq⟩
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    have hmult : ((q % 4) * ((U / q) % 4)) % 4 = U % 4 := by
      have h := congrArg (fun t => t % 4) hprod
      simpa [Nat.mul_mod] using h
    rw [hMq]
    rw [Nat.ModEq]
    rcases hq4 with h4 | h4
    · rw [if_neg (by omega), Nat.add_zero]
      have hcong : (U / q) % 4 = U % 4 := by
        rw [h4] at hmult
        omega
      rw [hhalf (U / q), hcong, hhalf U]
    · rw [if_pos h4]
      have hcong : (U / q) % 4 = (3 * U) % 4 := by
        rw [h4] at hmult
        omega
      have huw : (2 * U + 4) % 8 = 2 * ((U + 2) % 4) := by
        have h := hhalf (U + 2)
        have e : 2 * (U + 2) = 2 * U + 4 := by ring
        rwa [e] at h
      have h3 : (3 * U) % 4 = (U + 2) % 4 := by
        obtain ⟨t, ht⟩ := hUodd
        omega
      rw [hhalf (U / q), hcong, huw, h3]
  have hsum := Nat.ModEq.sum hterm
  have hfil : (M.primeFactors.erase 2).filter (fun q => q % 4 = 3)
      = M.primeFactors.filter (fun q => q % 4 = 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro h
      exact ⟨h.1.2, h.2⟩
    · intro h
      exact ⟨⟨by intro hx; omega, h.1⟩, h.2⟩
  have hcard1 : (M.primeFactors.erase 2).card = M.primeFactors.card - 1 := by
    rw [Finset.card_erase_of_mem h2mem]
  have hval : (∑ q ∈ M.primeFactors.erase 2, (2 * U + if q % 4 = 3 then (4 : ℕ) else 0))
      = 2 * U * (M.primeFactors.card - 1)
        + 4 * (M.primeFactors.filter (fun p => p % 4 = 3)).card := by
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_const, smul_eq_mul]
    congr 1
    · rw [hcard1]
      ring
    · rw [← Finset.sum_filter]
      rw [Finset.sum_const, smul_eq_mul]
      rw [hfil]
      ring
  rw [hval] at hsum
  rw [← Finset.add_sum_erase M.primeFactors (fun q => M / q) h2mem]
  rw [hMdiv2]
  have hfin := Nat.ModEq.add_left U hsum
  simpa [Nat.add_assoc] using hfin
-- simp.AI include end: even_deriv_mod_eight
theorem odd_branch_mod_eight_class_relation (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hMq : M = q1 + q2)
    (hNq : N = q1 * q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2)
    (hoddN : ∀ q ∈ N.primeFactors, q ≠ 2) :
    Nat.ModEq 8 N
      (M / 2 + 2 * (M / 2) * (M.primeFactors.card - 1)
        + 4 * (M.primeFactors.filter (fun p => p % 4 = 3)).card) := by
  have hEven : Even M := by
    obtain ⟨a, ha⟩ := hodd1
    obtain ⟨b, hb⟩ := hodd2
    rw [hMq]
    exact ⟨a + b + 1, by omega⟩
  have h := even_deriv_mod_eight M hEven hsqM
  rw [hMN] at h
  exact h
