import Mathlib

-- simp.AI include begin: giuga_branch_defect_cofactor_mod_sixteen sha256=40bb944eb6f1d3303b05533efc78cdb95d9499b686ebcf6dceefa1487206d7b9
-- marker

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

-- simp.AI include begin: giuga_branch_cofactor_quotient_odd sha256=6779f7f507430b9a0146b7c7127cb968e7d9b805866e1e4ab4573b99a2b3a52d
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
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

-- simp.AI include begin: odd_sq_mod_sixteen_class sha256=5b78d2ec5d4354d448e307722ec5cbadad4536c5df6f523d1c114ebda44dc725
lemma odd_sq_mod_sixteen_class (n : ℕ) (hn : Odd n) :
    n ^ 2 % 16 = if n % 8 = 3 ∨ n % 8 = 5 then 9 else 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have hdiv := Nat.div_add_mod k 4
  interval_cases h : k % 4
  · have hkq : k = 4 * (k / 4) := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4)) + 1) % 8 = 1 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 1 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 1) + 1) % 8 = 3 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 2 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 2) + 1) % 8 = 5 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 3 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 3) + 1) % 8 = 7 := by omega
    simp [hmod]
    ring_nf
    omega
-- simp.AI include end: odd_sq_mod_sixteen_class

theorem giuga_branch_defect_cofactor_mod_sixteen
    (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) :
    ((M / p + 4) / p) % 16 =
      if p % 8 = 3 ∨ p % 8 = 5 then (M + 4 * p + 8) % 16
      else (M + 4 * p) % 16 := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hp_not_two : p ≠ 2 := by
    intro hp2
    subst p
    obtain ⟨c, hc⟩ := hp_dvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_not_two
  have hcoef : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  let t := (M / p + 4) / p
  have hpc : p * t = M / p + 4 := Nat.mul_div_cancel' hcoef
  have hmul : p ^ 2 * t = M + 4 * p := by
    calc
      p ^ 2 * t = p * (p * t) := by ring
      _ = p * (M / p + 4) := by rw [hpc]
      _ = p * (M / p) + 4 * p := by ring
      _ = M + 4 * p := by rw [hMxp]
  have ht_odd : Odd t := giuga_branch_cofactor_quotient_odd M p hM hodd hsq h hp
  have hsqclass : p ^ 2 % 16 = if p % 8 = 3 ∨ p % 8 = 5 then 9 else 1 :=
    odd_sq_mod_sixteen_class p hp_odd
  by_cases hclass : p % 8 = 3 ∨ p % 8 = 5
  · have hp2 : p ^ 2 % 16 = 9 := by simpa [hclass] using hsqclass
    have hmod2 : Nat.ModEq 16 (p ^ 2 * t) (9 * t) := by
      rw [Nat.ModEq]
      simp [Nat.mul_mod, hp2]
    have hmod3 : Nat.ModEq 16 (9 * t) (t + 8) := by
      rw [Nat.ModEq]
      obtain ⟨k, hk⟩ := ht_odd
      rw [hk]
      omega
    have hmod : Nat.ModEq 16 (M + 4 * p) (t + 8) := by
      rw [← hmul]
      exact hmod2.trans hmod3
    have hmodadd : Nat.ModEq 16 (M + 4 * p + 8) (t + 16) := hmod.add_right 8
    have hfinal : Nat.ModEq 16 (M + 4 * p + 8) t := by
      simpa using hmodadd
    rw [if_pos hclass]
    exact hfinal.symm
  · have hp2 : p ^ 2 % 16 = 1 := by simpa [hclass] using hsqclass
    have hmod2 : Nat.ModEq 16 (p ^ 2 * t) t := by
      rw [Nat.ModEq]
      simp [Nat.mul_mod, hp2]
    have hmod : Nat.ModEq 16 (M + 4 * p) t := by
      rw [← hmul]
      exact hmod2
    rw [if_neg hclass]
    exact hmod.symm
-- simp.AI include end: giuga_branch_defect_cofactor_mod_sixteen

-- simp.AI include begin: giuga_cofactor_class_residue sha256=3f05ea035b52f58ced3e08a690ac924ff1496170716ed89551257aaa26b21fef
theorem giuga_cofactor_class_residue (M p : ℕ) (hp2 : p % 2 = 1)
  (h : ((M / p + 4) / p) % 16 = if p % 8 = 3 ∨ p % 8 = 5 then (M + 4 * p + 8) % 16 else (M + 4 * p) % 16) :
  ((M / p + 4) / p) % 16 = if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) % 16 else (M + 12) % 16 := by
  rw [h]
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h1 | h3 | h5 | h7
  · rw [h1]; simp; omega
  · rw [h3]; simp; omega
  · rw [h5]; simp; omega
  · rw [h7]; simp; omega
-- simp.AI include end: giuga_cofactor_class_residue

theorem giuga_branch_defect_product_class (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∏ p ∈ M.primeFactors, ((M / p + 4) / p)) % 16 =
      ((M + 4) ^ (M.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3)).card
       * (M + 12) ^ (M.primeFactors.filter (fun p => p % 8 = 5 ∨ p % 8 = 7)).card) % 16 := by
  have hM2 : M % 2 = 1 := Nat.odd_iff.mp hodd
  have hpodd : ∀ p ∈ M.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    rcases hpp.eq_two_or_odd with h2 | ho
    · subst h2
      have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpd
      omega
    · exact ho
  have hp8 : ∀ p ∈ M.primeFactors, p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    intro p hp
    have h2 := hpodd p hp
    omega
  have hres : ∀ p ∈ M.primeFactors,
      ((M / p + 4) / p) ≡ (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12)) [MOD 16] := by
    intro p hp
    have h1 := giuga_branch_defect_cofactor_mod_sixteen M p hM hodd hsq h hp
    have h2 := giuga_cofactor_class_residue M p (hpodd p hp) h1
    show ((M / p + 4) / p) % 16 = (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12)) % 16
    rw [h2]
    split_ifs <;> simp
  have hprod := Nat.ModEq.prod hres
  have hB : M.primeFactors.filter (fun p => ¬ (p % 8 = 1 ∨ p % 8 = 3))
      = M.primeFactors.filter (fun p => p % 8 = 5 ∨ p % 8 = 7) := by
    apply Finset.filter_congr
    intro p hp
    have := hp8 p hp
    omega
  have hsplit :
      (∏ p ∈ M.primeFactors, (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12)))
      = (∏ p ∈ M.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3),
            (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12)))
        * (∏ p ∈ M.primeFactors.filter (fun p => ¬ (p % 8 = 1 ∨ p % 8 = 3)),
            (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12))) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hA :
      (∏ p ∈ M.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3),
            (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12)))
      = (M + 4) ^ (M.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    have hc : p % 8 = 1 ∨ p % 8 = 3 := (Finset.mem_filter.mp hp).2
    simp [hc]
  have hBval :
      (∏ p ∈ M.primeFactors.filter (fun p => ¬ (p % 8 = 1 ∨ p % 8 = 3)),
            (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12)))
      = (M + 12) ^ (M.primeFactors.filter (fun p => p % 8 = 5 ∨ p % 8 = 7)).card := by
    rw [hB, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    have hmem : p ∈ M.primeFactors := (Finset.mem_filter.mp hp).1
    have hc : p % 8 = 5 ∨ p % 8 = 7 := (Finset.mem_filter.mp hp).2
    have h8 := hp8 p hmem
    have hnot : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
    simp [hnot]
  have hprodval :
      (∏ p ∈ M.primeFactors, (if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) else (M + 12)))
      = (M + 4) ^ (M.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3)).card
        * (M + 12) ^ (M.primeFactors.filter (fun p => p % 8 = 5 ∨ p % 8 = 7)).card := by
    rw [hsplit, hA, hBval]
  rw [← hprodval]
  exact hprod
