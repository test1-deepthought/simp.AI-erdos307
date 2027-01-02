import Mathlib

-- simp.AI include begin: giuga_branch_defect_product_class sha256=e1421ce7441bae6900a38b85595a8892c4ec8920aa7079df997ca1c09e11c406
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
-- simp.AI include end: giuga_branch_defect_product_class

-- simp.AI include begin: giuga_branch_defect_cofactor_mod_sixteen sha256=40bb944eb6f1d3303b05533efc78cdb95d9499b686ebcf6dceefa1487206d7b9
-- marker

-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
-- simp.AI include end: giuga_branch_defect_cofactor_mod_sixteen

-- simp.AI include begin: giuga_branch_quotient_mod_sixteen sha256=9442a6c5a8dbbf7faac37ffa00b075d7db5eb628be8de476e496d0e7e3d787cf
-- simp.AI include begin: giuga_product_dvd_of_deriv_two_mul_sub_four sha256=3944a35323146fb70df9a98e08be3788f252fedf0d00c064b614df501ac75474
-- goal theorem follows the dependency include

-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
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
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors
theorem dvd_div_add_four_of_deriv_eq_two_mul_sub_four (M p : ℕ)
    (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (hM2 : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : p ∣ M / p + 4 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpp.two_le
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have h4 : 4 ≤ 2 * M := by omega
  have h1 : (2 * M - 4) % p = (M / p) % p := by
    rw [← h]
    exact sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  have h2M : (2 * M) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd 2)
  have h3 : (2 * M - 4 + 4) % p = 0 := by
    rw [Nat.sub_add_cancel h4]; exact h2M
  have step : (M / p + 4) % p = ((2 * M - 4) + 4) % p := by
    rw [Nat.add_mod (M / p) 4 p, Nat.add_mod (2 * M - 4) 4 p, h1]
  have hfin : (M / p + 4) % p = 0 := step.trans h3
  exact Nat.dvd_of_mod_eq_zero hfin
-- simp.AI include end: dvd_div_add_four_of_deriv_eq_two_mul_sub_four

theorem giuga_product_dvd_of_deriv_two_mul_sub_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (h : ∑ q ∈ M.primeFactors, M / q = 2 * M - 4) :
    M ∣ ∏ p ∈ M.primeFactors, (M / p + 4) := by
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
  have h1 : ∏ p ∈ M.primeFactors, p ∣ ∏ p ∈ M.primeFactors, (M / p + 4) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h)
  rwa [hprod] at h1
-- simp.AI include end: giuga_product_dvd_of_deriv_two_mul_sub_four

-- simp.AI include begin: giuga_branch_mod_sixteen_unconditional sha256=096d355d5a8eb032709fdd6ac7084ad560575093bbd661d02001eaf28a5aa9cf
def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h
-- simp.AI include end: odd_sum_div_odd_iff_card
theorem even_card_of_odd_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : Even M.primeFactors.card := by
  have hD : ¬ Odd (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    rintro ⟨k, hk⟩
    omega
  have hiff : Odd (∑ q ∈ M.primeFactors, M / q) ↔ Odd M.primeFactors.card :=
    odd_sum_div_odd_iff_card M hodd
  have hnot : ¬ Odd M.primeFactors.card := fun hc => hD (hiff.mpr hc)
  exact Nat.not_odd_iff_even.mp hnot
-- simp.AI include end: even_card_of_odd_deriv_two_mul_sub_four

-- simp.AI include begin: even_card_ge_two_of_card_even sha256=98c103206d4e1fe8f68c98cd2d2da2113620e12986780a2987336132bc6275b0
theorem even_card_ge_two_of_card_even (N : ℕ) (hN : 2 ≤ N) (hcard : Even N.primeFactors.card) : 2 ≤ N.primeFactors.card := by
  have hpos : 0 < N.primeFactors.card := by
    apply Finset.card_pos.mpr
    exact Nat.exists_prime_and_dvd (by omega : N ≠ 1) |> fun ⟨p, hp, hpd⟩ => ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  rcases hcard with ⟨k, hk⟩
  omega
-- simp.AI include end: even_card_ge_two_of_card_even

-- simp.AI include begin: giuga_sum_primes_mod_eight sha256=f09ccc2cb8e76de059412478df5dc037afa3350fdcf0e6190239ee4ebbf8e075
-- Giuga branch prime sum modulo 8

-- simp.AI include begin: odd_deriv_mod8 sha256=fa3d6fcf73b758903eb5c54b6ef5ce76eba12d32ea319bfd6ac5e147e1eefd06
theorem odd_deriv_mod8 (N : ℕ) (hN : Odd N) :
    Nat.ModEq 8 (∑ q ∈ N.primeFactors, N / q) (N * ∑ q ∈ N.primeFactors, q) := by
  have hterm : ∀ q ∈ N.primeFactors, Nat.ModEq 8 (N / q) (N * q) := by
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hqOdd : Odd q := by
      have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
      exact (Nat.odd_mul.mp hoddmul).1
    have hq8 : q ^ 2 % 8 = 1 := by
      rcases hqOdd with ⟨k, hk⟩
      rw [hk]
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk2]
      rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
      rw [ht]
      omega
    have hq8mod : Nat.ModEq 8 (q ^ 2) 1 := by
      show q ^ 2 % 8 = 1 % 8
      rw [hq8]
    have h1 : q ^ 2 * (N / q) = N * q := by
      calc
        q ^ 2 * (N / q) = (q * (N / q)) * q := by ring
        _ = N * q := by rw [hmul]
    have hstep : Nat.ModEq 8 (N / q) (q ^ 2 * (N / q)) := by
      have hm := Nat.ModEq.mul_right (N / q) hq8mod
      simpa using hm.symm
    simpa [h1] using hstep
  have hsum := Nat.ModEq.sum hterm
  have hfactor : (∑ q ∈ N.primeFactors, N * q) = N * ∑ q ∈ N.primeFactors, q := by
    rw [Finset.mul_sum]
  simpa [hfactor] using hsum
-- simp.AI include end: odd_deriv_mod8
theorem giuga_sum_primes_mod_eight (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ q ∈ M.primeFactors, q) % 8 = 6 := by
  set S := ∑ q ∈ M.primeFactors, q
  have hMS : Nat.ModEq 8 (2 * M - 4) (M * S) := by
    have h0 := odd_deriv_mod8 M hodd
    rw [h] at h0
    simpa [S] using h0
  have oddSq8 : ∀ q : ℕ, Odd q → q ^ 2 % 8 = 1 := by
    intro q hq
    rcases hq with ⟨k, hk⟩
    rw [hk]
    have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [hk2]
    rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
    rw [ht]
    omega
  have hsqM : Nat.ModEq 8 (M * M) 1 := by
    have h2 : M ^ 2 % 8 = 1 := oddSq8 M hodd
    have heq : M * M = M ^ 2 := by ring
    show (M * M) % 8 = 1 % 8
    rw [heq, h2]
  have hA : Nat.ModEq 8 (M * (M * S)) S := by
    have h0 := hsqM.mul (Nat.ModEq.refl S)
    have h0' : Nat.ModEq 8 ((M * M) * S) S := by simpa using h0
    have heq : M * (M * S) = (M * M) * S := by ring
    rw [heq]
    exact h0'
  have hB : Nat.ModEq 8 (M * (2 * M - 4)) 6 := by
    have hm_eq : (M * (2 * M - 4)) % 8 = 6 := by
      have hlt : M % 8 < 8 := Nat.mod_lt M (by norm_num)
      have hpar : M % 2 = 1 := Nat.odd_iff.mp hodd
      have hM8 : M % 8 = 1 ∨ M % 8 = 3 ∨ M % 8 = 5 ∨ M % 8 = 7 := by omega
      rw [Nat.mul_mod]
      rcases hM8 with h8 | h8 | h8 | h8
      · have h2 : (2 * M - 4) % 8 = 6 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 2 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 6 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 2 := by omega
        rw [h8, h2]
    show (M * (2 * M - 4)) % 8 = 6 % 8
    rw [hm_eq]
  have hmult := (Nat.ModEq.refl M).mul hMS
  have h1 : Nat.ModEq 8 (M * (2 * M - 4)) (M * (M * S)) := hmult
  have h2 : Nat.ModEq 8 (M * (2 * M - 4)) S := h1.trans hA
  have h3 : Nat.ModEq 8 S 6 := h2.symm.trans hB
  simpa [S, Nat.ModEq] using h3
-- simp.AI include end: giuga_sum_primes_mod_eight

-- simp.AI include begin: giuga_branch_product_mod_sixteen sha256=ddb75bc123b84e1a47f429f8663d12a07e91b2ca6b5cd9c190d08cddb96ce584
private lemma zmod16_prod_add_four (s : Finset ℕ) (a : ℕ → ZMod 16) :
    (∏ i ∈ s, (a i + 4)) =
      (∏ i ∈ s, a i) + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      rw [ih]
      rw [Finset.erase_insert hx]
      have hsum : ∑ i ∈ s, ∏ j ∈ (insert x s).erase i, a j
          = a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hxi : x ≠ i := by
          intro h
          exact hx (h ▸ hi)
        rw [Finset.erase_insert_of_ne hxi]
        rw [Finset.prod_insert (by simp [Finset.mem_erase, hx])]
      rw [hsum, Finset.prod_insert hx]
      have hexpand : (a x + 4) * (∏ i ∈ s, a i + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
          = a x * ∏ i ∈ s, a i
              + 4 * (∏ i ∈ s, a i + a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
              + 16 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        ring
      rw [hexpand]
      have h16s : (16 : ZMod 16) * (∑ i ∈ s, ∏ j ∈ s.erase i, a j) = 0 := by
        have h16 : (16 : ZMod 16) = 0 := by decide
        rw [h16]
        simp
      rw [h16s, add_zero]

-- simp.AI include begin: prod_cofactor_eq_pow sha256=e204763dd8f639f0f25bee8691efd0830a42dd8838959a4fc3a316896616b1b9
theorem prod_cofactor_eq_pow (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) :
    (∏ p ∈ M.primeFactors, M / p) = M ^ (M.primeFactors.card - 1) := by
  classical
  have hM0 : M ≠ 0 := by omega
  have hprod : (∏ p ∈ M.primeFactors, p) = M := by
    calc (∏ p ∈ M.primeFactors, p) = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          exact Finset.prod_congr rfl (fun p hp => by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one])
      _ = M := (Nat.prod_primeFactors_pow_factorization hM0).symm
  have hcast : ((∏ p ∈ M.primeFactors, M / p : ℕ) : ℚ) =
      ((M ^ (M.primeFactors.card - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    have hterm : ∀ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := by
      intro p hp
      exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) (by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity)
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    rw [Finset.prod_const, ← Nat.cast_prod, hprod, Nat.cast_pow]
    have hk : 1 ≤ M.primeFactors.card := by
      by_contra hcon
      push_neg at hcon
      have hzero : M.primeFactors.card = 0 := by omega
      have hempty : M.primeFactors = ∅ := Finset.card_eq_zero.mp hzero
      rw [hempty] at hprod
      simp at hprod
      omega
    have heqpow : (M : ℚ) ^ M.primeFactors.card =
        (M : ℚ) ^ (M.primeFactors.card - 1) * (M : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hne : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
    rw [heqpow, mul_div_cancel_right₀ _ hne]
  exact_mod_cast hcast
-- simp.AI include end: prod_cofactor_eq_pow

private lemma zmod16_odd_sq_form (n : ℕ) (h : Odd n) :
    ∃ t : ZMod 16, (n : ZMod 16) ^ 2 = 1 + 8 * t := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have hj2 : k * (k + 1) = 2 * j := by omega
  refine ⟨(j : ZMod 16), ?_⟩
  have hsqnat : (2 * k + 1) ^ 2 = 1 + 8 * j := by
    calc (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * j) + 1 := by rw [hj2]
      _ = 1 + 8 * j := by ring
  calc (((2 * k + 1 : ℕ) : ZMod 16)) ^ 2 = (((2 * k + 1) ^ 2 : ℕ) : ZMod 16) := by
        push_cast
        ring
    _ = ((1 + 8 * j : ℕ) : ZMod 16) := by rw [hsqnat]
    _ = 1 + 8 * (j : ZMod 16) := by push_cast; ring

private lemma zmod16_four_mul_one_add_eight_pow (t : ZMod 16) (n : ℕ) :
    (4 : ZMod 16) * (1 + 8 * t) ^ n = 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc (4 : ZMod 16) * (1 + 8 * t) ^ (n + 1)
          = ((4 : ZMod 16) * (1 + 8 * t) ^ n) * (1 + 8 * t) := by rw [pow_succ]; ring
        _ = (4 : ZMod 16) * (1 + 8 * t) := by rw [ih]
        _ = 4 := by
              calc (4 : ZMod 16) * (1 + 8 * t)
                  = 4 + (32 : ZMod 16) * t := by push_cast; ring
                _ = 4 := by
                      rw [show (32 : ZMod 16) = 0 from by decide]
                      ring

theorem giuga_branch_product_mod_sixteen (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hcard2 : 2 ≤ M.primeFactors.card) (hcardEven : Even M.primeFactors.card)
    (hsum8 : (∑ q ∈ M.primeFactors, q) % 8 = 6) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) % 16 =
      (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
  classical
  set S := M.primeFactors with hSdef
  set P := ∏ p ∈ S, (M / p + 4) with hPdef
  set σ := ∑ q ∈ S, q with hσdef
  have hcard2S : 2 ≤ S.card := by simpa [hSdef] using hcard2
  have hcardEvenS : Even S.card := by simpa [hSdef] using hcardEven
  have hprod : (∏ p ∈ S, M / p) = M ^ (S.card - 1) := by
    rw [hSdef]
    exact prod_cofactor_eq_pow M hsq hM
  have hprod_erase : ∀ p ∈ S, (∏ q ∈ S.erase p, M / q) = M ^ (S.card - 2) * p := by
    intro p hp
    have hp' : p ∈ M.primeFactors := by simpa [hSdef] using hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp'
    have hMpos : 0 < M := by omega
    have hpLe : p ≤ M := Nat.le_of_dvd hMpos hpdvd
    have hpPos : 0 < p := (Nat.prime_of_mem_primeFactors hp').pos
    have hdivPos : 0 < M / p := Nat.div_pos hpLe hpPos
    have hmul : (M / p) * (∏ q ∈ S.erase p, M / q) = M ^ (S.card - 1) := by
      have h := Finset.mul_prod_erase S (fun q => M / q) hp
      rw [hprod] at h
      simpa using h
    have hdivmul : (M / p) * p = M := by
      have h := Nat.mul_div_cancel' hpdvd
      rw [mul_comm] at h
      exact h
    have hmul2 : (M / p) * (M ^ (S.card - 2) * p) = M ^ (S.card - 1) := by
      have hexp : S.card - 2 + 1 = S.card - 1 := by omega
      calc (M / p) * (M ^ (S.card - 2) * p)
          = M ^ (S.card - 2) * ((M / p) * p) := by ring
        _ = M ^ (S.card - 2) * M := by rw [hdivmul]
        _ = M ^ (S.card - 2 + 1) := by rw [pow_succ]
        _ = M ^ (S.card - 1) := by rw [hexp]
    exact Nat.eq_of_mul_eq_mul_left hdivPos (hmul.trans hmul2.symm)
  have hT : (∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16))
      = (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
    calc ∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16)
        = ∑ p ∈ S, ((∏ q ∈ S.erase p, M / q : ℕ) : ZMod 16) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact (Nat.cast_prod (fun q => M / q) (S.erase p)).symm
      _ = ∑ p ∈ S, ((M ^ (S.card - 2) * p : ℕ) : ZMod 16) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [hprod_erase p hp]
      _ = (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
            rw [hσdef]
            calc ∑ p ∈ S, ((M ^ (S.card - 2) * p : ℕ) : ZMod 16)
                = ∑ p ∈ S, ((M : ZMod 16) ^ (S.card - 2) * (p : ZMod 16)) := by
                    apply Finset.sum_congr rfl
                    intro p hp
                    push_cast
                    ring
              _ = (M : ZMod 16) ^ (S.card - 2) * (∑ p ∈ S, (p : ZMod 16)) := by
                    rw [Finset.mul_sum]
              _ = (M : ZMod 16) ^ (S.card - 2) * (↑(∑ p ∈ S, p) : ZMod 16) := by
                    congr 1
                    exact (Nat.cast_sum S (fun p => p)).symm
  have hPcast : (P : ZMod 16) =
      (M : ZMod 16) ^ (S.card - 1) + 4 * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
    have h1 : (P : ZMod 16) = ∏ p ∈ S, (((M / p : ℕ) : ZMod 16) + 4) := by
      rw [hPdef, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      push_cast
      ring
    calc (P : ZMod 16)
        = ∏ p ∈ S, (((M / p : ℕ) : ZMod 16) + 4) := h1
      _ = (∏ p ∈ S, ((M / p : ℕ) : ZMod 16)) +
            4 * ∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16) := by
            exact zmod16_prod_add_four S (fun p => ((M / p : ℕ) : ZMod 16))
      _ = ((∏ p ∈ S, M / p : ℕ) : ZMod 16) +
            4 * ((M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16)) := by
            rw [show (∏ p ∈ S, ((M / p : ℕ) : ZMod 16)) =
                ((∏ p ∈ S, M / p : ℕ) : ZMod 16) from
              (Nat.cast_prod (fun p => M / p) S).symm]
            rw [hT]
      _ = (M : ZMod 16) ^ (S.card - 1) +
            4 * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
            rw [show ((∏ p ∈ S, M / p : ℕ) : ZMod 16) =
                ((M ^ (S.card - 1) : ℕ) : ZMod 16) from by rw [hprod]]
            rw [Nat.cast_pow]
            ring
  obtain ⟨t, ht⟩ := zmod16_odd_sq_form M hodd
  obtain ⟨r, hr⟩ := hcardEvenS
  have hpow : (M : ZMod 16) ^ (S.card - 2) = ((M : ZMod 16) ^ 2) ^ (r - 1) := by
    rw [← pow_mul]
    congr 1
    omega
  have hMpow4 : (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) = 4 := by
    rw [hpow, ht]
    exact zmod16_four_mul_one_add_eight_pow t (r - 1)
  have hsumS : σ % 8 = 6 := by
    rw [hσdef, hSdef]
    exact hsum8
  have hσeq : σ = 8 * (σ / 8) + 6 := by
    have hdm := Nat.div_add_mod σ 8
    rw [hsumS] at hdm
    exact hdm.symm
  have hσ4 : (4 : ZMod 16) * (σ : ZMod 16) = 8 := by
    have hσeqZ : (σ : ZMod 16) =
        (8 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 6 := by
      have h1 : (σ : ZMod 16) = ((8 * (σ / 8) + 6 : ℕ) : ZMod 16) :=
        congrArg (fun x : ℕ => (x : ZMod 16)) hσeq
      refine h1.trans ?_
      push_cast
      ring
    calc (4 : ZMod 16) * (σ : ZMod 16)
        = (4 : ZMod 16) * ((8 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 6) := by
            rw [hσeqZ]
      _ = (32 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 24 := by ring
      _ = 0 * ((σ / 8 : ℕ) : ZMod 16) + 8 := by
            rw [show (32 : ZMod 16) = 0 from by decide,
                show (24 : ZMod 16) = 8 from by decide]
      _ = 8 := by ring
  have hterm : (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) = 8 := by
    calc (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16)
        = ((4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2)) * (σ : ZMod 16) := by ring
      _ = (4 : ZMod 16) * (σ : ZMod 16) := by rw [hMpow4]
      _ = 8 := hσ4
  have hPcast2 : (P : ZMod 16) =
      ((M ^ (M.primeFactors.card - 1) + 8 : ℕ) : ZMod 16) := by
    have hMexp : (M : ZMod 16) ^ (S.card - 1) =
        ((M ^ (M.primeFactors.card - 1) : ℕ) : ZMod 16) := by
      rw [Nat.cast_pow]
    calc (P : ZMod 16)
        = (M : ZMod 16) ^ (S.card - 1) + 8 := by rw [hPcast, hterm]
      _ = ((M ^ (M.primeFactors.card - 1) : ℕ) : ZMod 16) + 8 := by rw [hMexp]
      _ = ((M ^ (M.primeFactors.card - 1) + 8 : ℕ) : ZMod 16) := by
            simpa using (Nat.cast_add (M ^ (M.primeFactors.card - 1)) 8).symm
  have hPmod : P % 16 = (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
    have h := (ZMod.natCast_eq_natCast_iff' P
      (M ^ (M.primeFactors.card - 1) + 8) 16).mp hPcast2
    simpa using h
  simpa [hPdef, hSdef] using hPmod
-- simp.AI include end: giuga_branch_product_mod_sixteen


set_option autoImplicit false in
theorem giuga_branch_mod_sixteen_unconditional (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) % 16 =
      (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
  have localFact0 := @even_card_of_odd_deriv_two_mul_sub_four
  have localFact1 := @even_card_ge_two_of_card_even
  have localFact2 := @giuga_sum_primes_mod_eight
  have localFact3 := @giuga_branch_product_mod_sixteen
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
-- simp.AI include end: giuga_branch_mod_sixteen_unconditional

theorem giuga_branch_quotient_mod_sixteen (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hcard : 2 ≤ M.primeFactors.card) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) % 16 = (M ^ (M.primeFactors.card - 2) + 8) % 16 := by
  let r := M.primeFactors.card
  let P := ∏ p ∈ M.primeFactors, (M / p + 4)
  let Q := P / M
  have hP : P = M * Q := by
    dsimp [Q]
    exact (Nat.mul_div_cancel_left' (giuga_product_dvd_of_deriv_two_mul_sub_four M hsq hM h)).symm
  have hprod : P % 16 = (M ^ (r - 1) + 8) % 16 := by
    simpa [P, r] using giuga_branch_mod_sixteen_unconditional M hM hodd hsq h
  have hpow : M ^ (r - 1) = M * M ^ (r - 2) := by
    have hsub : r - 1 = (r - 2) + 1 := by omega
    rw [hsub, pow_succ, mul_comm]
  have hmod : M * Q ≡ M * M ^ (r - 2) + 8 [MOD 16] := by
    show (M * Q) % 16 = (M * M ^ (r - 2) + 8) % 16
    rw [← hP, ← hpow]
    exact hprod
  have hcopM16 : Nat.Coprime M 16 := by
    have h2 : Nat.Coprime M 2 := hodd.coprime_two_right
    simpa using Nat.Coprime.pow_right 4 h2
  obtain ⟨u, hu_lt, hu_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopM16 (by norm_num : 1 < 16)
  have hum : u * M ≡ 1 [MOD 16] := by
    show (u * M) % 16 = 1 % 16
    rw [mul_comm, hu_mod]
  have hMu16 : M * u ≡ 1 [MOD 16] := by
    show (M * u) % 16 = 1 % 16
    rw [hu_mod]
  have hMu2 : M * u ≡ 1 [MOD 2] := Nat.ModEq.of_dvd (by norm_num : 2 ∣ 16) hMu16
  have hM2 : M ≡ 1 [MOD 2] := by
    obtain ⟨t, ht⟩ := hodd
    show M % 2 = 1 % 2
    omega
  have hu2 : u ≡ 1 [MOD 2] := by
    have h := Nat.ModEq.mul_right u hM2
    have h' : u ≡ M * u [MOD 2] := by
      simpa using h.symm
    exact h'.trans hMu2
  have hu_mod2 : u % 2 = 1 := by
    have h := hu2
    change u % 2 = 1 % 2 at h
    simpa using h
  have huodd : ∃ t, u = 2 * t + 1 := by
    refine ⟨u / 2, ?_⟩
    have hd := Nat.div_add_mod u 2
    omega
  have h8u : 8 * u ≡ 8 [MOD 16] := by
    obtain ⟨t, ht⟩ := huodd
    show (8 * u) % 16 = 8 % 16
    rw [ht]
    omega
  have h8u' : u * 8 ≡ 8 [MOD 16] := by
    simpa [mul_comm] using h8u
  have hleft_eq : u * (M * Q) ≡ Q [MOD 16] := by
    have h := Nat.ModEq.mul_right Q hum
    simpa [mul_assoc] using h
  have hright : u * (M * M ^ (r - 2) + 8) ≡ M ^ (r - 2) + 8 [MOD 16] := by
    have hA : u * (M * M ^ (r - 2)) ≡ M ^ (r - 2) [MOD 16] := by
      have h := Nat.ModEq.mul_right (M ^ (r - 2)) hum
      simpa [mul_assoc] using h
    have h := hA.add h8u'
    simpa [mul_add] using h
  have hQ : Q ≡ M ^ (r - 2) + 8 [MOD 16] := by
    have hmul := Nat.ModEq.mul_left u hmod
    exact (hleft_eq.symm).trans (hmul.trans hright)
  simpa [Q, r, Nat.ModEq] using hQ
-- simp.AI include end: giuga_branch_quotient_mod_sixteen

-- simp.AI include begin: giuga_branch_quotient_eq_prod_defect sha256=15febc8dc1f3d0f5618c2d861f307b9e6f4644bba317cdc321d6e1cd58df4fca
theorem giuga_branch_quotient_eq_prod_defect (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hdvd : ∀ p ∈ M.primeFactors, p ∣ (M / p + 4)) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) / M = ∏ p ∈ M.primeFactors, ((M / p + 4) / p) := by
  have hM0 : M ≠ 0 := by omega
  have hprod : ∏ p ∈ M.primeFactors, p = M := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hM0]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd, pow_one]
  have hsplit :
      ∏ p ∈ M.primeFactors, (M / p + 4) =
        M * ∏ p ∈ M.primeFactors, ((M / p + 4) / p) := by
    have h1 : ∏ p ∈ M.primeFactors, (M / p + 4)
        = ∏ p ∈ M.primeFactors, (p * ((M / p + 4) / p)) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      exact (Nat.mul_div_cancel' (hdvd p hp)).symm
    rw [h1, Finset.prod_mul_distrib, hprod]
  rw [hsplit]
  exact Nat.mul_div_cancel_left (∏ p ∈ M.primeFactors, ((M / p + 4) / p)) (by omega)
-- simp.AI include end: giuga_branch_quotient_eq_prod_defect

-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv
-- simp.AI include end: giuga_prime_dvd_cofactor_add_four

theorem giuga_branch_class_count_multiplicative (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hcard : 2 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    ((M + 4) ^ (M.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3)).card
     * (M + 12) ^ (M.primeFactors.filter (fun p => p % 8 = 5 ∨ p % 8 = 7)).card) % 16
    = (M ^ (M.primeFactors.card - 2) + 8) % 16 := by
  have hdvd : ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) :=
    giuga_prime_dvd_cofactor_add_four M hsq hM h
  have hQeq := giuga_branch_quotient_eq_prod_defect M hM hsq hdvd
  have hQ := giuga_branch_quotient_mod_sixteen M hM hodd hsq hcard h
  have hP := giuga_branch_defect_product_class M hM hodd hsq h
  rw [← hP, ← hQeq]
  exact hQ
