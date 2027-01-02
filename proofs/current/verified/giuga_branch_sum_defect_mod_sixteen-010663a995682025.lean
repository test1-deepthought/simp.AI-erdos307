-- simp.AI include begin: giuga_branch_defect_cofactor_mod_eight sha256=fad11febc42a46e5f677ba866778000c471015b54d1009d4ae165f53033e53eb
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

theorem giuga_branch_defect_cofactor_mod_eight (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ((M / p + 4) / p) % 8 = (M + 4) % 8 := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  have hp_not_two : p ≠ 2 := by
    intro hp2
    subst p
    obtain ⟨c, hc⟩ := hp_dvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_not_two
  have hcoef : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hpc : p * ((M / p + 4) / p) = M / p + 4 := Nat.mul_div_cancel' hcoef
  have hp2mod : p ^ 2 % 8 = 1 := by
    obtain ⟨t, ht⟩ := Nat.eight_dvd_sq_sub_one_of_odd hp_odd
    have hppos : 0 < p := by have := hp_prime.two_le; omega
    have hp2ge : 1 ≤ p ^ 2 := Nat.succ_le_of_lt (pow_pos hppos 2)
    have hp2eq : p ^ 2 = 8 * t + 1 := by
      have hsub := Nat.sub_add_cancel hp2ge
      rw [ht] at hsub
      exact hsub.symm
    rw [hp2eq]
    omega
  let t := (M / p + 4) / p
  have hmul : p ^ 2 * t = M + 4 * p := by
    calc
      p ^ 2 * t = p * (p * t) := by ring
      _ = p * (M / p + 4) := by rw [hpc]
      _ = p * (M / p) + 4 * p := by ring
      _ = M + 4 * p := by rw [hMxp]
  have hleft : (p ^ 2 * t) % 8 = t % 8 := by
    rw [Nat.mul_mod, hp2mod, one_mul, Nat.mod_mod]
  have h4p : (4 * p) % 8 = 4 := by
    obtain ⟨k, hk⟩ := hp_odd
    rw [hk]
    omega
  have hright : (M + 4 * p) % 8 = (M + 4) % 8 := by
    calc
      (M + 4 * p) % 8 = (M % 8 + (4 * p) % 8) % 8 := Nat.add_mod _ _ _
      _ = (M % 8 + 4) % 8 := by rw [h4p]
      _ = (M + 4) % 8 := by simpa using (Nat.add_mod M 4 8).symm
  have hmeq : (p ^ 2 * t) % 8 = (M + 4 * p) % 8 := by rw [hmul]
  calc
    t % 8 = (p ^ 2 * t) % 8 := hleft.symm
    _ = (M + 4 * p) % 8 := hmeq
    _ = (M + 4) % 8 := hright
-- simp.AI include end: giuga_branch_defect_cofactor_mod_eight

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

-- simp.AI include begin: sum_add_pow_modEq_prod_of_mod_eight sha256=f47904757cf052af36fb83221a0a2c4d13d2c1beecbedaad70d06ebd1d247cde
lemma sum_add_pow_modEq_prod_of_mod_eight (A : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (hc_odd : Odd c) (hc_lt : c < 8) (h8 : ∀ x ∈ A, f x % 8 = c) : Nat.ModEq 16 (∑ x ∈ A, f x + c ^ A.card) (A.card * c + ∏ x ∈ A, f x) := by
  classical
  have hprodZ : (∏ x ∈ A, (f x : ZMod 16)) =
      (c : ZMod 16) ^ A.card + (8 : ZMod 16) * (∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16)) := by
    revert h8
    induction A using Finset.induction_on with
    | empty =>
        intro h8
        simp
    | insert a s ha ih =>
        intro h8
        have ha8 : f a % 8 = c := h8 a (Finset.mem_insert_self a s)
        have hs8 : ∀ x ∈ s, f x % 8 = c := fun x hx => h8 x (Finset.mem_insert_of_mem hx)
        have ihs := ih hs8
        have hda : f a = c + 8 * (f a / 8) := by
          have hd := Nat.div_add_mod (f a) 8
          rw [ha8] at hd
          omega
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        rw [ihs]
        have hdaZ : (f a : ZMod 16) = (c : ZMod 16) + (8 : ZMod 16) * ((f a / 8 : ℕ) : ZMod 16) := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hda
          simpa using hcast
        obtain ⟨t, ht⟩ := (Odd.pow hc_odd : Odd (c ^ s.card))
        obtain ⟨u, hu⟩ := hc_odd
        have hcZ : (c : ZMod 16) = (2 : ZMod 16) * (u : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hu
          simpa using hcast
        have hpowZ : (c : ZMod 16) ^ s.card = (2 : ZMod 16) * (t : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) ht
          simpa using hcast
        rw [hdaZ, pow_succ, hpowZ, hcZ]
        have h16 : (16 : ZMod 16) = 0 := ZMod.natCast_self 16
        have h64 : (64 : ZMod 16) = 0 := by
          have h64eq : (64 : ZMod 16) = (4 : ZMod 16) * (16 : ZMod 16) := by ring
          rw [h64eq, h16, mul_zero]
        ring_nf
        simp [h16, h64]
  have hdecomp : ∀ x ∈ A, f x = c + 8 * (f x / 8) := by
    intro x hx
    have hd := Nat.div_add_mod (f x) 8
    rw [h8 x hx] at hd
    omega
  have hsum : (∑ x ∈ A, f x) = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
    calc
      (∑ x ∈ A, f x) = ∑ x ∈ A, (c + 8 * (f x / 8)) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hdecomp x hx
      _ = (∑ x ∈ A, c) + (∑ x ∈ A, 8 * (f x / 8)) := by rw [Finset.sum_add_distrib]
      _ = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
        rw [Finset.sum_const, Finset.mul_sum]
        simp
  have hprodNat : ((∏ x ∈ A, f x : ℕ) : ZMod 16) =
      ((c ^ A.card : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    have hcast : ((∏ x ∈ A, f x : ℕ) : ZMod 16) = ∏ x ∈ A, (f x : ZMod 16) := by
      push_cast
      rfl
    have hsumcast : ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) = ∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16) := by
      push_cast
      rfl
    rw [hcast, hsumcast, Nat.cast_pow]
    exact hprodZ
  have hsumZ : ((∑ x ∈ A, f x : ℕ) : ZMod 16) =
      ((A.card * c : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    rw [hsum]
    push_cast
    ring
  have hmain : (((∑ x ∈ A, f x + c ^ A.card : ℕ) : ZMod 16)) =
      (((A.card * c + ∏ x ∈ A, f x : ℕ) : ZMod 16)) := by
    rw [Nat.cast_add, Nat.cast_add]
    rw [hsumZ, hprodNat]
    push_cast
    ring
  exact (ZMod.natCast_eq_natCast_iff _ _ 16).mp hmain
-- simp.AI include end: sum_add_pow_modEq_prod_of_mod_eight

theorem giuga_branch_sum_defect_mod_sixteen (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hdvd : ∀ p ∈ M.primeFactors, p ∣ (M / p + 4))
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Nat.ModEq 16
      ((∑ p ∈ M.primeFactors, (M / p + 4) / p) + ((M + 4) % 8) ^ M.primeFactors.card)
      (M.primeFactors.card * ((M + 4) % 8) + (∏ p ∈ M.primeFactors, (M / p + 4)) / M) := by
  have hEven4 : Even 4 := ⟨2, by norm_num⟩
  have hEven8 : Even 8 := ⟨4, by norm_num⟩
  have hmodd : Odd (M + 4) := Odd.add_even hodd hEven4
  have hc_odd : Odd ((M + 4) % 8) := Odd.mod_even hmodd hEven8
  have hc_lt : (M + 4) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h8 : ∀ x ∈ M.primeFactors, (M / x + 4) / x % 8 = (M + 4) % 8 := by
    intro p hp
    exact giuga_branch_defect_cofactor_mod_eight M p hM hodd hsq hp h
  have hmod := sum_add_pow_modEq_prod_of_mod_eight M.primeFactors
    (fun p => (M / p + 4) / p) ((M + 4) % 8) hc_odd hc_lt h8
  have hquot := giuga_branch_quotient_eq_prod_defect M hM hsq hdvd
  rw [← hquot] at hmod
  exact hmod
