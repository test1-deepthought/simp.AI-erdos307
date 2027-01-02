import Mathlib

-- simp.AI include begin: cycle_oriented_prime_sum_strict_deficient sha256=3f8331bde675f9d0c2c4bfb613c8db1f04607503520213810fac89d41225f657
def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1


set_option autoImplicit false in

-- simp.AI include begin: cycle_oriented_prime_sum_le_exp sha256=b89ea555e967bed42c695f44534ac66e847cc5626de0390e0fc5fc8adcf31825
-- simp.AI include begin: cycle_oriented_prime_factor_partner_exp_le sha256=3b64ee144659d22df354632d66dfe6db3d44bb9cb4adc61b2ec9f8f6cf5c8f3e
theorem cycle_oriented_prime_factor_partner_exp_le (M N q : ℕ) (hN : 2 ≤ N)
    (hcard : 3 ≤ N.primeFactors.card)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) :
    N / q + (N.primeFactors.card - 1) * (q * (2 * 3 ^ (N.primeFactors.card - 3))) ≤ M := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hprodbound : ∀ S : Finset ℕ, (∀ s ∈ S, Nat.Prime s) → 1 ≤ S.card →
      2 * 3 ^ (S.card - 1) ≤ ∏ s ∈ S, s := by
    intro S hS hSc
    by_cases h2 : (2 : ℕ) ∈ S
    · have hSeq : S = insert 2 (S.erase 2) := (Finset.insert_erase h2).symm
      have hnotmem : (2 : ℕ) ∉ S.erase 2 := by simp
      have hcard' : (S.erase 2).card = S.card - 1 := Finset.card_erase_of_mem h2
      have hge : ∀ s ∈ S.erase 2, (3 : ℕ) ≤ s := by
        intro s hs
        have hsp : Nat.Prime s := hS s (Finset.mem_of_mem_erase hs)
        have hsne : s ≠ 2 := (Finset.mem_erase.mp hs).1
        have := hsp.two_le
        omega
      have hprod3 : (3 : ℕ) ^ (S.erase 2).card ≤ ∏ s ∈ S.erase 2, s := by
        have h := Finset.prod_le_prod (s := S.erase 2) (f := fun _ => (3 : ℕ))
          (g := fun s => s) (fun s hs => hge s hs)
        rw [Finset.prod_const] at h
        exact h
      have hprodS : ∏ s ∈ S, s = 2 * ∏ s ∈ S.erase 2, s := by
        conv_lhs => rw [hSeq]
        rw [Finset.prod_insert hnotmem]
      rw [hprodS, ← hcard']
      exact Nat.mul_le_mul_left 2 hprod3
    · have hge : ∀ s ∈ S, (3 : ℕ) ≤ s := by
        intro s hs
        have hsp : Nat.Prime s := hS s hs
        have hsne : s ≠ 2 := by intro h; exact h2 (h ▸ hs)
        have := hsp.two_le
        omega
      have hprod3 : (3 : ℕ) ^ S.card ≤ ∏ s ∈ S, s := by
        have h := Finset.prod_le_prod (s := S) (f := fun _ => (3 : ℕ))
          (g := fun s => s) (fun s hs => hge s hs)
        rw [Finset.prod_const] at h
        exact h
      have hpow : 2 * 3 ^ (S.card - 1) ≤ 3 ^ S.card := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
        rw [hm]
        simp only [Nat.succ_sub_one, pow_succ]
        have hpos : 0 < 3 ^ m := pow_pos (by norm_num) m
        nlinarith [hpos]
      exact le_trans hpow hprod3
  have hterm : ∀ r ∈ N.primeFactors.erase q,
      q * (2 * 3 ^ (N.primeFactors.card - 3)) ≤ N / r := by
    intro r hr
    have hrmem : r ∈ N.primeFactors := (Finset.mem_erase.mp hr).2
    have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hrmem
    have hrdiv : r ∣ N := Nat.dvd_of_mem_primeFactors hrmem
    set T : Finset ℕ := (N.primeFactors.erase q).erase r with hTdef
    have hTcard : T.card = N.primeFactors.card - 2 := by
      have h1 : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
        Finset.card_erase_of_mem hq
      have hrmem' : r ∈ N.primeFactors.erase q := Finset.mem_erase.mpr ⟨hrne, hrmem⟩
      have h2 : T.card = (N.primeFactors.erase q).card - 1 := Finset.card_erase_of_mem hrmem'
      omega
    have hTq : q ∉ T := by
      have h : T ⊆ N.primeFactors.erase q := by
        intro s hs; simp only [hTdef] at hs; exact (Finset.mem_erase.mp hs).2
      intro hmem
      exact (Finset.mem_erase.mp (h hmem)).1 rfl
    have hTsub : T ⊆ N.primeFactors := by
      intro s hs
      simp only [hTdef] at hs
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
    have hTins : insert q T = N.primeFactors.erase r := by
      ext x
      simp only [Finset.mem_insert, hTdef, Finset.mem_erase]
      constructor
      · rintro (rfl | hT)
        · exact ⟨hrne.symm, hq⟩
        · exact ⟨hT.1, hT.2.2⟩
      · rintro ⟨hxr, hxpf⟩
        rcases eq_or_ne x q with rfl | hxq
        · exact Or.inl rfl
        · exact Or.inr ⟨hxr, hxq, hxpf⟩
    have hR : ∏ s ∈ N.primeFactors, s = r * (q * ∏ s ∈ T, s) := by
      have hnotr : r ∉ insert q T := by
        rw [hTins]; simp
      have hpf : N.primeFactors = insert r (insert q T) := by
        rw [hTins]; exact (Finset.insert_erase hrmem).symm
      rw [hpf, Finset.prod_insert hnotr, Finset.prod_insert hTq]
    have hNmul : r * (N / r) = N := Nat.mul_div_cancel' hrdiv
    have hrpos : 0 < r := hrprime.pos
    have hraddvd : ∏ s ∈ N.primeFactors, s ∣ N := Nat.prod_primeFactors_dvd N
    have hdvd1 : r * (q * ∏ s ∈ T, s) ∣ r * (N / r) := by
      rw [hNmul, ← hR]; exact hraddvd
    have hdvd : q * ∏ s ∈ T, s ∣ N / r := (Nat.mul_dvd_mul_iff_left hrpos).mp hdvd1
    have hleN : r ≤ N := Nat.le_of_dvd (by omega) hrdiv
    have hdivpos : 0 < N / r := Nat.div_pos hleN hrpos
    have hRle : q * ∏ s ∈ T, s ≤ N / r := Nat.le_of_dvd hdivpos hdvd
    have hTpos : 1 ≤ T.card := by omega
    have hRbound : 2 * 3 ^ (N.primeFactors.card - 3) ≤ ∏ s ∈ T, s := by
      have h := hprodbound T (fun s hs => Nat.prime_of_mem_primeFactors (hTsub hs)) hTpos
      have hcard' : T.card - 1 = N.primeFactors.card - 3 := by omega
      rwa [hcard'] at h
    exact le_trans (Nat.mul_le_mul_left q hRbound) hRle
  have hsumq : (N.primeFactors.erase q).card * (q * (2 * 3 ^ (N.primeFactors.card - 3)))
      ≤ ∑ r ∈ N.primeFactors.erase q, N / r := by
    have h := Finset.sum_le_sum (fun r hr => hterm r hr)
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hcardErase : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hq
  have hsumq' : (N.primeFactors.card - 1) * (q * (2 * 3 ^ (N.primeFactors.card - 3)))
      ≤ ∑ r ∈ N.primeFactors.erase q, N / r := by
    rwa [hcardErase] at hsumq
  have hsplit : M = N / q + ∑ r ∈ N.primeFactors.erase q, N / r := by
    rw [← hNM]
    exact (Finset.add_sum_erase N.primeFactors (fun r => N / r) hq).symm
  calc N / q + (N.primeFactors.card - 1) * (q * (2 * 3 ^ (N.primeFactors.card - 3)))
      ≤ N / q + ∑ r ∈ N.primeFactors.erase q, N / r := Nat.add_le_add_left hsumq' (N / q)
      _ = M := hsplit.symm
-- simp.AI include end: cycle_oriented_prime_factor_partner_exp_le

theorem cycle_oriented_prime_sum_le_exp (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcard : 3 ≤ N.primeFactors.card)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ q ∈ N.primeFactors, q) * (2 * 3 ^ (N.primeFactors.card - 3)) ≤ M := by
  have hterm : ∀ q ∈ N.primeFactors,
      N / q + (N.primeFactors.card - 1) * (q * (2 * 3 ^ (N.primeFactors.card - 3))) ≤ M := by
    intro q hq
    exact cycle_oriented_prime_factor_partner_exp_le M N q hN hcard hNM hq
  have hsum := Finset.sum_le_sum (fun q hq => hterm q hq)
  have hLHS : (∑ q ∈ N.primeFactors,
        (N / q + (N.primeFactors.card - 1) * (q * (2 * 3 ^ (N.primeFactors.card - 3)))))
      = M + (N.primeFactors.card - 1) *
          ((∑ q ∈ N.primeFactors, q) * (2 * 3 ^ (N.primeFactors.card - 3))) := by
    rw [Finset.sum_add_distrib, hNM]
    congr 1
    rw [← Finset.mul_sum]
    rw [Finset.sum_mul]
  have hRHS : (∑ q ∈ N.primeFactors, M) = N.primeFactors.card * M := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [hLHS, hRHS] at hsum
  have hmul : N.primeFactors.card * M = (N.primeFactors.card - 1) * M + M := by
    have hcardEq : N.primeFactors.card = (N.primeFactors.card - 1) + 1 := by omega
    conv_lhs => rw [hcardEq]
    rw [add_mul, one_mul]
  rw [hmul] at hsum
  have hcancel : (N.primeFactors.card - 1) *
      ((∑ q ∈ N.primeFactors, q) * (2 * 3 ^ (N.primeFactors.card - 3)))
      ≤ (N.primeFactors.card - 1) * M := by omega
  have hpos : 0 < N.primeFactors.card - 1 := by omega
  exact Nat.le_of_mul_le_mul_left hcancel hpos
-- simp.AI include end: cycle_oriented_prime_sum_le_exp

theorem cycle_oriented_prime_sum_strict_deficient (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcard : 3 ≤ N.primeFactors.card)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hlt : M < N) :
    (∑ q ∈ N.primeFactors, q) * (2 * 3 ^ (N.primeFactors.card - 3)) < N := by
  have h1 := cycle_oriented_prime_sum_le_exp M N hM hN hcard hNM
  exact lt_of_le_of_lt h1 hlt
-- simp.AI include end: cycle_oriented_prime_sum_strict_deficient

theorem cycle_oriented_deficient_card_exp_lower (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcard : 3 ≤ N.primeFactors.card)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hlt : M < N) :
    2 * N.primeFactors.card * (2 * 3 ^ (N.primeFactors.card - 3)) < N := by
  have hS := cycle_oriented_prime_sum_strict_deficient M N hM hN hcard hNM hlt
  have h2card : 2 * N.primeFactors.card ≤ ∑ q ∈ N.primeFactors, q := by
    have h : ∑ q ∈ N.primeFactors, (2 : ℕ) ≤ ∑ q ∈ N.primeFactors, q := by
      apply Finset.sum_le_sum
      intro q hq
      exact (Nat.prime_of_mem_primeFactors hq).two_le
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h
  calc 2 * N.primeFactors.card * (2 * 3 ^ (N.primeFactors.card - 3))
      = (2 * N.primeFactors.card) * (2 * 3 ^ (N.primeFactors.card - 3)) := by ring
    _ ≤ (∑ q ∈ N.primeFactors, q) * (2 * 3 ^ (N.primeFactors.card - 3)) :=
        Nat.mul_le_mul_right _ h2card
    _ < N := hS
