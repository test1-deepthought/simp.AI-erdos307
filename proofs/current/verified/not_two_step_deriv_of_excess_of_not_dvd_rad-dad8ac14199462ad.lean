-- placeholder

-- simp.AI include begin: not_deficiency_inequality sha256=f3137d270b58a836b5db60340ccb8400db032fbf4c9580c82052ac87d0afdbed
set_option maxRecDepth 100000

def PList : List ℕ :=
  [5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

def Mnum : ℕ := PList.prod
def Nnum : ℕ := (PList.map (fun p => Mnum / p)).sum

lemma PList_nodup : PList.Nodup := by decide
lemma PList_prime : ∀ p ∈ PList, Nat.Prime p := by decide
lemma Mnum_ge : 2 ≤ Mnum := by decide
lemma Mnum_lt_Nnum : Mnum < Nnum := by decide
lemma Nnum_ne_zero : Nnum ≠ 0 := by decide
lemma Nnum_dvd2 : 2 ∣ Nnum := by decide
lemma Nnum_dvd3 : 3 ∣ Nnum := by decide
lemma Nnum_dvd7 : 7 ∣ Nnum := by decide
lemma coprime_MN : Nat.Coprime Mnum Nnum := by decide
lemma Nnum_lower : Mnum ≤ Nnum / 2 + Nnum / 3 + Nnum / 7 := by decide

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

theorem not_deficiency_inequality :
    ¬ (∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ →
        Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) →
        (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
            (∑ p ∈ M.primeFactors, M / p) / q) < M) := by
  intro h
  have hp : ∀ p ∈ PList.toFinset, Nat.Prime p := by
    intro p hp'
    rw [List.mem_toFinset] at hp'
    exact PList_prime p hp'
  have hprod : ∏ p ∈ PList.toFinset, p = Mnum := by
    have h1 := List.prod_toFinset (f := id) PList_nodup
    simpa [Mnum] using h1
  have hpf : Mnum.primeFactors = PList.toFinset := by
    rw [← hprod]
    exact Nat.primeFactors_prod hp
  have hsq : Squarefree Mnum := by
    have h2 := Nat.squarefree_prod_primeFactors Mnum
    rw [hpf, hprod] at h2
    exact h2
  have hsum : ∑ p ∈ Mnum.primeFactors, Mnum / p = Nnum := by
    rw [hpf]
    simpa [Nnum] using List.sum_toFinset (f := fun p => Mnum / p) PList_nodup
  have hrecip : (1 : ℚ) < ∑ p ∈ Mnum.primeFactors, (p : ℚ)⁻¹ := by
    rw [inv_sum_eq_div Mnum Mnum_ge hsq, hsum]
    have hpos : (0 : ℚ) < (Mnum : ℚ) := by
      have h0 : (0 : ℕ) < Mnum := by
        have hge := Mnum_ge
        omega
      exact_mod_cast h0
    rw [one_lt_div hpos]
    exact_mod_cast Mnum_lt_Nnum
  have hconcl : (∑ q ∈ Nnum.primeFactors, Nnum / q) < Mnum := by
    have hc := h Mnum Mnum_ge hsq hrecip (by rw [hsum]; exact coprime_MN)
    rwa [hsum] at hc
  have hsub : ({2, 3, 7} : Finset ℕ) ⊆ Nnum.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, Nnum_dvd2, Nnum_ne_zero⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, Nnum_dvd3, Nnum_ne_zero⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, Nnum_dvd7, Nnum_ne_zero⟩
  have hle : ∑ q ∈ ({2, 3, 7} : Finset ℕ), Nnum / q ≤ ∑ q ∈ Nnum.primeFactors, Nnum / q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
  have hval : ∑ q ∈ ({2, 3, 7} : Finset ℕ), Nnum / q
      = Nnum / 2 + Nnum / 3 + Nnum / 7 := by
    simp [add_assoc]
  have hm : Mnum ≤ ∑ q ∈ Nnum.primeFactors, Nnum / q := by
    refine le_trans Nnum_lower ?_
    rw [← hval]
    exact hle
  exact (not_lt.mpr hm) hconcl
-- simp.AI include end: not_deficiency_inequality

theorem not_two_step_deriv_of_excess_of_not_dvd_rad :
    ¬ (∀ M : ℕ, 2 ≤ M → Squarefree M →
      (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ →
      ¬ (∑ p ∈ M.primeFactors, M / p) ∣ M →
      (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
        (∑ p ∈ M.primeFactors, M / p) / q) < M) := by
  intro h
  refine not_deficiency_inequality (fun M hM hsq hS hcop => h M hM hsq hS ?_)
  intro hdvd
  have hSq := inv_sum_eq_div M hM hsq
  rw [hSq] at hS
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  have hDgt : M < ∑ p ∈ M.primeFactors, M / p := by
    have h1 : (1 : ℚ) * (M : ℚ) < ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) := by
      rw [lt_div_iff₀ hMpos] at hS
      simpa using hS
    have h2 : (M : ℚ) < ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) := by simpa using h1
    exact_mod_cast h2
  have hDpos : 0 < ∑ p ∈ M.primeFactors, M / p := by omega
  have hle : ∑ p ∈ M.primeFactors, M / p ≤ M := Nat.le_of_dvd (by omega) hdvd
  omega
