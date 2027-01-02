-- simp.AI include begin: even_branch_three_dvd_congruence sha256=4e1e87c106b676515aeb1c3baaa3ad53e569b60ebeb709ebf19f272c99be1256
-- simp.AI include begin: even_branch_three_dvd_reduction sha256=c68c54ee9aa622e2edcf67986d003bc0f438a0aa1be37a2e59eb84e1ee849418
theorem even_branch_three_dvd_reduction (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h3 : 3 ∣ M) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) = 5 * (M / 3) - 4 := by
  have hmul : 3 * (M / 3) = M := Nat.mul_div_cancel' h3
  have hM3ne : M / 3 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have h3pf : (3 : ℕ).primeFactors = {3} := by
    ext x
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hpx, hxdvd, -⟩
      have hxle : x ≤ 3 := Nat.le_of_dvd (by norm_num) hxdvd
      have hx2 : 2 ≤ x := hpx.two_le
      interval_cases x
      · norm_num at hxdvd
      · rfl
    · rintro rfl
      exact ⟨by norm_num, dvd_refl 3, by norm_num⟩
  have h3notin : (3 : ℕ) ∉ (M / 3).primeFactors := by
    intro hmem
    rw [Nat.mem_primeFactors] at hmem
    obtain ⟨hpp, hdiv, -⟩ := hmem
    have hsqdvd : 3 * 3 ∣ M := by
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨k, ?_⟩
      rw [← hmul, hk]
      ring
    exact ((Nat.squarefree_iff_prime_squarefree.mp hsq) 3 (by norm_num)) hsqdvd
  have hpf : M.primeFactors = {3} ∪ (M / 3).primeFactors := by
    calc M.primeFactors = (3 * (M / 3)).primeFactors := by rw [hmul]
      _ = (3 : ℕ).primeFactors ∪ (M / 3).primeFactors :=
            Nat.primeFactors_mul (by norm_num) hM3ne
      _ = {3} ∪ (M / 3).primeFactors := by rw [h3pf]
  have hdisj : Disjoint ({3} : Finset ℕ) (M / 3).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    exact h3notin
  have hsum : (∑ p ∈ M.primeFactors, M / p)
      = M / 3 + ∑ p ∈ (M / 3).primeFactors, M / p := by
    rw [hpf, Finset.sum_union hdisj]
    simp
  have hterm : ∀ p ∈ (M / 3).primeFactors, M / p = 3 * ((M / 3) / p) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpd, -⟩ := hp
    have hpos : 0 < p := hpp.pos
    have hM3eq : M / 3 = p * ((M / 3) / p) := (Nat.mul_div_cancel' hpd).symm
    have hMeq : M = p * (3 * ((M / 3) / p)) := by
      calc M = 3 * (M / 3) := hmul.symm
        _ = 3 * (p * ((M / 3) / p)) := congrArg (fun t => 3 * t) hM3eq
        _ = p * (3 * ((M / 3) / p)) := by ring
    conv_lhs => rw [hMeq]
    exact Nat.mul_div_cancel_left _ hpos
  have hsum2 : (∑ p ∈ M.primeFactors, M / p)
      = M / 3 + 3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) := by
    rw [hsum]
    have hh : (∑ p ∈ (M / 3).primeFactors, M / p)
        = ∑ p ∈ (M / 3).primeFactors, 3 * ((M / 3) / p) :=
      Finset.sum_congr rfl (fun p hp => hterm p hp)
    rw [hh, ← Finset.mul_sum]
  have heq : M / 3 + 3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) = 2 * M - 4 := by
    rw [← hsum2]
    exact h
  have h2 : 2 * M = 2 * (3 * (M / 3)) := by rw [hmul]
  rw [h2] at heq
  omega
-- simp.AI include end: even_branch_three_dvd_reduction

theorem even_branch_three_dvd_congruence (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h3 : 3 ∣ M) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    Nat.ModEq 3 (M / 3) 2 := by
  have hmul : 3 * (M / 3) = M := Nat.mul_div_cancel' h3
  have h1 : 1 ≤ M / 3 := by
    have hne : M / 3 ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    omega
  have hred := even_branch_three_dvd_reduction M hM hsq hodd h3 h
  have h5 : 5 * (M / 3) = 3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) + 4 := by omega
  have hA : 4 + 3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) = 5 * (M / 3) := by
    rw [h5]; ring
  have hm1 : 5 * (M / 3) ≡ 4 [MOD 3] := by
    rw [← hA, Nat.add_modEq_left_iff]
    exact dvd_mul_right 3 _
  have h5m : 5 * (M / 3) ≡ 2 * (M / 3) [MOD 3] := by
    have hc : 2 * (M / 3) + 3 * (M / 3) = 5 * (M / 3) := by ring
    rw [← hc, Nat.add_modEq_left_iff]
    exact dvd_mul_right 3 _
  have h2 : 2 * (M / 3) ≡ 4 [MOD 3] := h5m.symm.trans hm1
  have h4c : 4 * (M / 3) ≡ 8 [MOD 3] := by
    have hh : 2 * (2 * (M / 3)) ≡ 2 * 4 [MOD 3] := Nat.ModEq.mul_left 2 h2
    have e : 2 * (2 * (M / 3)) = 4 * (M / 3) := by ring
    have e2 : 2 * 4 = 8 := by norm_num
    rw [e, e2] at hh
    exact hh
  have h4c2 : 4 * (M / 3) ≡ 2 [MOD 3] := h4c.trans (by decide : (8 : ℕ) ≡ 2 [MOD 3])
  have hrel2 : (M / 3) + 3 * (M / 3) ≡ (M / 3) [MOD 3] :=
    (Nat.add_modEq_left_iff).mpr (dvd_mul_right 3 (M / 3))
  have hrel : (M / 3) ≡ 4 * (M / 3) [MOD 3] := by
    have hc : (M / 3) + 3 * (M / 3) = 4 * (M / 3) := by ring
    rw [hc] at hrel2
    exact hrel2.symm
  exact hrel.trans h4c2
-- simp.AI include end: even_branch_three_dvd_congruence

theorem even_branch_three_dvd_M3_mod_six (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (h3 : 3 ∣ M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Nat.ModEq 6 (M / 3) 5 := by
  have hcong := even_branch_three_dvd_congruence M hM hsq hodd h3 h
  have hmul : 3 * (M / 3) = M := Nat.mul_div_cancel' h3
  have hodd3 : Odd (M / 3) := by
    have ho : Odd (3 * (M / 3)) := by rw [hmul]; exact hodd
    exact Nat.Odd.of_mul_right ho
  have h2 : (M / 3) ≡ 5 [MOD 2] := by
    have h1 : (M / 3) % 2 = 1 := Nat.odd_iff.mp hodd3
    unfold Nat.ModEq
    rw [h1]
  have h3' : (M / 3) ≡ 5 [MOD 3] := by
    have h25 : (2 : ℕ) ≡ 5 [MOD 3] := by decide
    exact hcong.trans h25
  have hcop : Nat.Coprime 2 3 := by decide
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h3'⟩
