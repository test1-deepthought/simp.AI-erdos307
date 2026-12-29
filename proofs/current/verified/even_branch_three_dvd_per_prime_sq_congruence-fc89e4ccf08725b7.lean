-- simp.AI include begin: even_branch_three_dvd_per_prime_congruence sha256=3f963c36628ef5d4f65a460e3a8e5bfe8cc1aada10f7cd0c5c64f38075451475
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

theorem even_branch_three_dvd_per_prime_congruence (M p : ℕ) (hM : 2 ≤ M)
    (hsq : Squarefree M) (hodd : Odd M) (h3 : 3 ∣ M)
    (hp : p ∈ (M / 3).primeFactors) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ 3 * ((M / 3) / p) + 4 := by
  have hmul : 3 * (M / 3) = M := Nat.mul_div_cancel' h3
  have hM3ne : M / 3 ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
  have h1 : 1 ≤ M / 3 := by omega
  have hsq3 : Squarefree (M / 3) := by
    refine Squarefree.of_mul_right (m := 3) ?_
    rw [hmul]
    exact hsq
  have hp_mem : p ∈ (M / 3).primeFactors := hp
  have hp' := hp
  rw [Nat.mem_primeFactors] at hp'
  obtain ⟨hpp, hpd, -⟩ := hp'
  have hterm : ∀ q ∈ (M / 3).primeFactors, q ≠ p → p ∣ (M / 3) / q := by
    intro q hq hqp
    have hq' := hq
    rw [Nat.mem_primeFactors] at hq'
    obtain ⟨hqpr, hqd, -⟩ := hq'
    have hqpos : 0 < q := hqpr.pos
    have heq : q * ((M / 3) / q) = M / 3 := Nat.mul_div_cancel' hqd
    have hmuldiv : p ∣ q * ((M / 3) / q) := by rw [heq]; exact hpd
    rcases (hpp.dvd_mul).mp hmuldiv with hpq | hpdiv
    · exfalso
      rcases hqpr.eq_one_or_self_of_dvd p hpq with h1' | hpeq
      · exact absurd h1' (by have := hpp.two_le; omega)
      · exact hqp hpeq.symm
    · exact hpdiv
  have hsummod : (∑ q ∈ (M / 3).primeFactors, (M / 3) / q) ≡ (M / 3) / p [MOD p] := by
    apply Nat.sum_modEq_single
    · intro hnot
      exact absurd hp_mem hnot
    · intro q hq hqp
      exact (hterm q hq hqp).modEq_zero_nat
  have hred := even_branch_three_dvd_reduction M hM hsq hodd h3 h
  have hS3 : 3 * (∑ q ∈ (M / 3).primeFactors, (M / 3) / q) ≡ 3 * ((M / 3) / p) [MOD p] :=
    Nat.ModEq.mul_left 3 hsummod
  have h5 : 3 * (∑ q ∈ (M / 3).primeFactors, (M / 3) / q) + 4 = 5 * (M / 3) := by
    omega
  have hsum4 : 3 * (∑ q ∈ (M / 3).primeFactors, (M / 3) / q) + 4 ≡
      3 * ((M / 3) / p) + 4 [MOD p] :=
    Nat.ModEq.add hS3 (Nat.ModEq.refl (n := p) 4)
  have h5mod : 5 * (M / 3) ≡ 0 [MOD p] :=
    (dvd_mul_of_dvd_right hpd 5).modEq_zero_nat
  have hfinal : 3 * ((M / 3) / p) + 4 ≡ 0 [MOD p] := by
    rw [h5] at hsum4
    exact (h5mod.symm.trans hsum4).symm
  exact (Nat.modEq_zero_iff_dvd).mp hfinal
-- simp.AI include end: even_branch_three_dvd_per_prime_congruence

theorem even_branch_three_dvd_per_prime_sq_congruence (M p : ℕ) (hM : 2 ≤ M)
    (hsq : Squarefree M) (hodd : Odd M) (h3 : 3 ∣ M)
    (hp : p ∈ (M / 3).primeFactors) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ^ 2 ∣ M + 4 * p := by
  have hpc := even_branch_three_dvd_per_prime_congruence M p hM hsq hodd h3 hp h
  have hmul : 3 * (M / 3) = M := Nat.mul_div_cancel' h3
  have hp' := hp
  rw [Nat.mem_primeFactors] at hp'
  obtain ⟨hpp, hpd, -⟩ := hp'
  have hdecomp : p * ((M / 3) / p) = M / 3 := Nat.mul_div_cancel' hpd
  obtain ⟨k, hk⟩ := hpc
  refine ⟨k, ?_⟩
  have hM1 : p * (3 * ((M / 3) / p)) = M := by
    rw [show p * (3 * ((M / 3) / p)) = 3 * (p * ((M / 3) / p)) by ring, hdecomp, hmul]
  calc M + 4 * p = p * (3 * ((M / 3) / p)) + 4 * p := by rw [hM1]
    _ = p * (3 * ((M / 3) / p) + 4) := by ring
    _ = p * (p * k) := by rw [hk]
    _ = p ^ 2 * k := by ring
