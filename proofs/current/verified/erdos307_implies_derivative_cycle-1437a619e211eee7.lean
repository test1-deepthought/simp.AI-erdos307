private lemma prime_dvd_prod_primes : ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) →
    ∀ (p : ℕ), Nat.Prime p → p ∣ ∏ q ∈ S, q → p ∈ S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro hS p hp hdvd
      simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
      exfalso
      have h2 := hp.two_le
      omega
  | insert a s ha ih =>
      intro hS p hp hdvd
      simp only [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hps
      · have hSa : Nat.Prime a := hS a (Finset.mem_insert_self a s)
        have hpeq : p = a := (Nat.prime_dvd_prime_iff_eq hp hSa).mp hpa
        rw [hpeq]
        exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem
          (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) p hp hps)

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hxdvd
  have hxM : x ∣ ∏ p ∈ S, p := dvd_trans (dvd_mul_right x x) hxdvd
  have hxP : x ∈ S := prime_dvd_prod_primes S hS x hx hxM
  set A := ∏ r ∈ S.erase x, r with hAdef
  have hMA : (∏ r ∈ S, r) = x * A := by
    rw [hAdef]
    exact (Finset.mul_prod_erase S (fun y : ℕ => y) hxP).symm
  obtain ⟨c, hc⟩ := hxdvd
  have hxc : A = x * c := by
    have h1 : x * A = x * (x * c) := by
      calc x * A = ∏ r ∈ S, r := hMA.symm
        _ = x * x * c := hc
        _ = x * (x * c) := by ring
    exact Nat.mul_left_cancel hx.pos h1
  have hxA : x ∣ A := ⟨c, hxc⟩
  rw [hAdef] at hxA
  have hxmem : x ∈ S.erase x :=
    prime_dvd_prod_primes (S.erase x) (fun q hq => hS q (Finset.mem_erase.mp hq).2) x hx hxA
  exact (Finset.mem_erase.mp hxmem).1 rfl

private lemma prime_not_dvd_deriv_sum (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (p : ℕ) (hp : Nat.Prime p) (hpS : p ∈ S) :
    ¬ p ∣ ∑ q ∈ S, (∏ r ∈ S, r) / q := by
  intro hdvd
  set A := ∏ r ∈ S.erase p, r with hAdef
  have hMA : (∏ r ∈ S, r) = p * A := by
    rw [hAdef]
    exact (Finset.mul_prod_erase S (fun y : ℕ => y) hpS).symm
  have hDp : (∏ r ∈ S, r) / p = A := by
    rw [hMA]
    exact Nat.mul_div_cancel_left A hp.pos
  have hcast0 : ((∑ q ∈ S, (∏ r ∈ S, r) / q : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hcast0
  have hzero : ∀ q ∈ S, q ≠ p → (((∏ r ∈ S, r) / q : ℕ) : ZMod p) = 0 := by
    intro q hq hqp
    have hqpos : 0 < q := (hS q hq).pos
    have hqdiv : q ∣ A := by
      rw [hAdef]
      exact Finset.dvd_prod_of_mem (fun y : ℕ => y) (Finset.mem_erase.mpr ⟨hqp, hq⟩)
    obtain ⟨B, hB⟩ := hqdiv
    have hMq : (∏ r ∈ S, r) = q * (p * B) := by
      rw [hMA, hB]
      ring
    have hDq : (∏ r ∈ S, r) / q = p * B := by
      rw [hMq]
      exact Nat.mul_div_cancel_left (p * B) hqpos
    exact (ZMod.natCast_eq_zero_iff _ p).mpr ⟨B, hDq⟩
  have hsum_eq : (∑ q ∈ S, (((∏ r ∈ S, r) / q : ℕ) : ZMod p))
      = (((∏ r ∈ S, r) / p : ℕ) : ZMod p) := by
    refine Finset.sum_eq_single p ?_ ?_
    · intro q hq hqp
      exact hzero q hq hqp
    · intro hnot
      exact False.elim (absurd hpS hnot)
  rw [hsum_eq, hDp] at hcast0
  have hpA : p ∣ A := (ZMod.natCast_eq_zero_iff A p).mp hcast0
  rw [hAdef] at hpA
  have hmem : p ∈ S.erase p :=
    prime_dvd_prod_primes (S.erase p) (fun q hq => hS q (Finset.mem_erase.mp hq).2) p hp hpA
  exact (Finset.mem_erase.mp hmem).1 rfl

-- simp.AI include begin: recip_sum_eq_deriv_div sha256=ba9767667d74d59c9815adb7cdddf4647c85920a979415979a4fccaedf5c0770
theorem recip_sum_eq_deriv_div (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) : (∑ p ∈ P, (p : ℚ)⁻¹) = ((∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
  have hRpos : 0 < ∏ r ∈ P, r := Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hRne : ((∏ r ∈ P, r : ℕ) : ℚ) ≠ 0 := by
    have h : (∏ r ∈ P, r : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hRpos
    exact_mod_cast h
  have hterm : ∀ p ∈ P, (p : ℚ)⁻¹ = (((∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
    intro p hp
    have hdvd : p ∣ ∏ r ∈ P, r := Finset.dvd_prod_of_mem (fun r => r) hp
    have hpne : (p : ℚ) ≠ 0 := by
      have h : p ≠ 0 := (hP p hp).pos.ne'
      exact_mod_cast h
    have hmul : ((∏ r ∈ P, r : ℕ) : ℚ) = (p : ℚ) * (((∏ r ∈ P, r) / p : ℕ) : ℚ) := by
      have hnat : p * ((∏ r ∈ P, r) / p) = ∏ r ∈ P, r := Nat.mul_div_cancel' hdvd
      calc ((∏ r ∈ P, r : ℕ) : ℚ) = ((p * ((∏ r ∈ P, r) / p) : ℕ) : ℚ) := by rw [hnat]
        _ = (p : ℚ) * (((∏ r ∈ P, r) / p : ℕ) : ℚ) := by push_cast; ring
    rw [eq_div_iff hRne, hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
  calc (∑ p ∈ P, (p : ℚ)⁻¹)
      = ∑ p ∈ P, (((∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) :=
        Finset.sum_congr rfl hterm
    _ = (∑ p ∈ P, (((∏ r ∈ P, r) / p : ℕ) : ℚ)) / ((∏ r ∈ P, r : ℕ) : ℚ) :=
        (Finset.sum_div _ _ _).symm
    _ = ((∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
        congr 1
        push_cast
        rfl
-- simp.AI include end: recip_sum_eq_deriv_div

theorem erdos307_implies_derivative_cycle
    (h : ∃ P Q : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧
      (∑ q ∈ N.primeFactors, N / q) = M := by
  obtain ⟨P, Q, hP, hQ, heq⟩ := h
  have hneP : P.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at heq
    simp at heq
  have hneQ : Q.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at heq
    simp at heq
  obtain ⟨p0, hp0⟩ := hneP
  obtain ⟨q0, hq0⟩ := hneQ
  set M := ∏ p ∈ P, p with hMdef
  set N := ∏ q ∈ Q, q with hNdef
  have hM2 : 2 ≤ M := by
    rw [hMdef]
    have h1 : p0 ≤ ∏ p ∈ P, p :=
      Finset.single_le_prod (f := fun x : ℕ => x)
        (fun p hp => by have hh := (hP p hp).two_le; omega) hp0
    have h2 : 2 ≤ p0 := (hP p0 hp0).two_le
    omega
  have hN2 : 2 ≤ N := by
    rw [hNdef]
    have h1 : q0 ≤ ∏ q ∈ Q, q :=
      Finset.single_le_prod (f := fun x : ℕ => x)
        (fun q hq => by have hh := (hQ q hq).two_le; omega) hq0
    have h2 : 2 ≤ q0 := (hQ q0 hq0).two_le
    omega
  have hsqM : Squarefree M := by
    rw [hMdef]
    exact squarefree_prod_primes P hP
  have hsqN : Squarefree N := by
    rw [hNdef]
    exact squarefree_prod_primes Q hQ
  have hpfM : M.primeFactors = P := by
    rw [hMdef]
    exact Nat.primeFactors_prod hP
  have hpfN : N.primeFactors = Q := by
    rw [hNdef]
    exact Nat.primeFactors_prod hQ
  have hprodM : (∏ r ∈ M.primeFactors, r) = M := Nat.prod_primeFactors_of_squarefree hsqM
  have hprodN : (∏ r ∈ N.primeFactors, r) = N := Nat.prod_primeFactors_of_squarefree hsqN
  set DM := ∑ p ∈ M.primeFactors, M / p with hDMdef
  set DN := ∑ q ∈ N.primeFactors, N / q with hDNdef
  have hSP : (∑ p ∈ P, (p : ℚ)⁻¹) = (DM : ℚ) / ((M : ℕ) : ℚ) := by
    have h1 := recip_sum_eq_deriv_div P hP
    have hsum : (∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) = DM := by
      rw [hDMdef, ← hpfM, hprodM]
    have hprod : (∏ r ∈ P, r : ℕ) = M := hMdef.symm
    rw [hsum, hprod] at h1
    exact h1
  have hSQ : (∑ q ∈ Q, (q : ℚ)⁻¹) = (DN : ℚ) / ((N : ℕ) : ℚ) := by
    have h1 := recip_sum_eq_deriv_div Q hQ
    have hsum : (∑ q ∈ Q, (∏ r ∈ Q, r) / q : ℕ) = DN := by
      rw [hDNdef, ← hpfN, hprodN]
    have hprod : (∏ r ∈ Q, r : ℕ) = N := hNdef.symm
    rw [hsum, hprod] at h1
    exact h1
  have hM0 : 0 < M := by omega
  have hN0 : 0 < N := by omega
  have hMne : ((M : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show M ≠ 0 by omega)
  have hNne : ((N : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hqeq : (DM : ℚ) / (M : ℚ) * ((DN : ℚ) / (N : ℚ)) = 1 := by
    rw [← hSP, ← hSQ]
    exact heq
  have h1Q : (DM : ℚ) * (DN : ℚ) = (M : ℚ) * (N : ℚ) := by
    have h3 : (DM : ℚ) / (M : ℚ) * ((DN : ℚ) / (N : ℚ)) * ((M : ℚ) * (N : ℚ))
        = (DM : ℚ) * (DN : ℚ) := by
      rw [div_mul_div_comm]
      exact div_mul_cancel₀ _ (mul_ne_zero hMne hNne)
    rw [hqeq, one_mul] at h3
    exact h3.symm
  have hnat : DM * DN = M * N := by exact_mod_cast h1Q
  have hprM : ∀ r ∈ M.primeFactors, Nat.Prime r :=
    fun r hr => (Nat.mem_primeFactors.mp hr).1
  have hprN : ∀ r ∈ N.primeFactors, Nat.Prime r :=
    fun r hr => (Nat.mem_primeFactors.mp hr).1
  have hDM_rew : DM = ∑ q ∈ M.primeFactors, (∏ r ∈ M.primeFactors, r) / q := by
    rw [hDMdef]
    exact Finset.sum_congr rfl (fun q hq => by rw [hprodM])
  have hDN_rew : DN = ∑ q ∈ N.primeFactors, (∏ r ∈ N.primeFactors, r) / q := by
    rw [hDNdef]
    exact Finset.sum_congr rfl (fun q hq => by rw [hprodN])
  have hcopM : Nat.Coprime DM M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpDM : p ∣ DM := dvd_trans hpg (Nat.gcd_dvd_left DM M)
    have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_right DM M)
    have hMne0 : M ≠ 0 := by omega
    have hpMem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hMne0⟩
    have hpd : p ∣ ∑ q ∈ M.primeFactors, (∏ r ∈ M.primeFactors, r) / q := by
      rwa [hDM_rew] at hpDM
    exact prime_not_dvd_deriv_sum M.primeFactors hprM p hp hpMem hpd
  have hcopN : Nat.Coprime DN N := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpDN : p ∣ DN := dvd_trans hpg (Nat.gcd_dvd_left DN N)
    have hpN : p ∣ N := dvd_trans hpg (Nat.gcd_dvd_right DN N)
    have hNne0 : N ≠ 0 := by omega
    have hpMem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, hNne0⟩
    have hpd : p ∣ ∑ q ∈ N.primeFactors, (∏ r ∈ N.primeFactors, r) / q := by
      rwa [hDN_rew] at hpDN
    exact prime_not_dvd_deriv_sum N.primeFactors hprN p hp hpMem hpd
  have hdvdDM : DM ∣ N := by
    have hD : DM ∣ M * N := by
      have h := dvd_mul_right DM DN
      rwa [hnat] at h
    exact hcopM.dvd_of_dvd_mul_left hD
  have hdvdDN : DN ∣ M := by
    have hD : DN ∣ N * M := by
      have h : DN ∣ DM * DN := dvd_mul_left DN DM
      rw [hnat, mul_comm M N] at h
      exact h
    exact hcopN.dvd_of_dvd_mul_left hD
  obtain ⟨t, ht⟩ := hdvdDM
  obtain ⟨s, hs⟩ := hdvdDN
  have hMNpos : 0 < M * N := Nat.mul_pos hM0 hN0
  have hst : s * t = 1 := by
    have h1 : (DN * s) * (DM * t) = DM * DN := by
      rw [← hs, ← ht]
      exact hnat.symm
    have h2 : DM * DN * (s * t) = DM * DN * 1 := by
      rw [mul_one]
      calc DM * DN * (s * t) = (DN * s) * (DM * t) := by ring
        _ = DM * DN := h1
    have hpos : 0 < DM * DN := by
      rw [hnat]
      exact hMNpos
    exact Nat.mul_left_cancel hpos h2
  have hs1 : s = 1 := by
    have h : s ∣ 1 := by
      rw [← hst]
      exact dvd_mul_right s t
    exact Nat.dvd_one.mp h
  have ht1 : t = 1 := by
    have h : t ∣ 1 := by
      rw [← hst]
      exact dvd_mul_left t s
    exact Nat.dvd_one.mp h
  have hDMN : DM = N := by
    have h : N = DM := by rw [ht, ht1, mul_one]
    exact h.symm
  have hDNM : DN = M := by
    have h : M = DN := by rw [hs, hs1, mul_one]
    exact h.symm
  refine ⟨M, N, hM2, hN2, hsqM, hsqN, ?_, ?_⟩
  · rw [← hDMdef]
    exact hDMN
  · rw [← hDNdef]
    exact hDNM
