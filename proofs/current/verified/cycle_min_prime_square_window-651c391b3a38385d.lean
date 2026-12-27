import Mathlib

-- cycle_min_prime_square_window: single-sided twisted-factor window

-- simp.AI include begin: twisted_factor_identity sha256=b2c70532459ef3b22747722c55c9f820bbf77ec50c3380faccf1e6b2ea9bdda6
-- twisted_factor_identity

-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem deriv_mul_coprime (a b : ℕ) (h : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hsa : Squarefree a) (hsb : Squarefree b) :
    (∑ p ∈ (a * b).primeFactors, (a * b) / p)
      = a * (∑ q ∈ b.primeFactors, b / q) + b * (∑ p ∈ a.primeFactors, a / p) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hdisj : Disjoint a.primeFactors b.primeFactors := h.disjoint_primeFactors
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  have h1 : ∑ q ∈ a.primeFactors, (a * b) / q
      = b * ∑ p ∈ a.primeFactors, a / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    have hstep : a * b / q = b * (a / q) := by
      rw [mul_comm a b, Nat.mul_div_assoc _ hqd]
    rw [hstep, mul_comm]
  have h2 : ∑ q ∈ b.primeFactors, (a * b) / q
      = a * ∑ q ∈ b.primeFactors, b / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ b := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.mul_div_assoc _ hqd]
  rw [hpf, Finset.sum_union hdisj, h1, h2]
  ring
-- simp.AI include end: deriv_mul_coprime

theorem twisted_factor_identity (M p N : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (hN : (∑ q ∈ M.primeFactors, M / q) = N) : N = M / p + p * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p / p = 1 := Nat.div_self hpP.pos
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hpM : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
  have hqpos : 0 < M / p := by
    have hMpos : 0 < M := by omega
    exact Nat.div_pos (Nat.le_of_dvd hMpos hpdvd) hpP.pos
  by_cases hq1 : M / p = 1
  · have hMp : M = p := by
      rw [← hpM, hq1, mul_one]
    have hpfM : M.primeFactors = {p} := by
      rw [hMp, hpP.primeFactors]
    have hsum : N = 1 := by
      rw [← hN, hpfM, hMp]
      simp [hpdiv]
    rw [hq1, hsum]
    simp
  · have hq2 : 2 ≤ M / p := by omega
    have hnotdvd : ¬ p ∣ M / p := by
      intro hdvd
      have hpp : p * p ∣ M := by
        refine ⟨(M / p) / p, ?_⟩
        calc
          M = p * (M / p) := hpM.symm
          _ = p * (p * ((M / p) / p)) := by rw [Nat.mul_div_cancel' hdvd]
          _ = p * p * ((M / p) / p) := by ring
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hpP hpp
    have hcop : Nat.Coprime p (M / p) := (hpP.coprime_iff_not_dvd).mpr hnotdvd
    have hqdvd : M / p ∣ M := by
      refine ⟨p, ?_⟩
      rw [mul_comm, hpM]
    have hsqq : Squarefree (M / p) := hsq.squarefree_of_dvd hqdvd
    have hsqp : Squarefree p := hpP.squarefree
    have hder := deriv_mul_coprime p (M / p) hcop hpP.two_le hq2 hsqp hsqq
    have hDp : (∑ r ∈ p.primeFactors, p / r) = 1 := by
      rw [hpP.primeFactors]
      simp [hpdiv]
    have hder' : (∑ r ∈ M.primeFactors, M / r) = p * (∑ r ∈ (M / p).primeFactors, (M / p) / r) + (M / p) := by
      have htmp := hder
      rw [hpM, hDp, mul_one] at htmp
      exact htmp
    rw [hN] at hder'
    omega
-- simp.AI include end: twisted_factor_identity

-- simp.AI include begin: cycle_side_card_ge_two sha256=699c252bcfedecbeceafe01bb5ae62f75e955216a7cf4d3776e0e437a9d1c60c
theorem cycle_side_card_ge_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    2 ≤ M.primeFactors.card := by
  by_contra hlt
  have hpos : 1 ≤ M.primeFactors.card := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hcard : M.primeFactors.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hprod : M = p := by
    have h := Nat.prod_primeFactors_of_squarefree hsqM
    rw [hp, Finset.prod_singleton] at h
    exact h.symm
  have hp' : Nat.Prime p := by
    have hmem : p ∈ M.primeFactors := by rw [hp]; simp
    exact Nat.prime_of_mem_primeFactors hmem
  have hsum : (∑ q ∈ M.primeFactors, M / q) = 1 := by
    rw [hp, Finset.sum_singleton, hprod]
    exact Nat.div_self hp'.pos
  omega
-- simp.AI include end: cycle_side_card_ge_two

theorem cycle_min_prime_square_window (N M q : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hsqN : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) : N + q ^ 2 ≤ q * M := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hcard : 2 ≤ N.primeFactors.card := cycle_side_card_ge_two N M hN hM hsqN hNM
  have htw := twisted_factor_identity N q M hN hsqN hq hNM
  have hprod : N = ∏ x ∈ N.primeFactors, x :=
    (Nat.prod_primeFactors_of_squarefree hsqN).symm
  have herase : q * ∏ x ∈ N.primeFactors.erase q, x = ∏ x ∈ N.primeFactors, x :=
    Finset.mul_prod_erase N.primeFactors (fun x => x) hq
  have hNq : N = q * ∏ x ∈ N.primeFactors.erase q, x := hprod.trans herase.symm
  have hNqEq : N / q = ∏ x ∈ N.primeFactors.erase q, x := by
    have hm2 : q * (N / q) = q * ∏ x ∈ N.primeFactors.erase q, x := by
      calc q * (N / q) = N := Nat.mul_div_cancel' hqN
        _ = q * ∏ x ∈ N.primeFactors.erase q, x := hNq
    exact Nat.eq_of_mul_eq_mul_left hqprime.pos hm2
  have hNq2 : 2 ≤ N / q := by
    have hne : (N.primeFactors.erase q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hq]
      omega
    obtain ⟨r, hr⟩ := hne
    have hrS : r ∈ N.primeFactors := Finset.mem_of_mem_erase hr
    have hr2 : 2 ≤ r := (Nat.prime_of_mem_primeFactors hrS).two_le
    have hsplit := Finset.mul_prod_erase (N.primeFactors.erase q) (fun x => x) hr
    have hone : 1 ≤ ∏ x ∈ (N.primeFactors.erase q).erase r, x := by
      apply Finset.one_le_prod
      intro i hi
      have hi' : i ∈ N.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hpi : Nat.Prime i := Nat.prime_of_mem_primeFactors hi'
      exact le_trans (by omega : 1 ≤ 2) hpi.two_le
    have hle : r ≤ ∏ x ∈ N.primeFactors.erase q, x := by
      rw [← hsplit]
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * ∏ x ∈ (N.primeFactors.erase q).erase r, x := Nat.mul_le_mul_left r hone
    rw [hNqEq]
    exact le_trans hr2 hle
  have hD1 : 1 ≤ ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : N / q ≠ 1)
    have hpS : p ∈ (N / q).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
    have hle := Finset.single_le_sum (f := fun r => (N / q) / r)
      (fun i _ => Nat.zero_le _) hpS
    have hpL : p ≤ N / q := Nat.le_of_dvd (by omega) hpd
    have hpos : 0 < (N / q) / p := Nat.div_pos hpL hp.pos
    omega
  have hstep : q * M = N + q * q * (∑ r ∈ (N / q).primeFactors, (N / q) / r) := by
    rw [htw, Nat.mul_add, Nat.mul_div_cancel' hqN]
    ring
  have hD1' : q * q ≤ q * q * (∑ r ∈ (N / q).primeFactors, (N / q) / r) := by
    calc q * q = q * q * 1 := (mul_one _).symm
      _ ≤ q * q * (∑ r ∈ (N / q).primeFactors, (N / q) / r) := Nat.mul_le_mul_left _ hD1
  have hq2 : q ^ 2 = q * q := by ring
  calc N + q ^ 2 = N + q * q := by rw [hq2]
    _ ≤ N + q * q * (∑ r ∈ (N / q).primeFactors, (N / q) / r) :=
        Nat.add_le_add_left hD1' N
    _ = q * M := hstep.symm
