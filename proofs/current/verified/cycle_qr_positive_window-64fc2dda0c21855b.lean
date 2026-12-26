import Mathlib

-- MARKER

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

-- simp.AI include begin: deriv_pos sha256=9f3f28328cadf5a0ec239842ef01b0fd0ae8af7407d9f23de1063ea18a69b22c
theorem deriv_pos (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    0 < ∑ p ∈ M.primeFactors, M / p := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  refine Finset.sum_pos (fun q hq => ?_) ⟨p, hmem⟩
  obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqprime.pos
-- simp.AI include end: deriv_pos

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

theorem cycle_qr_positive_window (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ≤ ∏ p ∈ M.primeFactors, (p * N - M) ∧ N ≤ ∏ q ∈ N.primeFactors, (q * M - N) := by
  have main : ∀ (A B : ℕ), 2 ≤ A → 2 ≤ B → Squarefree A →
      (∑ p ∈ A.primeFactors, A / p) = B → A ≤ ∏ p ∈ A.primeFactors, (p * B - A) := by
    intro A B hA hB hsq hAB
    have hstep : ∀ p ∈ A.primeFactors, p ^ 2 ≤ p * B - A := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ A := Nat.dvd_of_mem_primeFactors hp
      have hpA : p * (A / p) = A := Nat.mul_div_cancel' hpdvd
      have hktwo : 2 ≤ A / p := by
        by_contra hcon
        push_neg at hcon
        have hpos : 0 < A / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hpp.pos
        have heq : A / p = 1 := by omega
        have hAeq : A = p := by rw [← hpA, heq, mul_one]
        have hpf : A.primeFactors = {p} := by rw [hAeq, hpp.primeFactors]
        have hsum : (∑ q ∈ A.primeFactors, A / q) = 1 := by
          rw [hpf, Finset.sum_singleton, hAeq, Nat.div_self hpp.pos]
        omega
      have hsqk : Squarefree (A / p) := by
        have hd : A / p ∣ A := ⟨p, by rw [mul_comm, hpA]⟩
        exact hsq.squarefree_of_dvd hd
      have hDpos : 0 < ∑ r ∈ (A / p).primeFactors, (A / p) / r := deriv_pos (A / p) hktwo hsqk
      have htw := twisted_factor_identity A p B hA hsq hp hAB
      have hcalc : p * B = A + p ^ 2 * (∑ r ∈ (A / p).primeFactors, (A / p) / r) := by
        rw [htw]
        calc p * (A / p + p * (∑ r ∈ (A / p).primeFactors, (A / p) / r))
            = p * (A / p) + p * (p * (∑ r ∈ (A / p).primeFactors, (A / p) / r)) := by ring
          _ = A + p ^ 2 * (∑ r ∈ (A / p).primeFactors, (A / p) / r) := by
              rw [hpA]; ring
      have hge : p ^ 2 ≤ p ^ 2 * (∑ r ∈ (A / p).primeFactors, (A / p) / r) := by
        have h1 : (1 : ℕ) ≤ ∑ r ∈ (A / p).primeFactors, (A / p) / r := hDpos
        nlinarith
      omega
    have hprod : ∏ p ∈ A.primeFactors, p ^ 2 ≤ ∏ p ∈ A.primeFactors, (p * B - A) :=
      Finset.prod_le_prod hstep
    have hsqprod : ∏ p ∈ A.primeFactors, p ^ 2 = A ^ 2 := by
      rw [Finset.prod_pow]
      rw [← prod_primeFactors_squarefree A hsq]
    have h1 : A ^ 2 ≤ ∏ p ∈ A.primeFactors, (p * B - A) := by
      rw [← hsqprod]
      exact hprod
    have h2 : A ≤ A ^ 2 := by
      have hm := Nat.mul_le_mul_left A (show 1 ≤ A by omega)
      nlinarith
    omega
  exact ⟨main M N hM hN hsqM hMN, main N M hN hM hsqN hNM⟩
