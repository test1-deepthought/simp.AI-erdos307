import Mathlib

-- simp.AI include begin: cycle_prod_factor_quotient_exists sha256=07dda49854f6c1268bfb15fa9a4a45a30dee67e16148c7fa07bffbdaf44abda4
-- simp.AI include begin: cycle_gives_prod_factor_dvd sha256=ba443aa6765ce525ab932f6e92587ec8ab627d088b95dbe21d53ccfd3954a261
-- simp.AI include begin: squarefree_prod_factor_dvd_sq sha256=06370c3e00c9126265c90b336c7285a4a303eb155a268c56d4b417e86968eee7
-- simp.AI include begin: squarefree_derivative_factor_dvd_sq sha256=2401607ba4168fe9bad23a303e71a7de98e47e4dc8acb185c972cd351c099f95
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

theorem squarefree_derivative_factor_dvd_sq (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hp : p ∈ M.primeFactors) : p ^ 2 ∣ p * (∑ r ∈ M.primeFactors, M / r) - M := by
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hpM : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
  let d := ∑ r ∈ (M / p).primeFactors, (M / p) / r
  have htw := twisted_factor_identity M p (∑ r ∈ M.primeFactors, M / r) hM hsq hp rfl
  refine ⟨d, ?_⟩
  rw [htw]
  have : p * (M / p + p * d) = p * (M / p) + p ^ 2 * d := by ring
  rw [this, hpM]
  omega
-- simp.AI include end: squarefree_derivative_factor_dvd_sq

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

theorem squarefree_prod_factor_dvd_sq (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : M ^ 2 ∣ ∏ p ∈ M.primeFactors, (p * (∑ r ∈ M.primeFactors, M / r) - M) := by
  have hdvd : ∀ p ∈ M.primeFactors, p ^ 2 ∣ p * (∑ r ∈ M.primeFactors, M / r) - M :=
    fun p hp => squarefree_derivative_factor_dvd_sq M p hM hsq hp
  have hprod : (∏ p ∈ M.primeFactors, p ^ 2) ∣ ∏ p ∈ M.primeFactors, (p * (∑ r ∈ M.primeFactors, M / r) - M) := by
    exact Finset.prod_dvd_prod_of_dvd (fun p => p ^ 2) (fun p => p * (∑ r ∈ M.primeFactors, M / r) - M) (fun p hp => hdvd p hp)
  have hMprod : M = ∏ p ∈ M.primeFactors, p := prod_primeFactors_squarefree M hsq
  have hM2 : M ^ 2 = ∏ p ∈ M.primeFactors, p ^ 2 := by
    have hM2a : M ^ 2 = (∏ p ∈ M.primeFactors, p) ^ 2 := congrArg (fun x : ℕ => x ^ 2) hMprod
    exact hM2a.trans (Finset.prod_pow (s := M.primeFactors) (f := fun p => p) (n := 2)).symm
  rw [hM2]
  exact hprod
-- simp.AI include end: squarefree_prod_factor_dvd_sq

theorem cycle_gives_prod_factor_dvd (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : M ^ 2 ∣ ∏ p ∈ M.primeFactors, (p * N - M) := by
  have h := squarefree_prod_factor_dvd_sq M hM hsqM
  simpa [hMN] using h
-- simp.AI include end: cycle_gives_prod_factor_dvd

theorem cycle_prod_factor_quotient_exists (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : ∃ Q : ℕ, ∏ p ∈ M.primeFactors, (p * N - M) = M ^ 2 * Q := by
  have h := cycle_gives_prod_factor_dvd M N hM hsqM hMN
  rcases h with ⟨Q, hQ⟩
  exact ⟨Q, hQ⟩
-- simp.AI include end: cycle_prod_factor_quotient_exists

-- simp.AI include begin: cycle_prod_factor_quotient_expansion sha256=74c09de29353d8696bdd90928e4fd3bb30416e5941bd532d2d6a138226a9fd16
-- simp.AI include begin: twisted_factor_identity sha256=b2c70532459ef3b22747722c55c9f820bbf77ec50c3380faccf1e6b2ea9bdda6
-- twisted_factor_identity

-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
theorem cycle_prod_factor_quotient_expansion (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : (∏ p ∈ M.primeFactors, (p * N - M)) = M ^ 2 * ∏ p ∈ M.primeFactors, (N / p - M / p / p) := by
  have hterm : ∀ p ∈ M.primeFactors, p * N - M = p ^ 2 * (N / p - M / p / p) := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have htw := twisted_factor_identity M p N hM hsqM hp hMN
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hMp : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    have hpos : 0 < p := hpP.pos
    set d := ∑ r ∈ (M / p).primeFactors, (M / p) / r
    have hN : N = M / p + p * d := htw
    have hNdiv : N / p = M / p / p + d := by
      rw [hN]
      have hsplit : M / p + p * d = M / p + d * p := by ring
      rw [hsplit, Nat.add_mul_div_right _ _ hpos]
    have hmul : p * N - M = p ^ 2 * d := by
      rw [hN]
      have hcalc : p * (M / p + p * d) - M = p ^ 2 * d := by
        rw [Nat.mul_add, hMp]
        rw [Nat.add_sub_cancel_left]
        ring
      simpa [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hcalc
    rw [hmul, hNdiv, Nat.add_sub_cancel_left]
  calc
    ∏ p ∈ M.primeFactors, (p * N - M)
        = ∏ p ∈ M.primeFactors, (p ^ 2 * (N / p - M / p / p)) := by
          exact Finset.prod_congr rfl (fun p hp => hterm p hp)
    _ = (∏ p ∈ M.primeFactors, p ^ 2) * ∏ p ∈ M.primeFactors, (N / p - M / p / p) := by
          rw [Finset.prod_mul_distrib]
    _ = M ^ 2 * ∏ p ∈ M.primeFactors, (N / p - M / p / p) := by
          have hprod : M = ∏ p ∈ M.primeFactors, p := prod_primeFactors_squarefree M hsqM
          have hsq : (∏ p ∈ M.primeFactors, p ^ 2) = (∏ p ∈ M.primeFactors, p) ^ 2 := by
            rw [Finset.prod_pow]
          rw [hsq, ← hprod]
-- simp.AI include end: cycle_prod_factor_quotient_expansion

theorem cycle_prod_quotient_identified_er16 (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : ∃ Q : ℕ, (∏ p ∈ M.primeFactors, (p * N - M)) = M ^ 2 * Q ∧ Q = ∏ p ∈ M.primeFactors, (N / p - M / p / p) := by
  rcases cycle_prod_factor_quotient_exists M N hM hsqM hMN with ⟨Q, hQ⟩
  have hexp := cycle_prod_factor_quotient_expansion M N hM hsqM hMN
  refine ⟨Q, hQ, ?_⟩
  have hmul : M ^ 2 * Q = M ^ 2 * (∏ p ∈ M.primeFactors, (N / p - M / p / p)) := by
    rw [← hQ, hexp]
  have hpos : 0 < M ^ 2 := by positivity
  exact Nat.mul_left_cancel hpos hmul
