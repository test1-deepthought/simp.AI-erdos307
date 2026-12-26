import Mathlib

-- MARKER8

-- simp.AI include begin: cycle_qr_deriv_product sha256=361a722497704f7a5116c3db3aa315e76bccff0014802d7f008ff57472fa832d
-- MARKER6

-- simp.AI include begin: cycle_qr_quotient_bound2 sha256=cba681a42d0f46f0777259dcd23e29a3e014e2c269047d98c08bda4fc0400163
-- MARKER5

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

-- simp.AI include begin: cycle_qr_square_window sha256=aab7751ea6fc9abde9d154c04adea4a222b7334b2917ec20404383dde8ca4e0c
-- MARKER2

-- simp.AI include begin: twisted_factor_identity sha256=b2c70532459ef3b22747722c55c9f820bbf77ec50c3380faccf1e6b2ea9bdda6
-- twisted_factor_identity

-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
theorem deriv_pos (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    0 < ∑ p ∈ M.primeFactors, M / p := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  refine Finset.sum_pos (fun q hq => ?_) ⟨p, hmem⟩
  obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqprime.pos
-- simp.AI include end: deriv_pos

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem cycle_qr_square_window (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ^ 2 ≤ ∏ p ∈ M.primeFactors, (p * N - M) ∧ N ^ 2 ≤ ∏ q ∈ N.primeFactors, (q * M - N) := by
  have main : ∀ (A B : ℕ), 2 ≤ A → 2 ≤ B → Squarefree A →
      (∑ p ∈ A.primeFactors, A / p) = B → A ^ 2 ≤ ∏ p ∈ A.primeFactors, (p * B - A) := by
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
    rw [← hsqprod]
    exact hprod
  exact ⟨main M N hM hN hsqM hMN, main N M hN hM hsqN hNM⟩
-- simp.AI include end: cycle_qr_square_window

theorem cycle_qr_quotient_bound2 (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : ∃ Q : ℕ, ∏ p ∈ M.primeFactors, (p * N - M) = M ^ 2 * Q ∧ 1 ≤ Q ∧ Q * M ≤ N ^ M.primeFactors.card := by
  obtain ⟨Q, hQ⟩ := cycle_prod_factor_quotient_exists M N hM hsqM hMN
  have hwin : M ^ 2 ≤ ∏ p ∈ M.primeFactors, (p * N - M) :=
    (cycle_qr_square_window M N hM hN hcop hsqM hsqN hMN hNM).1
  have hMpos : 0 < M := by omega
  have hM2pos : 0 < M ^ 2 := by positivity
  have hQ1 : 1 ≤ Q := by
    have h : M ^ 2 * 1 ≤ M ^ 2 * Q := by
      rw [← hQ]
      simpa using hwin
    exact Nat.le_of_mul_le_mul_left h hM2pos
  have hprod_le : ∏ p ∈ M.primeFactors, (p * N - M) ≤ ∏ p ∈ M.primeFactors, (p * N) :=
    Finset.prod_le_prod (fun p _ => Nat.sub_le (p * N) M)
  have hprod_eq : ∏ p ∈ M.primeFactors, (p * N) = M * N ^ M.primeFactors.card := by
    rw [Finset.prod_mul_distrib]
    have hp : (∏ p ∈ M.primeFactors, p) = M := (prod_primeFactors_squarefree M hsqM).symm
    rw [hp, Finset.prod_const]
  have hup : M ^ 2 * Q ≤ M * N ^ M.primeFactors.card := by
    rw [← hQ]
    exact le_trans hprod_le (le_of_eq hprod_eq)
  have hup2 : M * (M * Q) ≤ M * N ^ M.primeFactors.card := by
    calc M * (M * Q) = M ^ 2 * Q := by ring
      _ ≤ M * N ^ M.primeFactors.card := hup
  have hup3 : M * Q ≤ N ^ M.primeFactors.card := Nat.le_of_mul_le_mul_left hup2 hMpos
  exact ⟨Q, hQ, hQ1, by rw [mul_comm]; exact hup3⟩
-- simp.AI include end: cycle_qr_quotient_bound2

-- simp.AI include begin: twisted_factor_identity sha256=b2c70532459ef3b22747722c55c9f820bbf77ec50c3380faccf1e6b2ea9bdda6
-- twisted_factor_identity

-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
-- simp.AI include end: twisted_factor_identity

theorem cycle_qr_deriv_product (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : ∃ Q : ℕ, Q = ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r) ∧ ∏ p ∈ M.primeFactors, (p * N - M) = M ^ 2 * Q ∧ 1 ≤ Q ∧ Q * M ≤ N ^ M.primeFactors.card := by
  obtain ⟨Q0, hQ0, hQ0ge, hQ0up⟩ := cycle_qr_quotient_bound2 M N hM hN hcop hsqM hsqN hMN hNM
  have hterm : ∀ p ∈ M.primeFactors, p * N - M = p ^ 2 * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
    intro p hp
    have htw := twisted_factor_identity M p N hM hsqM hp hMN
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpM : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    have h3 : p * N = M + p ^ 2 * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
      rw [htw, Nat.mul_add, hpM]
      have h2 : p * (p * (∑ r ∈ (M / p).primeFactors, (M / p) / r)) = p ^ 2 * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by ring
      rw [h2]
    omega
  let Q : ℕ := ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r)
  have hprodQ : ∏ p ∈ M.primeFactors, (p * N - M) = M ^ 2 * Q := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    have hsq : (∏ p ∈ M.primeFactors, p ^ 2) = M ^ 2 := by
      rw [Finset.prod_pow]
      have hp : (∏ p ∈ M.primeFactors, p) = M := (prod_primeFactors_squarefree M hsqM).symm
      rw [hp]
    rw [hsq]
  have hM2pos : 0 < M ^ 2 := by positivity
  have hQeq : Q = Q0 := by
    apply Nat.eq_of_mul_eq_mul_left hM2pos
    rw [← hprodQ, hQ0]
  have hQge : 1 ≤ Q := by rw [hQeq]; exact hQ0ge
  have hQup : Q * M ≤ N ^ M.primeFactors.card := by rw [hQeq]; exact hQ0up
  exact ⟨Q, rfl, hprodQ, hQge, hQup⟩
-- simp.AI include end: cycle_qr_deriv_product

theorem cycle_qr_quotient_pair_window (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : ∃ Q R : ℕ, Q = ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r) ∧ R = ∏ q ∈ N.primeFactors, (∑ s ∈ (N / q).primeFactors, (N / q) / s) ∧ 1 ≤ Q ∧ 1 ≤ R ∧ Q * M ≤ N ^ M.primeFactors.card ∧ R * N ≤ M ^ N.primeFactors.card := by
  obtain ⟨Q, hQ, -, hQge, hQup⟩ := cycle_qr_deriv_product M N hM hN hcop hsqM hsqN hMN hNM
  obtain ⟨R, hR, -, hRge, hRup⟩ := cycle_qr_deriv_product N M hN hM hcop.symm hsqN hsqM hNM hMN
  exact ⟨Q, R, hQ, hR, hQge, hRge, hQup, hRup⟩
