-- pad before includes

-- simp.AI include begin: cycle_qr_lift_window_selfcontained sha256=10c9afb862f2002cc482d0ded458cc539c039a4e0626899a1f66d24566cf27f2
-- pad before includes

-- simp.AI include begin: cycle_prod_dvd_side_and_quotient_identity sha256=90bca5d75fae4d2acbd0b765e39b8496d02210e37dfc599f7e060a76a2c55a53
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

theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem cycle_prod_dvd_side_and_quotient_identity (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    M ∣ ∏ p ∈ M.primeFactors, (p * N - M) ∧
      (∏ p ∈ M.primeFactors, (p * N - M))
        = M ^ 2 * ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
  have hterm : ∀ p ∈ M.primeFactors,
      p * N - M = p ^ 2 * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
    intro p hp
    have h1 := twisted_factor_identity M p N hM hsqM hp hMN
    have h2 : p * (M / p) = M := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    have h3 : p * N = M + p ^ 2 * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
      rw [h1, mul_add, h2]
      ring
    rw [h3, Nat.add_sub_cancel_left]
  have hprod : ∏ p ∈ M.primeFactors, (p * N - M)
      = M ^ 2 * ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
    rw [Finset.prod_congr rfl hterm]
    rw [Finset.prod_mul_distrib]
    have hp2 : ∏ p ∈ M.primeFactors, p ^ 2 = M ^ 2 := by
      rw [Finset.prod_pow]
      rw [← prod_primeFactors_squarefree M hsqM]
    rw [hp2]
  refine ⟨?_, hprod⟩
  rw [hprod]
  exact ⟨M * ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r), by ring⟩
-- simp.AI include end: cycle_prod_dvd_side_and_quotient_identity

theorem cycle_qr_lift_window_selfcontained (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    ∃ Q : ℕ, Q = ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r) ∧
      (∏ p ∈ M.primeFactors, (p * N - M)) = M ^ 2 * Q ∧
      1 ≤ Q ∧ Q * M ≤ N ^ M.primeFactors.card := by
  obtain ⟨hdiv, hprod⟩ :=
    cycle_prod_dvd_side_and_quotient_identity M N hM hN hsqM hsqN hMN hNM
  set Q := ∏ p ∈ M.primeFactors, (∑ r ∈ (M / p).primeFactors, (M / p) / r) with hQdef
  refine ⟨Q, rfl, hprod, ?_, ?_⟩
  · by_contra hcon
    have hQ0 : Q = 0 := by omega
    have hzero := hprod
    rw [hQ0, mul_zero] at hzero
    obtain ⟨p, hp, hpzero⟩ := Finset.prod_eq_zero_iff.mp hzero
    have htw := twisted_factor_identity M p N hM hsqM hp hMN
    have hmult : p * (M / p) = M := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    have hfac : p * N - M = p ^ 2 * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
      have h3 : p * N = M + p ^ 2 * (∑ r ∈ (M / p).primeFactors, (M / p) / r) := by
        rw [htw, mul_add, hmult]
        ring
      rw [h3, Nat.add_sub_cancel_left]
    rw [hfac] at hpzero
    have hp2 : p ^ 2 ≠ 0 := by
      have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      exact pow_ne_zero 2 hpP.ne_zero
    have hD0 : (∑ r ∈ (M / p).primeFactors, (M / p) / r) = 0 := by
      rcases Nat.mul_eq_zero.mp hpzero with h | h
      · exact absurd h hp2
      · exact h
    have hNq : N = M / p := by
      rw [htw, hD0, mul_zero, add_zero]
    have hMp : M = p * N := by
      rw [hNq, hmult]
    have hdvd : N ∣ M := ⟨p, by rw [hMp, mul_comm]⟩
    have hdvd1 : N ∣ 1 := by
      have h := Nat.dvd_gcd hdvd (dvd_refl N)
      rw [hcop] at h
      exact h
    have hle1 : N ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd1
    omega
  · have hle : ∏ p ∈ M.primeFactors, (p * N - M) ≤ ∏ p ∈ M.primeFactors, (p * N) := by
      gcongr with p hp
      exact Nat.sub_le _ _
    have hrhs : ∏ p ∈ M.primeFactors, (p * N) = M * N ^ M.primeFactors.card := by
      rw [Finset.prod_mul_distrib]
      have h1 : ∏ p ∈ M.primeFactors, p = M := (prod_primeFactors_squarefree M hsqM).symm
      rw [h1, Finset.prod_const]
    rw [hrhs, hprod] at hle
    have hMpos : 0 < M := by omega
    have hstep : M * (M * Q) ≤ M * N ^ M.primeFactors.card := by
      calc
        M * (M * Q) = M ^ 2 * Q := by ring
        _ ≤ M * N ^ M.primeFactors.card := hle
    have hcancel := Nat.le_of_mul_le_mul_left hstep hMpos
    calc
      Q * M = M * Q := by ring
      _ ≤ N ^ M.primeFactors.card := hcancel
-- simp.AI include end: cycle_qr_lift_window_selfcontained

theorem cycle_qr_window_side_size (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    M ≤ N ^ M.primeFactors.card ∧ N ≤ M ^ N.primeFactors.card := by
  obtain ⟨Q, -, -, hQ1, hwin⟩ :=
    cycle_qr_lift_window_selfcontained M N hM hN hcop hsqM hsqN hMN hNM
  obtain ⟨R, -, -, hR1, hwinN⟩ :=
    cycle_qr_lift_window_selfcontained N M hN hM hcop.symm hsqN hsqM hNM hMN
  constructor
  · calc M = 1 * M := (one_mul M).symm
      _ ≤ Q * M := Nat.mul_le_mul_right M hQ1
      _ ≤ N ^ M.primeFactors.card := hwin
  · calc N = 1 * N := (one_mul N).symm
      _ ≤ R * N := Nat.mul_le_mul_right N hR1
      _ ≤ M ^ N.primeFactors.card := hwinN
