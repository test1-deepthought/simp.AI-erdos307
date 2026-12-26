import Mathlib

-- cycle_two_sided_quotient_determinant: bundle both quotient floors with the determinant identity

-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')
-- simp.AI include end: pow_card_le_prod_aux

-- simp.AI include begin: cycle_deriv_cofactor_floor sha256=0c7b5f922a880f57b93114e946d65c2f1460bbab0c422da032d0e6071c0903c8
-- included: pow_card_le_prod_aux

-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem cycle_deriv_cofactor_floor (M r : ℕ) (hsq : Squarefree M) (hr : r ∈ M.primeFactors)
    (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) (hk : 3 ≤ M.primeFactors.card) :
    r ^ (M.primeFactors.card - 2) ≤ ∑ q ∈ (M / r).primeFactors, (M / r) / q := by
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrne : r ≠ 0 := hpr.ne_zero
  have hdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hgcd : M.gcd r = r := Nat.gcd_eq_right hdvd
  have hsq' : Squarefree (M / r) := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd) hsq
  have hpf : (M / r).primeFactors = M.primeFactors.erase r := by
    have h1 : (M / M.gcd r).primeFactors = M.primeFactors \ r.primeFactors :=
      Nat.primeFactors_div_gcd hsq hrne
    rw [hgcd] at h1
    rw [h1, hpr.primeFactors]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have hcard : (M / r).primeFactors.card = M.primeFactors.card - 1 := by
    rw [hpf, Finset.card_erase_of_mem hr]
  have hne : (M / r).primeFactors.Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  obtain ⟨q0, hq0⟩ := hne
  have hle : (M / r) / q0 ≤ ∑ q ∈ (M / r).primeFactors, (M / r) / q :=
    Finset.single_le_sum (f := fun q => (M / r) / q) (fun q _ => Nat.zero_le _) hq0
  have hq0dvd : q0 ∣ M / r := Nat.dvd_of_mem_primeFactors hq0
  have hsq'' : Squarefree ((M / r) / q0) :=
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hq0dvd) hsq'
  have hprime0 : Nat.Prime q0 := Nat.prime_of_mem_primeFactors hq0
  have hq0ne : q0 ≠ 0 := hprime0.ne_zero
  have hgcd0 : (M / r).gcd q0 = q0 := Nat.gcd_eq_right hq0dvd
  have hpf0 : ((M / r) / q0).primeFactors = (M / r).primeFactors.erase q0 := by
    have h1 : ((M / r) / (M / r).gcd q0).primeFactors
        = (M / r).primeFactors \ q0.primeFactors :=
      Nat.primeFactors_div_gcd hsq' hq0ne
    rw [hgcd0] at h1
    rw [h1, hprime0.primeFactors]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have hcard0 : ((M / r) / q0).primeFactors.card = M.primeFactors.card - 2 := by
    rw [hpf0, Finset.card_erase_of_mem hq0, hcard]
    omega
  have hR : ∀ p ∈ ((M / r) / q0).primeFactors, r ≤ p := by
    intro p hp
    rw [hpf0] at hp
    have hp1 : p ∈ (M / r).primeFactors := Finset.mem_of_mem_erase hp
    rw [hpf] at hp1
    exact hrmin p (Finset.mem_of_mem_erase hp1)
  have hprod : ((M / r) / q0).primeFactors.prod id = (M / r) / q0 :=
    Nat.prod_primeFactors_of_squarefree hsq''
  calc r ^ (M.primeFactors.card - 2)
      = r ^ ((M / r) / q0).primeFactors.card := by rw [hcard0]
    _ ≤ ∏ x ∈ ((M / r) / q0).primeFactors, x := pow_card_le_prod_aux _ r hR
    _ = (M / r) / q0 := hprod
    _ ≤ ∑ q ∈ (M / r).primeFactors, (M / r) / q := hle
-- simp.AI include end: cycle_deriv_cofactor_floor

-- simp.AI include begin: cycle_side_quotient_deriv sha256=4ea333ee3488df8b0b3b7c73ca60256f43eb1be2452cac6020376a5fab079100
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

theorem cycle_side_quotient_deriv (M N r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    N = M / r + r * (∑ q ∈ (M / r).primeFactors, (M / r) / q) ∧
      (N - M / r) = r * (∑ q ∈ (M / r).primeFactors, (M / r) / q) := by
  have h := twisted_factor_identity M r N hM hsq hr hMN
  exact ⟨h, by omega⟩
-- simp.AI include end: cycle_side_quotient_deriv

-- simp.AI include begin: cycle_quotient_floor_corrected sha256=d0711b8374458f897395b9a0379068e48a899f0ad312438803e8137ccc2adf9d
-- cycle_quotient_floor_corrected: quotient floor on t = D(M/r)

-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem cycle_quotient_floor_corrected (M N r k : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p)
    (hk : M.primeFactors.card = k) (hk3 : 3 ≤ k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    ∃ t : ℕ, N = M / r + r * t ∧ r ^ (k - 2) ≤ t := by
  refine ⟨∑ q ∈ (M / r).primeFactors, (M / r) / q, ?_, ?_⟩
  · exact (cycle_side_quotient_deriv M N r hM hsq hr hMN).1
  · have hcard3 : 3 ≤ M.primeFactors.card := by rw [hk]; exact hk3
    have hfloor := cycle_deriv_cofactor_floor M r hsq hr hrmin hcard3
    rw [hk] at hfloor
    exact hfloor
-- simp.AI include end: cycle_quotient_floor_corrected

-- simp.AI include begin: cycle_size_floor_least_prime_pow sha256=d3a49d7699cb9b6f9e7ef1375eb33dc9d003a8b92ba986632b4be7c60d11d79b
-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem cycle_size_floor_least_prime_pow (M N r k : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p)
    (hk : M.primeFactors.card = k) : r ^ k ≤ M := by
  have hprod : M.primeFactors.prod id = M := Nat.prod_primeFactors_of_squarefree hsqM
  have h := pow_card_le_prod_aux M.primeFactors r hrmin
  calc r ^ k = r ^ M.primeFactors.card := by rw [hk]
    _ ≤ ∏ x ∈ M.primeFactors, x := h
    _ = M := hprod
-- simp.AI include end: cycle_size_floor_least_prime_pow

-- simp.AI include begin: cycle_quotient_coupling_identity sha256=7b601ab0ee644ed4745a84ed4fbd10208a6e5c346a7e68f46934a61bcb902ade
theorem cycle_quotient_coupling_identity (M N r s u v : ℕ) (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) : (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by
  have hX : r * s * N = N + (s ^ 2 * v + s * r ^ 2 * u) := by
    calc r * s * N = s * (r * N) := by ring
      _ = s * (M + r ^ 2 * u) := by rw [h1]
      _ = s * M + s * (r ^ 2 * u) := by ring
      _ = (N + s ^ 2 * v) + s * (r ^ 2 * u) := by rw [h2]
      _ = N + (s ^ 2 * v + s * r ^ 2 * u) := by ring
  rw [Nat.sub_one_mul]
  omega
-- simp.AI include end: cycle_quotient_coupling_identity

theorem cycle_two_sided_quotient_determinant (M N r s k l : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ M.primeFactors)
    (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) (hk : M.primeFactors.card = k) (hk3 : 3 ≤ k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hs : s ∈ N.primeFactors)
    (hsmin : ∀ q ∈ N.primeFactors, s ≤ q) (hl : N.primeFactors.card = l) (hl3 : 3 ≤ l)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    ∃ u v : ℕ, N = M / r + r * u ∧ M = N / s + s * v ∧ r ^ (k - 2) ≤ u ∧ s ^ (l - 2) ≤ v ∧
      r ^ k ≤ M ∧ s ^ l ≤ N ∧ (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by
  obtain ⟨u, huh, hu⟩ :=
    cycle_quotient_floor_corrected M N r k hM hsqM hr hrmin hk hk3 hMN
  obtain ⟨v, hvh, hv⟩ :=
    cycle_quotient_floor_corrected N M s l hN hsqN hs hsmin hl hl3 hNM
  have hpowM : r ^ k ≤ M := cycle_size_floor_least_prime_pow M N r k hM hsqM hr hrmin hk
  have hpowN : s ^ l ≤ N := cycle_size_floor_least_prime_pow N M s l hN hsqN hs hsmin hl
  have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hsdvd : s ∣ N := Nat.dvd_of_mem_primeFactors hs
  have h1 : r * N = M + r ^ 2 * u := by
    rw [huh, Nat.mul_add, Nat.mul_div_cancel' hrdvd]
    ring
  have h2 : s * M = N + s ^ 2 * v := by
    rw [hvh, Nat.mul_add, Nat.mul_div_cancel' hsdvd]
    ring
  have hdet : (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u :=
    cycle_quotient_coupling_identity M N r s u v h1 h2
  exact ⟨u, v, huh, hvh, hu, hv, hpowM, hpowN, hdet⟩
