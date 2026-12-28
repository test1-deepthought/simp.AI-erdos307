import Mathlib

theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩

theorem squarefree_even_mod_four : ∀ n : ℕ, Squarefree n → Even n → n % 4 = 2 := by
  intro n hsq hev
  obtain ⟨m, hm⟩ := hev
  rw [hm] at hsq ⊢
  have h2 : ¬ (2 * 2 ∣ m + m) :=
    (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 (by norm_num)
  have hm2 : ¬ (2 ∣ m) := by
    intro h
    apply h2
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, by ring⟩
  omega

theorem two_element_side_odd_shape (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2) (hodd : ∀ q ∈ N.primeFactors, q ≠ 2) :
    M % 4 = 2 ∧ ∃ s : ℕ, M ^ 2 = 4 * N + s ^ 2 ∧ s % 4 = 0 := by
  obtain ⟨q1, q2, hq1, hq2, hne, hN, hM⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcard
  have hdvd1 : q1 ∣ N := by rw [hN]; exact dvd_mul_right q1 q2
  have hdvd2 : q2 ∣ N := by rw [hN]; exact dvd_mul_left q2 q1
  have hNpos : N ≠ 0 := by rw [hN]; exact Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  have hmem1 : q1 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq1, hdvd1, hNpos⟩
  have hmem2 : q2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq2, hdvd2, hNpos⟩
  have hq1ne2 : q1 ≠ 2 := hodd q1 hmem1
  have hq2ne2 : q2 ≠ 2 := hodd q2 hmem2
  have ho1 : Odd q1 := Nat.odd_iff.mpr ((hq1.eq_two_or_odd).resolve_left hq1ne2)
  have ho2 : Odd q2 := Nat.odd_iff.mpr ((hq2.eq_two_or_odd).resolve_left hq2ne2)
  have hevM : Even M := by rw [hM]; exact Odd.add_odd ho1 ho2
  have hM4 : M % 4 = 2 := squarefree_even_mod_four M hsqM hevM
  have hq1odd : q1 % 2 = 1 := by
    obtain ⟨k, hk⟩ := ho1; omega
  have hq2odd : q2 % 2 = 1 := by
    obtain ⟨k, hk⟩ := ho2; omega
  have hmod : q1 % 4 = q2 % 4 := by omega
  refine ⟨hM4, ?_⟩
  by_cases hle : q1 ≤ q2
  · refine ⟨q2 - q1, ?_, ?_⟩
    · rw [hN, hM]
      have hsub : q2 - q1 + q1 = q2 := Nat.sub_add_cancel hle
      nlinarith
    · omega
  · refine ⟨q1 - q2, ?_, ?_⟩
    · rw [hN, hM]
      have hsub : q1 - q2 + q2 = q1 := Nat.sub_add_cancel (by omega)
      nlinarith
    · omega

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

theorem deriv_two_mul (a : ℕ) (ha : 2 ≤ a) (hodd : Odd a) (hsa : Squarefree a) :
    (∑ q ∈ (2 * a).primeFactors, (2 * a) / q) = a + 2 * (∑ q ∈ a.primeFactors, a / q) := by
  have hcop : Nat.Coprime 2 a := Nat.coprime_two_left.mpr hodd
  have hsq2 : Squarefree 2 := Nat.squarefree_two
  have h2 : (2 : ℕ).primeFactors = {2} := by
    simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) Nat.prime_two
  have h := deriv_mul_coprime 2 a hcop (le_refl 2) ha hsq2 hsa
  rw [h, h2]
  simp
  ring

theorem odd_two_element_side_deriv_form (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2)
    (hodd : ∀ q ∈ N.primeFactors, q ≠ 2) :
    ∃ q1 q2 m : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ Odd q1 ∧ Odd q2 ∧
      N = q1 * q2 ∧ M = q1 + q2 ∧ M = 2 * m ∧ Odd m ∧ Squarefree m ∧
      q1 * q2 = m + 2 * (∑ p ∈ m.primeFactors, m / p) := by
  obtain ⟨q1, q2, hq1, hq2, hne, hNfac, hMfac⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcard
  have hq1mem : q1 ∈ N.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hq1, ⟨q2, hNfac⟩, by omega⟩
  have hq2mem : q2 ∈ N.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hq2, ⟨q1, by rw [hNfac, mul_comm]⟩, by omega⟩
  have hq1ne2 : q1 ≠ 2 := hodd q1 hq1mem
  have hq2ne2 : q2 ≠ 2 := hodd q2 hq2mem
  have hodd1 : Odd q1 := Nat.odd_iff.mpr ((hq1.eq_two_or_odd).resolve_left hq1ne2)
  have hodd2 : Odd q2 := Nat.odd_iff.mpr ((hq2.eq_two_or_odd).resolve_left hq2ne2)
  have hMmod : M % 4 = 2 :=
    (two_element_side_odd_shape M N hM hN hsqM hsqN hNM hcard hodd).1
  have hev : Even M := by
    rw [hMfac]
    exact hodd1.add_odd hodd2
  obtain ⟨r, hr⟩ := hev
  have hrmul : M = 2 * r := by omega
  have hoddm : Odd r := by
    rw [Nat.odd_iff]
    omega
  have hq1ge : 3 ≤ q1 := by have := hq1.two_le; omega
  have hq2ge : 3 ≤ q2 := by have := hq2.two_le; omega
  have hm2 : 2 ≤ r := by omega
  have hrdvd : r ∣ M := ⟨2, by rw [hrmul, mul_comm]⟩
  have hsqr : Squarefree r := Squarefree.squarefree_of_dvd hrdvd hsqM
  have hderivM : (∑ p ∈ (2 * r).primeFactors, (2 * r) / p) = N := by
    rw [← hrmul]
    exact hMN
  have hdm := deriv_two_mul r hm2 hoddm hsqr
  have hqr : q1 * q2 = r + 2 * (∑ p ∈ r.primeFactors, r / p) := by
    rw [← hNfac]
    rw [← hderivM, hdm]
  exact ⟨q1, q2, r, hq1, hq2, hne, hodd1, hodd2, hNfac, hMfac, hrmul, hoddm, hsqr, hqr⟩
