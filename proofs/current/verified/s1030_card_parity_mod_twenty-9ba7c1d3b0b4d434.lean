import Mathlib

-- card parity to mod-20 corollary for the (10,23) corridor companion s
private lemma s1030_card_parity_setup : True := trivial

-- simp.AI include begin: s1030_mod_twenty_of_deriv_parity sha256=d0593d3b88e8cdd4d86d87ed2aaf5681edf6c9c4d81de8817f58257cb9beb8b4
-- mod-20 residue corollary of the corridor derivative parity
private lemma s1030_mod20_setup : True := trivial

-- simp.AI include begin: s1030_deriv_odd_iff_mod_four sha256=87ecb7393e1747a5de543f2b6b685ccd269c9cf23bab5e10cfa149c03bdcaedc
private lemma s1030_m4_parity_aux (c1 c3 : ℕ) (hc1 : c1 % 2 = 1) :
    ((c1 + c3) % 2 = 1) ↔ ((1 + 2 * c3) % 4 = 1) := by
  constructor <;> intro h <;> omega

-- simp.AI include begin: s1030_ones_mod_four_odd sha256=be0bed76b1e0842bed683af91795e0206a7b56758456aa07f89405a66c5b56da
private lemma prod_mod_four_odd (P : Finset ℕ) (hodd : ∀ a ∈ P, a % 2 = 1) :
    (∏ a ∈ P, a) % 4 = (1 + 2 * (P.filter (fun a => a % 4 = 3)).card) % 4 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have hP : ∀ x ∈ P, x % 2 = 1 := fun x hx => hodd x (Finset.mem_insert_of_mem hx)
    have ih' := ih hP
    have ha2 : a % 2 = 1 := hodd a (Finset.mem_insert_self a P)
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rw [Finset.prod_insert ha, Finset.filter_insert]
    rcases ha4 with h1 | h3
    · have hf : ¬ (a % 4 = 3) := by omega
      rw [if_neg hf, Nat.mul_mod, h1, ih']
      omega
    · rw [if_pos h3]
      have hnotmem : a ∉ P.filter (fun a => a % 4 = 3) := by
        simp [Finset.mem_filter, ha]
      rw [Finset.card_insert_of_notMem hnotmem, Nat.mul_mod, h3, ih']
      omega

-- simp.AI include begin: s1030_deriv_mod_two sha256=8c58a2427993dd389d1c69e6d44386ab986fd045575f598abf9f30f62e9b3960
theorem s1030_deriv_mod_two (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p) :
    (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 := by
  have hsne : s ≠ 0 := hsq.ne_zero
  have hnodvd2 : ¬ (2 ∣ s) := by
    intro hd
    have hmem : (2 : ℕ) ∈ s.primeFactors := Nat.prime_two.mem_primeFactors hd hsne
    have h7 := hpr 2 hmem
    norm_num at h7
  have hterm : ∀ p ∈ s.primeFactors, (s / p) % 2 = 1 := by
    intro p hp
    have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hppos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hsp : s = p * (s / p) := (Nat.mul_div_cancel' hpdvd).symm
    by_contra hcon
    have hmod0 : (s / p) % 2 = 0 := by omega
    have h2dvd : 2 ∣ s / p := Nat.dvd_iff_mod_eq_zero.mpr hmod0
    have h2s : 2 ∣ s := by
      rw [hsp, mul_comm]
      exact dvd_mul_of_dvd_left h2dvd p
    exact hnodvd2 h2s
  have hstep : ∀ p ∈ s.primeFactors, s / p = 2 * ((s / p) / 2) + 1 := by
    intro p hp
    have h := hterm p hp
    omega
  calc (∑ p ∈ s.primeFactors, s / p) % 2
      = (∑ p ∈ s.primeFactors, (2 * ((s / p) / 2) + 1)) % 2 := by
          rw [Finset.sum_congr rfl hstep]
    _ = (2 * (∑ p ∈ s.primeFactors, ((s / p) / 2)) + s.primeFactors.card) % 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            smul_eq_mul, mul_one]
    _ = s.primeFactors.card % 2 := by omega
-- simp.AI include end: s1030_deriv_mod_two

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

-- simp.AI include begin: primeFactors_odd_mod_two sha256=9f3ddb31272558be205ff738161174421e0ef82cd5bee6049bbd818506debf58
theorem primeFactors_odd_mod_two (N q : ℕ) (hN : Odd N) (hq : q ∈ N.primeFactors) :
    q % 2 = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hqne : q ≠ 2 := by
    intro h2
    rw [h2] at hqdvd
    exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hqdvd)
  exact Nat.odd_iff.mp (hqp.odd_of_ne_two hqne)
-- simp.AI include end: primeFactors_odd_mod_two

private lemma ten_mul_add_nine_mod_four (d : ℕ) : (10 * d + 9) % 4 = (2 * d + 1) % 4 := by omega
private lemma twenty_three_mod_four (s : ℕ) : (23 * s) % 4 = (3 * s) % 4 := by omega
private lemma two_mul_odd_mod_four (x y : ℕ) (h : x % 2 = y % 2) :
    (2 * x + 1) % 4 = (2 * y + 1) % 4 := by omega

private lemma odd_mod_four_cases (p : ℕ) (h : p % 2 = 1) : p % 4 = 1 ∨ p % 4 = 3 := by omega

private lemma parity_of_key (n1 n3 : ℕ)
    (key : (2 * (n1 + n3) + 1) % 4 = (3 * ((1 + 2 * n3) % 4)) % 4) :
    n1 % 2 = 1 := by
  have hn3s : n3 % 2 = 0 ∨ n3 % 2 = 1 := by omega
  rcases hn3s with h3 | h3
  · have hr : (1 + 2 * n3) % 4 = 1 := by omega
    have hval : (3 * ((1 + 2 * n3) % 4)) % 4 = 3 := by rw [hr]
    rw [hval] at key
    omega
  · have hr : (1 + 2 * n3) % 4 = 3 := by omega
    have hval : (3 * ((1 + 2 * n3) % 4)) % 4 = 1 := by rw [hr]
    rw [hval] at key
    omega

theorem s1030_ones_mod_four_odd (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    Odd ((s.primeFactors.filter (fun p => p % 4 = 1)).card) := by
  classical
  have hodd : ∀ p ∈ s.primeFactors, p % 2 = 1 := by
    intro p hp
    have hp7 : 7 ≤ p := hpr p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rcases hpp.eq_two_or_odd with h2 | h
    · omega
    · exact h
  have hderiv2 : (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 :=
    s1030_deriv_mod_two s hsq hpr
  have hprod : s = ∏ p ∈ s.primeFactors, p := prod_primeFactors_squarefree s hsq
  have hmod4prod : s % 4 = (1 + 2 * (s.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 := by
    conv_lhs => rw [hprod]
    exact prod_mod_four_odd s.primeFactors hodd
  have hcard : s.primeFactors.card =
      (s.primeFactors.filter (fun p => p % 4 = 1)).card
      + (s.primeFactors.filter (fun p => p % 4 = 3)).card := by
    have hunion : s.primeFactors =
        s.primeFactors.filter (fun p => p % 4 = 1)
        ∪ s.primeFactors.filter (fun p => p % 4 = 3) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have h2 := hodd p hp
        rcases odd_mod_four_cases p h2 with h1 | h3
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h3⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint (s.primeFactors.filter (fun p => p % 4 = 1))
        (s.primeFactors.filter (fun p => p % 4 = 3)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h3
      omega
    have hh := Finset.card_union_of_disjoint hdisj
    rw [← hunion] at hh
    exact hh
  have hcong : (2 * s.primeFactors.card + 1) % 4 = (3 * s) % 4 := by
    have e1 : (10 * (∑ p ∈ s.primeFactors, s / p) + 9) % 4
        = (2 * (∑ p ∈ s.primeFactors, s / p) + 1) % 4 := ten_mul_add_nine_mod_four _
    have e2 : (23 * s) % 4 = (3 * s) % 4 := twenty_three_mod_four s
    have e3 : (2 * (∑ p ∈ s.primeFactors, s / p) + 1) % 4
        = (2 * s.primeFactors.card + 1) % 4 := two_mul_odd_mod_four _ _ hderiv2
    have h1 : (10 * (∑ p ∈ s.primeFactors, s / p) + 9) % 4 = (23 * s) % 4 := by rw [hB]
    calc (2 * s.primeFactors.card + 1) % 4
        = (2 * (∑ p ∈ s.primeFactors, s / p) + 1) % 4 := by rw [e3]
      _ = (10 * (∑ p ∈ s.primeFactors, s / p) + 9) % 4 := by rw [e1]
      _ = (23 * s) % 4 := h1
      _ = (3 * s) % 4 := e2
  have key : (2 * ((s.primeFactors.filter (fun p => p % 4 = 1)).card
        + (s.primeFactors.filter (fun p => p % 4 = 3)).card) + 1) % 4
      = (3 * ((1 + 2 * (s.primeFactors.filter (fun p => p % 4 = 3)).card) % 4)) % 4 := by
    have hc := hcong
    rw [hcard] at hc
    rw [Nat.mul_mod] at hc
    rw [show (3 : ℕ) % 4 = 3 from by norm_num] at hc
    rw [hmod4prod] at hc
    exact hc
  exact Nat.odd_iff.mpr (parity_of_key _ _ key)
-- simp.AI include end: s1030_ones_mod_four_odd
theorem s1030_deriv_odd_iff_mod_four (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    (∑ p ∈ s.primeFactors, s / p) % 2 = 1 ↔ s % 4 = 1 := by
  classical
  have hodd : ∀ p ∈ s.primeFactors, p % 2 = 1 := by
    intro p hp
    have hp7 : 7 ≤ p := hpr p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rcases hpp.eq_two_or_odd with h2 | h
    · omega
    · exact h
  have hderiv2 : (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 :=
    s1030_deriv_mod_two s hsq hpr
  have hones : Odd ((s.primeFactors.filter (fun p => p % 4 = 1)).card) :=
    s1030_ones_mod_four_odd s hsq hpr hB
  have hprod : s = ∏ p ∈ s.primeFactors, p := prod_primeFactors_squarefree s hsq
  have hmod4prod : s % 4 = (1 + 2 * (s.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 := by
    conv_lhs => rw [hprod]
    exact prod_mod_four_odd s.primeFactors hodd
  have hcard : s.primeFactors.card =
      (s.primeFactors.filter (fun p => p % 4 = 1)).card
      + (s.primeFactors.filter (fun p => p % 4 = 3)).card := by
    have hunion : (s.primeFactors.filter (fun p => p % 4 = 1)).card
        + (s.primeFactors.filter (fun p => p % 4 = 3)).card
        = (s.primeFactors.filter (fun p => p % 4 = 1) ∪ s.primeFactors.filter (fun p => p % 4 = 3)).card := by
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]
      intro p _ h1 h3
      omega
    have heq : s.primeFactors.filter (fun p => p % 4 = 1) ∪ s.primeFactors.filter (fun p => p % 4 = 3)
        = s.primeFactors := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have h2 := hodd p hp
        rcases odd_mod_four_cases p h2 with h1 | h3
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h3⟩
    rw [heq] at hunion
    exact hunion.symm
  have hc1 : (s.primeFactors.filter (fun p => p % 4 = 1)).card % 2 = 1 :=
    Nat.odd_iff.mp hones
  rw [hderiv2, hcard, hmod4prod]
  exact s1030_m4_parity_aux _ _ hc1
-- simp.AI include end: s1030_deriv_odd_iff_mod_four

-- simp.AI include begin: s1030_mod_ten sha256=abe521687e6aa59c17c52fd57849103ecc644ab7d16dfc820f08137c7b30841d
theorem s1030_mod_ten (s : ℕ) (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    s % 10 = 3 := by
  have h : 23 * s = 10 * (∑ p ∈ s.primeFactors, s / p) + 9 := hB.symm
  omega
-- simp.AI include end: s1030_mod_ten
theorem s1030_mod_twenty_of_deriv_parity (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    ((∑ p ∈ s.primeFactors, s / p) % 2 = 1 → s % 20 = 13) ∧
    ((∑ p ∈ s.primeFactors, s / p) % 2 = 0 → s % 20 = 3) := by
  have h10 : s % 10 = 3 := s1030_mod_ten s hB
  have hiff : (∑ p ∈ s.primeFactors, s / p) % 2 = 1 ↔ s % 4 = 1 :=
    s1030_deriv_odd_iff_mod_four s hsq hpr hB
  constructor
  · intro hd
    have h4 : s % 4 = 1 := hiff.mp hd
    omega
  · intro hd
    have h4ne : s % 4 ≠ 1 := by
      intro h1
      have h2 := hiff.mpr h1
      omega
    omega
-- simp.AI include end: s1030_mod_twenty_of_deriv_parity
theorem s1030_card_parity_mod_twenty (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    (s.primeFactors.card % 2 = 1 → s % 20 = 13) ∧
    (s.primeFactors.card % 2 = 0 → s % 20 = 3) := by
  have h2 : (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 :=
    s1030_deriv_mod_two s hsq hpr
  have h20 := s1030_mod_twenty_of_deriv_parity s hsq hpr hB
  constructor
  · intro hc
    apply h20.1
    rw [h2]
    exact hc
  · intro hc
    apply h20.2
    rw [h2]
    exact hc