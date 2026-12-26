-- included: pow_card_le_prod_aux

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
