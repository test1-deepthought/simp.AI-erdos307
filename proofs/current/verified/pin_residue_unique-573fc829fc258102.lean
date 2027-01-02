theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem pin_residue_unique (W t1 t2 : ℕ) (hsq : Squarefree W)
    (h1 : ∀ p ∈ W.primeFactors, p ∣ (W / p) * t1 + 4)
    (h2 : ∀ p ∈ W.primeFactors, p ∣ (W / p) * t2 + 4)
    (ht1 : t1 < W) (ht2 : t2 < W) : t1 = t2 := by
  have hcop : ∀ p ∈ W.primeFactors, Nat.Coprime p (W / p) := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ W := Nat.dvd_of_mem_primeFactors hp
    have hndvd : ¬ p ∣ (W / p) := by
      intro hdiv
      apply (Nat.squarefree_iff_prime_squarefree.mp hsq) p hpp
      have hW : W = p * (W / p) := (Nat.mul_div_cancel' hdvd).symm
      rw [hW]
      exact mul_dvd_mul_left p hdiv
    exact hpp.coprime_iff_not_dvd.mpr hndvd
  have hdvdW : ∀ (a b : ℕ),
      (∀ p ∈ W.primeFactors, p ∣ (W / p) * a + 4) →
      (∀ p ∈ W.primeFactors, p ∣ (W / p) * b + 4) →
      W ∣ (a - b) := by
    intro a b ha hb
    have hper : ∀ p ∈ W.primeFactors, p ∣ (a - b) := by
      intro p hp
      have hA : p ∣ (W / p) * a + 4 := ha p hp
      have hB : p ∣ (W / p) * b + 4 := hb p hp
      have hsub : p ∣ ((W / p) * a + 4) - ((W / p) * b + 4) := Nat.dvd_sub hA hB
      have heq : ((W / p) * a + 4) - ((W / p) * b + 4) = (W / p) * (a - b) := by
        rw [Nat.add_sub_add_right, Nat.mul_sub_left_distrib]
      rw [heq] at hsub
      exact (hcop p hp).dvd_of_dvd_mul_left hsub
    have hprod : ∀ s : Finset ℕ, s ⊆ W.primeFactors → (∏ p ∈ s, p) ∣ (a - b) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert p t hpt ih =>
          intro hs
          rw [Finset.prod_insert hpt]
          have hpW : p ∈ W.primeFactors := hs (Finset.mem_insert_self p t)
          have ht : t ⊆ W.primeFactors := fun q hq => hs (Finset.mem_insert_of_mem hq)
          have hih : (∏ x ∈ t, x) ∣ (a - b) := ih ht
          have hpd : p ∣ (a - b) := hper p hpW
          have hcop : Nat.Coprime p (∏ x ∈ t, x) := by
            apply Nat.Coprime.prod_right
            intro q hq
            have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpW
            have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors (ht hq)
            have hne : p ≠ q := by
              intro he
              apply hpt
              rw [he]
              exact hq
            exact hpp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd))
          exact hcop.mul_dvd_of_dvd_of_dvd hpd hih
    rw [prod_primeFactors_squarefree W hsq]
    exact hprod W.primeFactors (Finset.Subset.refl _)
  rcases le_total t2 t1 with hle | hle
  · have hdiv := hdvdW t1 t2 h1 h2
    have hzero : t1 - t2 = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (lt_of_le_of_lt (Nat.sub_le t1 t2) ht1)
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) hle
  · have hdiv := hdvdW t2 t1 h2 h1
    have hzero : t2 - t1 = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (lt_of_le_of_lt (Nat.sub_le t2 t1) ht2)
    exact le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hzero)
