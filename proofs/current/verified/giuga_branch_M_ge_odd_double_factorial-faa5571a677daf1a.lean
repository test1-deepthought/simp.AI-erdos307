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

theorem giuga_branch_M_ge_odd_double_factorial (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hodd : Odd M) :
    ∏ i ∈ Finset.range M.primeFactors.card, (2 * i + 3) ≤ M := by
  obtain ⟨t, ht⟩ := hodd
  have hnot2 : ¬ (2 ∣ M) := by
    intro hd
    obtain ⟨u, hu⟩ := hd
    omega
  have hpodd : ∀ p ∈ M.primeFactors, Odd p := by
    intro p hp
    refine (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two ?_
    intro h2
    apply hnot2
    rw [← h2]
    exact Nat.dvd_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ : ∃ k, k = M.primeFactors.card := ⟨_, rfl⟩
  let e := M.primeFactors.orderEmbOfFin hk.symm
  have hmem : ∀ i : Fin k, e i ∈ M.primeFactors := fun i => Finset.orderEmbOfFin_mem _ hk.symm i
  have himage : Finset.univ.image e = M.primeFactors := by
    have hsub : Finset.univ.image e ⊆ M.primeFactors := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact hmem i
    have hcard : M.primeFactors.card ≤ (Finset.univ.image e).card := by
      rw [Finset.card_image_of_injective Finset.univ e.injective, Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.eq_of_subset_of_card_le hsub hcard
  have hprod2 : ∏ p ∈ M.primeFactors, p = ∏ i : Fin k, e i := by
    have h1 : ∏ x ∈ Finset.univ.image e, x = ∏ i : Fin k, e i := by
      rw [Finset.prod_image (s := Finset.univ) (f := fun x => x) (g := e) (by
        intro a _ b _ hab
        exact e.injective hab)]
    rw [← himage]
    exact h1
  have hpt : ∀ i : Fin k, 2 * (i : ℕ) + 3 ≤ e i := by
    intro i
    have aux : ∀ j (hj : j < k), 2 * j + 3 ≤ e ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        have htwo : 2 ≤ e ⟨0, hj⟩ := (Nat.prime_of_mem_primeFactors (hmem ⟨0, hj⟩)).two_le
        obtain ⟨u, hu⟩ := hpodd _ (hmem ⟨0, hj⟩)
        show 2 * 0 + 3 ≤ e ⟨0, hj⟩
        omega
      | succ j ih =>
        intro hj
        have hj' : j < k := by omega
        have h1 := ih hj'
        have hlt : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ := by
          refine e.strictMono ?_
          exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)
        obtain ⟨ux, hux⟩ := hpodd _ (hmem ⟨j, hj'⟩)
        obtain ⟨uy, huy⟩ := hpodd _ (hmem ⟨j + 1, hj⟩)
        show 2 * (j + 1) + 3 ≤ e ⟨j + 1, hj⟩
        omega
    exact aux i.val i.isLt
  rw [hk.symm]
  rw [← Fin.prod_univ_eq_prod_range (fun i => 2 * i + 3) k]
  calc ∏ i : Fin k, (2 * (i : ℕ) + 3)
      ≤ ∏ i : Fin k, e i := Finset.prod_le_prod' (fun i _ => hpt i)
    _ = ∏ p ∈ M.primeFactors, p := hprod2.symm
    _ = M := (prod_primeFactors_squarefree M hsq).symm
