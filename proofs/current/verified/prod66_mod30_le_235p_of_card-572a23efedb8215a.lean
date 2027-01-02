import Mathlib
set_option maxRecDepth 20000

theorem prod66_mod30_ge (T : Finset ℕ)
    (hcop : ∀ q ∈ T, 7 ≤ q ∧ Nat.Coprime q 30) (hcard : T.card = 66) :
    10 ^ 127 ≤ ∏ q ∈ T, q := by
  classical
  let val : ℕ → ℕ := fun i =>
    30 * (i / 8) + match i % 8 with
      | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 17 | 4 => 19 | 5 => 23 | 6 => 29 | _ => 31
  have hcount : ∀ i : ℕ, i < 66 →
      Nat.count (fun n => 7 ≤ n ∧ Nat.Coprime n 30) (val i) = i := by
    intro i hi
    interval_cases i <;> decide
  let e := T.orderEmbOfFin hcard
  have hmem : ∀ i : Fin 66, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hcard i
  have hval_le : ∀ i : Fin 66, val i.1 ≤ e i := by
    intro i
    by_contra hnl
    have hlt : e i < val i.1 := Nat.lt_of_not_le hnl
    have hS : ((Finset.univ : Finset (Fin (i.1 + 1))).image
        (fun k => e ⟨k.1, by have := k.2; omega⟩)).card = i.1 + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Fin.ext
        have h := e.injective hab
        simpa using congrArg Fin.val h
    have hsub : ((Finset.univ : Finset (Fin (i.1 + 1))).image
        (fun k => e ⟨k.1, by have := k.2; omega⟩)) ⊆
        Finset.filter (fun n => 7 ≤ n ∧ Nat.Coprime n 30) (Finset.range (val i.1)) := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      have hk : k.1 ≤ i.1 := by have := k.2; omega
      have h1 : e ⟨k.1, by have := k.2; omega⟩ ≤ e i := e.monotone hk
      have h2 : e ⟨k.1, by have := k.2; omega⟩ < val i.1 := lt_of_le_of_lt h1 hlt
      have hyT : e ⟨k.1, by have := k.2; omega⟩ ∈ T := hmem _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, ?_⟩
      exact hcop _ hyT
    have hle := Finset.card_le_card hsub
    rw [hS] at hle
    rw [← Nat.count_eq_card_filter_range] at hle
    have hc := hcount i.1 (by omega)
    omega
  have hprod_le : ∏ i : Fin 66, val i.1 ≤ ∏ i : Fin 66, e i :=
    Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 66)))
      (f := fun i : Fin 66 => val i.1) (g := fun i : Fin 66 => e i)
      (fun i _ => hval_le i)
  have hprodval : (10 ^ 127 : ℕ) ≤ ∏ i : Fin 66, val i.1 := by decide
  have himg : Finset.image e Finset.univ = T := Finset.image_orderEmbOfFin_univ T hcard
  have hprode : ∏ i : Fin 66, e i = ∏ q ∈ T, q := by
    rw [← himg, Finset.prod_image]
    intro a _ b _ hab
    exact e.injective hab
  rw [← hprode]
  exact le_trans hprodval hprod_le

theorem prod66_mod30_le_235p_of_card (N : ℕ) (hsq : Squarefree N)
    (hcard : 66 ≤ N.primeFactors.card) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    10 ^ 127 ≤ N := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hcop : ∀ q ∈ T, 7 ≤ q ∧ Nat.Coprime q 30 := by
    intro q hq
    have hq' := hTsub hq
    have hprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq'
    have h7q : 7 ≤ q := h7 q hq'
    refine ⟨h7q, ?_⟩
    have h2 : Nat.Coprime q 2 := (hprime.coprime_iff_not_dvd).mpr (by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega)
    have h3 : Nat.Coprime q 3 := (hprime.coprime_iff_not_dvd).mpr (by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega)
    have h5 : Nat.Coprime q 5 := (hprime.coprime_iff_not_dvd).mpr (by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega)
    have h6 : Nat.Coprime q 6 := by
      have h := Nat.Coprime.mul_right h2 h3
      simpa using h
    have h30 : Nat.Coprime q 30 := by
      have h := Nat.Coprime.mul_right h6 h5
      simpa using h
    exact h30
  have h1 := prod66_mod30_ge T hcop hTcard
  have hone : T ∪ (N.primeFactors \ T) = N.primeFactors := Finset.union_sdiff_of_subset hTsub
  have hdisj : Disjoint T (N.primeFactors \ T) := Finset.disjoint_sdiff
  have hpos : 1 ≤ ∏ q ∈ N.primeFactors \ T, q :=
    Finset.one_le_prod (fun q hq =>
      (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1.one_lt.le)
  have hle : ∏ q ∈ T, q ≤ ∏ q ∈ N.primeFactors, q := by
    conv_rhs => rw [← hone]
    rw [Finset.prod_union hdisj]
    exact Nat.le_mul_of_pos_right (∏ q ∈ T, q) (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hle
  exact le_trans h1 hle
