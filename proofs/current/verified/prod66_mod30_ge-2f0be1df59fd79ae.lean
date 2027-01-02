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
