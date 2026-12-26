import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: prod16_le_235p_of_card sha256=44c8426ece4ef9cab9dd4229a27886d31a6094cc570f65a3e0879a73566be392
theorem prod16_primes_ge (T : Finset ℕ) (hprime : ∀ q ∈ T, Nat.Prime q)
    (h7 : ∀ q ∈ T, 7 ≤ q) (hcard : T.card = 16) :
    7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67
      ≤ ∏ q ∈ T, q := by
  classical
  let val : ℕ → ℕ := fun n => match n with
    | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 17 | 4 => 19 | 5 => 23 | 6 => 29 | 7 => 31
    | 8 => 37 | 9 => 41 | 10 => 43 | 11 => 47 | 12 => 53 | 13 => 59 | 14 => 61 | 15 => 67
    | _ => 0
  have hcount : ∀ i : ℕ, i < 16 → Nat.count (fun n => Nat.Prime n ∧ 7 ≤ n) (val i) = i := by
    intro i hi
    interval_cases i <;> decide
  let e := T.orderEmbOfFin hcard
  have hmem : ∀ i : Fin 16, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hcard i
  have hval_le : ∀ i : Fin 16, val i ≤ e i := by
    intro i
    by_contra hnl
    have hlt : e i < val i := Nat.lt_of_not_le hnl
    have hS : ((Finset.univ : Finset (Fin (i.1 + 1))).image
        (fun k => e ⟨k.1, by have := k.2; omega⟩)).card = i.1 + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Fin.ext
        have := e.injective hab
        simpa using congrArg Fin.val this
    have hsub : ((Finset.univ : Finset (Fin (i.1 + 1))).image
        (fun k => e ⟨k.1, by have := k.2; omega⟩)) ⊆
        Finset.filter (fun n => Nat.Prime n ∧ 7 ≤ n) (Finset.range (val i)) := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      have hk : k.1 ≤ i.1 := by have := k.2; omega
      have h1 : e ⟨k.1, by have := k.2; omega⟩ ≤ e i := e.monotone hk
      have h2 : e ⟨k.1, by have := k.2; omega⟩ < val i := lt_of_le_of_lt h1 hlt
      have hyT : e ⟨k.1, by have := k.2; omega⟩ ∈ T := hmem _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, ?_⟩
      exact ⟨hprime _ hyT, h7 _ hyT⟩
    have hle := Finset.card_le_card hsub
    rw [hS] at hle
    rw [← Nat.count_eq_card_filter_range] at hle
    have hc := hcount i.1 (by omega)
    omega
  have hprod_le : ∏ i : Fin 16, val i ≤ ∏ i : Fin 16, e i :=
    Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 16)))
      (f := fun i : Fin 16 => val i) (g := fun i : Fin 16 => e i)
      (fun i _ => hval_le i)
  have hprodval : (∏ i : Fin 16, val i) = 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 := by
    decide
  have himg : Finset.image e Finset.univ = T := Finset.image_orderEmbOfFin_univ T hcard
  have hprode : ∏ i : Fin 16, e i = ∏ q ∈ T, q := by
    rw [← himg, Finset.prod_image]
    intro a _ b _ hab
    exact e.injective hab
  rw [← hprode, ← hprodval]
  exact hprod_le

theorem prod16_le_235p_of_card (N : ℕ) (hsq : Squarefree N) (hcard : 16 ≤ N.primeFactors.card)
    (hge : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 ≤ N := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hprime : ∀ q ∈ T, Nat.Prime q := fun q hq =>
    (Nat.mem_primeFactors.mp (hTsub hq)).1
  have h7 : ∀ q ∈ T, 7 ≤ q := fun q hq => hge q (hTsub hq)
  have h1 := prod16_primes_ge T hprime h7 hTcard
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
-- simp.AI include end: prod16_le_235p_of_card


set_option autoImplicit false in
theorem prime_factor_product_floor_235p (N : ℕ) (hsq : Squarefree N) (hcard : 16 ≤ N.primeFactors.card) (hge : ∀ q ∈ N.primeFactors, 7 ≤ q) : 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 ≤ N := by
  have localFact0 := @prod16_le_235p_of_card
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
