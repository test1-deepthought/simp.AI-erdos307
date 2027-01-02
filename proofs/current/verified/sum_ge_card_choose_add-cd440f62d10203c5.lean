theorem sum_ge_card_choose_add (s : Finset ℕ) (c : ℕ) (hc : ∀ x ∈ s, c ≤ x) :
    2 * (c : ℤ) * (s.card : ℤ) + (s.card : ℤ) * ((s.card : ℤ) - 1) ≤ 2 * (∑ x ∈ s, (x : ℤ)) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hc_s : ∀ x ∈ s, c ≤ x := fun x hx => hc x (Finset.mem_insert_of_mem hx)
    have hca : c ≤ a := hc a (Finset.mem_insert_self a s)
    have ha_not : a ∉ s := fun h => by have := hlt a h; exact lt_irrefl a this
    have ih' := ih hc_s
    have hsub : s ⊆ Finset.Icc c (a - 1) := by
      intro x hx
      have h1 : c ≤ x := hc_s x hx
      have h2 : x ≤ a - 1 := by have := hlt x hx; omega
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hda : c + s.card ≤ a := by
      by_cases hca' : c < a
      · have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        have hcX : c ≤ (a - 1) + 1 := by omega
        have h2 : s.card + c ≤ (a - 1) + 1 := (Nat.le_sub_iff_add_le hcX).mp h1
        omega
      · have hceq : a = c := by omega
        have hse : s = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have h1 := hc_s x hx
          have h2 := hlt x hx
          omega
        simpa [hse] using hca
    have hsum_insert : ∑ x ∈ insert a s, (x : ℤ) = (a : ℤ) + ∑ x ∈ s, (x : ℤ) := by
      rw [Finset.sum_insert ha_not]
    have hcard_insert : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha_not
    rw [hsum_insert, hcard_insert]
    push_cast
    have hcaZ : (c : ℤ) ≤ (a : ℤ) := by exact_mod_cast hca
    have hdaZ : (c : ℤ) + (s.card : ℤ) ≤ (a : ℤ) := by exact_mod_cast hda
    nlinarith [ih', hcaZ, hdaZ]
