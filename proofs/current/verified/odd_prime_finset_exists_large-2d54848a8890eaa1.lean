-- simp.AI include begin: primeCounting'_three_mul_sub_seven_le sha256=fb3d3ae458dfeecd58c9837b37693f922f1b3715d9bec852db8eb441227ac9ce
theorem primeCounting'_three_mul_sub_seven_le (j : ℕ) (hj : 6 ≤ j) :
    Nat.primeCounting' (3 * j - 7) ≤ j := by
  by_cases h6 : j = 6
  · rw [h6]; decide
  · have hj7 : 7 ≤ j := by omega
    have hbound : 5 + 2 * ((3 * j - 19) / 6 + 1) ≤ j := by omega
    have hrew : 3 * j - 7 = 12 + (3 * j - 19) := by omega
    rw [hrew]
    have h := Nat.primeCounting'_add_le (a := 6) (k := 12) (by norm_num) (by norm_num) (3 * j - 19)
    have h12 : Nat.primeCounting' 12 = 5 := by decide
    have htot : Nat.totient 6 = 2 := by decide
    rw [h12, htot] at h
    exact le_trans h hbound
-- simp.AI include end: primeCounting'_three_mul_sub_seven_le

theorem odd_prime_finset_exists_large (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2) (hj : 6 ≤ s.card) :
    ∃ q ∈ s, 3 * s.card - 7 ≤ q := by
  by_contra hcon
  push Not at hcon
  have hsub : s ⊆ (Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
    intro q hq
    have h1 := hs q hq
    have h2 := hcon q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
  have hcard := Finset.card_le_card hsub
  have hcard2 : ((Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card
      = Nat.primeCounting' (3 * s.card - 7) - 1 := by
    have heq : (Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2)
        = (Nat.primesBelow (3 * s.card - 7)).erase 2 := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesBelow, Finset.mem_erase]
      tauto
    have h2 : 2 ∈ Nat.primesBelow (3 * s.card - 7) := by
      rw [Nat.mem_primesBelow]; exact ⟨by omega, Nat.prime_two⟩
    rw [heq, Finset.card_erase_of_mem h2, Nat.primesBelow_card_eq_primeCounting']
  have hpc : Nat.primeCounting' (3 * s.card - 7) ≤ s.card :=
    primeCounting'_three_mul_sub_seven_le s.card hj
  have hpos : 1 ≤ Nat.primeCounting' (3 * s.card - 7) := by
    have h2 : 2 ∈ Nat.primesBelow (3 * s.card - 7) := by
      rw [Nat.mem_primesBelow]; exact ⟨by omega, Nat.prime_two⟩
    have hc : 0 < (Nat.primesBelow (3 * s.card - 7)).card := Finset.card_pos.mpr ⟨2, h2⟩
    rwa [Nat.primesBelow_card_eq_primeCounting'] at hc
  omega
