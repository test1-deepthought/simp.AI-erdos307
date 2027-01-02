import Mathlib

lemma even_iff_mod_sixteen_one_of_relation (r e m : ℕ)
    (h : ((r + 8 * e) % 16 + 1) % 16 = (r + m) % 16) :
    Even e ↔ m % 16 = 1 := by
  by_cases he : Even e
  · constructor
    · intro _
      rcases he with ⟨k, rfl⟩
      simp at h ⊢
      omega
    · intro hm
      exact he
  · have ho : Odd e := Nat.not_even_iff_odd.mp he
    constructor
    · intro hE; contradiction
    · intro hm
      rcases ho with ⟨k, rfl⟩
      simp at h hm
      omega
