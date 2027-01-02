theorem jacobiSym_finset_prod (a : ℤ) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ≠ 0) :
    jacobiSym a (∏ n ∈ s, n) = ∏ n ∈ s, jacobiSym a n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert n t hn ih =>
      have hn0 : n ≠ 0 := h n (by simp)
      have ht : ∀ m ∈ t, m ≠ 0 := by
        intro m hm
        exact h m (by simp [hm])
      have hprod0 : (∏ m ∈ t, m) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht
      rw [Finset.prod_insert hn, Finset.prod_insert hn]
      rw [jacobiSym.mul_right' a hn0 hprod0]
      rw [ih ht]
