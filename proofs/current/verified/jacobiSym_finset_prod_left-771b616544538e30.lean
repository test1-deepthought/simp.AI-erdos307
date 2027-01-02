theorem jacobiSym_finset_prod_left (s : Finset ℕ) (b : ℕ) :
    jacobiSym (∏ n ∈ s, (n : ℤ)) b = ∏ n ∈ s, jacobiSym (n : ℤ) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert n t hn ih =>
      rw [Finset.prod_insert hn, Finset.prod_insert hn]
      rw [jacobiSym.mul_left]
      rw [ih]
