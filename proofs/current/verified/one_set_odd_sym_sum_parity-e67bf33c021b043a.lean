import Mathlib

theorem odd_finset_prod (s : Finset ℕ) (h : ∀ x ∈ s, Odd x) : Odd (∏ x ∈ s, x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Odd.mul (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

theorem odd_finset_sum_iff (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, Odd (f x)) :
    (Odd (∑ x ∈ s, f x) ↔ Odd s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : Odd (f a) := h a (Finset.mem_insert_self a s)
    have ih' : Odd (∑ x ∈ s, f x) ↔ Odd s.card :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hiff : Even (∑ x ∈ s, f x) ↔ Even s.card := by
      constructor
      · intro he
        rw [← Nat.not_odd_iff_even] at he ⊢
        exact fun ho => he (ih'.mpr ho)
      · intro he
        rw [← Nat.not_odd_iff_even] at he ⊢
        exact fun ho => he (ih'.mp ho)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.odd_add, Nat.odd_add_one, hiff]
    simp [ha']

theorem one_set_odd_sym_sum_parity (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (h2 : (2 : ℕ) ∉ Q) :
    (Odd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ↔ Odd Q.card) := by
  refine odd_finset_sum_iff Q (fun q => ∏ x ∈ Q.erase q, x) ?_
  intro q hq
  refine odd_finset_prod (Q.erase q) ?_
  intro x hx
  have hxQ : x ∈ Q := Finset.mem_of_mem_erase hx
  obtain hpx | hpx := (hQ x hxQ).eq_two_or_odd
  · exact absurd (hpx ▸ hxQ) h2
  · exact Nat.odd_iff.mpr hpx
