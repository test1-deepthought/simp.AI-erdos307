theorem one_set_sym_sum_ge_r (Q : Finset ℕ) (r : ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hQne : Q.Nonempty) (hr : 0 < r)
    (hdiv : r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x) :
    r ≤ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
  refine Nat.le_of_dvd ?_ hdiv
  refine Finset.sum_pos ?_ hQne
  intro q hq
  refine Finset.prod_pos ?_
  intro x hx
  have hxQ : x ∈ Q := Finset.mem_of_mem_erase hx
  have hx2 : 2 ≤ x := (hQ x hxQ).two_le
  omega
