
theorem sym_sum_two_mul_le_card_mul_prod (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    2 * (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ≤ Q.card * ∏ x ∈ Q, x := by
  have hq : ∀ q ∈ Q, 2 * ∏ x ∈ Q.erase q, x ≤ ∏ x ∈ Q, x := by
    intro q hq
    have hprod : q * ∏ x ∈ Q.erase q, x = ∏ x ∈ Q, x :=
      Finset.mul_prod_erase Q (fun x => x) hq
    have h2 : 2 ≤ q := (hQ q hq).two_le
    calc 2 * ∏ x ∈ Q.erase q, x ≤ q * ∏ x ∈ Q.erase q, x := Nat.mul_le_mul_right _ h2
      _ = ∏ x ∈ Q, x := hprod
  calc 2 * (∑ q ∈ Q, ∏ x ∈ Q.erase q, x)
      = ∑ q ∈ Q, 2 * ∏ x ∈ Q.erase q, x := by rw [Finset.mul_sum]
    _ ≤ ∑ q ∈ Q, ∏ x ∈ Q, x := Finset.sum_le_sum hq
    _ = Q.card * ∏ x ∈ Q, x := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
