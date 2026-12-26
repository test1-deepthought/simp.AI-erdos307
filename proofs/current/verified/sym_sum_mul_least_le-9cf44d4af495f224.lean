
theorem sym_sum_mul_least_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) (qmin : ℕ)
    (hqmin : ∀ q ∈ Q, qmin ≤ q) :
    (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) * qmin ≤ Q.card * ∏ x ∈ Q, x := by
  have hq : ∀ q ∈ Q, (∏ x ∈ Q.erase q, x) * qmin ≤ ∏ x ∈ Q, x := by
    intro q hq
    have hprod : q * ∏ x ∈ Q.erase q, x = ∏ x ∈ Q, x := Finset.mul_prod_erase Q (fun x => x) hq
    calc (∏ x ∈ Q.erase q, x) * qmin ≤ (∏ x ∈ Q.erase q, x) * q :=
          Nat.mul_le_mul_left _ (hqmin q hq)
      _ = ∏ x ∈ Q, x := by rw [mul_comm]; exact hprod
  rw [Finset.sum_mul]
  calc ∑ q ∈ Q, (∏ x ∈ Q.erase q, x) * qmin ≤ ∑ q ∈ Q, ∏ x ∈ Q, x := Finset.sum_le_sum hq
    _ = Q.card * ∏ x ∈ Q, x := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
