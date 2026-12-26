-- sym_sum_window_with_divisor

-- simp.AI include begin: sym_sum_mul_least_le sha256=9cf44d4af495f2248384f7d2880d0f5a06eeea1a33af80f0be2de83154917274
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
-- simp.AI include end: sym_sum_mul_least_le

theorem sym_sum_window_with_divisor (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hne : Q.Nonempty) (qmin r : ℕ) (hqmin : ∀ q ∈ Q, qmin ≤ q) (hr : 1 ≤ r)
    (hdiv : r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x) :
    r * qmin ≤ Q.card * ∏ x ∈ Q, x := by
  have hpos : 0 < ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
    obtain ⟨q0, hq0⟩ := hne
    have hterm : 0 < ∏ x ∈ Q.erase q0, x :=
      Finset.prod_pos (fun x hx => (hQ x (Finset.mem_of_mem_erase hx)).pos)
    have hle0 : ∏ x ∈ Q.erase q0, x ≤ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x :=
      Finset.single_le_sum (f := fun q => ∏ x ∈ Q.erase q, x) (fun q _ => Nat.zero_le _) hq0
    omega
  have hle : r ≤ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := Nat.le_of_dvd hpos hdiv
  calc r * qmin ≤ (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) * qmin := Nat.mul_le_mul_right _ hle
    _ ≤ Q.card * ∏ x ∈ Q, x := sym_sum_mul_least_le Q hQ qmin hqmin
