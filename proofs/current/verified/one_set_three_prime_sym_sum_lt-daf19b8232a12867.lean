theorem one_set_three_prime_sym_sum_lt (Q : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hcard : Q.card = 3) (hlt : ∀ q ∈ Q, q < r) :
    (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) < 3 * r ^ 2 := by
  have hterm : ∀ q ∈ Q, ∏ x ∈ Q.erase q, x < r ^ 2 := by
    intro q hq
    have hc : (Q.erase q).card = 2 := by
      rw [Finset.card_erase_of_mem hq, hcard]
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc
    have haQ : a ∈ Q := by
      apply Finset.mem_of_mem_erase
      rw [hpair]; simp
    have hbQ : b ∈ Q := by
      apply Finset.mem_of_mem_erase
      rw [hpair]; simp
    have ha : a < r := hlt a haQ
    have hb : b < r := hlt b hbQ
    have ha1 : 1 ≤ a := Nat.Prime.one_le (hQ a haQ)
    have hb1 : 1 ≤ b := Nat.Prime.one_le (hQ b hbQ)
    have hposr : 0 < r := by omega
    calc ∏ x ∈ Q.erase q, x = a * b := by rw [hpair, Finset.prod_pair hab]
      _ < r * b := Nat.mul_lt_mul_of_pos_right ha hb1
      _ < r * r := Nat.mul_lt_mul_of_pos_left hb hposr
      _ = r ^ 2 := by ring
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q0, hq0⟩ := hne
  have hle : ∀ q ∈ Q, ∏ x ∈ Q.erase q, x ≤ r ^ 2 := fun q hq => (hterm q hq).le
  have hsum : (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) < ∑ _q ∈ Q, r ^ 2 := by
    apply Finset.sum_lt_sum hle
    exact ⟨q0, hq0, hterm q0 hq0⟩
  rw [Finset.sum_const, hcard, smul_eq_mul] at hsum
  simpa using hsum
