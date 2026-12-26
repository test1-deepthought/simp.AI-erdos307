
theorem eight_mul_prime_add_one_square (r m : ℕ) (hr : Nat.Prime r) (hm : 1 + 8 * r = m ^ 2) : r = 3 := by
  have hr2 : 2 ≤ r := hr.two_le
  have hm2 : m ^ 2 = 8 * r + 1 := by omega
  have hodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · exfalso
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
      have h4 : 4 ∣ m ^ 2 := by
        refine ⟨t ^ 2, ?_⟩
        rw [ht]; ring
      rw [hm2] at h4
      obtain ⟨u, hu⟩ := h4
      omega
    · exact h
  obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := by
    refine ⟨(m - 1) / 2, by omega⟩
  have hj2 : 2 * r = j * j + j := by
    have hsq : (2 * j + 1) ^ 2 = 4 * (j * j) + 4 * j + 1 := by ring
    rw [hj, hsq] at hm2
    omega
  have hcomp : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a * b = r → False := by
    intro a b ha hb hab
    have ha_lt : a < r := by
      have h1 : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
      have h2 : a * 2 = 2 * a := mul_comm a 2
      omega
    have hb_lt : b < r := by
      have h1 : b * 2 ≤ b * a := Nat.mul_le_mul_left b ha
      have h2 : b * a = a * b := mul_comm b a
      omega
    have hdvd : r ∣ a * b := by rw [hab]
    rcases hr.dvd_mul.mp hdvd with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega
  rcases Nat.lt_or_ge j 3 with hlt | hge
  · interval_cases j <;> omega
  · rcases Nat.even_or_odd j with hev | hodd2
    · obtain ⟨t, ht⟩ := hev
      have ht2 : 2 ≤ t := by omega
      have hj2' : 2 * r = (t + t) * (t + t) + (t + t) := by
        rw [← ht]; exact hj2
      have hexp : (t + t) * (t + t) + (t + t) = 2 * (t * (2 * t + 1)) := by ring
      have hreq : t * (2 * t + 1) = r := by omega
      exact (hcomp t (2 * t + 1) (by omega) (by omega) hreq).elim
    · obtain ⟨t, ht⟩ := hodd2
      have ht1 : 1 ≤ t := by omega
      have hj2' : 2 * r = (2 * t + 1) * (2 * t + 1) + (2 * t + 1) := by
        rw [← ht]; exact hj2
      have hexp : (2 * t + 1) * (2 * t + 1) + (2 * t + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
      have hreq : (2 * t + 1) * (t + 1) = r := by omega
      exact (hcomp (2 * t + 1) (t + 1) (by omega) (by omega) hreq).elim
