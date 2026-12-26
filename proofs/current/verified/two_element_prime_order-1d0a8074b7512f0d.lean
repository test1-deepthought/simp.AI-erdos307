theorem two_element_prime_order (q1 q2 M : ℕ) (hM : M = q1 + q2) (hq1 : 0 < q1) (hbound : q1 * M < 2 * (q1 * q2)) : q1 < q2 := by
  subst hM
  have h1 : q1 * (q1 + q2) < 2 * (q1 * q2) := hbound
  have h2 : q1 * q1 < q1 * q2 := by nlinarith
  have h3 : q1 * q1 < q1 * q2 := h2
  exact Nat.lt_of_mul_lt_mul_left h3
