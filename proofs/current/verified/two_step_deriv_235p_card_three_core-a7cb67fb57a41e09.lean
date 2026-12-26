open Nat

theorem two_step_deriv_235p_card_three_core (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30)
    (hcard : N.primeFactors.card = 3)
    (hmin : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < 30 * p := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hP⟩ := Finset.card_eq_three.mp hcard
  have ha : a ∈ N.primeFactors := by rw [hP]; simp
  have hb : b ∈ N.primeFactors := by rw [hP]; simp
  have hc : c ∈ N.primeFactors := by rw [hP]; simp
  have ha7 : 7 ≤ a := hmin a ha
  have hb7 : 7 ≤ b := hmin b hb
  have hc7 : 7 ≤ c := hmin c hc
  have had : a ∣ N := (Nat.mem_primeFactors.mp ha).2.1
  have hbd : b ∣ N := (Nat.mem_primeFactors.mp hb).2.1
  have hcd : c ∣ N := (Nat.mem_primeFactors.mp hc).2.1
  have h1 : 7 * (N / a) ≤ N := by
    have h := Nat.div_mul_cancel had
    calc 7 * (N / a) ≤ a * (N / a) := Nat.mul_le_mul_right _ ha7
      _ = (N / a) * a := Nat.mul_comm _ _
      _ = N := h
  have h2 : 7 * (N / b) ≤ N := by
    have h := Nat.div_mul_cancel hbd
    calc 7 * (N / b) ≤ b * (N / b) := Nat.mul_le_mul_right _ hb7
      _ = (N / b) * b := Nat.mul_comm _ _
      _ = N := h
  have h3 : 7 * (N / c) ≤ N := by
    have h := Nat.div_mul_cancel hcd
    calc 7 * (N / c) ≤ c * (N / c) := Nat.mul_le_mul_right _ hc7
      _ = (N / c) * c := Nat.mul_comm _ _
      _ = N := h
  have hsum : (∑ q ∈ N.primeFactors, N / q) = N / a + N / b + N / c := by
    rw [hP]
    simp [Finset.sum_insert, hab, hac, hbc]
    omega
  rw [hsum]
  omega
