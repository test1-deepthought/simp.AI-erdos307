import Mathlib

-- simp.AI include begin: cofactor_235p_injective sha256=518e4944972c0cd5cc0ee104ba2a314d6fbf82dd6aa7c74d467ab85551f979d2
theorem cofactor_235p_injective (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    ∀ q ∈ N.primeFactors, ∀ s ∈ N.primeFactors,
      (30 * p - N / q) = (30 * p - N / s) → q = s := by
  intro q hq s hs heq
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hsP : Nat.Prime s := Nat.prime_of_mem_primeFactors hs
  have hq2 : 2 ≤ q := hqP.two_le
  have hs2 : 2 ≤ s := hsP.two_le
  have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hsD : s ∣ N := Nat.dvd_of_mem_primeFactors hs
  have hnpos : 0 < N := by omega
  have hltq : N < (30 * p) * q := by nlinarith
  have hlts : N < (30 * p) * s := by nlinarith
  have hbq : N / q < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) q] at hltq)
  have hbs : N / s < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) s] at hlts)
  have h1 : N / q = N / s := by omega
  have h2 : q * (N / q) = N := Nat.mul_div_cancel' hqD
  have h3 : s * (N / s) = N := Nat.mul_div_cancel' hsD
  have h4 : q * (N / s) = s * (N / s) := by
    calc q * (N / s) = q * (N / q) := by rw [h1]
      _ = N := h2
      _ = s * (N / s) := h3.symm
  have hm : 0 < N / s := Nat.div_pos (Nat.le_of_dvd hnpos hsD) (by omega)
  exact Nat.mul_right_cancel (n := q) (k := s) hm h4
-- simp.AI include end: cofactor_235p_injective

theorem cycle_235p_card_le_cofactor_count (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    N.primeFactors.card ≤ N / r := by
  have hrpos : 0 < r := (Nat.mem_primeFactors.mp hr).1.pos
  have hNr_le : N / r ≤ 30 * p := by
    have hr2 : 2 ≤ r := (Nat.mem_primeFactors.mp hr).1.two_le
    have hp2 : 2 ≤ p := hp.two_le
    have hNle2 : N ≤ 2 * (30 * p) := by
      rw [hN]
      omega
    have hNle : N ≤ r * (30 * p) :=
      le_trans hNle2 (Nat.mul_le_mul_right (30 * p) hr2)
    exact Nat.div_le_of_le_mul hNle

  have hmap : Set.MapsTo (fun q : ℕ => 30 * p - N / q)
      (↑N.primeFactors : Set ℕ)
      (↑(Finset.Ico (30 * p - N / r) (30 * p)) : Set ℕ) := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hq ⊢
    have hqr : r ≤ q := hrmin q hq
    have hdivle : N / q ≤ N / r := Nat.div_le_div_left hqr hrpos
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hqpos : 0 < q := hqprime.pos
    have hNpos : 0 < N := by
      rw [hN]
      omega
    have hqleN : q ≤ N := Nat.le_of_dvd hNpos (Nat.dvd_of_mem_primeFactors hq)
    have hdivpos : 0 < N / q := Nat.div_pos hqleN hqpos
    have hNq_le : N / q ≤ 30 * p := le_trans hdivle hNr_le
    constructor
    · exact Nat.sub_le_sub_left hdivle (30 * p)
    · exact Nat.sub_lt_self hdivpos hNq_le

  have hinj : Set.InjOn (fun q : ℕ => 30 * p - N / q)
      (↑N.primeFactors : Set ℕ) := by
    intro q hq s hs hEq
    exact cofactor_235p_injective p N hp hp7 hsq hN hderiv q hq s hs hEq

  have hcard :=
    Finset.card_le_card_of_injOn (fun q : ℕ => 30 * p - N / q) hmap hinj
  rw [Nat.card_Ico] at hcard
  rw [Nat.sub_sub_self hNr_le] at hcard
  exact hcard
