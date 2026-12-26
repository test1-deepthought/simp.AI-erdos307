import Mathlib

/-! ## Least-prime power floor for a squarefree number -/

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree
theorem odd_branch_least_prime_power_floor (m r : ℕ) (hm : 2 ≤ m)
    (hsqm : Squarefree m) (hr : r ∈ m.primeFactors)
    (hrmin : ∀ q ∈ m.primeFactors, r ≤ q) :
    r ^ (m.primeFactors.card - 1) ≤ m / r := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hcard1 : 1 ≤ m.primeFactors.card := Finset.one_le_card.mpr ⟨r, hr⟩
  have hprod := prod_primeFactors_squarefree m hsqm
  have hle : ∏ q ∈ m.primeFactors, r ≤ ∏ q ∈ m.primeFactors, q :=
    Finset.prod_le_prod' (fun q hq => hrmin q hq)
  rw [Finset.prod_const] at hle
  have hmul : r ^ (m.primeFactors.card - 1) * r ≤ m := by
    calc r ^ (m.primeFactors.card - 1) * r
        = r ^ (m.primeFactors.card - 1 + 1) := (pow_succ _ _).symm
      _ = r ^ m.primeFactors.card := by rw [Nat.sub_add_cancel hcard1]
      _ ≤ ∏ q ∈ m.primeFactors, q := hle
      _ = m := hprod.symm
  exact (Nat.le_div_iff_mul_le hrprime.pos).mpr hmul
