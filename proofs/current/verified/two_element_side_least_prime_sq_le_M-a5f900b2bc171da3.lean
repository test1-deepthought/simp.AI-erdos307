import Mathlib

theorem two_element_side_least_prime_sq_le_M (M r : ℕ) (hsqM : Squarefree M)
    (hcard : 2 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors)
    (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) : r * r ≤ M := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hprod : M = r * ∏ q ∈ M.primeFactors.erase r, q := by
    have h1 := Finset.mul_prod_erase M.primeFactors (id : ℕ → ℕ) hr
    simp only [id_eq] at h1
    have h2 : (∏ x ∈ M.primeFactors, x) = M := by
      simpa using Nat.prod_primeFactors_of_squarefree hsqM
    rw [h2] at h1
    exact h1.symm
  have hMr : M / r = ∏ q ∈ M.primeFactors.erase r, q := by
    have hrpos : 0 < r := hrprime.pos
    conv_lhs => rw [hprod]
    rw [Nat.mul_div_cancel_left _ hrpos]
  have hcard1 : 1 ≤ (M.primeFactors.erase r).card := by
    rw [Finset.card_erase_of_mem hr]
    omega
  have hge : r ≤ ∏ q ∈ M.primeFactors.erase r, q := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ (M.primeFactors.erase r).card := Nat.pow_le_pow_right hrprime.pos hcard1
      _ = ∏ q ∈ M.primeFactors.erase r, r := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ M.primeFactors.erase r, q :=
            Finset.prod_le_prod (fun q hq => hrmin q (Finset.mem_of_mem_erase hq))
  have hMeq : M = r * (M / r) := by rw [hMr]; exact hprod
  have hge' : r ≤ M / r := by rw [hMr]; exact hge
  calc r * r ≤ r * (M / r) := Nat.mul_le_mul_left r hge'
    _ = M := hMeq.symm
