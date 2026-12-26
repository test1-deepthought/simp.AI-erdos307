import Mathlib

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

theorem cycle_size_vs_card_deriv (M N r : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    r ^ (M.primeFactors.card - 1) ≤ N := by
  have hprod : M = ∏ p ∈ M.primeFactors, p := prod_primeFactors_squarefree M hsqM
  have hprod_le : r ^ (M.primeFactors.erase r).card ≤ ∏ p ∈ M.primeFactors.erase r, p := by
    calc r ^ (M.primeFactors.erase r).card
        = ∏ _p ∈ M.primeFactors.erase r, r := (Finset.prod_const r).symm
      _ ≤ ∏ p ∈ M.primeFactors.erase r, p :=
          Finset.prod_le_prod' (fun p hp => hrmin p (Finset.mem_of_mem_erase hp))
  have hcard : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hkey : r ^ (M.primeFactors.card - 1) * r ≤ M := by
    calc r ^ (M.primeFactors.card - 1) * r
        = r ^ (M.primeFactors.erase r).card * r := by rw [hcard]
      _ ≤ (∏ p ∈ M.primeFactors.erase r, p) * r := Nat.mul_le_mul_right r hprod_le
      _ = r * ∏ p ∈ M.primeFactors.erase r, p := mul_comm _ _
      _ = ∏ p ∈ M.primeFactors, p :=
          (Finset.mul_prod_erase M.primeFactors (fun p => p) hr)
      _ = M := hprod.symm
  have hle : r ^ (M.primeFactors.card - 1) ≤ M / r := by
    rw [Nat.le_div_iff_mul_le hrpos]
    exact hkey
  calc r ^ (M.primeFactors.card - 1) ≤ M / r := hle
    _ ≤ ∑ p ∈ M.primeFactors, M / p :=
        Finset.single_le_sum (fun p _ => Nat.zero_le _) hr
    _ = N := hMN
