import Mathlib

theorem cofactor_min_bound_235p (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (N.primeFactors.card - 1) * (30 * p - N / r) ≤ ∑ q ∈ N.primeFactors, (30 * p - N / q) := by
  have hrpos : 0 < r := by
    have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact hpr.pos
  have hA : ∀ q ∈ N.primeFactors, N / q ≤ N / r := by
    intro q hq
    exact Nat.div_le_div_left (hrmin q hq) hrpos
  have hcof : ∀ q ∈ N.primeFactors, 30 * p - N / r ≤ 30 * p - N / q := by
    intro q hq
    exact Nat.sub_le_sub_left (hA q hq) (30 * p)
  have hcard : (N.primeFactors.erase r).card = N.primeFactors.card - 1 := by
    rw [Finset.card_erase_of_mem hr]
  have h1 : (N.primeFactors.card - 1) * (30 * p - N / r)
      = ∑ q ∈ N.primeFactors.erase r, (30 * p - N / r) := by
    rw [Finset.sum_const, hcard, smul_eq_mul]
  rw [h1]
  have hcof' : ∀ q ∈ N.primeFactors.erase r, 30 * p - N / r ≤ 30 * p - N / q := by
    intro q hq
    exact hcof q (Finset.mem_of_mem_erase hq)
  have h2 : ∑ q ∈ N.primeFactors.erase r, (30 * p - N / r)
      ≤ ∑ q ∈ N.primeFactors.erase r, (30 * p - N / q) :=
    Finset.sum_le_sum hcof'
  have h3 : ∑ q ∈ N.primeFactors.erase r, (30 * p - N / q)
      ≤ ∑ q ∈ N.primeFactors, (30 * p - N / q) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r N.primeFactors)
      (fun q _ _ => Nat.zero_le _)
  exact le_trans h2 h3
