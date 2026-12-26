import Mathlib

theorem cycle_two_element_sum_eq_card (N q1 q2 : ℕ) (hsq : Squarefree N)
    (hcard : N.primeFactors.card = 2) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hq1N : q1 ∈ N.primeFactors) (hq2N : q2 ∈ N.primeFactors) (hne : q1 ≠ q2)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = q1 + q2) :
    N = q1 * q2 := by
  have hsub : ({q1, q2} : Finset ℕ) ⊆ N.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hq1N
    · exact hq2N
  have hset : ({q1, q2} : Finset ℕ) = N.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hset, Finset.prod_pair hne] at hprod
  exact hprod.symm
