import Mathlib

-- cofactor_prod_congruence_235p_vacuous: the gathered product congruence
-- N | prod_{q | N} (30*p*q - N) of cofactor_prod_congruence_235p is VACUOUS.
-- It holds for every squarefree N, with no derivative hypothesis: each shifted
-- factor is congruent to 30*p*q modulo N and the unshifted product is
-- (30*p)^omega(N) * prod_{q | N} q = (30*p)^omega(N) * N, already a multiple
-- of N.  Hence the gathered congruence carries no information about D(N) and
-- cannot be sharpened into a contradiction.
theorem cofactor_prod_congruence_235p_vacuous (p N : ℕ) (hN : N = 31 * p + 30) (hsqN : Squarefree N) : ((N.primeFactors.prod id : ℕ) : ℤ) ∣ ∏ q ∈ N.primeFactors, (30 * (p : ℤ) * q - (N : ℤ)) := by
  have hprod : N.primeFactors.prod id = N := Nat.prod_primeFactors_of_squarefree hsqN
  rw [hprod]
  -- shifting every factor by a multiple of N changes the product by a multiple of N
  have hdiff : (N : ℤ) ∣ (∏ q ∈ N.primeFactors, (30 * (p : ℤ) * (q : ℤ) - (N : ℤ)))
      - ∏ q ∈ N.primeFactors, (30 * (p : ℤ) * (q : ℤ)) := by
    have aux : ∀ S : Finset ℕ, (N : ℤ) ∣
        (∏ q ∈ S, (30 * (p : ℤ) * (q : ℤ) - (N : ℤ)))
          - ∏ q ∈ S, (30 * (p : ℤ) * (q : ℤ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        obtain ⟨c, hc⟩ := ih
        refine ⟨c * (30 * (p : ℤ) * (a : ℤ) - (N : ℤ))
            - ∏ q ∈ s, (30 * (p : ℤ) * (q : ℤ)), ?_⟩
        linear_combination (30 * (p : ℤ) * (a : ℤ) - (N : ℤ)) * hc
    exact aux N.primeFactors
  -- the unshifted product is already a multiple of N
  have hplain : (N : ℤ) ∣ ∏ q ∈ N.primeFactors, (30 * (p : ℤ) * (q : ℤ)) := by
    have hA : ∏ q ∈ N.primeFactors, (30 * (p : ℤ) * (q : ℤ))
        = (∏ _q ∈ N.primeFactors, (30 * (p : ℤ)))
            * ∏ q ∈ N.primeFactors, (q : ℤ) := by
      rw [Finset.prod_mul_distrib]
    have hB : ∏ q ∈ N.primeFactors, (30 * (p : ℤ)) = (30 * (p : ℤ)) ^ N.primeFactors.card := by
      rw [Finset.prod_const]
    have hC : ∏ q ∈ N.primeFactors, (q : ℤ) = (N : ℤ) := by
      have h0 : ((N.primeFactors.prod id : ℕ) : ℤ) = ∏ q ∈ N.primeFactors, (q : ℤ) := by
        rw [Nat.cast_prod]
        simp
      rw [← h0, hprod]
    refine ⟨(30 * (p : ℤ)) ^ N.primeFactors.card, ?_⟩
    rw [hA, hB, hC, mul_comm]
  obtain ⟨c, hc⟩ := hdiff
  obtain ⟨d, hd⟩ := hplain
  refine ⟨c + d, ?_⟩
  linarith
