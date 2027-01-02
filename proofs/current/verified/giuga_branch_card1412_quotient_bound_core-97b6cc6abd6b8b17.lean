import Mathlib

theorem prod_primeFactors_squarefree_core (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem giuga_branch_card1412_quotient_bound_core (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hcard : M.primeFactors.card = 1412) (hSsub : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)) ⊆ M.primeFactors) (hScard : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 1127) (hTle : ∀ q ∈ M.primeFactors, q ≤ 15594) : M / ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id ≤ 15594 ^ 285 := by
  set S : Finset ℕ := (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) with hS
  set T : Finset ℕ := M.primeFactors with hT
  have hSsub' : S ⊆ T := by simpa [hS, hT] using hSsub
  have hTcard' : T.card = 1412 := by simpa [hT] using hcard
  have hScard' : S.card = 1127 := by simpa [hS] using hScard
  have hUcard : (T \ S).card = 285 := by
    rw [Finset.card_sdiff]
    have hst : S ∩ T = S := Finset.inter_eq_left.mpr hSsub'
    rw [hst, hTcard', hScard']
  have hWpos : 0 < S.prod id := by
    apply Finset.prod_pos
    intro q hq
    have hqprime : Nat.Prime q := by
      have hq' := Finset.mem_filter.mp (hS ▸ hq)
      exact hq'.2.1
    exact hqprime.pos
  have hMprod : M = T.prod id := by
    rw [hT]
    simpa using (prod_primeFactors_squarefree_core M hsq)
  have hsplit : (T \ S).prod id * S.prod id = T.prod id := Finset.prod_sdiff hSsub'
  have hprod : M = S.prod id * (T \ S).prod id := by
    rw [hMprod, ← hsplit, mul_comm]
  have hdiv : M / S.prod id = (T \ S).prod id := by
    rw [hprod, Nat.mul_div_cancel_left ((T \ S).prod id) hWpos]
  have hbound : (T \ S).prod id ≤ 15594 ^ (T \ S).card := by
    have hle : (T \ S).prod id ≤ ∏ q ∈ T \ S, (15594 : ℕ) := by
      apply Finset.prod_le_prod
      intro q hq
      have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
      have hqM : q ∈ M.primeFactors := by
        simpa [hT] using hqT
      exact hTle q hqM
    calc (T \ S).prod id ≤ ∏ q ∈ T \ S, (15594 : ℕ) := hle
      _ = 15594 ^ (T \ S).card := by simp
  have hgoal : M / S.prod id ≤ 15594 ^ 285 := by
    rw [hdiv]
    simpa [hUcard] using hbound
  simpa [hS] using hgoal
