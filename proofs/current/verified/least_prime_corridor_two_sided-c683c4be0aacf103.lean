
private lemma corridor_pow_le_prod_a (S : Finset ℕ) (r : ℕ) (h : ∀ p ∈ S, r ≤ p) :
    r ^ S.card ≤ ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_le : r ≤ a := h a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, r ≤ p := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have h1 : r ^ s.card ≤ ∏ p ∈ s, p := ih hs
    have h2 : r * r ^ s.card ≤ a * ∏ p ∈ s, p := Nat.mul_le_mul ha_le h1
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    calc r ^ s.card * r = r * r ^ s.card := Nat.mul_comm _ _
      _ ≤ a * ∏ p ∈ s, p := h2

theorem least_prime_corridor_two_sided (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hr : r ∈ M.primeFactors)
    (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) (hcardM : 9 ≤ M.primeFactors.card)
    (hncard : N.primeFactors.card ≤ 9) : r ^ 9 ≤ 2 * M := by
  have hprod : M = ∏ p ∈ M.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsqM).symm
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hpr.two_le
  have h1 : r ^ 9 ≤ r ^ M.primeFactors.card := Nat.pow_le_pow_right (by omega) hcardM
  have h2 : r ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
    corridor_pow_le_prod_a M.primeFactors r hrmin
  have h3 : r ^ 9 ≤ M := by
    rw [hprod]
    exact le_trans h1 h2
  omega
