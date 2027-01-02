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

lemma squarefree_odd_mod_four_card_three
    (m : ℕ) (hsq : Squarefree m) (hm : Odd m) :
    m % 4 = (3 ^ (m.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 := by
  have hmprod : m = ∏ p ∈ m.primeFactors, p := prod_primeFactors_squarefree m hsq
  have hodd2 : ∀ p ∈ m.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpne : p ≠ 2 := by
      intro hp2
      have h2mem : 2 ∈ m.primeFactors := by simpa [hp2] using hp
      have h2dvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors h2mem
      rcases hm with ⟨k, hk⟩
      rcases h2dvd with ⟨t, ht⟩
      omega
    exact Nat.odd_iff.mp (hpprime.odd_of_ne_two hpne)
  have hmain : ∀ S : Finset ℕ, (∀ p ∈ S, p % 2 = 1) →
      (∏ p ∈ S, p) % 4 = (3 ^ (S.filter (fun p => p % 4 = 3)).card) % 4 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        intro hS
        have ha2 : a % 2 = 1 := hS a (Finset.mem_insert_self a S)
        have hS' : ∀ p ∈ S, p % 2 = 1 := by
          intro p hp
          exact hS p (Finset.mem_insert_of_mem hp)
        have hIH := ih hS'
        have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        rw [Finset.prod_insert ha]
        rcases ha4 with ha4 | ha4
        · have hf : (insert a S).filter (fun p => p % 4 = 3)
              = S.filter (fun p => p % 4 = 3) := by
            rw [Finset.filter_insert]
            simp [ha4]
          rw [hf, Nat.mul_mod, ha4, hIH]
          simp [Nat.mod_mod]
        · have hf : (insert a S).filter (fun p => p % 4 = 3)
              = insert a (S.filter (fun p => p % 4 = 3)) := by
            rw [Finset.filter_insert]
            simp [ha4]
          have han : a ∉ S.filter (fun p => p % 4 = 3) := by
            intro hmem
            exact ha (Finset.mem_filter.mp hmem).1
          rw [hf, Finset.card_insert_of_notMem han, Nat.mul_mod, ha4, hIH]
          rw [Nat.pow_succ]
          rw [Nat.mul_mod]
          simp [Nat.mod_mod, Nat.mul_comm]
  conv_lhs => rw [hmprod]
  exact hmain m.primeFactors hodd2
