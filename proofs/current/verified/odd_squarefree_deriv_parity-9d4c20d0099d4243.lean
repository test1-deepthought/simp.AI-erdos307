theorem odd_squarefree_deriv_parity (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M) :
    Odd (∑ p ∈ M.primeFactors, M / p) ↔ Odd M.primeFactors.card := by
  have hterm : ∀ p ∈ M.primeFactors, Odd (M / p) := by
    intro p hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hdvd
    have hodd' : Odd (p * (M / p)) := by rw [hmul]; exact hodd
    exact (Nat.odd_mul.1 hodd').2
  have key : ∀ s : Finset ℕ, (∀ x ∈ s, Odd (M / x)) →
      (Odd (∑ x ∈ s, M / x) ↔ Odd s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        simp
    | insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have ha1 : Odd (M / a) := hall a (Finset.mem_insert_self a s)
        have hrest : ∀ x ∈ s, Odd (M / x) := fun x hx => hall x (Finset.mem_insert_of_mem hx)
        have hS := ih hrest
        have hSm : ((∑ x ∈ s, M / x) % 2 = 1) ↔ (s.card % 2 = 1) := by
          have h1 := hS
          simp only [Nat.odd_iff] at h1
          exact h1
        have ha1m : (M / a) % 2 = 1 := Nat.odd_iff.1 ha1
        have hX : (∑ x ∈ s, M / x) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hY : s.card % 2 < 2 := Nat.mod_lt _ (by norm_num)
        rw [Nat.odd_iff, Nat.odd_iff, Nat.add_mod, Nat.add_mod, ha1m]
        omega
  exact key M.primeFactors hterm
