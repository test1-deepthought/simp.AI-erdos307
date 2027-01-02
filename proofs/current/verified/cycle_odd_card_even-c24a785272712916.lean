theorem sum_mod_two_of_odd_terms (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x % 2 = 1) :
    (∑ x ∈ s, f x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h' : ∀ x ∈ s, f x % 2 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have ha' : f a % 2 = 1 := h a (Finset.mem_insert_self a s)
    have ih' := ih h'
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rw [Nat.add_mod, Nat.add_mod, ha', ih']
    omega

theorem primeFactors_deriv_mod_two (M : ℕ) (hodd : Odd M)
    (hsq : Squarefree M) :
    (∑ p ∈ M.primeFactors, M / p) % 2 = M.primeFactors.card % 2 := by
  apply sum_mod_two_of_odd_terms M.primeFactors (fun p => M / p)
  intro p hp
  have hM2 : M % 2 = 1 := Nat.odd_iff.mp hodd
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hmul : p * (M / p) = M := Nat.mul_div_cancel' hdvd
  have hp2 : p % 2 = 1 := by
    rcases hprime.eq_two_or_odd with h2 | ho
    · subst h2
      obtain ⟨e, he⟩ := hdvd
      omega
    · exact ho
  have h := Nat.mul_mod p (M / p) 2
  rw [hmul, hp2] at h
  omega

theorem cycle_odd_card_even (M N : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (heven : Even N) :
    Even M.primeFactors.card := by
  have h := primeFactors_deriv_mod_two M hodd hsq
  rw [hMN] at h
  have hN2 : N % 2 = 0 := Nat.even_iff.mp heven
  rw [hN2] at h
  exact Nat.even_iff.mpr (by omega)
