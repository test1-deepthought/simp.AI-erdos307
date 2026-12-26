theorem one_set_qmax_coprime_cofactor (Q : Finset ℕ) (qmax : ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hqmax : qmax ∈ Q) : Nat.Coprime (qmax) (∏ x ∈ Q.erase qmax, x) := by
  have hp : Nat.Prime qmax := hQ qmax hqmax
  have hlt : ∀ x ∈ Q.erase qmax, Nat.Prime x ∧ x ≠ qmax := by
    intro x hx
    have hxQ : x ∈ Q := Finset.mem_of_mem_erase hx
    have hne : x ≠ qmax := Finset.ne_of_mem_erase hx
    exact ⟨hQ x hxQ, hne⟩
  have h : ∀ x ∈ Q.erase qmax, Nat.Coprime qmax x := by
    intro x hx
    have hxp : Nat.Prime x := (hlt x hx).1
    have hxne : x ≠ qmax := (hlt x hx).2
    exact (Nat.coprime_primes hp hxp).2 (fun he => hxne he.symm)
  exact Nat.Coprime.prod_right h
