theorem giuga_branch_M_mod_prime_ne_two (M q : ℕ) (hq : Nat.Prime q)
    (hq2 : Nat.Prime (M - 2)) (hlt : q < M - 2) : M % q ≠ 2 := by
  intro h
  have hM4 : 4 ≤ M := by have := hq2.two_le; omega
  have hdiv : q ∣ M - 2 := by
    refine ⟨M / q, ?_⟩
    have hdm := Nat.div_add_mod M q
    omega
  have hqeq : q = M - 2 := by
    rcases (Nat.dvd_prime hq2).1 hdiv with h1 | h2
    · have := hq.two_le; omega
    · exact h2
  omega
