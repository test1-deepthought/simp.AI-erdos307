theorem giuga_branch_mod_two_forces_sub_two
    (M q : ℕ) (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hmod : M % q = 2) :
    q = M - 2 := by
  have hqpos : 0 < q := hq.pos
  have hlt : M % q < q := Nat.mod_lt M hqpos
  rw [hmod] at hlt
  have hdecomp : M = q * (M / q) + M % q := (Nat.div_add_mod M q).symm
  rw [hmod] at hdecomp
  have hsub : M - 2 = q * (M / q) := by omega
  have hdvd : q ∣ M - 2 := ⟨M / q, hsub⟩
  rcases (Nat.dvd_prime hq2).mp hdvd with h1 | h2
  · exact absurd h1 hq.ne_one
  · exact h2
