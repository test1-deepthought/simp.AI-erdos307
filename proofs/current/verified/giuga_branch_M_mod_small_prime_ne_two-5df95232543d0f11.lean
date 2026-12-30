theorem giuga_branch_M_mod_small_prime_ne_two
    (M q : ℕ) (hM : 2 ≤ M) (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2))
    (hgt : 53 < M - 2) (hqle : q ≤ 53) :
    M % q ≠ 2 := by
  intro hmod
  have hqpos : 0 < q := hq.pos
  have hlt : M % q < q := Nat.mod_lt M hqpos
  rw [hmod] at hlt
  have hdecomp : M = q * (M / q) + M % q := (Nat.div_add_mod M q).symm
  rw [hmod] at hdecomp
  have hsub : M - 2 = q * (M / q) := by omega
  have hdvd : q ∣ M - 2 := ⟨M / q, hsub⟩
  rcases (Nat.dvd_prime hq2).mp hdvd with h1 | h2
  · exact hq.ne_one h1
  · omega
