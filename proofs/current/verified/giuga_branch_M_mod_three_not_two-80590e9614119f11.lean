theorem giuga_branch_M_mod_three_not_two (M : ℕ) (hM : 2 ≤ M) (hp : Nat.Prime (M - 2)) (hgt : 53 < M - 2) (hmod : Nat.ModEq 3 M 2) : False := by
  have h1 : M % 3 = 2 := hmod
  have hsub : M - 2 = 3 * (M / 3) := by
    have h := Nat.div_add_mod M 3
    omega
  have hdvd : 3 ∣ M - 2 := ⟨M / 3, by omega⟩
  have hcases : (3 : ℕ) = 1 ∨ (3 : ℕ) = M - 2 := (Nat.dvd_prime hp).mp hdvd
  omega
