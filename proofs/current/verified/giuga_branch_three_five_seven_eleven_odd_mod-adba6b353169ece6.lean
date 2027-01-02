theorem giuga_branch_three_five_seven_eleven_odd_mod (M : ℕ) (hmod : M % 1334025 = 168630)
    (hodd : Odd M) : M % 2668050 = 1502655 := by
  have hM2 : M % 2 = 1 := Nat.odd_iff.mp hodd
  have hpair : Nat.ModEq 1334025 M 1502655 ∧ Nat.ModEq 2 M 1502655 := ⟨hmod, hM2⟩
  have hcop : Nat.Coprime 1334025 2 := by norm_num
  have hfin : Nat.ModEq (1334025 * 2) M 1502655 :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp hpair
  exact hfin
