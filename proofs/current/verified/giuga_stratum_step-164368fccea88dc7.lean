theorem giuga_stratum_step (M r L q r' : ℕ)
    (hMres : M % L = r) (hqsq : M % (q * q) = q * (q - 4))
    (hr1 : r' % L = r) (hr2 : r' % (q * q) = q * (q - 4))
    (hcop : Nat.Coprime L (q * q)) (hlt : r' < L * (q * q)) :
    M % (L * (q * q)) = r' := by
  have hm1 : M ≡ r' [MOD L] := by rw [Nat.ModEq, hMres, hr1]
  have hm2 : M ≡ r' [MOD (q * q)] := by rw [Nat.ModEq, hqsq, hr2]
  have hcomb : M % (L * (q * q)) = r' % (L * (q * q)) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
