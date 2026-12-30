theorem crt_modEq_mul_of_coprime (M M1 m n : ℕ) (hmn : Nat.Coprime m n)
    (h1 : M % m = M1 % m) (h2 : M % n = M1 % n) :
    M % (m * n) = M1 % (m * n) := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨h1, h2⟩
