theorem four_prime_cofactor_prod_lt (M N a b c d : ℕ) (hM : 2 ≤ M) (hMNlt : M < N)
    (hmul : M = a * b * c * d)
    (hda : a * (b * c * d) = M) (hdb : b * (a * c * d) = M)
    (hdc : c * (a * b * d) = M) (hdd : d * (a * b * c) = M)
    (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d) :
    (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d)) *
      (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c)) < (2 * N) ^ 4 := by
  have ha2 : 2 ≤ a := hpa.two_le
  have hb2 : 2 ≤ b := hpb.two_le
  have hc2 : 2 ≤ c := hpc.two_le
  have hd2 : 2 ≤ d := hpd.two_le
  have hwa : N + (a - 1) * (b * c * d) < 2 * N := by
    have h : (a - 1) * (b * c * d) < a * (b * c * d) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      omega
    omega
  have hwb : N + (b - 1) * (a * c * d) < 2 * N := by
    have h : (b - 1) * (a * c * d) < b * (a * c * d) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      omega
    omega
  have hwc : N + (c - 1) * (a * b * d) < 2 * N := by
    have h : (c - 1) * (a * b * d) < c * (a * b * d) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      omega
    omega
  have hwd : N + (d - 1) * (a * b * c) < 2 * N := by
    have h : (d - 1) * (a * b * c) < d * (a * b * c) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      omega
    omega
  have hA : 0 < N + (a - 1) * (b * c * d) := by omega
  have hB : 0 < N + (b - 1) * (a * c * d) := by omega
  have hC : 0 < N + (c - 1) * (a * b * d) := by omega
  have hD : 0 < N + (d - 1) * (a * b * c) := by omega
  have hN : 0 < 2 * N := by omega
  have hAB : (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d))
      < (2 * N) * (2 * N) := by
    calc (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d))
        < (2 * N) * (N + (b - 1) * (a * c * d)) :=
          Nat.mul_lt_mul_of_pos_right hwa hB
      _ < (2 * N) * (2 * N) := Nat.mul_lt_mul_of_pos_left hwb hN
  have hABC : (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d))
      * (N + (c - 1) * (a * b * d)) < (2 * N) * (2 * N) * (2 * N) := by
    calc (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d))
        * (N + (c - 1) * (a * b * d))
        < (2 * N) * (2 * N) * (N + (c - 1) * (a * b * d)) :=
          Nat.mul_lt_mul_of_pos_right hAB hC
      _ < (2 * N) * (2 * N) * (2 * N) :=
          Nat.mul_lt_mul_of_pos_left hwc (by positivity)
  have hABCD : (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d))
      * (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c))
      < (2 * N) * (2 * N) * (2 * N) * (2 * N) := by
    calc (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d))
        * (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c))
        < (2 * N) * (2 * N) * (2 * N) * (N + (d - 1) * (a * b * c)) :=
          Nat.mul_lt_mul_of_pos_right hABC hD
      _ < (2 * N) * (2 * N) * (2 * N) * (2 * N) :=
          Nat.mul_lt_mul_of_pos_left hwd (by positivity)
  have heq : (2 * N) * (2 * N) * (2 * N) * (2 * N) = (2 * N) ^ 4 := by ring
  rwa [heq] at hABCD
theorem four_prime_window_size_inequality (M N a b c d : ℕ) (hM : 2 ≤ M) (hMNlt : M < N) (hmul : M = a * b * c * d) (hda : a * (b * c * d) = M) (hdb : b * (a * c * d) = M) (hdc : c * (a * b * d) = M) (hdd : d * (a * b * c) = M) (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d) : M ∣ (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d)) * (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c)) → M < 16 * N ^ 4 := by
  intro hdiv
  have hN : 0 < N := by omega
  have hprod := four_prime_cofactor_prod_lt M N a b c d hM hMNlt hmul hda hdb hdc hdd hpa hpb hpc hpd
  have hpos : 0 < (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d)) *
      (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c)) := by positivity
  have hle : M ≤ (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d)) *
      (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c)) :=
    Nat.le_of_dvd hpos hdiv
  calc M ≤ (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d)) *
        (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c)) := hle
    _ < (2 * N) ^ 4 := hprod
    _ = 16 * N ^ 4 := by ring
