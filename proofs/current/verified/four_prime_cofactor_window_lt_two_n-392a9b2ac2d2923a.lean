theorem four_prime_cofactor_window_lt_two_n (M N a b c d : ℕ) (hM : 2 ≤ M) (hMNlt : M < N)
    (hmul : M = a * b * c * d)
    (hda : a * (b * c * d) = M) (hdb : b * (a * c * d) = M)
    (hdc : c * (a * b * d) = M) (hdd : d * (a * b * c) = M)
    (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d) :
    N + (a - 1) * (b * c * d) < 2 * N ∧
    N + (b - 1) * (a * c * d) < 2 * N ∧
    N + (c - 1) * (a * b * d) < 2 * N ∧
    N + (d - 1) * (a * b * c) < 2 * N := by
  have ha2 : 2 ≤ a := hpa.two_le
  have hb2 : 2 ≤ b := hpb.two_le
  have hc2 : 2 ≤ c := hpc.two_le
  have hd2 : 2 ≤ d := hpd.two_le
  have ha : (a - 1) * (b * c * d) < a * (b * c * d) := by
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    omega
  have hb : (b - 1) * (a * c * d) < b * (a * c * d) := by
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    omega
  have hc : (c - 1) * (a * b * d) < c * (a * b * d) := by
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    omega
  have hd : (d - 1) * (a * b * c) < d * (a * b * c) := by
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩
