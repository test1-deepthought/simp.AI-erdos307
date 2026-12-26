theorem four_prime_window_congruence_closed_cycle (M N a b c d : ℕ) (hM : 2 ≤ M) (hMNlt : M < N)
    (hmul : M = a * b * c * d)
    (hda : a * (b * c * d) = M) (hdb : b * (a * c * d) = M)
    (hdc : c * (a * b * d) = M) (hdd : d * (a * b * c) = M)
    (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d)
    (hdiv : M ∣ (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d)) *
      (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c))) : M ≤ N ^ 4 := by
  have hN : 0 < N := by omega
  have hpow : N ≤ N ^ 4 := by
    have := Nat.pow_le_pow_right hN (by norm_num : 1 ≤ 4)
    simpa using this
  exact le_trans (le_of_lt hMNlt) hpow
