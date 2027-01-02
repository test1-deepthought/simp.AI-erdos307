theorem giuga_branch_cofactor_coprime_numerator (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hp : p ∈ M.primeFactors) :
    Nat.Coprime (M / p) (2 * M - 4) := by
  have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hMp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  have haM : M / p ∣ M := ⟨p, by rw [mul_comm, hMp]⟩
  have ha_odd : Odd (M / p) := by
    have h : Odd (p * (M / p)) := by rw [hMp]; exact hodd
    exact Nat.Odd.of_mul_right h
  have h2M4 : 2 * M - 4 = 2 * (M - 2) := by omega
  rw [h2M4]
  refine Nat.Coprime.mul_right ?_ ?_
  · rw [Nat.coprime_two_right]; exact ha_odd
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hg_dvd_a : Nat.gcd (M / p) (M - 2) ∣ M / p := Nat.gcd_dvd_left _ _
    have hg_dvd_b : Nat.gcd (M / p) (M - 2) ∣ M - 2 := Nat.gcd_dvd_right _ _
    have hg_dvd_M : Nat.gcd (M / p) (M - 2) ∣ M := dvd_trans hg_dvd_a haM
    have hsub : Nat.gcd (M / p) (M - 2) ∣ M - (M - 2) :=
      Nat.dvd_sub hg_dvd_M hg_dvd_b
    have h2 : M - (M - 2) = 2 := by omega
    rw [h2] at hsub
    obtain ⟨k, hk⟩ := hg_dvd_a
    have haodd : Odd (Nat.gcd (M / p) (M - 2)) := by
      have h : Odd (Nat.gcd (M / p) (M - 2) * k) := by
        rw [← hk]; exact ha_odd
      exact Nat.Odd.of_mul_left h
    rcases (Nat.dvd_prime Nat.prime_two).mp hsub with h1 | h2'
    · exact h1
    · rw [h2'] at haodd
      obtain ⟨j, hj⟩ := haodd
      omega
