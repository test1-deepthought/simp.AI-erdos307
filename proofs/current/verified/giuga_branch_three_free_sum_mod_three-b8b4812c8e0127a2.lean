theorem giuga_branch_three_free_sum_mod_three (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hnot3 : (3 : ℕ) ∉ M.primeFactors) (hM31 : M % 3 = 1) :
    (∑ p ∈ M.primeFactors, p) % 3 = 1 := by
  have hterm : ∀ p ∈ M.primeFactors, Nat.ModEq 3 (M / p) p := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    have h3p : Nat.Prime 3 := by norm_num
    have hp3 : p ≠ 3 := by
      intro h; exact hnot3 (h ▸ hp)
    have hne : p % 3 ≠ 0 := by
      intro h0
      have hdv : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq h3p hpp).mp hdv
      exact hp3 heq.symm
    have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
    have hp34 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hprod : (p % 3 * ((M / p) % 3)) % 3 = 1 := by
      calc
        (p % 3 * ((M / p) % 3)) % 3 = (p * (M / p)) % 3 := by
          symm
          exact Nat.mul_mod p (M / p) 3
        _ = M % 3 := by rw [hmul]
        _ = 1 := hM31
    have hb3 : (M / p) % 3 < 3 := Nat.mod_lt (M / p) (by norm_num)
    rcases hp34 with ha | ha
    · rw [ha] at hprod
      have hb' : (M / p) % 3 = 1 := by
        have e : (1 * ((M / p) % 3)) % 3 = 1 := hprod
        rw [one_mul] at e
        rwa [Nat.mod_eq_of_lt hb3] at e
      show (M / p) % 3 = p % 3
      rw [hb', ha]
    · rw [ha] at hprod
      have hb' : (M / p) % 3 = 2 := by
        rcases (show (M / p) % 3 = 0 ∨ (M / p) % 3 = 1 ∨ (M / p) % 3 = 2 by omega) with h0 | h1 | h2
        · rw [h0] at hprod; norm_num at hprod
        · rw [h1] at hprod; norm_num at hprod
        · exact h2
      show (M / p) % 3 = p % 3
      rw [hb', ha]
  have hsum := Nat.ModEq.sum hterm
  have hsum2 : (2 * M - 4) % 3 = (∑ p ∈ M.primeFactors, p) % 3 := by
    have h0 : (∑ p ∈ M.primeFactors, M / p) % 3 = (∑ p ∈ M.primeFactors, p) % 3 := by
      simpa [Nat.ModEq] using hsum
    rw [hderiv] at h0
    exact h0
  have hE : (2 * M - 4) % 3 = 1 := by omega
  rw [← hsum2]
  exact hE
