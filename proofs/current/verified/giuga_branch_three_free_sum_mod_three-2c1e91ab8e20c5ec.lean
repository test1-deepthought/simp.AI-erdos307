-- simp.AI include begin: giuga_sum_div_mul_prime sha256=7f3fc6838f67738d4848f237e92f0eee56f2fa6984395f1defc35c165b0dfcb0
theorem giuga_sum_div_mul_prime (m q : ℕ) (hq : Nat.Prime q) (hcop : Nat.Coprime m q) :
    (∑ p ∈ (m * q).primeFactors, (m * q) / p) = m + q * (∑ p ∈ m.primeFactors, m / p) := by
  have hndvd : ¬ q ∣ m := by
    intro hd
    have h2 : q ∣ 1 := by
      have hg : q ∣ Nat.gcd m q := Nat.dvd_gcd hd (dvd_refl q)
      rw [hcop] at hg
      exact hg
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have hmne : m ≠ 0 := by
    intro hm0
    exact hndvd (hm0 ▸ dvd_zero q)
  have hqne : q ≠ 0 := hq.ne_zero
  have hqnot : q ∉ m.primeFactors := by
    intro hmem
    have hd : q ∣ m := by
      have h := Nat.mem_primeFactors.mp hmem
      tauto
    exact hndvd hd
  have hpf : (m * q).primeFactors = m.primeFactors ∪ {q} := by
    rw [Nat.primeFactors_mul hmne hqne, Nat.Prime.primeFactors hq]
  rw [hpf, Finset.sum_union (Finset.disjoint_singleton_right.mpr hqnot), Finset.sum_singleton]
  have hsing : m * q / q = m := by
    rw [Nat.mul_comm m q]
    exact Nat.mul_div_right m hq.pos
  have hkey : ∑ p ∈ m.primeFactors, m * q / p = q * ∑ p ∈ m.primeFactors, m / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p ∣ m := by
      have h := Nat.mem_primeFactors.mp hp
      tauto
    calc m * q / p = q * m / p := by rw [Nat.mul_comm m q]
      _ = q * (m / p) := Nat.mul_div_assoc q hpd
  rw [hsing, hkey]
  ring
-- simp.AI include end: giuga_sum_div_mul_prime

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
