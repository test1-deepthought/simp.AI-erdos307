import Mathlib

-- gap bundle

-- simp.AI include begin: odd_branch_prod_dvd_and_window sha256=e47300b73abd636a05d50455019accf8f2a25dec18b2dfcd87aa1313ade0cd9c
-- odd branch bundle: dependencies first

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: odd_branch_product_dvd_two sha256=485589fff9bc9a21666d7fbe9cba1170b560442dccce8cc931b69b654959b467
/-! ## Gathered product congruence of the odd two-element branch

Each prime `p | m` divides `q2^2 + 2*(m/p)` (odd_branch_local_congruence_two), and
for squarefree `m` the product of the prime factors is `m`, so the product of the
factors is divisible by `m`.  Global constraint on the odd branch. -/

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors

-- simp.AI include begin: odd_branch_local_congruence_two sha256=32a8ff8a0cbfc183f9ed34771914d78556d99d35286ef5f45e7fa02cf023986b
/-! ## Local congruence in the odd two-element branch (coefficient 2)

With `M = q1 + q2 = 2m` (m odd squarefree) and the split `q1*q2 = m + 2*D(m)`,
every prime `p | m` divides `q2^2 + 2*(m/p)`.  This is the odd-branch analogue of
the Giuga congruence `p | M/p + 4` of the even branch. -/

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem odd_branch_local_congruence_two (m q1 q2 p : ℕ) (hsqm : Squarefree m) (hp : p ∈ m.primeFactors) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : p ∣ q2 ^ 2 + 2 * (m / p) := by
  have hD : (∑ r ∈ m.primeFactors, m / r) % p = (m / p) % p :=
    sum_div_mod_prime_of_mem_primeFactors m p hsqm hp
  have hc1 : (∑ r ∈ m.primeFactors, m / r) ≡ (m / p) [MOD p] := hD
  have hc2 : 2 * (∑ r ∈ m.primeFactors, m / r) ≡ 2 * (m / p) [MOD p] := hc1.mul_left 2
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
  have hqm : q1 * q2 ≡ 2 * (m / p) [MOD p] := by
    rw [hsplit]
    have h := Nat.ModEq.add hm0 hc2
    simpa using h
  have hsum0 : q2 ^ 2 + q1 * q2 ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hp2m : p ∣ 2 * m := dvd_mul_of_dvd_right hpm 2
    have hpqs : p ∣ q2 * (q1 + q2) := by
      rw [hMfac]
      exact dvd_mul_of_dvd_right hp2m q2
    have heq : q2 * (q1 + q2) = q2 ^ 2 + q1 * q2 := by ring
    rwa [heq] at hpqs
  have hfinal : q2 ^ 2 + 2 * (m / p) ≡ 0 [MOD p] := by
    have h1 : q2 ^ 2 + 2 * (m / p) ≡ q2 ^ 2 + q1 * q2 [MOD p] :=
      Nat.ModEq.add_left (q2 ^ 2) hqm.symm
    exact h1.trans hsum0
  exact Nat.modEq_zero_iff_dvd.mp hfinal
-- simp.AI include end: odd_branch_local_congruence_two

theorem odd_branch_product_dvd_two (m q1 q2 : ℕ) (hsqm : Squarefree m) (hprod : m = ∏ p ∈ m.primeFactors, p) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : m ∣ ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) := by
  have hterm : ∀ p ∈ m.primeFactors, p ∣ q2 ^ 2 + 2 * (m / p) := fun p hp =>
    odd_branch_local_congruence_two m q1 q2 p hsqm hp hMfac hsplit
  have key : ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) =
      (∏ p ∈ m.primeFactors, p) * ∏ p ∈ m.primeFactors, ((q2 ^ 2 + 2 * (m / p)) / p) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    exact (Nat.mul_div_cancel' (hterm p hp)).symm
  have hdiv : (∏ p ∈ m.primeFactors, p) ∣ ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) := by
    rw [key]
    exact dvd_mul_right _ _
  rw [← hprod] at hdiv
  exact hdiv
-- simp.AI include end: odd_branch_product_dvd_two

-- simp.AI include begin: odd_branch_sq_window sha256=4b736ad399adb8185b4765c74aa38c243d14ba7ac0bd610769636dd3a281324b
theorem odd_branch_sq_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 3 ≤ q1 ∧ 2 * (∑ r ∈ m.primeFactors, m / r) < m * m := by
  have h3 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hsq : q1 * q2 ≤ m * m := by
    have hZ : 4 * ((q1 : ℤ) * (q2 : ℤ)) ≤ ((q1 : ℤ) + (q2 : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((q1 : ℤ) - (q2 : ℤ))]
    have hsum : ((q1 : ℤ) + (q2 : ℤ)) = 2 * (m : ℤ) := by exact_mod_cast hMfac
    rw [hsum] at hZ
    have hZ2 : (q1 : ℤ) * (q2 : ℤ) ≤ (m : ℤ) * (m : ℤ) := by linarith [hZ]
    exact_mod_cast hZ2
  have hlt : 2 * (∑ r ∈ m.primeFactors, m / r) < 2 * (∑ r ∈ m.primeFactors, m / r) + m := by
    have : 0 < m := by omega
    omega
  have hle : 2 * (∑ r ∈ m.primeFactors, m / r) + m ≤ m * m := by
    have := hsplit
    have : m + 2 * (∑ r ∈ m.primeFactors, m / r) ≤ m * m := by
      calc m + 2 * (∑ r ∈ m.primeFactors, m / r) = q1 * q2 := hsplit.symm
        _ ≤ m * m := hsq
    omega
  exact ⟨h3, lt_of_lt_of_le hlt hle⟩
-- simp.AI include end: odd_branch_sq_window

theorem odd_branch_prod_dvd_and_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : m ∣ ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) ∧ 2 * (∑ r ∈ m.primeFactors, m / r) < m * m := by
  have hprod : m = ∏ p ∈ m.primeFactors, p := prod_primeFactors_squarefree m hsq
  have hdvd : m ∣ ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) :=
    odd_branch_product_dvd_two m q1 q2 hsq hprod hMfac hsplit
  have hwin : 3 ≤ q1 ∧ 2 * (∑ r ∈ m.primeFactors, m / r) < m * m :=
    odd_branch_sq_window m q1 q2 hm hq1 hq2 hodd1 hodd2 hMfac hsplit
  exact ⟨hdvd, hwin.2⟩
-- simp.AI include end: odd_branch_prod_dvd_and_window

-- simp.AI include begin: odd_branch_prod_upper_window_six sha256=ce8c0f67bfd132625f9e13b5850dad8c4881d05988e40f033d2174d4fe6711c5
theorem odd_branch_prod_upper_window_six (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hMfac : q1 + q2 = 2 * m) : (∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p))) ≤ (6 * m * m) ^ (m.primeFactors.card) := by
  have hq2le : q2 ≤ 2 * m := by omega
  have hnonneg : ∀ p ∈ m.primeFactors, 0 ≤ q2 ^ 2 + 2 * (m / p) := fun p hp => by positivity
  have hbound : ∀ p ∈ m.primeFactors, q2 ^ 2 + 2 * (m / p) ≤ 6 * m * m := by
    intro p hp
    have h1 : q2 ^ 2 ≤ 4 * m * m := by nlinarith [hq2le]
    have h2 : m / p ≤ m := Nat.div_le_self m p
    have h3 : 2 * (m / p) ≤ 2 * m := by omega
    have h4 : 2 * m ≤ 2 * m * m := by nlinarith [hm]
    nlinarith
  calc (∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)))
      ≤ ∏ p ∈ m.primeFactors, (6 * m * m) := Finset.prod_le_prod' hbound
    _ = (6 * m * m) ^ m.primeFactors.card := by simp
-- simp.AI include end: odd_branch_prod_upper_window_six

theorem odd_branch_prod_window_gap (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : m ≤ (∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p))) ∧ (∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p))) ≤ (6 * m * m) ^ (m.primeFactors.card) := by
  have hprod : m = ∏ p ∈ m.primeFactors, p := prod_primeFactors_squarefree m hsq
  have hdvd : m ∣ ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) :=
    odd_branch_product_dvd_two m q1 q2 hsq hprod hMfac hsplit
  have hupper : (∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p))) ≤ (6 * m * m) ^ (m.primeFactors.card) :=
    odd_branch_prod_upper_window_six m q1 q2 hm hq1 hq2 hMfac
  have hpos : 0 < ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) :=
    Finset.prod_pos (fun p hp => by
      have h1 : 1 ≤ q2 ^ 2 := by nlinarith [hq2.two_le]
      omega)
  exact ⟨Nat.le_of_dvd hpos hdvd, hupper⟩
