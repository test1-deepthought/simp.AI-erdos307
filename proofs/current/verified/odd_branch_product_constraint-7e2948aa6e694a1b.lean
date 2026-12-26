import Mathlib

/-! ## Cycle-ready global constraint of the odd two-element branch

In a cycle with the two-prime side N = q1*q2 and the even squarefree side
M = 2m (m odd squarefree), the cycle equation D(2m) = q1*q2 combines with
deriv_two_mul to give the split q1*q2 = m + 2*D(m), so
m | prod_{p | m} (q2^2 + 2*(m/p)). -/

-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem deriv_mul_coprime (a b : ℕ) (h : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hsa : Squarefree a) (hsb : Squarefree b) :
    (∑ p ∈ (a * b).primeFactors, (a * b) / p)
      = a * (∑ q ∈ b.primeFactors, b / q) + b * (∑ p ∈ a.primeFactors, a / p) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hdisj : Disjoint a.primeFactors b.primeFactors := h.disjoint_primeFactors
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  have h1 : ∑ q ∈ a.primeFactors, (a * b) / q
      = b * ∑ p ∈ a.primeFactors, a / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    have hstep : a * b / q = b * (a / q) := by
      rw [mul_comm a b, Nat.mul_div_assoc _ hqd]
    rw [hstep, mul_comm]
  have h2 : ∑ q ∈ b.primeFactors, (a * b) / q
      = a * ∑ q ∈ b.primeFactors, b / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ b := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.mul_div_assoc _ hqd]
  rw [hpf, Finset.sum_union hdisj, h1, h2]
  ring
-- simp.AI include end: deriv_mul_coprime

-- simp.AI include begin: deriv_two_mul sha256=51f87881c9be02b40a706b18fec4e9d98da590b0a53b260ba6e068fe46244402
theorem deriv_two_mul (a : ℕ) (ha : 2 ≤ a) (hodd : Odd a) (hsa : Squarefree a) :
    (∑ q ∈ (2 * a).primeFactors, (2 * a) / q) = a + 2 * (∑ q ∈ a.primeFactors, a / q) := by
  have hcop : Nat.Coprime 2 a := Nat.coprime_two_left.mpr hodd
  have hsq2 : Squarefree 2 := Nat.squarefree_two
  have h2 : (2 : ℕ).primeFactors = {2} := by
    simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) Nat.prime_two
  have h := deriv_mul_coprime 2 a hcop (le_refl 2) ha hsq2 hsa
  rw [h, h2]
  simp
  ring
-- simp.AI include end: deriv_two_mul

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

-- simp.AI include begin: odd_branch_product_dvd_two sha256=485589fff9bc9a21666d7fbe9cba1170b560442dccce8cc931b69b654959b467
/-! ## Gathered product congruence of the odd two-element branch

Each prime `p | m` divides `q2^2 + 2*(m/p)` (odd_branch_local_congruence_two), and
for squarefree `m` the product of the prime factors is `m`, so the product of the
factors is divisible by `m`.  Global constraint on the odd branch. -/

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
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

theorem odd_branch_product_constraint (m q1 q2 : ℕ) (hm : 2 ≤ m) (hoddm : Odd m) (hsqm : Squarefree m) (hprod : m = ∏ p ∈ m.primeFactors, p) (hMfac : q1 + q2 = 2 * m) (hNM : (∑ r ∈ (2 * m).primeFactors, (2 * m) / r) = q1 * q2) : m ∣ ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) := by
  have hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r) := by
    rw [← hNM]
    exact deriv_two_mul m hm hoddm hsqm
  exact odd_branch_product_dvd_two m q1 q2 hsqm hprod hMfac hsplit
