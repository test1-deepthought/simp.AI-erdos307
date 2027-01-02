import Mathlib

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

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

theorem even_side_recip_sum_transfer (M N m : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hm : M = 2 * m) (hodd : Odd m) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 2 / (1 + 2 * ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) := by
  have hmdvd : m ∣ M := ⟨2, by rw [hm]; ring⟩
  have hsqm : Squarefree m := hsqM.squarefree_of_dvd hmdvd
  have hm2 : 2 ≤ m := by
    have hm1 : 1 ≤ m := by omega
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · have hm1' : m = 1 := by omega
      have hM2 : M = 2 := by rw [hm, hm1']
      have htwo : (2 : ℕ).primeFactors = {2} := by
        simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) Nat.prime_two
      have hsum : (∑ p ∈ M.primeFactors, M / p) = 1 := by
        rw [hM2, htwo]; simp
      rw [hsum] at hMN
      omega
    · exact hge
  set D : ℕ := ∑ p ∈ m.primeFactors, m / p with hD
  have hNd : N = m + 2 * D := by
    have h := deriv_two_mul m hm2 hodd hsqm
    rw [← hm, hMN, ← hD] at h
    exact h
  have hNinv : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN hsqN, hNM]
  have hminv : (∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) = (D : ℚ) / m := by
    rw [inv_sum_eq_div m hm2 hsqm, hD]
  have hmq : (m : ℚ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  calc (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = (M : ℚ) / N := hNinv
    _ = 2 / (1 + 2 * ((D : ℚ) / (m : ℚ))) := by
        rw [hm, hNd]
        push_cast
        have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
        have hD0 : (0 : ℚ) ≤ (D : ℚ) := by positivity
        have hdne : (1 : ℚ) + 2 * ((D : ℚ) / (m : ℚ)) ≠ 0 := by
          have h1 : (0 : ℚ) ≤ (D : ℚ) / (m : ℚ) := div_nonneg hD0 (le_of_lt hmpos)
          positivity
        have hbne : (m : ℚ) + 2 * (D : ℚ) ≠ 0 := by positivity
        rw [div_eq_div_iff hbne hdne]
        have hDm : (m : ℚ) * ((D : ℚ) / (m : ℚ)) = (D : ℚ) := by
          field_simp
        nlinarith [hDm]
    _ = 2 / (1 + 2 * ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) := by rw [hminv]
