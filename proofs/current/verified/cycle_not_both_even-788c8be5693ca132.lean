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

-- simp.AI include begin: even_side_derivative_odd_clean sha256=42d502a94172523e3f06eeaa410c2f38d26d921cf6aa26fbf845a8be085f8d5a
-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
theorem even_side_derivative_odd_clean (M : ℕ) (hM : 2 ≤ M) (hEven : Even M)
    (hsq : Squarefree M) : Odd (∑ p ∈ M.primeFactors, M / p) := by
  obtain ⟨u, hu⟩ := hEven
  have ha : M = 2 * u := by omega
  have huodd : Odd u := by
    rcases Nat.even_or_odd u with he | ho
    · exfalso
      obtain ⟨b, hb⟩ := he
      have h4 : 2 * 2 ∣ M := ⟨b, by omega⟩
      have h2 := hsq 2 h4
      simp at h2
    · exact ho
  have hsa : Squarefree u := by
    intro x hx
    have hd : u ∣ M := ⟨2, by rw [ha]; ring⟩
    exact hsq x (dvd_trans hx hd)
  obtain ⟨k, hk⟩ := huodd
  rcases eq_or_ne k 0 with hk0 | hk0
  · have ha1 : u = 1 := by omega
    have hM2 : M = 2 := by omega
    rw [hM2]
    have hpf2 : (2 : ℕ).primeFactors = {2} := by
      simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) Nat.prime_two
    rw [hpf2]
    norm_num
  · have ha2 : 2 ≤ u := by omega
    rw [ha, deriv_two_mul u ha2 ⟨k, hk⟩ hsa]
    exact ⟨k + (∑ q ∈ u.primeFactors, u / q), by omega⟩
-- simp.AI include end: even_side_derivative_odd_clean

theorem cycle_not_both_even (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : ¬ (Even M ∧ Even N) := by
  intro h
  have hodd := even_side_derivative_odd_clean M hM h.1 hsqM
  rw [hMN] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) h.2
