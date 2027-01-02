import Mathlib

-- simp.AI include begin: even_side_odd_part_decomp_ge4 sha256=ea4cd5d01a9bfd041896be9dc8c08f4c493c7f67b1f6dcfd6994b2a5fb9cabf2
-- setup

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

theorem even_side_odd_part_decomp_ge4 (M : ℕ) (hM : 4 ≤ M) (hEven : Even M) (hsq : Squarefree M) :
    Odd (M / 2) ∧ Squarefree (M / 2) ∧
      (∑ p ∈ M.primeFactors, M / p) = M / 2 + 2 * (∑ q ∈ (M / 2).primeFactors, (M / 2) / q) := by
  obtain ⟨k, rfl⟩ := hEven
  have hk2 : 2 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by ring
  have hsqk : Squarefree k := Squarefree.squarefree_of_dvd ⟨2, by ring⟩ hsq
  have hkodd : Odd k := by
    rcases Nat.even_or_odd k with hke | hko
    · rcases hke with ⟨j, hj⟩
      have h4 : (2 : ℕ) * 2 ∣ k + k := ⟨j, by omega⟩
      have hu : IsUnit (2 : ℕ) := hsq 2 h4
      have h3 : (2 : ℕ) = 1 := by simpa using hu
      omega
    · exact hko
  have hderiv := deriv_two_mul k hk2 hkodd hsqk
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiv]; exact hkodd
  · rw [hdiv]; exact hsqk
  · rw [hdiv, h2k]; exact hderiv
-- simp.AI include end: even_side_odd_part_decomp_ge4

theorem even_squarefree_deriv_ne_two_mul_sub_four (M : ℕ) (hM : 4 ≤ M) (heven : Even M) (hsq : Squarefree M) :
    (∑ p ∈ M.primeFactors, M / p) ≠ 2 * M - 4 := by
  intro heq
  obtain ⟨hodd, hsq2, hsum⟩ := even_side_odd_part_decomp_ge4 M hM heven hsq
  obtain ⟨a, ha⟩ := hodd
  have hs : (∑ p ∈ M.primeFactors, M / p) = 2 * (a + (∑ q ∈ (M / 2).primeFactors, (M / 2) / q)) + 1 := by
    rw [hsum, ha]; ring
  have ht : 2 * M - 4 = 2 * (M - 2) := by omega
  omega
