import Mathlib

-- simp.AI include begin: even_side_half_coprime_deriv sha256=a0847f51908c9fe394f033ddcbb049f38e4d138c5980fa66b21a8ca0ce041890
-- simp.AI include begin: even_side_reduced_equation sha256=ea42bae600c413ca8fdc8ffbf7d7a7316c9a64e53d9d4bb475e1728059ecb7bb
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

theorem even_side_reduced_equation (M N m : ℕ) (hM : 4 ≤ M) (hEven : Even M) (hsq : Squarefree M)
    (hm : M = 2 * m) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    N = m + 2 * (∑ r ∈ m.primeFactors, m / r) := by
  have h := even_side_odd_part_decomp_ge4 M hM hEven hsq
  obtain ⟨hodd, hsq', hsum⟩ := h
  rw [hMN] at hsum
  have hy : M / 2 = m := by omega
  rw [hy] at hsum
  exact hsum
-- simp.AI include end: even_side_reduced_equation

theorem even_side_half_coprime_deriv (M N m : ℕ) (hM4 : 4 ≤ M) (hEven : Even M)
    (hsq : Squarefree M) (hcop : Nat.Coprime M N) (hm : M = 2 * m)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    Nat.Coprime m (∑ r ∈ m.primeFactors, m / r) := by
  have hred : N = m + 2 * (∑ r ∈ m.primeFactors, m / r) :=
    even_side_reduced_equation M N m hM4 hEven hsq hm hMN
  have hmM : m ∣ M := ⟨2, by omega⟩
  have hcop_mN : Nat.Coprime m N := Nat.Coprime.coprime_dvd_left hmM hcop
  have hd1 : Nat.gcd m (∑ r ∈ m.primeFactors, m / r) ∣ m := Nat.gcd_dvd_left m _
  have hd2 : Nat.gcd m (∑ r ∈ m.primeFactors, m / r) ∣ (∑ r ∈ m.primeFactors, m / r) :=
    Nat.gcd_dvd_right m _
  have hdiv : Nat.gcd m (∑ r ∈ m.primeFactors, m / r) ∣ Nat.gcd m N := by
    apply Nat.dvd_gcd hd1
    rw [hred]
    exact dvd_add hd1 (dvd_mul_of_dvd_right hd2 2)
  rw [show Nat.gcd m N = 1 from hcop_mN] at hdiv
  exact Nat.dvd_one.mp hdiv
-- simp.AI include end: even_side_half_coprime_deriv

theorem even_side_N_coprime_deriv (M N m : ℕ) (hM4 : 4 ≤ M) (hEven : Even M)
    (hsq : Squarefree M) (hcop : Nat.Coprime M N) (hm : M = 2 * m)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    Nat.Coprime N (∑ r ∈ m.primeFactors, m / r) := by
  have hred : N = m + 2 * (∑ r ∈ m.primeFactors, m / r) :=
    even_side_reduced_equation M N m hM4 hEven hsq hm hMN
  have hS := even_side_half_coprime_deriv M N m hM4 hEven hsq hcop hm hMN
  have hg : Nat.gcd N (∑ r ∈ m.primeFactors, m / r) = 1 := by
    rw [hred, Nat.mul_comm 2 (∑ r ∈ m.primeFactors, m / r)]
    rw [Nat.gcd_add_mul_left_left]
    exact hS
  exact hg
