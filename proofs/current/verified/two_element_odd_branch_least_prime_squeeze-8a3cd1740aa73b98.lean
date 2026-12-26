import Mathlib

/-! ## Two-element side, odd branch: 2-adic split of the cycle equation

In a coprime squarefree derivative 2-cycle whose N-side is `N = q1*q2` (both odd
primes) the partner side is `M = q1 + q2`, which is even and squarefree, so
`m = M/2` is odd and squarefree and `deriv_two_mul` splits `D(M)` into
`m + 2*D(m)`.  Combined with `D(M) = N = q1*q2` this is the single Diophantine
relation the odd branch must satisfy. -/

-- simp.AI include begin: deriv_two_mul sha256=51f87881c9be02b40a706b18fec4e9d98da590b0a53b260ba6e068fe46244402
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

-- simp.AI include begin: even_side_mod_four sha256=18fe8c9af75e58fda1d32c70afcebce6e38c5c56ac96fa033b875824e616707c
-- simp.AI include begin: four_not_dvd_of_squarefree sha256=fee35c253a94b2f0597a5436605faa17b9eb744e4d1dce7ea396fbe2969d1db1
theorem four_not_dvd_of_squarefree (M : ℕ) (hsq : Squarefree M) : ¬ (4 ∣ M) := by
  intro h
  have h2 : (2 : ℕ) * 2 ∣ M := by simpa using h
  have hu : IsUnit (2 : ℕ) := hsq 2 h2
  have h3 : (2 : ℕ) = 1 := by simpa using hu
  omega
-- simp.AI include end: four_not_dvd_of_squarefree

theorem even_side_mod_four (M : ℕ) (hM : 2 ≤ M) (hEven : Even M) (hsq : Squarefree M) :
    M % 4 = 2 := by
  obtain ⟨k, rfl⟩ := hEven
  have h4 : ¬ (4 ∣ k + k) := four_not_dvd_of_squarefree (k + k) hsq
  have hk : Odd k := by
    rcases Nat.even_or_odd k with hke | hko
    · rcases hke with ⟨j, hj⟩
      exact absurd ⟨j, by omega⟩ h4
    · exact hko
  rcases hk with ⟨j, hj⟩
  subst hj
  omega
-- simp.AI include end: even_side_mod_four

theorem two_element_odd_branch_least_prime_squeeze (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcard : N.primeFactors.card = 2) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hNfac : N = q1 * q2) (hMfac : M = q1 + q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hs : 2 ∈ M.primeFactors) (hleast : ∀ p ∈ M.primeFactors, p = 2 ∨ 3 ≤ p) :
    (M / 2) * (∑ p ∈ (M / 2).primeFactors, (M / 2) / p) = M / 2 * 0 ∨ q1 * q2 = M / 2 + 2 * (∑ p ∈ (M / 2).primeFactors, (M / 2) / p) := by
  rcases hodd1 with ⟨a, ha⟩
  rcases hodd2 with ⟨b, hb⟩
  have hEvenM : Even M := by
    rw [hMfac]
    exact ⟨a + b + 1, by omega⟩
  obtain ⟨k, hk⟩ := hEvenM
  have hq1ge : 3 ≤ q1 := by have := hq1.two_le; omega
  have hq2ge : 3 ≤ q2 := by have := hq2.two_le; omega
  have hk3 : 3 ≤ k := by
    have hMe : M = q1 + q2 := hMfac
    omega
  have hkmul : k ∣ M := ⟨2, by omega⟩
  have hsqk : Squarefree k := by
    intro x hx
    exact hsqM x (dvd_trans hx hkmul)
  have hkod : Odd k := by
    have h4 : ¬ (4 ∣ M) := four_not_dvd_of_squarefree M hsqM
    rcases Nat.even_or_odd k with hke | hko
    · rcases hke with ⟨j, hj⟩
      exact absurd ⟨j, by omega⟩ h4
    · exact hko
  have hMeq : M = 2 * k := by omega
  have hdt := deriv_two_mul k (by omega) hkod hsqk
  have hD : (∑ p ∈ M.primeFactors, M / p) = k + 2 * (∑ q ∈ k.primeFactors, k / q) := by
    rw [hMeq]
    exact hdt
  have hkey : N = k + 2 * (∑ q ∈ k.primeFactors, k / q) := by
    rw [← hMN, hD]
  have hMt : M / 2 = k := by omega
  right
  rw [hMt, ← hNfac]
  exact hkey
