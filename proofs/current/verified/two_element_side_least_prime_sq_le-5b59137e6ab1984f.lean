import Mathlib

theorem two_element_side_least_prime_sq_le (M N q1 q2 r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hq1q2 : q1 ≠ q2) (hNfac : N = q1 * q2) (hMfac : M = q1 + q2)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) : r * r ≤ N := by
  have hrp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsqM
  have hmul : r * ∏ p ∈ M.primeFactors.erase r, p = M := by
    have h1 := Finset.mul_prod_erase M.primeFactors (fun p : ℕ => p) hr
    rw [hprod] at h1
    exact h1
  have hMleN : M ≤ N := by
    rw [hMfac, hNfac]
    have h1 := hq1.two_le
    have h2 := hq2.two_le
    rcases lt_or_gt_of_ne hq1q2 with hlt | hgt
    · have h3 : 3 ≤ q2 := by omega
      nlinarith
    · have h3 : 3 ≤ q1 := by omega
      nlinarith
  have hnonempty : (M.primeFactors.erase r).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hP1 : ∏ p ∈ M.primeFactors.erase r, p = 1 := by simp [hne]
    have hMr : M = r := by rw [← hmul, hP1, mul_one]
    have hpf : M.primeFactors = {r} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        have hpdv : p ∣ r := by
          rw [← hMr]
          exact Nat.dvd_of_mem_primeFactors hp
        have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
        rcases (Nat.dvd_prime hrp).mp hpdv with h1 | h2
        · exact absurd h1 hpp.ne_one
        · exact h2
      · intro hp
        rw [hp]
        exact hr
    have hsum : (∑ p ∈ M.primeFactors, M / p) = 1 := by
      rw [hpf, Finset.sum_singleton, hMr, Nat.div_self hrp.pos]
    omega
  obtain ⟨p0, hp0⟩ := hnonempty
  have hp0M : p0 ∈ M.primeFactors := Finset.mem_of_mem_erase hp0
  have hle : r ≤ p0 := hrmin p0 hp0M
  have hle1 : ∀ p ∈ M.primeFactors.erase r, 1 ≤ p := fun p hp =>
    le_of_lt (Nat.Prime.one_lt
      (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1)
  have hPge : p0 ≤ ∏ p ∈ M.primeFactors.erase r, p :=
    Finset.single_le_prod hle1 hp0
  have hMge : r * r ≤ M := by
    rw [← hmul]
    exact Nat.mul_le_mul_left r (le_trans hle hPge)
  exact le_trans hMge hMleN
