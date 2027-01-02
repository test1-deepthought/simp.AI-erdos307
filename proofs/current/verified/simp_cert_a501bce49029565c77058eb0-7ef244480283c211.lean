import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1
-- simp.AI include begin: giuga_existence_implies_cycle sha256=27c4b4e10ee725552fb135f2d7834d587f3877705d031536385c8d4900b630da
theorem giuga_existence_implies_cycle (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hprime : Nat.Prime (M - 2)) (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∃ M' N : ℕ, 2 ≤ M' ∧ 2 ≤ N ∧ Nat.Coprime M' N ∧ Squarefree M' ∧ Squarefree N ∧
      (∑ p ∈ M'.primeFactors, M' / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M' := by
  have hP2 : 2 ≤ M - 2 := hprime.two_le
  have hPne0 : M - 2 ≠ 0 := hprime.ne_zero
  have hM4 : 4 ≤ M := by omega
  have hPne2 : (2 : ℕ) ≠ M - 2 := by
    intro h
    have hM4' : M = 4 := by omega
    obtain ⟨k, hk⟩ := hodd
    omega
  have hNm : 2 * M - 4 = 2 * (M - 2) := by
    rw [Nat.mul_sub_left_distrib]
  have sqprime : ∀ p : ℕ, Nat.Prime p → Squarefree p := by
    intro p hp
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · have hx2 : 2 ≤ x := hx.two_le
      have h4 : 4 ≤ x * x := by
        have := Nat.mul_le_mul hx2 hx2
        simpa using this
      omega
    · have hxd : x ∣ p := by
        rw [← h2]; exact ⟨x, rfl⟩
      rcases (Nat.dvd_prime hp).mp hxd with hx1 | hxp
      · have hx2 : 2 ≤ x := hx.two_le
        omega
      · have h1x : 1 < x := by have := hx.two_le; omega
        have hxpos : 0 < x := by omega
        have hxx : x < x * x := by
          have := (Nat.mul_lt_mul_left hxpos).mpr h1x
          simpa using this
        have hxlt : x < p := by rw [← h2]; exact hxx
        omega
  refine ⟨M, 2 * M - 4, hM, ?_, ?_, hsq, ?_, ?_, ?_⟩
  · omega
  · rw [hNm]
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_right.mpr hodd
    · exact (Nat.coprime_self_sub_right hM).mpr (Nat.coprime_two_right.mpr hodd)
  · rw [hNm, Nat.squarefree_mul_iff]
    refine ⟨?_, sqprime 2 Nat.prime_two, sqprime (M - 2) hprime⟩
    exact (Nat.coprime_primes Nat.prime_two hprime).mpr hPne2
  · exact hderiv
  · rw [hNm]
    have hpf : (2 * (M - 2)).primeFactors = {2, M - 2} := by
      rw [Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) hPne0,
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors hprime]
      ext x; simp
    rw [hpf, Finset.sum_pair hPne2]
    have hd1 : (2 * (M - 2)) / 2 = M - 2 := by
      rw [mul_comm]; exact Nat.mul_div_cancel (M - 2) (by norm_num)
    have hd2 : (2 * (M - 2)) / (M - 2) = 2 := by
      rw [mul_comm]; exact Nat.mul_div_cancel_left 2 hprime.pos
    rw [hd1, hd2]
    omega
-- simp.AI include end: giuga_existence_implies_cycle

theorem giuga_branch_exists_implies_cycle :
    (∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
      (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) →
    ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := by
  rintro ⟨M, hM, hodd, hsq, hprime, hderiv⟩
  exact giuga_existence_implies_cycle M hM hodd hsq hprime hderiv

set_option autoImplicit false in
theorem simp_cert_a501bce49029565c77058eb0 : ((∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
      (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)) → (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) := by
  intro h1
  first
    | (exact (@giuga_branch_exists_implies_cycle (@h1)))
    | (exact (@giuga_branch_exists_implies_cycle (@h1).1))
    | (exact (@giuga_branch_exists_implies_cycle (@h1).2))
    | (intros; solve_by_elim [giuga_branch_exists_implies_cycle])
    | (intros; grind only [giuga_branch_exists_implies_cycle])
