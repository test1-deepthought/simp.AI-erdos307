import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1
private lemma ccp_prime_dvd_prod_primes : ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) →
    ∀ (p : ℕ), Nat.Prime p → p ∣ ∏ q ∈ S, q → p ∈ S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro hS p hp hdvd
      simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
      exfalso
      have h2 := hp.two_le
      omega
  | insert a s ha ih =>
      intro hS p hp hdvd
      simp only [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hps
      · have hSa : Nat.Prime a := hS a (Finset.mem_insert_self a s)
        have hpeq : p = a := (Nat.prime_dvd_prime_iff_eq hp hSa).mp hpa
        rw [hpeq]
        exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem
          (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) p hp hps)

private lemma ccp_prime_not_dvd_deriv_sum (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (p : ℕ) (hp : Nat.Prime p) (hpS : p ∈ S) :
    ¬ p ∣ ∑ q ∈ S, (∏ r ∈ S, r) / q := by
  intro hdvd
  set A := ∏ r ∈ S.erase p, r with hAdef
  have hMA : (∏ r ∈ S, r) = p * A := by
    rw [hAdef]
    exact (Finset.mul_prod_erase S (fun y : ℕ => y) hpS).symm
  have hDp : (∏ r ∈ S, r) / p = A := by
    rw [hMA]
    exact Nat.mul_div_cancel_left A hp.pos
  have hcast0 : ((∑ q ∈ S, (∏ r ∈ S, r) / q : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hcast0
  have hzero : ∀ q ∈ S, q ≠ p → (((∏ r ∈ S, r) / q : ℕ) : ZMod p) = 0 := by
    intro q hq hqp
    have hqpos : 0 < q := (hS q hq).pos
    have hqdiv : q ∣ A := by
      rw [hAdef]
      exact Finset.dvd_prod_of_mem (fun y : ℕ => y) (Finset.mem_erase.mpr ⟨hqp, hq⟩)
    obtain ⟨B, hB⟩ := hqdiv
    have hMq : (∏ r ∈ S, r) = q * (p * B) := by
      rw [hMA, hB]
      ring
    have hDq : (∏ r ∈ S, r) / q = p * B := by
      rw [hMq]
      exact Nat.mul_div_cancel_left (p * B) hqpos
    exact (ZMod.natCast_eq_zero_iff _ p).mpr ⟨B, hDq⟩
  have hsum_eq : (∑ q ∈ S, (((∏ r ∈ S, r) / q : ℕ) : ZMod p))
      = (((∏ r ∈ S, r) / p : ℕ) : ZMod p) := by
    refine Finset.sum_eq_single p ?_ ?_
    · intro q hq hqp
      exact hzero q hq hqp
    · intro hnot
      exact False.elim (absurd hpS hnot)
  rw [hsum_eq, hDp] at hcast0
  have hpA : p ∣ A := (ZMod.natCast_eq_zero_iff A p).mp hcast0
  rw [hAdef] at hpA
  have hmem : p ∈ S.erase p :=
    ccp_prime_dvd_prod_primes (S.erase p) (fun q hq => hS q (Finset.mem_erase.mp hq).2) p hp hpA
  exact (Finset.mem_erase.mp hmem).1 rfl

theorem cycle_coprime_of_squarefree_cycle (M N : ℕ) (hsq : Squarefree M)
    (hM : (∑ p ∈ M.primeFactors, M / p) = N) : Nat.Coprime M N := by
  have hprM : ∀ r ∈ M.primeFactors, Nat.Prime r :=
    fun r hr => (Nat.mem_primeFactors.mp hr).1
  have hprodM : (∏ r ∈ M.primeFactors, r) = M := Nat.prod_primeFactors_of_squarefree hsq
  have hD : (∑ q ∈ M.primeFactors, (∏ r ∈ M.primeFactors, r) / q) = N := by
    rw [← hM]
    exact Finset.sum_congr rfl (fun q hq => by rw [hprodM])
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
  have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_left M N)
  have hpN : p ∣ N := dvd_trans hpg (Nat.gcd_dvd_right M N)
  have hMne0 : M ≠ 0 := by
    intro h0
    have h2 : ¬ (2 * 2) ∣ M := (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 Nat.prime_two
    exact h2 (by rw [h0]; exact dvd_zero (2 * 2))
  have hpMem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hMne0⟩
  have hnd : ¬ p ∣ (∑ q ∈ M.primeFactors, (∏ r ∈ M.primeFactors, r) / q) :=
    ccp_prime_not_dvd_deriv_sum M.primeFactors hprM p hp hpMem
  rw [← hD] at hpN
  exact hnd hpN

set_option autoImplicit false in
theorem simp_cert_ae0dc4edb6a30dd5707ae756 : ((∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hcop : Nat.Coprime M N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcard : N.primeFactors.card ≤ 4) (hmin : ∀ q ∈ N.primeFactors, 5 ≤ q), (∑ q ∈ N.primeFactors, N / q) < M)) → (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcard : N.primeFactors.card ≤ 4) (hmin : ∀ q ∈ N.primeFactors, 5 ≤ q), (∑ q ∈ N.primeFactors, N / q) < M) := by
  intro h1
  first
    | (intro discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9; exact (@h1 discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 (@cycle_coprime_of_squarefree_cycle discoveryArg0 discoveryArg1 discoveryArg4 discoveryArg6) discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9))
    | (intro discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9; exact (@h1 discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 (@cycle_coprime_of_squarefree_cycle discoveryArg0 discoveryArg1 discoveryArg4 discoveryArg6).1 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9))
    | (intro discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9; exact (@h1 discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 (@cycle_coprime_of_squarefree_cycle discoveryArg0 discoveryArg1 discoveryArg4 discoveryArg6).2 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9))
    | (intros; solve_by_elim [cycle_coprime_of_squarefree_cycle])
    | (intros; grind only [cycle_coprime_of_squarefree_cycle])
