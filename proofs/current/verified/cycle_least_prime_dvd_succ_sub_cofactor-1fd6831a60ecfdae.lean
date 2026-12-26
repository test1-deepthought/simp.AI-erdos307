import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: cycle_side_div_aux sha256=b253ffad4df93abc72e5490e08937a4c62c766ce62be7f84867f91e1bff535df
theorem cycle_side_div_aux (M N r : ℕ) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) :
    r ∣ N - M / r ∧ M / r ≤ N := by
  have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hle : M / r ≤ N := by
    rw [← hMN]
    exact Finset.single_le_sum (f := fun p => M / p) (fun _ _ => Nat.zero_le _) hr
  have hterm : ∀ q ∈ M.primeFactors, q ≠ r → r ∣ M / q := by
    intro q hq hne
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
    have hMq : q * (M / q) = M := Nat.mul_div_cancel' hqM
    have hdvd : r ∣ q * (M / q) := by
      rw [hMq]
      exact hrM
    have hnot : ¬ r ∣ q := by
      intro h
      have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrprime hqprime).mp h
      exact hne heq.symm
    exact (hrprime.dvd_mul.mp hdvd).resolve_left hnot
  constructor
  · have herase : r ∣ ∑ q ∈ M.primeFactors.erase r, M / q := by
      apply Finset.dvd_sum
      intro q hq
      exact hterm q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1
    obtain ⟨k, hk⟩ := herase
    have hmod : N % r = (M / r) % r := by
      rw [← hMN, ← Finset.add_sum_erase M.primeFactors (fun q => M / q) hr, hk,
        Nat.mul_comm r k, Nat.add_mul_mod_self_right]
    have ha : N = r * (N / r) + N % r := (Nat.div_add_mod N r).symm
    have hb : M / r = r * ((M / r) / r) + (M / r) % r :=
      (Nat.div_add_mod (M / r) r).symm
    have hkey : N - M / r = r * (N / r) - r * ((M / r) / r) := by
      omega
    refine ⟨N / r - (M / r) / r, ?_⟩
    rw [hkey, Nat.mul_sub_left_distrib]
  · exact hle

theorem primeFactors_odd_mod_two (N q : ℕ) (hN : Odd N) (hq : q ∈ N.primeFactors) :
    q % 2 = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hqne : q ≠ 2 := by
    intro h2
    rw [h2] at hqdvd
    exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hqdvd)
  exact Nat.odd_iff.mp (hqp.odd_of_ne_two hqne)

theorem sum_odd_mod_two (s : Finset ℕ) (h : ∀ q ∈ s, q % 2 = 1) :
    (∑ q ∈ s, q) % 2 = s.card % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha1 : a % 2 = 1 := h a (Finset.mem_insert_self a t)
    have ht : ∀ q ∈ t, q % 2 = 1 := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have hih := ih ht
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega
-- simp.AI include end: cycle_side_div_aux


set_option autoImplicit false in
theorem cycle_least_prime_dvd_succ_sub_cofactor (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) : r ∣ N - M / r ∧ M / r ≤ N := by
  have localFact0 := @cycle_side_div_aux
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
