import Mathlib

-- simp.AI include begin: two_element_side_least_prime_complement_corrected sha256=a608e07f29b4c703ad5952893d310c226e34cd435377a483222c318d9565abdd
-- simp.AI include begin: two_element_side_least_prime_not_dvd sha256=9c347e3ad1e3843d75a11ee8d14f4f670b2c70f20563ad8000d75ba645be25f9
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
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

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime

theorem two_element_side_least_prime_not_dvd (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) :
    r ∣ N - M / r ∧ Nat.Coprime r N ∧ ¬ (r ∣ M / r) := by
  have hrp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hcoprN : Nat.Coprime r N := Nat.Coprime.coprime_dvd_left hrdvd hcop
  have hcong : N % r = (M / r) % r := cycle_congruence_mod_prime M N r hsqM hMN.symm hr
  have hle : M / r ≤ N := by
    rw [← hMN]
    exact Finset.single_le_sum (f := fun p => M / p) (fun p _ => Nat.zero_le _) hr
  have hdvd : r ∣ N - M / r := (Nat.modEq_iff_dvd' hle).mp hcong.symm
  have hnot : ¬ (r ∣ M / r) := by
    intro h
    have h2 : r * r ∣ M := by
      obtain ⟨t, ht⟩ := h
      have hMd : r * (M / r) = M := Nat.mul_div_cancel' hrdvd
      rw [← hMd, ht]
      exact ⟨t, by ring⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsqM r hrp) h2
  exact ⟨hdvd, hcoprN, hnot⟩
-- simp.AI include end: two_element_side_least_prime_not_dvd

theorem two_element_side_least_prime_complement_corrected (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) :
    ∃ t : ℕ, 1 ≤ t ∧ N = M / r + r * t := by
  obtain ⟨hdvd, -, -⟩ := two_element_side_least_prime_not_dvd M N r hM hN hcop hsqM hMN hr
  have hle : M / r ≤ N := by
    rw [← hMN]
    exact Finset.single_le_sum (f := fun p => M / p) (fun p _ => Nat.zero_le _) hr
  obtain ⟨t, ht⟩ := hdvd
  have hNt : N = M / r + r * t := by omega
  refine ⟨t, ?_, hNt⟩
  by_contra hcon
  have ht0 : t = 0 := by omega
  have hNeq : N = M / r := by
    rw [ht0] at hNt
    simpa using hNt
  have hdvdMr : M / r ∣ M := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
  have hcop2 : Nat.Coprime (M / r) N := Nat.Coprime.coprime_dvd_left hdvdMr hcop
  rw [← hNeq] at hcop2
  have hN1 : N = 1 := by
    simpa [Nat.Coprime] using hcop2
  omega
-- simp.AI include end: two_element_side_least_prime_complement_corrected

theorem two_element_side_least_prime_quotient_bound (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) :
    ∃ t : ℕ, 1 ≤ t ∧ N = M / r + r * t ∧ r * t < N := by
  obtain ⟨t, ht1, hNt⟩ :=
    two_element_side_least_prime_complement_corrected M N r hM hN hcop hsqM hMN hr
  have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < M / r :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) (Nat.pos_of_dvd_of_pos hrdvd (by omega))
  exact ⟨t, ht1, hNt, by omega⟩
