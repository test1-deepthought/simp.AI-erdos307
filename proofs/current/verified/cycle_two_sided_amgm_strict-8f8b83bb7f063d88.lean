-- simp.AI include begin: cycle_prime_partner_bound_direct sha256=b8bfe1df85033d79863ab5d0bbd81d7e34f4e55b56b94630ba04228b343cafcb
theorem cycle_prime_partner_bound_direct (M N q : ℕ) (hN : 2 ≤ N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) (hcard : 2 ≤ N.primeFactors.card) :
    N / q + q ≤ M := by
  have hTpos : 0 < (N.primeFactors.erase q).card := by
    rw [Finset.card_erase_of_mem hq]
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hTpos
  have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
  have hrS : r ∈ N.primeFactors := (Finset.mem_erase.mp hr).2
  have hpq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hrS
  have hq_dvd_N : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hr_dvd_N : r ∣ N := Nat.dvd_of_mem_primeFactors hrS
  have hq_dvd_div : q ∣ N / r := by
    have hN_eq : N = (N / r) * r := by
      exact (Nat.div_mul_cancel hr_dvd_N).symm
    have hq_dvd_prod : q ∣ (N / r) * r := by
      rw [← hN_eq]
      exact hq_dvd_N
    rcases (hpq.dvd_mul.mp hq_dvd_prod) with h | h
    · exact h
    · have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hpq hpr).mp h
      exact False.elim (hrne hqr.symm)
  have hleN : r ≤ N := Nat.le_of_dvd (by omega) hr_dvd_N
  have hdivpos : 0 < N / r := Nat.div_pos hleN hpr.pos
  have hqle : q ≤ N / r := Nat.le_of_dvd hdivpos hq_dvd_div
  have hsum_ge : q ≤ ∑ x ∈ N.primeFactors.erase q, N / x :=
    le_trans hqle (Finset.single_le_sum (fun x _ => Nat.zero_le (N / x)) hr)
  have hdecomp : N / q + ∑ x ∈ N.primeFactors.erase q, N / x =
      ∑ x ∈ N.primeFactors, N / x :=
    Finset.add_sum_erase N.primeFactors (fun x => N / x) hq
  rw [← hNM, ← hdecomp]
  omega
-- simp.AI include end: cycle_prime_partner_bound_direct

theorem cycle_two_sided_amgm_strict (M N : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardM : 2 ≤ M.primeFactors.card)
    (hcardN : 2 ≤ N.primeFactors.card) :
    4 * N < M ^ 2 ∧ 4 * M < N ^ 2 := by
  have key : ∀ (A B : ℕ), 2 ≤ A → Squarefree A →
      (∑ q ∈ A.primeFactors, A / q) = B →
      2 ≤ A.primeFactors.card → 4 * A < B ^ 2 := by
    intro A B hA hsq hsum hcard
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < A.primeFactors.card)
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ A := Nat.dvd_of_mem_primeFactors hq
    have hb : A / q + q ≤ B := cycle_prime_partner_bound_direct B A q hA hsum hq hcard
    have hAq : 4 * A = 4 * (q * (A / q)) := by
      rw [Nat.mul_div_cancel' hdvd]
    have hne : q ≠ A / q := by
      intro h0
      have hsqdvd : q * q ∣ A := by
        refine ⟨1, ?_⟩
        have h' : q * q = q * (A / q) := by rw [← h0]
        rw [h', Nat.mul_div_cancel' hdvd, mul_one]
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq q hqprime) hsqdvd
    have hAM' : ((4 * (q * (A / q)) : ℕ) : ℤ) < (((q + A / q) ^ 2 : ℕ) : ℤ) := by
      have hz : (q : ℤ) - (A / q : ℤ) ≠ 0 := by
        intro h
        exact hne (by exact_mod_cast (sub_eq_zero.mp h))
      push_cast
      nlinarith [sq_pos_of_ne_zero hz]
    have hAM : 4 * (q * (A / q)) < (q + A / q) ^ 2 := by
      exact_mod_cast hAM'
    have hle : q + A / q ≤ B := by omega
    have hsq2 : (q + A / q) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hle 2
    calc 4 * A = 4 * (q * (A / q)) := hAq
      _ < (q + A / q) ^ 2 := hAM
      _ ≤ B ^ 2 := hsq2
  exact ⟨key N M hN hsqN hNM hcardN, key M N hM hsqM hMN hcardM⟩
