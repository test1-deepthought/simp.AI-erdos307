import Mathlib

theorem nat_sub_mul_self_identity (N a : ℕ) : (N - a) * a = N * a - a ^ 2 := by
  rw [Nat.sub_mul, sq]

theorem sum_mul_sub_mul_le_sum_mul (s : Finset ℕ) (N : ℕ) (f : ℕ → ℕ) : (∑ x ∈ s, (N - f x) * f x) = ∑ x ∈ s, (N * f x - f x ^ 2) := by
  apply Finset.sum_congr rfl
  intro x hx
  exact nat_sub_mul_self_identity N (f x)

theorem weighted_cofactor_sum_identity_proof (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = N * (∑ p ∈ M.primeFactors, M / p) - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
  have hle : ∀ p ∈ M.primeFactors, M / p ≤ N := by
    intro p hp
    rw [← hMN]
    exact Finset.single_le_sum (fun x hx => Nat.zero_le (M / x)) hp
  calc
    ∑ p ∈ M.primeFactors, (N - M / p) * (M / p)
        = ∑ p ∈ M.primeFactors, (N * (M / p) - (M / p) ^ 2) :=
          sum_mul_sub_mul_le_sum_mul M.primeFactors N (fun p => M / p)
    _ = ∑ p ∈ M.primeFactors, N * (M / p) - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
          apply Finset.sum_tsub_distrib
          intro p hp
          have hpN : M / p ≤ N := hle p hp
          calc (M / p) ^ 2 = (M / p) * (M / p) := by ring
            _ ≤ N * (M / p) := Nat.mul_le_mul_right (M / p) hpN
    _ = N * (∑ p ∈ M.primeFactors, M / p) - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
          rw [Finset.mul_sum]

theorem cycle_weighted_cofactor_form (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = N ^ 2 - ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
  rw [weighted_cofactor_sum_identity_proof M N hM hsqM hMN, hMN, sq]

theorem cycle_weighted_sum_size_bound (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree M) (hsqN : Squarefree N) (hcop : Nat.Coprime M N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) : (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) < N ^ 2 ∧ (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = N ^ 2 - ∑ p ∈ M.primeFactors, (M / p) ^ 2 ∧ 0 < ∑ p ∈ M.primeFactors, (N - M / p) * (M / p) := by
  have hform := cycle_weighted_cofactor_form M N hM hsq hMN
  have hMne : M ≠ 1 := by omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hMne
  have hpmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
  have hdivpos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) (Nat.pos_of_ne_zero (Nat.Prime.ne_zero hp))
  have hsqpos : 0 < (M / p) ^ 2 := by positivity
  have hSpos : 0 < ∑ r ∈ M.primeFactors, (M / r) ^ 2 := by
    exact Finset.sum_pos' (fun r hr => by positivity) ⟨p, hpmem, hsqpos⟩
  have htermpos : 0 < (N - M / p) * (M / p) := by
    have hdivlt : M / p < N := lt_of_le_of_lt (Nat.div_le_self M p) hlt
    have hsubpos : 0 < N - M / p := Nat.sub_pos_of_lt hdivlt
    exact Nat.mul_pos hsubpos hdivpos
  have hsumpos : 0 < ∑ r ∈ M.primeFactors, (N - M / r) * (M / r) := by
    exact Finset.sum_pos' (fun r hr => by positivity) ⟨p, hpmem, htermpos⟩
  have hleN2 : (∑ r ∈ M.primeFactors, (M / r) ^ 2) ≤ N ^ 2 := by
    rw [hform] at hsumpos
    omega
  have hltN2 : (∑ r ∈ M.primeFactors, (N - M / r) * (M / r)) < N ^ 2 := by
    rw [hform]
    exact Nat.sub_lt_of_pos_le hSpos hleN2
  exact ⟨hltN2, hform, hsumpos⟩