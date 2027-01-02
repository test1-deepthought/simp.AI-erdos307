theorem giuga_least_prime_le_card (M p : ℕ) (h4 : 4 ≤ M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hmin : ∀ q ∈ M.primeFactors, p ≤ q) :
    p ≤ M.primeFactors.card := by
  have hsum_le : ∑ q ∈ M.primeFactors, M / q ≤ M.primeFactors.card * (M / p) := by
    calc ∑ q ∈ M.primeFactors, M / q
        ≤ ∑ _q ∈ M.primeFactors, M / p := by
          apply Finset.sum_le_sum
          intro q hq
          exact Nat.div_le_div_left (hmin q hq)
            (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_primeFactors hp) (by omega))
      _ = M.primeFactors.card * (M / p) := by simp
  have h2 : 2 * M - 4 ≤ M.primeFactors.card * (M / p) := by
    rw [← h]; exact hsum_le
  have hM_le : M ≤ M.primeFactors.card * (M / p) := by omega
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hpd : p * (M / p) = M := Nat.mul_div_cancel' hdvd
  have hMpos : 0 < M := by omega
  have hM_le' : p * (M / p) ≤ M.primeFactors.card * (M / p) := by
    calc p * (M / p) = M := hpd
      _ ≤ M.primeFactors.card * (M / p) := hM_le
  have hppos : 0 < p := Nat.pos_of_dvd_of_pos hdvd hMpos
  have hqpos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd hMpos hdvd) hppos
  exact Nat.le_of_mul_le_mul_right hM_le' hqpos
