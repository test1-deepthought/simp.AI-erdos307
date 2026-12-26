import Mathlib

theorem giuga_pow_floor (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hcard : 20 ≤ M.primeFactors.card) : 3 ^ 20 ≤ M := by
  have h3 : ∀ p ∈ M.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      intro h2eq
      rw [h2eq] at hp
      have hdvd2 : 2 ∣ M := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hdvd2
      omega
    have := hpp.two_le
    omega
  have hle : 3 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := by
    have h := Finset.prod_le_prod (f := fun _ => (3 : ℕ)) (g := fun p => p)
      (fun p hp => h3 p hp)
    simpa using h
  have hdvdprod : ∏ p ∈ M.primeFactors, p ∣ M := Nat.prod_primeFactors_dvd M
  have hle2 : ∏ p ∈ M.primeFactors, p ≤ M := Nat.le_of_dvd (by omega) hdvdprod
  have hpow : 3 ^ 20 ≤ 3 ^ M.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  omega
