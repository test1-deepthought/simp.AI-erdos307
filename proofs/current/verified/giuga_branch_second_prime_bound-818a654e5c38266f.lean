theorem giuga_branch_second_prime_bound (M r p : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    5 * M - 12 ≤ 3 * (M.primeFactors.card - 1) * (M / p) := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have hrne2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hsplit : (∑ q ∈ M.primeFactors, M / q)
      = M / r + ∑ q ∈ M.primeFactors.erase r, M / q := by
    have h := Finset.add_sum_erase M.primeFactors (fun q => M / q) hr
    exact h.symm
  have hsum : ∑ q ∈ M.primeFactors.erase r, M / q
      ≤ (M.primeFactors.card - 1) * (M / p) := by
    calc ∑ q ∈ M.primeFactors.erase r, M / q
        ≤ ∑ q ∈ M.primeFactors.erase r, M / p := by
          refine Finset.sum_le_sum ?_
          intro q hq
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
          exact Nat.div_le_div_left (hsecond q hmem hne) hp0
      _ = (M.primeFactors.card - 1) * (M / p) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hr, smul_eq_mul]
  have hMr : M / r ≤ M / 3 := Nat.div_le_div_left hr3 (by norm_num)
  have hle : 2 * M - 4 ≤ M / 3 + (M.primeFactors.card - 1) * (M / p) := by
    rw [← hderiv, hsplit]
    exact add_le_add hMr hsum
  have h3M : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
  have hgoal : 5 * M - 12 ≤ 3 * ((M.primeFactors.card - 1) * (M / p)) := by omega
  rw [Nat.mul_assoc]
  exact hgoal
