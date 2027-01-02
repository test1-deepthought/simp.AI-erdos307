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

theorem giuga_second_prime_three_quarter_card (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    4 * p ≤ 3 * (M.primeFactors.card - 1) := by
  have hb := giuga_branch_second_prime_bound M r p (by omega) hodd hderiv hr hp hsecond
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hdiv : M / p * p = M := Nat.div_mul_cancel hpM
  have h1 : (5 * M - 12) * p ≤ 3 * (M.primeFactors.card - 1) * (M / p) * p :=
    Nat.mul_le_mul_right p hb
  have h2 : 3 * (M.primeFactors.card - 1) * (M / p) * p
      = 3 * (M.primeFactors.card - 1) * M := by
    rw [mul_assoc (3 * (M.primeFactors.card - 1)), hdiv]
  have h3 : (5 * M - 12) * p ≤ 3 * (M.primeFactors.card - 1) * M := by
    rw [← h2]; exact h1
  have h4 : 4 * M ≤ 5 * M - 12 := by omega
  have h5 : 4 * M * p ≤ (5 * M - 12) * p := Nat.mul_le_mul_right p h4
  have h6 : 4 * M * p ≤ 3 * (M.primeFactors.card - 1) * M := le_trans h5 h3
  have h7 : (4 * p) * M ≤ 3 * (M.primeFactors.card - 1) * M := by
    have e : (4 * p) * M = 4 * M * p := by ring
    rw [e]; exact h6
  have hMpos : 0 < M := by omega
  exact Nat.le_of_mul_le_mul_right h7 hMpos