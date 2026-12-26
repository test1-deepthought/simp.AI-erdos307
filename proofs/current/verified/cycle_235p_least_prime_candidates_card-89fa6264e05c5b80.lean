import Mathlib

-- candidate list with hcard

-- simp.AI include begin: cycle_235p_least_prime_finite sha256=8694f89de3d66cfc699bf096a2947c908fd148247a0afe80b5ee18139abd7d75
-- finite least-prime candidate list for the 31p+30 family

-- simp.AI include begin: cycle_235p_least_prime_upper sha256=e51dee75e93a27ec89edf7725ef365c47f1fd5b592eb1be2856fc51b45ebd0a1
theorem weighted_defect_identity2 (N a : ℕ) :
    (∑ q ∈ N.primeFactors, ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ))
      = (N.primeFactors.card : ℤ) * (N : ℤ)
        - (a : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
  have h1 : ∀ q ∈ N.primeFactors,
      ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ)
        = (q : ℤ) * ((N / q : ℕ) : ℤ) - (a : ℤ) * ((N / q : ℕ) : ℤ) := by
    intro q hq
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ q ∈ N.primeFactors, (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    intro q hq
    have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  simp

theorem defect_nonneg2 (N r : ℕ) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ))
      ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have hnonneg : 0 ≤ ∑ q ∈ N.primeFactors, ((q : ℤ) - (r : ℤ)) * ((N / q : ℕ) : ℤ) := by
    apply Finset.sum_nonneg
    intro q hq
    have h1 : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hrmin q hq
    have h2 : (0 : ℤ) ≤ ((N / q : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (N / q)
    exact mul_nonneg (by linarith) h2
  have hid := weighted_defect_identity2 N r
  linarith

theorem cycle_235p_least_prime_upper (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) :
    r ≤ 34 := by
  have h := defect_nonneg2 N r hrmin
  have hcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = ((30 * p : ℕ) : ℤ) := by
    rw [← hderiv]
    push_cast
    rfl
  rw [hcast] at h
  have h1 : (r : ℤ) * (30 * (p : ℤ)) ≤ 16 * (31 * (p : ℤ) + 30) := by
    refine le_trans h ?_
    rw [hcard, hN]
    push_cast
    norm_num
  have hp7' : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
  have h2 : (0 : ℤ) < (p : ℤ) := by linarith
  nlinarith [h1, h2, hp7']
-- simp.AI include end: cycle_235p_least_prime_upper

-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem primeFactors_235p_ge_seven (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors) : 7 ≤ r := by
  have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  rw [hN] at hrd
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hn2 : ¬ (2 : ℕ) ∣ 31 * p + 30 := by
    intro h
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨c, hc⟩ := h
    omega
  have hn3 : ¬ (3 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h3p : (3 : ℕ) ∣ p := by omega
    have hpe : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
    omega
  have hn5 : ¬ (5 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h5p : (5 : ℕ) ∣ p := by omega
    have hpe : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5p).symm
    omega
  have h2 : r ≠ 2 := fun h => hn2 (by rw [h] at hrd; exact hrd)
  have h3 : r ≠ 3 := fun h => hn3 (by rw [h] at hrd; exact hrd)
  have h5 : r ≠ 5 := fun h => hn5 (by rw [h] at hrd; exact hrd)
  have h4 : r ≠ 4 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have h6 : r ≠ 6 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have hle : 2 ≤ r := hrp.two_le
  omega
-- simp.AI include end: primeFactors_235p_ge_seven

theorem cycle_235p_least_prime_finite (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) :
    r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31 := by
  have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have h7 : 7 ≤ r := primeFactors_235p_ge_seven p N r hp hp7 hN hr
  have h34 : r ≤ 34 :=
    cycle_235p_least_prime_upper p N r hp hp7 hsq hN hderiv hr hrmin hcard
  interval_cases r <;> first | (exfalso; exact absurd hrp (by decide)) | decide
-- simp.AI include end: cycle_235p_least_prime_finite

-- simp.AI include begin: cycle_235p_least_prime_not_dvd_31 sha256=a9c79da1946385081aaf5f1a13dc785f9a8a232a34e4b5ad11c4eadf296701d5
theorem cycle_235p_least_prime_not_dvd_31 (p N : ℕ) (hN : N = 31 * p + 30) : ¬ (31 ∣ N) := by
  intro h
  rw [hN] at h
  obtain ⟨k, hk⟩ := h
  have hge : p ≤ k := by omega
  have h30 : (31 : ℕ) ∣ 30 := ⟨k - p, by omega⟩
  omega
-- simp.AI include end: cycle_235p_least_prime_not_dvd_31
theorem cycle_235p_least_prime_candidates_card (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) :
    r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
  have h := cycle_235p_least_prime_finite p N r hp hp7 hsq hN hNM hr hrmin hcard
  have hdvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have h31 : r ≠ 31 := by
    intro h31
    rw [h31] at hdvd
    exact cycle_235p_least_prime_not_dvd_31 p N hN hdvd
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact absurd h h31
