import Mathlib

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

theorem cycle_235p_p_lower_bound (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hsqN : Squarefree N)
    (hcard : 16 ≤ N.primeFactors.card) : 7 ^ 16 ≤ N := by
  have key : ∀ s : Finset ℕ, (∀ r ∈ s, 7 ≤ r) → 7 ^ s.card ≤ ∏ r ∈ s, r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a t ha ih =>
      intro hs
      have h1 : 7 ≤ a := hs a (Finset.mem_insert_self a t)
      have h2 : ∀ r ∈ t, 7 ≤ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      have h3 : 7 ^ t.card ≤ ∏ r ∈ t, r := ih h2
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ,
        Nat.mul_comm (7 ^ t.card) 7]
      exact Nat.mul_le_mul h1 h3
  have hprod : 7 ^ N.primeFactors.card ≤ ∏ r ∈ N.primeFactors, r :=
    key N.primeFactors (fun r hr => primeFactors_235p_ge_seven p N r hp hp7 hN hr)
  have hNprod : ∏ r ∈ N.primeFactors, r = N := Nat.prod_primeFactors_of_squarefree hsqN
  calc 7 ^ 16 ≤ 7 ^ N.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
    _ ≤ ∏ r ∈ N.primeFactors, r := hprod
    _ = N := hNprod
