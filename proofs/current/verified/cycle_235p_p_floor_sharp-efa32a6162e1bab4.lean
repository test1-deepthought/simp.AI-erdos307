import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: cycle_235p_p_floor_verified sha256=322e9abccfa57987fc1a8ea1dd7542067ef57fd219225fc10d63a033c6085fed
-- simp.AI include begin: cycle_235p_seven_pow_sixteen_le sha256=34eceadd43b7fb3fc6c4ede3842504e134828a2d8ee17dbd05ad2bc6eeb9600f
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

theorem cycle_235p_seven_pow_sixteen_le (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) :
    7 ^ 16 ≤ N := by
  have hprod : ∏ q ∈ N.primeFactors, q = N := Nat.prod_primeFactors_of_squarefree hsq
  have hge : ∀ q ∈ N.primeFactors, 7 ≤ q := fun q hq =>
    primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have h1 : (7 : ℕ) ^ N.primeFactors.card ≤ ∏ q ∈ N.primeFactors, q := by
    have hstep : ∏ q ∈ N.primeFactors, (7 : ℕ) ≤ ∏ q ∈ N.primeFactors, q :=
      Finset.prod_le_prod' (fun q hq => hge q hq)
    simpa [Finset.prod_const] using hstep
  calc (7 : ℕ) ^ 16 ≤ (7 : ℕ) ^ N.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) hcard
    _ ≤ ∏ q ∈ N.primeFactors, q := h1
    _ = N := hprod
-- simp.AI include end: cycle_235p_seven_pow_sixteen_le

theorem cycle_235p_p_floor_verified (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) :
    1072030018374 ≤ p := by
  have h := cycle_235p_seven_pow_sixteen_le p N hp hp7 hsq hN hcard
  have h2 : (7 : ℕ) ^ 16 = 33232930569601 := by norm_num
  omega
-- simp.AI include end: cycle_235p_p_floor_verified


set_option autoImplicit false in
theorem cycle_235p_p_floor_sharp (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) (hge : ∀ q ∈ N.primeFactors, 7 ≤ q) : 1072030018374 ≤ p := by
  exact cycle_235p_p_floor_verified p N hp hp7 hsq hN hcard
