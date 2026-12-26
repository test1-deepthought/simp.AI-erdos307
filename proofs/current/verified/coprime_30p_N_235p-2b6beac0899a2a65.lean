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

theorem coprime_30p_N_235p (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) :
    Nat.Coprime (30 * p) N := by
  have hprime30 : ∀ r : ℕ, Nat.Prime r → r ∣ 30 → r ≤ 5 := by
    intro r hr h
    have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [h30] at h
    rcases hr.dvd_mul.mp h with h' | h'
    · rcases hr.dvd_mul.mp h' with h2 | h3
      · have := (Nat.dvd_prime Nat.prime_two).mp h2
        have := hr.two_le
        omega
      · have := (Nat.dvd_prime Nat.prime_three).mp h3
        have := hr.two_le
        omega
    · have := (Nat.dvd_prime Nat.prime_five).mp h'
      have := hr.two_le
      omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hqP, hqd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨hq30, hqN⟩ := Nat.dvd_gcd_iff.mp hqd
  have hNne : N ≠ 0 := by omega
  have hge7 : 7 ≤ q :=
    primeFactors_235p_ge_seven p N q hp hp7 hN (Nat.mem_primeFactors.mpr ⟨hqP, hqN, hNne⟩)
  rcases hqP.dvd_mul.mp hq30 with h | h
  · have := hprime30 q hqP h
    omega
  · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqP hp).mp h
    have hp30 : p ∣ 30 := by
      have h1 : p ∣ N := by rw [← hqp]; exact hqN
      have h2 : p ∣ 31 * p := dvd_mul_of_dvd_right dvd_rfl 31
      have h3 : p ∣ N - 31 * p := Nat.dvd_sub h1 h2
      have h4 : N - 31 * p = 30 := by omega
      rwa [h4] at h3
    have := hprime30 p hp hp30
    omega
