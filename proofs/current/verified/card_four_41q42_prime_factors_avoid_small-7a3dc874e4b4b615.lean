import Mathlib

theorem card_four_41q42_prime_factors_avoid_small (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hcop : Nat.Coprime (42 * q) N)
    (hcard : 16 ≤ N.primeFactors.card) :
    ∀ r ∈ N.primeFactors, 5 ≤ r ∧ r ≠ 7 ∧ r ≠ q := by
  intro r hr
  have hp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hrdvd : r ∣ N := (Nat.mem_primeFactors.mp hr).2.1
  have hndvd : ¬ (r ∣ 42 * q) := by
    intro hd
    have h1 : r ∣ Nat.gcd (42 * q) N := Nat.dvd_gcd hd hrdvd
    rw [hcop.gcd_eq_one] at h1
    have hle : r ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    have h2le := hp.two_le
    omega
  have h2 : r ≠ 2 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨21 * q, by ring⟩
  have h3 : r ≠ 3 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨14 * q, by ring⟩
  have h7 : r ≠ 7 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨6 * q, by ring⟩
  have hqr : r ≠ q := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨42, by ring⟩
  have hge : 5 ≤ r := by
    have h2le := hp.two_le
    rcases Nat.lt_or_ge r 5 with hlt | hge
    · have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · rw [h] at hp
        norm_num at hp
    · exact hge
  exact ⟨hge, h7, hqr⟩
