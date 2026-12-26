import Mathlib

theorem card_sieve_impossible_235p (p : ℕ) (hp : p.Prime) :
    ¬ ( (31 * p + 30).primeFactors.card * (30 * p)
        ≤ 30 * p * ((31 * p + 30).primeFactors.card - 1) ) := by
  intro h
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show 31 * p + 30 ≠ 1 by omega)
  have hqmem : q ∈ (31 * p + 30).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
  have hcard : 1 ≤ (31 * p + 30).primeFactors.card :=
    Finset.one_le_card.mpr ⟨q, hqmem⟩
  have hlt : (31 * p + 30).primeFactors.card - 1 < (31 * p + 30).primeFactors.card := by omega
  have h1 : 30 * p * ((31 * p + 30).primeFactors.card - 1)
      < 30 * p * (31 * p + 30).primeFactors.card :=
    Nat.mul_lt_mul_of_pos_left hlt (by nlinarith)
  have h2 : 30 * p * (31 * p + 30).primeFactors.card
      = (31 * p + 30).primeFactors.card * (30 * p) := by ring
  rw [h2] at h1
  exact absurd h (Nat.not_le.mpr h1)
