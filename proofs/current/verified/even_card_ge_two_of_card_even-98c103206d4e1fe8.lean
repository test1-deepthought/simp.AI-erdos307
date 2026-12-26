import Mathlib

theorem even_card_ge_two_of_card_even (N : ℕ) (hN : 2 ≤ N) (hcard : Even N.primeFactors.card) : 2 ≤ N.primeFactors.card := by
  have hpos : 0 < N.primeFactors.card := by
    apply Finset.card_pos.mpr
    exact Nat.exists_prime_and_dvd (by omega : N ≠ 1) |> fun ⟨p, hp, hpd⟩ => ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  rcases hcard with ⟨k, hk⟩
  omega
