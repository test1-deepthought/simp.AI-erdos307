import Mathlib

theorem no_two_element_side_cycle_even_all_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2)
    (hall : ∀ q ∈ N.primeFactors, q = 2) : False := by
  have hsub : N.primeFactors ⊆ ({2} : Finset ℕ) := by
    intro q hq
    simp only [Finset.mem_singleton]
    exact hall q hq
  have hle : N.primeFactors.card ≤ 1 := by
    calc N.primeFactors.card ≤ ({2} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := by simp
  omega
