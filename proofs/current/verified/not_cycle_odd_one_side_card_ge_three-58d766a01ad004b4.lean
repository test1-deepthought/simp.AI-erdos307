theorem not_cycle_odd_one_side_card_ge_three :
    ¬ (∀ M N : ℕ, 2 ≤ M → Squarefree M →
        (∑ p ∈ M.primeFactors, M / p) = N → Odd N → 3 ≤ M.primeFactors.card) := by
  intro h
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have hpf6 : Nat.primeFactors (6 : ℕ) = {2, 3} := by
    have hmul : (6 : ℕ) = 2 * 3 := by norm_num
    rw [hmul, Nat.primeFactors_mul (by norm_num) (by norm_num),
      p2.primeFactors, p3.primeFactors]
    decide
  have hsq6 : Squarefree 6 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hd
    have hle : x * x ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have h2 : 2 ≤ x := hx.two_le
    have hxle : x ≤ 2 := by
      by_contra h3
      push_neg at h3
      nlinarith
    have hx2 : x = 2 := by omega
    subst hx2
    norm_num at hd
  have hsum6 : (∑ p ∈ Nat.primeFactors (6 : ℕ), 6 / p) = 5 := by
    rw [hpf6]
    norm_num
  have h5 : Odd (5 : ℕ) := by decide
  have hge : 3 ≤ (Nat.primeFactors (6 : ℕ)).card := h 6 5 (by norm_num) hsq6 hsum6 h5
  rw [hpf6] at hge
  norm_num at hge
