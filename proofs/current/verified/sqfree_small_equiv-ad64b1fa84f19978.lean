import Mathlib

theorem sqfree_small_equiv : ∀ n : ℕ, 2 ≤ n → n ≤ 2000 →
    (Nat.Prime n ∨ (∀ k : ℕ, 2 ≤ k → k ^ 2 ≤ n → k ^ 2 ∣ n → False)) → Squarefree n := by
  intro n hn hle h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hp2 : 2 ≤ p := hp.two_le
  have hpp : p * p ∣ n := by simpa [pow_two] using hdiv
  have hdiv2 : p ^ 2 ∣ n := by simpa [pow_two] using hpp
  have hle2' : p * p ≤ n := Nat.le_of_dvd (by omega : 0 < n) hpp
  have hle2 : p ^ 2 ≤ n := by simpa [pow_two] using hle2'
  rcases h with hprime | hno
  · have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
    have hpne1 : p ≠ 1 := by omega
    have hpeq : p = n := by
      rcases hprime.eq_one_or_self_of_dvd p hpn with h1 | h2
      · contradiction
      · exact h2
    subst hpeq
    nlinarith
  · exact hno p hp2 hle2 hdiv2