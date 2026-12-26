import Mathlib

-- simp.AI include begin: odd_prime_sum_mod_two sha256=c366e3ad2b16b62c9bf285a8a228d70b1deac28935cee4a54c7bfcadebe6749b
theorem odd_prime_sum_mod_two (N : ℕ) (hN : Odd N) :
    (∑ q ∈ N.primeFactors, q) % 2 = N.primeFactors.card % 2 := by
  have h : ∀ q ∈ N.primeFactors, q % 2 = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hqne : q ≠ 2 := by
      intro h2
      rw [h2] at hqdvd
      exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hqdvd)
    exact Nat.odd_iff.mp (hqp.odd_of_ne_two hqne)
  have key : ∀ s : Finset ℕ, (∀ q ∈ s, q % 2 = 1) → (∑ q ∈ s, q) % 2 = s.card % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hs
      have ha1 : a % 2 = 1 := hs a (Finset.mem_insert_self a t)
      have ht : ∀ q ∈ t, q % 2 = 1 := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hih : (∑ q ∈ t, q) % 2 = t.card % 2 := ih ht
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega
  exact key N.primeFactors h
-- simp.AI include end: odd_prime_sum_mod_two

-- simp.AI include begin: cycle_odd_prime_sum_parity sha256=72d61b05eaa6a852cc49c6d753a5d58e6ff29c329f5bd01fc2c65a85208b83fd
-- simp.AI include begin: odd_prime_sum_mod_two sha256=c366e3ad2b16b62c9bf285a8a228d70b1deac28935cee4a54c7bfcadebe6749b
theorem cycle_odd_prime_sum_parity (M : ℕ) (hM : Odd M) :
    Nat.ModEq 2 (∑ p ∈ M.primeFactors, p) M.primeFactors.card :=
  odd_prime_sum_mod_two M hM
-- simp.AI include end: cycle_odd_prime_sum_parity

theorem cycle_odd_sum_odd (M : ℕ) (hM : Odd M) (hcardodd : Odd M.primeFactors.card) :
    Odd (∑ p ∈ M.primeFactors, p) := by
  rw [Nat.odd_iff]
  have h : (∑ p ∈ M.primeFactors, p) % 2 = M.primeFactors.card % 2 :=
    cycle_odd_prime_sum_parity M hM
  rw [h]
  exact Nat.odd_iff.mp hcardodd
