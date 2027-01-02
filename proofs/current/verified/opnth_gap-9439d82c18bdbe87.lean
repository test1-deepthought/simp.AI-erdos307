import Mathlib

set_option maxHeartbeats 1000000

/-- The `n`-th prime different from `2`, i.e. the `n`-th odd prime. -/
noncomputable def opnth (n : ℕ) : ℕ := Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) n

lemma opnth_inf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  rw [hset]
  exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)

lemma opnth_mem (n : ℕ) : Nat.Prime (opnth n) ∧ opnth n ≠ 2 :=
  Nat.nth_mem_of_infinite opnth_inf n

lemma opnth_odd (n : ℕ) : Odd (opnth n) :=
  (opnth_mem n).1.odd_of_ne_two (opnth_mem n).2

lemma opnth_strict (a b : ℕ) (h : a < b) : opnth a < opnth b :=
  (Nat.nth_lt_nth opnth_inf).mpr h

theorem opnth_gap (a i : ℕ) : opnth a + 2 * i ≤ opnth (a + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hlt : opnth (a + i) < opnth (a + (i + 1)) := by
      apply opnth_strict
      omega
    obtain ⟨u, hu⟩ := opnth_odd (a + i)
    obtain ⟨v, hv⟩ := opnth_odd (a + (i + 1))
    rw [hu, hv] at hlt
    omega
