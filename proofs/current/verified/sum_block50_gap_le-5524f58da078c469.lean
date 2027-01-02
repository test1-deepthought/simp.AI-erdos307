import Mathlib

set_option maxHeartbeats 1000000

-- simp.AI include begin: opnth_gap sha256=9439d82c18bdbe87a7a138f2e5ccb714b53bf378ecf223dd2a95e22adc265500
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
-- simp.AI include end: opnth_gap
lemma sum_range_block (f : ℕ → ℚ) (L k : ℕ) :
    ∑ i ∈ Finset.range (k * L), f i
      = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range L, f (j * L + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sum_block50_gap_le (a : ℕ) :
    ∑ i ∈ Finset.range 50, ((opnth (a + i) : ℕ) : ℚ)⁻¹
      ≤ ∑ k ∈ Finset.range 5, 10 / ((opnth a + 20 * k : ℕ) : ℚ) := by
  have h50 : (50 : ℕ) = 5 * 10 := by norm_num
  rw [h50, sum_range_block (fun i => ((opnth (a + i) : ℕ) : ℚ)⁻¹) 10 5]
  apply Finset.sum_le_sum
  intro k hk
  have hkc : k < 5 := Finset.mem_range.mp hk
  have h3 : 3 ≤ opnth a := by
    have h1 := (opnth_mem a).1.two_le
    have h2 := (opnth_mem a).2
    omega
  have hpos : (0 : ℚ) < ((opnth a + 20 * k : ℕ) : ℚ) := by
    have : 0 < opnth a + 20 * k := by omega
    exact_mod_cast this
  have hstep : ∀ i ∈ Finset.range 10,
      ((opnth (a + (k * 10 + i)) : ℕ) : ℚ)⁻¹ ≤ ((opnth a + 20 * k : ℕ) : ℚ)⁻¹ := by
    intro i hi
    have hi10 : i < 10 := Finset.mem_range.mp hi
    have hgap := opnth_gap a (k * 10 + i)
    have hle : opnth a + 20 * k ≤ opnth (a + (k * 10 + i)) := by omega
    simpa [one_div] using
      (one_div_le_one_div_of_le hpos (by exact_mod_cast hle : ((opnth a + 20 * k : ℕ) : ℚ)
        ≤ ((opnth (a + (k * 10 + i)) : ℕ) : ℚ)))
  calc ∑ i ∈ Finset.range 10, ((opnth (a + (k * 10 + i)) : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 10, ((opnth a + 20 * k : ℕ) : ℚ)⁻¹ := Finset.sum_le_sum hstep
    _ = 10 / ((opnth a + 20 * k : ℕ) : ℚ) := by
        rw [Finset.sum_const, Finset.card_range]
        simp [smul_eq_mul, div_eq_mul_inv]
