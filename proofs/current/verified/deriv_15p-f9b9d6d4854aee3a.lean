import Mathlib

theorem deriv_15p (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    (∑ r ∈ (15 * p).primeFactors, 15 * p / r) = 8 * p + 15 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hpf : (15 * p).primeFactors = {3, 5, p} := by
    have h15 : (15 : ℕ) = 3 * 5 := rfl
    rw [h15, Nat.primeFactors_mul (by norm_num) (Nat.Prime.ne_zero hp)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [h3.primeFactors, h5.primeFactors, hp.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ((rfl | rfl) | rfl) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hpf, Finset.sum_insert (by simp [show (3:ℕ) ≠ 5 by norm_num, show (3:ℕ) ≠ p by omega]),
    Finset.sum_insert (by simp [show (5:ℕ) ≠ p by omega]), Finset.sum_singleton]
  have h1 : 15 * p / 3 = 5 * p := by omega
  have h2 : 15 * p / 5 = 3 * p := by omega
  have h3' : 15 * p / p = 15 := Nat.mul_div_cancel 15 hp.pos
  rw [h1, h2, h3']
  omega