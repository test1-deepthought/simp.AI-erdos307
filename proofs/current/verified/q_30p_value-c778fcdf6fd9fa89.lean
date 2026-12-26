import Mathlib

theorem deriv_10p (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    (∑ r ∈ (10 * p).primeFactors, 10 * p / r) = 7 * p + 10 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hpf : (10 * p).primeFactors = {2, 5, p} := by
    have h10 : (10 : ℕ) = 2 * 5 := rfl
    rw [h10, Nat.primeFactors_mul (by norm_num) (Nat.Prime.ne_zero hp)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [h2.primeFactors, h5.primeFactors, hp.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ((rfl | rfl) | rfl) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hpf, Finset.sum_insert (by simp [show (2:ℕ) ≠ 5 by norm_num, show (2:ℕ) ≠ p by omega]),
    Finset.sum_insert (by simp [show (5:ℕ) ≠ p by omega]), Finset.sum_singleton]
  have h1 : 10 * p / 2 = 5 * p := by omega
  have h2' : 10 * p / 5 = 2 * p := by omega
  have h3' : 10 * p / p = 10 := Nat.mul_div_cancel 10 hp.pos
  rw [h1, h2', h3']; omega

theorem deriv_6p (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    (∑ r ∈ (6 * p).primeFactors, 6 * p / r) = 5 * p + 6 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have hpf : (6 * p).primeFactors = {2, 3, p} := by
    have h6 : (6 : ℕ) = 2 * 3 := rfl
    rw [h6, Nat.primeFactors_mul (by norm_num) (Nat.Prime.ne_zero hp)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [h2.primeFactors, h3.primeFactors, hp.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ((rfl | rfl) | rfl) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hpf, Finset.sum_insert (by simp [show (2:ℕ) ≠ 3 by norm_num, show (2:ℕ) ≠ p by omega]),
    Finset.sum_insert (by simp [show (3:ℕ) ≠ p by omega]), Finset.sum_singleton]
  have h1 : 6 * p / 2 = 3 * p := by omega
  have h2' : 6 * p / 3 = 2 * p := by omega
  have h3' : 6 * p / p = 6 := Nat.mul_div_cancel 6 hp.pos
  rw [h1, h2', h3']; omega

theorem deriv_30 : (∑ r ∈ (30 : ℕ).primeFactors, 30 / r) = 31 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have h30' : (30 : ℕ) = 2 * 3 * 5 := rfl
    rw [h30', Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [h2.primeFactors, h3.primeFactors, h5.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ((rfl | rfl) | rfl) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hpf, Finset.sum_insert (by simp [show (2:ℕ) ≠ 3 by norm_num, show (2:ℕ) ≠ 5 by norm_num]),
    Finset.sum_insert (by simp [show (3:ℕ) ≠ 5 by norm_num]), Finset.sum_singleton]
  norm_num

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
  rw [h1, h2, h3']; omega

theorem q_30p_value (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    (∑ r ∈ (30 : ℕ).primeFactors, 30 / r) *
      (∑ r ∈ (15 * p).primeFactors, 15 * p / r) *
      (∑ r ∈ (10 * p).primeFactors, 10 * p / r) *
      (∑ r ∈ (6 * p).primeFactors, 6 * p / r)
      = 31 * (8 * p + 15) * (7 * p + 10) * (5 * p + 6) := by
  rw [deriv_30, deriv_15p p hp hp7, deriv_10p p hp hp7, deriv_6p p hp hp7]