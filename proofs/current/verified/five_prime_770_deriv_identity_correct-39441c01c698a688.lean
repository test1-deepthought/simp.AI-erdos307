theorem five_prime_770_deriv_identity_correct (q : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q) :
    (∑ p ∈ ({2, 5, 7, 11, q} : Finset ℕ), (2 * 5 * 7 * 11 * q) / p) = 719 * q + 770 := by
  have hq0 : 0 < q := hq.pos
  have h1 : (2 : ℕ) ∉ ({5, 7, 11, q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> omega
  have h2 : (5 : ℕ) ∉ ({7, 11, q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> omega
  have h3 : (7 : ℕ) ∉ ({11, q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> omega
  have h4 : (11 : ℕ) ∉ ({q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_insert h4,
    Finset.sum_singleton]
  have e2 : (2 * 5 * 7 * 11 * q) / 2 = 385 * q := by
    have hh : (2 * 5 * 7 * 11 * q) = q * 770 := by ring
    rw [hh, Nat.mul_div_assoc q (by norm_num : (2 : ℕ) ∣ 770),
      show (770 : ℕ) / 2 = 385 by norm_num]
    ring
  have e5 : (2 * 5 * 7 * 11 * q) / 5 = 154 * q := by
    have hh : (2 * 5 * 7 * 11 * q) = q * 770 := by ring
    rw [hh, Nat.mul_div_assoc q (by norm_num : (5 : ℕ) ∣ 770),
      show (770 : ℕ) / 5 = 154 by norm_num]
    ring
  have e7 : (2 * 5 * 7 * 11 * q) / 7 = 110 * q := by
    have hh : (2 * 5 * 7 * 11 * q) = q * 770 := by ring
    rw [hh, Nat.mul_div_assoc q (by norm_num : (7 : ℕ) ∣ 770),
      show (770 : ℕ) / 7 = 110 by norm_num]
    ring
  have e11 : (2 * 5 * 7 * 11 * q) / 11 = 70 * q := by
    have hh : (2 * 5 * 7 * 11 * q) = q * 770 := by ring
    rw [hh, Nat.mul_div_assoc q (by norm_num : (11 : ℕ) ∣ 770),
      show (770 : ℕ) / 11 = 70 by norm_num]
    ring
  have eq : (2 * 5 * 7 * 11 * q) / q = 770 := by
    have hh : (2 * 5 * 7 * 11 * q) = 770 * q := by ring
    rw [hh, Nat.mul_div_cancel 770 hq0]
  rw [e2, e5, e7, e11, eq]
  ring
