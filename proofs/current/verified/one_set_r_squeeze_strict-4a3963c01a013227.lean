theorem one_set_r_squeeze_strict (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hrP : r ∈ P) (hQne : Q.Nonempty)
    (hsp : (∑ p ∈ P, ∏ q ∈ P.erase p, q) = ∏ q ∈ Q, q) :
    ∏ p ∈ P.erase r, p < ∏ q ∈ Q, q := by
  have hqpos : ∀ q ∈ Q, 0 < q := fun q hq => (hQ q hq).pos
  have hge2 : 2 ≤ ∏ q ∈ Q, q := by
    obtain ⟨q0, hq0⟩ := hQne
    rw [← Finset.mul_prod_erase Q (fun x : ℕ => x) hq0]
    have hq0ge : 2 ≤ q0 := (hQ q0 hq0).two_le
    have hrest : 0 < ∏ q ∈ Q.erase q0, q :=
      Finset.prod_pos (fun q hq => hqpos q (Finset.mem_of_mem_erase hq))
    have h1 : 1 ≤ ∏ q ∈ Q.erase q0, q := by omega
    have hmul : 2 * 1 ≤ q0 * ∏ q ∈ Q.erase q0, q := Nat.mul_le_mul hq0ge h1
    simpa using hmul
  have hsplit : (∑ p ∈ P, ∏ q ∈ P.erase p, q)
      = (∏ q ∈ P.erase r, q) + ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q := by
    rw [← Finset.add_sum_erase P (fun p => ∏ q ∈ P.erase p, q) hrP]
  have hterm : ∀ p ∈ P.erase r, 0 < ∏ q ∈ P.erase p, q := by
    intro p hp
    exact Finset.prod_pos (fun q hq => (hP q (Finset.mem_of_mem_erase hq)).pos)
  have herase_ne : (P.erase r).Nonempty := by
    by_contra h
    have hempty : P.erase r = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have h1 : (∏ q ∈ P.erase r, q) = 1 := by rw [hempty]; simp
    have hzero : (∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q) = 0 := by rw [hempty]; simp
    rw [hsplit, hzero] at hsp
    rw [h1] at hsp
    omega
  have hpos : 0 < ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q :=
    Finset.sum_pos hterm herase_ne
  rw [hsplit] at hsp
  omega