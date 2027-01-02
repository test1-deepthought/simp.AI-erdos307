theorem prod_succ_ge_deriv (s : Finset ℕ) :
    (∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q) ≤ ∏ p ∈ s, (p + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hA : (∏ q ∈ (insert a s).erase a, q) = ∏ q ∈ s, q := by
      rw [Finset.erase_insert ha]
    have hB : ∀ p ∈ s, (∏ q ∈ (insert a s).erase p, q) = a * (∏ q ∈ s.erase p, q) := by
      intro p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert]
      exact fun h => ha (Finset.mem_of_mem_erase h)
    rw [hA, Finset.sum_congr rfl hB, ← Finset.mul_sum]
    have h1 : a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
        ≤ (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := by
      have hEq : a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
          + (∑ p ∈ s, ∏ q ∈ s.erase p, q)
          = (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := by ring
      calc a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
          ≤ a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
              + (∑ p ∈ s, ∏ q ∈ s.erase p, q) := Nat.le_add_right _ _
        _ = (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := hEq
    calc a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
        ≤ (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := h1
      _ ≤ (a + 1) * (∏ p ∈ s, (p + 1)) := Nat.mul_le_mul_left _ ih
