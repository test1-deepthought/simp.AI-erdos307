-- simp.AI include begin: prod_succ_ge_deriv sha256=4049e7339856d4d806fa48db2d42a2b0e5e29646dd837e73d0a98626da35d088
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
-- simp.AI include end: prod_succ_ge_deriv

theorem prod_succ_gt_deriv (s : Finset ℕ) (hcard : 2 ≤ s.card) (hpos : ∀ p ∈ s, 1 ≤ p) :
    (∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q) + 1 ≤ ∏ p ∈ s, (p + 1) := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  set t := s.erase a with htdef
  have ha_not : a ∉ t := by simp [t]
  have hs : insert a t = s := by simp [t, ha]
  have hpos' : ∀ p ∈ insert a t, 1 ≤ p := fun p hp => hpos p (hs ▸ hp)
  have hcard_t : 1 ≤ t.card := by
    have h1 : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem ha_not
    rw [hs] at h1
    omega
  have hprod1 : ∏ p ∈ insert a t, p = a * ∏ p ∈ t, p := Finset.prod_insert ha_not
  have hprod2 : ∏ p ∈ insert a t, (p + 1) = (a + 1) * ∏ p ∈ t, (p + 1) :=
    Finset.prod_insert ha_not
  have hsum : ∑ p ∈ insert a t, ∏ q ∈ (insert a t).erase p, q
      = (∏ q ∈ t, q) + a * ∑ p ∈ t, ∏ q ∈ t.erase p, q := by
    rw [Finset.sum_insert ha_not, Finset.erase_insert ha_not, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hap : a ≠ p := fun h => ha_not (h ▸ hp)
    rw [Finset.erase_insert_of_ne hap]
    exact Finset.prod_insert (fun h => ha_not (Finset.mem_of_mem_erase h))
  rw [← hs, hprod1, hprod2, hsum]
  set Mt := ∏ p ∈ t, p with hMt
  set Dt := ∑ p ∈ t, ∏ q ∈ t.erase p, q with hDt
  set St := ∏ p ∈ t, (p + 1) with hSt
  have hge : Mt + Dt ≤ St := prod_succ_ge_deriv t
  have hDt1 : 1 ≤ Dt := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    have h1 : ∏ q ∈ t.erase b, q ≤ Dt := by
      refine Finset.single_le_sum (f := fun p => ∏ q ∈ t.erase p, q) (fun p _ => Nat.zero_le _) hb
    have h2 : 1 ≤ ∏ q ∈ t.erase b, q := by
      refine Finset.one_le_prod ?_
      intro q hq
      exact hpos' q (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hq))
    exact le_trans h2 h1
  nlinarith [hge, hDt1]
