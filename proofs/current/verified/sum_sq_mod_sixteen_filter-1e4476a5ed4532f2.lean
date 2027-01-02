import Mathlib

lemma odd_sq_mod_sixteen_class (n : ℕ) (hn : Odd n) :
    n ^ 2 % 16 = if n % 8 = 3 ∨ n % 8 = 5 then 9 else 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have hdiv := Nat.div_add_mod k 4
  interval_cases h : k % 4
  · have hkq : k = 4 * (k / 4) := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4)) + 1) % 8 = 1 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 1 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 1) + 1) % 8 = 3 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 2 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 2) + 1) % 8 = 5 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 3 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 3) + 1) % 8 = 7 := by omega
    simp [hmod]
    ring_nf
    omega

lemma sum_sq_mod_sixteen_filter (s : Finset ℕ) (hodd : ∀ n ∈ s, Odd n) :
    (∑ n ∈ s, n ^ 2) % 16 =
      (s.card + 8 * (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)).card) % 16 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haodd : Odd a := hodd a (by simp)
    have hsodd : ∀ n ∈ s, Odd n := by intro n hn; exact hodd n (by simp [hn])
    have ih' := ih hsodd
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha_sq := odd_sq_mod_sixteen_class a haodd
    have hafilt : a ∉ s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) := by
      intro hmem
      exact ha (Finset.mem_filter.mp hmem).1
    have hfilter : (Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)).card
        = (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)).card
          + (if a % 8 = 3 ∨ a % 8 = 5 then 1 else 0) := by
      by_cases hc : a % 8 = 3 ∨ a % 8 = 5
      · have hf : Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)
            = insert a (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)) := by
          simp [Finset.filter_insert, hc]
        rw [hf, Finset.card_insert_of_notMem hafilt]
        simp [hc]
      · have hf : Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)
            = s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) := by
          simp [Finset.filter_insert, hc]
        rw [hf]
        simp [hc]
    rw [hfilter]
    rw [Nat.add_mod, ha_sq, ih']
    by_cases hc : a % 8 = 3 ∨ a % 8 = 5
    · simp [hc]
      omega
    · simp [hc]
      omega
