theorem prime_prod_ge_factorial (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∏ i ∈ Finset.range s.card, (i + 2) ≤ ∏ p ∈ s, p := by
  classical
  set k := s.card with hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hs0 : s.card = 0 := by omega
    have hempty : s = ∅ := Finset.card_eq_zero.mp hs0
    simp [h0, hempty]
  let e := s.orderIsoOfFin hk.symm
  have he0 : 2 ≤ (e ⟨0, hpos⟩ : ℕ) := (hs _ (e ⟨0, hpos⟩).2).two_le
  have key : ∀ (i : ℕ) (hi : i < k), (e ⟨0, hpos⟩ : ℕ) + i ≤ (e ⟨i, hi⟩ : ℕ) := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_lt hj
      have hlt : (⟨j, hj'⟩ : Fin k) < ⟨j + 1, hj⟩ :=
        Fin.lt_def.mpr (Nat.lt_succ_self j)
      have hstep : (e ⟨j, hj'⟩ : ℕ) < (e ⟨j + 1, hj⟩ : ℕ) := e.strictMono hlt
      have hprev := ih hj'
      omega
  have hterm : ∀ i : Fin k, (i : ℕ) + 2 ≤ (e i : ℕ) := by
    intro i
    have h := key (i : ℕ) i.2
    have hR : (⟨(i : ℕ), i.2⟩ : Fin k) = i := Fin.ext rfl
    rw [hR] at h
    have h1 : (i : ℕ) + 2 ≤ (e ⟨0, hpos⟩ : ℕ) + (i : ℕ) := by omega
    exact le_trans h1 h
  have hle : ∏ i : Fin k, ((i : ℕ) + 2) ≤ ∏ i : Fin k, (e i : ℕ) := by
    apply Finset.prod_le_prod
    intro i _
    exact hterm i
  have hre : ∏ p ∈ s, p = ∏ i : Fin k, (e i : ℕ) := by
    rw [← Finset.prod_coe_sort s (fun x : ℕ => x)]
    exact Fintype.prod_equiv e.symm.toEquiv (fun x : ↥s => (x : ℕ))
      (fun i : Fin k => (e i : ℕ)) (by intro x; simp)
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => i + 2) k]
  rw [hre]
  exact hle
