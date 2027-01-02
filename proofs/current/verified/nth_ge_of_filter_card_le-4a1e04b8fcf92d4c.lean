theorem nth_ge_of_filter_card_le (f : ℕ → Prop) [DecidablePred f]
    (hinf : (Set.ofPred f).Infinite) (B i : ℕ)
    (hcard : ((Finset.range (B + 1)).filter f).card ≤ i) :
    B < Nat.nth f i := by
  by_contra hcon
  have hle : Nat.nth f i ≤ B := by omega
  have hsub : (Finset.range (i + 1)).image (fun j => Nat.nth f j)
      ⊆ (Finset.range (B + 1)).filter f := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjle : j ≤ i := by
      have := Finset.mem_range.mp hj
      omega
    have hmono : Nat.nth f j ≤ Nat.nth f i := Nat.nth_monotone hinf hjle
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.nth_mem_of_infinite hinf j⟩
  have hinj : Function.Injective (fun j : ℕ => Nat.nth f j) :=
    (Nat.nth_strictMono hinf).injective
  have hc : ((Finset.range (i + 1)).image (fun j => Nat.nth f j)).card = i + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle2 := Finset.card_le_card hsub
  omega
