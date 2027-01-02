lemma sum_add_pow_modEq_prod_of_mod_eight (A : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (hc_odd : Odd c) (hc_lt : c < 8) (h8 : ∀ x ∈ A, f x % 8 = c) : Nat.ModEq 16 (∑ x ∈ A, f x + c ^ A.card) (A.card * c + ∏ x ∈ A, f x) := by
  classical
  have hprodZ : (∏ x ∈ A, (f x : ZMod 16)) =
      (c : ZMod 16) ^ A.card + (8 : ZMod 16) * (∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16)) := by
    revert h8
    induction A using Finset.induction_on with
    | empty =>
        intro h8
        simp
    | insert a s ha ih =>
        intro h8
        have ha8 : f a % 8 = c := h8 a (Finset.mem_insert_self a s)
        have hs8 : ∀ x ∈ s, f x % 8 = c := fun x hx => h8 x (Finset.mem_insert_of_mem hx)
        have ihs := ih hs8
        have hda : f a = c + 8 * (f a / 8) := by
          have hd := Nat.div_add_mod (f a) 8
          rw [ha8] at hd
          omega
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        rw [ihs]
        have hdaZ : (f a : ZMod 16) = (c : ZMod 16) + (8 : ZMod 16) * ((f a / 8 : ℕ) : ZMod 16) := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hda
          simpa using hcast
        obtain ⟨t, ht⟩ := (Odd.pow hc_odd : Odd (c ^ s.card))
        obtain ⟨u, hu⟩ := hc_odd
        have hcZ : (c : ZMod 16) = (2 : ZMod 16) * (u : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hu
          simpa using hcast
        have hpowZ : (c : ZMod 16) ^ s.card = (2 : ZMod 16) * (t : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) ht
          simpa using hcast
        rw [hdaZ, pow_succ, hpowZ, hcZ]
        have h16 : (16 : ZMod 16) = 0 := ZMod.natCast_self 16
        have h64 : (64 : ZMod 16) = 0 := by
          have h64eq : (64 : ZMod 16) = (4 : ZMod 16) * (16 : ZMod 16) := by ring
          rw [h64eq, h16, mul_zero]
        ring_nf
        simp [h16, h64]
  have hdecomp : ∀ x ∈ A, f x = c + 8 * (f x / 8) := by
    intro x hx
    have hd := Nat.div_add_mod (f x) 8
    rw [h8 x hx] at hd
    omega
  have hsum : (∑ x ∈ A, f x) = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
    calc
      (∑ x ∈ A, f x) = ∑ x ∈ A, (c + 8 * (f x / 8)) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hdecomp x hx
      _ = (∑ x ∈ A, c) + (∑ x ∈ A, 8 * (f x / 8)) := by rw [Finset.sum_add_distrib]
      _ = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
        rw [Finset.sum_const, Finset.mul_sum]
        simp
  have hprodNat : ((∏ x ∈ A, f x : ℕ) : ZMod 16) =
      ((c ^ A.card : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    have hcast : ((∏ x ∈ A, f x : ℕ) : ZMod 16) = ∏ x ∈ A, (f x : ZMod 16) := by
      push_cast
      rfl
    have hsumcast : ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) = ∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16) := by
      push_cast
      rfl
    rw [hcast, hsumcast, Nat.cast_pow]
    exact hprodZ
  have hsumZ : ((∑ x ∈ A, f x : ℕ) : ZMod 16) =
      ((A.card * c : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    rw [hsum]
    push_cast
    ring
  have hmain : (((∑ x ∈ A, f x + c ^ A.card : ℕ) : ZMod 16)) =
      (((A.card * c + ∏ x ∈ A, f x : ℕ) : ZMod 16)) := by
    rw [Nat.cast_add, Nat.cast_add]
    rw [hsumZ, hprodNat]
    push_cast
    ring
  exact (ZMod.natCast_eq_natCast_iff _ _ 16).mp hmain
