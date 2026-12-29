theorem no_235p_sum_window (T W : Finset ℕ) (M : ℕ)
    (hprime : ∀ q ∈ T, Nat.Prime q)
    (hge7 : ∀ q ∈ T, 7 ≤ q)
    (h31T : 31 ∉ T)
    (hTcard : T.card = W.card)
    (h31W : 31 ∈ W)
    (hWpos : ∀ a ∈ W, 1 ≤ a)
    (hWmax : ∀ a ∈ W, a ≤ M)
    (hWinit : ∀ b : ℕ, Nat.Prime b → 7 ≤ b → b ≤ M → b ∈ W)
    (hWsum : (30:ℚ)/31 < ∑ a ∈ W, (1:ℚ)/a)
    (hnum : (∑ a ∈ W, (1:ℚ)/a) - (30:ℚ)/31 + 900/(31*(7:ℚ)^T.card)
        < (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1))
    (hsum : (∑ q ∈ T, (1:ℚ)/q) = (30:ℚ)/31 - 900 / (31 * ((T.prod (fun x => x) : ℕ) : ℚ))) : False := by
  set P : ℕ := T.prod (fun x => x) with hPdef
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Finset.prod_pos (fun q hq => by have := hge7 q hq; omega)
  have hΔeq : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q)
      = (∑ a ∈ W, (1:ℚ)/a) - (30:ℚ)/31 + 900/(31*(P:ℚ)) := by
    rw [hsum]; ring
  have hΔsplit : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q)
      = (∑ a ∈ W \ T, (1:ℚ)/a) - (∑ b ∈ T \ W, (1:ℚ)/b) := by
    have hIA : (∑ a ∈ W, (1:ℚ)/a) = (∑ a ∈ W ∩ T, (1:ℚ)/a) + (∑ a ∈ W \ T, (1:ℚ)/a) := by
      have hdisj : Disjoint (W ∩ T) (W \ T) := by
        rw [Finset.disjoint_left]; intro x hx hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).2
      have hU : W = (W ∩ T) ∪ (W \ T) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [hU]
      rw [Finset.sum_union hdisj]
    have hIB : (∑ q ∈ T, (1:ℚ)/q) = (∑ b ∈ W ∩ T, (1:ℚ)/b) + (∑ b ∈ T \ W, (1:ℚ)/b) := by
      have hdisj : Disjoint (W ∩ T) (T \ W) := by
        rw [Finset.disjoint_left]; intro x hx hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).1
      have hU : T = (W ∩ T) ∪ (T \ W) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [hU]
      rw [Finset.sum_union hdisj]
    rw [hIA, hIB]; ring
  have hPge : (7:ℚ)^T.card ≤ (P:ℚ) := by
    have h1 : 7^T.card ≤ P := by
      rw [hPdef]
      have h2 : T.prod (fun _ : ℕ => 7) = 7^T.card := by simp
      rw [← h2]
      apply Finset.prod_le_prod
      intro x hx
      exact hge7 x hx
    exact_mod_cast h1
  have hcorr : 900/(31*(P:ℚ)) ≤ 900/(31*(7:ℚ)^T.card) := by
    have hpos1 : (0:ℚ) < 31*(7:ℚ)^T.card := by positivity
    have hle : 31*(7:ℚ)^T.card ≤ 31*(P:ℚ) := by linarith
    have h1 : (1:ℚ)/(31*(P:ℚ)) ≤ 1/(31*(7:ℚ)^T.card) := one_div_le_one_div_of_le hpos1 hle
    have h3 : (900:ℚ) * ((1:ℚ)/(31*(P:ℚ))) ≤ 900 * (1/(31*(7:ℚ)^T.card)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℚ) ≤ 900)
    calc 900/(31*(P:ℚ)) = 900 * ((1:ℚ)/(31*(P:ℚ))) := by ring
      _ ≤ 900 * (1/(31*(7:ℚ)^T.card)) := h3
      _ = 900/(31*(7:ℚ)^T.card) := by ring
  have hupper : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q) < (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1) := by
    rw [hΔeq]
    linarith [hcorr, hnum]
  have hd1 : (T \ W).card = T.card - (T ∩ W).card := by
    rw [Finset.card_sdiff, Finset.inter_comm W T]
  have hd2 : (W \ T).card = W.card - (W ∩ T).card := by
    rw [Finset.card_sdiff, Finset.inter_comm T W]
  have hkeq : (T \ W).card = (W \ T).card := by
    have h3 : (T ∩ W).card = (W ∩ T).card := by rw [Finset.inter_comm]
    omega
  set k : ℕ := (W \ T).card with hkdef
  by_cases hk0 : k = 0
  · have hΔ0 : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q) = 0 := by
      rw [hΔsplit]
      have hWT : W \ T = ∅ := Finset.card_eq_zero.mp (by rw [← hkdef]; exact hk0)
      have hTW : T \ W = ∅ := Finset.card_eq_zero.mp (by rw [hkeq]; exact hk0)
      rw [hWT, hTW]; simp
    have hpos : (0:ℚ) < (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q) := by
      rw [hΔeq]
      have h1 : (0:ℚ) < (∑ a ∈ W, (1:ℚ)/a) - (30:ℚ)/31 := by linarith [hWsum]
      have h2 : (0:ℚ) < 900/(31*(P:ℚ)) := by
        apply div_pos (by norm_num)
        positivity
      linarith
    linarith
  · have hk1 : 1 ≤ k := by omega
    have hMpos : (0:ℚ) < (M:ℚ) := by
      have h31 : 31 ≤ M := by have := hWmax 31 h31W; omega
      exact_mod_cast (by omega : 0 < M)
    have h31WT : (31:ℕ) ∈ W \ T := Finset.mem_sdiff.mpr ⟨h31W, h31T⟩
    have hSW : (∑ a ∈ W \ T, (1:ℚ)/a) = (1:ℚ)/31 + ∑ a ∈ (W \ T).erase 31, (1:ℚ)/a := by
      conv_lhs => rw [← Finset.insert_erase h31WT]
      rw [Finset.sum_insert (by simp)]
      ring
    have hRcard : ((W \ T).erase 31).card = k - 1 := by
      rw [Finset.card_erase_of_mem h31WT, ← hkdef]
    have hRbound : (∑ a ∈ (W \ T).erase 31, (1:ℚ)/a) ≥ (((W \ T).erase 31).card : ℚ)/M := by
      have hc : (∑ a ∈ (W \ T).erase 31, ((1:ℚ)/M)) ≤ (∑ a ∈ (W \ T).erase 31, (1:ℚ)/a) := by
        apply Finset.sum_le_sum
        intro a ha
        have haW : a ∈ W := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2).1
        have hpos : (0:ℚ) < (a:ℚ) := by
          have := hWpos a haW
          exact_mod_cast (by omega : 0 < a)
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast hWmax a haW)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
      exact hc
    have hRcardq : (((W \ T).erase 31).card : ℚ) = (k:ℚ) - 1 := by
      rw [hRcard]; simpa using Nat.cast_sub hk1
    have hSAlower : (1:ℚ)/31 + ((k:ℚ)-1)/M ≤ (∑ a ∈ W \ T, (1:ℚ)/a) := by
      rw [hSW, ← hRcardq]
      linarith [hRbound]
    have hSb_upper : (∑ b ∈ T \ W, (1:ℚ)/b) ≤ (k:ℚ) * ((1:ℚ)/((M:ℚ)+1)) := by
      have hc : (∑ b ∈ T \ W, (1:ℚ)/b) ≤ (∑ b ∈ T \ W, ((1:ℚ)/((M:ℚ)+1))) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
        have hbnotW : b ∉ W := (Finset.mem_sdiff.mp hb).2
        have hbge : M + 1 ≤ b := by
          by_contra hlt
          push_neg at hlt
          exact hbnotW (hWinit b (hprime b hbT) (hge7 b hbT) (by omega))
        exact one_div_le_one_div_of_le (by positivity : (0:ℚ) < ((M:ℚ)+1)) (by exact_mod_cast hbge)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
      have hkeqq : ((T \ W).card : ℚ) = (k:ℚ) := by rw [hkeq]
      rw [hkeqq] at hc
      calc (∑ b ∈ T \ W, (1:ℚ)/b) ≤ (k:ℚ) / ((M:ℚ)+1) := hc
        _ = (k:ℚ) * ((1:ℚ)/((M:ℚ)+1)) := by ring
    have harith : (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1)
        ≤ (1:ℚ)/31 + ((k:ℚ)-1)/M - (k:ℚ) * ((1:ℚ)/((M:ℚ)+1)) := by
      have hMle : (1:ℚ)/((M:ℚ)+1) ≤ (1:ℚ)/M := by
        apply one_div_le_one_div_of_le hMpos (by linarith)
      have hnn : (0:ℚ) ≤ (k:ℚ) - 1 := by
        have hkg : (1:ℚ) ≤ (k:ℚ) := by exact_mod_cast hk1
        linarith
      have hstep := mul_le_mul_of_nonneg_left hMle hnn
      have hk : (k:ℚ) * ((1:ℚ)/((M:ℚ)+1))
          = ((k:ℚ)-1) * ((1:ℚ)/((M:ℚ)+1)) + (1:ℚ)/((M:ℚ)+1) := by ring
      rw [hk]
      have hdiv : (((k:ℚ)-1) * ((1:ℚ)/((M:ℚ)+1))) = ((k:ℚ)-1)/((M:ℚ)+1) := by ring
      have hdiv2 : (((k:ℚ)-1) * ((1:ℚ)/M)) = ((k:ℚ)-1)/M := by ring
      rw [hdiv, hdiv2] at hstep
      linarith [hstep]
    have hlower : (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1)
        ≤ (∑ a ∈ W \ T, (1:ℚ)/a) - (∑ b ∈ T \ W, (1:ℚ)/b) := by
      linarith [hSAlower, hSb_upper, harith]
    rw [hΔsplit] at hupper
    linarith [hlower, hupper]
