theorem giuga_third_prime_seventeen_fifteenths (M r p q : ℕ) (hM : 12 ≤ M) (hodd : Odd M)
    (hderiv : (∑ x ∈ M.primeFactors, M / x) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hqm : q ∈ M.primeFactors)
    (hne : r ≠ p) (hr3 : 3 ≤ r) (hp5 : 5 ≤ p)
    (hthird : ∀ x ∈ M.primeFactors, x ≠ r → x ≠ p → q ≤ x)
    (hcard : 2 ≤ M.primeFactors.card) :
    17 * q ≤ 15 * (M.primeFactors.card - 2) := by
  have hsplit1 : (∑ x ∈ M.primeFactors, M / x)
      = M / r + ∑ x ∈ M.primeFactors.erase r, M / x := by
    have h := Finset.add_sum_erase M.primeFactors (fun x => M / x) hr
    exact h.symm
  have hmem : p ∈ M.primeFactors.erase r :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, hp⟩
  have hsplit2 : ∑ x ∈ M.primeFactors.erase r, M / x
      = M / p + ∑ x ∈ (M.primeFactors.erase r).erase p, M / x := by
    have h := Finset.add_sum_erase (M.primeFactors.erase r) (fun x => M / x) hmem
    exact h.symm
  have hfull : (∑ x ∈ M.primeFactors, M / x)
      = M / r + M / p + ∑ x ∈ (M.primeFactors.erase r).erase p, M / x := by
    rw [hsplit1, hsplit2, add_assoc]
  have hcard2 : ((M.primeFactors.erase r).erase p).card = M.primeFactors.card - 2 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem hr]
    omega
  have hsum : ∑ x ∈ (M.primeFactors.erase r).erase p, M / x
      ≤ (M.primeFactors.card - 2) * (M / q) := by
    calc ∑ x ∈ (M.primeFactors.erase r).erase p, M / x
        ≤ ∑ x ∈ (M.primeFactors.erase r).erase p, M / q := by
          refine Finset.sum_le_sum ?_
          intro x hx
          obtain ⟨hxp, hxr⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxr', hxmem⟩ := Finset.mem_erase.mp hxr
          exact Nat.div_le_div_left (hthird x hxmem hxr' hxp)
            (Nat.prime_of_mem_primeFactors hqm).pos
      _ = (M.primeFactors.card - 2) * (M / q) := by
          rw [Finset.sum_const, hcard2, smul_eq_mul]
  have hMr : M / r ≤ M / 3 := Nat.div_le_div_left hr3 (by norm_num)
  have hMp : M / p ≤ M / 5 := Nat.div_le_div_left hp5 (by norm_num)
  have hle : 2 * M - 4 ≤ M / 3 + M / 5 + (M.primeFactors.card - 2) * (M / q) := by
    rw [← hderiv, hfull]
    exact add_le_add (add_le_add hMr hMp) hsum
  have hmul := Nat.mul_le_mul_left (15 * q) hle
  have hdist : (15 * q) * (M / 3 + M / 5 + (M.primeFactors.card - 2) * (M / q))
      = (15 * q) * (M / 3) + (15 * q) * (M / 5)
        + (15 * q) * ((M.primeFactors.card - 2) * (M / q)) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [hdist] at hmul
  have hA1 : (15 * q) * (M / 3) ≤ 5 * q * M := by
    calc (15 * q) * (M / 3) = 5 * q * (3 * (M / 3)) := by ring
      _ ≤ 5 * q * M := Nat.mul_le_mul_left (5 * q) (Nat.mul_div_le M 3)
  have hA2 : (15 * q) * (M / 5) ≤ 3 * q * M := by
    calc (15 * q) * (M / 5) = 3 * q * (5 * (M / 5)) := by ring
      _ ≤ 3 * q * M := Nat.mul_le_mul_left (3 * q) (Nat.mul_div_le M 5)
  have hB : (15 * q) * ((M.primeFactors.card - 2) * (M / q))
      = 15 * (M.primeFactors.card - 2) * M := by
    have hdiv : M / q * q = M := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hqm)
    calc (15 * q) * ((M.primeFactors.card - 2) * (M / q))
        = 15 * (M.primeFactors.card - 2) * ((M / q) * q) := by ring
      _ = 15 * (M.primeFactors.card - 2) * M := by rw [hdiv]
  have hstep : (15 * q) * (2 * M - 4)
      ≤ 5 * q * M + 3 * q * M + 15 * (M.primeFactors.card - 2) * M := by
    have h1 := le_trans hmul (add_le_add (add_le_add hA1 hA2) (le_of_eq hB))
    exact h1
  have hL : (15 * q) * (2 * M - 4) = 30 * (M * q) - 60 * q := by
    rw [Nat.mul_sub_left_distrib]
    ring
  rw [hL] at hstep
  have hsum8 : 5 * q * M + 3 * q * M = 8 * (M * q) := by ring
  rw [hsum8] at hstep
  have h' := Nat.sub_le_iff_le_add.mp hstep
  have h22 : 22 * (M * q) ≤ 15 * (M.primeFactors.card - 2) * M + 60 * q := by
    omega
  have h60 : 60 * q ≤ 5 * (M * q) := by
    have h60le : 60 ≤ 5 * M := by omega
    calc 60 * q ≤ 5 * M * q := Nat.mul_le_mul_right q h60le
      _ = 5 * (M * q) := by ring
  have h17 : 17 * (M * q) ≤ 15 * (M.primeFactors.card - 2) * M := by
    have hmix : 17 * (M * q) + 5 * (M * q) = 22 * (M * q) := by ring
    omega
  have hrew : 17 * (M * q) = 17 * q * M := by ring
  have hpos : 0 < M := by omega
  have hfin : 17 * q * M ≤ 15 * (M.primeFactors.card - 2) * M := by
    rwa [hrew] at h17
  exact Nat.le_of_mul_le_mul_right hfin hpos
