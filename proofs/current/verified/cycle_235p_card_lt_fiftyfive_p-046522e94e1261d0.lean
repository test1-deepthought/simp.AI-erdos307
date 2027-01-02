theorem cycle_235p_card_upper_from_cofactor_sum (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    N.primeFactors.card * N < 1680 * p ^ 2 := by
  have hT : (∑ q ∈ N.primeFactors, q) < 56 * p := by
    set S := N.primeFactors with hS
    have hks : 16 ≤ S.card := by rw [hS]; exact hcard
    set k := S.card with hk
    have aux16 : ∀ m : ℕ, m + 16 ≤ 16 * 7 ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ]
        have hstep : m + 1 + 16 ≤ 7 * (m + 16) := by omega
        calc m + 1 + 16 ≤ 7 * (m + 16) := hstep
          _ ≤ 7 * (16 * 7 ^ m) := Nat.mul_le_mul_left 7 ih
          _ = 16 * (7 ^ m * 7) := by ring
    have mbound : ∀ k : ℕ, 16 ≤ k → k * 7 ^ 15 ≤ 16 * 7 ^ (k - 1) := by
      intro k kk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 16 := ⟨k - 16, by omega⟩
      have hk1 : m + 16 - 1 = m + 15 := by omega
      rw [hk1, pow_add]
      have h := aux16 m
      calc (m + 16) * 7 ^ 15 ≤ (16 * 7 ^ m) * 7 ^ 15 := Nat.mul_le_mul_right (7 ^ 15) h
        _ = 16 * (7 ^ m * 7 ^ 15) := by ring
    have h7 : ∀ q ∈ S, 7 ≤ q := by
      intro q hq
      have hqS : q ∈ N.primeFactors := hS ▸ hq
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqS
      have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hqS
      have no_small : ∀ d : ℕ, d = 2 ∨ d = 3 ∨ d = 5 → ¬ d ∣ N := by
        intro d hd hdvd
        have hd30 : d ∣ 30 := by rcases hd with h | h | h <;> rw [h] <;> norm_num
        have hd5 : d ≤ 5 := by rcases hd with h | h | h <;> omega
        have hdpos : 0 < d := by rcases hd with h | h | h <;> omega
        have hdprime : d.Prime := by rcases hd with h | h | h <;> rw [h] <;> norm_num
        have h31 : d ∣ 31 * p := by
          have h := Nat.dvd_sub hdvd hd30
          have hN30 : N - 30 = 31 * p := by omega
          rwa [hN30] at h
        have h31prime : Nat.Prime 31 := by norm_num
        rcases hdprime.dvd_mul.mp h31 with h31d | hpd
        · have h' := (Nat.dvd_prime h31prime).mp h31d
          rcases h' with h | h <;> omega
        · have h' := (Nat.dvd_prime hp).mp hpd
          rcases h' with h | h <;> omega
      by_contra hcon
      push_neg at hcon
      have hq2 : 2 ≤ q := hqprime.two_le
      have hn4 : q ≠ 4 := by intro h; rw [h] at hqprime; norm_num at hqprime
      have hn6 : q ≠ 6 := by intro h; rw [h] at hqprime; norm_num at hqprime
      have hqset : q = 2 ∨ q = 3 ∨ q = 5 := by omega
      rcases hqset with h | h | h
      · rw [h] at hdvd; exact absurd hdvd (no_small 2 (Or.inl rfl))
      · rw [h] at hdvd; exact absurd hdvd (no_small 3 (Or.inr (Or.inl rfl)))
      · rw [h] at hdvd; exact absurd hdvd (no_small 5 (Or.inr (Or.inr rfl)))
    have key : ∀ q ∈ S, q * 7 ^ (k - 1) ≤ N := by
      intro q hq
      have hNpos : 0 < N := by omega
      have hdvdprod : ∏ r ∈ S, r ∣ N := by
        have h := Nat.prod_primeFactors_dvd N
        rwa [← hS] at h
      have hsplit : q * ∏ r ∈ S.erase q, r = ∏ r ∈ S, r := Finset.mul_prod_erase S id hq
      have hdvd : q * ∏ r ∈ S.erase q, r ∣ N := by rw [hsplit]; exact hdvdprod
      have hle : q * ∏ r ∈ S.erase q, r ≤ N := Nat.le_of_dvd hNpos hdvd
      have hcarderase : (S.erase q).card = k - 1 := by
        have h := Finset.card_erase_of_mem hq
        omega
      have hprod7 : 7 ^ (S.erase q).card ≤ ∏ r ∈ S.erase q, r := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun r hr => h7 r (Finset.mem_of_mem_erase hr))
      rw [hcarderase] at hprod7
      exact le_trans (Nat.mul_le_mul_left q hprod7) hle
    have hterm : ∀ q ∈ S, q * (k * 7 ^ 15) ≤ 16 * N := by
      intro q hq
      have hq1 := key q hq
      have hmb := mbound k hks
      calc q * (k * 7 ^ 15) ≤ q * (16 * 7 ^ (k - 1)) := Nat.mul_le_mul_left q hmb
        _ = 16 * (q * 7 ^ (k - 1)) := by ring
        _ ≤ 16 * N := Nat.mul_le_mul_left 16 hq1
    have hsum : (∑ q ∈ S, q) * (k * 7 ^ 15) ≤ k * (16 * N) := by
      rw [Finset.sum_mul]
      calc ∑ q ∈ S, q * (k * 7 ^ 15) ≤ ∑ q ∈ S, (16 * N) := Finset.sum_le_sum hterm
        _ = S.card * (16 * N) := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * (16 * N) := by rw [← hk]
    have hcancel : (∑ q ∈ S, q) * 7 ^ 15 ≤ 16 * N := by
      have hkpos : 0 < k := by omega
      have h1 : ((∑ q ∈ S, q) * 7 ^ 15) * k ≤ (16 * N) * k := by
        calc ((∑ q ∈ S, q) * 7 ^ 15) * k = (∑ q ∈ S, q) * (k * 7 ^ 15) := by ring
          _ ≤ k * (16 * N) := hsum
          _ = (16 * N) * k := by ring
      exact Nat.le_of_mul_le_mul_right h1 hkpos
    have hlt : (∑ q ∈ S, q) * 7 ^ 15 < (56 * p) * 7 ^ 15 := by
      calc (∑ q ∈ S, q) * 7 ^ 15 ≤ 16 * N := hcancel
        _ = 16 * (31 * p + 30) := by rw [hN]
        _ < (56 * p) * 7 ^ 15 := by
            have h715 : (7 : ℕ) ^ 15 = 4747561509943 := by norm_num
            rw [h715]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hdiag : N.primeFactors.card * N ≤ (∑ q ∈ N.primeFactors, q) * (∑ r ∈ N.primeFactors, N / r) := by
    have h3 : (∑ q ∈ N.primeFactors, q * (N / q)) = N.primeFactors.card * N := by
      have h : ∀ q ∈ N.primeFactors, q * (N / q) = N := by
        intro q hq
        exact Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
      rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
    rw [← h3]
    have h4 : (∑ q ∈ N.primeFactors, q) * (∑ r ∈ N.primeFactors, N / r)
        = ∑ q ∈ N.primeFactors, q * (∑ r ∈ N.primeFactors, N / r) := Finset.sum_mul ..
    rw [h4]
    apply Finset.sum_le_sum
    intro q hq
    apply Nat.mul_le_mul_left
    exact Finset.single_le_sum (f := fun r => N / r) (fun r hr => Nat.zero_le _) hq
  have hTS : (∑ q ∈ N.primeFactors, q) * (30 * p) < 1680 * p ^ 2 := by
    have hpos : 0 < 30 * p := by omega
    calc (∑ q ∈ N.primeFactors, q) * (30 * p) < (56 * p) * (30 * p) :=
          Nat.mul_lt_mul_of_pos_right hT hpos
      _ = 1680 * p ^ 2 := by ring
  exact lt_of_le_of_lt hdiag (by rw [hderiv]; exact hTS)

theorem cycle_235p_card_lt_fiftyfive_p (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    N.primeFactors.card < 55 * p := by
  have h := cycle_235p_card_upper_from_cofactor_sum p N hp hp7 hN hcard hderiv
  have hp0 : 0 < p := by omega
  have hNge : 31 * p ≤ N := by omega
  have hstep : N.primeFactors.card * (31 * p) ≤ N.primeFactors.card * N :=
    Nat.mul_le_mul_left _ hNge
  have h2 : N.primeFactors.card * 31 * p < 1680 * p * p := by
    calc N.primeFactors.card * 31 * p = N.primeFactors.card * (31 * p) := by ring
      _ ≤ N.primeFactors.card * N := hstep
      _ < 1680 * p ^ 2 := h
      _ = 1680 * p * p := by ring
  have h3 : N.primeFactors.card * 31 < 1680 * p := Nat.lt_of_mul_lt_mul_right h2
  have h4 : 1680 * p < 31 * (55 * p) := by omega
  have h5 : 31 * N.primeFactors.card < 31 * (55 * p) := by
    calc 31 * N.primeFactors.card = N.primeFactors.card * 31 := by ring
      _ < 1680 * p := h3
      _ < 31 * (55 * p) := h4
  exact (Nat.mul_lt_mul_left (by norm_num : 0 < 31)).mp h5