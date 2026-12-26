theorem three_prime_side_partner_squarefree (M N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3) (hNfac : N = q1 * q2 * q3) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : Squarefree M := by
  have hq1pf : q1.primeFactors = ({q1} : Finset ℕ) := by simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq1)
  have hq2pf : q2.primeFactors = ({q2} : Finset ℕ) := by simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq2)
  have hq3pf : q3.primeFactors = ({q3} : Finset ℕ) := by simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq3)
  have h12 : q1 * q2 ≠ 0 := Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  have hfac : (q1 * q2 * q3).primeFactors = ({q1, q2, q3} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h12 hq3.ne_zero, Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero, hq1pf, hq2pf, hq3pf]
    ext q
    simp [hne12, hne13, hne23]
  have hdiv1 : (q1 * q2 * q3) / q1 = q2 * q3 := by
    have h : q1 * (q2 * q3) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q2 * q3) hq1.pos
  have hdiv2 : (q1 * q2 * q3) / q2 = q1 * q3 := by
    have h : q2 * (q1 * q3) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q1 * q3) hq2.pos
  have hdiv3 : (q1 * q2 * q3) / q3 = q1 * q2 := by
    have h : q3 * (q1 * q2) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q1 * q2) hq3.pos
  have hn1 : q1 ∉ ({q2, q3} : Finset ℕ) := by simp [hne12, hne13]
  have hn2 : q2 ∉ ({q3} : Finset ℕ) := by simp [hne23]
  have hsum : (∑ q ∈ (q1 * q2 * q3).primeFactors, (q1 * q2 * q3) / q) = q2 * q3 + (q1 * q3 + q1 * q2) := by
    rw [hfac, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, hdiv1, hdiv2, hdiv3]
  have hMform : M = q2 * q3 + (q1 * q3 + q1 * q2) := by
    rw [← hNM, hNfac]
    exact hsum
  have hM0 : M ≠ 0 := by
    rw [hMform]
    have h2 : 0 < q2 * q3 := Nat.mul_pos hq2.pos hq3.pos
    omega
  have hq1M : ¬ q1 ∣ M := by
    intro hd
    rw [hMform] at hd
    have hc : q1 ∣ q1 * q3 + q1 * q2 := ⟨q3 + q2, by ring⟩
    have hsub : q1 ∣ (q2 * q3 + (q1 * q3 + q1 * q2)) - (q1 * q3 + q1 * q2) := Nat.dvd_sub hd hc
    rw [Nat.add_sub_cancel_right] at hsub
    rcases ((Nat.Prime.dvd_mul hq1).1) hsub with h | h
    · rcases hq2.eq_one_or_self_of_dvd q1 h with h1 | h1
      · exact hq1.ne_one h1
      · exact hne12 h1
    · rcases hq3.eq_one_or_self_of_dvd q1 h with h1 | h1
      · exact hq1.ne_one h1
      · exact hne13 h1
  have hq2M : ¬ q2 ∣ M := by
    intro hd
    have hd' : q2 ∣ q1 * q3 + (q2 * q3 + q1 * q2) := by
      have heq : q1 * q3 + (q2 * q3 + q1 * q2) = M := by rw [hMform]; ring
      rw [heq]; exact hd
    have hc : q2 ∣ q2 * q3 + q1 * q2 := ⟨q3 + q1, by ring⟩
    have hsub : q2 ∣ (q1 * q3 + (q2 * q3 + q1 * q2)) - (q2 * q3 + q1 * q2) := Nat.dvd_sub hd' hc
    rw [Nat.add_sub_cancel_right] at hsub
    rcases ((Nat.Prime.dvd_mul hq2).1) hsub with h | h
    · rcases hq1.eq_one_or_self_of_dvd q2 h with h1 | h1
      · exact hq2.ne_one h1
      · exact hne12 h1.symm
    · rcases hq3.eq_one_or_self_of_dvd q2 h with h1 | h1
      · exact hq2.ne_one h1
      · exact hne23 h1
  have hq3M : ¬ q3 ∣ M := by
    intro hd
    have hd' : q3 ∣ q1 * q2 + (q2 * q3 + q1 * q3) := by
      have heq : q1 * q2 + (q2 * q3 + q1 * q3) = M := by rw [hMform]; ring
      rw [heq]; exact hd
    have hc : q3 ∣ q2 * q3 + q1 * q3 := ⟨q2 + q1, by ring⟩
    have hsub : q3 ∣ (q1 * q2 + (q2 * q3 + q1 * q3)) - (q2 * q3 + q1 * q3) := Nat.dvd_sub hd' hc
    rw [Nat.add_sub_cancel_right] at hsub
    rcases ((Nat.Prime.dvd_mul hq3).1) hsub with h | h
    · rcases hq1.eq_one_or_self_of_dvd q3 h with h1 | h1
      · exact hq3.ne_one h1
      · exact hne13 h1.symm
    · rcases hq2.eq_one_or_self_of_dvd q3 h with h1 | h1
      · exact hq3.ne_one h1
      · exact hne23 h1.symm
  intro p hp2
  by_contra hub
  have hp1 : p ≠ 1 := fun h => hub (Nat.isUnit_iff.mpr h)
  have hp0 : p ≠ 0 := by
    intro h
    apply hM0
    have h' := hp2
    rw [h] at h'
    simpa using h'
  have hp2le : 2 ≤ p := by omega
  obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd hp1
  have hr2M : r * r ∣ M := by
    obtain ⟨t, ht⟩ := hrdvd
    have hrr : r * r ∣ p * p := by
      refine ⟨t * t, ?_⟩
      rw [ht]
      ring
    exact dvd_trans hrr hp2
  have hrM : r ∣ M := dvd_trans ⟨r, by ring⟩ hr2M
  have hrmem : r ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hrM, hM0⟩
  have hrN : r ∣ N := by
    rw [← hMN]
    apply Finset.dvd_sum
    intro q hq
    by_cases hqp : q = r
    · rw [hqp]
      obtain ⟨t, ht⟩ := hr2M
      have hdivq : M / r = r * t := by
        rw [ht, show r * r * t = r * (r * t) by ring]
        exact Nat.mul_div_cancel_left (r * t) hrprime.pos
      rw [hdivq]
      exact ⟨t, by ring⟩
    · have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
      have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
      have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hqM).symm
      have hpq : ¬ r ∣ q := by
        intro h
        exact hqp (Nat.prime_dvd_prime_iff_eq hrprime hqprime |>.mp h).symm
      have hdvd' : r ∣ q * (M / q) := by
        rw [← hmul]; exact hrM
      exact (hrprime.dvd_mul.mp hdvd').resolve_left hpq
  have hrNfac : r ∣ q1 * q2 * q3 := by
    rw [← hNfac]
    exact hrN
  have hstep : r ∣ q1 ∨ r ∣ q2 ∨ r ∣ q3 := by
    rcases hrprime.dvd_mul.mp hrNfac with h12' | h3
    · rcases hrprime.dvd_mul.mp h12' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  rcases hstep with h | h | h
  · have he : r = q1 := (Nat.prime_dvd_prime_iff_eq hrprime hq1).mp h
    rw [he] at hrM
    exact hq1M hrM
  · have he : r = q2 := (Nat.prime_dvd_prime_iff_eq hrprime hq2).mp h
    rw [he] at hrM
    exact hq2M hrM
  · have he : r = q3 := (Nat.prime_dvd_prime_iff_eq hrprime hq3).mp h
    rw [he] at hrM
    exact hq3M hrM