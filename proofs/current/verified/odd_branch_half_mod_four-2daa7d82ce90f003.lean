theorem odd_branch_half_mod_four
    (m q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hm : m % 2 = 1)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hcard : Odd m.primeFactors.card) :
    m % 4 = 3 := by
  set D : ℕ := ∑ r ∈ m.primeFactors, m / r with hDdef
  have hterm : ∀ r ∈ m.primeFactors, Odd (m / r) := by
    intro r hr
    have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨t, ht⟩ := hrm
      omega
    have hro : Odd r := by
      rcases hpr.eq_two_or_odd with h2 | ho
      · exact absurd h2 hr2
      · exact Nat.odd_iff.mpr ho
    obtain ⟨t, ht⟩ := hrm
    have htodd : Odd t := by
      have hm2 : Odd m := Nat.odd_iff.mpr hm
      rw [ht] at hm2
      exact (Nat.odd_mul.mp hm2).2
    rw [ht, Nat.mul_div_cancel_left t hpr.pos]
    exact htodd
  have hsumpar : ∀ (S : Finset ℕ), (∀ r ∈ S, Odd (m / r)) →
      (∑ r ∈ S, m / r) % 2 = S.card % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hS
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hoa : (m / a) % 2 = 1 := Nat.odd_iff.mp (hS a (Finset.mem_insert_self a s))
      have ihs : (∑ r ∈ s, m / r) % 2 = s.card % 2 :=
        ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
      omega
  have hDodd : D % 2 = 1 := by
    have hpar := hsumpar m.primeFactors hterm
    have hc : m.primeFactors.card % 2 = 1 := Nat.odd_iff.mp hcard
    omega
  have hq1q2z : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * (D : ℤ) := by
    exact_mod_cast hsplit
  have hsumz : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by
    exact_mod_cast hMfac
  have hkey : ((q1 : ℤ) - 1) * ((q2 : ℤ) - 1) = 2 * (D : ℤ) - (m : ℤ) + 1 := by
    have h1 : ((q1 : ℤ) - 1) * ((q2 : ℤ) - 1)
        = (q1 : ℤ) * (q2 : ℤ) - ((q1 : ℤ) + (q2 : ℤ)) + 1 := by ring
    rw [h1, hq1q2z, hsumz]
    ring
  have h4 : (4 : ℤ) ∣ ((q1 : ℤ) - 1) * ((q2 : ℤ) - 1) := by
    obtain ⟨a, ha⟩ := hodd1
    obtain ⟨b, hb⟩ := hodd2
    have hq1' : (q1 : ℤ) = 2 * (a : ℤ) + 1 := by exact_mod_cast ha
    have hq2' : (q2 : ℤ) = 2 * (b : ℤ) + 1 := by exact_mod_cast hb
    refine ⟨(a : ℤ) * b, ?_⟩
    rw [hq1', hq2']
    ring
  rw [hkey] at h4
  obtain ⟨c, hc⟩ := Nat.odd_iff.mpr hDodd
  have h4D : (4 : ℤ) ∣ 2 * (D : ℤ) - 2 := by
    have hc' : (D : ℤ) = 2 * (c : ℤ) + 1 := by exact_mod_cast hc
    refine ⟨(c : ℤ), ?_⟩
    rw [hc']
    ring
  have h3m : (4 : ℤ) ∣ (3 - (m : ℤ)) := by
    have hsub := dvd_sub h4 h4D
    have heq : (2 * (D : ℤ) - (m : ℤ) + 1) - (2 * (D : ℤ) - 2) = 3 - (m : ℤ) := by
      ring
    rwa [heq] at hsub
  obtain ⟨k, hk⟩ := h3m
  omega
