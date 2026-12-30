theorem s1030_card_ge_three (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    3 ≤ s.primeFactors.card := by
  by_contra h
  have hc : s.primeFactors.card ≤ 2 := by omega
  interval_cases hcard : s.primeFactors.card
  · have hset : s.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hsum0 : (∑ p ∈ s.primeFactors, s / p) = 0 := by rw [hset]; simp
    have hs1 : s = 1 := by
      have hh := Nat.prod_primeFactors_of_squarefree hsq
      rw [hset] at hh
      simpa using hh.symm
    rw [hsum0, hs1] at hB
    simp at hB
  · obtain ⟨p, hset⟩ := Finset.card_eq_one.mp hcard
    have hpmem : p ∈ s.primeFactors := by rw [hset]; simp
    have hp7 : 7 ≤ p := hpr p hpmem
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpmem
    have hs : s = p := by
      have hh := Nat.prod_primeFactors_of_squarefree hsq
      rw [hset] at hh
      simpa using hh.symm
    have hsum : (∑ q ∈ s.primeFactors, s / q) = 1 := by
      rw [hset]
      simp only [Finset.sum_singleton]
      rw [hs]
      exact Nat.div_self hp.pos
    rw [hsum, hs] at hB
    omega
  · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
    have hamem : a ∈ s.primeFactors := by rw [hset]; simp
    have hbmem : b ∈ s.primeFactors := by rw [hset]; simp
    have ha7 : 7 ≤ a := hpr a hamem
    have hb7 : 7 ≤ b := hpr b hbmem
    have ha : Nat.Prime a := Nat.prime_of_mem_primeFactors hamem
    have hb : Nat.Prime b := Nat.prime_of_mem_primeFactors hbmem
    have hprod : s = a * b := by
      have hh := Nat.prod_primeFactors_of_squarefree hsq
      rw [hset, Finset.prod_pair hab] at hh
      simpa using hh.symm
    have hdiva : s / a = b := by rw [hprod, Nat.mul_div_cancel_left b ha.pos]
    have hdivb : s / b = a := by rw [hprod, mul_comm, Nat.mul_div_cancel_left a hb.pos]
    have hsum : (∑ q ∈ s.primeFactors, s / q) = b + a := by
      rw [hset, Finset.sum_pair hab, hdiva, hdivb, add_comm]
    rw [hsum, hprod] at hB
    have h1 : 7 * a ≤ a * b := by nlinarith [ha7, hb7]
    have h2 : 7 * b ≤ a * b := by nlinarith [ha7, hb7]
    nlinarith [h1, h2, ha7, hb7, hB]
