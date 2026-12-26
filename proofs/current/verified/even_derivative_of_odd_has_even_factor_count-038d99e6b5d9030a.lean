theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h

theorem even_derivative_of_odd_has_even_factor_count (M N : ℕ) (hN : Odd N)
    (hEvenM : Even M) (hNM : M = ∑ q ∈ N.primeFactors, N / q) :
    Even N.primeFactors.card := by
  have hnotOddM : ¬ Odd M := by
    rintro ⟨k, hk⟩
    rcases hEvenM with ⟨t, ht⟩
    omega
  have hcardNotOdd : ¬ Odd N.primeFactors.card := by
    intro hc
    have hsumOdd : Odd (∑ q ∈ N.primeFactors, N / q) :=
      (odd_sum_div_odd_iff_card N hN).mpr hc
    exact hnotOddM (by simpa [hNM] using hsumOdd)
  exact Nat.not_odd_iff_even.mp hcardNotOdd
