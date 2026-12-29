-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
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
-- simp.AI include end: odd_sum_div_odd_iff_card

theorem cycle_235p_card_even (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    Even N.primeFactors.card := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hNodd : Odd N := by
    rw [hN]
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨31 * k + 30, by omega⟩
  have hiff := odd_sum_div_odd_iff_card N hNodd
  have hsum_even : ¬ Odd (∑ q ∈ N.primeFactors, N / q) := by
    rw [hderiv]
    rintro ⟨k, hk⟩
    omega
  have hcard_not_odd : ¬ Odd N.primeFactors.card := fun ho => hsum_even (hiff.mpr ho)
  exact Nat.not_odd_iff_even.mp hcard_not_odd
