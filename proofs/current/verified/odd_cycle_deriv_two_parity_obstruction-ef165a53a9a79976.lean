-- source for odd_cycle_deriv_two_parity_obstruction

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

theorem odd_cycle_deriv_two_parity_obstruction (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    M.primeFactors.card % 2 = 1 ∧ N.primeFactors.card % 2 = 1 := by
  have h1 : Odd (∑ p ∈ M.primeFactors, M / p) := by
    rw [hMN]; exact hN
  have h2 : Odd (∑ q ∈ N.primeFactors, N / q) := by
    rw [hNM]; exact hM
  exact ⟨Nat.odd_iff.mp ((odd_sum_div_odd_iff_card M hM).mp h1),
    Nat.odd_iff.mp ((odd_sum_div_odd_iff_card N hN).mp h2)⟩
