theorem primeFactors_odd_mod_two (N q : ℕ) (hN : Odd N) (hq : q ∈ N.primeFactors) :
    q % 2 = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hqne : q ≠ 2 := by
    intro h2
    rw [h2] at hqdvd
    exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hqdvd)
  exact Nat.odd_iff.mp (hqp.odd_of_ne_two hqne)
