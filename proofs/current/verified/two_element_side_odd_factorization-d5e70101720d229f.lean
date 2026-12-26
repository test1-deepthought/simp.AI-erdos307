
theorem two_element_side_odd_factorization (N : ℕ) (hodd : Odd N)
    (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, q1 * q2 = N ∧ 1 < q1 ∧ 1 < q2 ∧ Odd q1 ∧ Odd q2 := by
  obtain ⟨a, b, hab, hfac⟩ := Finset.card_eq_two.mp hcard
  have haN : a ∈ N.primeFactors := by rw [hfac]; simp
  have hbN : b ∈ N.primeFactors := by rw [hfac]; simp
  have hpa : a.Prime := Nat.prime_of_mem_primeFactors haN
  have hpb : b.Prime := Nat.prime_of_mem_primeFactors hbN
  have hadvd : a ∣ N := Nat.dvd_of_mem_primeFactors haN
  have hbdvd : b ∣ N := Nat.dvd_of_mem_primeFactors hbN
  obtain ⟨k, hk⟩ := hadvd
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hcard
  have hco : Nat.Coprime b a := (Nat.coprime_primes hpb hpa).mpr hab.symm
  have hbk : b ∣ k := hco.dvd_of_dvd_mul_left (by rw [← hk]; exact hbdvd)
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      rw [h, mul_zero] at hk
      exact hN0 hk
    · exact h
  have hk2 : 2 ≤ k := le_trans hpb.two_le (Nat.le_of_dvd hkpos hbk)
  have ha2 : 2 ≤ a := hpa.two_le
  have hoa : Odd a := Nat.Odd.of_mul_left (hk ▸ hodd)
  have hok : Odd k := Nat.Odd.of_mul_right (hk ▸ hodd)
  exact ⟨a, k, hk.symm, by omega, by omega, hoa, hok⟩
