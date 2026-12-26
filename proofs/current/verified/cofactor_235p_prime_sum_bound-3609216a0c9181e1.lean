
theorem cofactor_235p_prime_sum_bound (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    (∑ q ∈ N.primeFactors, q) ≤ 30 * p * (N.primeFactors.card - 1) := by
  classical
  have hlt : ∀ q ∈ N.primeFactors, N / q < 30 * p := by
    intro q hq
    have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq2 : 2 ≤ q := hqP.two_le
    have hNlt : N < (30 * p) * q := by nlinarith
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) q] at hNlt)
  have hrest : ∀ q ∈ N.primeFactors, q ∣ (30 * p - N / q) := by
    intro q hq
    have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hErase : ∀ r ∈ N.primeFactors.erase q, q ∣ N / r := by
      intro r hr
      have hrS : r ∈ N.primeFactors := Finset.mem_of_mem_erase hr
      have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrP : Nat.Prime r := Nat.prime_of_mem_primeFactors hrS
      have hrD : r ∣ N := Nat.dvd_of_mem_primeFactors hrS
      have hmul : N = r * (N / r) := (Nat.mul_div_cancel' hrD).symm
      have hqN : q ∣ r * (N / r) := by rw [← hmul]; exact hqD
      have hnot : ¬ q ∣ r := by
        intro hd
        have := Nat.prime_dvd_prime_iff_eq hqP hrP |>.mp hd
        exact hrne this.symm
      have hqN' : q ∣ r * (N / r) := hqN
      have hpm := (Nat.Prime.dvd_mul hqP).mp hqN'
      exact hpm.resolve_left hnot
    have hEraseSum : q ∣ ∑ r ∈ N.primeFactors.erase q, N / r :=
      Finset.dvd_sum hErase
    have hsplit : (∑ r ∈ N.primeFactors, N / r)
        = N / q + ∑ r ∈ N.primeFactors.erase q, N / r :=
      (Finset.add_sum_erase N.primeFactors (fun r => N / r) hq).symm
    have hsub : 30 * p - N / q = ∑ r ∈ N.primeFactors.erase q, N / r := by
      have hltq := hlt q hq
      omega
    rw [hsub]
    exact hEraseSum
  have hle : ∀ q ∈ N.primeFactors, q ≤ 30 * p - N / q := by
    intro q hq
    have hqpos : 0 < 30 * p - N / q := by have := hlt q hq; omega
    exact Nat.le_of_dvd hqpos (hrest q hq)
  have hsum : (∑ q ∈ N.primeFactors, q) ≤ ∑ q ∈ N.primeFactors, (30 * p - N / q) :=
    Finset.sum_le_sum hle
  have hcard : 1 ≤ N.primeFactors.card := by
    by_contra h
    have h0 : N.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0] at hderiv
    simp at hderiv
    have : 0 < 30 * p := by omega
    omega
  have hadd : ∀ q ∈ N.primeFactors, q + N / q ≤ 30 * p := by
    intro q hq
    have h1 := hle q hq
    have h2 := hlt q hq
    omega
  have hsum2 : (∑ q ∈ N.primeFactors, q) + (∑ q ∈ N.primeFactors, N / q)
      ≤ ∑ _q ∈ N.primeFactors, (30 * p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hadd
  rw [hderiv, Finset.sum_const, nsmul_eq_mul] at hsum2
  simp only [Nat.cast_id] at hsum2
  have hmul : N.primeFactors.card * (30 * p) = 30 * p * N.primeFactors.card := by
    ring
  rw [hmul] at hsum2
  have hstep : 30 * p * N.primeFactors.card
      = 30 * p * (N.primeFactors.card - 1) + 30 * p := by
    cases hc : N.primeFactors.card with
    | zero => omega
    | succ k =>
      have hk : k + 1 - 1 = k := by omega
      rw [hk, Nat.mul_add, Nat.mul_one]
  rw [hstep] at hsum2
  omega
