theorem cycle_235p_per_prime_congruence (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hq : q ∈ N.primeFactors) : q ∣ 31 * (N / q) + 900 := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  set S := ∑ q' ∈ N.primeFactors.erase q, N / q' with hS
  have hsplit : (∑ q' ∈ N.primeFactors, N / q') = N / q + S := by
    rw [hS]
    exact (Finset.add_sum_erase N.primeFactors (fun x => N / x) hq).symm
  have heq : N / q + S = 30 * p := hsplit.symm.trans hNM
  have hSdvd : q ∣ S := by
    rw [hS]
    apply Finset.dvd_sum
    intro q' hq'
    rw [Finset.mem_erase] at hq'
    obtain ⟨hne, hmem⟩ := hq'
    have hq'prime : Nat.Prime q' := Nat.prime_of_mem_primeFactors hmem
    have hq'N : q' ∣ N := Nat.dvd_of_mem_primeFactors hmem
    have hcop : Nat.Coprime q q' := (Nat.coprime_primes hqprime hq'prime).mpr (Ne.symm hne)
    have hmul : q * q' ∣ N := hcop.mul_dvd_of_dvd_of_dvd hqN hq'N
    have hmul' : q' * q ∣ N := by rw [mul_comm q' q]; exact hmul
    exact Nat.dvd_div_of_mul_dvd hmul'
  have hmul_eq : 31 * (N / q) + 900 + 31 * S = 30 * N := by
    have h1 := heq; have h2 := hN; omega
  have hN30 : N ∣ 30 * N := ⟨30, by ring⟩
  have hdvd1 : q ∣ 30 * N := dvd_trans hqN hN30
  have hS31 : S ∣ 31 * S := ⟨31, by ring⟩
  have hdvd2 : q ∣ 31 * S := dvd_trans hSdvd hS31
  have hEq : 30 * N - 31 * S = 31 * (N / q) + 900 := by omega
  have hsub : q ∣ 30 * N - 31 * S := Nat.dvd_sub hdvd1 hdvd2
  rw [hEq] at hsub
  exact hsub

theorem cycle_235p_prime_sq_le (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hq : q ∈ N.primeFactors) : q ^ 2 ≤ 31 * N + 900 * q := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hcong : q ∣ 31 * (N / q) + 900 :=
    cycle_235p_per_prime_congruence p N q hp hp7 hsq hN hNM hq
  have hNpos : 0 < N := by
    have : 7 ≤ p := hp7
    rw [hN]; omega
  have hdivpos : 0 < N / q :=
    Nat.div_pos (Nat.le_of_dvd hNpos hqN) hqprime.pos
  have hpos : 0 < 31 * (N / q) + 900 := by omega
  have hle : q ≤ 31 * (N / q) + 900 := Nat.le_of_dvd hpos hcong
  have hmul : q * q ≤ q * (31 * (N / q) + 900) := Nat.mul_le_mul_left q hle
  have hqeq : q * (N / q) = N := Nat.mul_div_cancel' hqN
  calc q ^ 2 = q * q := by rw [pow_two]
    _ ≤ q * (31 * (N / q) + 900) := hmul
    _ = 31 * (q * (N / q)) + 900 * q := by ring
    _ = 31 * N + 900 * q := by rw [hqeq]
