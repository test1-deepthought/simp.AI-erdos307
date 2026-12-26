
theorem cofactor_235p_q_not_dvd_30p (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p)
    (hq : q ∈ N.primeFactors) (hq7 : 7 ≤ q) : ¬ (q ∣ 30 * p) := by
  intro hdiv
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have h1 : q ∣ 30 * N := Dvd.dvd.mul_left hqN 30
  have h2 : q ∣ 31 * (30 * p) := Dvd.dvd.mul_left hdiv 31
  have hsub : q ∣ 30 * N - 31 * (30 * p) := Nat.dvd_sub h1 h2
  have hval : 30 * N - 31 * (30 * p) = 900 := by rw [hN]; omega
  rw [hval] at hsub
  have hn5 : ¬ (q ∣ 5) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num : Nat.Prime 5)).mp h
    omega
  have hn2 : ¬ (q ∣ 2) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h
    omega
  have hn3 : ¬ (q ∣ 3) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num : Nat.Prime 3)).mp h
    omega
  have hmul : q ∣ (2 ^ 2 * 3 ^ 2) * 5 ^ 2 := by
    have h900 : (900 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
    rw [h900] at hsub
    exact hsub
  rcases (Nat.Prime.dvd_mul hqprime).mp hmul with h | h
  · rcases (Nat.Prime.dvd_mul hqprime).mp h with h' | h'
    · exact hn2 (hqprime.dvd_of_dvd_pow h')
    · exact hn3 (hqprime.dvd_of_dvd_pow h')
  · exact hn5 (hqprime.dvd_of_dvd_pow h)
