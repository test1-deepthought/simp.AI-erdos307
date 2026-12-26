theorem omega_linear_kills_235p (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30)
    (hbar : 2460 * p ^ 2 ≤ N.primeFactors.card * N) : False := by
  have hN2 : 2 ≤ N := by omega
  have hprod : ∏ q ∈ N.primeFactors, q ∣ N := Nat.prod_primeFactors_dvd N
  have hle : ∏ q ∈ N.primeFactors, q ≤ N := Nat.le_of_dvd (by omega) hprod
  have h2 : 2 ^ N.primeFactors.card ≤ N := by
    have h3 : 2 ^ N.primeFactors.card ≤ ∏ q ∈ N.primeFactors, q := by
      have := Finset.prod_le_prod (s := N.primeFactors) (f := fun _ => 2) (g := fun q => q)
        (fun q hq => Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hq))
      simpa [Finset.prod_const] using this
    exact le_trans h3 hle
  have hpowle : ∀ k : ℕ, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hpos : (0 : ℕ) < 2 ^ k := pow_pos (by norm_num) k
      omega
  have hωle : N.primeFactors.card ≤ N := le_trans (hpowle _) h2
  have hmul : N.primeFactors.card * N ≤ N * N := Nat.mul_le_mul_right N hωle
  have hbig : 2460 * p ^ 2 ≤ N * N := le_trans hbar hmul
  have hp2 : 2 ≤ p := le_trans (by norm_num) hp7
  nlinarith [hbig, hN, hp2]
