theorem not_odd_branch_adversarial_m11 :
    ¬ (Nat.Prime 11 ∧ Odd 3 ∧ Odd 19 ∧ (3 : ℕ) + 19 = 2 * 11 ∧
       3 * 19 = 11 + 2 * (∑ s ∈ (11 : ℕ).primeFactors, 11 / s) ∧
       11 ∈ (11 : ℕ).primeFactors ∧
       (∀ t ∈ (11 : ℕ).primeFactors, 11 ≤ t) ∧
       ¬ (11 ^ 2 ∣ 19 ^ 2 + 2 * (11 / 11)) ∧
       (11 * 19 : ℕ) = 209) := by
  have h11 : Nat.Prime 11 := by norm_num
  have hpf : (11 : ℕ).primeFactors = {11} := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (p := 11) (by norm_num) h11)
  rintro ⟨-, -, -, -, hsplit, -⟩
  simp [hpf] at hsplit
