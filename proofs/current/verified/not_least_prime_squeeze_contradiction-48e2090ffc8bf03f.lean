theorem not_least_prime_squeeze_contradiction :
    ¬ (∀ (M N r k s : ℕ), 2 ≤ M → 2 ≤ N → Squarefree N → r ∈ N.primeFactors →
      (∀ q ∈ N.primeFactors, r ≤ q) → N.primeFactors.card = k →
      (∑ q ∈ N.primeFactors, N / q) = M →
      (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) < 2 → (k : ℚ) / r = 2 →
      r ^ k ≤ N → N ≤ r * M → False) := by
  intro h
  have hpf210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    rw [← Nat.toFinset_factors]
    simp
  have hpf247 : (247 : ℕ).primeFactors = {13, 19} := by
    rw [← Nat.toFinset_factors]
    simp
  have hp7 : Nat.Prime 7 := by norm_num
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hsq7 : Squarefree 7 := hp7.prime.squarefree
  have hsq35 : Squarefree (5 * 7) := by
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, hp5.prime.squarefree, hsq7⟩
  have hsq105 : Squarefree (3 * (5 * 7)) := by
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, hp3.prime.squarefree, hsq35⟩
  have hsq : Squarefree 210 := by
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, hp2.prime.squarefree, hsq105⟩
  have hr : (2 : ℕ) ∈ (210 : ℕ).primeFactors := by rw [hpf210]; decide
  have hrmin : ∀ q ∈ (210 : ℕ).primeFactors, 2 ≤ q := by rw [hpf210]; decide
  have hk : (210 : ℕ).primeFactors.card = 4 := by rw [hpf210]; decide
  have hsum : (∑ q ∈ (210 : ℕ).primeFactors, 210 / q) = 247 := by
    rw [hpf210]
    decide
  have hlt : (∑ p ∈ (247 : ℕ).primeFactors, (p : ℚ)⁻¹) < 2 := by
    rw [hpf247, Finset.sum_pair (by norm_num)]
    norm_num
  have hratio : ((4 : ℕ) : ℚ) / 2 = 2 := by norm_num
  have hpow : 2 ^ 4 ≤ 210 := by norm_num
  have hle : 210 ≤ 2 * 247 := by norm_num
  exact h 247 210 2 4 0 (by norm_num) (by norm_num) hsq hr hrmin hk hsum hlt hratio hpow hle
