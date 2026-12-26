-- refutation of four_prime_cofactor_coprime_to_side on M = 210, N = 247, (a,b,c,d) = (2,3,5,7)

-- simp.AI include begin: primeFactors_210 sha256=64126a7896c60de57a46e29f93cbfc1dce24afae78870ac7ee54bb3a4c7a1973
theorem primeFactors_210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  rw [← Nat.toFinset_factors]
  simp
-- simp.AI include end: primeFactors_210

theorem not_four_prime_cofactor_coprime_to_side :
    ¬ (∀ (M N a b c d : ℕ), 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M →
      (∑ p ∈ M.primeFactors, M / p) = N →
      Nat.Prime a → Nat.Prime b → Nat.Prime c → Nat.Prime d →
      a < b → b < c → c < d → M = a * b * c * d →
      Nat.Coprime a (N + (a - 1) * (b * c * d)) ∧
      Nat.Coprime b (N + (b - 1) * (a * c * d)) ∧
      Nat.Coprime c (N + (c - 1) * (a * b * d)) ∧
      Nat.Coprime d (N + (d - 1) * (a * b * c))) := by
  intro h
  have hsq : Squarefree 210 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hd : x ∣ 210 := dvd_trans ⟨x, by ring⟩ hxx
    have hmem : x ∈ (210 : ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hx, hd, by norm_num⟩
    rw [primeFactors_210] at hmem
    simp at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> norm_num at hxx
  have hsum : (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) = 247 := by
    rw [primeFactors_210]
    norm_num
  have hcop : Nat.Coprime 210 247 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    norm_num
  have hcon := h 210 247 2 3 5 7 (by norm_num) (by norm_num) hcop hsq hsum
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : Nat.Coprime 2 (247 + (2 - 1) * (3 * 5 * 7)) := hcon.1
  have hg : Nat.gcd 2 (247 + (2 - 1) * (3 * 5 * 7)) = 1 := h1.gcd_eq_one
  norm_num at hg
