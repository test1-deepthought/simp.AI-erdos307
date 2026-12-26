
theorem cycle_least_side_quotient_coprime (M N r : ℕ) (hM : 2 ≤ M) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hr : r ∈ M.primeFactors) :
    Nat.Coprime r (M / r) ∧ Nat.Coprime r N := by
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hrN : Nat.Coprime r N := hcop.coprime_dvd_left hrM
  have hnot : ¬ r ∣ M / r := by
    intro hd
    have hmul : r * (M / r) = M := Nat.mul_div_cancel' hrM
    have hsq : r * r ∣ M := by
      have h1 : r * r ∣ r * (M / r) := mul_dvd_mul_left r hd
      rwa [hmul] at h1
    exact (Nat.squarefree_iff_prime_squarefree.mp hsqM) r hpr hsq
  have hcop2 : Nat.Coprime r (M / r) := (Nat.Prime.coprime_iff_not_dvd hpr).mpr hnot
  exact ⟨hcop2, hrN⟩
