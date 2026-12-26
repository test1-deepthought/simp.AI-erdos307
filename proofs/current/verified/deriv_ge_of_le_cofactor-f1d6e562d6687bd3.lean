import Mathlib

theorem deriv_ge_of_le_cofactor (M q : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hq : ∀ p ∈ M.primeFactors, q ≤ M / p) :
    q ≤ (∑ p ∈ M.primeFactors, M / p) := by
  have hne : M.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  obtain ⟨p, hp⟩ := hne
  calc q ≤ M / p := hq p hp
    _ ≤ ∑ r ∈ M.primeFactors, M / r :=
        Finset.single_le_sum (fun r _ => Nat.zero_le _) hp
