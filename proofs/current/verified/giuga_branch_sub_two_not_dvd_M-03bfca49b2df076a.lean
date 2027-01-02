import Mathlib

theorem giuga_branch_sub_two_not_dvd_M :
    ∀ M : ℕ, Odd M → Nat.Prime (M - 2) → ¬ (M - 2) ∣ M := by
  intro M hodd hp hdvd
  have htwo : 2 ≤ M - 2 := hp.two_le
  have hM4 : 4 ≤ M := by omega
  have hdvd2 : (M - 2) ∣ M - (M - 2) := Nat.dvd_sub hdvd dvd_rfl
  have hsub : M - (M - 2) = 2 := by omega
  rw [hsub] at hdvd2
  have heq : M - 2 = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd2
  have hM : M = 4 := by omega
  rw [hM] at hodd
  norm_num at hodd
