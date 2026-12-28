theorem cycle_cofactor_coprime_opposite (M N r : ℕ)
    (hcop : Nat.Coprime M N) (hr : r ∈ M.primeFactors) :
    Nat.Coprime (M / r) N ∧ ¬ r ∣ N := by
  obtain ⟨hpr, hrM, -⟩ := Nat.mem_primeFactors.mp hr
  have hmul : r * (M / r) = M := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hrM
  have hdvd : M / r ∣ M := by
    refine ⟨r, ?_⟩
    rw [mul_comm, hmul]
  constructor
  · exact hcop.coprime_dvd_left hdvd
  · exact (Nat.Prime.coprime_iff_not_dvd hpr).mp (hcop.coprime_dvd_left hrM)
