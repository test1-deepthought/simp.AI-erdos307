theorem cycle_max_side_r_split (M N r : ℕ) (hrp : Nat.Prime r) (hrM : r ∈ M.primeFactors)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    ∃ D : ℕ, N = M / r + r * D := by
  have hdvdM : r ∣ M := (Nat.mem_primeFactors.mp hrM).2.1
  have hsplit : (∑ p ∈ M.primeFactors, M / p)
      = M / r + ∑ p ∈ M.primeFactors.erase r, M / p := by
    rw [← Finset.add_sum_erase M.primeFactors (fun p => M / p) hrM]
  have hS : r ∣ ∑ p ∈ M.primeFactors.erase r, M / p := by
    apply Finset.dvd_sum
    intro p hp
    rw [Finset.mem_erase] at hp
    obtain ⟨hpr, hp_mem⟩ := hp
    obtain ⟨hpprime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp_mem
    have hrp_ne : r ≠ p := fun h => hpr h.symm
    have hnotdvd : ¬ r ∣ p := by
      intro h
      rcases hpprime.eq_one_or_self_of_dvd r h with h1 | h1
      · exact hrp.ne_one h1
      · exact hrp_ne h1
    have hmul : r ∣ (M / p) * p := by
      rw [Nat.div_mul_cancel hp_dvd]
      exact hdvdM
    rcases (Nat.Prime.dvd_mul hrp).mp hmul with h1 | h1
    · exact h1
    · exact absurd h1 hnotdvd
  obtain ⟨D, hD⟩ := hS
  exact ⟨D, by rw [← hMN, hsplit, hD]⟩
