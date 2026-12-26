
theorem four_prime_side_primes_not_dvd_successor (M N a b c d : ℕ)
    (hcop : Nat.Coprime M N) (hmul : M = a * b * c * d)
    (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d) :
    ¬ (a ∣ N) ∧ ¬ (b ∣ N) ∧ ¬ (c ∣ N) ∧ ¬ (d ∣ N) := by
  have haM : a ∣ M := ⟨b * c * d, by rw [hmul]; ring⟩
  have hbM : b ∣ M := ⟨a * c * d, by rw [hmul]; ring⟩
  have hcM : c ∣ M := ⟨a * b * d, by rw [hmul]; ring⟩
  have hdM : d ∣ M := ⟨a * b * c, by rw [hmul]; ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hpa.coprime_iff_not_dvd).1 (Nat.Coprime.coprime_dvd_left haM hcop)
  · exact (hpb.coprime_iff_not_dvd).1 (Nat.Coprime.coprime_dvd_left hbM hcop)
  · exact (hpc.coprime_iff_not_dvd).1 (Nat.Coprime.coprime_dvd_left hcM hcop)
  · exact (hpd.coprime_iff_not_dvd).1 (Nat.Coprime.coprime_dvd_left hdM hcop)
