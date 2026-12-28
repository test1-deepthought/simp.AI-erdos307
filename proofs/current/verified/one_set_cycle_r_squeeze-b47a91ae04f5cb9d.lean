theorem one_set_cycle_r_squeeze (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hrP : r ∈ P)
    (hsp : (∑ p ∈ P, ∏ q ∈ P.erase p, q) = ∏ q ∈ Q, q) :
    r ∣ (∏ q ∈ Q, q) - ∏ p ∈ P.erase r, p ∧
      ∏ p ∈ P.erase r, p ≤ ∏ q ∈ Q, q := by
  classical
  have hsplit : (∏ p ∈ P.erase r, p) + ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q
      = ∏ q ∈ Q, q := by
    rw [← hsp]
    exact Finset.add_sum_erase P (fun p => ∏ q ∈ P.erase p, q) hrP
  have hdvd : r ∣ ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q := by
    apply Finset.dvd_sum
    intro p hp
    obtain ⟨hpr, hpP⟩ := Finset.mem_erase.mp hp
    have hmem : r ∈ P.erase p := Finset.mem_erase.mpr ⟨fun h => hpr h.symm, hrP⟩
    exact Finset.dvd_prod_of_mem (f := fun q => q) hmem
  refine ⟨?_, ?_⟩
  · have hsub : (∏ q ∈ Q, q) - ∏ p ∈ P.erase r, p
        = ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q := by omega
    rw [hsub]
    exact hdvd
  · rw [← hsplit]
    exact Nat.le_add_right _ _
