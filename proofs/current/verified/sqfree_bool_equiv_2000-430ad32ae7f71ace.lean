import Mathlib

theorem sqfree_bool_equiv_2000 : ∀ n : ℕ, 2 ≤ n → n ≤ 2000 →
    ((List.range (Nat.sqrt n + 1)).all (fun d => !(2 ≤ d && decide (d * d ∣ n))) = true ↔ Squarefree n) := by
  intro n hn _
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hle : p * p ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hsp : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr hle
    have hmem : p ∈ List.range (Nat.sqrt n + 1) := by
      rw [List.mem_range]; omega
    have hall : (!(2 ≤ p && decide (p * p ∣ n))) = true := List.all_eq_true.mp h p hmem
    have hconj : (2 ≤ p && decide (p * p ∣ n)) = true := by
      have h2 : 2 ≤ p := hp.two_le
      simp [h2, hdvd]
    rw [hconj] at hall
    exact Bool.noConfusion hall
  · intro hsq
    rw [List.all_eq_true]
    intro d hd
    rw [List.mem_range] at hd
    have hnot : ¬ (2 ≤ d ∧ d * d ∣ n) := by
      rintro ⟨h2, hdvd⟩
      have hdne : d ≠ 1 := by omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdne
      have hdd : p * p ∣ d * d := by
        obtain ⟨k, rfl⟩ := hpd
        exact ⟨k * k, by ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (dvd_trans hdd hdvd)
    by_cases hc : 2 ≤ d
    · have hnd : ¬ d * d ∣ n := fun h => hnot ⟨hc, h⟩
      simp [hc, hnd]
    · simp [hc]