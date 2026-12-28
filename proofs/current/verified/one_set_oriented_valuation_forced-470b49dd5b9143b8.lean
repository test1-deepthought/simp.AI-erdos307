theorem one_set_oriented_valuation_forced (r a b c d : ℕ) (hr : Nat.Prime r) (hac : a * c = b * d) (hpa : ¬ r ∣ a) (hpb : r ∣ b) (hpd : ¬ r ∣ d) (hb1 : ¬ ((r * r) ∣ b)) : r ∣ c ∧ ¬ ((r * r) ∣ c) := by
  have hrpos : 0 < r := hr.pos
  have hrc : r ∣ c := by
    have h : r ∣ a * c := by
      rw [hac]
      exact dvd_mul_of_dvd_left hpb d
    rcases (hr.dvd_mul).mp h with h1 | h1
    · exact absurd h1 hpa
    · exact h1
  refine ⟨hrc, ?_⟩
  intro hc2
  obtain ⟨k, hk⟩ := hc2
  have hbd : b * d = r * (r * (a * k)) := by
    rw [← hac, hk]
    ring
  obtain ⟨b', hb_eq⟩ := hpb
  have hnb' : ¬ r ∣ b' := by
    intro h'
    obtain ⟨m, hm⟩ := h'
    apply hb1
    exact ⟨m, by rw [hb_eq, hm]; ring⟩
  have h1 : r * (b' * d) = r * (r * (a * k)) := by
    calc r * (b' * d) = (r * b') * d := by ring
      _ = b * d := by rw [hb_eq]
      _ = r * (r * (a * k)) := hbd
  have h2 : b' * d = r * (a * k) := Nat.mul_left_cancel hrpos h1
  have hdvd : r ∣ b' * d := ⟨a * k, h2⟩
  rcases (hr.dvd_mul).mp hdvd with h3 | h3
  · exact hnb' h3
  · exact hpd h3
