theorem exchange_form_of_coprime_cross (a b c d : ℕ)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (hac : a * c = b * d) : a = d ∧ c = b := by
  have had : a ∣ d :=
    hab.dvd_of_dvd_mul_left (show a ∣ b * d from ⟨c, by rw [← hac]⟩)
  have hda : d ∣ a :=
    hcd.symm.dvd_of_dvd_mul_left
      (show d ∣ c * a from ⟨b, by rw [mul_comm c a, hac, mul_comm b d]⟩)
  have hbc : b ∣ c :=
    hab.symm.dvd_of_dvd_mul_left (show b ∣ a * c from ⟨d, hac⟩)
  have hcb : c ∣ b :=
    hcd.dvd_of_dvd_mul_left
      (show c ∣ d * b from ⟨a, by rw [mul_comm d b, ← hac, mul_comm a c]⟩)
  exact ⟨Nat.dvd_antisymm had hda, Nat.dvd_antisymm hcb hbc⟩
