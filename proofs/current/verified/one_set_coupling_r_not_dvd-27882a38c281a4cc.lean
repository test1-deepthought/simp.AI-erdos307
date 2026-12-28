theorem one_set_coupling_r_not_dvd (r g N A : ℕ) (hA : A = g * N) (hrN : r ∣ N)
    (hrA2 : ¬ ((r * r) ∣ A)) (hrg : r ∣ g) : False := by
  obtain ⟨g', hg'⟩ := hrg
  obtain ⟨N', hN'⟩ := hrN
  apply hrA2
  rw [hA, hg', hN']
  exact ⟨g' * N', by ring⟩
