theorem two_sided_squeeze_window_satisfiable :
    ∃ M N r s u v : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ r ^ 3 ≤ M ∧ s ^ 3 ≤ N ∧ r ^ (3 - 2) ≤ u ∧
      s ^ (3 - 2) ≤ v ∧ (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u :=
  ⟨8, 27, 2, 3, 3, 11, by decide⟩
