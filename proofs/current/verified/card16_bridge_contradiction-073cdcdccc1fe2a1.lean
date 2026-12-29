theorem no_card16_identity (p S : ℕ) (hp : 7 ≤ p) :
    (16 : ℤ) * (31 * p + 30) ≠ 2 * (S : ℤ) * 30 * p - (30 * p : ℤ) ^ 2 := by
  intro h
  have hpZ : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hpZpos : (0 : ℤ) < (p : ℤ) := by omega
  have hdvd : (60 : ℤ) * (p : ℤ) ∣ (16 * (p : ℤ) + 480) := by
    refine ⟨(S : ℤ) - 15 * (p : ℤ) - 8, ?_⟩
    nlinarith [h]
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : (0 : ℤ) < m := by nlinarith [hm, hpZpos]
  have hm_lt : m < 2 := by nlinarith [hm, hpZ]
  have hm1 : m = 1 := by omega
  have h44 : (44 : ℤ) * (p : ℤ) = 480 := by nlinarith [hm, hm1]
  omega

theorem card16_bridge_contradiction (p N S : ℕ) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30)
    (hid : (N.primeFactors.card : ℤ) * (N : ℤ) = 2 * (S : ℤ) * 30 * p - (30 * p : ℤ) ^ 2)
    (hcard : N.primeFactors.card = 16) : False := by
  apply no_card16_identity p S hp7
  have h2 := hid
  rw [hcard, hN] at h2
  push_cast at h2
  push_cast
  ring_nf at h2 ⊢
  exact h2
