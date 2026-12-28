theorem cycle_side_deriv_identity (M N p : ℕ)
    (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (hMN : (∑ t ∈ M.primeFactors, M / t) = N) :
    (M / p).primeFactors = M.primeFactors.erase p ∧
    N = M / p + p * (∑ t ∈ (M / p).primeFactors, (M / p) / t) := by
  obtain ⟨hpprime, hpdvd, hMne⟩ := Nat.mem_primeFactors.mp hp
  have hpK : p * (M / p) = M := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hpdvd]
  have hKpos : M / p ≠ 0 := by
    intro h0
    have hzero : M = 0 := by rw [← hpK, h0, mul_zero]
    omega
  have hpndvd : ¬ p ∣ M / p := by
    intro h
    obtain ⟨k, hk⟩ := h
    have hsq : p * p ∣ M := ⟨k, by rw [← hpK, hk]; ring⟩
    exact hpprime.ne_one (Nat.isUnit_iff.mp (hsqM p hsq))
  have hmem1 : ∀ t ∈ (M / p).primeFactors, t ∈ M.primeFactors.erase p := by
    intro t ht
    obtain ⟨htp, htdvdK, -⟩ := Nat.mem_primeFactors.mp ht
    have hKdiv := htdvdK
    obtain ⟨k, hk⟩ := htdvdK
    have htdvdM : t ∣ M := ⟨p * k, by rw [← hpK, hk]; ring⟩
    have htne : t ≠ p := by
      intro h
      subst h
      exact hpndvd hKdiv
    exact Finset.mem_erase.mpr ⟨htne, Nat.mem_primeFactors.mpr ⟨htp, htdvdM, hMne⟩⟩
  have hmem2 : ∀ t ∈ M.primeFactors.erase p, t ∈ (M / p).primeFactors := by
    intro t ht
    obtain ⟨htne, htmem⟩ := Finset.mem_erase.mp ht
    obtain ⟨htp, htdvdM, -⟩ := Nat.mem_primeFactors.mp htmem
    have htndvdp : ¬ t ∣ p := by
      intro h
      rcases hpprime.eq_one_or_self_of_dvd t h with h1 | h1
      · exact htp.ne_one h1
      · exact htne h1
    have htdvdK : t ∣ M / p := by
      have h2 : t ∣ p * (M / p) := by rw [hpK]; exact htdvdM
      rcases (Nat.Prime.dvd_mul htp).mp h2 with h3 | h3
      · exact absurd h3 htndvdp
      · exact h3
    exact Nat.mem_primeFactors.mpr ⟨htp, htdvdK, hKpos⟩
  have hset : (M / p).primeFactors = M.primeFactors.erase p := by
    ext t
    exact ⟨hmem1 t, hmem2 t⟩
  have hterm : ∀ t ∈ M.primeFactors.erase p, M / t = p * ((M / p) / t) := by
    intro t ht
    obtain ⟨htne, htmem⟩ := Finset.mem_erase.mp ht
    obtain ⟨htp, htdvdM, -⟩ := Nat.mem_primeFactors.mp htmem
    have htndvdp : ¬ t ∣ p := by
      intro h
      rcases hpprime.eq_one_or_self_of_dvd t h with h1 | h1
      · exact htp.ne_one h1
      · exact htne h1
    have htdvdK : t ∣ M / p := by
      have h2 : t ∣ p * (M / p) := by rw [hpK]; exact htdvdM
      rcases (Nat.Prime.dvd_mul htp).mp h2 with h3 | h3
      · exact absurd h3 htndvdp
      · exact h3
    have hKdivT := htdvdK
    obtain ⟨k, hk⟩ := htdvdK
    have hMk : M = t * (p * k) := by rw [← hpK, hk]; ring
    have h1 : t * (M / t) = M := by rw [Nat.mul_comm, Nat.div_mul_cancel htdvdM]
    have hMt : M / t = p * k :=
      Nat.mul_left_cancel htp.pos (by rw [h1]; exact hMk)
    have h1' : t * ((M / p) / t) = M / p := by
      rw [Nat.mul_comm, Nat.div_mul_cancel hKdivT]
    have hKt : (M / p) / t = k :=
      Nat.mul_left_cancel htp.pos (by rw [h1']; exact hk)
    rw [hMt, hKt]
  have hsplit : (∑ t ∈ M.primeFactors, M / t)
      = M / p + ∑ t ∈ M.primeFactors.erase p, M / t := by
    rw [← Finset.add_sum_erase M.primeFactors (fun t => M / t) hp]
  have hsum : ∑ t ∈ M.primeFactors.erase p, M / t
      = p * ∑ t ∈ (M / p).primeFactors, (M / p) / t := by
    rw [hset, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t ht => hterm t ht)
  constructor
  · exact hset
  · calc N = (∑ t ∈ M.primeFactors, M / t) := hMN.symm
      _ = M / p + ∑ t ∈ M.primeFactors.erase p, M / t := hsplit
      _ = M / p + p * ∑ t ∈ (M / p).primeFactors, (M / p) / t := by rw [hsum]
