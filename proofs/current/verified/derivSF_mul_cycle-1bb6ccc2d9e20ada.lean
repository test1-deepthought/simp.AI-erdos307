theorem derivSF_mul_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ r ∈ (M * N).primeFactors, (M * N) / r) = M ^ 2 + N ^ 2 := by
  have hM0 : M ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hfac : (M * N).primeFactors = M.primeFactors ∪ N.primeFactors :=
    Nat.primeFactors_mul hM0 hN0
  have hdisj : Disjoint M.primeFactors N.primeFactors := by
    rw [Finset.disjoint_left]
    intro r hrM hrN
    rw [Nat.mem_primeFactors] at hrM hrN
    obtain ⟨hpr, hdivM, _⟩ := hrM
    obtain ⟨_, hdivN, _⟩ := hrN
    have h1 : r ∣ Nat.gcd M N := Nat.dvd_gcd hdivM hdivN
    have hg : Nat.gcd M N = 1 := hcop
    rw [hg] at h1
    have hle : r ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    have hgt : 1 < r := hpr.one_lt
    omega
  rw [hfac, Finset.sum_union hdisj]
  have hMsum : (∑ p ∈ M.primeFactors, (M * N) / p) = N * N := by
    have hstep : ∀ p ∈ M.primeFactors, (M * N) / p = N * (M / p) := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨hpp, hdivp, _⟩ := hp
      have hpos : 0 < p := hpp.pos
      have hMp : p * (M / p) = M := Nat.mul_div_cancel' hdivp
      have hrew : M * N = p * ((M / p) * N) := by
        calc M * N = (p * (M / p)) * N := by rw [hMp]
          _ = p * ((M / p) * N) := by rw [mul_assoc]
      rw [hrew, Nat.mul_div_cancel_left ((M / p) * N) hpos]
      exact mul_comm _ _
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hMN]
  have hNsum : (∑ q ∈ N.primeFactors, (M * N) / q) = M * M := by
    have hstep : ∀ q ∈ N.primeFactors, (M * N) / q = M * (N / q) := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      obtain ⟨hqq, hdivq, _⟩ := hq
      have hpos : 0 < q := hqq.pos
      have hNq : q * (N / q) = N := Nat.mul_div_cancel' hdivq
      have hrew : M * N = q * (M * (N / q)) := by
        calc M * N = M * (q * (N / q)) := by rw [hNq]
          _ = q * (M * (N / q)) := by ring
      rw [hrew, Nat.mul_div_cancel_left (M * (N / q)) hpos]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hNM]
  rw [hMsum, hNsum]
  ring