-- simp.AI include begin: derivSF_mul_cycle sha256=1bb6ccc2d9e20adaaa26306977a52ce01e0fdffdeed149691d7ffb4bac99029c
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
-- simp.AI include end: derivSF_mul_cycle

theorem cycle_product_deriv_least_prime_bound (M N p : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hp : Nat.Prime p)
    (hpmin : ∀ s ∈ (M * N).primeFactors, p ≤ s) :
    (M.primeFactors.card + N.primeFactors.card) * p ≤ M ^ 2 + N ^ 2 := by
  have hMN0 : M * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hfac : (M * N).primeFactors = M.primeFactors ∪ N.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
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
  have hcard : (M * N).primeFactors.card = M.primeFactors.card + N.primeFactors.card := by
    rw [hfac, Finset.card_union_of_disjoint hdisj]
  have hMp : p ≤ M := by
    obtain ⟨q, hqprime, hqdiv⟩ := Nat.exists_prime_and_dvd (show M ≠ 1 by omega)
    have hqmem : q ∈ (M * N).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hqprime, dvd_trans hqdiv ⟨N, rfl⟩, hMN0⟩
    have hpq : p ≤ q := hpmin q hqmem
    have hqM : q ≤ M := Nat.le_of_dvd (by omega) hqdiv
    omega
  have hNp : p ≤ N := by
    obtain ⟨q, hqprime, hqdiv⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
    have hqmem : q ∈ (M * N).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hqprime, dvd_trans hqdiv ⟨M, by rw [mul_comm]⟩, hMN0⟩
    have hpq : p ≤ q := hpmin q hqmem
    have hqN : q ≤ N := Nat.le_of_dvd (by omega) hqdiv
    omega
  have hpoint : ∀ r ∈ (M * N).primeFactors, p ≤ (M * N) / r := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    obtain ⟨hpr, hdiv, _⟩ := hr
    rcases (Nat.Prime.dvd_mul hpr).mp hdiv with hrM | hrN
    · obtain ⟨t, ht⟩ := hrM
      have htpos : 0 < t := by
        have hpos : 0 < r * t := by rw [← ht]; omega
        exact Nat.pos_of_mul_pos_left hpos
      have hMNrew : M * N = r * (t * N) := by
        rw [ht]; ring
      rw [hMNrew, Nat.mul_div_cancel_left (t * N) hpr.pos]
      have hleN : N ≤ t * N := by
        have h1 : 1 ≤ t := by omega
        simpa using Nat.mul_le_mul_right N h1
      omega
    · obtain ⟨t, ht⟩ := hrN
      have htpos : 0 < t := by
        have hpos : 0 < r * t := by rw [← ht]; omega
        exact Nat.pos_of_mul_pos_left hpos
      have hMNrew : M * N = r * (M * t) := by
        rw [ht]; ring
      rw [hMNrew, Nat.mul_div_cancel_left (M * t) hpr.pos]
      have hleM : M ≤ M * t := by
        have h1 : 1 ≤ t := by omega
        simpa using Nat.mul_le_mul_left M h1
      omega
  have hconst : (∑ r ∈ (M * N).primeFactors, p) = (M * N).primeFactors.card * p := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  have hsum : (M.primeFactors.card + N.primeFactors.card) * p ≤
      ∑ r ∈ (M * N).primeFactors, (M * N) / r := by
    calc (M.primeFactors.card + N.primeFactors.card) * p
        = (M * N).primeFactors.card * p := by rw [hcard]
      _ = ∑ r ∈ (M * N).primeFactors, p := hconst.symm
      _ ≤ ∑ r ∈ (M * N).primeFactors, (M * N) / r := Finset.sum_le_sum hpoint
  rw [derivSF_mul_cycle M N hM hN hcop hsqM hsqN hMN hNM] at hsum
  exact hsum
