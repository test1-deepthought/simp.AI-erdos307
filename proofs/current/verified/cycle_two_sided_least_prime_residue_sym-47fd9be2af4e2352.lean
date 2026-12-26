-- dependency declarations are included below, before the theorem

-- simp.AI include begin: cycle_two_sided_least_prime_residue sha256=4ca36d59eb0480e5f5653c3a03b856f948b68479230ee1232467b80676069bf6
-- dependency declarations are included below, before the theorem

-- simp.AI include begin: cycle_twisted_linear_system_det sha256=ee58b3e7e034365ea6c977365ae20402ee83a891e15055a8d6e05bb5d568abba
theorem deriv_split_prime_factor (A p : ℕ) (hA : 2 ≤ A) (hsq : Squarefree A)
    (hp : p ∈ A.primeFactors) :
    (∑ q ∈ A.primeFactors, A / q)
      = A / p + p * (∑ t ∈ (A / p).primeFactors, (A / p) / t) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ A := (Nat.mem_primeFactors.mp hp).2.1
  have hAeq : A = p * (A / p) := (Nat.mul_div_cancel' hp_dvd).symm
  have hcop : Nat.Coprime p (A / p) := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hd
    have h2 : p * p ∣ A := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left p hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p) hp_prime h2
  have hq0 : A / p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hAeq
    omega
  have hpf : A.primeFactors = {p} ∪ (A / p).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hp_prime.ne_zero hq0]
    rw [hp_prime.primeFactors]
  have hdisj : Disjoint ({p} : Finset ℕ) (A / p).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hp_prime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hterm : ∀ q ∈ (A / p).primeFactors, A / q = p * ((A / p) / q) := by
    intro q hq
    have hle : q ∣ A / p := (Nat.mem_primeFactors.mp hq).2.1
    conv_lhs => rw [hAeq]
    exact Nat.mul_div_assoc p hle
  rw [hpf, Finset.sum_union hdisj, Finset.sum_congr rfl hterm, Finset.mul_sum]
  rw [Finset.sum_singleton]

theorem cycle_twisted_linear_system_det (M N r s : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ M.primeFactors) (hs : s ∈ N.primeFactors) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : (r * s - 1) * N = s ^ 2 * (∑ t ∈ (N / s).primeFactors, (N / s) / t) + s * r ^ 2 * (∑ t ∈ (M / r).primeFactors, (M / r) / t) := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (∑ t ∈ (M / r).primeFactors, (M / r) / t) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (∑ t ∈ (N / s).primeFactors, (N / s) / t) := ⟨_, rfl⟩
  rw [← hu, ← hv]
  have hrdvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
  have hsdvd : s ∣ N := (Nat.mem_primeFactors.mp hs).2.1
  have hM0 := deriv_split_prime_factor M r hM hsqM hr
  rw [hMN, ← hu] at hM0
  have hN0 := deriv_split_prime_factor N s hN hsqN hs
  rw [hNM, ← hv] at hN0
  have h1 : r * N = M + r ^ 2 * u := by
    calc r * N = r * (M / r + r * u) := by rw [hM0]
      _ = r * (M / r) + r * (r * u) := by rw [Nat.mul_add]
      _ = M + r ^ 2 * u := by
            rw [Nat.mul_div_cancel' hrdvd]
            ring
  have h2 : s * M = N + s ^ 2 * v := by
    calc s * M = s * (N / s + s * v) := by rw [hN0]
      _ = s * (N / s) + s * (s * v) := by rw [Nat.mul_add]
      _ = N + s ^ 2 * v := by
            rw [Nat.mul_div_cancel' hsdvd]
            ring
  have hbig : r * s * N = N + (s ^ 2 * v + s * r ^ 2 * u) := by
    calc r * s * N = s * (r * N) := by ring
      _ = s * (M + r ^ 2 * u) := by rw [h1]
      _ = s * M + s * (r ^ 2 * u) := by rw [Nat.mul_add]
      _ = (N + s ^ 2 * v) + s * (r ^ 2 * u) := by rw [h2]
      _ = N + (s ^ 2 * v + s * r ^ 2 * u) := by ring
  rw [Nat.sub_mul, one_mul, hbig]
  omega
-- simp.AI include end: cycle_twisted_linear_system_det
theorem cycle_two_sided_least_prime_residue (M N r s : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ M.primeFactors)
    (hs : s ∈ N.primeFactors) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    r ∣ N + s ^ 2 * (∑ t ∈ (N / s).primeFactors, (N / s) / t) := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (∑ t ∈ (M / r).primeFactors, (M / r) / t) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (∑ t ∈ (N / s).primeFactors, (N / s) / t) := ⟨_, rfl⟩
  rw [← hv]
  have hdet := cycle_twisted_linear_system_det M N r s hM hN hsqM hsqN hr hs hMN hNM
  rw [← hu, ← hv] at hdet
  have hr2 : 2 ≤ r := (Nat.mem_primeFactors.mp hr).1.two_le
  have hs2 : 2 ≤ s := (Nat.mem_primeFactors.mp hs).1.two_le
  have hNle : N ≤ r * s * N := by
    have h1 : 1 ≤ r * s := by nlinarith
    calc N = 1 * N := (one_mul N).symm
      _ ≤ (r * s) * N := Nat.mul_le_mul_right N h1
  have hstep : r * s * N - N = s ^ 2 * v + s * r ^ 2 * u := by
    have h := Nat.sub_mul (r * s) 1 N
    rw [one_mul, hdet] at h
    exact h.symm
  have hbig : N + (s ^ 2 * v + s * r ^ 2 * u) = r * s * N := by
    have h := Nat.add_sub_of_le hNle
    rw [hstep] at h
    exact h
  have hd1 : r ∣ r * s * N := ⟨s * N, by ring⟩
  have hd2 : r ∣ s * r ^ 2 * u := ⟨s * r * u, by ring⟩
  have hle : s * r ^ 2 * u ≤ r * s * N := by
    calc s * r ^ 2 * u ≤ s ^ 2 * v + s * r ^ 2 * u := Nat.le_add_left _ _
      _ ≤ N + (s ^ 2 * v + s * r ^ 2 * u) := Nat.le_add_left _ _
      _ = r * s * N := hbig
  have hd3 : r ∣ r * s * N - s * r ^ 2 * u := Nat.dvd_sub hd1 hd2
  have heq : r * s * N - s * r ^ 2 * u = N + s ^ 2 * v := by
    rw [← hbig]
    have hle2 : s * r ^ 2 * u ≤ s ^ 2 * v + s * r ^ 2 * u := Nat.le_add_left _ _
    rw [Nat.add_sub_assoc hle2, Nat.add_sub_cancel]
  rw [← heq]
  exact hd3
-- simp.AI include end: cycle_two_sided_least_prime_residue
theorem cycle_two_sided_least_prime_residue_sym (M N r s : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ M.primeFactors)
    (hs : s ∈ N.primeFactors) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    s ∣ M + r ^ 2 * (∑ t ∈ (M / r).primeFactors, (M / r) / t) := by
  exact cycle_two_sided_least_prime_residue N M s r hN hM hsqN hsqM hs hr hNM hMN
