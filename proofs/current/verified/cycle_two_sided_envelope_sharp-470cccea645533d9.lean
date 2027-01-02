import Mathlib

-- simp.AI include begin: not_sq_dvd_of_squarefree sha256=a34d1da1957d7c850e6abfde2411a45e0d6742f4836fa1a858668691ba6f1277
theorem not_sq_dvd_of_squarefree (N s : ℕ) (hsq : Squarefree N) (hs : 2 ≤ s) : ¬ (s ^ 2 ∣ N) := by
  intro hdvd
  have hss : s * s ∣ N := by simpa [pow_two] using hdvd
  have hunit : IsUnit s := hsq s hss
  have hs1 : s = 1 := by simpa using hunit
  omega
-- simp.AI include end: not_sq_dvd_of_squarefree

-- simp.AI include begin: cycle_d'_primeFactors_disjoint sha256=7fdc5ece671ff99cbaf52af9053072fb93afcd038165893aa1ecc43e15d32210
theorem cycle_d'_primeFactors_disjoint (M N p : ℕ) (hcop : Nat.Coprime M N) (hp : Nat.Prime p) (hpm : p ∣ M) : Disjoint (M / p).primeFactors N.primeFactors := by
  rw [Finset.disjoint_left]
  intro r hr hrN
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ M / p := Nat.dvd_of_mem_primeFactors hr
  have hdiv : M / p ∣ M := ⟨p, (Nat.div_mul_cancel hpm).symm⟩
  have hrdM : r ∣ M := dvd_trans hrdvd hdiv
  have hrdN : r ∣ N := Nat.dvd_of_mem_primeFactors hrN
  have hgcd : r ∣ Nat.gcd M N := Nat.dvd_gcd hrdM hrdN
  rw [hcop.gcd_eq_one] at hgcd
  have h1 : r = 1 := Nat.dvd_one.mp hgcd
  exact (Nat.Prime.ne_one hrprime) h1
-- simp.AI include end: cycle_d'_primeFactors_disjoint

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

-- simp.AI include begin: two_side_recip_le_prime_envelope sha256=c38fd6256f5e0449c950ee2fe9f4d4d34ba31e7c33b4b88c2f57a044b453c04b
theorem two_side_recip_le_prime_envelope (A B : Finset ℕ) (hdisj : Disjoint A B)
    (hA : ∀ r ∈ A, Nat.Prime r) (hB : ∀ r ∈ B, Nat.Prime r) (p : ℕ)
    (hlt : ∀ r ∈ A ∪ B, r < p) :
    (∑ r ∈ A, (r : ℚ)⁻¹) + (∑ r ∈ B, (r : ℚ)⁻¹)
      ≤ ∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹ := by
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hlt r hr, ?_⟩
    rcases Finset.mem_union.mp hr with h | h
    · exact hA r h
    · exact hB r h
  · intro r _ _
    positivity
-- simp.AI include end: two_side_recip_le_prime_envelope
theorem cycle_two_sided_envelope_sharp (M N p d' : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ q ∈ M.primeFactors, M / q) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hp : Nat.Prime p) (hMform : M = p * d') (hlt : ∀ r ∈ d'.primeFactors ∪ N.primeFactors, r < p) (hge : (2 : ℚ) ≤ (N : ℚ) / (M : ℚ)) : (5 / 2 : ℚ) ≤ (∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹) + 1 / (p : ℚ) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hsumM : (∑ r ∈ M.primeFactors, (r : ℚ)⁻¹) = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hsumN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN hsqN, hNM]
  have hpne : p ≠ 0 := hp.ne_zero
  have hdpf : p.primeFactors = {p} := by
    ext r
    rw [Finset.mem_singleton, Nat.mem_primeFactors]
    constructor
    · intro h
      exact (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2.1
    · intro h
      subst h
      exact ⟨hp, dvd_rfl, hp.ne_zero⟩
  have hd0 : d' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hMform
    omega
  have hpf : M.primeFactors = insert p d'.primeFactors := by
    rw [hMform, Nat.primeFactors_mul hpne hd0, hdpf, Finset.singleton_union]
  have hpnot : p ∉ d'.primeFactors := by
    intro hmem
    have hpd : p ∣ d' := Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨k, hk⟩ := hpd
    have h2 : p ^ 2 ∣ M := by
      refine ⟨k, ?_⟩
      rw [hMform, hk, pow_two]
      ring
    exact not_sq_dvd_of_squarefree M p hsqM hp.two_le h2
  have hdsplit : (∑ r ∈ d'.primeFactors, (r : ℚ)⁻¹) = (N : ℚ) / (M : ℚ) - (p : ℚ)⁻¹ := by
    have h := hsumM
    rw [hpf, Finset.sum_insert hpnot] at h
    linarith
  have hpm : p ∣ M := ⟨d', hMform⟩
  have hmuldiv : p * (M / p) = M := Nat.mul_div_cancel' hpm
  have hdiv : M / p = d' := by
    apply Nat.mul_left_cancel hp.pos
    rw [hmuldiv, hMform]
  have hdisj : Disjoint d'.primeFactors N.primeFactors := by
    rw [← hdiv]
    exact cycle_d'_primeFactors_disjoint M N p hcop hp hpm
  have hA : ∀ r ∈ d'.primeFactors, Nat.Prime r :=
    fun r hr => (Nat.mem_primeFactors.mp hr).1
  have hB : ∀ r ∈ N.primeFactors, Nat.Prime r :=
    fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hle := two_side_recip_le_prime_envelope d'.primeFactors N.primeFactors hdisj hA hB p hlt
  have hle' : (N : ℚ) / (M : ℚ) - (p : ℚ)⁻¹ + (M : ℚ) / (N : ℚ)
      ≤ (∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹) := by
    rw [← hdsplit, ← hsumN]
    exact hle
  have hs0 : (0 : ℚ) < (N : ℚ) / (M : ℚ) := div_pos hNpos hMpos
  have hsne : (N : ℚ) / (M : ℚ) ≠ 0 := ne_of_gt hs0
  have hkey : (5 : ℚ) / 2 ≤ (N : ℚ) / (M : ℚ) + (M : ℚ) / (N : ℚ) := by
    have hself : (M : ℚ) / (N : ℚ) = ((N : ℚ) / (M : ℚ))⁻¹ := by
      rw [inv_div]
    rw [hself]
    have h1 : (0 : ℚ) ≤ ((N : ℚ) / (M : ℚ) - 2) * (2 * ((N : ℚ) / (M : ℚ)) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : ((N : ℚ) / (M : ℚ)) + ((N : ℚ) / (M : ℚ))⁻¹ - 5 / 2
        = (((N : ℚ) / (M : ℚ) - 2) * (2 * ((N : ℚ) / (M : ℚ)) - 1))
            / (2 * ((N : ℚ) / (M : ℚ))) := by
      field_simp [hsne]
      ring
    have hpos2 : (0 : ℚ) < 2 * ((N : ℚ) / (M : ℚ)) := by linarith
    have hnn := div_nonneg h1 (le_of_lt hpos2)
    rw [← hexp] at hnn
    linarith
  have hfinal : (5 : ℚ) / 2
      ≤ (∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹) + (p : ℚ)⁻¹ := by
    linarith
  rw [one_div]
  exact hfinal
