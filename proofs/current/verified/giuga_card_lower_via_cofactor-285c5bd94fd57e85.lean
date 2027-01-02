-- staged: identity dependency + new bound

-- simp.AI include begin: giuga_cofactor_recip_identity sha256=c252bab5c9d51c3067393153f67c2f4fb06cba1d94eb95e640b4c421dc12b0a9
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

theorem giuga_largest_prime_exact_quotient (M q : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hq : q ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    q * (2 * (M / q) - (∑ p ∈ (M / q).primeFactors, (M / q) / p)) = M / q + 4 := by
  have hdvd : q ∣ M := (Nat.mem_primeFactors.mp hq).2.1
  have haq : (M / q) * q = M := Nat.div_mul_cancel hdvd
  have hsplit := deriv_split_prime_factor M q hM hsq hq
  rw [h] at hsplit
  set S := ∑ p ∈ (M / q).primeFactors, (M / q) / p with hS
  have hsplit' : 2 * M - 4 = M / q + q * S := by rw [hS]; exact hsplit
  rw [Nat.mul_sub_left_distrib]
  have h2 : q * (2 * (M / q)) = 2 * M := by
    rw [show q * (2 * (M / q)) = 2 * ((M / q) * q) by ring, haq]
  rw [h2]
  have h2M : 2 * M = (M / q + 4) + q * S := by
    have h4 : 2 * M = (2 * M - 4) + 4 := by omega
    rw [h4, hsplit']
    ring
  have hle : q * S ≤ 2 * M := by rw [h2M]; exact Nat.le_add_left _ _
  rw [Nat.sub_eq_iff_eq_add hle]
  exact h2M

theorem giuga_cofactor_recip_identity (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    (∑ t ∈ (M / r).primeFactors, (t : ℚ)⁻¹) = 2 - (r : ℚ)⁻¹ - 4 / (M : ℚ) := by
  have hr_dvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
  have hr_prime : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  set X := M / r with hXdef
  set S := ∑ p ∈ X.primeFactors, X / p with hSdef
  have hMr : r * X = M := by rw [hXdef]; exact Nat.mul_div_cancel' hr_dvd
  have hX0 : X ≠ 0 := by
    intro hz; rw [hz, Nat.mul_zero] at hMr; omega
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr_prime.ne_zero
  have hXq : (X : ℚ) ≠ 0 := by exact_mod_cast hX0
  have hq := giuga_largest_prime_exact_quotient M r hM hsq hr h
  have hqXS : r * (2 * X - S) = X + 4 := by
    have h1 : M / r = X := hXdef.symm
    have h2 : (∑ p ∈ (M / r).primeFactors, (M / r) / p) = S := by
      rw [← hXdef, ← hSdef]
    rw [h2, h1] at hq
    exact hq
  have hsub : S ≤ 2 * X := by
    by_contra hc; push_neg at hc
    have hz : 2 * X - S = 0 := by omega
    rw [hz, Nat.mul_zero] at hqXS
    omega
  have hterm : ∀ t ∈ X.primeFactors,
      (t : ℚ)⁻¹ = ((X / t : ℕ) : ℚ) * (X : ℚ)⁻¹ := by
    intro t ht
    have ht_prime : Nat.Prime t := (Nat.mem_primeFactors.mp ht).1
    have ht_dvd : t ∣ X := (Nat.mem_primeFactors.mp ht).2.1
    have hXt : t * (X / t) = X := Nat.mul_div_cancel' ht_dvd
    have h1 : (X : ℚ) = (t : ℚ) * ((X / t : ℕ) : ℚ) := by
      conv_lhs => rw [← hXt]
      push_cast; ring
    have h2 : ((X / t : ℕ) : ℚ) ≠ 0 := by
      intro hz
      have : (X : ℚ) = 0 := by rw [h1, hz, mul_zero]
      exact hXq this
    rw [h1, mul_inv, mul_comm ((t : ℚ)⁻¹) (((X / t : ℕ) : ℚ)⁻¹), ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hsum : (∑ t ∈ X.primeFactors, (t : ℚ)⁻¹) = (S : ℚ) * (X : ℚ)⁻¹ := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    rw [hSdef]
    push_cast
    rfl
  have hqQ : (r : ℚ) * (2 * (X : ℚ) - (S : ℚ)) = (X : ℚ) + 4 := by
    have hc := congrArg (fun z : ℕ => (z : ℚ)) hqXS
    rw [Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_add] at hc
    push_cast at hc
    simpa using hc
  have h2 : 2 * (X : ℚ) - (S : ℚ) = ((X : ℚ) + 4) / (r : ℚ) := by
    field_simp
    linear_combination hqQ
  have hSeq : (S : ℚ) = 2 * (X : ℚ) - ((X : ℚ) + 4) / (r : ℚ) := by
    linarith [h2]
  rw [hsum, hSeq, ← hMr]
  push_cast
  field_simp
  ring
-- simp.AI include end: giuga_cofactor_recip_identity

theorem giuga_card_lower_via_cofactor (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    (2 : ℚ) * r - 1 - 4 * r / (M : ℚ) ≤ ((M / r).primeFactors.card : ℚ) := by
  have hr_prime : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hr_dvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
  have hMr : r * (M / r) = M := Nat.mul_div_cancel' hr_dvd
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_prime.pos
  have hMne0 : M ≠ 0 := by omega
  have hMq : (M : ℚ) ≠ 0 := by positivity
  have hmem : ∀ t ∈ (M / r).primeFactors, r ≤ t := by
    intro t ht
    have ht_prime : Nat.Prime t := (Nat.mem_primeFactors.mp ht).1
    have ht_dvdX : t ∣ (M / r) := (Nat.mem_primeFactors.mp ht).2.1
    have hX_dvd_M : (M / r) ∣ M := ⟨r, by rw [mul_comm]; exact hMr.symm⟩
    have ht_dvdM : t ∣ M := dvd_trans ht_dvdX hX_dvd_M
    exact hrmin t (Nat.mem_primeFactors.mpr ⟨ht_prime, ht_dvdM, hMne0⟩)
  have hterm : ∀ t ∈ (M / r).primeFactors, (t : ℚ)⁻¹ ≤ (r : ℚ)⁻¹ := by
    intro t ht
    have htpos : (0 : ℚ) < (t : ℚ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp ht).1.pos
    have hrt : (r : ℚ) ≤ (t : ℚ) := by exact_mod_cast hmem t ht
    have h := one_div_le_one_div_of_le hrpos hrt
    simpa [one_div] using h
  have hsum_le : (∑ t ∈ (M / r).primeFactors, (t : ℚ)⁻¹)
      ≤ ((M / r).primeFactors.card : ℚ) * (r : ℚ)⁻¹ := by
    calc (∑ t ∈ (M / r).primeFactors, (t : ℚ)⁻¹)
        ≤ ∑ t ∈ (M / r).primeFactors, (r : ℚ)⁻¹ := Finset.sum_le_sum hterm
      _ = ((M / r).primeFactors.card : ℚ) * (r : ℚ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hid := giuga_cofactor_recip_identity M r hM hsq hr h
  rw [hid] at hsum_le
  have hrq : (r : ℚ) ≠ 0 := by positivity
  have hmul : (r : ℚ) * (2 - (r : ℚ)⁻¹ - 4 / (M : ℚ))
      ≤ (r : ℚ) * (((M / r).primeFactors.card : ℚ) * (r : ℚ)⁻¹) :=
    mul_le_mul_of_nonneg_left hsum_le (le_of_lt hrpos)
  have hlhs : (r : ℚ) * (2 - (r : ℚ)⁻¹ - 4 / (M : ℚ))
      = 2 * (r : ℚ) - 1 - 4 * (r : ℚ) / (M : ℚ) := by
    field_simp
  have hrhs : (r : ℚ) * (((M / r).primeFactors.card : ℚ) * (r : ℚ)⁻¹)
      = ((M / r).primeFactors.card : ℚ) := by
    field_simp
  rw [hlhs, hrhs] at hmul
  exact hmul
