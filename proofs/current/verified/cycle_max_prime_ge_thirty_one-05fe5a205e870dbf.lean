import Mathlib

-- simp.AI include begin: cycle_max_prime_ge_thirty sha256=7b2be64a0d13fa276586c2f48572dac633298248a03a366a876fc444256c19ef
theorem deriv_mul_coprime (a b : ℕ) (h : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hsa : Squarefree a) (hsb : Squarefree b) :
    (∑ p ∈ (a * b).primeFactors, (a * b) / p)
      = a * (∑ q ∈ b.primeFactors, b / q) + b * (∑ p ∈ a.primeFactors, a / p) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hdisj : Disjoint a.primeFactors b.primeFactors := h.disjoint_primeFactors
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  have h1 : ∑ q ∈ a.primeFactors, (a * b) / q
      = b * ∑ p ∈ a.primeFactors, a / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    have hstep : a * b / q = b * (a / q) := by
      rw [mul_comm a b, Nat.mul_div_assoc _ hqd]
    rw [hstep, mul_comm]
  have h2 : ∑ q ∈ b.primeFactors, (a * b) / q
      = a * ∑ q ∈ b.primeFactors, b / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ b := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.mul_div_assoc _ hqd]
  rw [hpf, Finset.sum_union hdisj, h1, h2]
  ring

theorem cycle_product_recip_identity (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : (∑ p ∈ (M * N).primeFactors, ((p : ℚ))⁻¹) = ((M : ℚ) ^ 2 + (N : ℚ) ^ 2) / ((M : ℚ) * (N : ℚ)) := by
  have hD : (∑ p ∈ (M * N).primeFactors, (M * N) / p) = M * M + N * N := by
    have h := deriv_mul_coprime M N hcop hM hN hsqM hsqN
    rw [hMN, hNM] at h
    rw [h]
  have hMne : (M : ℚ) ≠ 0 := by
    have h0 : (0:ℕ) < M := by omega
    exact_mod_cast (ne_of_gt h0)
  have hNne : (N : ℚ) ≠ 0 := by
    have h0 : (0:ℕ) < N := by omega
    exact_mod_cast (ne_of_gt h0)
  have hmul : (∑ p ∈ (M * N).primeFactors, ((p : ℚ))⁻¹) * ((M : ℚ) * (N : ℚ))
      = ((∑ p ∈ (M * N).primeFactors, (M * N) / p : ℕ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have hp_dvd : p ∣ M * N := Nat.dvd_of_mem_primeFactors hp
    have hp_ne : (p : ℚ) ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact_mod_cast this
    have hcast : ((M * N / p : ℕ) : ℚ) * (p : ℚ) = (M : ℚ) * (N : ℚ) := by
      have h := Nat.div_mul_cancel hp_dvd
      have h' : ((M * N / p : ℕ) : ℚ) * (p : ℚ) = ((M * N : ℕ) : ℚ) := by
        exact_mod_cast h
      rw [h', Nat.cast_mul]
    rw [← hcast, mul_comm ((M * N / p : ℕ) : ℚ) (p : ℚ), ← mul_assoc,
      inv_mul_cancel₀ hp_ne, one_mul]
  have hsum : (∑ p ∈ (M * N).primeFactors, ((p : ℚ))⁻¹) = ((M * M + N * N : ℕ) : ℚ) / ((M : ℚ) * (N : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hMne hNne)]
    rw [hmul, hD]
  rw [hsum]
  push_cast
  ring

theorem cycle_product_recip_sum_gt_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (2 : ℚ) < ∑ p ∈ (M * N).primeFactors, (p : ℚ)⁻¹ := by
  rw [cycle_product_recip_identity M N hM hN hcop hsqM hsqN hMN hNM]
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hne : (M : ℚ) ≠ (N : ℚ) := by
    intro h
    have hMN_eq : M = N := by exact_mod_cast h
    have hgcd := hcop.gcd_eq_one
    rw [hMN_eq, Nat.gcd_self] at hgcd
    omega
  have hdiff : (0 : ℚ) < ((M : ℚ) - (N : ℚ)) ^ 2 := by
    have h' : (M : ℚ) - (N : ℚ) ≠ 0 := sub_ne_zero.mpr hne
    positivity
  have hdenom : (0 : ℚ) < (M : ℚ) * (N : ℚ) := mul_pos hMpos hNpos
  rw [lt_div_iff₀ hdenom]
  nlinarith [hdiff]

set_option maxRecDepth 100000 in
theorem cycle_max_prime_ge_thirty (M N r : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hr : r ∈ (M * N).primeFactors)
    (hmax : ∀ s ∈ (M * N).primeFactors, s ≤ r) :
    30 ≤ r := by
  by_contra hcon
  have hr29 : r ≤ 29 := by omega
  have hgt : (2 : ℚ) < ∑ p ∈ (M * N).primeFactors, (p : ℚ)⁻¹ :=
    cycle_product_recip_sum_gt_two M N hM hN hcop hsqM hsqN hMN hNM
  have hsub : (M * N).primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ r := hmax p hp
    have h2 : 2 ≤ p := hpr.two_le
    have h29 : p ≤ 29 := le_trans hle hr29
    interval_cases p <;> first | exact absurd hpr (by decide) | simp
  have hle : ∑ p ∈ (M * N).primeFactors, (p : ℚ)⁻¹ ≤
      ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (p : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => inv_nonneg.mpr (Nat.cast_nonneg x))
  have hval : (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (p : ℚ)⁻¹) < 2 := by
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  linarith

-- (dependency block moved above the theorem to satisfy Lean declaration order)
-- simp.AI include end: cycle_max_prime_ge_thirty

theorem cycle_max_prime_ge_thirty_one (M N r : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hr : r ∈ (M * N).primeFactors)
    (hmax : ∀ s ∈ (M * N).primeFactors, s ≤ r) :
    31 ≤ r := by
  have h30 : 30 ≤ r :=
    cycle_max_prime_ge_thirty M N r hM hN hcop hsqM hsqN hMN hNM hr hmax
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hne : r ≠ 30 := by
    intro h
    rw [h] at hpr
    exact absurd hpr (by decide)
  omega
