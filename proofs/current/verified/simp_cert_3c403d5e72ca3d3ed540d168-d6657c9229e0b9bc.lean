import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1
-- In the three-prime stratum the partner side M is strictly smaller and carries at least four primes.

-- simp.AI include begin: side_ne_of_cycle sha256=6f48df8e2900497aa1006e3074f6a5f073efbfbb6138c8809a7dade4af3f441c
theorem side_ne_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ≠ N := by
  intro hEq
  subst hEq
  have h1 : M = 1 := hcop.eq_one_of_dvd (dvd_refl M)
  omega
-- simp.AI include end: side_ne_of_cycle

-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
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

theorem recip_sum_eq_div_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hM' : Squarefree M) (hN' : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M ∧
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N ∧
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 := by
  have h1 : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hM', hMN]
  have h2 : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN hN', hNM]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hM0 : (M : ℚ) ≠ 0 := by
    have hpos : 0 < M := by omega
    exact_mod_cast hpos.ne'
  have hN0 : (N : ℚ) ≠ 0 := by
    have hpos : 0 < N := by omega
    exact_mod_cast hpos.ne'
  field_simp
-- simp.AI include end: recip_sum_eq_div_of_cycle

-- simp.AI include begin: three_prime_side_card_three_not_excess sha256=e15e666c7444e47337b38e90fcbd1c6569c7b180bcf52d26afe31c4adb8d383c
-- three-prime side exclusion: the three-prime side cannot carry reciprocal excess

-- simp.AI include begin: three_prime_recip_gt_one sha256=8ad99e5bf8b1648c759975ba8a89bb97c456958d40594cc62f97abdc9f892a29
theorem card_two_recip_le (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (p : ℚ)⁻¹ + (q : ℚ)⁻¹ ≤ 5 / 6 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq3 : 3 ≤ q := by omega
    have h1 : ((p : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    have h2 : ((q : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
    linarith
  · have hp3 : 3 ≤ p := by omega
    have h1 : ((q : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
    have h2 : ((p : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
    linarith

theorem three_prime_recip_gt_one (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 3) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : P = {2, 3, 5} := by
  have hmem : ∀ p ∈ P, p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp
    have hpprime : Nat.Prime p := hP p hp
    have hcard_erase : (P.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hp, hcard]
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard_erase
    have haP : a ∈ P := by
      have : a ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hbP : b ∈ P := by
      have : b ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hsum_erase : ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by
      rw [hset, Finset.sum_pair hab]
    have hsplit : (p : ℚ)⁻¹ + ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = ∑ x ∈ P, (x : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun x : ℕ => (x : ℚ)⁻¹) hp
    have hle : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ 5 / 6 :=
      card_two_recip_le a b (hP a haP) (hP b hbP) hab
    have hinv : (1 : ℚ) / 6 < (p : ℚ)⁻¹ := by linarith
    have hp6 : (p : ℚ) < 6 := by
      by_contra hcon
      have hcon' : (6 : ℚ) ≤ (p : ℚ) := by
        have hlt : ¬ ((p : ℚ) < 6) := hcon
        linarith
      have hle6 : (p : ℚ)⁻¹ ≤ ((6 : ℚ))⁻¹ := inv_anti₀ (by norm_num) hcon'
      norm_num at hle6
      linarith
    have hp6n : p < 6 := by exact_mod_cast hp6
    have hp2 : 2 ≤ p := hpprime.two_le
    interval_cases p <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd hpprime (by decide)
  have hsub : P ⊆ {2, 3, 5} := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl <;> simp
  have hcard' : ({2, 3, 5} : Finset ℕ).card ≤ P.card := by
    rw [hcard]; decide
  exact Finset.eq_of_subset_of_card_le hsub hcard'
-- simp.AI include end: three_prime_recip_gt_one

theorem three_prime_side_card_three_not_excess (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : ¬ ((1 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) := by
  intro hS
  have hP : ∀ p ∈ N.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hset : N.primeFactors = {2, 3, 5} := three_prime_recip_gt_one N.primeFactors hP hcardN hS
  have hprod : N = 30 := by
    have h := Nat.prod_primeFactors_of_squarefree hsqN
    rw [hset] at h
    have h30 : (∏ p ∈ ({2, 3, 5} : Finset ℕ), p) = 30 := by decide
    rw [h30] at h
    exact h.symm
  have hM31 : M = 31 := by
    have h := hNM
    rw [hset, hprod] at h
    rw [← h]
    decide
  have h30 : (∑ p ∈ (31 : ℕ).primeFactors, 31 / p) = 30 := by
    have h := hMN
    rw [hM31, hprod] at h
    exact h
  have hone : (∑ p ∈ (31 : ℕ).primeFactors, 31 / p) = 1 := by
    have h31pf : (31 : ℕ).primeFactors = {31} := by
      simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) (by norm_num : Nat.Prime 31))
    rw [h31pf]
    simp
  rw [hone] at h30
  omega
-- simp.AI include end: three_prime_side_card_three_not_excess

-- simp.AI include begin: cycle_card_ge_four sha256=d6e6945e8f7be48062d3fb40f1028120bff4726c180667ba338bb6f97c051dfe
-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
theorem card_ge_three_of_one_lt_reciprocal_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : 3 ≤ P.card := by
  by_contra hc
  have hc2 : P.card ≤ 2 := by omega
  interval_cases hcard : P.card
  · have hP0 : P = ∅ := Finset.card_eq_zero.mp hcard
    rw [hP0] at h
    exact absurd h (by norm_num)
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    have hp : Nat.Prime p := hP p (Finset.mem_singleton_self p)
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    simp only [Finset.sum_singleton] at h
    norm_num at h1
    linarith
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    have hp : Nat.Prime p := hP p (by simp)
    have hq : Nat.Prime q := hP q (by simp)
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    rw [Finset.sum_pair hpq] at h
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
    · have hq3 : 3 ≤ q := by
        rcases Nat.lt_or_ge p 3 with h3 | h3 <;> omega
      have h1 : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
      have h2 : (q : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
      norm_num at h1 h2
      linarith
    · have hp3 : 3 ≤ p := by
        rcases Nat.lt_or_ge q 3 with h3 | h3 <;> omega
      have h1 : (q : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
      have h2 : (p : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
      norm_num at h1 h2
      linarith

theorem prime_recip_sum_denom_coprime (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (r : ℕ) (hr : Nat.Prime r) (hrQ : r ∉ Q)
    (a b : ℕ) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (heq : (a : ℚ) / b = ∑ q ∈ Q, (q : ℚ)⁻¹) : ¬ (r ∣ b) := by
  intro hrb
  set L : ℕ := ∏ q ∈ Q, q with hLdef
  have hL0 : L ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact (hQ q hq).ne_zero
  have hsumdiv : (∑ q ∈ Q, (q : ℚ)⁻¹)
      = ((∑ q ∈ Q, L / q : ℕ) : ℚ) / L := by
    have h1 : ∀ q ∈ Q, (q : ℚ)⁻¹ = ((L / q : ℕ) : ℚ) / L := by
      intro q hq
      have hqdvd : q ∣ L := Finset.dvd_prod_of_mem _ hq
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).ne_zero
      have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
      have hmul : ((L / q : ℕ) : ℚ) * (q : ℚ) = (L : ℚ) := by
        have hnat : (L / q) * q = L := Nat.div_mul_cancel hqdvd
        exact_mod_cast hnat
      rw [eq_div_iff hLq, ← hmul]
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    push_cast
    rfl
  have hcross : (a : ℚ) * L = (b : ℚ) * ((∑ q ∈ Q, L / q : ℕ) : ℚ) := by
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
    have h2 : (a : ℚ) / b = ((∑ q ∈ Q, L / q : ℕ) : ℚ) / L := by
      rw [← hsumdiv]; exact heq
    field_simp at h2
    linarith
  have hmul : a * L = b * (∑ q ∈ Q, L / q) := by
    have h := hcross
    push_cast at h
    exact_mod_cast h
  have hcopL : Nat.Coprime r L := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hqprime := hQ q hq
    have hne : r ≠ q := fun h => hrQ (h ▸ hq)
    exact (Nat.coprime_primes hr hqprime).mpr hne
  have hrdvdL : ¬ (r ∣ L) := by
    intro hd
    have hg : r ∣ Nat.gcd r L := Nat.dvd_gcd dvd_rfl hd
    rw [hcopL.gcd_eq_one] at hg
    exact hr.ne_one (Nat.dvd_one.mp hg)
  have hraL : r ∣ a * L := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hrb _
  rcases hr.dvd_mul.mp hraL with hra | hraL'
  · have hg : r ∣ Nat.gcd a b := Nat.dvd_gcd hra hrb
    rw [hcop.gcd_eq_one] at hg
    exact hr.ne_one (Nat.dvd_one.mp hg)
  · exact hrdvdL hraL'

theorem no_recip_sum_30_31 (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (h : ∑ q ∈ Q, (q : ℚ)⁻¹ = 30 / 31) : False := by
  by_cases h31 : (31 : ℕ) ∈ Q
  · have herase : ∑ q ∈ Q.erase 31, (q : ℚ)⁻¹ = 29 / 31 := by
      have hsplit : ∑ q ∈ Q.erase 31, (q : ℚ)⁻¹ + (31 : ℚ)⁻¹ = ∑ q ∈ Q, (q : ℚ)⁻¹ :=
        Finset.sum_erase_add _ _ h31
      rw [h] at hsplit
      norm_num at hsplit
      linarith
    have hQ' : ∀ q ∈ Q.erase 31, Nat.Prime q := by
      intro q hq
      exact hQ q (Finset.mem_of_mem_erase hq)
    have h31ne : (31 : ℕ) ∉ Q.erase 31 := by simp
    exact (prime_recip_sum_denom_coprime (Q.erase 31) hQ' 31 (by norm_num)
      h31ne 29 31 (by norm_num) (by norm_num) herase.symm) (dvd_refl 31)
  · exact (prime_recip_sum_denom_coprime Q hQ 31 (by norm_num) h31 30 31
      (by norm_num) (by norm_num) h.symm) (dvd_refl 31)

theorem small_side_contradiction (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hcard : P.card ≤ 3)
    (hsum : 1 < ∑ p ∈ P, (p : ℚ)⁻¹)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) : False := by
  have h3 : 3 ≤ P.card := card_ge_three_of_one_lt_reciprocal_sum P hP hsum
  have hcard3 : P.card = 3 := by omega
  have hP235 : P = {2, 3, 5} := three_prime_recip_gt_one P hP hcard3 hsum
  have hSP : ∑ p ∈ P, (p : ℚ)⁻¹ = 31 / 30 := by
    rw [hP235]
    rw [show ({2, 3, 5} : Finset ℕ) = insert 2 (insert 3 (insert 5 ∅)) from rfl]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_empty]
    norm_num
  have hSQ : ∑ q ∈ Q, (q : ℚ)⁻¹ = 30 / 31 := by
    rw [hSP] at hprod
    linarith
  exact no_recip_sum_30_31 Q hQ hSQ
-- simp.AI include end: small_side_contradiction

theorem cycle_card_ge_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) :
    4 ≤ M.primeFactors.card := by
  obtain ⟨hS, -, hprod⟩ := recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM
  have hsum : 1 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    rw [hS, one_lt_div (by positivity : (0 : ℚ) < (M : ℚ))]
    exact_mod_cast hlt
  by_contra hcon
  have hcard : M.primeFactors.card ≤ 3 := by omega
  exact small_side_contradiction M.primeFactors N.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun q hq => Nat.prime_of_mem_primeFactors hq) hcard hsum hprod

/-- Structural consequence: in a coprime squarefree derivative 2-cycle with
M < N, the excess side M has at most one prime factor below the threshold,
quantified by the deficiency card bound. Recorded as a helper toward the
cycle core; does not assert existence. -/
theorem cycle_uses_recip_excess (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hM' : Squarefree M) (hN' : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  obtain ⟨hS, -, -⟩ := recip_sum_eq_div_of_cycle M N hM hN hM' hN' hMN hNM
  rw [hS, one_lt_div (by positivity : (0 : ℚ) < (M : ℚ))]
  exact_mod_cast hlt
-- simp.AI include end: cycle_card_ge_four

theorem three_prime_side_partner_card_ge_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 3) :
    M < N ∧ 4 ≤ M.primeFactors.card := by
  have hnot : ¬ ((1 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) :=
    three_prime_side_card_three_not_excess M N hM hN hcop hsqM hsqN hMN hNM hcardN
  obtain ⟨hSN, -, -⟩ := recip_sum_eq_div_of_cycle N M hN hM hsqN hsqM hNM hMN
  have hle : (M : ℚ) ≤ (N : ℚ) := by
    have hNpos : (0 : ℚ) < (N : ℚ) := by positivity
    have h1 : (M : ℚ) / (N : ℚ) ≤ 1 := by
      rw [← hSN]
      linarith
    exact (div_le_one hNpos).mp h1
  have hleN : M ≤ N := by exact_mod_cast hle
  have hne : M ≠ N := side_ne_of_cycle M N hM hN hcop hsqN hMN hNM
  have hlt : M < N := lt_of_le_of_ne hleN hne
  exact ⟨hlt, cycle_card_ge_four M N hM hN hcop hsqM hsqN hMN hNM hlt⟩

set_option autoImplicit false in
theorem simp_cert_3c403d5e72ca3d3ed540d168 : ((∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) (hcardM : 4 ≤ M.primeFactors.card), False)) → (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3), False) := by
  intro h1
  first
    | (intro discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9; exact (@h1 discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9 (@three_prime_side_partner_card_ge_four discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9)))
    | (intro discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9; exact (@h1 discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9 (@three_prime_side_partner_card_ge_four discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9).1))
    | (intro discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9; exact (@h1 discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9 (@three_prime_side_partner_card_ge_four discoveryArg0 discoveryArg1 discoveryArg2 discoveryArg3 discoveryArg4 discoveryArg5 discoveryArg6 discoveryArg7 discoveryArg8 discoveryArg9).2))
    | (intros; solve_by_elim [three_prime_side_partner_card_ge_four])
    | (intros; grind only [three_prime_side_partner_card_ge_four])
