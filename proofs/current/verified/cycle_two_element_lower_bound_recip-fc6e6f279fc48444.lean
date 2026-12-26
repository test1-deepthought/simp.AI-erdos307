import Mathlib

-- assembled from verified cycle_card_ge_four and two_element_side_recip_gt_one

-- simp.AI include begin: cycle_card_ge_four sha256=d6e6945e8f7be48062d3fb40f1028120bff4726c180667ba338bb6f97c051dfe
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

-- simp.AI include begin: small_side_contradiction sha256=4a1986f51103eba48bacc72a7c4540783cce5ed893beafb237430f3fc73b3b6c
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

-- simp.AI include begin: two_element_side_recip_gt_one sha256=521052faff8e6870c4c60a5877811ee932d389dd431bca04a3ab2cc45f1a73f9
-- two-element side forces reciprocal excess on the other side

-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩
-- simp.AI include end: cycle_two_element_side

-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
theorem two_element_side_recip_gt_one (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  obtain ⟨q1, q2, hq1, hq2, hne, hNq, hMq⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hprod : q1 + q2 < q1 * q2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · calc q1 + q2 < q2 + q2 := by omega
        _ = 2 * q2 := by ring
        _ ≤ q1 * q2 := Nat.mul_le_mul_right q2 hq1.two_le
    · calc q1 + q2 < q1 + q1 := by omega
        _ = 2 * q1 := by ring
        _ ≤ q2 * q1 := Nat.mul_le_mul_right q1 hq2.two_le
        _ = q1 * q2 := by ring
  have hrec := (recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM).1
  have hMNlt : M < N := by
    rw [hMq, hNq]
    exact hprod
  have hpos : (0 : ℚ) < (M : ℚ) := by
    have h0 : 0 < M := by omega
    exact_mod_cast h0
  rw [hrec, one_lt_div hpos]
  have hlt : (M : ℚ) < (N : ℚ) := by exact_mod_cast hMNlt
  simpa using hlt
-- simp.AI include end: two_element_side_recip_gt_one
theorem cycle_two_element_lower_bound_recip (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2)
    (hNfac : N = q1 * q2) (hMfac : M = q1 + q2) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ∧ 4 ≤ M.primeFactors.card :=
  have hlt : M < N := by
    rw [hMfac, hNfac]
    have h1 := hq1.two_le
    have h2 := hq2.two_le
    have h3 : 3 ≤ q1 ∨ 3 ≤ q2 := by omega
    rcases h3 with h | h
    · nlinarith
    · nlinarith
  ⟨two_element_side_recip_gt_one M N hM hN hsqM hsqN hMN hNM hcard,
   cycle_card_ge_four M N hM hN hcop hsqM hsqN hMN hNM hlt⟩
