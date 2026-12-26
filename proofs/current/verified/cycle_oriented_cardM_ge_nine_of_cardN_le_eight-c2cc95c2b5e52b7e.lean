import Mathlib

-- deps first

-- simp.AI include begin: cycle_oriented_union_bound sha256=e0bca60983dd55f4394d6a4977bf867c37e4799beb332cbe79d30f2ee52246b0
-- deps first

-- simp.AI include begin: cycle_oriented_cardinality_bound sha256=9c1ea52478c6ce796b835ecfb6d4ce5399acc9196b0a78da0c8556d31a7c01b5
-- deps first

-- simp.AI include begin: cycle_reciprocal_asymmetry sha256=f835ed0b2e4d49017c6b41c5fcbedfcb3c816c8c4a77de825ab42bd90b305003
-- dependencies first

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

-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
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
theorem cycle_reciprocal_asymmetry (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ∧ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ < 1 := by
  obtain ⟨hS1, hS2, -⟩ := recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM
  have hMq : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hNq : (0 : ℚ) < (N : ℚ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hltq : (M : ℚ) < (N : ℚ) := by exact_mod_cast hlt
  constructor
  · rw [hS1]
    rw [lt_div_iff₀ hMq]
    simpa using hltq
  · rw [hS2]
    rw [div_lt_iff₀ hNq]
    simpa using hltq
-- simp.AI include end: cycle_reciprocal_asymmetry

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
theorem cycle_oriented_cardinality_bound (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ∧ 4 ≤ M.primeFactors.card := by
  have h1 : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    (cycle_reciprocal_asymmetry M N hM hN hsqM hsqN hMN hNM hlt).1
  have h2 : 4 ≤ M.primeFactors.card :=
    cycle_card_ge_four M N hM hN hcop hsqM hsqN hMN hNM hlt
  exact ⟨h1, h2⟩
-- simp.AI include end: cycle_oriented_cardinality_bound

-- simp.AI include begin: cycle_union_card_ge_seventeen sha256=69f77e16b4dd34120a4793052c03bdf4c8496ac016a51884b18ad3ba7cb32528
-- simp.AI include begin: cycle_union_card_lower_bound sha256=0b975194a1e025b660d516b4f7158a70b52b4819f2abbc4ee9458ea22085460c
-- union cardinality lower bound for a coprime squarefree derivative cycle

-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
theorem sum_inv_le_nth (r : ℕ → Prop) [DecidablePred r] (hinf : (Set.ofPred r).Infinite)
    (hpos : ∀ x, r x → 0 < x) :
    ∀ (n : ℕ) (T : Finset ℕ), T.card = n → (∀ p ∈ T, r p) →
      ∑ p ∈ T, (p : ℚ)⁻¹ ≤ ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hcard hT
    by_cases hTne : T.Nonempty
    · set m := T.max' hTne with hmdef
      have hmT : m ∈ T := Finset.max'_mem T hTne
      have hrm : r m := hT m hmT
      have hle : ∀ x ∈ T, x ≤ m := fun x hx => Finset.le_max' T x hx
      have hsub : T ⊆ (Finset.range (m + 1)).filter r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (hle x hx), hT x hx⟩
      have hcardle : T.card ≤ Nat.count r (m + 1) := by
        have h1 := Finset.card_le_card hsub
        have h2 : ((Finset.range (m + 1)).filter r).card = Nat.count r (m + 1) := by
          rw [Nat.count_eq_card_filter_range]
        rw [h2] at h1
        exact h1
      have hcount : Nat.count r (m + 1) = Nat.count r m + 1 :=
        Nat.count_succ_eq_succ_count hrm
      have hcardpos : 0 < n := by rw [← hcard]; exact Finset.card_pos.mpr hTne
      have hn1 : n - 1 ≤ Nat.count r m := by
        have hh := hcardle
        rw [hcard, hcount] at hh
        omega
      have hnth_le : Nat.nth r (n - 1) ≤ m := by
        have h0 : Nat.nth r (Nat.count r m) = m := Nat.nth_count hrm
        rw [← h0]
        exact Nat.nth_monotone hinf hn1
      have hnth_pos : 0 < Nat.nth r (n - 1) := hpos _ (Nat.nth_mem_of_infinite hinf (n - 1))
      have hinv : (m : ℚ)⁻¹ ≤ ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have h1 : ((Nat.nth r (n - 1) : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hnth_le
        have h2 : (0 : ℚ) < ((Nat.nth r (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnth_pos
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le h2 h1
      have hsplit : (m : ℚ)⁻¹ + ∑ p ∈ T.erase m, (p : ℚ)⁻¹ = ∑ p ∈ T, (p : ℚ)⁻¹ :=
        Finset.add_sum_erase T (fun p : ℕ => (p : ℚ)⁻¹) hmT
      have hcarderase : (T.erase m).card = n - 1 := by
        rw [Finset.card_erase_of_mem hmT, hcard]
      have hT' : ∀ p ∈ T.erase m, r p := fun p hp => hT p (Finset.mem_of_mem_erase hp)
      have ih' := ih (n - 1) (by omega) (T.erase m) hcarderase hT'
      have hrange : ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹
          = ∑ i ∈ Finset.range (n - 1), ((Nat.nth r i : ℕ) : ℚ)⁻¹
            + ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have hn : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn]
        rw [Finset.sum_range_succ]
      rw [hrange, ← hsplit]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne]
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg (fun i _ => by positivity)
-- simp.AI include end: sum_inv_le_nth

-- simp.AI include begin: nth_values sha256=95c9d37b42be5c3ac34b418dba01950bd9d24d2281e0cd2b95daab119a1380d7
theorem nth_of_count (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

theorem nth_values :
    (Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
      Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
      Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧ Nat.nth Nat.Prime 8 = 23) ∧
    (Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 0 = 3 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 1 = 5 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 2 = 7 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 3 = 11 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 4 = 13 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 5 = 17 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 6 = 19 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 7 = 23 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 8 = 29 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 9 = 31 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 10 = 37 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 11 = 41 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 12 = 43 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 13 = 47 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 14 = 53) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    exact nth_of_count _ _ _ (by norm_num) (by decide)
-- simp.AI include end: nth_values

theorem sum_inv_odd_prime_card_le_fifteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 15) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 6 / 5 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 15,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 15,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_odd_prime_card_le_fifteen

theorem cycle_union_card_lower_bound (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMsq : Squarefree M) (hNsq : Squarefree N) (hcop : Nat.Coprime M N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    16 ≤ (M.primeFactors ∪ N.primeFactors).card := by
  set U := M.primeFactors ∪ N.primeFactors with hUdef
  by_contra hlt
  have hcard : U.card ≤ 15 := by omega
  have hprod : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 :=
    (recip_sum_eq_div_of_cycle M N hM hN hMsq hNsq hMN hNM).2.2
  have hdisj : Disjoint M.primeFactors N.primeFactors := hcop.disjoint_primeFactors
  have hsum : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ∑ p ∈ U, (p : ℚ)⁻¹ := by
    rw [hUdef, Finset.sum_union hdisj]
  have hprimeU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    rw [hUdef, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hbound : ∑ p ∈ U, (p : ℚ)⁻¹ < 17 / 10 := by
    by_cases h2 : 2 ∈ U
    · have hb1 : ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ < 6 / 5 := by
        refine sum_inv_odd_prime_card_le_fifteen (U.erase 2) ?_ ?_ ?_
        · intro p hp
          exact hprimeU p (Finset.mem_of_mem_erase hp)
        · intro p hp
          exact Finset.ne_of_mem_erase hp
        · have hce : (U.erase 2).card = U.card - 1 := Finset.card_erase_of_mem h2
          omega
      have hsplit : (∑ p ∈ U, (p : ℚ)⁻¹)
          = (2 : ℚ)⁻¹ + ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ := by
        simpa using (Finset.add_sum_erase U (fun p : ℕ => (p : ℚ)⁻¹) h2).symm
      rw [hsplit]
      linarith
    · have hb2 : ∑ p ∈ U, (p : ℚ)⁻¹ < 6 / 5 :=
        sum_inv_odd_prime_card_le_fifteen U hprimeU
          (fun p hp hpe => h2 (hpe ▸ hp)) hcard
      linarith
  have hSnonneg : (0 : ℚ) ≤ ∑ p ∈ U, (p : ℚ)⁻¹ := by
    apply Finset.sum_nonneg
    intro p hp
    have := hprimeU p hp
    positivity
  have hsquare : 4 * ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))
      ≤ ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)) ^ 2 := by
    nlinarith [sq_nonneg ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
      - (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))]
  rw [hprod] at hsquare
  rw [hsum] at hsquare
  have hsq : (∑ p ∈ U, (p : ℚ)⁻¹) ^ 2 ≤ (17 / 10) ^ 2 := by
    nlinarith [hSnonneg, hbound]
  linarith
-- simp.AI include end: cycle_union_card_lower_bound

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1


theorem sum_inv_odd_prime_card_le_sixteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 16) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 6 / 5 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 16,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have hw15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count _ _ _ (by norm_num) (by decide)
  have h3 : ∑ i ∈ Finset.range 16,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hw15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith

theorem cycle_union_card_ge_seventeen (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMsq : Squarefree M) (hNsq : Squarefree N) (hcop : Nat.Coprime M N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    17 ≤ (M.primeFactors ∪ N.primeFactors).card := by
  set U := M.primeFactors ∪ N.primeFactors with hUdef
  by_contra hlt
  have hcard : U.card ≤ 16 := by omega
  have hprod : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 :=
    (recip_sum_eq_div_of_cycle M N hM hN hMsq hNsq hMN hNM).2.2
  have hdisj : Disjoint M.primeFactors N.primeFactors := hcop.disjoint_primeFactors
  have hsum : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ∑ p ∈ U, (p : ℚ)⁻¹ := by
    rw [hUdef, Finset.sum_union hdisj]
  have hprimeU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    rw [hUdef, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hbound : ∑ p ∈ U, (p : ℚ)⁻¹ < 17 / 10 := by
    by_cases h2 : 2 ∈ U
    · have hb1 : ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ < 6 / 5 := by
        refine sum_inv_odd_prime_card_le_sixteen (U.erase 2) ?_ ?_ ?_
        · intro p hp
          exact hprimeU p (Finset.mem_of_mem_erase hp)
        · intro p hp
          exact Finset.ne_of_mem_erase hp
        · have hce : (U.erase 2).card = U.card - 1 := Finset.card_erase_of_mem h2
          omega
      have hsplit : (∑ p ∈ U, (p : ℚ)⁻¹)
          = (2 : ℚ)⁻¹ + ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ := by
        simpa using (Finset.add_sum_erase U (fun p : ℕ => (p : ℚ)⁻¹) h2).symm
      rw [hsplit]
      linarith
    · have hb2 : ∑ p ∈ U, (p : ℚ)⁻¹ < 6 / 5 :=
        sum_inv_odd_prime_card_le_sixteen U hprimeU
          (fun p hp hpe => h2 (hpe ▸ hp)) hcard
      linarith
  have hSnonneg : (0 : ℚ) ≤ ∑ p ∈ U, (p : ℚ)⁻¹ := by
    apply Finset.sum_nonneg
    intro p hp
    have := hprimeU p hp
    positivity
  have hsquare : 4 * ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))
      ≤ ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)) ^ 2 := by
    nlinarith [sq_nonneg ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
      - (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))]
  rw [hprod] at hsquare
  rw [hsum] at hsquare
  have hsq : (∑ p ∈ U, (p : ℚ)⁻¹) ^ 2 ≤ (17 / 10) ^ 2 :=
    pow_le_pow_left₀ hSnonneg (le_of_lt hbound) 2
  norm_num at hsquare hsq
  linarith
-- simp.AI include end: cycle_union_card_ge_seventeen
theorem cycle_oriented_union_bound (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) : 4 ≤ M.primeFactors.card ∧ 17 ≤ M.primeFactors.card + N.primeFactors.card ∧ (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ∧ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ < 1 := by
  have hcard : 4 ≤ M.primeFactors.card :=
    (cycle_oriented_cardinality_bound M N hM hN hcop hsqM hsqN hMN hNM hlt).2
  have hsym := cycle_reciprocal_asymmetry M N hM hN hsqM hsqN hMN hNM hlt
  have hunion : 17 ≤ (M.primeFactors ∪ N.primeFactors).card :=
    cycle_union_card_ge_seventeen M N hM hN hsqM hsqN hcop hMN hNM
  have hle : (M.primeFactors ∪ N.primeFactors).card ≤ M.primeFactors.card + N.primeFactors.card :=
    Finset.card_union_le _ _
  exact ⟨hcard, by omega, hsym.1, hsym.2⟩
-- simp.AI include end: cycle_oriented_union_bound
theorem cycle_oriented_cardM_ge_nine_of_cardN_le_eight (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) (hcardN : N.primeFactors.card ≤ 8) : 9 ≤ M.primeFactors.card := by
  have h := cycle_oriented_union_bound M N hM hN hcop hsqM hsqN hMN hNM hlt
  omega
