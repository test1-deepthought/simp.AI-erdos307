import Mathlib

-- simp.AI include begin: three_prime_side_partner_excess sha256=dd28ea09d02ef1964402d0b7c75de4b52ed0710cc54e2bdd5fc81b33a5ba9feb
-- dependencies included below

-- simp.AI include begin: three_prime_side_le sha256=0be6ce48c6e85d8faf378d30f8634af2006975ea55bf82711f7bd5ce7a068728
-- dependencies included below

-- simp.AI include begin: three_prime_side_card_three_not_excess_alt sha256=b18d304adc15e6c22b30ef3c3da838b23ea6841e5f03b6858e8fa58354686037
-- alternative cycle-form restatement appended below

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

theorem three_prime_side_card_three_not_excess_alt (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : ¬ (1 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ :=
  three_prime_side_card_three_not_excess M N hM hN hcop hsqM hsqN hMN hNM hcardN
-- simp.AI include end: three_prime_side_card_three_not_excess_alt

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

theorem three_prime_side_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : M ≤ N := by
  have hnot := three_prime_side_card_three_not_excess_alt M N hM hN hcop hsqM hsqN hMN hNM hcardN
  have hinv : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    have h := inv_sum_eq_div N hN hsqN
    rw [hNM] at h
    exact h
  rw [hinv] at hnot
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    exact_mod_cast (show 0 < N by omega)
  by_contra hcon
  push_neg at hcon
  apply hnot
  rw [lt_div_iff₀ hNpos]
  norm_num
  exact_mod_cast hcon
-- simp.AI include end: three_prime_side_le

-- simp.AI include begin: side_ne_of_cycle sha256=6f48df8e2900497aa1006e3074f6a5f073efbfbb6138c8809a7dade4af3f441c
theorem side_ne_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ≠ N := by
  intro hEq
  subst hEq
  have h1 : M = 1 := hcop.eq_one_of_dvd (dvd_refl M)
  omega
-- simp.AI include end: side_ne_of_cycle

theorem three_prime_side_partner_excess (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : M < N ∧ (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hle : M ≤ N := three_prime_side_le M N hM hN hcop hsqM hsqN hMN hNM hcardN
  have hne : M ≠ N := side_ne_of_cycle M N hM hN hcop hsqN hMN hNM
  have hlt : M < N := lt_of_le_of_ne hle hne
  refine ⟨hlt, ?_⟩
  have hinv : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    have h := inv_sum_eq_div M hM hsqM
    rw [hMN] at h
    exact h
  rw [hinv]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    exact_mod_cast (show 0 < M by omega)
  rw [lt_div_iff₀ hMpos]
  norm_num
  exact_mod_cast hlt
-- simp.AI include end: three_prime_side_partner_excess

-- simp.AI include begin: three_prime_side_factor_form_ordered sha256=e9a575a119791b078f6bc13090bd97d0fd8a560725aced424b415d63b637eb42
theorem prod_primeFactors_squarefree' (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem three_prime_side_factor_form_ordered (N : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hcard : N.primeFactors.card = 3) :
    ∃ q1 q2 q3 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ Nat.Prime q3 ∧ q1 < q2 ∧ q2 < q3 ∧
      N = q1 * q2 * q3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hcard
  have hpx : x ∈ N.primeFactors := by rw [hS]; simp
  have hpy : y ∈ N.primeFactors := by rw [hS]; simp
  have hpz : z ∈ N.primeFactors := by rw [hS]; simp
  have hPx : Nat.Prime x := Nat.prime_of_mem_primeFactors hpx
  have hPy : Nat.Prime y := Nat.prime_of_mem_primeFactors hpy
  have hPz : Nat.Prime z := Nat.prime_of_mem_primeFactors hpz
  have hprod : N = x * y * z := by
    have h := prod_primeFactors_squarefree' N hsq
    rw [hS] at h
    rw [h]
    simp [hxy, hxz, hyz]
    ring
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact ⟨x, y, z, hPx, hPy, hPz, h1, h2, hprod⟩
    · have hzy : z < y := h2
      rcases lt_or_gt_of_ne hxz with h3 | h3
      · exact ⟨x, z, y, hPx, hPz, hPy, h3, hzy, by rw [hprod]; ring⟩
      · have hzx : z < x := h3
        exact ⟨z, x, y, hPz, hPx, hPy, hzx, h1, by rw [hprod]; ring⟩
  · have hyx : y < x := h1
    rcases lt_or_gt_of_ne hxz with h3 | h3
    · have hxz' : x < z := h3
      exact ⟨y, x, z, hPy, hPx, hPz, hyx, hxz', by rw [hprod]; ring⟩
    · have hzx : z < x := h3
      rcases lt_or_gt_of_ne hyz with h2 | h2
      · exact ⟨y, z, x, hPy, hPz, hPx, h2, hzx, by rw [hprod]; ring⟩
      · have hzy : z < y := h2
        exact ⟨z, y, x, hPz, hPy, hPx, hzy, hyx, by rw [hprod]; ring⟩
-- simp.AI include end: three_prime_side_factor_form_ordered

-- simp.AI include begin: three_prime_side_deriv_eq_prod sha256=58bc5669c7d0f7edf5020a5d6ccf0e2d2ada886b84888cfe45ffd248a1c804e2
-- three_prime_side_deriv_eq_prod: assembled below from three_prime_side_deriv_eq_prod_core

-- simp.AI include begin: three_prime_side_deriv_eq_prod_core sha256=7554f3483bc0187f726d0082e4aab8c15a42c47b1bd5d2242790cf2f43e8f3a2
theorem three_prime_side_deriv_eq_prod_core (N q1 q2 q3 : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hcardN : N.primeFactors.card = 3) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3) :
    (∑ q ∈ N.primeFactors, N / q) = q1 * q2 + q1 * q3 + q2 * q3 := by
  have hset : N.primeFactors = {q1, q2, q3} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      rw [hNfac] at hdvd
      rcases (hp.dvd_mul).mp hdvd with h12' | h3
      · rcases (hp.dvd_mul).mp h12' with h1 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp1).mp h1)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp h2))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp3).mp h3))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hp1, by rw [hNfac]; exact ⟨q2 * q3, by ring⟩, by omega⟩
      · exact ⟨hp2, by rw [hNfac]; exact ⟨q1 * q3, by ring⟩, by omega⟩
      · exact ⟨hp3, by rw [hNfac]; exact ⟨q1 * q2, by ring⟩, by omega⟩
  have hne12 : q1 ≠ q2 := by omega
  have hne13 : q1 ≠ q3 := by omega
  have hne23 : q2 ≠ q3 := by omega
  rw [hset, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton]
  have d1 : N / q1 = q2 * q3 := by
    have e : N = q1 * (q2 * q3) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q2 * q3) hp1.pos
  have d2 : N / q2 = q1 * q3 := by
    have e : N = q2 * (q1 * q3) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q1 * q3) hp2.pos
  have d3 : N / q3 = q1 * q2 := by
    have e : N = q3 * (q1 * q2) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q1 * q2) hp3.pos
  rw [d1, d2, d3]
  ring
-- simp.AI include end: three_prime_side_deriv_eq_prod_core

theorem three_prime_side_deriv_eq_prod (M N q1 q2 q3 : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hcardN : N.primeFactors.card = 3) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M = q1 * q2 + q1 * q3 + q2 * q3 := by
  have hcore := three_prime_side_deriv_eq_prod_core N q1 q2 q3 hN hsqN hcardN hp1 hp2 hp3
    h12 h23 hNfac
  rw [← hNM, hcore]
-- simp.AI include end: three_prime_side_deriv_eq_prod

-- simp.AI include begin: odd_excess_card_ge_nine sha256=a53e5c199780f48510367cf1d2a7ac06ad7d8b66c38d49eeb92423d770d54bf6
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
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

theorem odd_excess_card_ge_nine (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (h : (1 : ℚ) < ∑ p ∈ S, (p : ℚ)⁻¹) : 9 ≤ S.card := by
  by_contra hlt
  have hcardle : S.card ≤ 8 := by omega
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos S.card S rfl hS
  have h2le : ∑ i ∈ Finset.range S.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 8,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcardle)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 8,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 1 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
-- simp.AI include end: odd_excess_card_ge_nine
theorem three_prime_stratum_cardM_ge_nine (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 3) : 9 ≤ M.primeFactors.card := by
  have hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    (three_prime_side_partner_excess M N hM hN hcop hsqM hsqN hMN hNM hcardN).2
  obtain ⟨q1, q2, q3, hp1, hp2, hp3, h12, h23, hNfac⟩ :=
    three_prime_side_factor_form_ordered N hN hsqN hcardN
  have hMval : M = q1 * q2 + q1 * q3 + q2 * q3 :=
    three_prime_side_deriv_eq_prod M N q1 q2 q3 hN hsqN hcardN hp1 hp2 hp3 h12 h23 hNfac hNM
  have hpar : ∀ p : ℕ, Nat.Prime p → p = 2 ∨ p % 2 = 1 := by
    intro p hp
    exact hp.eq_two_or_odd
  have hq1ge : 2 ≤ q1 := hp1.two_le
  have hModd : Odd M := by
    rw [hMval]
    rcases hpar q1 hp1 with e1 | o1
    · subst e1
      have o2 : q2 % 2 = 1 := by
        rcases hpar q2 hp2 with e | o
        · omega
        · exact o
      have o3 : q3 % 2 = 1 := by
        rcases hpar q3 hp3 with e | o
        · omega
        · exact o
      have ho2 : Odd q2 := Nat.odd_iff.mpr o2
      have ho3 : Odd q3 := Nat.odd_iff.mpr o3
      have hE1 : Even (2 * q2) := ⟨q2, by ring⟩
      have hE2 : Even (2 * q3) := ⟨q3, by ring⟩
      have hE : Even (2 * q2 + 2 * q3) := hE1.add hE2
      have hO : Odd (q2 * q3 + (2 * q2 + 2 * q3)) := (ho2.mul ho3).add_even hE
      simpa [add_comm, add_left_comm, add_assoc] using hO
    · have hq2ne : q2 ≠ 2 := by omega
      have o2 : q2 % 2 = 1 := by
        rcases hpar q2 hp2 with e | o
        · exact absurd e hq2ne
        · exact o
      have hq3ne : q3 ≠ 2 := by omega
      have o3 : q3 % 2 = 1 := by
        rcases hpar q3 hp3 with e | o
        · exact absurd e hq3ne
        · exact o
      have ho1 : Odd q1 := Nat.odd_iff.mpr o1
      have ho2 : Odd q2 := Nat.odd_iff.mpr o2
      have ho3 : Odd q3 := Nat.odd_iff.mpr o3
      have hE : Even (q1 * q3 + q2 * q3) := Odd.add_odd (ho1.mul ho3) (ho2.mul ho3)
      have hO : Odd (q1 * q2 + (q1 * q3 + q2 * q3)) := Odd.add_even (ho1.mul ho2) hE
      simpa [add_assoc] using hO
  have hS : ∀ p ∈ M.primeFactors, Nat.Prime p ∧ p ≠ 2 := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, ?_⟩
    intro h2
    have hdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    rw [h2] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨t, ht⟩ := hModd
    omega
  exact odd_excess_card_ge_nine M.primeFactors hS hexcess
