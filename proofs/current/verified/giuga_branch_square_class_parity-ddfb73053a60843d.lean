import Mathlib

-- simp.AI include begin: giuga_branch_sum_prime_squares_mod_sixteen sha256=1af162242dba2008a7f630726dbbf161524322458b60e18926cfd1bacbbcb51d
-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: sum_add_pow_modEq_prod_of_mod_eight sha256=f47904757cf052af36fb83221a0a2c4d13d2c1beecbedaad70d06ebd1d247cde
lemma sum_add_pow_modEq_prod_of_mod_eight (A : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (hc_odd : Odd c) (hc_lt : c < 8) (h8 : ∀ x ∈ A, f x % 8 = c) : Nat.ModEq 16 (∑ x ∈ A, f x + c ^ A.card) (A.card * c + ∏ x ∈ A, f x) := by
  classical
  have hprodZ : (∏ x ∈ A, (f x : ZMod 16)) =
      (c : ZMod 16) ^ A.card + (8 : ZMod 16) * (∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16)) := by
    revert h8
    induction A using Finset.induction_on with
    | empty =>
        intro h8
        simp
    | insert a s ha ih =>
        intro h8
        have ha8 : f a % 8 = c := h8 a (Finset.mem_insert_self a s)
        have hs8 : ∀ x ∈ s, f x % 8 = c := fun x hx => h8 x (Finset.mem_insert_of_mem hx)
        have ihs := ih hs8
        have hda : f a = c + 8 * (f a / 8) := by
          have hd := Nat.div_add_mod (f a) 8
          rw [ha8] at hd
          omega
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        rw [ihs]
        have hdaZ : (f a : ZMod 16) = (c : ZMod 16) + (8 : ZMod 16) * ((f a / 8 : ℕ) : ZMod 16) := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hda
          simpa using hcast
        obtain ⟨t, ht⟩ := (Odd.pow hc_odd : Odd (c ^ s.card))
        obtain ⟨u, hu⟩ := hc_odd
        have hcZ : (c : ZMod 16) = (2 : ZMod 16) * (u : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hu
          simpa using hcast
        have hpowZ : (c : ZMod 16) ^ s.card = (2 : ZMod 16) * (t : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) ht
          simpa using hcast
        rw [hdaZ, pow_succ, hpowZ, hcZ]
        have h16 : (16 : ZMod 16) = 0 := ZMod.natCast_self 16
        have h64 : (64 : ZMod 16) = 0 := by
          have h64eq : (64 : ZMod 16) = (4 : ZMod 16) * (16 : ZMod 16) := by ring
          rw [h64eq, h16, mul_zero]
        ring_nf
        simp [h16, h64]
  have hdecomp : ∀ x ∈ A, f x = c + 8 * (f x / 8) := by
    intro x hx
    have hd := Nat.div_add_mod (f x) 8
    rw [h8 x hx] at hd
    omega
  have hsum : (∑ x ∈ A, f x) = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
    calc
      (∑ x ∈ A, f x) = ∑ x ∈ A, (c + 8 * (f x / 8)) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hdecomp x hx
      _ = (∑ x ∈ A, c) + (∑ x ∈ A, 8 * (f x / 8)) := by rw [Finset.sum_add_distrib]
      _ = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
        rw [Finset.sum_const, Finset.mul_sum]
        simp
  have hprodNat : ((∏ x ∈ A, f x : ℕ) : ZMod 16) =
      ((c ^ A.card : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    have hcast : ((∏ x ∈ A, f x : ℕ) : ZMod 16) = ∏ x ∈ A, (f x : ZMod 16) := by
      push_cast
      rfl
    have hsumcast : ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) = ∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16) := by
      push_cast
      rfl
    rw [hcast, hsumcast, Nat.cast_pow]
    exact hprodZ
  have hsumZ : ((∑ x ∈ A, f x : ℕ) : ZMod 16) =
      ((A.card * c : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    rw [hsum]
    push_cast
    ring
  have hmain : (((∑ x ∈ A, f x + c ^ A.card : ℕ) : ZMod 16)) =
      (((A.card * c + ∏ x ∈ A, f x : ℕ) : ZMod 16)) := by
    rw [Nat.cast_add, Nat.cast_add]
    rw [hsumZ, hprodNat]
    push_cast
    ring
  exact (ZMod.natCast_eq_natCast_iff _ _ 16).mp hmain
-- simp.AI include end: sum_add_pow_modEq_prod_of_mod_eight

theorem giuga_branch_sum_prime_squares_mod_sixteen (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) :
    Nat.ModEq 16
      ((∑ p ∈ M.primeFactors, p ^ 2) + 1)
      (M.primeFactors.card + M ^ 2) := by
  have h8 : ∀ x ∈ M.primeFactors, x ^ 2 % 8 = 1 := by
    intro p hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := Odd.of_dvd_nat hodd hpdvd
    obtain ⟨k, hk⟩ := Nat.eight_dvd_sq_sub_one_of_odd hpodd
    have hp_pos : 0 < p := by
      obtain ⟨u, hu⟩ := hpodd
      omega
    have hp2_ge : 1 ≤ p ^ 2 := by
      have : 1 ≤ p := hp_pos
      nlinarith [sq_nonneg (p : ℤ)]
    have hp2_eq : p ^ 2 = 8 * k + 1 := by omega
    rw [hp2_eq]
    omega
  have hprod : (∏ p ∈ M.primeFactors, p ^ 2) = M ^ 2 := by
    calc
      (∏ p ∈ M.primeFactors, p ^ 2) = (∏ p ∈ M.primeFactors, p) ^ 2 := by
        rw [Finset.prod_pow]
      _ = M ^ 2 := by rw [← prod_primeFactors_squarefree M hsq]
  have hmod := sum_add_pow_modEq_prod_of_mod_eight M.primeFactors
    (fun p => p ^ 2) 1 (by norm_num) (by norm_num) h8
  simpa [hprod] using hmod
-- simp.AI include end: giuga_branch_sum_prime_squares_mod_sixteen

-- simp.AI include begin: sum_sq_mod_sixteen_filter sha256=1e4476a5ed4532f2dde2ec3e2c4f2a18c3409af882232b2bcf267254d765e90a
lemma odd_sq_mod_sixteen_class (n : ℕ) (hn : Odd n) :
    n ^ 2 % 16 = if n % 8 = 3 ∨ n % 8 = 5 then 9 else 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have hdiv := Nat.div_add_mod k 4
  interval_cases h : k % 4
  · have hkq : k = 4 * (k / 4) := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4)) + 1) % 8 = 1 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 1 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 1) + 1) % 8 = 3 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 2 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 2) + 1) % 8 = 5 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 3 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 3) + 1) % 8 = 7 := by omega
    simp [hmod]
    ring_nf
    omega

lemma sum_sq_mod_sixteen_filter (s : Finset ℕ) (hodd : ∀ n ∈ s, Odd n) :
    (∑ n ∈ s, n ^ 2) % 16 =
      (s.card + 8 * (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)).card) % 16 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haodd : Odd a := hodd a (by simp)
    have hsodd : ∀ n ∈ s, Odd n := by intro n hn; exact hodd n (by simp [hn])
    have ih' := ih hsodd
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha_sq := odd_sq_mod_sixteen_class a haodd
    have hafilt : a ∉ s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) := by
      intro hmem
      exact ha (Finset.mem_filter.mp hmem).1
    have hfilter : (Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)).card
        = (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)).card
          + (if a % 8 = 3 ∨ a % 8 = 5 then 1 else 0) := by
      by_cases hc : a % 8 = 3 ∨ a % 8 = 5
      · have hf : Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)
            = insert a (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)) := by
          simp [Finset.filter_insert, hc]
        rw [hf, Finset.card_insert_of_notMem hafilt]
        simp [hc]
      · have hf : Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)
            = s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) := by
          simp [Finset.filter_insert, hc]
        rw [hf]
        simp [hc]
    rw [hfilter]
    rw [Nat.add_mod, ha_sq, ih']
    by_cases hc : a % 8 = 3 ∨ a % 8 = 5
    · simp [hc]
      omega
    · simp [hc]
      omega
-- simp.AI include end: sum_sq_mod_sixteen_filter

-- simp.AI include begin: even_iff_mod_sixteen_one_of_relation sha256=e5a40592f983d96c78c72a7f96172912c26f076101390b11aa34e2417b78f387
lemma even_iff_mod_sixteen_one_of_relation (r e m : ℕ)
    (h : ((r + 8 * e) % 16 + 1) % 16 = (r + m) % 16) :
    Even e ↔ m % 16 = 1 := by
  by_cases he : Even e
  · constructor
    · intro _
      rcases he with ⟨k, rfl⟩
      simp at h ⊢
      omega
    · intro hm
      exact he
  · have ho : Odd e := Nat.not_even_iff_odd.mp he
    constructor
    · intro hE; contradiction
    · intro hm
      rcases ho with ⟨k, rfl⟩
      simp at h hm
      omega
-- simp.AI include end: even_iff_mod_sixteen_one_of_relation

theorem giuga_branch_square_class_parity (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) :
    Even (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card ↔ M ^ 2 % 16 = 1 := by
  let S := ∑ p ∈ M.primeFactors, p ^ 2
  let E := (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card
  have hoddmem : ∀ p ∈ M.primeFactors, Odd p := by
    intro p hp
    have hpodd := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hpne : p ≠ 2 := by
      intro hpeq
      subst p
      obtain ⟨k, hk⟩ := hodd
      omega
    exact hpodd.odd_of_ne_two hpne
  have hSumD := sum_sq_mod_sixteen_filter M.primeFactors hoddmem
  have hSum : S % 16 = (M.primeFactors.card + 8 * E) % 16 := by
    simpa [S, E] using hSumD
  have hSqM := giuga_branch_sum_prime_squares_mod_sixteen M hodd hsq
  have hSqEq : (S + 1) % 16 = (M.primeFactors.card + M ^ 2) % 16 := by
    simpa [Nat.ModEq, S] using hSqM
  have hAdd : ((S % 16) + 1) % 16 = (M.primeFactors.card + M ^ 2) % 16 := by
    simpa [Nat.add_mod] using hSqEq
  rw [hSum] at hAdd
  have hParity : Even E ↔ M ^ 2 % 16 = 1 :=
    even_iff_mod_sixteen_one_of_relation M.primeFactors.card E (M ^ 2) hAdd
  simpa [E] using hParity
