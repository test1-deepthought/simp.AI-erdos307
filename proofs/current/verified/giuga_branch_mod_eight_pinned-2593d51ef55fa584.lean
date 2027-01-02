import Mathlib

-- simp.AI include begin: giuga_branch_mod_four_pinned sha256=3f6d75f5dace47c40994f137918c745dfd4c2defcc610e93ce09e0bfb611e255
lemma prod_mod_four_odd_finset (s : Finset ℕ) (h : ∀ p ∈ s, p % 2 = 1) :
    (∏ p ∈ s, p) % 4 = (3 ^ (s.filter (fun p => p % 4 = 3)).card) % 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ p ∈ s, p % 2 = 1 := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ha2 : a % 2 = 1 := h a (Finset.mem_insert_self a s)
    have h4 : a % 4 = 1 ∨ a % 4 = 3 := by
      have hlt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
      have hpar : a % 4 % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 4)]
        exact ha2
      omega
    have hres := ih hs
    rw [Finset.prod_insert ha, Nat.mul_mod, hres, Finset.filter_insert]
    rcases h4 with h1 | h3
    · rw [if_neg (by omega : ¬ (a % 4 = 3)), h1]
      simp [Nat.mod_mod]
    · rw [if_pos h3]
      rw [Finset.card_insert_of_notMem]
      · rw [h3, pow_succ']
        simp [Nat.mul_mod]
      · simp only [Finset.mem_filter, not_and]
        intro hmem _
        exact ha hmem

lemma three_pow_mod_four_parity :
    ∀ a : ℕ, (a % 2 = 0 → 3 ^ a % 4 = 1) ∧ (a % 2 = 1 → 3 ^ a % 4 = 3) := by
  intro a
  induction a with
  | zero =>
    constructor
    · intro _; norm_num
    · intro h; omega
  | succ a ih =>
    constructor
    · intro h
      have h1 : a % 2 = 1 := by omega
      have hh := ih.2 h1
      rw [pow_succ', Nat.mul_mod, hh]
    · intro h
      have h0 : a % 2 = 0 := by omega
      have hh := ih.1 h0
      rw [pow_succ', Nat.mul_mod, hh]

-- simp.AI include begin: giuga_branch_class_parity_dichotomy sha256=06530d0bf519c06301cf0430ce7517eea1408d035ab0db00e588ad6f03e93d54
-- simp.AI include begin: giuga_sum_primes_mod_eight sha256=f09ccc2cb8e76de059412478df5dc037afa3350fdcf0e6190239ee4ebbf8e075
-- Giuga branch prime sum modulo 8

-- simp.AI include begin: odd_deriv_mod8 sha256=fa3d6fcf73b758903eb5c54b6ef5ce76eba12d32ea319bfd6ac5e147e1eefd06
theorem odd_deriv_mod8 (N : ℕ) (hN : Odd N) :
    Nat.ModEq 8 (∑ q ∈ N.primeFactors, N / q) (N * ∑ q ∈ N.primeFactors, q) := by
  have hterm : ∀ q ∈ N.primeFactors, Nat.ModEq 8 (N / q) (N * q) := by
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hqOdd : Odd q := by
      have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
      exact (Nat.odd_mul.mp hoddmul).1
    have hq8 : q ^ 2 % 8 = 1 := by
      rcases hqOdd with ⟨k, hk⟩
      rw [hk]
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk2]
      rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
      rw [ht]
      omega
    have hq8mod : Nat.ModEq 8 (q ^ 2) 1 := by
      show q ^ 2 % 8 = 1 % 8
      rw [hq8]
    have h1 : q ^ 2 * (N / q) = N * q := by
      calc
        q ^ 2 * (N / q) = (q * (N / q)) * q := by ring
        _ = N * q := by rw [hmul]
    have hstep : Nat.ModEq 8 (N / q) (q ^ 2 * (N / q)) := by
      have hm := Nat.ModEq.mul_right (N / q) hq8mod
      simpa using hm.symm
    simpa [h1] using hstep
  have hsum := Nat.ModEq.sum hterm
  have hfactor : (∑ q ∈ N.primeFactors, N * q) = N * ∑ q ∈ N.primeFactors, q := by
    rw [Finset.mul_sum]
  simpa [hfactor] using hsum
-- simp.AI include end: odd_deriv_mod8
theorem giuga_sum_primes_mod_eight (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ q ∈ M.primeFactors, q) % 8 = 6 := by
  set S := ∑ q ∈ M.primeFactors, q
  have hMS : Nat.ModEq 8 (2 * M - 4) (M * S) := by
    have h0 := odd_deriv_mod8 M hodd
    rw [h] at h0
    simpa [S] using h0
  have oddSq8 : ∀ q : ℕ, Odd q → q ^ 2 % 8 = 1 := by
    intro q hq
    rcases hq with ⟨k, hk⟩
    rw [hk]
    have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [hk2]
    rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
    rw [ht]
    omega
  have hsqM : Nat.ModEq 8 (M * M) 1 := by
    have h2 : M ^ 2 % 8 = 1 := oddSq8 M hodd
    have heq : M * M = M ^ 2 := by ring
    show (M * M) % 8 = 1 % 8
    rw [heq, h2]
  have hA : Nat.ModEq 8 (M * (M * S)) S := by
    have h0 := hsqM.mul (Nat.ModEq.refl S)
    have h0' : Nat.ModEq 8 ((M * M) * S) S := by simpa using h0
    have heq : M * (M * S) = (M * M) * S := by ring
    rw [heq]
    exact h0'
  have hB : Nat.ModEq 8 (M * (2 * M - 4)) 6 := by
    have hm_eq : (M * (2 * M - 4)) % 8 = 6 := by
      have hlt : M % 8 < 8 := Nat.mod_lt M (by norm_num)
      have hpar : M % 2 = 1 := Nat.odd_iff.mp hodd
      have hM8 : M % 8 = 1 ∨ M % 8 = 3 ∨ M % 8 = 5 ∨ M % 8 = 7 := by omega
      rw [Nat.mul_mod]
      rcases hM8 with h8 | h8 | h8 | h8
      · have h2 : (2 * M - 4) % 8 = 6 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 2 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 6 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 2 := by omega
        rw [h8, h2]
    show (M * (2 * M - 4)) % 8 = 6 % 8
    rw [hm_eq]
  have hmult := (Nat.ModEq.refl M).mul hMS
  have h1 : Nat.ModEq 8 (M * (2 * M - 4)) (M * (M * S)) := hmult
  have h2 : Nat.ModEq 8 (M * (2 * M - 4)) S := h1.trans hA
  have h3 : Nat.ModEq 8 S 6 := h2.symm.trans hB
  simpa [S, Nat.ModEq] using h3
-- simp.AI include end: giuga_sum_primes_mod_eight

-- simp.AI include begin: sum_mod_four_of_odd_finset sha256=57502750f421f03f2de8ad2b47b3165c22b61d92227d2df3d812a0dda6e91d44
theorem sum_mod_four_of_odd_finset (S : Finset ℕ) (hS : ∀ q ∈ S, q % 2 = 1) :
    (∑ q ∈ S, q) % 4 = (S.card + 2 * (S.filter (fun q => q % 4 = 3)).card) % 4 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha1 : a % 2 = 1 := hS a (Finset.mem_insert_self a s)
      have hs : ∀ q ∈ s, q % 2 = 1 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have ihn := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hcard : ((insert a s).filter (fun q => q % 4 = 3)).card
          = (if a % 4 = 3 then 1 else 0) + (s.filter (fun q => q % 4 = 3)).card := by
        rw [Finset.filter_insert]
        split_ifs with h3
        · rw [Finset.card_insert_of_notMem]
          · omega
          · simp [ha]
        · simp
      rw [hcard]
      have hd := Nat.div_add_mod a 4
      have hd2 := Nat.div_add_mod (∑ q ∈ s, q) 4
      by_cases h3 : a % 4 = 3
      · simp only [h3, if_true]
        omega
      · have ha4 : a % 4 = 1 := by omega
        simp only [h3, if_false]
        omega
-- simp.AI include end: sum_mod_four_of_odd_finset

-- simp.AI include begin: giuga_branch_card_even sha256=aef757b4afd2316c3b9e33be9bb3cd58fde9de39a6741ad4b804fb318fd05d1c
private lemma sum_mod_two_map_aux (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ s, f x % 2 = 1) :
    (∑ x ∈ s, f x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : f a % 2 = 1 := h a (Finset.mem_insert_self a s)
      have hs : ∀ x ∈ s, f x % 2 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
      have h2 : (∑ x ∈ s, f x) % 2 = s.card % 2 := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega

theorem giuga_branch_card_even (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Even M.primeFactors.card := by
  have hterm : ∀ p ∈ M.primeFactors, (fun q : ℕ => M / q) p % 2 = 1 := by
    intro p hp
    rw [← Nat.odd_iff]
    exact Odd.of_dvd_nat hodd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  have haux := sum_mod_two_map_aux M.primeFactors (fun q : ℕ => M / q) hterm
  have hrhs : (2 * M - 4) % 2 = 0 := by
    have h2 : 2 * M - 4 = 2 * (M - 2) := by omega
    rw [h2, Nat.mul_mod_right]
  rw [Nat.even_iff]
  have key := haux
  rw [h, hrhs] at key
  exact key.symm
-- simp.AI include end: giuga_branch_card_even

theorem giuga_branch_class_parity_dichotomy (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.card % 4 = 0 ∧ Odd (M.primeFactors.filter (fun p => p % 4 = 3)).card) ∨
    (M.primeFactors.card % 4 = 2 ∧ Even (M.primeFactors.filter (fun p => p % 4 = 3)).card) := by
  have hodd2 : ∀ q ∈ M.primeFactors, q % 2 = 1 := by
    intro q hq
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.eq_two_or_odd with h2 | ho
    · subst h2
      exfalso
      obtain ⟨k, hk⟩ := hqM
      obtain ⟨t, ht⟩ := hodd
      omega
    · exact ho
  have h8 : (∑ q ∈ M.primeFactors, q) % 8 = 6 := giuga_sum_primes_mod_eight M hM hodd h
  have h4 : (∑ q ∈ M.primeFactors, q) % 4 = 2 := by omega
  have hclass := sum_mod_four_of_odd_finset M.primeFactors hodd2
  have hmain : (M.primeFactors.card + 2 * (M.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 = 2 := by
    rw [hclass] at h4
    exact h4
  have heven : Even M.primeFactors.card := giuga_branch_card_even M hM hodd hsq h
  have hc2 : M.primeFactors.card % 2 = 0 := Nat.even_iff.mp heven
  set a := (M.primeFactors.filter (fun p => p % 4 = 3)).card with ha
  have hlt : M.primeFactors.card % 4 < 4 := Nat.mod_lt _ (show 0 < 4 by norm_num)
  have hmod2 : a % 2 = 0 ∨ a % 2 = 1 := by
    have := Nat.mod_lt a (show 0 < 2 by norm_num)
    omega
  rcases hmod2 with h0 | h1
  · have h3 : 2 * a % 4 = 0 := by
      obtain ⟨k, hk⟩ := (Nat.dvd_iff_mod_eq_zero).mpr h0
      rw [hk]; omega
    have hcard : M.primeFactors.card % 4 = 2 := by
      rw [Nat.add_mod, h3] at hmain
      omega
    right
    refine ⟨hcard, ?_⟩
    exact Nat.even_iff.mpr h0
  · have h3 : 2 * a % 4 = 2 := by
      have hdiv := Nat.div_add_mod a 2
      have hk : a = 2 * (a / 2) + 1 := by omega
      rw [hk]; omega
    have hcard : M.primeFactors.card % 4 = 0 := by
      rw [Nat.add_mod, h3] at hmain
      omega
    left
    refine ⟨hcard, ?_⟩
    exact Nat.odd_iff.mpr h1
-- simp.AI include end: giuga_branch_class_parity_dichotomy

theorem giuga_branch_mod_four_pinned (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.card % 4 = 0 → M % 4 = 3) ∧ (M.primeFactors.card % 4 = 2 → M % 4 = 1) := by
  classical
  have hs : ∀ p ∈ M.primeFactors, p % 2 = 1 := by
    intro p hp
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp))
  have hprod4 := prod_mod_four_odd_finset M.primeFactors hs
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod4
  have h3 := three_pow_mod_four_parity (M.primeFactors.filter (fun p => p % 4 = 3)).card
  rcases giuga_branch_class_parity_dichotomy M hM hodd hsq h with ⟨hc0, haodd⟩ | ⟨hc2, haeven⟩
  · constructor
    · intro _
      rw [hprod4]
      exact h3.2 (Nat.odd_iff.mp haodd)
    · intro hc
      rw [hc0] at hc
      exact absurd hc (by norm_num)
  · constructor
    · intro hc
      rw [hc2] at hc
      exact absurd hc (by norm_num)
    · intro _
      rw [hprod4]
      exact h3.1 (Nat.even_iff.mp haeven)
-- simp.AI include end: giuga_branch_mod_four_pinned

-- simp.AI include begin: giuga_branch_square_class_parity sha256=ddfb73053a60843d807f5ed7fde47f10832cc8de4fdccd8e3ee7e4aa25b9c4d3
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
-- simp.AI include end: giuga_branch_square_class_parity

theorem giuga_branch_mod_eight_pinned (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.card % 4 = 0 →
      (Even (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card ↔ M % 8 = 7)) ∧
    (M.primeFactors.card % 4 = 2 →
      (Even (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card ↔ M % 8 = 1)) := by
  have hpinned := giuga_branch_mod_four_pinned M hM hodd hsq h
  have hparity := giuga_branch_square_class_parity M hodd hsq
  have hSqIff : M ^ 2 % 16 = 1 ↔ M % 8 = 1 ∨ M % 8 = 7 := by
    rw [odd_sq_mod_sixteen_class M hodd]
    by_cases hc : M % 8 = 3 ∨ M % 8 = 5
    · rw [if_pos hc]
      constructor
      · norm_num
      · rintro (h1 | h7) <;> rcases hc with (h3 | h5) <;> omega
    · rw [if_neg hc]
      have hmod : M % 8 = 1 ∨ M % 8 = 7 := by
        have hlt : M % 8 < 8 := Nat.mod_lt _ (by norm_num)
        rcases hodd with ⟨k, hk⟩
        omega
      simp [hmod]
  constructor
  · intro hr0
    have hmod4 : M % 4 = 3 := hpinned.1 hr0
    have hsq : M ^ 2 % 16 = 1 ↔ M % 8 = 7 := by
      constructor
      · intro hm1
        rcases hSqIff.mp hm1 with h1 | h7
        · have hred : (M % 8) % 4 = M % 4 := Nat.mod_mod_of_dvd M (by norm_num)
          rw [h1, hmod4] at hred
          norm_num at hred
        · exact h7
      · intro h7
        exact hSqIff.mpr (Or.inr h7)
    exact hparity.trans hsq
  · intro hr2
    have hmod4 : M % 4 = 1 := hpinned.2 hr2
    have hsq : M ^ 2 % 16 = 1 ↔ M % 8 = 1 := by
      constructor
      · intro hm1
        rcases hSqIff.mp hm1 with h1 | h7
        · exact h1
        · have hred : (M % 8) % 4 = M % 4 := Nat.mod_mod_of_dvd M (by norm_num)
          rw [h7, hmod4] at hred
          norm_num at hred
      · intro h1
        exact hSqIff.mpr (Or.inl h1)
    exact hparity.trans hsq
