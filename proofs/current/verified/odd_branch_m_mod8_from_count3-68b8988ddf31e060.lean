-- simp.AI include begin: squarefree_odd_mod_four_card_three sha256=468a0fd9444e324b3bbaebe5f0d25dce128db37f5ec63f6d21b0e26a2612e1f2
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

lemma squarefree_odd_mod_four_card_three
    (m : ℕ) (hsq : Squarefree m) (hm : Odd m) :
    m % 4 = (3 ^ (m.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 := by
  have hmprod : m = ∏ p ∈ m.primeFactors, p := prod_primeFactors_squarefree m hsq
  have hodd2 : ∀ p ∈ m.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpne : p ≠ 2 := by
      intro hp2
      have h2mem : 2 ∈ m.primeFactors := by simpa [hp2] using hp
      have h2dvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors h2mem
      rcases hm with ⟨k, hk⟩
      rcases h2dvd with ⟨t, ht⟩
      omega
    exact Nat.odd_iff.mp (hpprime.odd_of_ne_two hpne)
  have hmain : ∀ S : Finset ℕ, (∀ p ∈ S, p % 2 = 1) →
      (∏ p ∈ S, p) % 4 = (3 ^ (S.filter (fun p => p % 4 = 3)).card) % 4 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        intro hS
        have ha2 : a % 2 = 1 := hS a (Finset.mem_insert_self a S)
        have hS' : ∀ p ∈ S, p % 2 = 1 := by
          intro p hp
          exact hS p (Finset.mem_insert_of_mem hp)
        have hIH := ih hS'
        have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        rw [Finset.prod_insert ha]
        rcases ha4 with ha4 | ha4
        · have hf : (insert a S).filter (fun p => p % 4 = 3)
              = S.filter (fun p => p % 4 = 3) := by
            rw [Finset.filter_insert]
            simp [ha4]
          rw [hf, Nat.mul_mod, ha4, hIH]
          simp [Nat.mod_mod]
        · have hf : (insert a S).filter (fun p => p % 4 = 3)
              = insert a (S.filter (fun p => p % 4 = 3)) := by
            rw [Finset.filter_insert]
            simp [ha4]
          have han : a ∉ S.filter (fun p => p % 4 = 3) := by
            intro hmem
            exact ha (Finset.mem_filter.mp hmem).1
          rw [hf, Finset.card_insert_of_notMem han, Nat.mul_mod, ha4, hIH]
          rw [Nat.pow_succ]
          rw [Nat.mul_mod]
          simp [Nat.mod_mod, Nat.mul_comm]
  conv_lhs => rw [hmprod]
  exact hmain m.primeFactors hodd2
-- simp.AI include end: squarefree_odd_mod_four_card_three

theorem odd_branch_m_mod8_from_count3
    (m : ℕ) (hsq : Squarefree m) (hm_odd : Odd m)
    (hchi : (-1 : ℤ) ^ Nat.choose ((m.primeFactors.filter (fun p => p % 4 = 3)).card) 2
      = ZMod.χ₈' (m : ZMod 8)) :
    m % 8 = (2 * (((m.primeFactors.filter (fun p => p % 4 = 3)).card) % 4) + 1) % 8 := by
  classical
  set c : ℕ := (m.primeFactors.filter (fun p => p % 4 = 3)).card with hcdef
  have hchoose : Nat.choose c 2 % 2 =
      if c % 4 = 0 ∨ c % 4 = 1 then 0 else 1 := by
    induction c with
    | zero => simp
    | succ n ih =>
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
        rw [Nat.add_mod, ih]
        have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hn4 with h | h | h | h
        · have hn2 : n % 2 = 0 := by omega
          have hn1 : (n + 1) % 4 = 1 := by omega
          simp [h, hn2, hn1]
        · have hn2 : n % 2 = 1 := by omega
          have hn1 : (n + 1) % 4 = 2 := by omega
          simp [h, hn2, hn1]
        · have hn2 : n % 2 = 0 := by omega
          have hn1 : (n + 1) % 4 = 3 := by omega
          simp [h, hn2, hn1]
        · have hn2 : n % 2 = 1 := by omega
          have hn1 : (n + 1) % 4 = 0 := by omega
          simp [h, hn2, hn1]
  have h9 : ∀ k : ℕ, 9 ^ k % 4 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih]
  have h3mod4 : 3 ^ c % 4 = if c % 2 = 0 then 1 else 3 := by
    rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hc2 : c = 2 * k := by omega
      have hpow : 3 ^ (2 * k) = 9 ^ k := by
        rw [pow_mul]
        norm_num
      rw [hc2, hpow, h9 k]
      have hmod : (2 * k) % 2 = 0 := by omega
      simp [hmod]
    · have hc2 : c = 2 * k + 1 := by omega
      have hpow : 3 ^ (2 * k + 1) = 9 ^ k * 3 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hc2, hpow, Nat.mul_mod, h9 k]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [hmod]
  have hsq4 : m % 4 = (3 ^ c) % 4 := by
    simpa [hcdef] using squarefree_odd_mod_four_card_three m hsq hm_odd
  have hchi' : (-1 : ℤ) ^ Nat.choose c 2 =
      if m % 2 = 0 then 0 else if m % 8 = 1 ∨ m % 8 = 3 then 1 else -1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight m] at hchi
    simpa [hcdef] using hchi
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
  have hchi2 : (-1 : ℤ) ^ Nat.choose c 2 =
      (if m % 8 = 1 ∨ m % 8 = 3 then 1 else -1) := by
    simpa [hm2] using hchi'
  have hm84 : (m % 8) % 4 = m % 4 := by
    exact Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 8)
  have hm82 : (m % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 8), hm2]
  have hm8cases : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  have hc4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases hc4 with hc4 | hc4 | hc4 | hc4
  · have hc2 : c % 2 = 0 := by omega
    have hm4 : m % 4 = 1 := by
      rw [hsq4, h3mod4]
      simp [hc2]
    have hchoose0 : Nat.choose c 2 % 2 = 0 := by
      rw [hchoose]
      simp [hc4]
    have hsign : (-1 : ℤ) ^ Nat.choose c 2 = 1 := by
      have he : Even (Nat.choose c 2) := Nat.even_iff.mpr hchoose0
      exact he.neg_one_pow
    rw [hsign] at hchi2
    have hmcond : m % 8 = 1 ∨ m % 8 = 3 := by
      by_contra hcon
      rw [if_neg hcon] at hchi2
      norm_num at hchi2
    omega
  · have hc2 : c % 2 = 1 := by omega
    have hm4 : m % 4 = 3 := by
      rw [hsq4, h3mod4]
      simp [hc2]
    have hchoose0 : Nat.choose c 2 % 2 = 0 := by
      rw [hchoose]
      simp [hc4]
    have hsign : (-1 : ℤ) ^ Nat.choose c 2 = 1 := by
      have he : Even (Nat.choose c 2) := Nat.even_iff.mpr hchoose0
      exact he.neg_one_pow
    rw [hsign] at hchi2
    have hmcond : m % 8 = 1 ∨ m % 8 = 3 := by
      by_contra hcon
      rw [if_neg hcon] at hchi2
      norm_num at hchi2
    omega
  · have hc2 : c % 2 = 0 := by omega
    have hm4 : m % 4 = 1 := by
      rw [hsq4, h3mod4]
      simp [hc2]
    have hchoose1 : Nat.choose c 2 % 2 = 1 := by
      rw [hchoose]
      simp [hc4]
    have hsign : (-1 : ℤ) ^ Nat.choose c 2 = -1 := by
      have ho : Odd (Nat.choose c 2) := Nat.odd_iff.mpr hchoose1
      exact ho.neg_one_pow
    rw [hsign] at hchi2
    have hnotcond : ¬ (m % 8 = 1 ∨ m % 8 = 3) := by
      intro hcond
      rw [if_pos hcond] at hchi2
      norm_num at hchi2
    omega
  · have hc2 : c % 2 = 1 := by omega
    have hm4 : m % 4 = 3 := by
      rw [hsq4, h3mod4]
      simp [hc2]
    have hchoose1 : Nat.choose c 2 % 2 = 1 := by
      rw [hchoose]
      simp [hc4]
    have hsign : (-1 : ℤ) ^ Nat.choose c 2 = -1 := by
      have ho : Odd (Nat.choose c 2) := Nat.odd_iff.mpr hchoose1
      exact ho.neg_one_pow
    rw [hsign] at hchi2
    have hnotcond : ¬ (m % 8 = 1 ∨ m % 8 = 3) := by
      intro hcond
      rw [if_pos hcond] at hchi2
      norm_num at hchi2
    omega
