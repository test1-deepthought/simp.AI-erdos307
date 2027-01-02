import Mathlib

-- giuga_t_one_cofactor_weight_constraints: combine the t = 1 dual system with the
-- mod 4 cofactor weight congruence and the cofactor cardinality floor.

-- simp.AI include begin: giuga_t_one_dual_system sha256=b14d42e06c34f6db5d395a7f3122a6cfbd6e091ad4d0299043f3ae5a553fb68e
-- giuga_t_one_dual_system: t = 1 arm dual system for the largest-prime cofactor

-- simp.AI include begin: giuga_branch_quotient_split sha256=40d23dea8538365b811a2068027e7106beda7a9f6d16d46e623a95d5db96248c
-- giuga_branch_quotient_split: largest-prime cofactor quotient dichotomy

-- simp.AI include begin: giuga_largest_prime_exact_quotient sha256=8c6f0d0dfecf3d2c727f0bfecc84bdc50f8f07022fa561fd45dcb3014b64987e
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
-- simp.AI include end: giuga_largest_prime_exact_quotient
theorem giuga_branch_quotient_split (M P : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hP : P ∈ M.primeFactors) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    ((∑ q ∈ (M / P).primeFactors, (M / P) / q) = 2 * (M / P) - 1 ∧ M / P + 4 = P) ∨
    ((∑ q ∈ (M / P).primeFactors, (M / P) / q) ≤ 2 * (M / P) - 2 ∧
      P * (2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q)) = M / P + 4) := by
  have hid := giuga_largest_prime_exact_quotient M P hM hsq hP hderiv
  have hne : 2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    omega
  have hge : 1 ≤ 2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q) :=
    Nat.one_le_iff_ne_zero.mpr hne
  by_cases h1 : 2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q) = 1
  · left
    constructor
    · omega
    · rw [h1, mul_one] at hid
      exact hid.symm
  · right
    constructor
    · omega
    · exact hid
-- simp.AI include end: giuga_branch_quotient_split

theorem giuga_t_one_dual_system (M P : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hP : P ∈ M.primeFactors)
    (hsum : (∑ q ∈ (M / P).primeFactors, (M / P) / q) = 2 * (M / P) - 1) :
    2 ≤ M / P ∧ Odd (M / P) ∧ Squarefree (M / P) ∧ Nat.Prime P ∧
      M.primeFactors.card = (M / P).primeFactors.card + 1 ∧
      ∀ q ∈ (M / P).primeFactors, q ∣ (M / P) / q + 1 := by
  have hPprime : Nat.Prime P := (Nat.mem_primeFactors.mp hP).1
  have hPdvd : P ∣ M := (Nat.mem_primeFactors.mp hP).2.1
  have hMfac : M = P * (M / P) := (Nat.mul_div_cancel' hPdvd).symm
  have hcop : Nat.Coprime P (M / P) := by
    rw [hPprime.coprime_iff_not_dvd]
    intro hd
    have h2 : P * P ∣ M := by
      rw [hMfac]
      exact Nat.mul_dvd_mul_left P hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq P) hPprime h2
  have hm0 : M / P ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hMfac
    omega
  have hm1 : M / P ≠ 1 := by
    intro h
    rw [h, Nat.primeFactors_one, Finset.sum_empty] at hsum
    omega
  have hm2 : 2 ≤ M / P := by omega
  have hdvdm : M / P ∣ M := ⟨P, by rw [mul_comm]; exact hMfac⟩
  have hsqm : Squarefree (M / P) := Squarefree.squarefree_of_dvd hdvdm hsq
  have hoddm : Odd (M / P) := by
    have h : Odd (P * (M / P)) := by rw [← hMfac]; exact hodd
    exact (Nat.odd_mul.mp h).2
  have hpf : M.primeFactors = {P} ∪ (M / P).primeFactors := by
    conv_lhs => rw [hMfac]
    rw [Nat.primeFactors_mul hPprime.ne_zero hm0, hPprime.primeFactors]
  have hdisj : Disjoint ({P} : Finset ℕ) (M / P).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hPprime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hcard : M.primeFactors.card = (M / P).primeFactors.card + 1 := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have hcong : ∀ q ∈ (M / P).primeFactors, q ∣ (M / P) / q + 1 := by
    intro q hq
    have hqdvd : q ∣ M / P := (Nat.mem_primeFactors.mp hq).2.1
    set T : ℕ := ∑ t ∈ ((M / P) / q).primeFactors, ((M / P) / q) / t with hTdef
    have hS : (∑ t ∈ (M / P).primeFactors, (M / P) / t) = (M / P) / q + q * T := by
      rw [hTdef]
      exact deriv_split_prime_factor (M / P) q hm2 hsqm hq
    have hmain : (M / P) / q + q * T = 2 * (M / P) - 1 := by
      rw [← hS]
      exact hsum
    have hZ : 2 * ((M / P : ℕ) : ℤ) - 1 = (((M / P) / q : ℕ) : ℤ) + (q : ℤ) * (T : ℤ) := by
      have hcast : ((2 * (M / P) - 1 : ℕ) : ℤ) = 2 * ((M / P : ℕ) : ℤ) - 1 := by
        have h1 : 1 ≤ 2 * (M / P) := by omega
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [← hcast, ← hmain]
      push_cast
      ring
    have hmq : ((M / P : ℕ) : ℤ) = (q : ℤ) * (((M / P) / q : ℕ) : ℤ) := by
      have hcast2 : (((M / P) / q) * q : ℕ) = M / P := Nat.div_mul_cancel hqdvd
      calc ((M / P : ℕ) : ℤ) = ((((M / P) / q) * q : ℕ) : ℤ) := by rw [hcast2]
        _ = (((M / P) / q : ℕ) : ℤ) * (q : ℤ) := by rw [Nat.cast_mul]
        _ = (q : ℤ) * (((M / P) / q : ℕ) : ℤ) := by rw [mul_comm]
    have hqT : (q : ℤ) * (T : ℤ)
        = 2 * (q : ℤ) * (((M / P) / q : ℕ) : ℤ) - 1 - (((M / P) / q : ℕ) : ℤ) := by
      rw [hmq] at hZ
      linarith [hZ]
    have hwit : (q : ℤ) * (2 * (((M / P) / q : ℕ) : ℤ) - (T : ℤ))
        = (((M / P) / q : ℕ) : ℤ) + 1 := by
      have hri : (q : ℤ) * (2 * (((M / P) / q : ℕ) : ℤ) - (T : ℤ))
          = 2 * ((q : ℤ) * (((M / P) / q : ℕ) : ℤ)) - (q : ℤ) * (T : ℤ) := by ring
      rw [hri, hqT]
      ring
    have hdivInt : (q : ℤ) ∣ ((((M / P) / q + 1 : ℕ) : ℤ)) := by
      refine ⟨2 * (((M / P) / q : ℕ) : ℤ) - (T : ℤ), ?_⟩
      push_cast
      exact hwit.symm
    exact Int.ofNat_dvd.mp hdivInt
  exact ⟨hm2, hoddm, hsqm, hPprime, hcard, hcong⟩
-- simp.AI include end: giuga_t_one_dual_system

-- simp.AI include begin: t_one_cofactor_card_mod_four sha256=a54e01814e35240cf018e0f3fff91207d7c79afd07776ea37070e3df151f893f
-- t_one_cofactor_card_mod_four: cofactor weight congruence for derivSF m = 2m - 1

-- simp.AI include begin: sum_primes_mod_four_of_deriv_two_mul_sub_four sha256=5b3be31a7593c215e0bff7743fd112fcc2a67f81adb1a05759dc47d5b5d4d657
-- assembly

-- simp.AI include begin: odd_deriv_mod4 sha256=991bad0f0c076a31814453e6d2bae29acbcbbd313d0f317b10730938755ab4d1
theorem odd_deriv_mod4 (N : ℕ) (hN : Odd N) :
    Nat.ModEq 4 (∑ q ∈ N.primeFactors, N / q) (N * ∑ q ∈ N.primeFactors, q) := by
  have hterm : ∀ q ∈ N.primeFactors, Nat.ModEq 4 (N / q) (N * q) := by
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hqOdd : Odd q := by
      have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
      exact (Nat.odd_mul.mp hoddmul).1
    have hq2 : q ^ 2 % 4 = 1 := by
      rcases hqOdd with ⟨k, hk⟩
      rw [hk]
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk2]
      omega
    have hq2mod : Nat.ModEq 4 (q ^ 2) 1 := by
      show q ^ 2 % 4 = 1 % 4
      rw [hq2]
    have h1 : q ^ 2 * (N / q) = N * q := by
      calc
        q ^ 2 * (N / q) = (q * (N / q)) * q := by ring
        _ = N * q := by rw [hmul]
    have hstep : Nat.ModEq 4 (N / q) (q ^ 2 * (N / q)) := by
      have hm := Nat.ModEq.mul_right (N / q) hq2mod
      simpa using hm.symm
    simpa [h1] using hstep
  have hsum := Nat.ModEq.sum hterm
  have hfactor : (∑ q ∈ N.primeFactors, N * q) = N * ∑ q ∈ N.primeFactors, q := by
    rw [Finset.mul_sum]
  simpa [hfactor] using hsum

-- simp.AI include begin: odd_sq_mod_four sha256=3df2125b9c7fb8842f5fa4f6a9608939d32e1b8b1ca73c570d7c40c9ceffd02c
theorem odd_sq_mod_four (q : ℕ) (hq : Odd q) : q ^ 2 % 4 = 1 := by
  rcases hq with ⟨k, hk⟩
  rw [hk]
  have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hk2]
  omega
-- simp.AI include end: odd_sq_mod_four
-- simp.AI include end: odd_deriv_mod4
theorem sum_primes_mod_four_of_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (hM : 2 ≤ M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Nat.ModEq 4 (∑ q ∈ M.primeFactors, q) 2 := by
  set S := ∑ q ∈ M.primeFactors, q
  have hm : Nat.ModEq 4 (2 * M - 4) (M * S) := by
    have h0 := odd_deriv_mod4 M hodd
    rwa [← h]
  have h1 : Nat.ModEq 4 (2 * M - 4) 2 := by
    obtain ⟨k, hk⟩ := hodd
    have heq : 2 * M - 4 = 4 * (k - 1) + 2 := by omega
    rw [heq, Nat.ModEq]
    omega
  have key : Nat.ModEq 4 (M * S) 2 := hm.symm.trans h1
  have hsq : Nat.ModEq 4 (M * M) 1 := by
    have h2 : M ^ 2 % 4 = 1 := odd_sq_mod_four M hodd
    have hsq2 : M * M = M ^ 2 := by ring
    show (M * M) % 4 = 1 % 4
    rw [hsq2, h2]
  have hmm : Nat.ModEq 4 ((M * M) * S) (1 * S) := hsq.mul (Nat.ModEq.refl S)
  have hmm' : Nat.ModEq 4 ((M * M) * S) S := by simpa using hmm
  have hmul : Nat.ModEq 4 (M * (M * S)) (M * 2) := (Nat.ModEq.refl M).mul key
  have hmul' : Nat.ModEq 4 ((M * M) * S) (M * 2) := by
    rw [show M * (M * S) = (M * M) * S by ring] at hmul
    exact hmul
  have hS : Nat.ModEq 4 S (M * 2) := hmm'.symm.trans hmul'
  have hM2 : Nat.ModEq 4 (M * 2) 2 := by
    obtain ⟨k, hk⟩ := hodd
    have heq : M * 2 = 4 * k + 2 := by omega
    rw [heq, Nat.ModEq]
    omega
  exact hS.trans hM2
-- simp.AI include end: sum_primes_mod_four_of_deriv_two_mul_sub_four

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

theorem sum_ite_three_mod (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ q ∈ s, (if p q then (3 : ℕ) else 1)) = s.card + 2 * (s.filter p).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases h : p a
    · rw [if_pos h]
      have hfilt : (insert a s).filter p = insert a (s.filter p) := by
        rw [Finset.filter_insert, if_pos h]
      have hne : a ∉ s.filter p := fun hm => ha (Finset.mem_of_mem_filter a hm)
      rw [Finset.card_insert_of_notMem ha, hfilt, Finset.card_insert_of_notMem hne, ih]
      ring
    · rw [if_neg h]
      have hfilt : (insert a s).filter p = s.filter p := by
        rw [Finset.filter_insert, if_neg h]
      rw [Finset.card_insert_of_notMem ha, hfilt, ih]
      ring

theorem prod_ite_three_mod (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∏ q ∈ s, (if p q then (3 : ℕ) else 1)) = 3 ^ (s.filter p).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    by_cases h : p a
    · rw [if_pos h]
      have hfilt : (insert a s).filter p = insert a (s.filter p) := by
        rw [Finset.filter_insert, if_pos h]
      have hne : a ∉ s.filter p := fun hm => ha (Finset.mem_of_mem_filter a hm)
      rw [hfilt, Finset.card_insert_of_notMem hne, pow_succ, ih]
      ring
    · rw [if_neg h]
      have hfilt : (insert a s).filter p = s.filter p := by
        rw [Finset.filter_insert, if_neg h]
      rw [hfilt, ih]
      simp

theorem pow_three_even (i : ℕ) : (3 : ℕ) ^ (2 * i) % 4 = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : 2 * (i + 1) = 2 * i + 2 := by ring
    rw [h, pow_add, Nat.mul_mod, ih]
    simp

theorem pow_three_odd (i : ℕ) : (3 : ℕ) ^ (2 * i + 1) % 4 = 3 := by
  rw [pow_succ, Nat.mul_mod, pow_three_even i]

theorem t_one_cofactor_card_mod_four (m : ℕ) (hsq : Squarefree m) (hodd : Odd m) (hM : 2 ≤ m)
    (h : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1) :
    m.primeFactors.card % 4 = 1 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (m.primeFactors.filter (fun q => q % 4 = 3)).card := ⟨_, rfl⟩
  have hder := odd_deriv_mod4 m hodd
  have h21 : Nat.ModEq 4 (2 * m - 1) 1 := by
    obtain ⟨r, hr⟩ := hodd
    have heq : 2 * m - 1 = 4 * r + 1 := by omega
    rw [heq, Nat.ModEq]
    omega
  have hmS : Nat.ModEq 4 (m * ∑ q ∈ m.primeFactors, q) 1 := by
    have h1 : Nat.ModEq 4 (∑ q ∈ m.primeFactors, m / q) (2 * m - 1) := by rw [h]
    exact (hder.symm.trans h1).trans h21
  have hsqm : Nat.ModEq 4 (m * m) 1 := by
    have h2 : m ^ 2 % 4 = 1 := odd_sq_mod_four m hodd
    have hmul2 : m * m = m ^ 2 := by ring
    show (m * m) % 4 = 1 % 4
    rw [hmul2, h2]
  have hmm : Nat.ModEq 4 ((m * m) * (∑ q ∈ m.primeFactors, q))
      (∑ q ∈ m.primeFactors, q) := by
    have h1 : Nat.ModEq 4 ((m * m) * (∑ q ∈ m.primeFactors, q))
        (1 * (∑ q ∈ m.primeFactors, q)) :=
      hsqm.mul (Nat.ModEq.refl (∑ q ∈ m.primeFactors, q))
    simpa using h1
  have hmul : Nat.ModEq 4 (m * (m * (∑ q ∈ m.primeFactors, q))) (m * 1) :=
    (Nat.ModEq.refl m).mul hmS
  have hmul' : Nat.ModEq 4 ((m * m) * (∑ q ∈ m.primeFactors, q)) m := by
    rw [show m * (m * (∑ q ∈ m.primeFactors, q))
        = (m * m) * (∑ q ∈ m.primeFactors, q) by ring] at hmul
    simpa using hmul
  have hS : Nat.ModEq 4 (∑ q ∈ m.primeFactors, q) m := hmm.symm.trans hmul'
  have hq4 : ∀ q ∈ m.primeFactors, q % 4 = 1 ∨ q % 4 = 3 := by
    intro q hq
    have hqdvd : q ∣ m := (Nat.mem_primeFactors.mp hq).2.1
    have hmulq : q * (m / q) = m := Nat.mul_div_cancel' hqdvd
    have hqo : Odd q := by
      have h1 : Odd (q * (m / q)) := by rw [hmulq]; exact hodd
      exact (Nat.odd_mul.mp h1).1
    obtain ⟨r, hr⟩ := hqo
    rw [hr]
    omega
  have hind : ∀ q ∈ m.primeFactors,
      Nat.ModEq 4 q (if q % 4 = 3 then (3 : ℕ) else 1) := by
    intro q hq
    rcases hq4 q hq with h1 | h3
    · have hne : q % 4 ≠ 3 := by omega
      rw [if_neg hne]
      show q % 4 = 1 % 4
      rw [h1]
    · rw [if_pos h3]
      show q % 4 = 3 % 4
      rw [h3]
  have hsum_ind : Nat.ModEq 4 (∑ q ∈ m.primeFactors, q)
      (∑ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1)) :=
    Nat.ModEq.sum hind
  have hsum_val : (∑ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1))
      = m.primeFactors.card + 2 * t := by
    rw [ht]
    exact sum_ite_three_mod m.primeFactors (fun q => q % 4 = 3)
  have hprod_ind : Nat.ModEq 4 (∏ q ∈ m.primeFactors, q)
      (∏ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1)) :=
    Nat.ModEq.prod hind
  have hprod_val : (∏ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1))
      = 3 ^ t := by
    rw [ht]
    exact prod_ite_three_mod m.primeFactors (fun q => q % 4 = 3)
  have hm3 : Nat.ModEq 4 m (3 ^ t) := by
    have hp : m = ∏ q ∈ m.primeFactors, q := prod_primeFactors_squarefree m hsq
    rw [hp, ← hprod_val]
    exact hprod_ind
  have hkt : Nat.ModEq 4 (m.primeFactors.card + 2 * t) (3 ^ t) := by
    have hS_val : Nat.ModEq 4 (∑ q ∈ m.primeFactors, q)
        (m.primeFactors.card + 2 * t) := by
      rw [← hsum_val]
      exact hsum_ind
    exact (hS_val.symm.trans hS).trans hm3
  by_cases he : t % 2 = 0
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, t = 2 * i := ⟨t / 2, by omega⟩
    rw [hi] at hkt
    have h3 : 3 ^ (2 * i) % 4 = 1 := pow_three_even i
    have h4 : (m.primeFactors.card + 2 * (2 * i)) % 4 = 3 ^ (2 * i) % 4 := hkt
    rw [h3] at h4
    omega
  · have h3 : 3 ^ t % 4 = 3 := by
      have ht2 : t = 2 * (t / 2) + 1 := by omega
      rw [ht2]
      exact pow_three_odd (t / 2)
    have h4 : (m.primeFactors.card + 2 * t) % 4 = 3 ^ t % 4 := hkt
    rw [h3] at h4
    have h2t : 2 * t % 4 = 2 := by omega
    omega
-- simp.AI include end: t_one_cofactor_card_mod_four

-- simp.AI include begin: cofactor_card_ge_139 sha256=fcbdfdb594c18efd98ec7dfa19116b1d4707a7b97f548e57c1aedfc88dc33596
-- simp.AI include begin: cofactor_card_ge_seventyseven sha256=04a6fb8ae8cc3f3f64d4d1d5db718c95f2555f93d15e5c4ff821d734dde68d7c
-- cofactor_card_ge_seventyseven: raises cofactor_card_ge_fortyone 41 -> 77

-- simp.AI include begin: cofactor_card_ge_fortyone sha256=8e4da6e61371d051c60ef12b9399f671effe0d897943fc9d7c3f46c33394cfe7
-- simp.AI include begin: cofactor_recip_lower_sharp sha256=c93a7475100b7334060ce3d7fe0505e0a2db1d9b9cf8b28a21f89e27a92aebc0
-- simp.AI include begin: giuga_cofactor_recip_identity sha256=c252bab5c9d51c3067393153f67c2f4fb06cba1d94eb95e640b4c421dc12b0a9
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

theorem cofactor_recip_lower_sharp (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) : (5 : ℚ) / 3 - 4 / (M : ℚ) ≤ ∑ t ∈ (M / r).primeFactors, (t : ℚ)⁻¹ := by
  have hid := giuga_cofactor_recip_identity M r hM hsq hr h
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hrne2 : r ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ M := by rw [← h2]; exact hrdvd
    obtain ⟨k, hk⟩ := h2dvd
    obtain ⟨j, hj⟩ := hodd
    omega
  have hr3 : 3 ≤ r := by
    have := hrprime.two_le
    omega
  have hr3q : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
  have hinvr : (r : ℚ)⁻¹ ≤ 1 / 3 := by
    have h0 : (r : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hr3q
    have h3 : (3 : ℚ)⁻¹ = 1 / 3 := by norm_num
    linarith [h0, h3]
  rw [hid]
  linarith [hinvr]
-- simp.AI include end: cofactor_recip_lower_sharp

-- simp.AI include begin: sum_inv_odd_prime_card_le_forty_lt sha256=915c40d34bba5cab18a6e22357b0965673edbca43493d7a3e262025797351ada
-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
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

theorem sum_inv_odd_prime_envelope (K : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ K) :
    ∑ p ∈ T, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  linarith
-- simp.AI include end: sum_inv_odd_prime_envelope

theorem nth_of_count (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

set_option maxRecDepth 100000

theorem sum_inv_odd_prime_card_le_forty_lt (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p) (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 40) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 22 / 15 := by
  have hb := sum_inv_odd_prime_envelope 40 T hT h2 hcard
  have e0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 0 = 3 :=
    nth_of_count _ 0 3 (by norm_num) (by decide)
  have e1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1 = 5 :=
    nth_of_count _ 1 5 (by norm_num) (by decide)
  have e2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2 = 7 :=
    nth_of_count _ 2 7 (by norm_num) (by decide)
  have e3 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 3 = 11 :=
    nth_of_count _ 3 11 (by norm_num) (by decide)
  have e4 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 4 = 13 :=
    nth_of_count _ 4 13 (by norm_num) (by decide)
  have e5 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 5 = 17 :=
    nth_of_count _ 5 17 (by norm_num) (by decide)
  have e6 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 6 = 19 :=
    nth_of_count _ 6 19 (by norm_num) (by decide)
  have e7 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 7 = 23 :=
    nth_of_count _ 7 23 (by norm_num) (by decide)
  have e8 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 8 = 29 :=
    nth_of_count _ 8 29 (by norm_num) (by decide)
  have e9 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 9 = 31 :=
    nth_of_count _ 9 31 (by norm_num) (by decide)
  have e10 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 10 = 37 :=
    nth_of_count _ 10 37 (by norm_num) (by decide)
  have e11 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11 = 41 :=
    nth_of_count _ 11 41 (by norm_num) (by decide)
  have e12 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 12 = 43 :=
    nth_of_count _ 12 43 (by norm_num) (by decide)
  have e13 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 13 = 47 :=
    nth_of_count _ 13 47 (by norm_num) (by decide)
  have e14 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 14 = 53 :=
    nth_of_count _ 14 53 (by norm_num) (by decide)
  have e15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count _ 15 59 (by norm_num) (by decide)
  have e16 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 :=
    nth_of_count _ 16 61 (by norm_num) (by decide)
  have e17 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 :=
    nth_of_count _ 17 67 (by norm_num) (by decide)
  have e18 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 18 = 71 :=
    nth_of_count _ 18 71 (by norm_num) (by decide)
  have e19 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 19 = 73 :=
    nth_of_count _ 19 73 (by norm_num) (by decide)
  have e20 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 20 = 79 :=
    nth_of_count _ 20 79 (by norm_num) (by decide)
  have e21 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 21 = 83 :=
    nth_of_count _ 21 83 (by norm_num) (by decide)
  have e22 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 22 = 89 :=
    nth_of_count _ 22 89 (by norm_num) (by decide)
  have e23 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 23 = 97 :=
    nth_of_count _ 23 97 (by norm_num) (by decide)
  have e24 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 24 = 101 :=
    nth_of_count _ 24 101 (by norm_num) (by decide)
  have e25 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 25 = 103 :=
    nth_of_count _ 25 103 (by norm_num) (by decide)
  have e26 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 26 = 107 :=
    nth_of_count _ 26 107 (by norm_num) (by decide)
  have e27 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 27 = 109 :=
    nth_of_count _ 27 109 (by norm_num) (by decide)
  have e28 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 28 = 113 :=
    nth_of_count _ 28 113 (by norm_num) (by decide)
  have e29 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 29 = 127 :=
    nth_of_count _ 29 127 (by norm_num) (by decide)
  have e30 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 30 = 131 :=
    nth_of_count _ 30 131 (by norm_num) (by decide)
  have e31 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 31 = 137 :=
    nth_of_count _ 31 137 (by norm_num) (by decide)
  have e32 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 32 = 139 :=
    nth_of_count _ 32 139 (by norm_num) (by decide)
  have e33 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 33 = 149 :=
    nth_of_count _ 33 149 (by norm_num) (by decide)
  have e34 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 34 = 151 :=
    nth_of_count _ 34 151 (by norm_num) (by decide)
  have e35 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 35 = 157 :=
    nth_of_count _ 35 157 (by norm_num) (by decide)
  have e36 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 36 = 163 :=
    nth_of_count _ 36 163 (by norm_num) (by decide)
  have e37 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 37 = 167 :=
    nth_of_count _ 37 167 (by norm_num) (by decide)
  have e38 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 38 = 173 :=
    nth_of_count _ 38 173 (by norm_num) (by decide)
  have e39 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 39 = 179 :=
    nth_of_count _ 39 179 (by norm_num) (by decide)
  have hval : (∑ i ∈ Finset.range 40,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 22 / 15 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [e39, e38, e37, e36, e35, e34, e33, e32, e31, e30, e29, e28, e27, e26,
        e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10,
        e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_odd_prime_card_le_forty_lt

theorem cofactor_card_ge_fortyone (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hM20 : 20 ≤ M) :
    41 ≤ (M / r).primeFactors.card := by
  by_contra hlt
  push_neg at hlt
  have hcard : (M / r).primeFactors.card ≤ 40 := by omega
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr0 : r ≠ 0 := hrprime.ne_zero
  have hdiv : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hgcd : M.gcd r = r := Nat.gcd_eq_right hdiv
  have hsub : (M / r).primeFactors ⊆ M.primeFactors := by
    have heq : (M / r).primeFactors = M.primeFactors \ r.primeFactors := by
      have hh := Nat.primeFactors_div_gcd hsq hr0
      rwa [hgcd] at hh
    intro p hp
    rw [heq] at hp
    exact (Finset.mem_sdiff.mp hp).1
  have hT : ∀ p ∈ (M / r).primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2 : ∀ p ∈ (M / r).primeFactors, p ≠ 2 := by
    intro p hp hpeq
    have hpM : p ∈ M.primeFactors := hsub hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    have hMmod : M % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hpeq] at hpdvd
    have hzero : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
    omega
  have hub := sum_inv_odd_prime_card_le_forty_lt (M / r).primeFactors hT h2 hcard
  have hlb := cofactor_recip_lower_sharp M r hM hsq hodd hr h
  have h20q : (20 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM20
  have h4 : (4 : ℚ) / (M : ℚ) ≤ 4 / 20 := by
    have h1 : (1 : ℚ) / (M : ℚ) ≤ 1 / 20 := by
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℚ) < 20) h20q
    calc (4 : ℚ) / (M : ℚ) = 4 * (1 / (M : ℚ)) := by ring
      _ ≤ 4 * (1 / 20) := by exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 / 20 := by norm_num
  linarith
-- simp.AI include end: cofactor_card_ge_fortyone

-- simp.AI include begin: sum_inv_odd_prime_range_forty_lt sha256=c22898922a6a3eb49a9148e8216d4072ca1e428a535f56c2e4d61c7fecf064e5
theorem nth_of_count' (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

theorem sum_inv_odd_prime_range_forty_lt :
    ∑ i ∈ Finset.range 40,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 22 / 15 := by
  have e0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 0 = 3 :=
    nth_of_count' _ 0 3 (by norm_num) (by decide)
  have e1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1 = 5 :=
    nth_of_count' _ 1 5 (by norm_num) (by decide)
  have e2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2 = 7 :=
    nth_of_count' _ 2 7 (by norm_num) (by decide)
  have e3 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 3 = 11 :=
    nth_of_count' _ 3 11 (by norm_num) (by decide)
  have e4 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 4 = 13 :=
    nth_of_count' _ 4 13 (by norm_num) (by decide)
  have e5 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 5 = 17 :=
    nth_of_count' _ 5 17 (by norm_num) (by decide)
  have e6 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 6 = 19 :=
    nth_of_count' _ 6 19 (by norm_num) (by decide)
  have e7 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 7 = 23 :=
    nth_of_count' _ 7 23 (by norm_num) (by decide)
  have e8 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 8 = 29 :=
    nth_of_count' _ 8 29 (by norm_num) (by decide)
  have e9 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 9 = 31 :=
    nth_of_count' _ 9 31 (by norm_num) (by decide)
  have e10 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 10 = 37 :=
    nth_of_count' _ 10 37 (by norm_num) (by decide)
  have e11 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11 = 41 :=
    nth_of_count' _ 11 41 (by norm_num) (by decide)
  have e12 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 12 = 43 :=
    nth_of_count' _ 12 43 (by norm_num) (by decide)
  have e13 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 13 = 47 :=
    nth_of_count' _ 13 47 (by norm_num) (by decide)
  have e14 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 14 = 53 :=
    nth_of_count' _ 14 53 (by norm_num) (by decide)
  have e15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count' _ 15 59 (by norm_num) (by decide)
  have e16 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 :=
    nth_of_count' _ 16 61 (by norm_num) (by decide)
  have e17 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 :=
    nth_of_count' _ 17 67 (by norm_num) (by decide)
  have e18 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 18 = 71 :=
    nth_of_count' _ 18 71 (by norm_num) (by decide)
  have e19 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 19 = 73 :=
    nth_of_count' _ 19 73 (by norm_num) (by decide)
  have e20 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 20 = 79 :=
    nth_of_count' _ 20 79 (by norm_num) (by decide)
  have e21 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 21 = 83 :=
    nth_of_count' _ 21 83 (by norm_num) (by decide)
  have e22 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 22 = 89 :=
    nth_of_count' _ 22 89 (by norm_num) (by decide)
  have e23 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 23 = 97 :=
    nth_of_count' _ 23 97 (by norm_num) (by decide)
  have e24 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 24 = 101 :=
    nth_of_count' _ 24 101 (by norm_num) (by decide)
  have e25 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 25 = 103 :=
    nth_of_count' _ 25 103 (by norm_num) (by decide)
  have e26 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 26 = 107 :=
    nth_of_count' _ 26 107 (by norm_num) (by decide)
  have e27 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 27 = 109 :=
    nth_of_count' _ 27 109 (by norm_num) (by decide)
  have e28 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 28 = 113 :=
    nth_of_count' _ 28 113 (by norm_num) (by decide)
  have e29 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 29 = 127 :=
    nth_of_count' _ 29 127 (by norm_num) (by decide)
  have e30 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 30 = 131 :=
    nth_of_count' _ 30 131 (by norm_num) (by decide)
  have e31 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 31 = 137 :=
    nth_of_count' _ 31 137 (by norm_num) (by decide)
  have e32 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 32 = 139 :=
    nth_of_count' _ 32 139 (by norm_num) (by decide)
  have e33 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 33 = 149 :=
    nth_of_count' _ 33 149 (by norm_num) (by decide)
  have e34 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 34 = 151 :=
    nth_of_count' _ 34 151 (by norm_num) (by decide)
  have e35 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 35 = 157 :=
    nth_of_count' _ 35 157 (by norm_num) (by decide)
  have e36 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 36 = 163 :=
    nth_of_count' _ 36 163 (by norm_num) (by decide)
  have e37 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 37 = 167 :=
    nth_of_count' _ 37 167 (by norm_num) (by decide)
  have e38 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 38 = 173 :=
    nth_of_count' _ 38 173 (by norm_num) (by decide)
  have e39 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 39 = 179 :=
    nth_of_count' _ 39 179 (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e39, e38, e37, e36, e35, e34, e33, e32, e31, e30, e29, e28, e27, e26,
      e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10,
      e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  norm_num
-- simp.AI include end: sum_inv_odd_prime_range_forty_lt

theorem cofactor_card_ge_seventyseven (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hM20 : 20 ≤ M) :
    77 ≤ (M / r).primeFactors.card := by
  by_contra hlt
  push_neg at hlt
  have hcard : (M / r).primeFactors.card ≤ 76 := by omega
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr0 : r ≠ 0 := hrprime.ne_zero
  have hdiv : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hgcd : M.gcd r = r := Nat.gcd_eq_right hdiv
  have hsub : (M / r).primeFactors ⊆ M.primeFactors := by
    have heq : (M / r).primeFactors = M.primeFactors \ r.primeFactors := by
      have hh := Nat.primeFactors_div_gcd hsq hr0
      rwa [hgcd] at hh
    intro p hp
    rw [heq] at hp
    exact (Finset.mem_sdiff.mp hp).1
  have hT : ∀ p ∈ (M / r).primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2ne : ∀ p ∈ (M / r).primeFactors, p ≠ 2 := by
    intro p hp hpeq
    have hpM : p ∈ M.primeFactors := hsub hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    have hMmod : M % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hpeq] at hpdvd
    have hzero : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
    omega
  have h41 := cofactor_card_ge_fortyone M r hM hsq hodd hr h hM20
  have hrnot : r ∉ (M / r).primeFactors := by
    intro hrt
    have hr2 : r * r ∣ M := by
      have hmul : r * (M / r) = M := Nat.mul_div_cancel' hdiv
      rw [← hmul]
      exact Nat.mul_dvd_mul_left r (Nat.mem_primeFactors.mp hrt).2.1
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq r) hrprime hr2
  have hcardM : 42 ≤ M.primeFactors.card := by
    have hsub' : (M / r).primeFactors ∪ {r} ⊆ M.primeFactors := by
      intro p hp
      rcases Finset.mem_union.mp hp with hh | hh
      · exact hsub hh
      · rw [Finset.mem_singleton.mp hh]; exact hr
    have hcard2 : ((M / r).primeFactors ∪ {r}).card = (M / r).primeFactors.card + 1 := by
      rw [Finset.card_union_of_disjoint, Finset.card_singleton]
      rw [Finset.disjoint_singleton_right]; exact hrnot
    calc 42 ≤ (M / r).primeFactors.card + 1 := by omega
      _ = ((M / r).primeFactors ∪ {r}).card := hcard2.symm
      _ ≤ M.primeFactors.card := Finset.card_le_card hsub'
  have hMlarge : 3 ^ 42 ≤ M := by
    have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
    have hall : ∀ p ∈ M.primeFactors, 3 ≤ p := by
      intro p hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2eq
        have hpd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
        rw [h2eq] at hpd
        have hz : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpd
        have ho : M % 2 = 1 := Nat.odd_iff.mp hodd
        omega
      have := hpp.two_le
      omega
    have hge : (3 : ℕ) ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' (fun p hp => hall p hp)
    calc 3 ^ 42 ≤ 3 ^ M.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ∏ p ∈ M.primeFactors, p := hge
      _ = M := hprod
  have h4M : (4 : ℚ) / (M : ℚ) ≤ 4 / ((3 : ℚ) ^ 42) := by
    have hMq : ((3 : ℚ) ^ 42) ≤ (M : ℚ) := by exact_mod_cast hMlarge
    have hpos : (0 : ℚ) < (3 : ℚ) ^ 42 := by positivity
    have hinv : (1 : ℚ) / (M : ℚ) ≤ 1 / ((3 : ℚ) ^ 42) := by
      rw [one_div, one_div]; exact inv_anti₀ hpos hMq
    calc (4 : ℚ) / (M : ℚ) = 4 * (1 / (M : ℚ)) := by ring
      _ ≤ 4 * (1 / ((3 : ℚ) ^ 42)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 4 / ((3 : ℚ) ^ 42) := by ring
  have hlow := cofactor_recip_lower_sharp M r hM hsq hodd hr h
  have hLower : (5 : ℚ) / 3 - 4 / ((3 : ℚ) ^ 42) ≤ ∑ p ∈ (M / r).primeFactors, (p : ℚ)⁻¹ := by
    linarith
  have hEnv := sum_inv_odd_prime_envelope 76 (M / r).primeFactors hT h2ne hcard
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]; exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hnth40 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 40 = 181 :=
    nth_of_count' _ 40 181 (by norm_num) (by decide)
  set f : ℕ → ℚ := fun i => ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ with hf
  have hsplit : ∑ i ∈ Finset.range 76, f i
      = ∑ i ∈ Finset.range 40, f i + ∑ i ∈ Finset.Ico 40 76, f i := by
    have hunion : Finset.range 76 = Finset.range 40 ∪ Finset.Ico 40 76 := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 40) (Finset.Ico 40 76) := by
      rw [Finset.disjoint_left]; intro i hi hj
      simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico] at hj; omega
    rw [hunion, Finset.sum_union hdisj]
  have hf40 : ∑ i ∈ Finset.range 40, f i ≤ 22 / 15 := by
    rw [hf]; exact le_of_lt sum_inv_odd_prime_range_forty_lt
  have htailterm : ∀ i ∈ Finset.Ico 40 76, f i ≤ (181 : ℚ)⁻¹ := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hle : 181 ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i := by
      have hmono : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 40
          ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i :=
        Nat.nth_monotone hinf (by omega)
      rwa [hnth40] at hmono
    have hq : (181 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ) := by
      exact_mod_cast hle
    simp only [hf]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hq
  have hIco : ∑ i ∈ Finset.Ico 40 76, f i ≤ 36 * (181 : ℚ)⁻¹ := by
    have h1 : ∑ i ∈ Finset.Ico 40 76, f i ≤ ∑ _i ∈ Finset.Ico 40 76, (181 : ℚ)⁻¹ :=
      Finset.sum_le_sum htailterm
    have h2 : ∑ _i ∈ Finset.Ico 40 76, (181 : ℚ)⁻¹ = (36 : ℚ) * (181 : ℚ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.Ico 40 76).card : ℚ) = 36 := by
        have hcc : (Finset.Ico 40 76).card = 36 := by simp
        exact_mod_cast hcc
      rw [hc]
    linarith [h1, h2]
  have hUpper : ∑ i ∈ Finset.range 76, f i ≤ 22 / 15 + 36 * (181 : ℚ)⁻¹ := by
    rw [hsplit]; linarith [hf40, hIco]
  have hEnvQ : ∑ p ∈ (M / r).primeFactors, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 76, f i := by
    have := hEnv
    simpa only [hf] using this
  have hUpper2 : ∑ p ∈ (M / r).primeFactors, (p : ℚ)⁻¹ ≤ 22 / 15 + 36 * (181 : ℚ)⁻¹ :=
    le_trans hEnvQ hUpper
  have hnum : 22 / 15 + 36 * (181 : ℚ)⁻¹ < (5 : ℚ) / 3 - 4 / ((3 : ℚ) ^ 42) := by norm_num
  linarith [hUpper2, hLower, hnum]
-- simp.AI include end: cofactor_card_ge_seventyseven

-- simp.AI include begin: sum_inv_odd_prime_range_138_lt sha256=5d997241d9d43f93ec371b0667ff01f03be8eeb552c206b2e7514b872655122a
theorem nth_of_count_138 (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

set_option maxRecDepth 200000 in set_option maxHeartbeats 3000000 in
theorem sum_inv_odd_prime_range_138_lt :
    ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 5 / 3 - 4 / ((3 : ℚ) ^ 78) := by
  have e0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 0 = 3 :=
    nth_of_count_138 _ 0 3 (by norm_num) (by decide)
  have e1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1 = 5 :=
    nth_of_count_138 _ 1 5 (by norm_num) (by decide)
  have e2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2 = 7 :=
    nth_of_count_138 _ 2 7 (by norm_num) (by decide)
  have e3 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 3 = 11 :=
    nth_of_count_138 _ 3 11 (by norm_num) (by decide)
  have e4 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 4 = 13 :=
    nth_of_count_138 _ 4 13 (by norm_num) (by decide)
  have e5 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 5 = 17 :=
    nth_of_count_138 _ 5 17 (by norm_num) (by decide)
  have e6 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 6 = 19 :=
    nth_of_count_138 _ 6 19 (by norm_num) (by decide)
  have e7 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 7 = 23 :=
    nth_of_count_138 _ 7 23 (by norm_num) (by decide)
  have e8 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 8 = 29 :=
    nth_of_count_138 _ 8 29 (by norm_num) (by decide)
  have e9 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 9 = 31 :=
    nth_of_count_138 _ 9 31 (by norm_num) (by decide)
  have e10 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 10 = 37 :=
    nth_of_count_138 _ 10 37 (by norm_num) (by decide)
  have e11 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11 = 41 :=
    nth_of_count_138 _ 11 41 (by norm_num) (by decide)
  have e12 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 12 = 43 :=
    nth_of_count_138 _ 12 43 (by norm_num) (by decide)
  have e13 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 13 = 47 :=
    nth_of_count_138 _ 13 47 (by norm_num) (by decide)
  have e14 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 14 = 53 :=
    nth_of_count_138 _ 14 53 (by norm_num) (by decide)
  have e15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count_138 _ 15 59 (by norm_num) (by decide)
  have e16 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 :=
    nth_of_count_138 _ 16 61 (by norm_num) (by decide)
  have e17 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 :=
    nth_of_count_138 _ 17 67 (by norm_num) (by decide)
  have e18 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 18 = 71 :=
    nth_of_count_138 _ 18 71 (by norm_num) (by decide)
  have e19 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 19 = 73 :=
    nth_of_count_138 _ 19 73 (by norm_num) (by decide)
  have e20 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 20 = 79 :=
    nth_of_count_138 _ 20 79 (by norm_num) (by decide)
  have e21 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 21 = 83 :=
    nth_of_count_138 _ 21 83 (by norm_num) (by decide)
  have e22 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 22 = 89 :=
    nth_of_count_138 _ 22 89 (by norm_num) (by decide)
  have e23 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 23 = 97 :=
    nth_of_count_138 _ 23 97 (by norm_num) (by decide)
  have e24 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 24 = 101 :=
    nth_of_count_138 _ 24 101 (by norm_num) (by decide)
  have e25 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 25 = 103 :=
    nth_of_count_138 _ 25 103 (by norm_num) (by decide)
  have e26 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 26 = 107 :=
    nth_of_count_138 _ 26 107 (by norm_num) (by decide)
  have e27 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 27 = 109 :=
    nth_of_count_138 _ 27 109 (by norm_num) (by decide)
  have e28 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 28 = 113 :=
    nth_of_count_138 _ 28 113 (by norm_num) (by decide)
  have e29 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 29 = 127 :=
    nth_of_count_138 _ 29 127 (by norm_num) (by decide)
  have e30 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 30 = 131 :=
    nth_of_count_138 _ 30 131 (by norm_num) (by decide)
  have e31 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 31 = 137 :=
    nth_of_count_138 _ 31 137 (by norm_num) (by decide)
  have e32 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 32 = 139 :=
    nth_of_count_138 _ 32 139 (by norm_num) (by decide)
  have e33 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 33 = 149 :=
    nth_of_count_138 _ 33 149 (by norm_num) (by decide)
  have e34 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 34 = 151 :=
    nth_of_count_138 _ 34 151 (by norm_num) (by decide)
  have e35 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 35 = 157 :=
    nth_of_count_138 _ 35 157 (by norm_num) (by decide)
  have e36 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 36 = 163 :=
    nth_of_count_138 _ 36 163 (by norm_num) (by decide)
  have e37 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 37 = 167 :=
    nth_of_count_138 _ 37 167 (by norm_num) (by decide)
  have e38 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 38 = 173 :=
    nth_of_count_138 _ 38 173 (by norm_num) (by decide)
  have e39 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 39 = 179 :=
    nth_of_count_138 _ 39 179 (by norm_num) (by decide)
  have e40 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 40 = 181 :=
    nth_of_count_138 _ 40 181 (by norm_num) (by decide)
  have e41 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 41 = 191 :=
    nth_of_count_138 _ 41 191 (by norm_num) (by decide)
  have e42 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 42 = 193 :=
    nth_of_count_138 _ 42 193 (by norm_num) (by decide)
  have e43 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 43 = 197 :=
    nth_of_count_138 _ 43 197 (by norm_num) (by decide)
  have e44 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 44 = 199 :=
    nth_of_count_138 _ 44 199 (by norm_num) (by decide)
  have e45 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 45 = 211 :=
    nth_of_count_138 _ 45 211 (by norm_num) (by decide)
  have e46 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 46 = 223 :=
    nth_of_count_138 _ 46 223 (by norm_num) (by decide)
  have e47 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 47 = 227 :=
    nth_of_count_138 _ 47 227 (by norm_num) (by decide)
  have e48 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 48 = 229 :=
    nth_of_count_138 _ 48 229 (by norm_num) (by decide)
  have e49 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 49 = 233 :=
    nth_of_count_138 _ 49 233 (by norm_num) (by decide)
  have e50 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 50 = 239 :=
    nth_of_count_138 _ 50 239 (by norm_num) (by decide)
  have e51 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 51 = 241 :=
    nth_of_count_138 _ 51 241 (by norm_num) (by decide)
  have e52 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 52 = 251 :=
    nth_of_count_138 _ 52 251 (by norm_num) (by decide)
  have e53 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 53 = 257 :=
    nth_of_count_138 _ 53 257 (by norm_num) (by decide)
  have e54 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 54 = 263 :=
    nth_of_count_138 _ 54 263 (by norm_num) (by decide)
  have e55 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 55 = 269 :=
    nth_of_count_138 _ 55 269 (by norm_num) (by decide)
  have e56 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 56 = 271 :=
    nth_of_count_138 _ 56 271 (by norm_num) (by decide)
  have e57 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 57 = 277 :=
    nth_of_count_138 _ 57 277 (by norm_num) (by decide)
  have e58 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 58 = 281 :=
    nth_of_count_138 _ 58 281 (by norm_num) (by decide)
  have e59 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 59 = 283 :=
    nth_of_count_138 _ 59 283 (by norm_num) (by decide)
  have e60 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 60 = 293 :=
    nth_of_count_138 _ 60 293 (by norm_num) (by decide)
  have e61 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 61 = 307 :=
    nth_of_count_138 _ 61 307 (by norm_num) (by decide)
  have e62 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 62 = 311 :=
    nth_of_count_138 _ 62 311 (by norm_num) (by decide)
  have e63 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 63 = 313 :=
    nth_of_count_138 _ 63 313 (by norm_num) (by decide)
  have e64 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 64 = 317 :=
    nth_of_count_138 _ 64 317 (by norm_num) (by decide)
  have e65 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 65 = 331 :=
    nth_of_count_138 _ 65 331 (by norm_num) (by decide)
  have e66 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 66 = 337 :=
    nth_of_count_138 _ 66 337 (by norm_num) (by decide)
  have e67 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 67 = 347 :=
    nth_of_count_138 _ 67 347 (by norm_num) (by decide)
  have e68 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 68 = 349 :=
    nth_of_count_138 _ 68 349 (by norm_num) (by decide)
  have e69 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 69 = 353 :=
    nth_of_count_138 _ 69 353 (by norm_num) (by decide)
  have e70 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 70 = 359 :=
    nth_of_count_138 _ 70 359 (by norm_num) (by decide)
  have e71 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 71 = 367 :=
    nth_of_count_138 _ 71 367 (by norm_num) (by decide)
  have e72 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 72 = 373 :=
    nth_of_count_138 _ 72 373 (by norm_num) (by decide)
  have e73 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 73 = 379 :=
    nth_of_count_138 _ 73 379 (by norm_num) (by decide)
  have e74 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 74 = 383 :=
    nth_of_count_138 _ 74 383 (by norm_num) (by decide)
  have e75 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 75 = 389 :=
    nth_of_count_138 _ 75 389 (by norm_num) (by decide)
  have e76 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 76 = 397 :=
    nth_of_count_138 _ 76 397 (by norm_num) (by decide)
  have e77 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 77 = 401 :=
    nth_of_count_138 _ 77 401 (by norm_num) (by decide)
  have e78 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 78 = 409 :=
    nth_of_count_138 _ 78 409 (by norm_num) (by decide)
  have e79 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 79 = 419 :=
    nth_of_count_138 _ 79 419 (by norm_num) (by decide)
  have e80 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 80 = 421 :=
    nth_of_count_138 _ 80 421 (by norm_num) (by decide)
  have e81 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 81 = 431 :=
    nth_of_count_138 _ 81 431 (by norm_num) (by decide)
  have e82 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 82 = 433 :=
    nth_of_count_138 _ 82 433 (by norm_num) (by decide)
  have e83 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 83 = 439 :=
    nth_of_count_138 _ 83 439 (by norm_num) (by decide)
  have e84 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 84 = 443 :=
    nth_of_count_138 _ 84 443 (by norm_num) (by decide)
  have e85 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 85 = 449 :=
    nth_of_count_138 _ 85 449 (by norm_num) (by decide)
  have e86 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 86 = 457 :=
    nth_of_count_138 _ 86 457 (by norm_num) (by decide)
  have e87 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 87 = 461 :=
    nth_of_count_138 _ 87 461 (by norm_num) (by decide)
  have e88 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 88 = 463 :=
    nth_of_count_138 _ 88 463 (by norm_num) (by decide)
  have e89 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 89 = 467 :=
    nth_of_count_138 _ 89 467 (by norm_num) (by decide)
  have e90 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 90 = 479 :=
    nth_of_count_138 _ 90 479 (by norm_num) (by decide)
  have e91 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 91 = 487 :=
    nth_of_count_138 _ 91 487 (by norm_num) (by decide)
  have e92 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 92 = 491 :=
    nth_of_count_138 _ 92 491 (by norm_num) (by decide)
  have e93 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 93 = 499 :=
    nth_of_count_138 _ 93 499 (by norm_num) (by decide)
  have e94 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 94 = 503 :=
    nth_of_count_138 _ 94 503 (by norm_num) (by decide)
  have e95 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 95 = 509 :=
    nth_of_count_138 _ 95 509 (by norm_num) (by decide)
  have e96 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 96 = 521 :=
    nth_of_count_138 _ 96 521 (by norm_num) (by decide)
  have e97 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 97 = 523 :=
    nth_of_count_138 _ 97 523 (by norm_num) (by decide)
  have e98 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 98 = 541 :=
    nth_of_count_138 _ 98 541 (by norm_num) (by decide)
  have e99 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 99 = 547 :=
    nth_of_count_138 _ 99 547 (by norm_num) (by decide)
  have e100 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 100 = 557 :=
    nth_of_count_138 _ 100 557 (by norm_num) (by decide)
  have e101 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 101 = 563 :=
    nth_of_count_138 _ 101 563 (by norm_num) (by decide)
  have e102 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 102 = 569 :=
    nth_of_count_138 _ 102 569 (by norm_num) (by decide)
  have e103 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 103 = 571 :=
    nth_of_count_138 _ 103 571 (by norm_num) (by decide)
  have e104 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 104 = 577 :=
    nth_of_count_138 _ 104 577 (by norm_num) (by decide)
  have e105 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 105 = 587 :=
    nth_of_count_138 _ 105 587 (by norm_num) (by decide)
  have e106 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 106 = 593 :=
    nth_of_count_138 _ 106 593 (by norm_num) (by decide)
  have e107 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 107 = 599 :=
    nth_of_count_138 _ 107 599 (by norm_num) (by decide)
  have e108 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 108 = 601 :=
    nth_of_count_138 _ 108 601 (by norm_num) (by decide)
  have e109 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 109 = 607 :=
    nth_of_count_138 _ 109 607 (by norm_num) (by decide)
  have e110 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 110 = 613 :=
    nth_of_count_138 _ 110 613 (by norm_num) (by decide)
  have e111 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 111 = 617 :=
    nth_of_count_138 _ 111 617 (by norm_num) (by decide)
  have e112 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 112 = 619 :=
    nth_of_count_138 _ 112 619 (by norm_num) (by decide)
  have e113 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 113 = 631 :=
    nth_of_count_138 _ 113 631 (by norm_num) (by decide)
  have e114 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 114 = 641 :=
    nth_of_count_138 _ 114 641 (by norm_num) (by decide)
  have e115 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 115 = 643 :=
    nth_of_count_138 _ 115 643 (by norm_num) (by decide)
  have e116 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 116 = 647 :=
    nth_of_count_138 _ 116 647 (by norm_num) (by decide)
  have e117 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 117 = 653 :=
    nth_of_count_138 _ 117 653 (by norm_num) (by decide)
  have e118 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 118 = 659 :=
    nth_of_count_138 _ 118 659 (by norm_num) (by decide)
  have e119 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 119 = 661 :=
    nth_of_count_138 _ 119 661 (by norm_num) (by decide)
  have e120 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 120 = 673 :=
    nth_of_count_138 _ 120 673 (by norm_num) (by decide)
  have e121 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 121 = 677 :=
    nth_of_count_138 _ 121 677 (by norm_num) (by decide)
  have e122 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 122 = 683 :=
    nth_of_count_138 _ 122 683 (by norm_num) (by decide)
  have e123 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 123 = 691 :=
    nth_of_count_138 _ 123 691 (by norm_num) (by decide)
  have e124 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 124 = 701 :=
    nth_of_count_138 _ 124 701 (by norm_num) (by decide)
  have e125 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 125 = 709 :=
    nth_of_count_138 _ 125 709 (by norm_num) (by decide)
  have e126 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 126 = 719 :=
    nth_of_count_138 _ 126 719 (by norm_num) (by decide)
  have e127 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 127 = 727 :=
    nth_of_count_138 _ 127 727 (by norm_num) (by decide)
  have e128 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 128 = 733 :=
    nth_of_count_138 _ 128 733 (by norm_num) (by decide)
  have e129 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 129 = 739 :=
    nth_of_count_138 _ 129 739 (by norm_num) (by decide)
  have e130 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 130 = 743 :=
    nth_of_count_138 _ 130 743 (by norm_num) (by decide)
  have e131 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 131 = 751 :=
    nth_of_count_138 _ 131 751 (by norm_num) (by decide)
  have e132 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 132 = 757 :=
    nth_of_count_138 _ 132 757 (by norm_num) (by decide)
  have e133 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 133 = 761 :=
    nth_of_count_138 _ 133 761 (by norm_num) (by decide)
  have e134 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 134 = 769 :=
    nth_of_count_138 _ 134 769 (by norm_num) (by decide)
  have e135 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 135 = 773 :=
    nth_of_count_138 _ 135 773 (by norm_num) (by decide)
  have e136 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 136 = 787 :=
    nth_of_count_138 _ 136 787 (by norm_num) (by decide)
  have e137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 :=
    nth_of_count_138 _ 137 797 (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e137, e136, e135, e134, e133, e132, e131, e130, e129, e128, e127, e126, e125,
      e124, e123, e122, e121, e120, e119, e118, e117, e116, e115, e114, e113, e112,
      e111, e110, e109, e108, e107, e106, e105, e104, e103, e102, e101, e100, e99, e98,
      e97, e96, e95, e94, e93, e92, e91, e90, e89, e88, e87, e86, e85, e84, e83, e82,
      e81, e80, e79, e78, e77, e76, e75, e74, e73, e72, e71, e70, e69, e68, e67, e66,
      e65, e64, e63, e62, e61, e60, e59, e58, e57, e56, e55, e54, e53, e52, e51, e50,
      e49, e48, e47, e46, e45, e44, e43, e42, e41, e40, e39, e38, e37, e36, e35, e34,
      e33, e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18,
      e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  norm_num
-- simp.AI include end: sum_inv_odd_prime_range_138_lt

theorem cofactor_card_ge_139 (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hM20 : 20 ≤ M) :
    139 ≤ (M / r).primeFactors.card := by
  by_contra hlt
  push_neg at hlt
  have hcard : (M / r).primeFactors.card ≤ 138 := by omega
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr0 : r ≠ 0 := hrprime.ne_zero
  have hdiv : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hgcd : M.gcd r = r := Nat.gcd_eq_right hdiv
  have hsub : (M / r).primeFactors ⊆ M.primeFactors := by
    have heq : (M / r).primeFactors = M.primeFactors \ r.primeFactors := by
      have hh := Nat.primeFactors_div_gcd hsq hr0
      rwa [hgcd] at hh
    intro p hp
    rw [heq] at hp
    exact (Finset.mem_sdiff.mp hp).1
  have hT : ∀ p ∈ (M / r).primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2ne : ∀ p ∈ (M / r).primeFactors, p ≠ 2 := by
    intro p hp hpeq
    have hpM : p ∈ M.primeFactors := hsub hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    have hMmod : M % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hpeq] at hpdvd
    have hzero : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
    omega
  have h77 := cofactor_card_ge_seventyseven M r hM hsq hodd hr h hM20
  have hrnot : r ∉ (M / r).primeFactors := by
    intro hrt
    have hr2 : r * r ∣ M := by
      have hmul : r * (M / r) = M := Nat.mul_div_cancel' hdiv
      rw [← hmul]
      exact Nat.mul_dvd_mul_left r (Nat.mem_primeFactors.mp hrt).2.1
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq r) hrprime hr2
  have hcardM : 78 ≤ M.primeFactors.card := by
    have hsub' : (M / r).primeFactors ∪ {r} ⊆ M.primeFactors := by
      intro p hp
      rcases Finset.mem_union.mp hp with hh | hh
      · exact hsub hh
      · rw [Finset.mem_singleton.mp hh]; exact hr
    have hcard2 : ((M / r).primeFactors ∪ {r}).card = (M / r).primeFactors.card + 1 := by
      rw [Finset.card_union_of_disjoint, Finset.card_singleton]
      rw [Finset.disjoint_singleton_right]; exact hrnot
    calc 78 ≤ (M / r).primeFactors.card + 1 := by omega
      _ = ((M / r).primeFactors ∪ {r}).card := hcard2.symm
      _ ≤ M.primeFactors.card := Finset.card_le_card hsub'
  have hMlarge : 3 ^ 78 ≤ M := by
    have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
    have hall : ∀ p ∈ M.primeFactors, 3 ≤ p := by
      intro p hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2eq
        have hpd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
        rw [h2eq] at hpd
        have hz : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpd
        have ho : M % 2 = 1 := Nat.odd_iff.mp hodd
        omega
      have := hpp.two_le
      omega
    have hge : (3 : ℕ) ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' (fun p hp => hall p hp)
    calc 3 ^ 78 ≤ 3 ^ M.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ∏ p ∈ M.primeFactors, p := hge
      _ = M := hprod
  have h4M : (4 : ℚ) / (M : ℚ) ≤ 4 / ((3 : ℚ) ^ 78) := by
    have hMq : ((3 : ℚ) ^ 78) ≤ (M : ℚ) := by exact_mod_cast hMlarge
    have hpos : (0 : ℚ) < (3 : ℚ) ^ 78 := by positivity
    have hinv : (1 : ℚ) / (M : ℚ) ≤ 1 / ((3 : ℚ) ^ 78) := by
      rw [one_div, one_div]; exact inv_anti₀ hpos hMq
    calc (4 : ℚ) / (M : ℚ) = 4 * (1 / (M : ℚ)) := by ring
      _ ≤ 4 * (1 / ((3 : ℚ) ^ 78)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 4 / ((3 : ℚ) ^ 78) := by ring
  have hlow := cofactor_recip_lower_sharp M r hM hsq hodd hr h
  have hLower : (5 : ℚ) / 3 - 4 / ((3 : ℚ) ^ 78)
      ≤ ∑ p ∈ (M / r).primeFactors, (p : ℚ)⁻¹ := by linarith
  have hEnv := sum_inv_odd_prime_envelope 138 (M / r).primeFactors hT h2ne hcard
  have hUpper := sum_inv_odd_prime_range_138_lt
  linarith [hEnv, hLower, hUpper]
-- simp.AI include end: cofactor_card_ge_139

theorem giuga_t_one_cofactor_weight_constraints (M P : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hP : P ∈ M.primeFactors) (hM20 : 20 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hsum : (∑ q ∈ (M / P).primeFactors, (M / P) / q) = 2 * (M / P) - 1) :
    (M / P).primeFactors.card % 4 = 1 ∧ 141 ≤ (M / P).primeFactors.card ∧
      M.primeFactors.card % 4 = 2 ∧ 142 ≤ M.primeFactors.card := by
  obtain ⟨hm2, hoddm, hsqm, hPprime, hcard, hcong⟩ :=
    giuga_t_one_dual_system M P hM hsq hodd hP hsum
  have h4 := t_one_cofactor_card_mod_four (M / P) hsqm hoddm hm2 hsum
  have h139 := cofactor_card_ge_139 M P hM hsq hodd hP hderiv hM20
  refine ⟨h4, ?_, ?_, ?_⟩
  · omega
  · rw [hcard]
    omega
  · omega
