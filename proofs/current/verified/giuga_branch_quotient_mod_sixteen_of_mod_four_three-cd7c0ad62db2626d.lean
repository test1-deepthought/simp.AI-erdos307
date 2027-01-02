import Mathlib

-- simp.AI include begin: giuga_branch_quotient_mod_sixteen sha256=9442a6c5a8dbbf7faac37ffa00b075d7db5eb628be8de476e496d0e7e3d787cf
-- simp.AI include begin: giuga_product_dvd_of_deriv_two_mul_sub_four sha256=3944a35323146fb70df9a98e08be3788f252fedf0d00c064b614df501ac75474
-- goal theorem follows the dependency include

-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors
theorem dvd_div_add_four_of_deriv_eq_two_mul_sub_four (M p : ℕ)
    (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (hM2 : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : p ∣ M / p + 4 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpp.two_le
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have h4 : 4 ≤ 2 * M := by omega
  have h1 : (2 * M - 4) % p = (M / p) % p := by
    rw [← h]
    exact sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  have h2M : (2 * M) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd 2)
  have h3 : (2 * M - 4 + 4) % p = 0 := by
    rw [Nat.sub_add_cancel h4]; exact h2M
  have step : (M / p + 4) % p = ((2 * M - 4) + 4) % p := by
    rw [Nat.add_mod (M / p) 4 p, Nat.add_mod (2 * M - 4) 4 p, h1]
  have hfin : (M / p + 4) % p = 0 := step.trans h3
  exact Nat.dvd_of_mod_eq_zero hfin
-- simp.AI include end: dvd_div_add_four_of_deriv_eq_two_mul_sub_four

theorem giuga_product_dvd_of_deriv_two_mul_sub_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (h : ∑ q ∈ M.primeFactors, M / q = 2 * M - 4) :
    M ∣ ∏ p ∈ M.primeFactors, (M / p + 4) := by
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
  have h1 : ∏ p ∈ M.primeFactors, p ∣ ∏ p ∈ M.primeFactors, (M / p + 4) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h)
  rwa [hprod] at h1
-- simp.AI include end: giuga_product_dvd_of_deriv_two_mul_sub_four

-- simp.AI include begin: giuga_branch_mod_sixteen_unconditional sha256=096d355d5a8eb032709fdd6ac7084ad560575093bbd661d02001eaf28a5aa9cf
def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h
-- simp.AI include end: odd_sum_div_odd_iff_card
theorem even_card_of_odd_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : Even M.primeFactors.card := by
  have hD : ¬ Odd (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    rintro ⟨k, hk⟩
    omega
  have hiff : Odd (∑ q ∈ M.primeFactors, M / q) ↔ Odd M.primeFactors.card :=
    odd_sum_div_odd_iff_card M hodd
  have hnot : ¬ Odd M.primeFactors.card := fun hc => hD (hiff.mpr hc)
  exact Nat.not_odd_iff_even.mp hnot
-- simp.AI include end: even_card_of_odd_deriv_two_mul_sub_four

-- simp.AI include begin: even_card_ge_two_of_card_even sha256=98c103206d4e1fe8f68c98cd2d2da2113620e12986780a2987336132bc6275b0
theorem even_card_ge_two_of_card_even (N : ℕ) (hN : 2 ≤ N) (hcard : Even N.primeFactors.card) : 2 ≤ N.primeFactors.card := by
  have hpos : 0 < N.primeFactors.card := by
    apply Finset.card_pos.mpr
    exact Nat.exists_prime_and_dvd (by omega : N ≠ 1) |> fun ⟨p, hp, hpd⟩ => ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  rcases hcard with ⟨k, hk⟩
  omega
-- simp.AI include end: even_card_ge_two_of_card_even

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

-- simp.AI include begin: giuga_branch_product_mod_sixteen sha256=ddb75bc123b84e1a47f429f8663d12a07e91b2ca6b5cd9c190d08cddb96ce584
private lemma zmod16_prod_add_four (s : Finset ℕ) (a : ℕ → ZMod 16) :
    (∏ i ∈ s, (a i + 4)) =
      (∏ i ∈ s, a i) + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      rw [ih]
      rw [Finset.erase_insert hx]
      have hsum : ∑ i ∈ s, ∏ j ∈ (insert x s).erase i, a j
          = a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hxi : x ≠ i := by
          intro h
          exact hx (h ▸ hi)
        rw [Finset.erase_insert_of_ne hxi]
        rw [Finset.prod_insert (by simp [Finset.mem_erase, hx])]
      rw [hsum, Finset.prod_insert hx]
      have hexpand : (a x + 4) * (∏ i ∈ s, a i + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
          = a x * ∏ i ∈ s, a i
              + 4 * (∏ i ∈ s, a i + a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
              + 16 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        ring
      rw [hexpand]
      have h16s : (16 : ZMod 16) * (∑ i ∈ s, ∏ j ∈ s.erase i, a j) = 0 := by
        have h16 : (16 : ZMod 16) = 0 := by decide
        rw [h16]
        simp
      rw [h16s, add_zero]

-- simp.AI include begin: prod_cofactor_eq_pow sha256=e204763dd8f639f0f25bee8691efd0830a42dd8838959a4fc3a316896616b1b9
theorem prod_cofactor_eq_pow (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) :
    (∏ p ∈ M.primeFactors, M / p) = M ^ (M.primeFactors.card - 1) := by
  classical
  have hM0 : M ≠ 0 := by omega
  have hprod : (∏ p ∈ M.primeFactors, p) = M := by
    calc (∏ p ∈ M.primeFactors, p) = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          exact Finset.prod_congr rfl (fun p hp => by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one])
      _ = M := (Nat.prod_primeFactors_pow_factorization hM0).symm
  have hcast : ((∏ p ∈ M.primeFactors, M / p : ℕ) : ℚ) =
      ((M ^ (M.primeFactors.card - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    have hterm : ∀ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := by
      intro p hp
      exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) (by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity)
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    rw [Finset.prod_const, ← Nat.cast_prod, hprod, Nat.cast_pow]
    have hk : 1 ≤ M.primeFactors.card := by
      by_contra hcon
      push_neg at hcon
      have hzero : M.primeFactors.card = 0 := by omega
      have hempty : M.primeFactors = ∅ := Finset.card_eq_zero.mp hzero
      rw [hempty] at hprod
      simp at hprod
      omega
    have heqpow : (M : ℚ) ^ M.primeFactors.card =
        (M : ℚ) ^ (M.primeFactors.card - 1) * (M : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hne : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
    rw [heqpow, mul_div_cancel_right₀ _ hne]
  exact_mod_cast hcast
-- simp.AI include end: prod_cofactor_eq_pow

private lemma zmod16_odd_sq_form (n : ℕ) (h : Odd n) :
    ∃ t : ZMod 16, (n : ZMod 16) ^ 2 = 1 + 8 * t := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have hj2 : k * (k + 1) = 2 * j := by omega
  refine ⟨(j : ZMod 16), ?_⟩
  have hsqnat : (2 * k + 1) ^ 2 = 1 + 8 * j := by
    calc (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * j) + 1 := by rw [hj2]
      _ = 1 + 8 * j := by ring
  calc (((2 * k + 1 : ℕ) : ZMod 16)) ^ 2 = (((2 * k + 1) ^ 2 : ℕ) : ZMod 16) := by
        push_cast
        ring
    _ = ((1 + 8 * j : ℕ) : ZMod 16) := by rw [hsqnat]
    _ = 1 + 8 * (j : ZMod 16) := by push_cast; ring

private lemma zmod16_four_mul_one_add_eight_pow (t : ZMod 16) (n : ℕ) :
    (4 : ZMod 16) * (1 + 8 * t) ^ n = 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc (4 : ZMod 16) * (1 + 8 * t) ^ (n + 1)
          = ((4 : ZMod 16) * (1 + 8 * t) ^ n) * (1 + 8 * t) := by rw [pow_succ]; ring
        _ = (4 : ZMod 16) * (1 + 8 * t) := by rw [ih]
        _ = 4 := by
              calc (4 : ZMod 16) * (1 + 8 * t)
                  = 4 + (32 : ZMod 16) * t := by push_cast; ring
                _ = 4 := by
                      rw [show (32 : ZMod 16) = 0 from by decide]
                      ring

theorem giuga_branch_product_mod_sixteen (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hcard2 : 2 ≤ M.primeFactors.card) (hcardEven : Even M.primeFactors.card)
    (hsum8 : (∑ q ∈ M.primeFactors, q) % 8 = 6) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) % 16 =
      (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
  classical
  set S := M.primeFactors with hSdef
  set P := ∏ p ∈ S, (M / p + 4) with hPdef
  set σ := ∑ q ∈ S, q with hσdef
  have hcard2S : 2 ≤ S.card := by simpa [hSdef] using hcard2
  have hcardEvenS : Even S.card := by simpa [hSdef] using hcardEven
  have hprod : (∏ p ∈ S, M / p) = M ^ (S.card - 1) := by
    rw [hSdef]
    exact prod_cofactor_eq_pow M hsq hM
  have hprod_erase : ∀ p ∈ S, (∏ q ∈ S.erase p, M / q) = M ^ (S.card - 2) * p := by
    intro p hp
    have hp' : p ∈ M.primeFactors := by simpa [hSdef] using hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp'
    have hMpos : 0 < M := by omega
    have hpLe : p ≤ M := Nat.le_of_dvd hMpos hpdvd
    have hpPos : 0 < p := (Nat.prime_of_mem_primeFactors hp').pos
    have hdivPos : 0 < M / p := Nat.div_pos hpLe hpPos
    have hmul : (M / p) * (∏ q ∈ S.erase p, M / q) = M ^ (S.card - 1) := by
      have h := Finset.mul_prod_erase S (fun q => M / q) hp
      rw [hprod] at h
      simpa using h
    have hdivmul : (M / p) * p = M := by
      have h := Nat.mul_div_cancel' hpdvd
      rw [mul_comm] at h
      exact h
    have hmul2 : (M / p) * (M ^ (S.card - 2) * p) = M ^ (S.card - 1) := by
      have hexp : S.card - 2 + 1 = S.card - 1 := by omega
      calc (M / p) * (M ^ (S.card - 2) * p)
          = M ^ (S.card - 2) * ((M / p) * p) := by ring
        _ = M ^ (S.card - 2) * M := by rw [hdivmul]
        _ = M ^ (S.card - 2 + 1) := by rw [pow_succ]
        _ = M ^ (S.card - 1) := by rw [hexp]
    exact Nat.eq_of_mul_eq_mul_left hdivPos (hmul.trans hmul2.symm)
  have hT : (∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16))
      = (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
    calc ∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16)
        = ∑ p ∈ S, ((∏ q ∈ S.erase p, M / q : ℕ) : ZMod 16) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact (Nat.cast_prod (fun q => M / q) (S.erase p)).symm
      _ = ∑ p ∈ S, ((M ^ (S.card - 2) * p : ℕ) : ZMod 16) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [hprod_erase p hp]
      _ = (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
            rw [hσdef]
            calc ∑ p ∈ S, ((M ^ (S.card - 2) * p : ℕ) : ZMod 16)
                = ∑ p ∈ S, ((M : ZMod 16) ^ (S.card - 2) * (p : ZMod 16)) := by
                    apply Finset.sum_congr rfl
                    intro p hp
                    push_cast
                    ring
              _ = (M : ZMod 16) ^ (S.card - 2) * (∑ p ∈ S, (p : ZMod 16)) := by
                    rw [Finset.mul_sum]
              _ = (M : ZMod 16) ^ (S.card - 2) * (↑(∑ p ∈ S, p) : ZMod 16) := by
                    congr 1
                    exact (Nat.cast_sum S (fun p => p)).symm
  have hPcast : (P : ZMod 16) =
      (M : ZMod 16) ^ (S.card - 1) + 4 * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
    have h1 : (P : ZMod 16) = ∏ p ∈ S, (((M / p : ℕ) : ZMod 16) + 4) := by
      rw [hPdef, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      push_cast
      ring
    calc (P : ZMod 16)
        = ∏ p ∈ S, (((M / p : ℕ) : ZMod 16) + 4) := h1
      _ = (∏ p ∈ S, ((M / p : ℕ) : ZMod 16)) +
            4 * ∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16) := by
            exact zmod16_prod_add_four S (fun p => ((M / p : ℕ) : ZMod 16))
      _ = ((∏ p ∈ S, M / p : ℕ) : ZMod 16) +
            4 * ((M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16)) := by
            rw [show (∏ p ∈ S, ((M / p : ℕ) : ZMod 16)) =
                ((∏ p ∈ S, M / p : ℕ) : ZMod 16) from
              (Nat.cast_prod (fun p => M / p) S).symm]
            rw [hT]
      _ = (M : ZMod 16) ^ (S.card - 1) +
            4 * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
            rw [show ((∏ p ∈ S, M / p : ℕ) : ZMod 16) =
                ((M ^ (S.card - 1) : ℕ) : ZMod 16) from by rw [hprod]]
            rw [Nat.cast_pow]
            ring
  obtain ⟨t, ht⟩ := zmod16_odd_sq_form M hodd
  obtain ⟨r, hr⟩ := hcardEvenS
  have hpow : (M : ZMod 16) ^ (S.card - 2) = ((M : ZMod 16) ^ 2) ^ (r - 1) := by
    rw [← pow_mul]
    congr 1
    omega
  have hMpow4 : (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) = 4 := by
    rw [hpow, ht]
    exact zmod16_four_mul_one_add_eight_pow t (r - 1)
  have hsumS : σ % 8 = 6 := by
    rw [hσdef, hSdef]
    exact hsum8
  have hσeq : σ = 8 * (σ / 8) + 6 := by
    have hdm := Nat.div_add_mod σ 8
    rw [hsumS] at hdm
    exact hdm.symm
  have hσ4 : (4 : ZMod 16) * (σ : ZMod 16) = 8 := by
    have hσeqZ : (σ : ZMod 16) =
        (8 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 6 := by
      have h1 : (σ : ZMod 16) = ((8 * (σ / 8) + 6 : ℕ) : ZMod 16) :=
        congrArg (fun x : ℕ => (x : ZMod 16)) hσeq
      refine h1.trans ?_
      push_cast
      ring
    calc (4 : ZMod 16) * (σ : ZMod 16)
        = (4 : ZMod 16) * ((8 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 6) := by
            rw [hσeqZ]
      _ = (32 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 24 := by ring
      _ = 0 * ((σ / 8 : ℕ) : ZMod 16) + 8 := by
            rw [show (32 : ZMod 16) = 0 from by decide,
                show (24 : ZMod 16) = 8 from by decide]
      _ = 8 := by ring
  have hterm : (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) = 8 := by
    calc (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16)
        = ((4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2)) * (σ : ZMod 16) := by ring
      _ = (4 : ZMod 16) * (σ : ZMod 16) := by rw [hMpow4]
      _ = 8 := hσ4
  have hPcast2 : (P : ZMod 16) =
      ((M ^ (M.primeFactors.card - 1) + 8 : ℕ) : ZMod 16) := by
    have hMexp : (M : ZMod 16) ^ (S.card - 1) =
        ((M ^ (M.primeFactors.card - 1) : ℕ) : ZMod 16) := by
      rw [Nat.cast_pow]
    calc (P : ZMod 16)
        = (M : ZMod 16) ^ (S.card - 1) + 8 := by rw [hPcast, hterm]
      _ = ((M ^ (M.primeFactors.card - 1) : ℕ) : ZMod 16) + 8 := by rw [hMexp]
      _ = ((M ^ (M.primeFactors.card - 1) + 8 : ℕ) : ZMod 16) := by
            simpa using (Nat.cast_add (M ^ (M.primeFactors.card - 1)) 8).symm
  have hPmod : P % 16 = (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
    have h := (ZMod.natCast_eq_natCast_iff' P
      (M ^ (M.primeFactors.card - 1) + 8) 16).mp hPcast2
    simpa using h
  simpa [hPdef, hSdef] using hPmod
-- simp.AI include end: giuga_branch_product_mod_sixteen


set_option autoImplicit false in
theorem giuga_branch_mod_sixteen_unconditional (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) % 16 =
      (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
  have localFact0 := @even_card_of_odd_deriv_two_mul_sub_four
  have localFact1 := @even_card_ge_two_of_card_even
  have localFact2 := @giuga_sum_primes_mod_eight
  have localFact3 := @giuga_branch_product_mod_sixteen
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
-- simp.AI include end: giuga_branch_mod_sixteen_unconditional

theorem giuga_branch_quotient_mod_sixteen (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hcard : 2 ≤ M.primeFactors.card) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) % 16 = (M ^ (M.primeFactors.card - 2) + 8) % 16 := by
  let r := M.primeFactors.card
  let P := ∏ p ∈ M.primeFactors, (M / p + 4)
  let Q := P / M
  have hP : P = M * Q := by
    dsimp [Q]
    exact (Nat.mul_div_cancel_left' (giuga_product_dvd_of_deriv_two_mul_sub_four M hsq hM h)).symm
  have hprod : P % 16 = (M ^ (r - 1) + 8) % 16 := by
    simpa [P, r] using giuga_branch_mod_sixteen_unconditional M hM hodd hsq h
  have hpow : M ^ (r - 1) = M * M ^ (r - 2) := by
    have hsub : r - 1 = (r - 2) + 1 := by omega
    rw [hsub, pow_succ, mul_comm]
  have hmod : M * Q ≡ M * M ^ (r - 2) + 8 [MOD 16] := by
    show (M * Q) % 16 = (M * M ^ (r - 2) + 8) % 16
    rw [← hP, ← hpow]
    exact hprod
  have hcopM16 : Nat.Coprime M 16 := by
    have h2 : Nat.Coprime M 2 := hodd.coprime_two_right
    simpa using Nat.Coprime.pow_right 4 h2
  obtain ⟨u, hu_lt, hu_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopM16 (by norm_num : 1 < 16)
  have hum : u * M ≡ 1 [MOD 16] := by
    show (u * M) % 16 = 1 % 16
    rw [mul_comm, hu_mod]
  have hMu16 : M * u ≡ 1 [MOD 16] := by
    show (M * u) % 16 = 1 % 16
    rw [hu_mod]
  have hMu2 : M * u ≡ 1 [MOD 2] := Nat.ModEq.of_dvd (by norm_num : 2 ∣ 16) hMu16
  have hM2 : M ≡ 1 [MOD 2] := by
    obtain ⟨t, ht⟩ := hodd
    show M % 2 = 1 % 2
    omega
  have hu2 : u ≡ 1 [MOD 2] := by
    have h := Nat.ModEq.mul_right u hM2
    have h' : u ≡ M * u [MOD 2] := by
      simpa using h.symm
    exact h'.trans hMu2
  have hu_mod2 : u % 2 = 1 := by
    have h := hu2
    change u % 2 = 1 % 2 at h
    simpa using h
  have huodd : ∃ t, u = 2 * t + 1 := by
    refine ⟨u / 2, ?_⟩
    have hd := Nat.div_add_mod u 2
    omega
  have h8u : 8 * u ≡ 8 [MOD 16] := by
    obtain ⟨t, ht⟩ := huodd
    show (8 * u) % 16 = 8 % 16
    rw [ht]
    omega
  have h8u' : u * 8 ≡ 8 [MOD 16] := by
    simpa [mul_comm] using h8u
  have hleft_eq : u * (M * Q) ≡ Q [MOD 16] := by
    have h := Nat.ModEq.mul_right Q hum
    simpa [mul_assoc] using h
  have hright : u * (M * M ^ (r - 2) + 8) ≡ M ^ (r - 2) + 8 [MOD 16] := by
    have hA : u * (M * M ^ (r - 2)) ≡ M ^ (r - 2) [MOD 16] := by
      have h := Nat.ModEq.mul_right (M ^ (r - 2)) hum
      simpa [mul_assoc] using h
    have h := hA.add h8u'
    simpa [mul_add] using h
  have hQ : Q ≡ M ^ (r - 2) + 8 [MOD 16] := by
    have hmul := Nat.ModEq.mul_left u hmod
    exact (hleft_eq.symm).trans (hmul.trans hright)
  simpa [Q, r, Nat.ModEq] using hQ
-- simp.AI include end: giuga_branch_quotient_mod_sixteen

-- simp.AI include begin: giuga_branch_class_parity_dichotomy sha256=06530d0bf519c06301cf0430ce7517eea1408d035ab0db00e588ad6f03e93d54
-- simp.AI include begin: giuga_sum_primes_mod_eight sha256=f09ccc2cb8e76de059412478df5dc037afa3350fdcf0e6190239ee4ebbf8e075
-- Giuga branch prime sum modulo 8

-- simp.AI include begin: odd_deriv_mod8 sha256=fa3d6fcf73b758903eb5c54b6ef5ce76eba12d32ea319bfd6ac5e147e1eefd06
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

theorem giuga_branch_quotient_mod_sixteen_of_mod_four_three (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hcard : 2 ≤ M.primeFactors.card) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hM4 : M % 4 = 3) : (M % 8 = 3 → ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) % 16 = 1) ∧ (M % 8 = 7 → ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) % 16 = 9) := by
  let r := M.primeFactors.card
  have hpar : r % 4 = 0 ∨ r % 4 = 2 := by
    have h0 := giuga_branch_class_parity_dichotomy M hM hodd hsq h
    rcases h0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · left
      simpa [r] using h1
    · right
      simpa [r] using h2
  have hpinned := giuga_branch_mod_four_pinned M hM hodd hsq h
  have hr0 : r % 4 = 0 := by
    rcases hpar with h0 | h2
    · exact h0
    · have h1 : M % 4 = 1 := hpinned.2 (by simpa [r] using h2)
      rw [hM4] at h1
      norm_num at h1
  have hodd4 : M ^ 4 % 16 = 1 := by
    obtain ⟨t, ht⟩ := Nat.eight_dvd_sq_sub_one_of_odd hodd
    have hM2ge : 1 ≤ M ^ 2 := by
      have hMpos : 0 < M := by omega
      exact Nat.succ_le_of_lt (pow_pos hMpos 2)
    have hM2 : M ^ 2 = 8 * t + 1 := by
      have hsub := Nat.sub_add_cancel hM2ge
      rw [ht] at hsub
      exact hsub.symm
    have h4eq : M ^ 4 = 16 * (4 * t ^ 2 + t) + 1 := by
      rw [show M ^ 4 = (M ^ 2) ^ 2 by ring]
      rw [hM2]
      ring
    rw [h4eq]
    omega
  let t := (r - 2) / 4
  have hrge : 2 ≤ r := by simpa [r] using hcard
  have hdiv : r - 2 = 4 * t + 2 := by
    have hd := Nat.div_add_mod (r - 2) 4
    have hm : (r - 2) % 4 = 2 := by omega
    omega
  have hpow4 : M ^ 4 ≡ 1 [MOD 16] := by
    show M ^ 4 % 16 = 1 % 16
    rw [hodd4]
  have hpowM2 : M ^ (r - 2) ≡ M ^ 2 [MOD 16] := by
    rw [hdiv, pow_add, pow_mul]
    have hpowt : (M ^ 4) ^ t ≡ 1 [MOD 16] := by
      simpa using Nat.ModEq.pow t hpow4
    have hmul := Nat.ModEq.mul_right (M ^ 2) hpowt
    simpa using hmul
  have hsq3 : M % 8 = 3 → M ^ 2 % 16 = 9 := by
    intro h8
    let x := M / 8
    have hdecomp : M = 8 * x + 3 := by
      have hd := Nat.div_add_mod M 8
      rw [h8] at hd
      dsimp [x]
      omega
    have hsqeq : M ^ 2 = 16 * (4 * x ^ 2 + 3 * x) + 9 := by
      rw [hdecomp]
      ring
    rw [hsqeq]
    omega
  have hsq7 : M % 8 = 7 → M ^ 2 % 16 = 1 := by
    intro h8
    let x := M / 8
    have hdecomp : M = 8 * x + 7 := by
      have hd := Nat.div_add_mod M 8
      rw [h8] at hd
      dsimp [x]
      omega
    have hsqeq : M ^ 2 = 16 * (4 * x ^ 2 + 7 * x + 3) + 1 := by
      rw [hdecomp]
      ring
    rw [hsqeq]
    omega
  have hquot := giuga_branch_quotient_mod_sixteen M hM hodd hsq hcard h
  constructor
  · intro h8
    have hs := hsq3 h8
    have hpowmod : M ^ (r - 2) % 16 = 9 := by
      have hc := hpowM2
      change M ^ (r - 2) % 16 = M ^ 2 % 16 at hc
      rw [hs] at hc
      exact hc
    have hsum : (M ^ (r - 2) + 8) % 16 = 1 := by
      calc
        (M ^ (r - 2) + 8) % 16
            = (M ^ (r - 2) % 16 + 8 % 16) % 16 := Nat.add_mod _ _ _
        _ = (9 + 8 % 16) % 16 := by rw [hpowmod]
        _ = 1 := by norm_num
    calc
      ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) % 16
          = (M ^ (M.primeFactors.card - 2) + 8) % 16 := hquot
      _ = 1 := by simpa [r] using hsum
  · intro h8
    have hs := hsq7 h8
    have hpowmod : M ^ (r - 2) % 16 = 1 := by
      have hc := hpowM2
      change M ^ (r - 2) % 16 = M ^ 2 % 16 at hc
      rw [hs] at hc
      exact hc
    have hsum : (M ^ (r - 2) + 8) % 16 = 9 := by
      calc
        (M ^ (r - 2) + 8) % 16
            = (M ^ (r - 2) % 16 + 8 % 16) % 16 := Nat.add_mod _ _ _
        _ = (1 + 8 % 16) % 16 := by rw [hpowmod]
        _ = 9 := by norm_num
    calc
      ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) % 16
          = (M ^ (M.primeFactors.card - 2) + 8) % 16 := hquot
      _ = 9 := by simpa [r] using hsum
