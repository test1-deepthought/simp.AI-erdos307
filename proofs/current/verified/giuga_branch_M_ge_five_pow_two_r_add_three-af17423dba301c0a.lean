-- combines the verified distinct-prime gap bound with the cofactor growth bound

-- simp.AI include begin: giuga_branch_card_ge_two_r_plus_four sha256=0c52742bc971a5ebddc083d0e5b4e141da68e8da2f195ef1e2a5851a151b058a
-- simp.AI include begin: giuga_least_prime_le_half_card sha256=3dadbd6653423995ce4d88f1acdd8c34b490df55126c20701af89805d5c0c913
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')

theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem giuga_second_prime_pow_le (M r p : ℕ) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    p ^ (M.primeFactors.card - 1) ≤ M / r := by
  have hs : ∀ q ∈ M.primeFactors.erase r, p ≤ q := by
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact hsecond q hmem hne
  have hpow : p ^ (M.primeFactors.erase r).card ≤ ∏ q ∈ M.primeFactors.erase r, q :=
    pow_card_le_prod_aux (M.primeFactors.erase r) p hs
  have hcard : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  rw [hcard] at hpow
  have hprod : r * ∏ q ∈ M.primeFactors.erase r, q = M := by
    have h := Finset.mul_prod_erase M.primeFactors (fun q => q) hr
    exact h.trans (prod_primeFactors_squarefree M hsq).symm
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hdivmul : M / r * r = M := Nat.div_mul_cancel hrM
  have hprodcomm : (∏ q ∈ M.primeFactors.erase r, q) * r = M := by
    rw [mul_comm, hprod]
  have hdiv : M / r = ∏ q ∈ M.primeFactors.erase r, q :=
    Nat.eq_of_mul_eq_mul_right hrpos (by rw [hdivmul, hprodcomm])
  rw [hdiv]
  exact hpow

theorem giuga_branch_cofactor_ge_five_pow (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hne : p ≠ r)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    5 ^ (M.primeFactors.card - 1) ≤ M / r := by
  have h1 := giuga_second_prime_pow_le M r p hsq hr hp hsecond
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrne2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hrle : r ≤ p := hleast p hp
  have hlt : r < p := lt_of_le_of_ne hrle (Ne.symm hne)
  have hpne4 : p ≠ 4 := by
    intro h4
    rw [h4] at hpr
    norm_num at hpr
  have hp5 : 5 ≤ p := by have := hpr.two_le; omega
  have h5 : 5 ^ (M.primeFactors.card - 1) ≤ p ^ (M.primeFactors.card - 1) :=
    Nat.pow_le_pow_left hp5 _
  exact le_trans h5 h1

theorem deriv_least_prime_le_half_card_core (M r k : ℕ) (hM : 2 ≤ M)
    (hr : r ∈ M.primeFactors)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hcard : M.primeFactors.card = k) (hk2 : 2 ≤ k)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hMr : 4 * r < M) :
    2 * r ≤ k := by
  have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hrM : r * (M / r) = M := by rw [mul_comm]; exact Nat.div_mul_cancel hrdvd
  have hterm : ∀ p ∈ M.primeFactors.erase r, r * (M / p) ≤ M - 1 := by
    intro p hp
    obtain ⟨hpr, hpS⟩ := Finset.mem_erase.mp hp
    have hple : r ≤ p := hleast p hpS
    have hlt : r < p := lt_of_le_of_ne hple (Ne.symm hpr)
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpS
    have hpM : p * (M / p) = M := by rw [mul_comm]; exact Nat.div_mul_cancel hpdvd
    have hpge1 : 1 ≤ M / p := by
      rcases Nat.eq_zero_or_pos (M / p) with h0 | h0
      · rw [h0, mul_zero] at hpM; omega
      · exact h0
    have hstep : r * (M / p) < p * (M / p) := Nat.mul_lt_mul_of_pos_right hlt hpge1
    rw [hpM] at hstep
    omega
  have herase_card : (M.primeFactors.erase r).card = k - 1 := by
    rw [Finset.card_erase_of_mem hr, hcard]
  have hsum_bound : ∑ p ∈ M.primeFactors.erase r, r * (M / p) ≤ (k - 1) * (M - 1) := by
    calc ∑ p ∈ M.primeFactors.erase r, r * (M / p)
        ≤ ∑ p ∈ M.primeFactors.erase r, (M - 1) := Finset.sum_le_sum hterm
      _ = (k - 1) * (M - 1) := by
            rw [Finset.sum_const, smul_eq_mul, herase_card]
  have hid : r * (2 * M - 4) = M + ∑ p ∈ M.primeFactors.erase r, (r * (M / p)) := by
    rw [← hderiv, Finset.mul_sum]
    have hsplit : (∑ p ∈ M.primeFactors, r * (M / p))
        = r * (M / r) + ∑ p ∈ M.primeFactors.erase r, r * (M / p) := by
      conv_lhs => rw [← Finset.insert_erase hr]
      rw [Finset.sum_insert (by simp)]
    rw [hsplit, hrM]
  have hle : r * (2 * M - 4) ≤ M + (k - 1) * (M - 1) := by
    rw [hid]; exact Nat.add_le_add_left hsum_bound M
  have hmul_lt : (k - 1) * (M - 1) < (k - 1) * M := by
    rw [mul_comm (k - 1) (M - 1), mul_comm (k - 1) M]
    exact Nat.mul_lt_mul_of_pos_right (by omega : M - 1 < M) (by omega : 0 < k - 1)
  have hsum : M + (k - 1) * M = k * M := by
    have h1 : 1 + (k - 1) = k := by omega
    calc M + (k - 1) * M = 1 * M + (k - 1) * M := by rw [one_mul]
      _ = (1 + (k - 1)) * M := by rw [add_mul]
      _ = k * M := by rw [h1]
  have hlt2 : M + (k - 1) * (M - 1) < k * M := by
    rw [← hsum]; exact Nat.add_lt_add_left hmul_lt M
  have hlt : r * (2 * M - 4) < k * M := lt_of_le_of_lt hle hlt2
  by_contra hcon
  have hkr : k < 2 * r := by omega
  have hnat : (k + 1) * M ≤ 2 * r * M :=
    Nat.mul_le_mul_right M (by omega : k + 1 ≤ 2 * r)
  have h2M : ((2 * M - 4 : ℕ) : ℤ) = 2 * (M : ℤ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * M)]; push_cast; ring
  have hz1 : (((r * (2 * M - 4) : ℕ)) : ℤ) < ((k * M : ℕ) : ℤ) := by exact_mod_cast hlt
  have hz2 : (((k + 1) * M : ℕ) : ℤ) ≤ ((2 * r * M : ℕ) : ℤ) := by exact_mod_cast hnat
  have hz3 : (((4 * r : ℕ)) : ℤ) < ((M : ℕ) : ℤ) := by exact_mod_cast hMr
  push_cast at hz1 hz2 hz3
  rw [h2M] at hz1
  nlinarith [hz1, hz2, hz3]

theorem giuga_least_prime_le_half_card (M r : ℕ) (hM : 2 ≤ M) (hM12 : 12 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hk : 2 ≤ M.primeFactors.card) :
    2 * r ≤ M.primeFactors.card := by
  have hne : (M.primeFactors.erase r).Nonempty := by
    have hcardpos : 0 < (M.primeFactors.erase r).card := by
      rw [Finset.card_erase_of_mem hr]; omega
    exact Finset.card_pos.mp hcardpos
  obtain ⟨p, hp_mem, hmin⟩ := Finset.exists_min_image (M.primeFactors.erase r) (fun x => x) hne
  have hnepr : p ≠ r := (Finset.mem_erase.mp hp_mem).1
  have hpS : p ∈ M.primeFactors := (Finset.mem_erase.mp hp_mem).2
  have hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q := by
    intro q hq hqne
    exact hmin q (Finset.mem_erase.mpr ⟨hqne, hq⟩)
  have g := giuga_branch_cofactor_ge_five_pow M r p hM12 hodd hsq hderiv hr hpS hnepr hleast hsecond
  have hk1' : 1 ≤ M.primeFactors.card - 1 := by omega
  have h5le : 5 ≤ M / r := by
    have hpow : (5 : ℕ) ^ 1 ≤ 5 ^ (M.primeFactors.card - 1) :=
      Nat.pow_le_pow_right (by norm_num) hk1'
    rw [pow_one] at hpow
    exact le_trans hpow g
  have hrM : r * (M / r) = M := by
    rw [mul_comm]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hr)
  have h5r : 5 * r ≤ M := by
    rw [mul_comm (5) r, ← hrM]
    exact Nat.mul_le_mul_left r h5le
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hMr4 : 4 * r < M := by
    have : 4 * r < 5 * r := by omega
    omega
  exact deriv_least_prime_le_half_card_core M r (M.primeFactors.card) hM hr hleast rfl hk hderiv hMr4
-- simp.AI include end: giuga_least_prime_le_half_card

theorem giuga_branch_card_ge_two_r_plus_four (M r : ℕ) (hM : 2 ≤ M) (hM12 : 12 ≤ M)
    (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hk : 2 ≤ M.primeFactors.card) :
    2 * r + 4 ≤ M.primeFactors.card := by
  have h2r := giuga_least_prime_le_half_card M r hM hM12 hodd hsq hderiv hr hleast hk
  by_contra hcon
  have hkle : M.primeFactors.card ≤ 2 * r + 3 := by omega
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrne2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hrodd : Odd r := by
    rcases hrprime.eq_two_or_odd with h2 | h1
    · exact absurd h2 hrne2
    · exact Nat.odd_iff.mpr h1
  have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hrM : r * (M / r) = M := by rw [mul_comm]; exact Nat.div_mul_cancel hrdvd
  have hterm : ∀ p ∈ M.primeFactors.erase r, (r + 2) * (r * (M / p)) ≤ r * M := by
    intro p hp
    obtain ⟨hpr, hpS⟩ := Finset.mem_erase.mp hp
    have hple : r ≤ p := hleast p hpS
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpS
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpS
    have hpne2 : p ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ M := by rw [← h2]; exact hpdvd
      have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
      have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have hpodd : Odd p := by
      rcases hpprime.eq_two_or_odd with h2 | h1
      · exact absurd h2 hpne2
      · exact Nat.odd_iff.mpr h1
    have hlt : r < p := lt_of_le_of_ne hple (Ne.symm hpr)
    have hge : r + 2 ≤ p := by
      obtain ⟨a, ha⟩ := hrodd
      obtain ⟨b, hb⟩ := hpodd
      omega
    have hpM : p * (M / p) = M := by rw [mul_comm]; exact Nat.div_mul_cancel hpdvd
    have hle1 : (r + 2) * (M / p) ≤ p * (M / p) := Nat.mul_le_mul_right (M / p) hge
    rw [hpM] at hle1
    calc (r + 2) * (r * (M / p)) = r * ((r + 2) * (M / p)) := by ring
      _ ≤ r * M := Nat.mul_le_mul_left r hle1
  have hsumle : (r + 2) * ∑ p ∈ M.primeFactors.erase r, r * (M / p)
      ≤ (M.primeFactors.card - 1) * (r * M) := by
    rw [Finset.mul_sum]
    have hcarde : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
      Finset.card_erase_of_mem hr
    calc ∑ p ∈ M.primeFactors.erase r, (r + 2) * (r * (M / p))
        ≤ ∑ p ∈ M.primeFactors.erase r, r * M := Finset.sum_le_sum hterm
      _ = (M.primeFactors.card - 1) * (r * M) := by
            rw [Finset.sum_const, smul_eq_mul, hcarde]
  have hid : r * (2 * M - 4) = M + ∑ p ∈ M.primeFactors.erase r, r * (M / p) := by
    rw [← hderiv, Finset.mul_sum]
    have hsplit : (∑ p ∈ M.primeFactors, r * (M / p))
        = r * (M / r) + ∑ p ∈ M.primeFactors.erase r, r * (M / p) := by
      conv_lhs => rw [← Finset.insert_erase hr]
      rw [Finset.sum_insert (by simp)]
    rw [hsplit, hrM]
  have hmain : (r + 2) * (r * (2 * M - 4)) ≤ M * (r + 2 + (M.primeFactors.card - 1) * r) := by
    rw [hid, mul_add]
    have h1 : (r + 2) * M + (r + 2) * ∑ p ∈ M.primeFactors.erase r, r * (M / p)
        ≤ (r + 2) * M + (M.primeFactors.card - 1) * (r * M) :=
      Nat.add_le_add_left hsumle ((r + 2) * M)
    have h2 : (M.primeFactors.card - 1) * (r * M) = M * ((M.primeFactors.card - 1) * r) := by ring
    have h3 : (r + 2) * M + M * ((M.primeFactors.card - 1) * r)
        = M * (r + 2 + (M.primeFactors.card - 1) * r) := by ring
    calc (r + 2) * M + (r + 2) * ∑ p ∈ M.primeFactors.erase r, r * (M / p)
        ≤ (r + 2) * M + (M.primeFactors.card - 1) * (r * M) := h1
      _ = (r + 2) * M + M * ((M.primeFactors.card - 1) * r) := by rw [h2]
      _ = M * (r + 2 + (M.primeFactors.card - 1) * r) := h3
  have hD : (M.primeFactors.card - 1) * r ≤ (2 * r + 2) * r := by
    apply Nat.mul_le_mul_right
    omega
  have hmain' : (r + 2) * (r * (2 * M - 4)) ≤ M * (r + 2 + (2 * r + 2) * r) :=
    le_trans hmain (Nat.mul_le_mul_left M (Nat.add_le_add_left hD (r + 2)))
  have hr2le : 2 ≤ r := by omega
  have hkeyZ : (M : ℤ) * ((r : ℤ) - 2) ≤ 4 * (r : ℤ) * ((r : ℤ) + 2) := by
    have hcastL : (((r + 2) * (r * (2 * M - 4)) : ℕ) : ℤ)
        = ((r : ℤ) + 2) * ((r : ℤ) * (2 * (M : ℤ) - 4)) := by
      have h4 : 4 ≤ 2 * M := by omega
      have hsub : ((2 * M - 4 : ℕ) : ℤ) = 2 * (M : ℤ) - 4 := by
        rw [Nat.cast_sub h4]; push_cast; ring
      have hstep : (((r + 2) * (r * (2 * M - 4)) : ℕ) : ℤ)
          = ((r : ℤ) + 2) * ((r : ℤ) * ((2 * M - 4 : ℕ) : ℤ)) := by
        push_cast; ring
      rw [hstep, hsub]
    have hcastR : ((M * (r + 2 + (2 * r + 2) * r) : ℕ) : ℤ)
        = (M : ℤ) * ((r : ℤ) + 2 + (2 * (r : ℤ) + 2) * (r : ℤ)) := by
      push_cast; ring
    have hle : (((r + 2) * (r * (2 * M - 4)) : ℕ) : ℤ)
        ≤ ((M * (r + 2 + (2 * r + 2) * r) : ℕ) : ℤ) := by
      exact_mod_cast hmain'
    rw [hcastL, hcastR] at hle
    nlinarith [hle]
  have hkey : M * (r - 2) ≤ 4 * r * (r + 2) := by
    have hcast3 : ((M * (r - 2) : ℕ) : ℤ) = (M : ℤ) * ((r : ℤ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub hr2le]; norm_num
    have hcast4 : ((4 * r * (r + 2) : ℕ) : ℤ) = 4 * (r : ℤ) * ((r : ℤ) + 2) := by
      push_cast; ring
    have hInt : ((M * (r - 2) : ℕ) : ℤ) ≤ ((4 * r * (r + 2) : ℕ) : ℤ) := by
      rw [hcast3, hcast4]; exact hkeyZ
    exact_mod_cast hInt
  have hpow : r ^ M.primeFactors.card ≤ M := by
    have h := pow_card_le_prod_aux M.primeFactors r hleast
    rw [← prod_primeFactors_squarefree M hsq] at h
    exact h
  have hmono : r ^ (2 * r) ≤ r ^ M.primeFactors.card :=
    pow_le_pow_right' (by omega : 1 ≤ r) h2r
  have hlower : r ^ (2 * r) ≤ M := le_trans hmono hpow
  have hcontra : (r - 2) * r ^ (2 * r) ≤ 4 * r * (r + 2) := by
    calc (r - 2) * r ^ (2 * r) ≤ (r - 2) * M := Nat.mul_le_mul_left (r - 2) hlower
      _ ≤ 4 * r * (r + 2) := by rw [mul_comm (r - 2) M]; exact hkey
  have hgrowth : 4 * r * (r + 2) < (r - 2) * r ^ (2 * r) := by
    have hpow4 : 81 ≤ r ^ 4 := by
      have h := pow_le_pow_left' (by omega : (3 : ℕ) ≤ r) 4
      norm_num at h
      exact h
    have hpow5 : 81 * r ≤ r ^ 5 := by
      have : r ^ 5 = r ^ 4 * r := by ring
      rw [this]
      exact Nat.mul_le_mul_right r hpow4
    have hlin : 4 * r + 8 < 81 * r := by omega
    have hmul6 : 4 * r * (r + 2) < r ^ 6 := by
      have h1 : r * (4 * r + 8) < r * (81 * r) :=
        Nat.mul_lt_mul_of_pos_left hlin (by omega : 0 < r)
      have h2 : r * (81 * r) ≤ r * r ^ 5 := Nat.mul_le_mul_left r hpow5
      calc 4 * r * (r + 2) = r * (4 * r + 8) := by ring
        _ < r * (81 * r) := h1
        _ ≤ r * r ^ 5 := h2
        _ = r ^ 6 := by ring
    have hpow6 : r ^ 6 ≤ r ^ (2 * r) :=
      pow_le_pow_right' (by omega : 1 ≤ r) (by omega : 6 ≤ 2 * r)
    have hpos : 1 ≤ r - 2 := by omega
    have h1 : r ^ (2 * r) ≤ (r - 2) * r ^ (2 * r) :=
      Nat.le_mul_of_pos_left _ hpos
    exact lt_of_lt_of_le hmul6 (le_trans hpow6 h1)
  omega
-- simp.AI include end: giuga_branch_card_ge_two_r_plus_four

-- simp.AI include begin: giuga_branch_cofactor_ge_five_pow sha256=0fe110b9167490ab16b153fd6ec6cbe001fd45188508887f8667f76f47afe442
-- simp.AI include begin: giuga_second_prime_pow_le sha256=95d9218258ee6ab23de447ada434c92547027b02755c0087a08febcd76c99435
-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
-- simp.AI include end: giuga_branch_cofactor_ge_five_pow
theorem giuga_branch_M_ge_five_pow_two_r_add_three (M r : ℕ)
    (hM12 : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hk : 2 ≤ M.primeFactors.card)
    (hp : ∃ p ∈ M.primeFactors, p ≠ r ∧ ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    3 * 5 ^ (2 * r + 3) ≤ M := by
  obtain ⟨p, hpS, hpr, hsecond⟩ := hp
  have hM2 : 2 ≤ M := by omega
  have hcard := giuga_branch_card_ge_two_r_plus_four M r hM2 hM12 hodd hsq hderiv hr hleast hk
  have hcof := giuga_branch_cofactor_ge_five_pow M r p hM12 hodd hsq hderiv hr hpS hpr hleast hsecond
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrne2 : r ≠ 2 := by
    intro h2
    have hd : 2 ∣ M := by rw [← h2]; exact Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hk1 : 2 * r + 3 ≤ M.primeFactors.card - 1 := by omega
  have hpow : 5 ^ (2 * r + 3) ≤ M / r :=
    le_trans (pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 5) hk1) hcof
  have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hrM : r * (M / r) = M := by rw [mul_comm]; exact Nat.div_mul_cancel hrdvd
  have h1 : r * 5 ^ (2 * r + 3) ≤ r * (M / r) := Nat.mul_le_mul_left r hpow
  rw [hrM] at h1
  have h2 : 3 * 5 ^ (2 * r + 3) ≤ r * 5 ^ (2 * r + 3) :=
    Nat.mul_le_mul_right _ hr3
  exact le_trans h2 h1
