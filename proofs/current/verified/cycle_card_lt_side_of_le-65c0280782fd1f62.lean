import Mathlib

-- simp.AI include begin: cycle_primes_lt_opposite_sides sha256=7d7f6665fa9d66a2013598f6c166b8e2490295c1b44d3072edef7030b324a785
-- simp.AI include begin: cycle_prime_factor_lt_successor sha256=1f17f805d368f2f1e78bcca09d5b96fb117f88b88c0be05dadae45708dd28403
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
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

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime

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

theorem cycle_prime_factor_lt_successor (M N p : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsq : Squarefree M) (hMN : (∑ q ∈ M.primeFactors, M / q) = N)
    (hp : p ∈ M.primeFactors) : p < N := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hcong : N % p = (M / p) % p := cycle_congruence_mod_prime M N p hsq hMN.symm hp
  have herase : (M.primeFactors.erase p).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsingle : M.primeFactors = {p} := by
      rw [← Finset.insert_erase hp, h, Finset.insert_empty]
    have hMp : M = p := by
      rw [prod_primeFactors_squarefree M hsq, hsingle, Finset.prod_singleton]
    have hsum : (∑ q ∈ M.primeFactors, M / q) = M / p := by
      rw [hsingle, Finset.sum_singleton]
    have hN1 : N = 1 := by
      rw [← hMN, hsum, hMp, Nat.div_self hpp.pos]
    omega
  obtain ⟨q0, hq0⟩ := herase
  have hq0mem : q0 ∈ M.primeFactors := Finset.mem_of_mem_erase hq0
  have hq0prime : q0.Prime := Nat.prime_of_mem_primeFactors hq0mem
  have hq0dvd : q0 ∣ M := Nat.dvd_of_mem_primeFactors hq0mem
  have hq0pos : 1 ≤ M / q0 :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hq0dvd) hq0prime.pos
  have hsplit : N = M / p + ∑ q ∈ M.primeFactors.erase p, M / q := by
    rw [← hMN, ← Finset.add_sum_erase _ _ hp]
  have hSlow : 1 ≤ ∑ q ∈ M.primeFactors.erase p, M / q := by
    have h1 : M / q0 ≤ ∑ q ∈ M.primeFactors.erase p, M / q :=
      Finset.single_le_sum (f := fun q => M / q) (fun q _ => Nat.zero_le _) hq0
    omega
  have hppos : 1 ≤ M / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hpp.pos
  have hle : M / p ≤ N := by omega
  have hmodeq : M / p ≡ N [MOD p] := hcong.symm
  have hdvd : p ∣ N - M / p := (Nat.modEq_iff_dvd' hle).1 hmodeq
  have hSpos : 1 ≤ N - M / p := by omega
  have hSge : p ≤ N - M / p := Nat.le_of_dvd hSpos hdvd
  omega
-- simp.AI include end: cycle_prime_factor_lt_successor

theorem cycle_primes_lt_opposite_sides (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∀ p ∈ M.primeFactors, p < N) ∧ (∀ q ∈ N.primeFactors, q < M) := by
  constructor
  · intro p hp
    exact cycle_prime_factor_lt_successor M N p hM hN hsqM hMN hp
  · intro q hq
    exact cycle_prime_factor_lt_successor N M q hN hM hsqN hNM hq
-- simp.AI include end: cycle_primes_lt_opposite_sides

-- simp.AI include begin: cycle_two_sided_square_lower sha256=4ee485000c728b7946b51133b87be1c24ff3acda503f1d7bec4cd620b30fc387
-- simp.AI include begin: cycle_primes_lt_opposite_sides sha256=7d7f6665fa9d66a2013598f6c166b8e2490295c1b44d3072edef7030b324a785
-- simp.AI include begin: cycle_prime_factor_lt_successor sha256=1f17f805d368f2f1e78bcca09d5b96fb117f88b88c0be05dadae45708dd28403
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem cycle_two_sided_square_lower (M N : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    M.primeFactors.card * M < N ^ 2 ∧ N.primeFactors.card * N < M ^ 2 := by
  have hpt := cycle_primes_lt_opposite_sides M N hM hN hsqM hsqN hMN hNM
  have key : ∀ A B : ℕ, 2 ≤ A → (∀ p ∈ A.primeFactors, p < B) →
      (∑ p ∈ A.primeFactors, A / p) = B →
      A.primeFactors.card * A < B ^ 2 := by
    intro A B hA hAB hsum
    have hterm : ∀ p ∈ A.primeFactors, A < (A / p) * B := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ A := Nat.dvd_of_mem_primeFactors hp
      have hpB : p < B := hAB p hp
      have hA0 : 0 < A := by omega
      have hple : p ≤ A := Nat.le_of_dvd hA0 hdvd
      have hpos : 0 < A / p := Nat.div_pos hple hpp.pos
      have hmul : p * (A / p) = A := Nat.mul_div_cancel' hdvd
      calc A = p * (A / p) := hmul.symm
        _ < B * (A / p) := Nat.mul_lt_mul_of_pos_right hpB hpos
        _ = (A / p) * B := Nat.mul_comm B (A / p)
    have hne : A.primeFactors.Nonempty := by
      have h1 : A ≠ 1 := by omega
      obtain ⟨p, hpp, hdvd⟩ := Nat.exists_prime_and_dvd h1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun p hp => hterm p hp)
    have hsum_eq : (∑ p ∈ A.primeFactors, A) = A.primeFactors.card * A := by
      rw [Finset.sum_const, smul_eq_mul]
    calc A.primeFactors.card * A
        = ∑ p ∈ A.primeFactors, A := hsum_eq.symm
      _ < ∑ p ∈ A.primeFactors, (A / p) * B := hlt
      _ = (∑ p ∈ A.primeFactors, A / p) * B := by rw [Finset.sum_mul]
      _ = B * B := by rw [hsum]
      _ = B ^ 2 := (pow_two B).symm
  constructor
  · exact key M N hM hpt.1 hMN
  · exact key N M hN hpt.2 hNM
-- simp.AI include end: cycle_two_sided_square_lower

theorem cycle_card_lt_side_of_le (M N : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hle : M ≤ N) :
    N.primeFactors.card < M := by
  have hsq := (cycle_two_sided_square_lower M N hM hN hsqM hsqN hMN hNM).2
  have hle' : N.primeFactors.card * M ≤ N.primeFactors.card * N :=
    Nat.mul_le_mul_left _ hle
  have hlt : N.primeFactors.card * M < M ^ 2 := lt_of_le_of_lt hle' hsq
  rw [pow_two] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt
