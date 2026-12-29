import Mathlib

-- simp.AI include begin: cycle_235p_candidate_residue_bundle sha256=6e6d43fc1bc7dfb2bec43d429ad7ca4b99134939ef2bed6537f88e86740a9840
-- simp.AI include begin: cycle_235p_residue_r7_class sha256=cfc37406d793142430b50076bb6295f6cba7c967c5b3ff7e8b3b76a1b34c08e0
-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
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

theorem cycle_235p_least_prime_sq_congruence (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    r ^ 2 ∣ 31 * N + 900 * r := by
  have hmod : (30 * p) % r = (N / r) % r :=
    cycle_congruence_mod_prime N (30 * p) r hsq hNM.symm hr
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hkey : r ∣ 31 * (N / r) + 900 := by
    have h1 : (N / r) ≡ 30 * p [MOD r] := by
      rw [Nat.ModEq]; exact hmod.symm
    have h2 : 31 * (N / r) ≡ 31 * (30 * p) [MOD r] :=
      (Nat.ModEq.refl 31).mul h1
    have h4 : 31 * (N / r) + 900 ≡ 31 * (30 * p) + 900 [MOD r] :=
      h2.add (Nat.ModEq.refl 900)
    have h5 : 31 * (30 * p) + 900 = 30 * N := by omega
    have h6 : r ∣ 30 * N := dvd_mul_of_dvd_right hrd 30
    have h7 : 31 * (30 * p) + 900 ≡ 0 [MOD r] := by
      rw [h5]
      show (30 * N) % r = 0 % r
      rw [Nat.mod_eq_zero_of_dvd h6]
      simp
    have h8 : 31 * (N / r) + 900 ≡ 0 [MOD r] := h4.trans h7
    rw [Nat.ModEq] at h8
    exact Nat.dvd_of_mod_eq_zero (by simpa using h8)
  have hmul : r * (31 * (N / r) + 900) = 31 * N + 900 * r := by
    have hNr : r * (N / r) = N := by
      rw [mul_comm]; exact Nat.div_mul_cancel hrd
    calc r * (31 * (N / r) + 900)
        = 31 * (r * (N / r)) + 900 * r := by ring
      _ = 31 * N + 900 * r := by rw [hNr]
  rw [pow_two, ← hmul]
  exact mul_dvd_mul_left r hkey
-- simp.AI include end: cycle_235p_least_prime_sq_congruence

theorem cycle_235p_residue_r7_class (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hr : 7 ∈ N.primeFactors) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) : p % 49 = 4 := by
  have h := cycle_235p_least_prime_sq_congruence p N 7 hp hp7 hsq hN hr hderiv
  have h' : (49 : ℕ) ∣ 31 * N + 900 * 7 := by simpa using h
  rw [hN] at h'
  have e : 31 * (31 * p + 30) + 900 * 7 = 961 * p + 7230 := by ring
  rw [e] at h'
  obtain ⟨k, hk⟩ := h'
  omega
-- simp.AI include end: cycle_235p_residue_r7_class

-- simp.AI include begin: cycle_235p_residue_r11 sha256=ad8a7529b07327d49fc39763100d944d79c318051d60aa8d4c0bd30838808c43
-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem cycle_235p_residue_r11 (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : 11 ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, 11 ≤ q) :
    p % 121 = 26 := by
  have h := cycle_235p_least_prime_sq_congruence p N 11 hp hp7 hsq hN hr hderiv
  have h1 : (11 : ℕ) ^ 2 ∣ 31 * (31 * p + 30) + 900 * 11 := by
    simpa [hN] using h
  have h2 : (11 : ℕ) ^ 2 = 121 := by norm_num
  rw [h2] at h1
  have heq : 31 * (31 * p + 30) + 900 * 11 = 961 * p + 10830 := by ring
  rw [heq] at h1
  have hmod : (961 * p + 10830) % 121 = 0 := Nat.mod_eq_zero_of_dvd h1
  omega
-- simp.AI include end: cycle_235p_residue_r11

-- simp.AI include begin: cycle_235p_residue_r13 sha256=9580166cfed71d2c6a9f686f765d195e8405c109ca6623381a355835e59d2999
-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem cycle_235p_residue_r13 (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : 13 ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, 13 ≤ q) :
    p % 169 = 98 := by
  have h := cycle_235p_least_prime_sq_congruence p N 13 hp hp7 hsq hN hr hderiv
  have h1 : (13 : ℕ) ^ 2 ∣ 31 * (31 * p + 30) + 900 * 13 := by
    simpa [hN] using h
  have h2 : (13 : ℕ) ^ 2 = 169 := by norm_num
  rw [h2] at h1
  have heq : 31 * (31 * p + 30) + 900 * 13 = 961 * p + 12630 := by ring
  rw [heq] at h1
  have hmod : (961 * p + 12630) % 169 = 0 := Nat.mod_eq_zero_of_dvd h1
  omega
-- simp.AI include end: cycle_235p_residue_r13

-- simp.AI include begin: cycle_235p_residue_r17_correct sha256=09f57014c216e226c04b085dc4fb55da57abe099cec326d1fde62e4da373e319
-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem arith_r17_residue_sq : ∀ p : ℕ, (289 : ℕ) ∣ 961 * p + 16230 → p % 289 = 61 := by
  intro p h
  have hp : (961 * p + 16230) % 289 = 0 := Nat.mod_eq_zero_of_dvd h
  omega
-- simp.AI include end: arith_r17_residue_sq
theorem cycle_235p_residue_r17_correct (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : 17 ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, 17 ≤ q) :
    p % 289 = 61 := by
  have hcong := cycle_235p_least_prime_sq_congruence p N 17 hp hp7 hsq hN hr hderiv
  rw [hN] at hcong
  norm_num at hcong
  obtain ⟨k, hk⟩ := hcong
  have hdiv : (289 : ℕ) ∣ 961 * p + 16230 := by
    refine ⟨k + 52, ?_⟩
    omega
  exact arith_r17_residue_sq p hdiv
-- simp.AI include end: cycle_235p_residue_r17_correct

-- simp.AI include begin: cycle_235p_residue_r19_correct sha256=af29dcd4155c745cf68f61cf2b9b4640260afa2c6ebb1461f2d612af7c71e785
-- placeholder

-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem cycle_235p_residue_r19_correct : ∀ p N : ℕ, Nat.Prime p → 7 ≤ p → Squarefree N → N = 31 * p + 30 → (∑ q ∈ N.primeFactors, N / q) = 30 * p → 19 ∈ N.primeFactors → (∀ q ∈ N.primeFactors, 19 ≤ q) → p % 361 = 349 := by
  intro p N hp hp7 hsq hN hderiv hr hrmin
  have h := cycle_235p_least_prime_sq_congruence p N 19 hp hp7 hsq hN hr hderiv
  rw [hN] at h
  have hdvd : 361 ∣ 31 * (31 * p + 30) + 900 * 19 := Nat.dvd_of_mod_eq_zero (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨t, ht⟩ := hdvd
  have hq := Nat.div_add_mod p 361
  omega
-- simp.AI include end: cycle_235p_residue_r19_correct

-- simp.AI include begin: cycle_235p_residue_r23_correct sha256=1cf0ece5aec839e371440a4707b37d8f258d2e6811fac406d7ebda6ba938d68f
-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem arith_r23_residue_sq (p : ℕ) (h : (529 : ℕ) ∣ 961 * p + 999) : p % 529 = 163 := by
  have hp : (961 * p + 999) % 529 = 0 := Nat.mod_eq_zero_of_dvd h
  omega

theorem cycle_235p_residue_r23_correct (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : 23 ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, 23 ≤ q) :
    p % 529 = 163 := by
  have hcong := cycle_235p_least_prime_sq_congruence p N 23 hp hp7 hsq hN hr hderiv
  rw [hN] at hcong
  norm_num at hcong
  obtain ⟨k, hk⟩ := hcong
  have hdiv : (529 : ℕ) ∣ 961 * p + 999 := by
    refine ⟨k, ?_⟩
    omega
  exact arith_r23_residue_sq p hdiv
-- simp.AI include end: cycle_235p_residue_r23_correct

-- simp.AI include begin: cycle_235p_residue_r29_correct sha256=bf1e7da45f7373789273d051fe00aed2dd33d22eb93c2d751d19c8b8576635cf
-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem arith_r29_residue_sq (p : ℕ) (h : (841 : ℕ) ∣ 961 * p + 959) : p % 841 = 826 := by
  have hp : (961 * p + 959) % 841 = 0 := Nat.mod_eq_zero_of_dvd h
  omega

theorem cycle_235p_residue_r29_correct (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : 29 ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, 29 ≤ q) :
    p % 841 = 826 := by
  have hcong := cycle_235p_least_prime_sq_congruence p N 29 hp hp7 hsq hN hr hderiv
  rw [hN] at hcong
  norm_num at hcong
  obtain ⟨k, hk⟩ := hcong
  have hdiv : (841 : ℕ) ∣ 961 * p + 959 := by
    refine ⟨k, ?_⟩
    omega
  exact arith_r29_residue_sq p hdiv
-- simp.AI include end: cycle_235p_residue_r29_correct
theorem cycle_235p_candidate_residue_bundle (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hrcases : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29) : (p % 49 = 4) ∨ (p % 121 = 26) ∨ (p % 169 = 98) ∨ (p % 289 = 61) ∨ (p % 361 = 349) ∨ (p % 529 = 163) ∨ (p % 841 = 826) := by
  rcases hrcases with h | h | h | h | h | h | h
  · subst r
    exact Or.inl (cycle_235p_residue_r7_class p N hp hp7 hsq hN hr hderiv)
  · subst r
    exact Or.inr (Or.inl (cycle_235p_residue_r11 p N hp hp7 hsq hN hderiv hr hrmin))
  · subst r
    exact Or.inr (Or.inr (Or.inl (cycle_235p_residue_r13 p N hp hp7 hsq hN hderiv hr hrmin)))
  · subst r
    exact Or.inr (Or.inr (Or.inr (Or.inl (cycle_235p_residue_r17_correct p N hp hp7 hsq hN hderiv hr hrmin))))
  · subst r
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cycle_235p_residue_r19_correct p N hp hp7 hsq hN hderiv hr hrmin)))))
  · subst r
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cycle_235p_residue_r23_correct p N hp hp7 hsq hN hderiv hr hrmin))))))
  · subst r
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (cycle_235p_residue_r29_correct p N hp hp7 hsq hN hderiv hr hrmin))))))
-- simp.AI include end: cycle_235p_candidate_residue_bundle

-- simp.AI include begin: cycle_235p_residue_r37_correct sha256=a9132be369916421bbb323c631b4b44b67f22af4e55b999ce036d6cfeeebde87
theorem cycle_235p_residue_r37_correct (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : 37 ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, 37 ≤ q) :
    p % 1369 = 708 := by
  have hcong := cycle_235p_least_prime_sq_congruence p N 37 hp hp7 hsq hN hr hderiv
  rw [hN] at hcong
  norm_num at hcong
  have hc : (31 * (31 * p + 30) + 444) % 1369 = 0 := Nat.mod_eq_zero_of_dvd hcong
  have h2 : (961 * p + 34230) % 1369 = 0 := by omega
  have h3 : (961 * p) % 1369 = 1364 := by omega
  have h4 : (406 * (961 * p)) % 1369 = p % 1369 := by omega
  have h5 : (406 * (961 * p)) % 1369 = (406 * ((961 * p) % 1369)) % 1369 := by
    rw [Nat.mul_mod]
  rw [h3] at h5
  have h6 : (406 * 1364) % 1369 = 708 := by norm_num
  omega
-- simp.AI include end: cycle_235p_residue_r37_correct

theorem cycle_235p_candidate_residue_bundle_extended (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hrcases : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 37) :
    (p % 49 = 4) ∨ (p % 121 = 26) ∨ (p % 169 = 98) ∨ (p % 289 = 61)
      ∨ (p % 361 = 349) ∨ (p % 529 = 163) ∨ (p % 841 = 826) ∨ (p % 1369 = 708) := by
  rcases hrcases with h | h | h | h | h | h | h | h
  · subst h; have hb := cycle_235p_candidate_residue_bundle p N 7 hp hp7 hsq hN hderiv hr hrmin; tauto
  · subst h; have hb := cycle_235p_candidate_residue_bundle p N 11 hp hp7 hsq hN hderiv hr hrmin; tauto
  · subst h; have hb := cycle_235p_candidate_residue_bundle p N 13 hp hp7 hsq hN hderiv hr hrmin; tauto
  · subst h; have hb := cycle_235p_candidate_residue_bundle p N 17 hp hp7 hsq hN hderiv hr hrmin; tauto
  · subst h; have hb := cycle_235p_candidate_residue_bundle p N 19 hp hp7 hsq hN hderiv hr hrmin; tauto
  · subst h; have hb := cycle_235p_candidate_residue_bundle p N 23 hp hp7 hsq hN hderiv hr hrmin; tauto
  · subst h; have hb := cycle_235p_candidate_residue_bundle p N 29 hp hp7 hsq hN hderiv hr hrmin; tauto
  · subst h; have hb := cycle_235p_residue_r37_correct p N hp hp7 hsq hN hderiv hr hrmin; tauto
