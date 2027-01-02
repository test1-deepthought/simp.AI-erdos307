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

theorem giuga_sum_primes_mod_eight_class_weights (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    ((M.primeFactors.filter (fun p => p % 8 = 1)).card
      + 3 * (M.primeFactors.filter (fun p => p % 8 = 3)).card
      + 5 * (M.primeFactors.filter (fun p => p % 8 = 5)).card
      + 7 * (M.primeFactors.filter (fun p => p % 8 = 7)).card) % 8 = 6 := by
  have hsum : (∑ q ∈ M.primeFactors, q) % 8 = 6 := giuga_sum_primes_mod_eight M hM hodd h
  have hoddmem : ∀ p ∈ M.primeFactors, p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨c, hc⟩ := hpdvd
      omega
    have hpodd : Odd p := hpprime.odd_of_ne_two hne2
    have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
    have hpar : (p % 8) % 2 = 1 := by
      have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
      obtain ⟨k, hk⟩ := hpodd
      have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
      omega
    have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
    interval_cases h : p % 8 <;> simp_all
  have hpoint : ∀ p ∈ M.primeFactors, p % 8 =
      (if p % 8 = 1 then 1 else 0) + 3 * (if p % 8 = 3 then 1 else 0)
      + 5 * (if p % 8 = 5 then 1 else 0) + 7 * (if p % 8 = 7 then 1 else 0) := by
    intro p hp
    rcases hoddmem p hp with h | h | h | h <;> simp [h]
  have hcount : ∀ r : ℕ, (M.primeFactors.filter (fun p => p % 8 = r)).card
      = ∑ p ∈ M.primeFactors, (if p % 8 = r then (1 : ℕ) else 0) := by
    intro r
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have key : (∑ p ∈ M.primeFactors, p % 8) =
      (M.primeFactors.filter (fun p => p % 8 = 1)).card
      + 3 * (M.primeFactors.filter (fun p => p % 8 = 3)).card
      + 5 * (M.primeFactors.filter (fun p => p % 8 = 5)).card
      + 7 * (M.primeFactors.filter (fun p => p % 8 = 7)).card := by
    rw [hcount 1, hcount 3, hcount 5, hcount 7]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    exact hpoint p hp
  have hdecomp : (∑ p ∈ M.primeFactors, p) =
      8 * (∑ p ∈ M.primeFactors, p / 8) + (∑ p ∈ M.primeFactors, p % 8) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    exact (Nat.div_add_mod p 8).symm
  have hbridge : (∑ p ∈ M.primeFactors, p) % 8 = (∑ p ∈ M.primeFactors, p % 8) % 8 := by
    rw [hdecomp]
    have hcomm : 8 * (∑ p ∈ M.primeFactors, p / 8) + (∑ p ∈ M.primeFactors, p % 8)
        = (∑ p ∈ M.primeFactors, p % 8) + 8 * (∑ p ∈ M.primeFactors, p / 8) := by ring
    rw [hcomm, Nat.add_mul_mod_self_left]
  rw [hbridge, key] at hsum
  exact hsum
