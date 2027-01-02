-- simp.AI include begin: cycle_prod_succ_ge_side_sum sha256=b2b92803f7c1827caa77daf01797156543e3d32d5847a0ddbaf2664e6917966b
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem prod_erase_primeFactors_eq_div
    (m p : ℕ) (hsq : Squarefree m) (hp : p ∈ m.primeFactors) :
    (∏ q ∈ m.primeFactors.erase p, q) = m / p := by
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_pos : 0 < p := hp_prime.pos
  have hmul : p * (∏ q ∈ m.primeFactors.erase p, q) = m := by
    calc
      p * (∏ q ∈ m.primeFactors.erase p, q)
          = (∏ x ∈ m.primeFactors, x) :=
              Finset.mul_prod_erase m.primeFactors (fun x : ℕ => x) hp
      _ = m := (prod_primeFactors_squarefree m hsq).symm
  calc
    (∏ q ∈ m.primeFactors.erase p, q)
        = (p * (∏ q ∈ m.primeFactors.erase p, q)) / p := by
            exact (Nat.mul_div_cancel_left (∏ q ∈ m.primeFactors.erase p, q) hp_pos).symm
    _ = m / p := by rw [hmul]

theorem prod_succ_ge_deriv (s : Finset ℕ) :
    (∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q) ≤ ∏ p ∈ s, (p + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hA : (∏ q ∈ (insert a s).erase a, q) = ∏ q ∈ s, q := by
      rw [Finset.erase_insert ha]
    have hB : ∀ p ∈ s, (∏ q ∈ (insert a s).erase p, q) = a * (∏ q ∈ s.erase p, q) := by
      intro p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert]
      exact fun h => ha (Finset.mem_of_mem_erase h)
    rw [hA, Finset.sum_congr rfl hB, ← Finset.mul_sum]
    have h1 : a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
        ≤ (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := by
      have hEq : a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
          + (∑ p ∈ s, ∏ q ∈ s.erase p, q)
          = (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := by ring
      calc a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
          ≤ a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
              + (∑ p ∈ s, ∏ q ∈ s.erase p, q) := Nat.le_add_right _ _
        _ = (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := hEq
    calc a * (∏ p ∈ s, p) + ((∏ p ∈ s, p) + a * (∑ p ∈ s, ∏ q ∈ s.erase p, q))
        ≤ (a + 1) * ((∏ p ∈ s, p) + (∑ p ∈ s, ∏ q ∈ s.erase p, q)) := h1
      _ ≤ (a + 1) * (∏ p ∈ s, (p + 1)) := Nat.mul_le_mul_left _ ih

theorem cycle_prod_succ_ge_side_sum (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    M + N ≤ ∏ p ∈ M.primeFactors, (p + 1) := by
  have h := prod_succ_ge_deriv M.primeFactors
  have hprod : (∏ p ∈ M.primeFactors, p) = M := (prod_primeFactors_squarefree M hsqM).symm
  have hsum : (∑ p ∈ M.primeFactors, ∏ q ∈ M.primeFactors.erase p, q) = N := by
    rw [← hMN]
    apply Finset.sum_congr rfl
    intro p hp
    exact prod_erase_primeFactors_eq_div M p hsqM hp
  rw [hprod, hsum] at h
  exact h
-- simp.AI include end: cycle_prod_succ_ge_side_sum

-- simp.AI include begin: side_ne_of_cycle sha256=6f48df8e2900497aa1006e3074f6a5f073efbfbb6138c8809a7dade4af3f441c
theorem side_ne_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ≠ N := by
  intro hEq
  subst hEq
  have h1 : M = 1 := hcop.eq_one_of_dvd (dvd_refl M)
  omega
-- simp.AI include end: side_ne_of_cycle

theorem cycle_sigma_product_gt_four_mul (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    4 * (M * N) < (∏ p ∈ M.primeFactors, (p + 1)) * (∏ q ∈ N.primeFactors, (q + 1)) := by
  have h1 : M + N ≤ ∏ p ∈ M.primeFactors, (p + 1) :=
    cycle_prod_succ_ge_side_sum M N hM hsqM hMN
  have h2 : N + M ≤ ∏ q ∈ N.primeFactors, (q + 1) :=
    cycle_prod_succ_ge_side_sum N M hN hsqN hNM
  have hne : M ≠ N := side_ne_of_cycle M N hM hN hcop hsqN hMN hNM
  have hsq : 4 * (M * N) < (M + N) * (M + N) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h1' : (1 : ℤ) ≤ (N : ℤ) - (M : ℤ) := by omega
      have hid : ((M : ℤ) + N) * ((M : ℤ) + N)
          = 4 * ((M : ℤ) * N) + ((N : ℤ) - M) * ((N : ℤ) - M) := by ring
      have h2' : (1 : ℤ) ≤ ((N : ℤ) - M) * ((N : ℤ) - M) := by
        nlinarith [h1', sq_nonneg ((N : ℤ) - M - 1)]
      have h3 : 4 * ((M : ℤ) * N) < ((M : ℤ) + N) * ((M : ℤ) + N) := by linarith
      exact_mod_cast h3
    · have h1' : (1 : ℤ) ≤ (M : ℤ) - (N : ℤ) := by omega
      have hid : ((M : ℤ) + N) * ((M : ℤ) + N)
          = 4 * ((M : ℤ) * N) + ((N : ℤ) - M) * ((N : ℤ) - M) := by ring
      have h2' : (1 : ℤ) ≤ ((N : ℤ) - M) * ((N : ℤ) - M) := by
        nlinarith [h1', sq_nonneg ((N : ℤ) - M + 1)]
      have h3 : 4 * ((M : ℤ) * N) < ((M : ℤ) + N) * ((M : ℤ) + N) := by linarith
      exact_mod_cast h3
  have h3 : (M + N) * (M + N)
      ≤ (∏ p ∈ M.primeFactors, (p + 1)) * (∏ q ∈ N.primeFactors, (q + 1)) := by
    refine Nat.mul_le_mul h1 ?_
    omega
  exact lt_of_lt_of_le hsq h3
