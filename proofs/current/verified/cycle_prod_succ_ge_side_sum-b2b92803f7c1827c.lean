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
