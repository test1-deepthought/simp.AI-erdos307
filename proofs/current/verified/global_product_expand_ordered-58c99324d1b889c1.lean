-- simp.AI include begin: prod_erase_primeFactors_eq_div sha256=414f83b9dd30a7bbbe4e58c02f90dd544dd2f9436c34206a135b43376bcd6618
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
-- simp.AI include end: prod_erase_primeFactors_eq_div

-- simp.AI include begin: jacobiSym_finset_prod_left sha256=771b616544538e30cec8bd336a09ae55a37047ff22584640c455428a10df9cc7
theorem jacobiSym_finset_prod_left (s : Finset ℕ) (b : ℕ) :
    jacobiSym (∏ n ∈ s, (n : ℤ)) b = ∏ n ∈ s, jacobiSym (n : ℤ) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert n t hn ih =>
      rw [Finset.prod_insert hn, Finset.prod_insert hn]
      rw [jacobiSym.mul_left]
      rw [ih]
-- simp.AI include end: jacobiSym_finset_prod_left

theorem global_product_expand_ordered (m : ℕ) (hsq : Squarefree m) :
    (∏ p ∈ m.primeFactors, jacobiSym ((m / p : ℕ) : ℤ) p)
      = ∏ p ∈ m.primeFactors, ∏ q ∈ m.primeFactors.erase p, jacobiSym (q : ℤ) p := by
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hcof : ((m / p : ℕ) : ℤ) = ∏ q ∈ m.primeFactors.erase p, (q : ℤ) := by
    rw [← prod_erase_primeFactors_eq_div m p hsq hp]
    push_cast
    rfl
  rw [hcof]
  exact jacobiSym_finset_prod_left (m.primeFactors.erase p) p
