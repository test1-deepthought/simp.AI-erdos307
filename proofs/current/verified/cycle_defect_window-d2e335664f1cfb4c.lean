import Mathlib

-- two-sided (r, card, N, M) defect window on a squarefree cycle side

-- simp.AI include begin: cycle_defect_least_prime sha256=12799bd269f58fa374901bfb671702096d6100bf93952bbb1582fbde439587bc
/-! ## Weighted defect: identity, non-negativity, cycle form

`∑_{q | N} (q - a) * (N / q) = omega(N) * N - a * D(N)` for any squarefree `N`
and any integer `a`.  With `a` a lower bound on the prime factors of `N` the left
side is non-negative, so `omega(N) * N ≥ a * D(N)`; in a cycle this reads
`r * M ≤ omega(N) * N`. -/

theorem weighted_defect_identity (N a : ℕ) :
    (∑ q ∈ N.primeFactors, ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ))
      = (N.primeFactors.card : ℤ) * (N : ℤ)
        - (a : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
  have h1 : ∀ q ∈ N.primeFactors,
      ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ)
        = (q : ℤ) * ((N / q : ℕ) : ℤ) - (a : ℤ) * ((N / q : ℕ) : ℤ) := by
    intro q hq
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ q ∈ N.primeFactors, (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    intro q hq
    have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hcancel : q * (N / q) = N := Nat.mul_div_cancel' hdvd
    exact_mod_cast hcancel
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  simp

theorem defect_nonneg (N r : ℕ) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ))
      ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have hnonneg :
      0 ≤ ∑ q ∈ N.primeFactors, ((q : ℤ) - (r : ℤ)) * ((N / q : ℕ) : ℤ) := by
    apply Finset.sum_nonneg
    intro q hq
    have h1 : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hrmin q hq
    have h2 : (0 : ℤ) ≤ ((N / q : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (N / q)
    exact mul_nonneg (by linarith) h2
  have hid := weighted_defect_identity N r
  linarith

theorem cycle_defect_least_prime (N M r : ℕ)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (M : ℤ) ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have h := defect_nonneg N r hrmin
  have hcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = (M : ℤ) := by
    rw [← hNM]
    push_cast
    rfl
  rw [hcast] at h
  exact h
-- simp.AI include end: cycle_defect_least_prime

-- simp.AI include begin: cycle_size_floor_least_prime_pow sha256=d3a49d7699cb9b6f9e7ef1375eb33dc9d003a8b92ba986632b4be7c60d11d79b
-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')
-- simp.AI include end: pow_card_le_prod_aux

theorem cycle_size_floor_least_prime_pow (M N r k : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p)
    (hk : M.primeFactors.card = k) : r ^ k ≤ M := by
  have hprod : M.primeFactors.prod id = M := Nat.prod_primeFactors_of_squarefree hsqM
  have h := pow_card_le_prod_aux M.primeFactors r hrmin
  calc r ^ k = r ^ M.primeFactors.card := by rw [hk]
    _ ≤ ∏ x ∈ M.primeFactors, x := h
    _ = M := hprod
-- simp.AI include end: cycle_size_floor_least_prime_pow
theorem cycle_defect_window (N M r : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    r * M ≤ N.primeFactors.card * N ∧ r ^ (N.primeFactors.card - 1) ≤ N / r := by
  constructor
  · have h := cycle_defect_least_prime N M r hNM hrmin
    exact_mod_cast h
  · have hk :=
      cycle_size_floor_least_prime_pow N M r N.primeFactors.card hN hsq hr hrmin rfl
    have hq : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
    have hrpos : 0 < r := hq.pos
    have hcard : 0 < N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
    have hmul : r ^ (N.primeFactors.card - 1) * r = r ^ N.primeFactors.card := by
      have hc : N.primeFactors.card = (N.primeFactors.card - 1) + 1 := by omega
      conv_rhs => rw [hc]
      rw [pow_succ, mul_comm]
    rw [← hmul] at hk
    exact (Nat.le_div_iff_mul_le hrpos).mpr hk
