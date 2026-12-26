import Mathlib

/-! ## Weighted successor defect identity

For any squarefree `N` and any integer `a`,

    ∑_{q | N} (q - a) * (N / q) = omega(N) * N - a * D(N),

where `D(N) = ∑_{q | N} N / q` is the squarefree arithmetic derivative.  Choosing
`a` to be the least prime factor of `N` makes every weight `q - a` non-negative and
converts the local congruence `D(N) ≡ N / q (mod q)` into a defect statement about
`D(N) - a * N`. -/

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
  simp [nsmul_eq_mul]

example : (∑ q ∈ (77 : ℕ).primeFactors,
      ((q : ℤ) - (7 : ℤ)) * ((77 / q : ℕ) : ℤ))
    = ((77 : ℕ).primeFactors.card : ℤ) * (77 : ℤ)
        - (7 : ℤ) * (∑ q ∈ (77 : ℕ).primeFactors, ((77 / q : ℕ) : ℤ)) :=
  weighted_defect_identity 77 7
