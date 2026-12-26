import Mathlib

/-! ## Refutation of the unrestricted least-prime residue claim

The registered goal `odd_two_element_least_prime_of_half` asserts the residue of
`q1*q2 - m` modulo the least prime `p` of `m` without relating `q1, q2` to `m`.
It is false: `m = 3`, `q1 = 3`, `q2 = 11`, `p = 3` satisfies every hypothesis
(`m = 3` is odd and prime, hence squarefree, and `3` is the least prime factor of
`m`), yet `q1*q2 - m = 30 ≡ 0 (mod 3)` while `2*((3/3) mod 3) = 2`.  The intended
content needs the split equation `2*D(m) = q1*q2 - m` as an explicit hypothesis. -/

theorem not_odd_two_element_least_prime_of_half :
    ¬ (∀ (m q1 q2 p : ℕ), 3 ≤ m → Odd m → Squarefree m → Nat.Prime q1 → Nat.Prime q2 →
        p ∈ m.primeFactors → (∀ q ∈ m.primeFactors, p ≤ q) →
        q1 * q2 - m ≡ (m / p) % p * 0 + 2 * ((m / p) % p) [MOD p]) := by
  intro h
  have hp3 : Nat.Prime (3 : ℕ) := by norm_num
  have hpf : (3 : ℕ).primeFactors = {3} := by
    have h := Nat.primeFactors_prime_pow (k := 1) (by norm_num) hp3
    simpa using h
  have hp : (3 : ℕ) ∈ (3 : ℕ).primeFactors := by rw [hpf]; simp
  have h3 : ∀ q ∈ (3 : ℕ).primeFactors, 3 ≤ q := by rw [hpf]; simp
  have hsq3 : Squarefree (3 : ℕ) := by
    intro x hx
    have hx3 : x * x ∣ (3 : ℕ) := hx
    have h1 : x * x ≤ 3 := Nat.le_of_dvd (by norm_num) hx3
    have hx2 : x ≤ 1 := by nlinarith
    interval_cases x <;> simp_all
  have hconcl := h 3 3 11 3 (by norm_num) ⟨1, rfl⟩ hsq3 (by norm_num) (by norm_num) hp h3
  exact absurd hconcl (by decide)
