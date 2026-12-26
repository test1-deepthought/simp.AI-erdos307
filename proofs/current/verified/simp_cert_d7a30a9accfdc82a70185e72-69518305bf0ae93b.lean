import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1
theorem pow76_gt (n : ℕ) (hn : 1 ≤ n) : 32 * (n + 1) < 2 ^ (76 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hrew : 2 ^ (76 * (k + 1)) = 2 ^ (76 * k) * 2 ^ 76 := by
        rw [mul_add, mul_one, pow_add]
      rw [hrew]
      have h2 : (2:ℕ) ^ 76 ≥ 2 := by norm_num
      have step1 : 32 * (k + 1) * 2 ≤ 32 * (k + 1) * 2 ^ 76 := by
        apply Nat.mul_le_mul_left
        exact h2
      have step2 : 32 * (k + 1) < 2 ^ (76 * k) := ih
      have step3 : 32 * (k + 1) * 2 ^ 76 < 2 ^ (76 * k) * 2 ^ 76 :=
        Nat.mul_lt_mul_of_pos_right step2 (by positivity)
      have step4 : 32 * (k + 2) ≤ 32 * (k + 1) * 2 := by
        nlinarith
      calc
        32 * (k + 1 + 1) = 32 * (k + 2) := by ring
        _ ≤ 32 * (k + 1) * 2 := step4
        _ ≤ 32 * (k + 1) * 2 ^ 76 := step1
        _ < 2 ^ (76 * k) * 2 ^ 76 := step3

theorem bridge_235p (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (h1 : (N.primeFactors.card : ℤ) * (N : ℤ) = 2 * (∑ q ∈ N.primeFactors, q : ℤ) * (30 : ℤ) * p - (30 * p : ℤ) ^ 2 ∧
      56 * p ≤ ∑ q ∈ N.primeFactors, q ∧ 16 ≤ N.primeFactors.card ∧ 1072030018374 ≤ p)
    (h2 : 2 ^ N.primeFactors.card ≤ N) : False := by
  have hS : (56 : ℤ) * p ≤ ∑ q ∈ N.primeFactors, (q : ℤ) := by
    have hS0 : ((56 * p : ℕ) : ℤ) ≤ ((∑ q ∈ N.primeFactors, q : ℕ) : ℤ) := by exact_mod_cast h1.2.1
    push_cast at hS0
    simpa using hS0
  have hfloor : 1072030018374 ≤ p := h1.2.2.2
  have hp30 : 30 ≤ p := by omega
  have hNle : N ≤ 32 * p := by omega
  have hsq30 : (30 * (p : ℤ)) ^ 2 = 900 * (p : ℤ) ^ 2 := by ring
  have hge : (2460 : ℤ) * (p : ℤ) ^ 2 ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
    nlinarith [h1.1, hS, hsq30]
  have hcard : 76 * p ≤ N.primeFactors.card := by
    have hNleZ : (N : ℤ) ≤ 32 * (p : ℤ) := by exact_mod_cast hNle
    have hmul : (2460 : ℤ) * (p : ℤ)^2 ≤ (N.primeFactors.card : ℤ) * (32 * (p:ℤ)) := by
      have : (N.primeFactors.card : ℤ) * (N : ℤ) ≤ (N.primeFactors.card : ℤ) * (32 * (p:ℤ)) := by
        apply mul_le_mul_of_nonneg_left hNleZ (by positivity)
      linarith
    have hpZ : (0 : ℤ) < (p : ℤ) := by positivity
    have hc : (N.primeFactors.card : ℤ) ≥ 76 * (p : ℤ) := by
      nlinarith [hmul, hpZ]
    exact_mod_cast hc
  have hpow2 : 2 ^ (76 * p) ≤ N := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hcard
    exact le_trans this h2
  have hp1 : 1 ≤ p := by omega
  have hbig : 32 * (p + 1) < 2 ^ (76 * p) := pow76_gt p hp1
  have hNlt : N < 32 * (p + 1) := by omega
  omega
theorem bridge_235p2 (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (h1 : (N.primeFactors.card : ℤ) * (N : ℤ) = 2 * (↑(∑ q ∈ N.primeFactors, q) : ℤ) * (30 : ℤ) * p - (30 * p : ℤ) ^ 2 ∧
      56 * p ≤ ∑ q ∈ N.primeFactors, q ∧ 16 ≤ N.primeFactors.card ∧ 1072030018374 ≤ p)
    (h2 : 2 ^ N.primeFactors.card ≤ N) : False := by
  have hSsum : (∑ q ∈ N.primeFactors, (q : ℤ)) = (↑(∑ q ∈ N.primeFactors, q) : ℤ) := by
    push_cast
    rfl
  have hS : (56 : ℤ) * p ≤ ∑ q ∈ N.primeFactors, (q : ℤ) := by
    have hS0 : ((56 * p : ℕ) : ℤ) ≤ ((∑ q ∈ N.primeFactors, q : ℕ) : ℤ) := by exact_mod_cast h1.2.1
    push_cast at hS0
    simpa using hS0
  have hfloor : 1072030018374 ≤ p := h1.2.2.2
  have hp30 : 30 ≤ p := by omega
  have hNle : N ≤ 32 * p := by omega
  have hsq30 : (30 * (p : ℤ)) ^ 2 = 900 * (p : ℤ) ^ 2 := by ring
  have hge : (2460 : ℤ) * (p : ℤ) ^ 2 ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
    have hh := h1.1
    rw [← hSsum] at hh
    nlinarith [hh, hS, hsq30]
  have hcard : 76 * p ≤ N.primeFactors.card := by
    have hNleZ : (N : ℤ) ≤ 32 * (p : ℤ) := by exact_mod_cast hNle
    have hmul : (2460 : ℤ) * (p : ℤ)^2 ≤ (N.primeFactors.card : ℤ) * (32 * (p:ℤ)) := by
      have : (N.primeFactors.card : ℤ) * (N : ℤ) ≤ (N.primeFactors.card : ℤ) * (32 * (p:ℤ)) := by
        apply mul_le_mul_of_nonneg_left hNleZ (by positivity)
      linarith
    have hpZ : (0 : ℤ) < (p : ℤ) := by positivity
    have hc : (N.primeFactors.card : ℤ) ≥ 76 * (p : ℤ) := by
      nlinarith [hmul, hpZ]
    exact_mod_cast hc
  have hpow2 : 2 ^ (76 * p) ≤ N := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hcard
    exact le_trans this h2
  have hp1 : 1 ≤ p := by omega
  have hbig : 32 * (p + 1) < 2 ^ (76 * p) := pow76_gt p hp1
  have hNlt : N < 32 * (p + 1) := by omega
  omega

set_option autoImplicit false in
theorem simp_cert_d7a30a9accfdc82a70185e72 : ((∀ (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p), (N.primeFactors.card : ℤ) * (N : ℤ) = 2 * (∑ q ∈ N.primeFactors, q) * (30 : ℤ) * p - (30 * p : ℤ) ^ 2 ∧ 56 * p ≤ ∑ q ∈ N.primeFactors, q ∧ 16 ≤ N.primeFactors.card ∧ 1072030018374 ≤ p) ∧ (∀ (N : ℕ) (hN : 2 ≤ N), 2 ^ N.primeFactors.card ≤ N)) → (∀ (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p), False) := by
  intro h
  have h1 : ∀ (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p), (N.primeFactors.card : ℤ) * (N : ℤ) = 2 * (∑ q ∈ N.primeFactors, q) * (30 : ℤ) * p - (30 * p : ℤ) ^ 2 ∧ 56 * p ≤ ∑ q ∈ N.primeFactors, q ∧ 16 ≤ N.primeFactors.card ∧ 1072030018374 ≤ p := h.1
  have h2 : ∀ (N : ℕ) (hN : 2 ≤ N), 2 ^ N.primeFactors.card ≤ N := h.2
  intro p N hp hp7 hsq hN hderiv
  have H1 := h1 p N hp hp7 hsq hN hderiv
  have H2 := h2 N (by omega)
  exact bridge_235p2 p N hp hp7 hsq hN hderiv H1 H2
