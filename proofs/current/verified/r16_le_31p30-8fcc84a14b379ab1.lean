import Mathlib

theorem pow_le_prod_of_le_all {s : Finset ℕ} {r : ℕ} (h : ∀ p ∈ s, r ≤ p) :
    r ^ s.card ≤ ∏ p ∈ s, p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have ha_le : r ≤ a := h a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, r ≤ p := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ih' := ih ht
    calc r ^ (t.card + 1) = r ^ t.card * r := by rw [pow_succ]
      _ ≤ (∏ p ∈ t, p) * a := Nat.mul_le_mul ih' ha_le
      _ = a * ∏ p ∈ t, p := Nat.mul_comm _ _

theorem r16_le_31p30 (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : 16 ≤ N.primeFactors.card) :
    r ^ 16 ≤ N := by
  have hNpos : N ≠ 0 := by rw [hN]; omega
  have hprod : ∏ q ∈ N.primeFactors, q ≤ N := by
    have hdvd : ∏ q ∈ N.primeFactors, q ∣ N := Nat.prod_primeFactors_dvd N
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hNpos) hdvd
  have h1 : r ^ N.primeFactors.card ≤ ∏ q ∈ N.primeFactors, q :=
    pow_le_prod_of_le_all hrmin
  have h2 : r ^ 16 ≤ r ^ N.primeFactors.card := by
    have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact Nat.pow_le_pow_right hrp.one_lt.le hcard
  exact le_trans h2 (le_trans h1 hprod)
