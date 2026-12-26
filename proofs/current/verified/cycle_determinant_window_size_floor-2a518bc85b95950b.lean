import Mathlib

theorem cycle_determinant_window_size_floor (M N r s k l u v : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hr : r ∈ M.primeFactors) (hs : s ∈ N.primeFactors)
    (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) (hsmin : ∀ q ∈ N.primeFactors, s ≤ q)
    (hk : M.primeFactors.card = k) (hl : N.primeFactors.card = l)
    (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) :
    r ^ k ≤ M ∧ s ^ l ≤ N ∧ (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by
  have hrp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hsp : Nat.Prime s := (Nat.mem_primeFactors.mp hs).1
  have hr2 : 2 ≤ r := hrp.two_le
  have hs2 : 2 ≤ s := hsp.two_le
  have hk1 : r ^ k ≤ M := by
    rw [← Nat.prod_primeFactors_of_squarefree hsqM]
    calc r ^ k = r ^ M.primeFactors.card := by rw [hk]
      _ = ∏ _p ∈ M.primeFactors, r := (Finset.prod_const r).symm
      _ ≤ ∏ p ∈ M.primeFactors, p := Finset.prod_le_prod (fun p hp => hrmin p hp)
  have hl1 : s ^ l ≤ N := by
    rw [← Nat.prod_primeFactors_of_squarefree hsqN]
    calc s ^ l = s ^ N.primeFactors.card := by rw [hl]
      _ = ∏ _q ∈ N.primeFactors, s := (Finset.prod_const s).symm
      _ ≤ ∏ q ∈ N.primeFactors, q := Finset.prod_le_prod (fun q hq => hsmin q hq)
  have hkey : r * s * N = N + (s ^ 2 * v + s * r ^ 2 * u) := by
    calc r * s * N = s * (r * N) := by ring
      _ = s * (M + r ^ 2 * u) := by rw [h1]
      _ = s * M + s * (r ^ 2 * u) := by ring
      _ = (N + s ^ 2 * v) + s * (r ^ 2 * u) := by rw [h2]
      _ = N + (s ^ 2 * v + s * r ^ 2 * u) := by ring
  have hrs : 1 ≤ r * s := by nlinarith
  have h3 : (r * s - 1) * N + N = r * s * N := by
    have hsub : r * s - 1 + 1 = r * s := Nat.sub_add_cancel hrs
    calc (r * s - 1) * N + N = (r * s - 1) * N + 1 * N := by rw [one_mul]
      _ = ((r * s - 1) + 1) * N := (Nat.add_mul (r * s - 1) 1 N).symm
      _ = r * s * N := by rw [hsub]
  have hdet : (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by omega
  exact ⟨hk1, hl1, hdet⟩