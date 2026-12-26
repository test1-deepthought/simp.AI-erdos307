import Mathlib

-- simp.AI include begin: card_four_41q42_prime_factors_avoid_small sha256=7a3dc874e4b4b615a8158fdb2bcc568a63aca8bb3d8699c0ef7da5bca6694a01
theorem card_four_41q42_prime_factors_avoid_small (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hcop : Nat.Coprime (42 * q) N)
    (hcard : 16 ≤ N.primeFactors.card) :
    ∀ r ∈ N.primeFactors, 5 ≤ r ∧ r ≠ 7 ∧ r ≠ q := by
  intro r hr
  have hp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hrdvd : r ∣ N := (Nat.mem_primeFactors.mp hr).2.1
  have hndvd : ¬ (r ∣ 42 * q) := by
    intro hd
    have h1 : r ∣ Nat.gcd (42 * q) N := Nat.dvd_gcd hd hrdvd
    rw [hcop.gcd_eq_one] at h1
    have hle : r ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    have h2le := hp.two_le
    omega
  have h2 : r ≠ 2 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨21 * q, by ring⟩
  have h3 : r ≠ 3 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨14 * q, by ring⟩
  have h7 : r ≠ 7 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨6 * q, by ring⟩
  have hqr : r ≠ q := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨42, by ring⟩
  have hge : 5 ≤ r := by
    have h2le := hp.two_le
    rcases Nat.lt_or_ge r 5 with hlt | hge
    · have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · rw [h] at hp
        norm_num at hp
    · exact hge
  exact ⟨hge, h7, hqr⟩
-- simp.AI include end: card_four_41q42_prime_factors_avoid_small

-- simp.AI include begin: card_four_41q42_q_lower_bound sha256=65b3bd9cdeee1cb1156602f132e4f22c94c04937366fa1266fe268fc03c450c7
-- simp.AI include begin: card_four_41q42_prime_factors_avoid_small sha256=7a3dc874e4b4b615a8158fdb2bcc568a63aca8bb3d8699c0ef7da5bca6694a01
theorem card_four_41q42_q_lower_bound (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hsqN : Squarefree N) (hcop : Nat.Coprime (42 * q) N)
    (hcard : 16 ≤ N.primeFactors.card) : 5 ^ 16 ≤ N := by
  have havoid := card_four_41q42_prime_factors_avoid_small q N hq hq11 hN hcop hcard
  have key : ∀ s : Finset ℕ, (∀ r ∈ s, 5 ≤ r) → 5 ^ s.card ≤ ∏ r ∈ s, r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a t ha ih =>
      intro hs
      have h1 : 5 ≤ a := hs a (Finset.mem_insert_self a t)
      have h2 : ∀ r ∈ t, 5 ≤ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      have h3 : 5 ^ t.card ≤ ∏ r ∈ t, r := ih h2
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ,
        Nat.mul_comm (5 ^ t.card) 5]
      exact Nat.mul_le_mul h1 h3
  have hprod : 5 ^ N.primeFactors.card ≤ ∏ r ∈ N.primeFactors, r :=
    key N.primeFactors (fun r hr => (havoid r hr).1)
  have hNprod : ∏ r ∈ N.primeFactors, r = N := Nat.prod_primeFactors_of_squarefree hsqN
  calc 5 ^ 16 ≤ 5 ^ N.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
    _ ≤ ∏ r ∈ N.primeFactors, r := hprod
    _ = N := hNprod
-- simp.AI include end: card_four_41q42_q_lower_bound

theorem card_four_41q42_q_ge (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hsqN : Squarefree N) (hcop : Nat.Coprime (42 * q) N)
    (hcard : 16 ≤ N.primeFactors.card) : 3721655868 ≤ q := by
  have h := card_four_41q42_q_lower_bound q N hq hq11 hN hsqN hcop hcard
  have h2 : (5 : ℕ) ^ 16 = 152587890625 := by norm_num
  rw [hN, h2] at h
  omega
