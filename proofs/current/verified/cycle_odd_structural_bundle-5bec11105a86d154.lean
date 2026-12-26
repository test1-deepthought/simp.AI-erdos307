import Mathlib


-- simp.AI include begin: cycle_odd_card_ge_three sha256=1bf36a2961285561b6f331c01cc2643ef63bb4238ea8775a6ae6f863e44281cb
theorem cycle_odd_card_ge_three (M N : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N) (hM : Odd M) (hN : Odd N) (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : 3 ≤ M.primeFactors.card ∧ 3 ≤ N.primeFactors.card := by
  have oddSum : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ S, f x % 2 = 1) → (∑ x ∈ S, f x) % 2 = S.card % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro f _; simp
    | insert x s hx ih =>
      intro f hf
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      rw [Nat.add_mod, ih f (fun q hq => hf q (Finset.mem_insert_of_mem hq))]
      have h1 : f x % 2 = 1 := hf x (Finset.mem_insert_self x s)
      omega
  have termOdd : ∀ A : ℕ, Odd A → ∀ p ∈ A.primeFactors, (A / p) % 2 = 1 := by
    intro A hodd p hp
    have hoddA : A % 2 = 1 := by
      rcases hodd with ⟨t, ht⟩
      omega
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ A := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hdvd
    have hpk : A / p = k := by
      rw [hk]
      exact Nat.mul_div_cancel_left k hpprime.pos
    have hmod : p % 2 * (k % 2) % 2 = 1 := by
      have hm := Nat.mul_mod p k 2
      rw [← hk, hoddA] at hm
      exact hm.symm
    have hp2 : p % 2 < 2 := Nat.mod_lt p (by omega)
    have hk2 : k % 2 < 2 := Nat.mod_lt k (by omega)
    have hk1 : k % 2 = 1 := by
      rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h0 | h1
      · rw [h0] at hmod; simp at hmod
      · rw [h1] at hmod
        simpa using hmod
    rw [hpk]
    exact hk1
  have hparM : (∑ p ∈ M.primeFactors, M / p) % 2 = M.primeFactors.card % 2 :=
    oddSum M.primeFactors (fun p => M / p) (termOdd M hM)
  have hparN : (∑ q ∈ N.primeFactors, N / q) % 2 = N.primeFactors.card % 2 :=
    oddSum N.primeFactors (fun q => N / q) (termOdd N hN)
  have hcardNmod : N.primeFactors.card % 2 = 1 := by
    rw [hNM] at hparN
    have h1 : M % 2 = 1 := by
      rcases hM with ⟨t, ht⟩
      omega
    omega
  have hcardMmod : M.primeFactors.card % 2 = 1 := by
    rw [hMN] at hparM
    have h1 : N % 2 = 1 := by
      rcases hN with ⟨t, ht⟩
      omega
    omega
  have hcardM : 2 ≤ M.primeFactors.card := by
    by_contra hlt
    have hpos : 1 ≤ M.primeFactors.card := by
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
      exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
    have hcard : M.primeFactors.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hprod : M = p := by
      have h := Nat.prod_primeFactors_of_squarefree hsqM
      rw [hp, Finset.prod_singleton] at h
      exact h.symm
    have hp' : Nat.Prime p := by
      have hmem : p ∈ M.primeFactors := by rw [hp]; simp
      exact Nat.prime_of_mem_primeFactors hmem
    have hsum : (∑ q ∈ M.primeFactors, M / q) = 1 := by
      rw [hp, Finset.sum_singleton, hprod]
      exact Nat.div_self hp'.pos
    omega
  have hcardN : 2 ≤ N.primeFactors.card := by
    by_contra hlt
    have hpos : 1 ≤ N.primeFactors.card := by
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
    have hcard : N.primeFactors.card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
    have hqmem : q ∈ N.primeFactors := by rw [hq]; simp
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hqmem
    obtain ⟨k, hk⟩ := hqdvd
    have hsumN : (∑ r ∈ N.primeFactors, N / r) = N / q := by
      rw [hq, Finset.sum_singleton]
    have hkM : k = M := by
      rw [hNM] at hsumN
      have hNq : N / q = k := by
        rw [hk]
        exact Nat.mul_div_cancel_left k hqprime.pos
      omega
    have hksq : Squarefree k := by rw [hkM]; exact hsqM
    have hsubq : k.primeFactors ⊆ {q} := by
      intro r hr
      have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
      have hrdvd : r ∣ k := Nat.dvd_of_mem_primeFactors hr
      have hrN : r ∣ N := by rw [hk]; exact dvd_mul_of_dvd_right hrdvd q
      have hrmem : r ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrN, by omega⟩
      rw [hq] at hrmem
      exact hrmem
    have hprod : k = ∏ r ∈ k.primeFactors, r := (Nat.prod_primeFactors_of_squarefree hksq).symm
    have hkval : k = 1 ∨ k = q := by
      by_cases hmem : q ∈ k.primeFactors
      · right
        have heq : k.primeFactors = {q} := by
          apply Finset.Subset.antisymm hsubq
          intro r hr
          rw [Finset.mem_singleton] at hr
          rw [hr]
          exact hmem
        rw [hprod, heq, Finset.prod_singleton]
      · left
        have heq : k.primeFactors = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro r hr
          have h1 := hsubq hr
          rw [Finset.mem_singleton] at h1
          exact hmem (h1 ▸ hr)
        rw [hprod, heq]
        exact Finset.prod_empty
    have hkq : k = q := by
      rcases hkval with h1 | h1
      · omega
      · exact h1
    have hMq : M = q := by rw [← hkM, hkq]
    have hqM : q ∣ M := ⟨1, by rw [hMq]; ring⟩
    have hpfM : M.primeFactors = {q} := by
      apply Finset.Subset.antisymm
      · intro r hr
        have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
        have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
        rw [hMq] at hrdvd
        have he : r = q := (Nat.prime_dvd_prime_iff_eq hrp hqprime).mp hrdvd
        rw [Finset.mem_singleton]
        exact he
      · intro r hr
        rw [Finset.mem_singleton] at hr
        rw [hr]
        exact Nat.mem_primeFactors.mpr ⟨hqprime, hqM, by omega⟩
    have hsumM1 : (∑ p ∈ M.primeFactors, M / p) = 1 := by
      rw [hpfM, Finset.sum_singleton, hMq]
      exact Nat.div_self hqprime.pos
    omega
  exact ⟨by omega, by omega⟩
-- simp.AI include end: cycle_odd_card_ge_three

-- simp.AI include begin: cycle_side_primes_disjoint sha256=fec95deba84ab27a73e7b77b608e80235a78488db6d37ceec5b478469124c353
theorem cycle_side_primes_disjoint (M N : ℕ) (hcop : Nat.Coprime M N) : Disjoint M.primeFactors N.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpM hpN
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpM
  have hdM : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
  have hdN : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
  have hg : p ∣ Nat.gcd M N := Nat.dvd_gcd hdM hdN
  have h1 : Nat.gcd M N = 1 := hcop
  rw [h1] at hg
  have h2 : p = 1 := Nat.dvd_one.mp hg
  have h3 : 2 ≤ p := hpprime.two_le
  omega
-- simp.AI include end: cycle_side_primes_disjoint

-- simp.AI include begin: cycle_odd_prime_sum_parity sha256=72d61b05eaa6a852cc49c6d753a5d58e6ff29c329f5bd01fc2c65a85208b83fd
-- simp.AI include begin: odd_prime_sum_mod_two sha256=c366e3ad2b16b62c9bf285a8a228d70b1deac28935cee4a54c7bfcadebe6749b
theorem odd_prime_sum_mod_two (N : ℕ) (hN : Odd N) :
    (∑ q ∈ N.primeFactors, q) % 2 = N.primeFactors.card % 2 := by
  have h : ∀ q ∈ N.primeFactors, q % 2 = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hqne : q ≠ 2 := by
      intro h2
      rw [h2] at hqdvd
      exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hqdvd)
    exact Nat.odd_iff.mp (hqp.odd_of_ne_two hqne)
  have key : ∀ s : Finset ℕ, (∀ q ∈ s, q % 2 = 1) → (∑ q ∈ s, q) % 2 = s.card % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hs
      have ha1 : a % 2 = 1 := hs a (Finset.mem_insert_self a t)
      have ht : ∀ q ∈ t, q % 2 = 1 := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hih : (∑ q ∈ t, q) % 2 = t.card % 2 := ih ht
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega
  exact key N.primeFactors h
-- simp.AI include end: odd_prime_sum_mod_two

theorem cycle_odd_prime_sum_parity (M : ℕ) (hM : Odd M) :
    Nat.ModEq 2 (∑ p ∈ M.primeFactors, p) M.primeFactors.card :=
  odd_prime_sum_mod_two M hM
-- simp.AI include end: cycle_odd_prime_sum_parity

theorem cycle_odd_structural_bundle (M N : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N) (hM : Odd M) (hN : Odd N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hcop : Nat.Coprime M N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : 3 ≤ M.primeFactors.card ∧ 3 ≤ N.primeFactors.card ∧ Disjoint M.primeFactors N.primeFactors ∧ Nat.ModEq 2 (∑ p ∈ M.primeFactors, p) M.primeFactors.card ∧ Nat.ModEq 2 (∑ q ∈ N.primeFactors, q) N.primeFactors.card := by
  have hcards := cycle_odd_card_ge_three M N hM2 hN2 hM hN hsqM hMN hNM
  refine ⟨hcards.1, hcards.2, cycle_side_primes_disjoint M N hcop, ?_, ?_⟩
  · exact cycle_odd_prime_sum_parity M hM
  · exact cycle_odd_prime_sum_parity N hN
