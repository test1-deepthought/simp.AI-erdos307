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