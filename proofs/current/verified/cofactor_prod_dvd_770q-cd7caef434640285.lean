theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k

theorem cycle_cofactor_congruence (M N r : ℕ) (hsqN : Squarefree N)
    (hr : r ∈ N.primeFactors) (hNM : (∑ s ∈ N.primeFactors, N / s) = M) :
    (r : ℤ) ∣ ((M : ℤ) - ((N / r : ℕ) : ℤ)) := by
  have hmod : M % r = (N / r) % r := by
    have h := sum_div_mod_prime_of_mem_primeFactors N r hsqN hr
    rwa [hNM] at h
  have hA : r * (M / r) + M % r = M := Nat.div_add_mod M r
  have hB : r * ((N / r) / r) + (N / r) % r = N / r := Nat.div_add_mod (N / r) r
  have h1 : (M : ℤ) = (r : ℤ) * ((M / r : ℕ) : ℤ) + ((M % r : ℕ) : ℤ) := by
    have h0 := hA
    exact_mod_cast h0.symm
  have h2 : ((N / r : ℕ) : ℤ)
      = (r : ℤ) * (((N / r) / r : ℕ) : ℤ) + (((N / r) % r : ℕ) : ℤ) := by
    have h0 := hB
    exact_mod_cast h0.symm
  have hres : ((M % r : ℕ) : ℤ) = (((N / r) % r : ℕ) : ℤ) := by rw [hmod]
  refine ⟨((M / r : ℕ) : ℤ) - (((N / r) / r : ℕ) : ℤ), ?_⟩
  have hd : (r : ℤ) * (((M / r : ℕ) : ℤ) - (((N / r) / r : ℕ) : ℤ))
      = (r : ℤ) * ((M / r : ℕ) : ℤ) - (r : ℤ) * (((N / r) / r : ℕ) : ℤ) := by ring
  rw [hd]
  linarith [h1, h2, hres]

theorem cofactor_congruence_770q (q N r : ℕ) (hN : N = 719 * q + 770) (hsqN : Squarefree N)
    (hr : r ∈ N.primeFactors) (hNM : (∑ s ∈ N.primeFactors, N / s) = 770 * q) :
    (r : ℤ) ∣ (770 * (q : ℤ) - ((N / r : ℕ) : ℤ)) := by
  have h := cycle_cofactor_congruence (770 * q) N r hsqN hr hNM
  have hcast : ((770 * q : ℕ) : ℤ) = 770 * (q : ℤ) := by push_cast; ring
  rwa [hcast] at h

theorem cofactor_prod_dvd_770q (q N : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q)
    (hN : N = 719 * q + 770) (hsqN : Squarefree N)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = 770 * q) :
    ((N : ℤ)) ∣ ∏ r ∈ N.primeFactors, (770 * (q : ℤ) - ((N / r : ℕ) : ℤ)) := by
  have hstep : ∀ r ∈ N.primeFactors, (r : ℤ) ∣ (770 * (q : ℤ) - ((N / r : ℕ) : ℤ)) := by
    intro r hr
    exact cofactor_congruence_770q q N r hN hsqN hr hNM
  have aux : ∀ s : Finset ℕ, s ⊆ N.primeFactors →
      (∏ r ∈ s, (r : ℤ)) ∣ ∏ r ∈ s, (770 * (q : ℤ) - ((N / r : ℕ) : ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a t ha ih =>
      intro hs
      have ha_mem : a ∈ N.primeFactors := hs (Finset.mem_insert_self a t)
      have ht_sub : t ⊆ N.primeFactors := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have ha_dvd : (a : ℤ) ∣ (770 * (q : ℤ) - ((N / a : ℕ) : ℤ)) := hstep a ha_mem
      have ih' := ih ht_sub
      have hmul := mul_dvd_mul ha_dvd ih'
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact hmul
  have hprod := aux N.primeFactors (fun _ hx => hx)
  have hcast : ((N : ℤ)) = ∏ r ∈ N.primeFactors, (r : ℤ) := by
    have h0 : ((∏ r ∈ N.primeFactors, r : ℕ) : ℤ) = ∏ r ∈ N.primeFactors, (r : ℤ) := by
      push_cast
      rfl
    rw [← h0, Nat.prod_primeFactors_of_squarefree hsqN, hN]
  rw [hcast]
  exact hprod
