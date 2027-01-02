theorem prime_not_dvd_deriv_sum (P : Finset ℕ) (hp : ∀ r ∈ P, Nat.Prime r) (p : ℕ) (hpP : p ∈ P) : ¬ (p ∣ ∑ q ∈ P, (∏ r ∈ P, r) / q) := by
  intro hdvd
  have hp_prime : Nat.Prime p := hp p hpP
  have hprod : ∀ q ∈ P, (∏ r ∈ P, r) = q * ∏ r ∈ P.erase q, r := by
    intro q hq
    have h := Finset.mul_prod_erase P (fun r => r) hq
    simpa using h.symm
  have hdiv : ∀ q ∈ P, (∏ r ∈ P, r) / q = ∏ r ∈ P.erase q, r := by
    intro q hq
    rw [hprod q hq]
    exact Nat.mul_div_cancel_left _ (hp q hq).pos
  have hnot : ¬ p ∣ ∏ r ∈ P.erase p, r := by
    have aux : ∀ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r) → (∀ r ∈ s, r ≠ p) → ¬ p ∣ ∏ r ∈ s, r := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _ _
          simp only [Finset.prod_empty]
          rw [Nat.dvd_one]
          exact hp_prime.ne_one
      | insert a s ha ih =>
          intro hs hne
          rw [Finset.prod_insert ha]
          intro hd
          rw [hp_prime.dvd_mul] at hd
          rcases hd with hd | hd
          · rcases (Nat.dvd_prime (hs a (Finset.mem_insert_self a s))).mp hd with h1 | h1
            · exact hp_prime.ne_one h1
            · exact hne a (Finset.mem_insert_self a s) h1.symm
          · exact ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
              (fun r hr => hne r (Finset.mem_insert_of_mem hr)) hd
    exact aux (P.erase p)
      (fun r hr => hp r (Finset.mem_of_mem_erase hr))
      (fun r hr => (Finset.mem_erase.mp hr).1)
  have hrest : ∀ q ∈ P.erase p, p ∣ (∏ r ∈ P, r) / q := by
    intro q hq
    rw [hdiv q (Finset.mem_of_mem_erase hq)]
    refine Finset.dvd_prod_of_mem (fun r => r) ?_
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 h.symm, hpP⟩
  have hsumrest : p ∣ ∑ q ∈ P.erase p, (∏ r ∈ P, r) / q := Finset.dvd_sum hrest
  have hsplit := Finset.add_sum_erase P (fun q => (∏ r ∈ P, r) / q) hpP
  have h2 : p ∣ (∏ r ∈ P, r) / p + ∑ q ∈ P.erase p, (∏ r ∈ P, r) / q := by
    rw [hsplit]
    exact hdvd
  have hdp : p ∣ (∏ r ∈ P, r) / p := (Nat.dvd_add_left hsumrest).mp h2
  rw [hdiv p hpP] at hdp
  exact hnot hdp
