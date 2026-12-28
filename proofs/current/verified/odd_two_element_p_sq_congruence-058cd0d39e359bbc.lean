theorem odd_two_element_p_sq_congruence (m q1 q2 p : ℕ) (hm : 2 ≤ m) (hoddm : Odd m)
    (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hN : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors) :
    p ^ 2 ∣ p * (q1 * q2) - 2 * m := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hterm : ∀ r ∈ m.primeFactors.erase p, p ∣ m / r := by
    intro r hr
    obtain ⟨hrne, hrmem⟩ := Finset.mem_erase.mp hr
    have hprime_r : r.Prime := Nat.prime_of_mem_primeFactors hrmem
    have hrdvd : r ∣ m := Nat.dvd_of_mem_primeFactors hrmem
    have hcop : Nat.Coprime p r :=
      (Nat.coprime_primes hpprime hprime_r).mpr (Ne.symm hrne)
    have hdiv : p ∣ r * (m / r) := by
      rw [Nat.mul_div_cancel' hrdvd]
      exact hpdvd
    exact hcop.dvd_of_dvd_mul_left hdiv
  set t := m / p with htdef
  have hpt : p * t = m := by
    rw [htdef]
    exact Nat.mul_div_cancel' hpdvd
  have hsplit : (∑ r ∈ m.primeFactors, m / r) = t + ∑ r ∈ m.primeFactors.erase p, m / r := by
    rw [htdef]
    exact (Finset.add_sum_erase m.primeFactors (fun r => m / r) hp).symm
  set T := ∑ r ∈ m.primeFactors.erase p, m / r with hTdef
  have hTdvd : p ∣ T := Finset.dvd_sum hterm
  obtain ⟨w, hw⟩ := hTdvd
  have hSw : (∑ r ∈ m.primeFactors, m / r) = t + p * w := by
    rw [hsplit, hw]
  refine ⟨t + 2 * w, ?_⟩
  have hkey : p * (q1 * q2) = 2 * m + p ^ 2 * (t + 2 * w) := by
    have hm' : m = p * t := hpt.symm
    rw [hN, hSw, hm']
    ring
  rw [hkey]
  simp