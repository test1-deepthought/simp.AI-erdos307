import Mathlib

theorem q1_three_branch_M_form (m : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m)
    (hge : ∀ p ∈ m.primeFactors, 5 ≤ p)
    (hB : 2 * (∑ p ∈ m.primeFactors, m / p) + 9 = 5 * m) :
    Squarefree (2 * m) ∧ (2 : ℕ) ∈ (2 * m).primeFactors ∧
      (∀ p ∈ (2 * m).primeFactors, p = 2 ∨ 5 ≤ p) ∧
      (∑ p ∈ (2 * m).primeFactors, (2 * m) / p) = 3 * (2 * m) - 9 := by
  have hm0 : m ≠ 0 := by omega
  have h2not : (2 : ℕ) ∉ m.primeFactors := by
    intro h
    have hh := hge 2 h
    norm_num at hh
  have h2ndvd : ¬ (2 ∣ m) := by
    intro hd
    exact h2not (Nat.Prime.mem_primeFactors Nat.prime_two hd hm0)
  have hcop : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd
  have hpf : (2 * m).primeFactors = insert 2 m.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) hm0, Nat.Prime.primeFactors Nat.prime_two,
      Finset.singleton_union]
  have hsq2m : Squarefree (2 * m) :=
    (Nat.squarefree_mul hcop).mpr ⟨Nat.squarefree_two, hsq⟩
  refine ⟨hsq2m, ?_, ?_, ?_⟩
  · rw [hpf]; simp
  · rw [hpf]
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp'
    · left; rfl
    · right; exact hge p hp'
  · rw [hpf, Finset.sum_insert h2not]
    have h2m : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
    have hsum : ∑ p ∈ m.primeFactors, (2 * m) / p
        = 2 * ∑ p ∈ m.primeFactors, m / p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      have hmul := Nat.mul_div_cancel' hp_dvd
      have key : 2 * m = p * (2 * (m / p)) := by
        calc 2 * m = 2 * (p * (m / p)) := by rw [hmul]
          _ = p * (2 * (m / p)) := by ring
      rw [key, Nat.mul_div_cancel_left (2 * (m / p)) hp_pos]
    rw [h2m, hsum]
    omega
