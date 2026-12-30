import Mathlib

theorem odd_branch_q1_eq_three_necessary (m : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m)
    (h5 : (5 : ℕ) ∈ m.primeFactors) (hge : ∀ p ∈ m.primeFactors, 5 ≤ p)
    (hB : 2 * (∑ p ∈ m.primeFactors, m / p) + 9 = 5 * m) :
    ∃ s : ℕ, Squarefree s ∧ (∀ p ∈ s.primeFactors, 7 ≤ p) ∧
      10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s := by
  have h5dvd : 5 ∣ m := Nat.dvd_of_mem_primeFactors h5
  have h25 : 5 * (m / 5) = m := Nat.mul_div_cancel' h5dvd
  set s : ℕ := m / 5 with hdef
  have hs : m = 5 * s := by
    rw [hdef]
    exact h25.symm
  have hs0 : s ≠ 0 := by
    rw [hdef]
    omega
  have not25 : ¬ (5 * 5 ∣ m) := by
    have h := hsq
    rw [Nat.squarefree_iff_prime_squarefree] at h
    exact h 5 (by norm_num)
  have h5nos : ¬ (5 ∣ s) := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    apply not25
    rw [hs]
    exact ⟨k, by rw [hk]; ring⟩
  have c5 : Nat.Coprime 5 s :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr h5nos
  have hs5 : Squarefree (5 * s) := by
    rw [← hs]
    exact hsq
  have hsqs : Squarefree s := ((Nat.squarefree_mul c5).mp hs5).2
  have h5notinS : (5 : ℕ) ∉ s.primeFactors :=
    fun hmem => h5nos (Nat.dvd_of_mem_primeFactors hmem)
  have hpf : m.primeFactors = insert 5 s.primeFactors := by
    rw [hs, Nat.primeFactors_mul (by norm_num) hs0,
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 5), Finset.singleton_union]
  have hterm : ∀ p ∈ s.primeFactors, (5 * s) / p = 5 * (s / p) := by
    intro p hp
    have hp_dvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hmul := Nat.mul_div_cancel' hp_dvd
    have key : 5 * s = p * (5 * (s / p)) := by
      calc 5 * s = 5 * (p * (s / p)) := by rw [hmul]
        _ = p * (5 * (s / p)) := by ring
    rw [key, Nat.mul_div_cancel_left (5 * (s / p)) hp_pos]
  have hsum : ∑ p ∈ m.primeFactors, m / p = s + 5 * ∑ p ∈ s.primeFactors, s / p := by
    rw [hpf, Finset.sum_insert h5notinS, hs]
    have e5 : (5 * s) / 5 = s := Nat.mul_div_cancel_left s (by norm_num)
    rw [e5, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl hterm
  have hmul : 2 * (s + 5 * ∑ p ∈ s.primeFactors, s / p) + 9 = 5 * (5 * s) := by
    rw [← hsum, hB, hs]
  have hBs : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s := by omega
  refine ⟨s, hsqs, ?_, hBs⟩
  intro p hp
  have hpmm : p ∈ m.primeFactors := by
    rw [hpf]
    exact Finset.mem_insert_of_mem hp
  have hpge : 5 ≤ p := hge p hpmm
  have hpne : p ≠ 5 := fun h => h5notinS (h ▸ hp)
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  by_contra hlt
  push_neg at hlt
  have h6 : p = 6 := by omega
  rw [h6] at hpp
  norm_num at hpp
