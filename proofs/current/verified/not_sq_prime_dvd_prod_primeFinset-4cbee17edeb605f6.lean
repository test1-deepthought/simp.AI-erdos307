import Mathlib

open Finset

private lemma prime_not_dvd_prod_of_forall_ne (S : Finset ℕ) (r : ℕ) (hr : Nat.Prime r)
    (hS : ∀ p ∈ S, Nat.Prime p) (hne : ∀ p ∈ S, p ≠ r) : ¬ r ∣ ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hr.ne_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h
      have haP : Nat.Prime a := hS a (Finset.mem_insert_self a s)
      have hane : a ≠ r := hne a (Finset.mem_insert_self a s)
      have hS' : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hne' : ∀ p ∈ s, p ≠ r := fun p hp => hne p (Finset.mem_insert_of_mem hp)
      rcases (hr.dvd_mul).1 h with h1 | h2
      · have : r = a := (Nat.prime_dvd_prime_iff_eq hr haP).1 h1
        exact hane this.symm
      · exact ih hS' hne' h2

theorem not_sq_prime_dvd_prod_primeFinset (P : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hrP : r ∈ P) (hr : Nat.Prime r) : ¬ r ^ 2 ∣ ∏ p ∈ P, p := by
  classical
  intro h2
  have hmul : r * ∏ p ∈ P.erase r, p = ∏ p ∈ P, p := Finset.mul_prod_erase P id hrP
  rw [← hmul] at h2
  obtain ⟨k, hk⟩ := h2
  have hEq : r * ∏ p ∈ P.erase r, p = r * (r * k) := by
    rw [hk]; ring
  have hm : ∏ p ∈ P.erase r, p = r * k := Nat.mul_left_cancel hr.pos hEq
  have hdvd : r ∣ ∏ p ∈ P.erase r, p := ⟨k, hm⟩
  exact prime_not_dvd_prod_of_forall_ne (P.erase r) r hr
    (fun p hp => hP p (Finset.mem_of_mem_erase hp))
    (fun p hp => (Finset.ne_of_mem_erase hp)) hdvd
