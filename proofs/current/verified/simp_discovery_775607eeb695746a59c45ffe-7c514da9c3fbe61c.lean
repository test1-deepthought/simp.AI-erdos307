import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h
-- simp.AI include end: odd_sum_div_odd_iff_card
theorem even_card_of_odd_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : Even M.primeFactors.card := by
  have hD : ¬ Odd (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    rintro ⟨k, hk⟩
    omega
  have hiff : Odd (∑ q ∈ M.primeFactors, M / q) ↔ Odd M.primeFactors.card :=
    odd_sum_div_odd_iff_card M hodd
  have hnot : ¬ Odd M.primeFactors.card := fun hc => hD (hiff.mpr hc)
  exact Nat.not_odd_iff_even.mp hnot
-- simp.AI include end: even_card_of_odd_deriv_two_mul_sub_four

-- simp.AI include begin: even_card_ge_two_of_card_even sha256=98c103206d4e1fe8f68c98cd2d2da2113620e12986780a2987336132bc6275b0
theorem even_card_ge_two_of_card_even (N : ℕ) (hN : 2 ≤ N) (hcard : Even N.primeFactors.card) : 2 ≤ N.primeFactors.card := by
  have hpos : 0 < N.primeFactors.card := by
    apply Finset.card_pos.mpr
    exact Nat.exists_prime_and_dvd (by omega : N ≠ 1) |> fun ⟨p, hp, hpd⟩ => ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  rcases hcard with ⟨k, hk⟩
  omega
-- simp.AI include end: even_card_ge_two_of_card_even


set_option autoImplicit false in
theorem simp_discovery_775607eeb695746a59c45ffe : ∀ (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors) (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors) (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors) (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors) (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors) (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors) (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors) (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors) (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors) (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors) (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors) (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors) (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors) (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors), 2 ≤ M.primeFactors.card := by
  have localFact0 := @even_card_of_odd_deriv_two_mul_sub_four
  have localFact1 := @even_card_ge_two_of_card_even
  intros
  first | (solve_by_elim; done) | (simp_all; done) | (omega; done) | (linarith; done) | grind only
