theorem not_succ_card_ge_five_seven_recip_envelope :
    ¬ (∀ N : ℕ, 2 ≤ N → Squarefree N → 5 ≤ N.primeFactors.card →
      (∀ q ∈ N.primeFactors, 7 ≤ q) →
      (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19) := by
  intro h
  have squarefree_prod_primes : ∀ (t : Finset ℕ), (∀ p ∈ t, Nat.Prime p) →
      Squarefree (∏ p ∈ t, p) := by
    intro t ht
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro a ha b hb hab
      intro d h1 h2
      rcases (Nat.dvd_prime (ht a ha)).1 h1 with hd | hd
      · rw [hd]; exact isUnit_one
      · rcases (Nat.dvd_prime (ht b hb)).1 h2 with hd2 | hd2
        · rw [hd2]; exact isUnit_one
        · exact absurd (hd.symm.trans hd2) hab
    · intro a ha
      exact Prime.squarefree ((Nat.prime_iff).mp (ht a ha))
  have hsp : ∀ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpf : (∏ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), p).primeFactors
      = ({7, 11, 13, 17, 19, 23} : Finset ℕ) := Nat.primeFactors_prod hsp
  have hsq : Squarefree (∏ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), p) :=
    squarefree_prod_primes _ hsp
  have hcard : 5 ≤ (∏ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), p).primeFactors.card := by
    rw [hpf]; decide
  have h7 : ∀ q ∈ (∏ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), p).primeFactors, 7 ≤ q := by
    rw [hpf]; decide
  have hbig : (∏ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), p) = 7436429 := by
    norm_num [Finset.prod_insert]
  have h4 : (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 : ℚ)
      < ∑ q ∈ (∏ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), p).primeFactors, (q : ℚ)⁻¹ := by
    rw [hpf]
    simp [Finset.sum_insert, Finset.mem_insert]
    norm_num
  have h2le : 2 ≤ (∏ p ∈ ({7, 11, 13, 17, 19, 23} : Finset ℕ), p) := by
    rw [hbig]; norm_num
  exact absurd (h _ h2le hsq hcard h7) (not_le.mpr h4)
