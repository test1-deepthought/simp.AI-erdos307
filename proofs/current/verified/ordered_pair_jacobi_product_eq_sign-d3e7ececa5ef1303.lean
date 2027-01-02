-- simp.AI include begin: ordered_pair_product_insert_decomp sha256=9af8b71a5c8796498698b35d91cf1f367aa05a95ae69a6dafa018f20605680f3
theorem ordered_pair_product_insert_decomp
    (a : ℕ) (t : Finset ℕ) (ha : a ∉ t) (F : ℕ → ℕ → ℤ) :
    (∏ p ∈ insert a t, ∏ q ∈ (insert a t).erase p, F q p)
      = (∏ q ∈ t, F q a) * (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
  classical
  have hinner :
      (∏ p ∈ t, ∏ q ∈ (insert a t).erase p, F q p)
        = (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
    calc
      (∏ p ∈ t, ∏ q ∈ (insert a t).erase p, F q p)
          = (∏ p ∈ t, ∏ q ∈ insert a (t.erase p), F q p) := by
              refine Finset.prod_congr rfl ?_
              intro p hp
              have hpa : a ≠ p := by
                intro h
                exact ha (by rw [h]; exact hp)
              rw [Finset.erase_insert_of_ne hpa]
      _ = (∏ p ∈ t, F a p * ∏ q ∈ t.erase p, F q p) := by
              refine Finset.prod_congr rfl ?_
              intro p hp
              have ha_erase : a ∉ t.erase p := by
                intro hmem
                exact ha (Finset.mem_of_mem_erase hmem)
              rw [Finset.prod_insert ha_erase]
      _ = (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
              rw [Finset.prod_mul_distrib]
  calc
    (∏ p ∈ insert a t, ∏ q ∈ (insert a t).erase p, F q p)
        = (∏ q ∈ t, F q a) * (∏ p ∈ t, ∏ q ∈ (insert a t).erase p, F q p) := by
            rw [Finset.prod_insert ha]
            rw [Finset.erase_insert ha]
    _ = (∏ q ∈ t, F q a) * ((∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p)) := by
            rw [hinner]
    _ = (∏ q ∈ t, F q a) * (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
            rw [mul_assoc]
-- simp.AI include end: ordered_pair_product_insert_decomp

-- simp.AI include begin: jacobiSym_pair_factor_indicator sha256=960773162fd74370d3f4d2a2c3bce928b32f41e158ec9d4c9a01f25ad5b49a9b
-- simp.AI include begin: jacobiSym_pair_reciprocity sha256=1c84dbc2f4c775b496b5ee9fc5417954ae517620c765929c04b359e0ffc8b076
theorem jacobiSym_pair_reciprocity
    (p a : ℕ) (hp : Nat.Prime p) (ha : Nat.Prime a)
    (hpa : p ≠ 2) (ha2 : a ≠ 2) (hne : p ≠ a) :
    jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p
      = (-1 : ℤ) ^ (p / 2 * (a / 2)) := by
  haveI hpF : Fact (Nat.Prime p) := ⟨hp⟩
  haveI haF : Fact (Nat.Prime a) := ⟨ha⟩
  have hrec : legendreSym a (p : ℤ) * legendreSym p (a : ℤ)
      = (-1 : ℤ) ^ (p / 2 * (a / 2)) :=
    legendreSym.quadratic_reciprocity (p := p) (q := a) hpa ha2 hne
  have h1 : legendreSym a (p : ℤ) = jacobiSym (p : ℤ) a :=
    jacobiSym.legendreSym.to_jacobiSym a (p : ℤ)
  have h2 : legendreSym p (a : ℤ) = jacobiSym (a : ℤ) p :=
    jacobiSym.legendreSym.to_jacobiSym p (a : ℤ)
  rw [h1, h2] at hrec
  exact hrec
-- simp.AI include end: jacobiSym_pair_reciprocity

-- simp.AI include begin: neg_one_pow_half_mul_half sha256=08cc6e91afefbe622683909c15a4b45925c8ff65951c1707e2b471a584b768b2
theorem neg_one_pow_half_mul_half
    (p a : ℕ) (hp : p % 4 = 1 ∨ p % 4 = 3)
    (ha : a % 4 = 1 ∨ a % 4 = 3) :
    (-1 : ℤ) ^ (p / 2 * (a / 2)) =
      if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1 := by
  rcases hp with hp | hp <;> rcases ha with ha | ha
  · have hp2 : p / 2 = 2 * (p / 4) := by omega
    have ha2 : a / 2 = 2 * (a / 4) := by omega
    have he : Even (p / 2 * (a / 2)) := by
      refine ⟨2 * (p / 4) * (a / 4), ?_⟩
      rw [hp2, ha2]
      ring
    rw [he.neg_one_pow]
    simp [hp, ha]
  · have hp2 : p / 2 = 2 * (p / 4) := by omega
    have ha2 : a / 2 = 2 * (a / 4) + 1 := by omega
    have he : Even (p / 2 * (a / 2)) := by
      refine ⟨(p / 4) * (2 * (a / 4) + 1), ?_⟩
      rw [hp2, ha2]
      ring
    rw [he.neg_one_pow]
    simp [hp, ha]
  · have hp2 : p / 2 = 2 * (p / 4) + 1 := by omega
    have ha2 : a / 2 = 2 * (a / 4) := by omega
    have he : Even (p / 2 * (a / 2)) := by
      refine ⟨(2 * (p / 4) + 1) * (a / 4), ?_⟩
      rw [hp2, ha2]
      ring
    rw [he.neg_one_pow]
    simp [hp, ha]
  · have hp2 : p / 2 = 2 * (p / 4) + 1 := by omega
    have ha2 : a / 2 = 2 * (a / 4) + 1 := by omega
    have ho : Odd (p / 2 * (a / 2)) := by
      refine ⟨2 * (p / 4) * (a / 4) + (p / 4) + (a / 4), ?_⟩
      rw [hp2, ha2]
      ring
    rw [ho.neg_one_pow]
    simp [hp, ha]
-- simp.AI include end: neg_one_pow_half_mul_half

theorem jacobiSym_pair_factor_indicator
    (p a : ℕ) (hp : Nat.Prime p) (ha : Nat.Prime a)
    (hpa : p ≠ 2) (ha2 : a ≠ 2) (hne : p ≠ a) :
    jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p
      = if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1 := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hodd : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).2 hpa
    exact Nat.odd_mod_four_iff.mp hodd
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by
    have hodd : a % 2 = 1 := (ha.mod_two_eq_one_iff_ne_two).2 ha2
    exact Nat.odd_mod_four_iff.mp hodd
  rw [jacobiSym_pair_reciprocity p a hp ha hpa ha2 hne]
  exact neg_one_pow_half_mul_half p a hp4 ha4
-- simp.AI include end: jacobiSym_pair_factor_indicator

theorem ordered_pair_jacobi_product_eq_sign
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hodd : ∀ p ∈ S, p ≠ 2) :
    (∏ p ∈ S, ∏ q ∈ S.erase p, jacobiSym (q : ℤ) p)
      = (-1 : ℤ) ^ Nat.choose ((S.filter (fun p => p % 4 = 3)).card) 2 := by
  classical
  revert hprime hodd
  induction S using Finset.induction_on with
  | empty =>
      intro hprime hodd
      simp
  | insert a t ha ih =>
      intro hprime hodd
      have ha_prime : Nat.Prime a := hprime a (Finset.mem_insert_self a t)
      have ha_odd : a ≠ 2 := hodd a (Finset.mem_insert_self a t)
      have ht_prime : ∀ p ∈ t, Nat.Prime p := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
      have ht_odd : ∀ p ∈ t, p ≠ 2 := fun p hp => hodd p (Finset.mem_insert_of_mem hp)
      have hIH := ih ht_prime ht_odd
      have hpair :
          (∏ p ∈ t, jacobiSym (p : ℤ) a) * (∏ p ∈ t, jacobiSym (a : ℤ) p)
            = (-1 : ℤ) ^ (if a % 4 = 3 then (t.filter (fun p => p % 4 = 3)).card else 0) := by
        have hfactor :
            (∏ p ∈ t, (jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p))
              = (∏ p ∈ t, (if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1)) := by
          refine Finset.prod_congr rfl ?_
          intro p hp
          have hp_ne_a : p ≠ a := by
            intro h
            apply ha
            rw [← h]
            exact hp
          exact jacobiSym_pair_factor_indicator p a (ht_prime p hp) ha_prime (ht_odd p hp) ha_odd hp_ne_a
        calc
          (∏ p ∈ t, jacobiSym (p : ℤ) a) * (∏ p ∈ t, jacobiSym (a : ℤ) p)
              = (∏ p ∈ t, (jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p)) := by
                  rw [Finset.prod_mul_distrib]
          _ = (∏ p ∈ t, (if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1)) := hfactor
          _ = (-1 : ℤ) ^ (if a % 4 = 3 then (t.filter (fun p => p % 4 = 3)).card else 0) := by
              by_cases ha4 : a % 4 = 3
              · have hprod_filter :
                    (∏ p ∈ t, (if p % 4 = 3 then (-1 : ℤ) else 1))
                      = (-1 : ℤ) ^ (t.filter (fun p => p % 4 = 3)).card := by
                  rw [← Finset.prod_filter]
                  rw [Finset.prod_const]
                simpa [ha4] using hprod_filter
              · simp [ha4]
      rw [ordered_pair_product_insert_decomp a t ha (fun q p => jacobiSym (q : ℤ) p)]
      rw [hpair]
      rw [hIH]
      by_cases ha4 : a % 4 = 3
      · have hcnew : ((insert a t).filter (fun p => p % 4 = 3)).card =
            (t.filter (fun p => p % 4 = 3)).card + 1 := by
          rw [Finset.filter_insert]
          simp [ha4, ha]
        have hchoose :
            Nat.choose ((t.filter (fun p => p % 4 = 3)).card + 1) 2
              = (t.filter (fun p => p % 4 = 3)).card
                + Nat.choose ((t.filter (fun p => p % 4 = 3)).card) 2 := by
          simpa [Nat.choose_one_right] using
            Nat.choose_succ_succ ((t.filter (fun p => p % 4 = 3)).card) 1
        rw [hcnew, if_pos ha4, hchoose]
        rw [← pow_add]
      · have hcnew : ((insert a t).filter (fun p => p % 4 = 3)).card =
            (t.filter (fun p => p % 4 = 3)).card := by
          rw [Finset.filter_insert]
          simp [ha4]
        rw [hcnew, if_neg ha4]
        simp
