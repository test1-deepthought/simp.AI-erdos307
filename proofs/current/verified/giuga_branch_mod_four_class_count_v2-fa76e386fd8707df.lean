private lemma sum_mod_four_map_aux (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ s, f x % 4 = 1 ∨ f x % 4 = 3) :
    (∑ x ∈ s, f x) % 4
      = (s.card + 2 * (s.filter (fun x => f x % 4 = 3)).card) % 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha' : f a % 4 = 1 ∨ f a % 4 = 3 := h a (Finset.mem_insert_self a s)
      have hs : ∀ x ∈ s, f x % 4 = 1 ∨ f x % 4 = 3 :=
        fun x hx => h x (Finset.mem_insert_of_mem hx)
      have h2 := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.filter_insert]
      split_ifs with key
      · have hnotin : a ∉ Finset.filter (fun x => f x % 4 = 3) s := by
          simp only [Finset.mem_filter]
          intro hc
          exact ha hc.1
        rw [Finset.card_insert_of_notMem hnotin]
        omega
      · omega

theorem giuga_branch_mod_four_class_count_v2 (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.card
      + 2 * (M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card) % 4 = 2 := by
  have hterm : ∀ p ∈ M.primeFactors, M / p % 4 = 1 ∨ M / p % 4 = 3 := by
    intro p hp
    have hodd1 : Odd (M / p) :=
      Odd.of_dvd_nat hodd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
    have h2 : (M / p) % 2 = 1 := Nat.odd_iff.mp hodd1
    have hlt : (M / p) % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  have haux := sum_mod_four_map_aux M.primeFactors (fun q : ℕ => M / q) hterm
  have hrhs : (2 * M - 4) % 4 = 2 := by
    have hm : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  rw [← haux, h, hrhs]
