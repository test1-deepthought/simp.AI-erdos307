
theorem cycle_quad_congruence_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardM : M.primeFactors.card = 4) :
    ∃ a b c d : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ Nat.Prime d ∧
      a < b ∧ b < c ∧ c < d ∧ M = a * b * c * d := by
  set l := M.primeFactors.sort (· ≤ ·) with hldef
  have hlen : l.length = 4 := by
    rw [hldef, Finset.length_sort]; exact hcardM
  have hnd : l.Nodup := by
    rw [hldef]; exact Finset.sort_nodup M.primeFactors (· ≤ ·)
  have hpw : List.Pairwise (· ≤ ·) l := by
    rw [hldef]; exact Finset.pairwise_sort M.primeFactors (· ≤ ·)
  obtain ⟨a, b, c, d, hl⟩ : ∃ a b c d : ℕ, l = [a, b, c, d] := by
    rcases l with _ | ⟨a, l1⟩
    · simp at hlen
    rcases l1 with _ | ⟨b, l2⟩
    · simp at hlen
    rcases l2 with _ | ⟨c, l3⟩
    · simp at hlen
    rcases l3 with _ | ⟨d, l4⟩
    · simp at hlen
    rcases l4 with _ | ⟨e, l5⟩
    · exact ⟨a, b, c, d, rfl⟩
    · simp at hlen
  have hmema : a ∈ M.primeFactors := by
    have h : a ∈ M.primeFactors.sort (· ≤ ·) := by rw [← hldef, hl]; simp
    exact (Finset.mem_sort (r := (· ≤ ·))).mp h
  have hmemb : b ∈ M.primeFactors := by
    have h : b ∈ M.primeFactors.sort (· ≤ ·) := by rw [← hldef, hl]; simp
    exact (Finset.mem_sort (r := (· ≤ ·))).mp h
  have hmemc : c ∈ M.primeFactors := by
    have h : c ∈ M.primeFactors.sort (· ≤ ·) := by rw [← hldef, hl]; simp
    exact (Finset.mem_sort (r := (· ≤ ·))).mp h
  have hmemd : d ∈ M.primeFactors := by
    have h : d ∈ M.primeFactors.sort (· ≤ ·) := by rw [← hldef, hl]; simp
    exact (Finset.mem_sort (r := (· ≤ ·))).mp h
  have hpa : Nat.Prime a := Nat.prime_of_mem_primeFactors hmema
  have hpb : Nat.Prime b := Nat.prime_of_mem_primeFactors hmemb
  have hpc : Nat.Prime c := Nat.prime_of_mem_primeFactors hmemc
  have hpd : Nat.Prime d := Nat.prime_of_mem_primeFactors hmemd
  have hpw' : List.Pairwise (· ≤ ·) [a, b, c, d] := hl ▸ hpw
  have hnd' : ([a, b, c, d] : List ℕ).Nodup := hl ▸ hnd
  have hab_le : a ≤ b := by
    have h := hpw'
    rw [List.pairwise_cons] at h
    exact h.1 b (by simp)
  have hbc_le : b ≤ c := by
    have h := hpw'
    rw [List.pairwise_cons, List.pairwise_cons] at h
    exact h.2.1 c (by simp)
  have hcd_le : c ≤ d := by
    have h := hpw'
    rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at h
    exact h.2.2.1 d (by simp)
  have hab_ne : a ≠ b := by
    have h := hnd'
    rw [List.nodup_cons] at h
    intro he; exact h.1 (by simp [he])
  have hbc_ne : b ≠ c := by
    have h := hnd'
    rw [List.nodup_cons, List.nodup_cons] at h
    intro he; exact h.2.1 (by simp [he])
  have hcd_ne : c ≠ d := by
    have h := hnd'
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at h
    intro he; exact h.2.2.1 (by simp [he])
  have hab : a < b := lt_of_le_of_ne hab_le hab_ne
  have hbc : b < c := lt_of_le_of_ne hbc_le hbc_ne
  have hcd : c < d := lt_of_le_of_ne hcd_le hcd_ne
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ M.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · rwa [h]
    · rwa [h]
    · rwa [h]
    · rwa [h]
  have h1 : a ∉ ({b, c, d} : Finset ℕ) := by
    intro h; simp at h; omega
  have h2 : b ∉ ({c, d} : Finset ℕ) := by
    intro h; simp at h; omega
  have h3 : c ∉ ({d} : Finset ℕ) := by
    intro h; simp at h; omega
  have hcard4 : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hEq : M.primeFactors = ({a, b, c, d} : Finset ℕ) := by
    exact (Finset.eq_of_subset_of_card_le hsub (by omega : M.primeFactors.card ≤ ({a, b, c, d} : Finset ℕ).card)).symm
  have hprodabcd : ∏ p ∈ ({a, b, c, d} : Finset ℕ), p = a * b * c * d := by
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_singleton]
    ring
  have hprod : M = a * b * c * d := by
    have hp := Nat.prod_primeFactors_of_squarefree hsqM
    rw [hEq, hprodabcd] at hp
    exact hp.symm
  exact ⟨a, b, c, d, hpa, hpb, hpc, hpd, hab, hbc, hcd, hprod⟩
