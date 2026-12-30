import Mathlib

theorem odd_branch_q1_eq_three_sufficient (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s)
    (hq : Nat.Prime (10 * s - 3)) :
    ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ r ∈ N.primeFactors, N / r) = M := by
  have hs1 : 1 ≤ s := by
    have h0 : 0 ≤ ∑ p ∈ s.primeFactors, s / p := Nat.zero_le _
    omega
  have hs0 : s ≠ 0 := by omega
  have psq : ∀ {p : ℕ}, Nat.Prime p → Squarefree p := by
    intro p hp
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxp : x ∣ p := dvd_trans (dvd_mul_right x x) hxx
    rcases hp.eq_one_or_self_of_dvd x hxp with h1 | h2
    · exact hx.ne_one h1
    · rw [h2] at hxx
      have hp0 : 0 < p := by have := hp.two_le; omega
      have hle : p * p ≤ p := Nat.le_of_dvd hp0 hxx
      have hle1 : p ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hle) hp0
      have h2p := hp.two_le
      omega
  set q : ℕ := 10 * s - 3 with hqdef
  have hqq : Nat.Prime q := by
    rw [hqdef]
    exact hq
  have hq4 : 10 * s = q + 3 := by omega
  have hq7 : 7 ≤ q := by omega
  have h2 : (2 : ℕ) ∉ s.primeFactors := by
    intro h
    have := hpr 2 h
    norm_num at this
  have h3 : (3 : ℕ) ∉ s.primeFactors := by
    intro h
    have := hpr 3 h
    norm_num at this
  have h5 : (5 : ℕ) ∉ s.primeFactors := by
    intro h
    have := hpr 5 h
    norm_num at this
  have hd2 : ¬ (2 ∣ s) := fun hd => h2 (Nat.Prime.mem_primeFactors Nat.prime_two hd hs0)
  have hd3 : ¬ (3 ∣ s) :=
    fun hd => h3 (Nat.Prime.mem_primeFactors (by norm_num : Nat.Prime 3) hd hs0)
  have hd5 : ¬ (5 ∣ s) :=
    fun hd => h5 (Nat.Prime.mem_primeFactors (by norm_num : Nat.Prime 5) hd hs0)
  have c2 : Nat.Coprime 2 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hd2
  have c5 : Nat.Coprime 5 s := (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr hd5
  have c10 : Nat.Coprime 10 s := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num]
    exact Nat.Coprime.mul_left c2 c5
  have hsq10 : Squarefree 10 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 5)).mpr
      ⟨Nat.squarefree_two, psq (by norm_num : Nat.Prime 5)⟩
  have hsqM : Squarefree (10 * s) := (Nat.squarefree_mul c10).mpr ⟨hsq10, hsq⟩
  have c3q : Nat.Coprime 3 q :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr (by
      intro hdvd
      have h10s : 3 ∣ 10 * s := by
        rw [hq4]
        exact dvd_add hdvd (dvd_refl 3)
      rcases ((by norm_num : Nat.Prime 3).dvd_mul).mp h10s with hh | hh
      · norm_num at hh
      · exact hd3 hh)
  have hsqN : Squarefree (3 * q) :=
    (Nat.squarefree_mul c3q).mpr ⟨psq (by norm_num : Nat.Prime 3), psq hqq⟩
  have hpfM : (10 * s).primeFactors = insert 2 (insert 5 s.primeFactors) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨hpp, hpd, -⟩ := hp
      have h10s : (10 : ℕ) * s = 2 * (5 * s) := by ring
      rw [h10s] at hpd
      rcases hpp.dvd_mul.mp hpd with hh | hh
      · rcases Nat.prime_two.eq_one_or_self_of_dvd p hh with h1 | h2'
        · have := hpp.two_le; omega
        · left; exact h2'
      · rcases hpp.dvd_mul.mp hh with hh' | hh'
        · rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p hh' with h1 | h2'
          · have := hpp.two_le; omega
          · right; left; exact h2'
        · right; right
          rw [Nat.mem_primeFactors]
          exact ⟨hpp, hh', hs0⟩
    · intro hp
      rw [Nat.mem_primeFactors]
      refine ⟨?_, ?_, by omega⟩
      · rcases hp with h | h | h
        · rw [h]; exact Nat.prime_two
        · rw [h]; exact (by norm_num : Nat.Prime 5)
        · exact (Nat.mem_primeFactors.mp h).1
      · rcases hp with h | h | h
        · rw [h]; exact ⟨5 * s, by ring⟩
        · rw [h]; exact ⟨2 * s, by ring⟩
        · have hp' := (Nat.mem_primeFactors.mp h).2.1
          obtain ⟨k, hk⟩ := hp'
          exact ⟨10 * k, by rw [hk]; ring⟩
  have hsum10 : ∑ p ∈ s.primeFactors, (10 * s) / p = 10 * ∑ p ∈ s.primeFactors, s / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_dvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hmul := Nat.mul_div_cancel' hp_dvd
    have key : 10 * s = p * (10 * (s / p)) := by
      calc 10 * s = 10 * (p * (s / p)) := by rw [hmul]
        _ = p * (10 * (s / p)) := by ring
    rw [key, Nat.mul_div_cancel_left (10 * (s / p)) hp_pos]
  have hsumM : ∑ p ∈ (10 * s).primeFactors, (10 * s) / p = 30 * s - 9 := by
    rw [hpfM]
    rw [Finset.sum_insert (by
      simp only [Finset.mem_insert]
      rintro (h | h)
      · norm_num at h
      · exact h2 h)]
    rw [Finset.sum_insert h5]
    have e2 : (10 * s) / 2 = 5 * s := by
      rw [show (10 : ℕ) * s = 2 * (5 * s) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    have e5 : (10 * s) / 5 = 2 * s := by
      rw [show (10 : ℕ) * s = 5 * (2 * s) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [e2, e5, hsum10]
    omega
  have hpfN : (3 * q).primeFactors = insert 3 {q} := by
    have hq0 : q ≠ 0 := by omega
    rw [Nat.primeFactors_mul (by norm_num) hq0,
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3), Nat.Prime.primeFactors hqq,
      Finset.singleton_union]
  have hsumN : ∑ r ∈ (3 * q).primeFactors, (3 * q) / r = 10 * s := by
    rw [hpfN, Finset.sum_insert (by
      simp only [Finset.mem_singleton]
      omega), Finset.sum_singleton]
    have e1 : (3 * q) / 3 = q := Nat.mul_div_cancel_left q (by norm_num)
    have e2 : (3 * q) / q = 3 := by
      have hqpos : 0 < q := by have := hq7; omega
      calc (3 * q) / q = (q * 3) / q := by rw [Nat.mul_comm 3 q]
        _ = 3 := Nat.mul_div_cancel_left 3 hqpos
    rw [e1, e2]
    omega
  refine ⟨10 * s, 3 * q, by omega, by omega, ?_, hsqM, hsqN, ?_, ?_⟩
  · refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr (by
        intro hd
        rcases ((by norm_num : Nat.Prime 3).dvd_mul).mp hd with hh | hh
        · norm_num at hh
        · exact hd3 hh)
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
      have hgd : Nat.gcd q (10 * s) ∣ q := Nat.gcd_dvd_left q (10 * s)
      rcases hqq.eq_one_or_self_of_dvd _ hgd with h1 | hqeq
      · exact h1
      · exfalso
        have hdq : q ∣ 10 * s := by
          rw [← hqeq]
          exact Nat.gcd_dvd_right q (10 * s)
        have hsub : 10 * s - q = 3 := by omega
        have hd3q : q ∣ 3 := by
          have h := Nat.dvd_sub hdq (dvd_refl q)
          rwa [hsub] at h
        have hle := Nat.le_of_dvd (by norm_num : 0 < 3) hd3q
        omega
  · rw [hsumM]
    omega
  · exact hsumN
