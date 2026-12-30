import Mathlib

-- target: odd_cycle_giuga_half_is_prime (dependency sources included below)

-- simp.AI include begin: odd_cycle_even_side_bound_and_equality sha256=1cf2436b1fc9d3c2bf735de07346fc7c607eccf5b5e00558206164e8ecada7e1
theorem deriv_split_prime_factor (A p : ℕ) (hA : 2 ≤ A) (hsq : Squarefree A)
    (hp : p ∈ A.primeFactors) :
    (∑ q ∈ A.primeFactors, A / q)
      = A / p + p * (∑ t ∈ (A / p).primeFactors, (A / p) / t) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ A := (Nat.mem_primeFactors.mp hp).2.1
  have hAeq : A = p * (A / p) := (Nat.mul_div_cancel' hp_dvd).symm
  have hcop : Nat.Coprime p (A / p) := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hd
    have h2 : p * p ∣ A := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left p hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p) hp_prime h2
  have hq0 : A / p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hAeq
    omega
  have hpf : A.primeFactors = {p} ∪ (A / p).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hp_prime.ne_zero hq0]
    rw [hp_prime.primeFactors]
  have hdisj : Disjoint ({p} : Finset ℕ) (A / p).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hp_prime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hterm : ∀ q ∈ (A / p).primeFactors, A / q = p * ((A / p) / q) := by
    intro q hq
    have hle : q ∣ A / p := (Nat.mem_primeFactors.mp hq).2.1
    conv_lhs => rw [hAeq]
    exact Nat.mul_div_assoc p hle
  rw [hpf, Finset.sum_union hdisj, Finset.sum_congr rfl hterm, Finset.mul_sum]
  rw [Finset.sum_singleton]

theorem odd_cycle_even_side_bound_and_equality (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hodd : Odd M) (heven : Even N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    N ≤ 2 * M - 4 ∧
      (N = 2 * M - 4 → (∑ t ∈ (N / 2).primeFactors, (N / 2) / t) = 1) := by
  obtain ⟨k, hk⟩ := heven
  have h2dvd : (2 : ℕ) ∣ N := ⟨k, by rw [hk]; ring⟩
  have hN0 : N ≠ 0 := by omega
  have h2mem : (2 : ℕ) ∈ N.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, hN0⟩
  have hsplit := deriv_split_prime_factor N 2 hN hsqN h2mem
  rw [hNM] at hsplit
  have hN2 : 2 * (N / 2) = N := Nat.mul_div_cancel' h2dvd
  have hKne : N / 2 ≠ 1 := by
    intro hKeq
    have hNeq : N = 2 := by
      rw [← hN2, hKeq]
    have hpf2 : N.primeFactors = {2} := by
      ext x
      rw [hNeq, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hpx, hdx, _⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp hdx with h | h
        · rw [h] at hpx
          exact absurd hpx.two_le (by omega)
        · exact h
      · rintro rfl
        exact ⟨Nat.prime_two, dvd_refl 2, by omega⟩
    have hM1 : M = 1 := by
      rw [← hNM, hpf2, hNeq, Finset.sum_singleton]
    omega
  have hKpos : 0 < N / 2 := by omega
  obtain ⟨t, htprime, htdvd⟩ := Nat.exists_prime_and_dvd hKne
  have htmem : t ∈ (N / 2).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨htprime, htdvd, hKpos.ne'⟩
  have hS1 : 1 ≤ (∑ s ∈ (N / 2).primeFactors, (N / 2) / s) := by
    have hle : (N / 2) / t ≤ (∑ s ∈ (N / 2).primeFactors, (N / 2) / s) :=
      Finset.single_le_sum (f := fun s => (N / 2) / s) (fun i _ => Nat.zero_le _) htmem
    have hpos : 0 < (N / 2) / t := Nat.div_pos (Nat.le_of_dvd hKpos htdvd) htprime.pos
    omega
  have hNle : N ≤ 2 * M - 4 := by
    have h1 : N / 2 ≤ M - 2 := by omega
    omega
  refine ⟨hNle, fun hEq => ?_⟩
  have h1 : 2 * M = 2 * (N / 2) + 4 * (∑ s ∈ (N / 2).primeFactors, (N / 2) / s) := by
    rw [hsplit]
    ring
  have h2 : 2 * M = N + 4 := by omega
  have h3 : N = 2 * (N / 2) := hN2.symm
  omega
-- simp.AI include end: odd_cycle_even_side_bound_and_equality

theorem odd_cycle_giuga_half_is_prime (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hodd : Odd M) (heven : Even N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hEq : N = 2 * M - 4) :
    Nat.Prime (N / 2) ∧ M = N / 2 + 2 := by
  obtain ⟨-, hbound⟩ :=
    odd_cycle_even_side_bound_and_equality M N hM hN hsqM hsqN hodd heven hMN hNM
  have hKsum : (∑ t ∈ (N / 2).primeFactors, (N / 2) / t) = 1 := hbound hEq
  obtain ⟨k, hk⟩ := heven
  have h2dvd : (2 : ℕ) ∣ N := ⟨k, by rw [hk]; ring⟩
  have hN2 : 2 * (N / 2) = N := Nat.mul_div_cancel' h2dvd
  have hN0 : N ≠ 0 := by omega
  have h2mem : (2 : ℕ) ∈ N.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, hN0⟩
  have hsplit := deriv_split_prime_factor N 2 hN hsqN h2mem
  rw [hNM] at hsplit
  have hM2 : M = N / 2 + 2 := by
    rw [hsplit, hKsum]
  have hKpos : 0 < N / 2 := by omega
  have hsqK : Squarefree (N / 2) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hdvd : N / 2 ∣ N := ⟨2, by rw [mul_comm]; exact hN2.symm⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsqN p) hp (dvd_trans hpp hdvd)
  have hcardle : (N / 2).primeFactors.card ≤ 1 := by
    by_contra hcon
    have h2c : 1 < (N / 2).primeFactors.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2c
    have hap : a.Prime := (Nat.mem_primeFactors.mp ha).1
    have had : a ∣ N / 2 := (Nat.mem_primeFactors.mp ha).2.1
    have hbp : b.Prime := (Nat.mem_primeFactors.mp hb).1
    have hbd : b ∣ N / 2 := (Nat.mem_primeFactors.mp hb).2.1
    have hcop : Nat.Coprime a b := (Nat.coprime_primes hap hbp).mpr hab
    have hmul : a * b ∣ N / 2 := hcop.mul_dvd_of_dvd_of_dvd had hbd
    have hle1 : b ≤ (N / 2) / a := by
      rw [Nat.le_div_iff_mul_le hap.pos, mul_comm b a]
      exact Nat.le_of_dvd hKpos hmul
    have hle2 : a ≤ (N / 2) / b := by
      rw [Nat.le_div_iff_mul_le hbp.pos]
      exact Nat.le_of_dvd hKpos hmul
    have hsub : ({a, b} : Finset ℕ) ⊆ (N / 2).primeFactors := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hsum2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le ((N / 2) / x))
    rw [Finset.sum_pair hab] at hsum2
    have hab5 : 5 ≤ a + b := by
      rcases eq_or_lt_of_le hap.two_le with h | h
      · have hb3 : 3 ≤ b := by
          have hb2 := hbp.two_le
          have hne : b ≠ 2 := fun hb' => hab (h.symm.trans hb'.symm)
          omega
        omega
      · have hb2 := hbp.two_le
        omega
    omega
  have hcardne : (N / 2).primeFactors.card ≠ 0 := by
    intro h0
    have hempty : (N / 2).primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [hempty, Finset.sum_empty] at hKsum
    omega
  have hcard1 : (N / 2).primeFactors.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
  have hpmem : p ∈ (N / 2).primeFactors := by
    rw [hp]
    simp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hKp : N / 2 = p := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsqK
    rw [hp, Finset.prod_singleton] at hprod
    omega
  exact ⟨by rw [hKp]; exact hpprime, hM2⟩
