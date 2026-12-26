import Mathlib

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

-- simp.AI include begin: even_side_partner_parity sha256=e390840bdf3c7ada9e2b0a058bf7c3aa79c1ff04fead3b65c05a00f76ebc1aa9
-- simp.AI include begin: even_derivative_of_odd_has_even_factor_count sha256=038d99e6b5d9030a4d19799f8537760435a6cf2f48db3cc7304a3c1afc70e221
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

theorem even_derivative_of_odd_has_even_factor_count (M N : ℕ) (hN : Odd N)
    (hEvenM : Even M) (hNM : M = ∑ q ∈ N.primeFactors, N / q) :
    Even N.primeFactors.card := by
  have hnotOddM : ¬ Odd M := by
    rintro ⟨k, hk⟩
    rcases hEvenM with ⟨t, ht⟩
    omega
  have hcardNotOdd : ¬ Odd N.primeFactors.card := by
    intro hc
    have hsumOdd : Odd (∑ q ∈ N.primeFactors, N / q) :=
      (odd_sum_div_odd_iff_card N hN).mpr hc
    exact hnotOddM (by simpa [hNM] using hsumOdd)
  exact Nat.not_odd_iff_even.mp hcardNotOdd
-- simp.AI include end: even_derivative_of_odd_has_even_factor_count

-- simp.AI include begin: even_card_ge_two_of_card_even sha256=98c103206d4e1fe8f68c98cd2d2da2113620e12986780a2987336132bc6275b0
theorem even_card_ge_two_of_card_even (N : ℕ) (hN : 2 ≤ N) (hcard : Even N.primeFactors.card) : 2 ≤ N.primeFactors.card := by
  have hpos : 0 < N.primeFactors.card := by
    apply Finset.card_pos.mpr
    exact Nat.exists_prime_and_dvd (by omega : N ≠ 1) |> fun ⟨p, hp, hpd⟩ => ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  rcases hcard with ⟨k, hk⟩
  omega
-- simp.AI include end: even_card_ge_two_of_card_even

-- simp.AI include begin: even_side_derivative_odd_clean sha256=42d502a94172523e3f06eeaa410c2f38d26d921cf6aa26fbf845a8be085f8d5a
-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem deriv_mul_coprime (a b : ℕ) (h : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hsa : Squarefree a) (hsb : Squarefree b) :
    (∑ p ∈ (a * b).primeFactors, (a * b) / p)
      = a * (∑ q ∈ b.primeFactors, b / q) + b * (∑ p ∈ a.primeFactors, a / p) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hdisj : Disjoint a.primeFactors b.primeFactors := h.disjoint_primeFactors
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  have h1 : ∑ q ∈ a.primeFactors, (a * b) / q
      = b * ∑ p ∈ a.primeFactors, a / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    have hstep : a * b / q = b * (a / q) := by
      rw [mul_comm a b, Nat.mul_div_assoc _ hqd]
    rw [hstep, mul_comm]
  have h2 : ∑ q ∈ b.primeFactors, (a * b) / q
      = a * ∑ q ∈ b.primeFactors, b / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqd : q ∣ b := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.mul_div_assoc _ hqd]
  rw [hpf, Finset.sum_union hdisj, h1, h2]
  ring
-- simp.AI include end: deriv_mul_coprime

-- simp.AI include begin: deriv_two_mul sha256=51f87881c9be02b40a706b18fec4e9d98da590b0a53b260ba6e068fe46244402
theorem deriv_two_mul (a : ℕ) (ha : 2 ≤ a) (hodd : Odd a) (hsa : Squarefree a) :
    (∑ q ∈ (2 * a).primeFactors, (2 * a) / q) = a + 2 * (∑ q ∈ a.primeFactors, a / q) := by
  have hcop : Nat.Coprime 2 a := Nat.coprime_two_left.mpr hodd
  have hsq2 : Squarefree 2 := Nat.squarefree_two
  have h2 : (2 : ℕ).primeFactors = {2} := by
    simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) Nat.prime_two
  have h := deriv_mul_coprime 2 a hcop (le_refl 2) ha hsq2 hsa
  rw [h, h2]
  simp
  ring
-- simp.AI include end: deriv_two_mul

theorem even_side_derivative_odd_clean (M : ℕ) (hM : 2 ≤ M) (hEven : Even M)
    (hsq : Squarefree M) : Odd (∑ p ∈ M.primeFactors, M / p) := by
  obtain ⟨u, hu⟩ := hEven
  have ha : M = 2 * u := by omega
  have huodd : Odd u := by
    rcases Nat.even_or_odd u with he | ho
    · exfalso
      obtain ⟨b, hb⟩ := he
      have h4 : 2 * 2 ∣ M := ⟨b, by omega⟩
      have h2 := hsq 2 h4
      simp at h2
    · exact ho
  have hsa : Squarefree u := by
    intro x hx
    have hd : u ∣ M := ⟨2, by rw [ha]; ring⟩
    exact hsq x (dvd_trans hx hd)
  obtain ⟨k, hk⟩ := huodd
  rcases eq_or_ne k 0 with hk0 | hk0
  · have ha1 : u = 1 := by omega
    have hM2 : M = 2 := by omega
    rw [hM2]
    have hpf2 : (2 : ℕ).primeFactors = {2} := by
      simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) Nat.prime_two
    rw [hpf2]
    norm_num
  · have ha2 : 2 ≤ u := by omega
    rw [ha, deriv_two_mul u ha2 ⟨k, hk⟩ hsa]
    exact ⟨k + (∑ q ∈ u.primeFactors, u / q), by omega⟩
-- simp.AI include end: even_side_derivative_odd_clean

theorem even_side_partner_parity (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hEvenM : 2 ∣ M) : Odd N ∧ Even N.primeFactors.card ∧ 2 ≤ N.primeFactors.card := by
  obtain ⟨k, hk⟩ := hEvenM
  have hEven : Even M := ⟨k, by omega⟩
  have hoddN : Odd N := by
    rw [← hMN]
    exact even_side_derivative_odd_clean M hM hEven hsqM
  have hcard : Even N.primeFactors.card :=
    even_derivative_of_odd_has_even_factor_count M N hoddN hEven hNM.symm
  exact ⟨hoddN, hcard, even_card_ge_two_of_card_even N hN hcard⟩
-- simp.AI include end: even_side_partner_parity

theorem parity_even_side_envelope_step_v2 (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hEvenM : 2 ∣ M) (hlt : N < M) :
    (1 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ ∧ Even N.primeFactors.card
      ∧ 2 ≤ N.primeFactors.card := by
  obtain ⟨_hodd, hcard, hge⟩ := even_side_partner_parity M N hM hN hsqM hMN hNM hEvenM
  refine ⟨?_, hcard, hge⟩
  have hS : ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ = (M : ℚ) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN hsqN, hNM]
  rw [hS]
  have hpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hltq : (N : ℚ) < (M : ℚ) := by exact_mod_cast hlt
  exact (one_lt_div hpos).mpr hltq
