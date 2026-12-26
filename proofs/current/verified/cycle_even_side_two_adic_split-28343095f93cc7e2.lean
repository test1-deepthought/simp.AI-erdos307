import Mathlib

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

-- simp.AI include begin: even_side_derivative_odd_clean sha256=42d502a94172523e3f06eeaa410c2f38d26d921cf6aa26fbf845a8be085f8d5a
-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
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

-- simp.AI include begin: cycle_even_side_parity_transfer sha256=0976da8eb1c399cb57d03423c8070d712522d19d8c1801a9f00144bcf33c143d
-- simp.AI include begin: deriv_mul_coprime sha256=c1518f038f9de7e4542bf676c8cce4e14347ca696e62723d6dd1b194ace5f518
theorem cycle_even_side_parity_transfer (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (heven : Even M) : Odd N ∧ Even N.primeFactors.card := by
  have hodd : Odd N := by
    rw [← hMN]
    exact even_side_derivative_odd_clean M hM heven hsqM
  exact ⟨hodd, even_derivative_of_odd_has_even_factor_count M N hodd heven hNM.symm⟩
-- simp.AI include end: cycle_even_side_parity_transfer

-- simp.AI include begin: even_deriv_mod4 sha256=bf2dc9f36011ef61700c7a1ea4f0fe60a50a92a96642298f22c085654089f7a5
theorem even_deriv_mod4 (M : ℕ) (hEven : Even M) (hM : Squarefree M) :
    Nat.ModEq 4 (∑ q ∈ M.primeFactors, M / q)
      (M / 2 + 2 * (M.primeFactors.card - 1)) := by
  have hne : M ≠ 0 := Squarefree.ne_zero hM
  rcases hEven with ⟨U, hMU⟩
  have hM2U : M = 2 * U := by omega
  have hnot4 : ¬ (4 ∣ M) := by
    intro h4
    have hsq : (2 : ℕ) * 2 ∣ M := by simpa using h4
    have hunit : IsUnit (2 : ℕ) := hM 2 hsq
    have h2eq : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hunit
    norm_num at h2eq
  have hUodd : Odd U := by
    rw [← Nat.not_even_iff_odd]
    intro hUeven
    rcases hUeven with ⟨V, hUV⟩
    have h4 : 4 ∣ M := by
      exact ⟨V, by omega⟩
    exact hnot4 h4
  have h2dvd : 2 ∣ M := ⟨U, hM2U⟩
  have h2mem : 2 ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, hne⟩
  have hterm : ∀ q ∈ M.primeFactors.erase 2, Nat.ModEq 4 (M / q) 2 := by
    intro q hq
    have hqne : q ≠ 2 := (Finset.mem_erase.mp hq).1
    have hqmem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hqM : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqodd : Odd q := hqprime.odd_of_ne_two hqne
    have hq2U : q ∣ 2 * U := by simpa [hM2U] using hqM
    have hcop : q.Coprime 2 := (Nat.coprime_two_left.mpr hqodd).symm
    have hqU : q ∣ U := hcop.dvd_of_dvd_mul_left hq2U
    have hMq : M / q = 2 * (U / q) := by
      rw [hM2U, Nat.mul_div_assoc 2 hqU]
    have hprod : q * (U / q) = U := Nat.mul_div_cancel' hqU
    have hprododd : Odd (q * (U / q)) := by
      rw [hprod]
      exact hUodd
    have hUqodd : Odd (U / q) := Nat.Odd.of_mul_right hprododd
    rw [hMq]
    rw [Nat.ModEq]
    rcases hUqodd with ⟨k, hk⟩
    omega
  have hsum : Nat.ModEq 4 (∑ q ∈ M.primeFactors.erase 2, M / q)
      (2 * (M.primeFactors.erase 2).card) := by
    have h := Nat.ModEq.sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  rw [← Finset.card_erase_of_mem h2mem]
  rw [← Finset.add_sum_erase M.primeFactors (fun q => M / q) h2mem]
  exact Nat.ModEq.add_left (M / 2) hsum
-- simp.AI include end: even_deriv_mod4

theorem cycle_even_side_two_adic_split (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (heven : Even M) :
    Odd N ∧ Even N.primeFactors.card ∧
      (∑ p ∈ M.primeFactors, M / p) % 4 =
        (M / 2 + 2 * (M.primeFactors.card - 1)) % 4 := by
  have hpar := cycle_even_side_parity_transfer M N hM hN hsqM hsqN hMN hNM heven
  refine ⟨hpar.1, hpar.2, ?_⟩
  simpa [Nat.ModEq] using even_deriv_mod4 M heven hsqM
