import Mathlib

-- simp.AI include begin: cycle_oriented_even_side_half_sum sha256=2038b78fc04f91199cc765d2a02302ef8d734a0a9f4ea27eff39ee15505e6620
-- simp.AI include begin: deriv_prime_eq_one sha256=dd5725a36323545dd6aba596e5380bcf8c5f57438446ac55d9cdde1a8ff98f90
theorem deriv_prime_eq_one (p : ℕ) (hp : Nat.Prime p) :
    (∑ q ∈ p.primeFactors, p / q) = 1 := by
  rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos]
-- simp.AI include end: deriv_prime_eq_one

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

-- simp.AI include begin: deriv_two_mul sha256=51f87881c9be02b40a706b18fec4e9d98da590b0a53b260ba6e068fe46244402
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

theorem cycle_oriented_even_side_half_sum (M N m : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hlt : M < N) (hm : M = 2 * m) (hodd : Odd m) :
    (1 / 2 : ℚ) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
  have hmpos : 0 < m := by omega
  have hm2 : 2 ≤ m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    have hM2 : M = 2 := by omega
    have hval : (∑ p ∈ M.primeFactors, M / p) = 1 := by
      rw [hM2]
      exact deriv_prime_eq_one 2 Nat.prime_two
    have hN1 : N = 1 := by rw [← hMN, hval]
    omega
  have hsqm : Squarefree m :=
    Squarefree.squarefree_of_dvd (x := m) (y := M) ⟨2, by rw [hm]; ring⟩ hsqM
  set S : ℕ := ∑ q ∈ m.primeFactors, m / q with hSdef
  have hdt : (∑ q ∈ (2 * m).primeFactors, (2 * m) / q) = m + 2 * S := by
    have h := deriv_two_mul m hm2 hodd hsqm
    rw [hSdef]
    exact h
  have hMN2 : (∑ p ∈ (2 * m).primeFactors, (2 * m) / p) = N := by
    rw [← hm]
    exact hMN
  have hNs : N = m + 2 * S := by
    rw [← hMN2]
    exact hdt
  have hSgt : m < 2 * S := by omega
  have hform : (∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) = (S : ℚ) / m := by
    have h := inv_sum_eq_div m hm2 hsqm
    rw [hSdef]
    exact h
  rw [hform, lt_div_iff₀ (by exact_mod_cast hmpos : (0 : ℚ) < (m : ℚ))]
  have hcast : (m : ℚ) < 2 * (S : ℚ) := by exact_mod_cast hSgt
  linarith
-- simp.AI include end: cycle_oriented_even_side_half_sum

theorem cycle_oriented_even_m_card_ge_two (M N m : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hlt : M < N) (hm : M = 2 * m) (hodd : Odd m) :
    2 ≤ m.primeFactors.card := by
  have hsum := cycle_oriented_even_side_half_sum M N m hM hN hsqM hsqN hMN hNM hlt hm hodd
  by_contra hc
  have hle : m.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have he : m.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [he] at hsum
    simp at hsum
    linarith
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [ha] at hsum
    have hsum' : (1 / 2 : ℚ) < (a : ℚ)⁻¹ := by simpa using hsum
    have hamem : a ∈ m.primeFactors := by rw [ha]; simp
    have hap : Nat.Prime a := Nat.prime_of_mem_primeFactors hamem
    have hadvd : a ∣ m := Nat.dvd_of_mem_primeFactors hamem
    have hane : a ≠ 2 := by
      intro h2
      rw [h2] at hadvd
      obtain ⟨j, hj⟩ := hadvd
      rcases hodd with ⟨k, hk⟩
      omega
    have ha3 : 3 ≤ a := by
      have := hap.two_le
      omega
    have hbound : (a : ℚ)⁻¹ ≤ (1 / 3 : ℚ) := by
      rw [inv_eq_one_div]
      have h3le : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
      have h := one_div_le_one_div_of_le (show (0 : ℚ) < 3 by norm_num) h3le
      simpa using h
    linarith
