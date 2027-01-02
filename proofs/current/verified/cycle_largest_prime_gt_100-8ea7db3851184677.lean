import Mathlib

-- simp.AI include begin: cycle_largest_prime_envelope_direct sha256=a0f44bf19b21521618f4c260d98aecd40c94402a138abbf0db87aca5bc7f35fb
-- simp.AI include begin: cycle_largest_prime_envelope sha256=cd7936dccc1c52b5bb638e7bea2b63a3f31b8ab69a041fb803b16dafb72e35cd
-- simp.AI include begin: cycle_largest_prime_balance sha256=3bff9da7cd21583038b5f2d0e761138d2f595788da3e31c979b895ffa2b23c24
-- simp.AI include begin: cycle_recip_balance_ge sha256=98f240f8123d2f4082c195a3ae40a5e8c7d72cadfc9900eeb44922269a388692
theorem cycle_recip_balance_ge (p d' T e : ℕ) (hp : 1 ≤ p) (hd' : 1 ≤ d')
    (he : e = d' + p * T) (hepos : 0 < e) :
    (2 : ℚ) - 1 / (p : ℚ) ≤ (T : ℚ) / (d' : ℚ) + ((p * d' : ℕ) : ℚ) / (e : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hd0 : (d' : ℚ) ≠ 0 := by exact_mod_cast (show d' ≠ 0 by omega)
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have h1 : ((p * d' : ℕ) : ℚ) = (p : ℚ) * (d' : ℚ) := by push_cast; ring
  have heq : (e : ℚ) = (d' : ℚ) + (p : ℚ) * (T : ℚ) := by exact_mod_cast he
  have hdef : (T : ℚ) / (d' : ℚ) + ((p * d' : ℕ) : ℚ) / (e : ℚ)
      = 2 - 1 / (p : ℚ) + ((e : ℚ) - (p : ℚ) * (d' : ℚ)) ^ 2
          / (((p * d' : ℕ) : ℚ) * (e : ℚ)) := by
    rw [heq, h1]
    have hpd : (p : ℚ) * (d' : ℚ) ≠ 0 := mul_ne_zero hp0 hd0
    have hden : (d' : ℚ) + (p : ℚ) * (T : ℚ) ≠ 0 := by
      have h1' : (0 : ℚ) < (d' : ℚ) := by exact_mod_cast (show 0 < d' by omega)
      have h2' : (0 : ℚ) ≤ (T : ℚ) := by exact_mod_cast (show 0 ≤ T by omega)
      have h3' : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
      have : (0 : ℚ) < (d' : ℚ) + (p : ℚ) * (T : ℚ) := by nlinarith
      exact ne_of_gt this
    field_simp
    ring
  rw [hdef]
  have he1 : (0 : ℚ) < (e : ℚ) := by exact_mod_cast hepos
  have hnat : (0 : ℚ) ≤ ((p * d' : ℕ) : ℚ) := by positivity
  have hsq : (0 : ℚ) ≤ ((e : ℚ) - (p : ℚ) * (d' : ℚ)) ^ 2
      / (((p * d' : ℕ) : ℚ) * (e : ℚ)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hnat (le_of_lt he1))
  linarith
-- simp.AI include end: cycle_recip_balance_ge

-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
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

theorem recip_sum_eq_div_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hM' : Squarefree M) (hN' : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M ∧
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N ∧
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 := by
  have h1 : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hM', hMN]
  have h2 : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN hN', hNM]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hM0 : (M : ℚ) ≠ 0 := by
    have hpos : 0 < M := by omega
    exact_mod_cast hpos.ne'
  have hN0 : (N : ℚ) ≠ 0 := by
    have hpos : 0 < N := by omega
    exact_mod_cast hpos.ne'
  field_simp
-- simp.AI include end: recip_sum_eq_div_of_cycle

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

-- simp.AI include begin: deriv_prime_eq_one sha256=dd5725a36323545dd6aba596e5380bcf8c5f57438446ac55d9cdde1a8ff98f90
theorem deriv_prime_eq_one (p : ℕ) (hp : Nat.Prime p) :
    (∑ q ∈ p.primeFactors, p / q) = 1 := by
  rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos]
-- simp.AI include end: deriv_prime_eq_one

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: recip_sum_eq_deriv_div sha256=ba9767667d74d59c9815adb7cdddf4647c85920a979415979a4fccaedf5c0770
theorem recip_sum_eq_deriv_div (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) : (∑ p ∈ P, (p : ℚ)⁻¹) = ((∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
  have hRpos : 0 < ∏ r ∈ P, r := Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hRne : ((∏ r ∈ P, r : ℕ) : ℚ) ≠ 0 := by
    have h : (∏ r ∈ P, r : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hRpos
    exact_mod_cast h
  have hterm : ∀ p ∈ P, (p : ℚ)⁻¹ = (((∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
    intro p hp
    have hdvd : p ∣ ∏ r ∈ P, r := Finset.dvd_prod_of_mem (fun r => r) hp
    have hpne : (p : ℚ) ≠ 0 := by
      have h : p ≠ 0 := (hP p hp).pos.ne'
      exact_mod_cast h
    have hmul : ((∏ r ∈ P, r : ℕ) : ℚ) = (p : ℚ) * (((∏ r ∈ P, r) / p : ℕ) : ℚ) := by
      have hnat : p * ((∏ r ∈ P, r) / p) = ∏ r ∈ P, r := Nat.mul_div_cancel' hdvd
      calc ((∏ r ∈ P, r : ℕ) : ℚ) = ((p * ((∏ r ∈ P, r) / p) : ℕ) : ℚ) := by rw [hnat]
        _ = (p : ℚ) * (((∏ r ∈ P, r) / p : ℕ) : ℚ) := by push_cast; ring
    rw [eq_div_iff hRne, hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
  calc (∑ p ∈ P, (p : ℚ)⁻¹)
      = ∑ p ∈ P, (((∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) :=
        Finset.sum_congr rfl hterm
    _ = (∑ p ∈ P, (((∏ r ∈ P, r) / p : ℕ) : ℚ)) / ((∏ r ∈ P, r : ℕ) : ℚ) :=
        (Finset.sum_div _ _ _).symm
    _ = ((∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
        congr 1
        push_cast
        rfl
-- simp.AI include end: recip_sum_eq_deriv_div



theorem cycle_largest_prime_balance (M N p d' T : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ q ∈ M.primeFactors, M / q) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hp : Nat.Prime p) (hsqp : Squarefree p)
    (hd' : 2 ≤ d') (hsq' : Squarefree d') (hcop : Nat.Coprime p d')
    (hMform : M = p * d') (hT : T = ∑ r ∈ d'.primeFactors, d' / r) :
    (2 : ℚ) - 1 / (p : ℚ)
      ≤ (∑ r ∈ d'.primeFactors, (r : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : (∑ q ∈ M.primeFactors, M / q) = p * T + d' := by
    rw [hMform]
    rw [deriv_mul_coprime p d' hcop hp2 hd' hsqp hsq', deriv_prime_eq_one p hp, mul_one]
    rw [hT]
  have hNform : N = d' + p * T := by
    rw [← hMN, hsum]; ring
  have hbal := cycle_recip_balance_ge p d' T N (by omega) (by omega) hNform (by omega)
  have hprime : ∀ r ∈ d'.primeFactors, Nat.Prime r :=
    fun r hr => Nat.prime_of_mem_primeFactors hr
  have hrec1 : (∑ r ∈ d'.primeFactors, (r : ℚ)⁻¹) = (T : ℚ) / (d' : ℚ) := by
    have hprod : (∏ r ∈ d'.primeFactors, r) = d' := (prod_primeFactors_squarefree d' hsq').symm
    rw [recip_sum_eq_deriv_div d'.primeFactors hprime, hprod, ← hT]
  have hrec2 : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = ((p * d' : ℕ) : ℚ) / (N : ℚ) := by
    have hc := (recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM).2.1
    rw [hc, hMform]
  rw [hrec1, hrec2]
  exact hbal
-- simp.AI include end: cycle_largest_prime_balance

-- simp.AI include begin: two_side_recip_le_prime_envelope sha256=c38fd6256f5e0449c950ee2fe9f4d4d34ba31e7c33b4b88c2f57a044b453c04b
theorem two_side_recip_le_prime_envelope (A B : Finset ℕ) (hdisj : Disjoint A B)
    (hA : ∀ r ∈ A, Nat.Prime r) (hB : ∀ r ∈ B, Nat.Prime r) (p : ℕ)
    (hlt : ∀ r ∈ A ∪ B, r < p) :
    (∑ r ∈ A, (r : ℚ)⁻¹) + (∑ r ∈ B, (r : ℚ)⁻¹)
      ≤ ∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹ := by
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hlt r hr, ?_⟩
    rcases Finset.mem_union.mp hr with h | h
    · exact hA r h
    · exact hB r h
  · intro r _ _
    positivity
-- simp.AI include end: two_side_recip_le_prime_envelope

theorem cycle_largest_prime_envelope (M N p d' T : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ q ∈ M.primeFactors, M / q) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hp : Nat.Prime p) (hsqp : Squarefree p)
    (hd' : 2 ≤ d') (hsq' : Squarefree d') (hcop : Nat.Coprime p d')
    (hMform : M = p * d') (hT : T = ∑ r ∈ d'.primeFactors, d' / r)
    (hdisj : Disjoint d'.primeFactors N.primeFactors)
    (hlt : ∀ r ∈ d'.primeFactors ∪ N.primeFactors, r < p) :
    (2 : ℚ) - 1 / (p : ℚ) ≤ ∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹ := by
  have hbal := cycle_largest_prime_balance M N p d' T hM hN hsqM hsqN hMN hNM hp hsqp
    hd' hsq' hcop hMform hT
  have hle := two_side_recip_le_prime_envelope d'.primeFactors N.primeFactors hdisj
    (fun r hr => Nat.prime_of_mem_primeFactors hr)
    (fun q hq => Nat.prime_of_mem_primeFactors hq) p hlt
  linarith
-- simp.AI include end: cycle_largest_prime_envelope

-- simp.AI include begin: cycle_d'_primeFactors_disjoint sha256=7fdc5ece671ff99cbaf52af9053072fb93afcd038165893aa1ecc43e15d32210
theorem cycle_d'_primeFactors_disjoint (M N p : ℕ) (hcop : Nat.Coprime M N) (hp : Nat.Prime p) (hpm : p ∣ M) : Disjoint (M / p).primeFactors N.primeFactors := by
  rw [Finset.disjoint_left]
  intro r hr hrN
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ M / p := Nat.dvd_of_mem_primeFactors hr
  have hdiv : M / p ∣ M := ⟨p, (Nat.div_mul_cancel hpm).symm⟩
  have hrdM : r ∣ M := dvd_trans hrdvd hdiv
  have hrdN : r ∣ N := Nat.dvd_of_mem_primeFactors hrN
  have hgcd : r ∣ Nat.gcd M N := Nat.dvd_gcd hrdM hrdN
  rw [hcop.gcd_eq_one] at hgcd
  have h1 : r = 1 := Nat.dvd_one.mp hgcd
  exact (Nat.Prime.ne_one hrprime) h1
-- simp.AI include end: cycle_d'_primeFactors_disjoint

theorem cycle_largest_prime_envelope_direct (M N p d' T : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcopMN : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ q ∈ M.primeFactors, M / q) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hp : Nat.Prime p) (hsqp : Squarefree p) (hd' : 2 ≤ d') (hsq' : Squarefree d') (hcop_pd : Nat.Coprime p d') (hMform : M = p * d') (hT : T = ∑ r ∈ d'.primeFactors, d' / r) (hlt : ∀ r ∈ d'.primeFactors ∪ N.primeFactors, r < p) : (2 : ℚ) - 1 / (p : ℚ) ≤ ∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹ := by
  have hpm : p ∣ M := ⟨d', by rw [hMform, mul_comm]⟩
  have hdisj : Disjoint d'.primeFactors N.primeFactors := by
    have hd'eq : d' = M / p := by rw [hMform, Nat.mul_div_cancel_left d' hp.pos]
    rw [hd'eq]
    exact cycle_d'_primeFactors_disjoint M N p hcopMN hp hpm
  exact cycle_largest_prime_envelope M N p d' T hM hN hsqM hsqN hMN hNM hp hsqp hd' hsq' hcop_pd hMform hT hdisj hlt
-- simp.AI include end: cycle_largest_prime_envelope_direct

-- simp.AI include begin: cycle_largest_prime_envelope sha256=cd7936dccc1c52b5bb638e7bea2b63a3f31b8ab69a041fb803b16dafb72e35cd
-- simp.AI include begin: cycle_largest_prime_balance sha256=3bff9da7cd21583038b5f2d0e761138d2f595788da3e31c979b895ffa2b23c24
-- simp.AI include begin: cycle_recip_balance_ge sha256=98f240f8123d2f4082c195a3ae40a5e8c7d72cadfc9900eeb44922269a388692
-- simp.AI include end: cycle_largest_prime_envelope

theorem cycle_largest_prime_gt_100 (M N p d' T : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcopMN : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ q ∈ M.primeFactors, M / q) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hp : Nat.Prime p) (hsqp : Squarefree p) (hd' : 2 ≤ d') (hsq' : Squarefree d') (hcop_pd : Nat.Coprime p d') (hMform : M = p * d') (hT : T = ∑ r ∈ d'.primeFactors, d' / r) (hlt : ∀ r ∈ d'.primeFactors ∪ N.primeFactors, r < p) : 100 < p := by
  by_contra hcon
  push_neg at hcon
  have henv := cycle_largest_prime_envelope_direct M N p d' T hM hN hcopMN hsqM hsqN hMN hNM hp hsqp hd' hsq' hcop_pd hMform hT hlt
  have hmono : ∀ a b : ℕ, a ≤ b → ∑ r ∈ (Finset.range a).filter Nat.Prime, (r : ℚ)⁻¹ ≤ ∑ r ∈ (Finset.range b).filter Nat.Prime, (r : ℚ)⁻¹ := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨lt_of_lt_of_le hr.1 hab, hr.2⟩
    · intro r _ _
      positivity
  have h100 : ∑ r ∈ (Finset.range 100).filter Nat.Prime, (r : ℚ)⁻¹ < (181 : ℚ) / 100 := by
    norm_num [Finset.sum_filter, Finset.sum_range_succ]
  have hle100 := hmono p 100 hcon
  have hlt : (2 : ℚ) - 1 / (p : ℚ) < 181 / 100 := lt_of_le_of_lt (le_trans henv hle100) h100
  have hp2 : (2 : ℕ) ≤ p := hp.two_le
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have h19 : (19 : ℚ) / 100 < 1 / (p : ℚ) := by linarith
  have hprod : (19 : ℚ) / 100 * (p : ℚ) < 1 := by
    have hmul := mul_lt_mul_of_pos_right h19 hp0
    rw [one_div, inv_mul_cancel₀ (ne_of_gt hp0)] at hmul
    linarith
  have hp_le5 : p ≤ 5 := by
    have hpq : (p : ℚ) < 6 := by linarith
    have : p < 6 := by exact_mod_cast hpq
    omega
  have hS5 : ∑ r ∈ (Finset.range 5).filter Nat.Prime, (r : ℚ)⁻¹ = (5 : ℚ) / 6 := by
    norm_num [Finset.sum_filter, Finset.sum_range_succ]
  have hle5 := hmono p 5 hp_le5
  have henvS : (2 : ℚ) - 1 / (p : ℚ) ≤ 5 / 6 := by
    calc (2 : ℚ) - 1 / (p : ℚ)
        ≤ ∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹ := henv
      _ ≤ ∑ r ∈ (Finset.range 5).filter Nat.Prime, (r : ℚ)⁻¹ := hle5
      _ = 5 / 6 := hS5
  have hge : (3 : ℚ) / 2 ≤ 2 - 1 / (p : ℚ) := by
    have hle : (1 : ℚ) / (p : ℚ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) (by exact_mod_cast hp2)
    linarith
  linarith
