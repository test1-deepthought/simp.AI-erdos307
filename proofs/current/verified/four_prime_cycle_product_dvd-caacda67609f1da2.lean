-- gathered product divisibility on a four-prime cycle side

-- simp.AI include begin: four_prime_cycle_gathering sha256=95fd04b76722b7f6520f1ce7041474280f1ab8d23fdbaa2a67a02229b9445986
-- positive-form cofactor congruence for a four-prime cycle side

-- simp.AI include begin: four_prime_cycle_cross_congruence sha256=a0c52a925e9f47b7467876b05cb73b82d80a01470cde996ff36ae27ec9229827
-- local congruence dependencies

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime

theorem four_prime_cycle_cross_congruence (M N a b c d : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hMfac : M = a * b * c * d) :
    Nat.ModEq a N (b * c * d) ∧ Nat.ModEq b N (a * c * d) ∧
      Nat.ModEq c N (a * b * d) ∧ Nat.ModEq d N (a * b * c) := by
  have hMa : a ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hpa, ⟨b * c * d, by rw [hMfac]; ring⟩, by omega⟩
  have hMb : b ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hpb, ⟨a * c * d, by rw [hMfac]; ring⟩, by omega⟩
  have hMc : c ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hpc, ⟨a * b * d, by rw [hMfac]; ring⟩, by omega⟩
  have hMd : d ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hpd, ⟨a * b * c, by rw [hMfac]; ring⟩, by omega⟩
  have hdiva : M / a = b * c * d := by
    have h1 : M = a * (b * c * d) := by rw [hMfac]; ring
    rw [h1, Nat.mul_div_cancel_left (b * c * d) hpa.pos]
  have hdivb : M / b = a * c * d := by
    have h1 : M = b * (a * c * d) := by rw [hMfac]; ring
    rw [h1, Nat.mul_div_cancel_left (a * c * d) hpb.pos]
  have hdivc : M / c = a * b * d := by
    have h1 : M = c * (a * b * d) := by rw [hMfac]; ring
    rw [h1, Nat.mul_div_cancel_left (a * b * d) hpc.pos]
  have hdivd : M / d = a * b * c := by
    have h1 : M = d * (a * b * c) := by rw [hMfac]; ring
    rw [h1, Nat.mul_div_cancel_left (a * b * c) hpd.pos]
  have ha := cycle_congruence_mod_prime M N a hsqM hMN.symm hMa
  have hb := cycle_congruence_mod_prime M N b hsqM hMN.symm hMb
  have hc := cycle_congruence_mod_prime M N c hsqM hMN.symm hMc
  have hd := cycle_congruence_mod_prime M N d hsqM hMN.symm hMd
  rw [hdiva] at ha
  rw [hdivb] at hb
  rw [hdivc] at hc
  rw [hdivd] at hd
  exact ⟨ha, hb, hc, hd⟩
-- simp.AI include end: four_prime_cycle_cross_congruence

theorem four_prime_cycle_gathering (M N a b c d : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hMfac : M = a * b * c * d) :
    a ∣ N + (a - 1) * (b * c * d) ∧ b ∣ N + (b - 1) * (a * c * d) ∧
      c ∣ N + (c - 1) * (a * b * d) ∧ d ∣ N + (d - 1) * (a * b * c) := by
  obtain ⟨hca, hcb, hcc, hcd⟩ :=
    four_prime_cycle_cross_congruence M N a b c d hM hN hsqM hMN
      hpa hpb hpc hpd hab hbc hcd hMfac
  have key : ∀ (p X : ℕ), Nat.Prime p → Nat.ModEq p N X → p ∣ N + (p - 1) * X := by
    intro p X hp hmod
    have h1 : Nat.ModEq p (N + (p - 1) * X) (X + (p - 1) * X) :=
      Nat.ModEq.add hmod (Nat.ModEq.refl ((p - 1) * X))
    have hp1 : 1 + (p - 1) = p := by have := hp.pos; omega
    have heq : X + (p - 1) * X = p * X := by
      calc X + (p - 1) * X = (1 + (p - 1)) * X := by ring
        _ = p * X := by rw [hp1]
    have h2 : Nat.ModEq p (N + (p - 1) * X) (p * X) := by rw [← heq]; exact h1
    have h3 : Nat.ModEq p (p * X) 0 := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨X, rfl⟩
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans h3)
  exact ⟨key a (b * c * d) hpa hca, key b (a * c * d) hpb hcb,
    key c (a * b * d) hpc hcc, key d (a * b * c) hpd hcd⟩
-- simp.AI include end: four_prime_cycle_gathering

theorem four_prime_cycle_product_dvd (M N a b c d : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hpa : Nat.Prime a) (hpb : Nat.Prime b) (hpc : Nat.Prime c) (hpd : Nat.Prime d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hMfac : M = a * b * c * d) :
    M ∣ (N + (a - 1) * (b * c * d)) * (N + (b - 1) * (a * c * d)) *
      (N + (c - 1) * (a * b * d)) * (N + (d - 1) * (a * b * c)) := by
  obtain ⟨ha, hb, hc, hd⟩ :=
    four_prime_cycle_gathering M N a b c d hM hN hsqM hMN
      hpa hpb hpc hpd hab hbc hcd hMfac
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  obtain ⟨x, hx⟩ := hd
  refine ⟨u * v * w * x, ?_⟩
  rw [hMfac, hu, hv, hw, hx]
  ring
