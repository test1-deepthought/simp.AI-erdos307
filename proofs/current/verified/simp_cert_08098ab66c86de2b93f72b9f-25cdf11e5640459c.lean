import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1
-- erdos307_of_cycle: the converse reduction, from a coprime squarefree derivative 2-cycle to Erdos307

-- simp.AI include begin: erdos307_of_prime_cycle sha256=93cdd354f193fa39bbf85e91955703dc4664239e9ccc8a2d0631d9a3ebd9a025
theorem erdos307_of_prime_cycle (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hnumP : (∑ p ∈ P, ((∏ r ∈ P, r) / p : ℕ)) = (∏ q ∈ Q, q))
    (hnumQ : (∑ q ∈ Q, ((∏ r ∈ Q, r) / q : ℕ)) = (∏ p ∈ P, p)) :
    ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := by
  classical
  refine ⟨P, Q, hP, hQ, ?_⟩
  let MP : ℕ := ∏ r ∈ P, r
  let MQ : ℕ := ∏ r ∈ Q, r
  have hMPpos : 0 < MP := by
    dsimp [MP]
    exact Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hMQpos : 0 < MQ := by
    dsimp [MQ]
    exact Finset.prod_pos (fun r hr => (hQ r hr).pos)
  have hsumP : (∑ p ∈ P, (p : ℚ)⁻¹) =
      (∑ p ∈ P, ((MP / p : ℕ) : ℚ)) / (MP : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_prime : Nat.Prime p := hP p hp
    have hp_dvd : p ∣ MP := by
      dsimp [MP]
      exact Finset.dvd_prod_of_mem (fun x => x) hp
    have hmul : MP = p * (MP / p) := (Nat.mul_div_cancel' hp_dvd).symm
    have hposquot : 0 < MP / p := Nat.div_pos (Nat.le_of_dvd hMPpos hp_dvd) hp_prime.pos
    have hcast : (MP : ℚ) = (p : ℚ) * ((MP / p : ℕ) : ℚ) := by exact_mod_cast hmul
    rw [hcast]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hk0 : ((MP / p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hposquot)
    field_simp [hp0, hk0]
  have hsumQ : (∑ q ∈ Q, (q : ℚ)⁻¹) =
      (∑ q ∈ Q, ((MQ / q : ℕ) : ℚ)) / (MQ : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q hq
    have hq_prime : Nat.Prime q := hQ q hq
    have hq_dvd : q ∣ MQ := by
      dsimp [MQ]
      exact Finset.dvd_prod_of_mem (fun x => x) hq
    have hmul : MQ = q * (MQ / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hposquot : 0 < MQ / q := Nat.div_pos (Nat.le_of_dvd hMQpos hq_dvd) hq_prime.pos
    have hcast : (MQ : ℚ) = (q : ℚ) * ((MQ / q : ℕ) : ℚ) := by exact_mod_cast hmul
    rw [hcast]
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_prime.ne_zero
    have hk0 : ((MQ / q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hposquot)
    field_simp [hq0, hk0]
  have hMP0q : (MP : ℚ) ≠ 0 := by exact_mod_cast hMPpos.ne'
  have hMQ0q : (MQ : ℚ) ≠ 0 := by exact_mod_cast hMQpos.ne'
  have hnumPq : (∑ p ∈ P, ((MP / p : ℕ) : ℚ)) = (MQ : ℚ) := by
    have hnat : (∑ p ∈ P, ((MP / p : ℕ) : ℚ)) = (∑ p ∈ P, ((∏ r ∈ P, r) / p : ℕ) : ℚ) := by
      dsimp [MP]
    rw [hnat]
    exact_mod_cast hnumP
  have hnumQq : (∑ q ∈ Q, ((MQ / q : ℕ) : ℚ)) = (MP : ℚ) := by
    have hnat : (∑ q ∈ Q, ((MQ / q : ℕ) : ℚ)) = (∑ q ∈ Q, ((∏ r ∈ Q, r) / q : ℕ) : ℚ) := by
      dsimp [MQ]
    rw [hnat]
    exact_mod_cast hnumQ
  rw [hsumP, hsumQ, hnumPq, hnumQq]
  field_simp [hMP0q, hMQ0q]
-- simp.AI include end: erdos307_of_prime_cycle

theorem erdos307_of_cycle
    (h : ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) :
    ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := by
  obtain ⟨M, N, -, -, -, hsqM, hsqN, hMN, hNM⟩ := h
  have hPM : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hQN : ∀ q ∈ N.primeFactors, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hprodM : (∏ p ∈ M.primeFactors, p) = M := Nat.prod_primeFactors_of_squarefree hsqM
  have hprodN : (∏ q ∈ N.primeFactors, q) = N := Nat.prod_primeFactors_of_squarefree hsqN
  refine erdos307_of_prime_cycle M.primeFactors N.primeFactors hPM hQN ?_ ?_
  · rw [hprodM, hprodN]
    exact hMN
  · rw [hprodN, hprodM]
    exact hNM

set_option autoImplicit false in
theorem simp_cert_08098ab66c86de2b93f72b9f : ((∀ (h : ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M), ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) ∧ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M)) → (Erdos307) := by
  intro h
  have h1 : ∀ (h : ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M), ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := h.1
  have h2 : ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := h.2
  exact erdos307_of_cycle h2
