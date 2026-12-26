import Mathlib

-- simp.AI include begin: cycle_excess_recip_lower_window sha256=a941693dc5102521b9588a0de7cea3389711abe638443271860a003dd9fd704e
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

-- simp.AI include begin: sum_inv_le_least_prime_envelope sha256=315b2d92f90e677314316b5fa12689e156abc6e198502bda176a06132c10e1dd
theorem sum_inv_le_least_prime_envelope (N r k : ℕ) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hk : N.primeFactors.card = k) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
  have hcardT : (N.primeFactors.erase r).card = k - 1 := by
    rw [Finset.card_erase_of_mem hr, hk]
  have hbound : ∀ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ ≤ 1 / ((r : ℚ) + 1) := by
    intro q hq
    rw [Finset.mem_erase] at hq
    have h1 : r ≤ q := hmin q hq.2
    have h2 : r ≠ q := fun h => hq.1 h.symm
    have h3 : r + 1 ≤ q := by omega
    have h4 : (r : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast h3
    have h5 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    have h6 : (↑q)⁻¹ ≤ ((r : ℚ) + 1)⁻¹ := inv_anti₀ h5 h4
    simpa using h6
  have hsplit : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ := by
    rw [← Finset.add_sum_erase N.primeFactors (fun q : ℕ => (q : ℚ)⁻¹) hr]
  rw [hsplit]
  have hsum : ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1)) := by
    refine Finset.sum_le_sum ?_
    intro q hq
    exact hbound q hq
  have hval : ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1))
      = ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
    rw [Finset.sum_const, hcardT, nsmul_eq_mul]
    field_simp
  rw [hval] at hsum
  have h1 : (r : ℚ)⁻¹ = 1 / (r : ℚ) := by ring
  rw [h1]
  linarith
-- simp.AI include end: sum_inv_le_least_prime_envelope
theorem cycle_excess_recip_lower_window (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (1 : ℚ) / (1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1))
      ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hle := sum_inv_le_least_prime_envelope N r k hsqN hr hmin hk
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hB : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN hsqN, hNM]
  have hrpos : (0 : ℚ) < (r : ℚ) := by
    have hp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact_mod_cast hp.pos
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hSpos : (0 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    rw [hB]; positivity
  have hTpos : (0 : ℚ) < 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
    have : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    have : (0 : ℚ) ≤ ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by positivity
    linarith
  have he : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)⁻¹ := by
    rw [hA, hB]; field_simp
  rw [he, one_div]
  exact inv_anti₀ hSpos hle
-- simp.AI include end: cycle_excess_recip_lower_window
theorem no_cycle_stratum_small_window (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : r ∈ N.primeFactors)
    (hmin : ∀ q ∈ N.primeFactors, r ≤ q) (hk : N.primeFactors.card = k)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hsM : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2)
    (hwin : (1 : ℚ) / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) < 1 / 2) : False := by
  have hlow := cycle_excess_recip_lower_window M N r k hM hN hsqM hsqN hr hmin hk hMN hNM
  have hrpos : (0 : ℚ) < (r : ℚ) := by
    have hp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    exact_mod_cast hp.pos
  have hTpos : (0 : ℚ) < 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by positivity
  have hinv : (2 : ℚ) < 1 / (1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1)) := by
    rw [lt_div_iff₀ hTpos]
    linarith [hwin]
  linarith
