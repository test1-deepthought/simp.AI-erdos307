theorem one_set_reduced_denominator_valuable (P Q : Finset ℕ) (r a b c d : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r) (hb : b ≠ 0) (hd : d ≠ 0) (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (hrepP : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b) (hrepQ : (∑ q ∈ Q, (q : ℚ)⁻¹) = (c : ℚ) / d) (hn : ¬ r ∣ c) : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  have hr : Nat.Prime r := hP r hrP
  intro hprod
  set D : ℕ := ∏ p ∈ P, p with hD
  set N : ℕ := ∑ p ∈ P, D / p with hN
  have hDpos : 0 < D := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hterm : ∀ q ∈ P, (q : ℚ)⁻¹ * (D : ℚ) = ((D / q : ℕ) : ℚ) := by
    intro q hq
    have hqD : q ∣ D := Finset.dvd_prod_of_mem (fun x => x) hq
    have hqD' : q * (D / q) = D := Nat.mul_div_cancel' hqD
    have hDmul : (D : ℚ) = (q : ℚ) * ((D / q : ℕ) : ℚ) := by
      calc (D : ℚ) = ((q * (D / q) : ℕ) : ℚ) := by rw [hqD']
        _ = (q : ℚ) * ((D / q : ℕ) : ℚ) := by push_cast; ring
    rw [hDmul]
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hP q hq).ne_zero
    field_simp
  have hsum : (∑ q ∈ P, (q : ℚ)⁻¹) * (D : ℚ) = (N : ℚ) := by
    rw [Finset.sum_mul]
    have h1 : ∑ x ∈ P, (x : ℚ)⁻¹ * (D : ℚ) = ∑ x ∈ P, ((D / x : ℕ) : ℚ) :=
      Finset.sum_congr rfl hterm
    rw [h1, hN, Nat.cast_sum]
  have key2 : ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) → (∀ q ∈ S, q ≠ r) →
      ¬ r ∣ ∏ q ∈ S, q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      rw [Finset.prod_empty]
      intro h
      have h1 : r = 1 := Nat.dvd_one.mp h
      have h2 := hr.two_le
      omega
    | insert x s hx ih =>
      intro hS hne
      rw [Finset.prod_insert hx]
      intro hdvd
      rcases Nat.Prime.dvd_or_dvd hr hdvd with h1 | h2
      · have he : r = x := (Nat.prime_dvd_prime_iff_eq hr (hS x (Finset.mem_insert_self x s))).mp h1
        exact hne x (Finset.mem_insert_self x s) he.symm
      · exact ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
          (fun q hq => hne q (Finset.mem_insert_of_mem hq)) h2
  have hEr : D = r * ∏ q ∈ P.erase r, q := by
    rw [hD]
    exact (Finset.mul_prod_erase P (fun x => x) hrP).symm
  have hDdiv : D / r = ∏ q ∈ P.erase r, q := by
    rw [hEr]
    exact Nat.mul_div_cancel_left _ hr.pos
  have hErne : ¬ r ∣ D / r := by
    rw [hDdiv]
    exact key2 (P.erase r) (fun q hq => hP q (Finset.mem_of_mem_erase hq))
      (fun q hq => Finset.ne_of_mem_erase hq)
  have hrD : r ∣ D := ⟨∏ x ∈ P.erase r, x, hEr⟩
  have hErase : ∀ q ∈ P.erase r, r ∣ D / q := by
    intro q hq
    have hqQ : q ∈ P := Finset.mem_of_mem_erase hq
    have hqne : q ≠ r := Finset.ne_of_mem_erase hq
    have hqD : q ∣ D := Finset.dvd_prod_of_mem (fun x => x) hqQ
    have hDq : q * (D / q) = D := Nat.mul_div_cancel' hqD
    have hqprime : Nat.Prime q := hP q hqQ
    have hnot : ¬ r ∣ q := by
      intro h
      have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hqprime).mp h
      exact hqne he.symm
    have hrDq : r ∣ q * (D / q) := by rw [hDq]; exact hrD
    rcases Nat.Prime.dvd_or_dvd hr hrDq with h1 | h1
    · exact absurd h1 hnot
    · exact h1
  have hNsplit : N = D / r + ∑ q ∈ P.erase r, D / q := by
    rw [hN]
    exact (Finset.add_sum_erase P (fun q => D / q) hrP).symm
  have hNr : ¬ r ∣ N := by
    intro hdiv
    have hSdiv : r ∣ ∑ q ∈ P.erase r, D / q := Finset.dvd_sum hErase
    have hEq : D / r = N - ∑ q ∈ P.erase r, D / q := by omega
    have hsub : r ∣ N - ∑ q ∈ P.erase r, D / q := Nat.dvd_sub hdiv hSdiv
    rw [← hEq] at hsub
    exact hErne hsub
  have hmain : (a : ℚ) * (D : ℚ) = (b : ℚ) * (N : ℚ) := by
    have h := hsum
    rw [hrepP] at h
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    field_simp at h
    linarith [h]
  have hNat : a * D = b * N := by
    exact_mod_cast hmain
  have hbD : b ∣ D := by
    have h1 : b ∣ a * D := ⟨N, hNat⟩
    exact (hab.symm).dvd_of_dvd_mul_left h1
  have haN : a ∣ N := by
    have h1 : a ∣ b * N := ⟨D, hNat.symm⟩
    exact hab.dvd_of_dvd_mul_left h1
  have hnra : ¬ r ∣ a := fun h => hNr (Nat.dvd_trans h haN)
  have hrb : r ∣ b := by
    by_contra hnotb
    have hbr : b.Coprime r := ((hr.coprime_iff_not_dvd).mpr hnotb).symm
    have hbE : b ∣ ∏ q ∈ P.erase r, q := by
      have h1 : b ∣ r * ∏ q ∈ P.erase r, q := by
        have hh := hbD
        rwa [hEr] at hh
      exact hbr.dvd_of_dvd_mul_left h1
    obtain ⟨F, hF⟩ := hbE
    have hEq : a * D = b * N := hNat
    rw [hEr, hF] at hEq
    have h2 : b * (a * (r * F)) = b * N := by rw [← hEq]; ring
    have h3 : a * (r * F) = N := Nat.mul_left_cancel (Nat.pos_of_ne_zero hb) h2
    exact hNr ⟨a * F, by rw [← h3]; ring⟩
  have hmul : (a : ℚ) * (c : ℚ) = (b : ℚ) * (d : ℚ) := by
    have h := hprod
    rw [hrepP, hrepQ, div_mul_div_comm] at h
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [div_eq_iff (mul_ne_zero hbq hdq)] at h
    simpa using h
  have hNat2 : a * c = b * d := by
    have := hmul
    exact_mod_cast this
  have h1 : r ∣ a * c := by
    obtain ⟨k, hk⟩ := hrb
    exact ⟨k * d, by rw [hNat2, hk]; ring⟩
  rcases Nat.Prime.dvd_or_dvd hr h1 with h2 | h2
  · exact hnra h2
  · exact hn h2