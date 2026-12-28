import Mathlib

open Finset

-- simp.AI include begin: coprime_sym_sum_prod sha256=c4e561adee49602c04d3a0cb5536409dbfa04f0a2acc1a9e0a06e52ca6a7aeee
theorem coprime_sym_sum_prod (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    Nat.Coprime (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) (∏ x ∈ Q, x) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have key : ∀ (T : Finset ℕ), p ∣ ∏ x ∈ T, x → ∃ x ∈ T, p ∣ x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro h
        exact absurd h (by simpa using Nat.Prime.not_dvd_one hp)
    | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨x, hx, hpx⟩ := ih h2
          exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
  have hpE : p ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x :=
    dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpN : p ∣ ∏ x ∈ Q, x := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨x, hxQ, hpx⟩ := key Q hpN
  have hxp : p = x := (Nat.prime_dvd_prime_iff_eq hp (hQ x hxQ)).mp hpx
  have hpQ : p ∈ Q := hxp ▸ hxQ
  have hsum : ∑ q ∈ Q, ∏ x ∈ Q.erase q, x
      = (∏ x ∈ Q.erase p, x) + ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x :=
    (Finset.add_sum_erase Q (fun q => ∏ x ∈ Q.erase q, x) hpQ).symm
  have hterm : ∀ q ∈ Q.erase p, p ∣ ∏ x ∈ Q.erase q, x := by
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hpinq : p ∈ Q.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqp, hpQ⟩
    exact Finset.dvd_prod_of_mem (fun y => y) hpinq
  have hsum2 : p ∣ ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x := Finset.dvd_sum hterm
  have hprod : p ∣ ∏ x ∈ Q.erase p, x := by
    rw [hsum] at hpE
    have hd := Nat.dvd_sub hpE hsum2
    have heq : ((∏ x ∈ Q.erase p, x) + ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x)
        - (∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x) = ∏ x ∈ Q.erase p, x := by omega
    rwa [heq] at hd
  have hnot : ¬ p ∣ ∏ x ∈ Q.erase p, x := by
    intro hd
    obtain ⟨y, hy, hpy⟩ := key (Q.erase p) hd
    have hyprime : Nat.Prime y := hQ y (Finset.mem_of_mem_erase hy)
    have hpy' : p = y := (Nat.prime_dvd_prime_iff_eq hp hyprime).mp hpy
    exact (Finset.notMem_erase p Q) (hpy' ▸ hy)
  exact hnot hprod
-- simp.AI include end: coprime_sym_sum_prod

theorem one_set_sides_disjoint (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hQne : Q.Nonempty)
    (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∀ s ∈ P, s ∉ Q := by
  set M : ℕ := ∏ p ∈ P, p with hM
  set N : ℕ := ∏ q ∈ Q, q with hN
  set SP : ℕ := ∑ p ∈ P, ∏ x ∈ P.erase p, x with hSP
  set SQ : ℕ := ∑ q ∈ Q, ∏ x ∈ Q.erase q, x with hSQ
  have htermP : ∀ p ∈ P, (M : ℚ) * (p : ℚ)⁻¹ = ((∏ x ∈ P.erase p, x : ℕ) : ℚ) := by
    intro p hp
    have h1 : p * (∏ x ∈ P.erase p, x) = M := by
      rw [hM]
      exact Finset.mul_prod_erase P (fun x => x) hp
    have hp0 : (p : ℚ) ≠ 0 := by
      have hp' : p ≠ 0 := (hP p hp).ne_zero
      exact_mod_cast hp'
    have h2 : (M : ℚ) = (p : ℚ) * ((∏ x ∈ P.erase p, x : ℕ) : ℚ) := by
      rw [← h1]
      push_cast
      ring
    rw [h2, mul_right_comm, mul_inv_cancel₀ hp0, one_mul]
  have htermQ : ∀ q ∈ Q, (N : ℚ) * (q : ℚ)⁻¹ = ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by
    intro q hq
    have h1 : q * (∏ x ∈ Q.erase q, x) = N := by
      rw [hN]
      exact Finset.mul_prod_erase Q (fun x => x) hq
    have hq0 : (q : ℚ) ≠ 0 := by
      have hq' : q ≠ 0 := (hQ q hq).ne_zero
      exact_mod_cast hq'
    have h2 : (N : ℚ) = (q : ℚ) * ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by
      rw [← h1]
      push_cast
      ring
    rw [h2, mul_right_comm, mul_inv_cancel₀ hq0, one_mul]
  have hMA : (M : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) = (SP : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ P, (M : ℚ) * (p : ℚ)⁻¹
        = ∑ p ∈ P, ((∏ x ∈ P.erase p, x : ℕ) : ℚ) := Finset.sum_congr rfl htermP
      _ = (SP : ℚ) := by
          rw [hSP]
          push_cast
          rfl
  have hNB : (N : ℚ) * (∑ q ∈ Q, (q : ℚ)⁻¹) = (SQ : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ Q, (N : ℚ) * (q : ℚ)⁻¹
        = ∑ q ∈ Q, ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := Finset.sum_congr rfl htermQ
      _ = (SQ : ℚ) := by
          rw [hSQ]
          push_cast
          rfl
  have hcopP : Nat.Coprime SP M := by
    rw [hSP, hM]
    exact coprime_sym_sum_prod P hP
  have hcopQ : Nat.Coprime SQ N := by
    rw [hSQ, hN]
    exact coprime_sym_sum_prod Q hQ
  have hrat : (SP : ℚ) * (SQ : ℚ) = (M : ℚ) * (N : ℚ) := by
    calc (SP : ℚ) * (SQ : ℚ)
        = ((M : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹)) * ((N : ℚ) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := by
            rw [hMA, hNB]
      _ = (M : ℚ) * (N : ℚ) * ((∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := by ring
      _ = (M : ℚ) * (N : ℚ) := by rw [hprod, mul_one]
  have hMN : SP * SQ = M * N := by
    have h1 : ((SP * SQ : ℕ) : ℚ) = ((M * N : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact hrat
    exact Nat.cast_injective h1
  have hMpos : 0 < M := by
    rw [hM]
    exact Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have hMNne : M * N ≠ 0 := Nat.mul_ne_zero (ne_of_gt hMpos) (ne_of_gt hNpos)
  have hSPne : SP ≠ 0 := by
    intro h
    apply hMNne
    rw [← hMN, h, Nat.zero_mul]
  have hSQne : SQ ≠ 0 := by
    intro h
    apply hMNne
    rw [← hMN, h, Nat.mul_zero]
  have hSPdvd : SP ∣ N := by
    have h : SP ∣ M * N := ⟨SQ, by rw [← hMN]⟩
    exact hcopP.dvd_of_dvd_mul_left h
  have hSQdvd : SQ ∣ M := by
    have h : SQ ∣ N * M := ⟨SP, by rw [mul_comm SQ SP, hMN, mul_comm M N]⟩
    exact hcopQ.dvd_of_dvd_mul_left h
  obtain ⟨k, hk⟩ := hSPdvd
  obtain ⟨j, hj⟩ := hSQdvd
  have hpos : 0 < SP * SQ := Nat.mul_pos (Nat.pos_of_ne_zero hSPne) (Nat.pos_of_ne_zero hSQne)
  have hjk : j * k = 1 := by
    have h1 : (SP * SQ) * 1 = (SP * SQ) * (j * k) := by
      rw [mul_one]
      calc SP * SQ = M * N := hMN
        _ = (SQ * j) * (SP * k) := by rw [hj, hk]
        _ = (SP * SQ) * (j * k) := by ring
    exact (Nat.eq_of_mul_eq_mul_left hpos h1).symm
  have hj1 : j = 1 := by
    have h : j ∣ 1 := ⟨k, hjk.symm⟩
    have hle : j ≤ 1 := Nat.le_of_dvd (by norm_num) h
    have hpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0] at hjk
        simp at hjk
      · exact h0
    omega
  have hk1 : k = 1 := by
    have h : k ∣ 1 := ⟨j, by rw [mul_comm]; exact hjk.symm⟩
    have hle : k ≤ 1 := Nat.le_of_dvd (by norm_num) h
    have hpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hjk
        simp at hjk
      · exact h0
    omega
  have hMeq : M = SQ := by rw [hj, hj1, mul_one]
  have hNeq : N = SP := by rw [hk, hk1, mul_one]
  intro s hsP hsQ
  have hsM : s ∣ M := by
    rw [hM]
    exact Finset.dvd_prod_of_mem (f := fun x : ℕ => x) hsP
  have hsN : s ∣ N := by
    rw [hN]
    exact Finset.dvd_prod_of_mem (f := fun x : ℕ => x) hsQ
  have hsSP : s ∣ SP := by
    rw [← hNeq]
    exact hsN
  have hg : s ∣ Nat.gcd SP M := Nat.dvd_gcd hsSP hsM
  rw [hcopP.gcd_eq_one] at hg
  have hle : s ≤ 1 := Nat.le_of_dvd (by norm_num) hg
  have h2 : 2 ≤ s := (hP s hsP).two_le
  omega
