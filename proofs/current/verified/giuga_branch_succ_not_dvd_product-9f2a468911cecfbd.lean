
theorem giuga_branch_succ_not_dvd_product (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hprime : Nat.Prime (M - 2)) (hcard : 2 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    ¬ ((M - 2) ∣ ∏ p ∈ M.primeFactors, (M / p + 4)) := by
  classical
  intro hdvd
  set P := M.primeFactors with hP
  set d := M - 2 with hd
  have hMd : M = d + 2 := by omega
  have hdodd : Odd d := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hd1 : 1 ≤ d := by
    rcases hodd with ⟨k, hk⟩
    omega
  have not2M : ¬ (2 ∣ M) := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hprodP : ∏ p ∈ P, p = M := by
    simpa [hP] using Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨q₁, hq₁P, q₂, hq₂P, hqne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hq₁prime : Nat.Prime q₁ := Nat.prime_of_mem_primeFactors (hP ▸ hq₁P)
  have hq₂prime : Nat.Prime q₂ := Nat.prime_of_mem_primeFactors (hP ▸ hq₂P)
  have hq₁dvd : q₁ ∣ M := Nat.dvd_of_mem_primeFactors (hP ▸ hq₁P)
  have hq₂dvd : q₂ ∣ M := Nat.dvd_of_mem_primeFactors (hP ▸ hq₂P)
  have hq₁3 : 3 ≤ q₁ := by
    have h2 := hq₁prime.two_le
    have hne : q₁ ≠ 2 := by
      rintro rfl
      exact not2M hq₁dvd
    omega
  have hq₂3 : 3 ≤ q₂ := by
    have h2 := hq₂prime.two_le
    have hne : q₂ ≠ 2 := by
      rintro rfl
      exact not2M hq₂dvd
    omega
  have hrest1 : 1 ≤ ∏ p ∈ (P.erase q₁).erase q₂, p := by
    apply Finset.one_le_prod
    intro p hp
    have h1 : p ∈ P.erase q₁ := Finset.erase_subset q₂ (P.erase q₁) hp
    have h2 : p ∈ P := Finset.erase_subset q₁ P h1
    exact le_of_lt (Nat.prime_of_mem_primeFactors (hP ▸ h2)).one_lt
  have hstep1 : q₁ * ∏ p ∈ P.erase q₁, p = ∏ p ∈ P, p := Finset.mul_prod_erase P id hq₁P
  have hq₂in : q₂ ∈ P.erase q₁ := Finset.mem_erase.mpr ⟨hqne.symm, hq₂P⟩
  have hstep2 : q₂ * ∏ p ∈ (P.erase q₁).erase q₂, p = ∏ p ∈ P.erase q₁, p :=
    Finset.mul_prod_erase (P.erase q₁) id hq₂in
  have hMeq : M = q₁ * (q₂ * ∏ p ∈ (P.erase q₁).erase q₂, p) := by
    rw [← hprodP, ← hstep1, ← hstep2]
  have hrest3 : 3 ≤ q₂ * ∏ p ∈ (P.erase q₁).erase q₂, p := by
    have hm := Nat.mul_le_mul hq₂3 hrest1
    simpa using hm
  have hM9 : 9 ≤ M := by
    rw [hMeq]
    have hm := Nat.mul_le_mul hq₁3 hrest3
    simpa using hm
  have hM10 : 10 ≤ M := by
    rcases Nat.lt_or_ge M 10 with hlt | hge
    · have hM9' : M = 9 := by omega
      rw [hM9'] at hsq
      have hu : IsUnit 3 := hsq 3 (by norm_num)
      have h31 : (3 : ℕ) ∣ 1 := isUnit_iff_dvd_one.mp hu
      have hle3 : 3 ≤ 1 := Nat.le_of_dvd (by norm_num) h31
      omega
    · omega
  have hterm : ∀ p ∈ P, p * (M / p + 4) = M + 4 * p := by
    intro p hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors (hP ▸ hp)
    rw [Nat.mul_add, Nat.mul_div_cancel' hpdvd, mul_comm p 4]
  have hMX : M * ∏ p ∈ P, (M / p + 4) = ∏ p ∈ P, (M + 4 * p) := by
    calc M * ∏ p ∈ P, (M / p + 4)
        = (∏ p ∈ P, p) * ∏ p ∈ P, (M / p + 4) := by rw [hprodP]
      _ = ∏ p ∈ P, (p * (M / p + 4)) := (Finset.prod_mul_distrib).symm
      _ = ∏ p ∈ P, (M + 4 * p) := Finset.prod_congr rfl hterm
  have mult_step : ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
      (∀ p ∈ s, ∃ k, f p = g p + d * k) → ∃ K, ∏ p ∈ s, f p = (∏ p ∈ s, g p) + d * K := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
        obtain ⟨k, hk⟩ := hfg a (Finset.mem_insert_self a s)
        obtain ⟨K, hK⟩ := ih (fun p hp => hfg p (Finset.mem_insert_of_mem hp))
        refine ⟨k * ∏ p ∈ s, g p + (g a + d * k) * K, ?_⟩
        rw [Finset.prod_insert ha, Finset.prod_insert ha, hk, hK]
        ring
  obtain ⟨j, hj⟩ := hdvd
  have hZ : d ∣ ∏ p ∈ P, (M + 4 * p) := by
    rw [← hMX]
    exact ⟨M * j, by rw [hj]; ring⟩
  obtain ⟨K, hK'⟩ := mult_step P (fun p => M + 4 * p) (fun p => 2 + 4 * p)
    (fun p hp => ⟨1, by omega⟩)
  have hYdvd : d ∣ ∏ p ∈ P, (2 + 4 * p) := by
    have heq : ∏ p ∈ P, (M + 4 * p) - d * K = ∏ p ∈ P, (2 + 4 * p) := by omega
    rw [← heq]
    exact Nat.dvd_sub hZ (dvd_mul_right d K)
  have hsplit : ∏ p ∈ P, (2 + 4 * p) = 2 ^ P.card * ∏ p ∈ P, (2 * p + 1) := by
    have h1 : ∏ p ∈ P, (2 + 4 * p) = ∏ p ∈ P, (2 * (2 * p + 1)) :=
      Finset.prod_congr rfl (fun p hp => by ring)
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hdodd
  have hdvdprod : d ∣ ∏ p ∈ P, (2 * p + 1) := by
    have h1 : d ∣ 2 ^ P.card * ∏ p ∈ P, (2 * p + 1) := by
      rw [← hsplit]
      exact hYdvd
    exact (Nat.Coprime.pow_left P.card hcop).symm.dvd_of_dvd_mul_left h1
  have hex : ∃ p ∈ P, d ∣ 2 * p + 1 := by
    have aux : ∀ (s : Finset ℕ), d ∣ ∏ p ∈ s, (2 * p + 1) → ∃ p ∈ s, d ∣ 2 * p + 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro hh
          simp at hh
          omega
      | insert a s ha ih =>
          intro hh
          rw [Finset.prod_insert ha] at hh
          rcases (Nat.Prime.dvd_mul hprime).mp hh with h1 | h1
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨p, hp, hp'⟩ := ih h1
            exact ⟨p, Finset.mem_insert_of_mem hp, hp'⟩
    exact aux P hdvdprod
  obtain ⟨p, hpP, hpd⟩ := hex
  have hpdivM : p ∣ M := Nat.dvd_of_mem_primeFactors (hP ▸ hpP)
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hP ▸ hpP)
  have hne : (P.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hpP]
    omega
  obtain ⟨q, hq⟩ := hne
  have hq' : q ≠ p ∧ q ∈ P := Finset.mem_erase.mp hq
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors (hP ▸ hq'.2)
  have hqdvdM : q ∣ M := Nat.dvd_of_mem_primeFactors (hP ▸ hq'.2)
  have hq3 : 3 ≤ q := by
    have h2 := hqprime.two_le
    have hne2 : q ≠ 2 := by
      rintro rfl
      exact not2M hqdvdM
    omega
  have hMpp : p * (M / p) = M := Nat.mul_div_cancel' hpdivM
  have hqnotp : ¬ q ∣ p := by
    intro hc
    have hcases := hpprime.eq_one_or_self_of_dvd q hc
    omega
  have hqMp : q ∣ M / p := by
    have h1 : q ∣ p * (M / p) := by
      rw [hMpp]
      exact hqdvdM
    rcases (Nat.Prime.dvd_mul hqprime).mp h1 with hc | hc
    · exact absurd hc hqnotp
    · exact hc
  have hpM : p ≤ M := Nat.le_of_dvd (by omega) hpdivM
  have hposMp : 0 < M / p := Nat.div_pos hpM (by have := hpprime.two_le; omega)
  have hMp3 : 3 ≤ M / p := le_trans hq3 (Nat.le_of_dvd hposMp hqMp)
  have hp3M : 3 * p ≤ M := by
    have hle := Nat.mul_le_mul_left p hMp3
    rw [hMpp] at hle
    omega
  have hlt : 2 * p + 1 < d := by omega
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2 * p + 1) hlt hpd
