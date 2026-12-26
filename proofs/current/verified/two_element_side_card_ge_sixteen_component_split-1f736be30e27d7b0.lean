import Mathlib

theorem two_element_side_card_ge_sixteen_component_split (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : 16 ≤ M.primeFactors.card) :
    2 ∣ N ∨ 2 ∣ M := by
  by_cases h2N : 2 ∣ N
  · exact Or.inl h2N
  · right
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcardN
    have ha_mem : a ∈ N.primeFactors := by rw [hset]; simp
    have hb_mem : b ∈ N.primeFactors := by rw [hset]; simp
    have ha_div : a ∣ N := Nat.dvd_of_mem_primeFactors ha_mem
    have hb_div : b ∣ N := Nat.dvd_of_mem_primeFactors hb_mem
    have hNodd : Odd N := by
      rw [Nat.odd_iff]
      have hlt : N % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hne : N % 2 ≠ 0 := fun h => h2N (Nat.dvd_of_mod_eq_zero h)
      omega
    have hNmod : N % 2 = 1 := Nat.odd_iff.mp hNodd
    have hqa : Odd (N / a) := by
      have hamod : a % 2 = 1 := by
        have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hne : a % 2 ≠ 0 := fun h => h2N ((Nat.dvd_of_mod_eq_zero h).trans ha_div)
        omega
      have hmul : N % 2 = (a % 2 * ((N / a) % 2)) % 2 := by
        have hEq : N = a * (N / a) := (Nat.mul_div_cancel' ha_div).symm
        calc N % 2 = (a * (N / a)) % 2 := by rw [← hEq]
          _ = (a % 2 * ((N / a) % 2)) % 2 := Nat.mul_mod a (N / a) 2
      have hstep : (a % 2 * ((N / a) % 2)) % 2 = 1 := by rw [← hmul]; exact hNmod
      rw [hamod] at hstep
      rw [Nat.odd_iff]
      have hlt : (N / a) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hqb : Odd (N / b) := by
      have hbmod : b % 2 = 1 := by
        have hlt : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hne : b % 2 ≠ 0 := fun h => h2N ((Nat.dvd_of_mod_eq_zero h).trans hb_div)
        omega
      have hmul : N % 2 = (b % 2 * ((N / b) % 2)) % 2 := by
        have hEq : N = b * (N / b) := (Nat.mul_div_cancel' hb_div).symm
        calc N % 2 = (b * (N / b)) % 2 := by rw [← hEq]
          _ = (b % 2 * ((N / b) % 2)) % 2 := Nat.mul_mod b (N / b) 2
      have hstep : (b % 2 * ((N / b) % 2)) % 2 = 1 := by rw [← hmul]; exact hNmod
      rw [hbmod] at hstep
      rw [Nat.odd_iff]
      have hlt : (N / b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hsum : M = N / a + N / b := by
      rw [← hNM, hset, Finset.sum_pair hab]
    have heven : Even (N / a + N / b) := hqa.add_odd hqb
    rw [hsum]
    exact even_iff_two_dvd.mp heven
