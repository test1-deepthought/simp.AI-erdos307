import Mathlib

-- simp.AI include begin: card56_five_swap_needs_31 sha256=c144f4c8e608e556d961403f832286ccf7fb45fc2c9603bed684eac4cc1bd1c8
open Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def A : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def PA : ℕ := A.prod (fun x => x)

def GAn : ℤ := (∑ p ∈ A, ((PA / p : ℕ) : ℤ)) - 30 * ((PA / 31 : ℕ) : ℤ)

theorem A_pos : ∀ p ∈ A, 0 < p := by decide

theorem A_div31 : ∀ p ∈ A, 31 ∣ p → p = 31 := by decide

theorem PA_pos : 0 < PA := by
  unfold PA
  apply Finset.prod_pos
  intro x hx
  exact A_pos x hx

theorem PA_dvd31 : 31 ∣ PA := by
  unfold PA
  have h31 : (31:ℕ) ∈ A := by decide
  exact Finset.dvd_prod_of_mem (fun x : ℕ => x) h31

theorem card56_five_swap_needs_31 (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ)
    (ha1 : a1 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha2 : a2 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha3 : a3 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha4 : a4 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha5 : a5 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hne12 : a1 ≠ a2) (hne13 : a1 ≠ a3) (hne14 : a1 ≠ a4) (hne15 : a1 ≠ a5)
    (hne23 : a2 ≠ a3) (hne24 : a2 ≠ a4) (hne25 : a2 ≠ a5)
    (hne34 : a3 ≠ a4) (hne35 : a3 ≠ a5) (hne45 : a4 ≠ a5)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0) (hb4 : b4 ≠ 0) (hb5 : b5 ≠ 0)
    (h : (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p)
          - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ) - 1/(a4:ℚ) - 1/(a5:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
          = (30:ℚ)/31 - 900 / (31 * (((((((({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ).erase a1).erase a2).erase a3).erase a4).erase a5).prod (fun x => x) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ))) :
    a1 = 31 ∨ a2 = 31 ∨ a3 = 31 ∨ a4 = 31 ∨ a5 = 31 := by
  have ha1N : a1 ≠ 0 := (A_pos a1 ha1).ne'
  have ha2N : a2 ≠ 0 := (A_pos a2 ha2).ne'
  have ha3N : a3 ≠ 0 := (A_pos a3 ha3).ne'
  have ha4N : a4 ≠ 0 := (A_pos a4 ha4).ne'
  have ha5N : a5 ≠ 0 := (A_pos a5 ha5).ne'
  have ha1q : (a1:ℚ) ≠ 0 := by exact_mod_cast ha1N
  have ha2q : (a2:ℚ) ≠ 0 := by exact_mod_cast ha2N
  have ha3q : (a3:ℚ) ≠ 0 := by exact_mod_cast ha3N
  have ha4q : (a4:ℚ) ≠ 0 := by exact_mod_cast ha4N
  have ha5q : (a5:ℚ) ≠ 0 := by exact_mod_cast ha5N
  have hb1q : (b1:ℚ) ≠ 0 := by exact_mod_cast hb1
  have hb2q : (b2:ℚ) ≠ 0 := by exact_mod_cast hb2
  have hb3q : (b3:ℚ) ≠ 0 := by exact_mod_cast hb3
  have hb4q : (b4:ℚ) ≠ 0 := by exact_mod_cast hb4
  have hb5q : (b5:ℚ) ≠ 0 := by exact_mod_cast hb5
  have h31q : (31:ℚ) ≠ 0 := by norm_num
  set P : ℕ := (((((A.erase a1).erase a2).erase a3).erase a4).erase a5).prod (fun x => x) with hPdef
  have hA : (∑ p ∈ A, (1:ℚ)/p) - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ) - 1/(a4:ℚ) - 1/(a5:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
          = (30:ℚ)/31 - 900 / (31 * (((((((A.erase a1).erase a2).erase a3).erase a4).erase a5).prod (fun x => x) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ)) := h
  rw [← hPdef] at hA
  have h5mem : a5 ∈ ((((A.erase a1).erase a2).erase a3).erase a4) :=
    Finset.mem_erase.mpr ⟨Ne.symm hne45, Finset.mem_erase.mpr ⟨Ne.symm hne35, Finset.mem_erase.mpr ⟨Ne.symm hne25, Finset.mem_erase.mpr ⟨Ne.symm hne15, ha5⟩⟩⟩⟩
  have h4mem : a4 ∈ (((A.erase a1).erase a2).erase a3) :=
    Finset.mem_erase.mpr ⟨Ne.symm hne34, Finset.mem_erase.mpr ⟨Ne.symm hne24, Finset.mem_erase.mpr ⟨Ne.symm hne14, ha4⟩⟩⟩
  have h3mem : a3 ∈ ((A.erase a1).erase a2) :=
    Finset.mem_erase.mpr ⟨Ne.symm hne23, Finset.mem_erase.mpr ⟨Ne.symm hne13, ha3⟩⟩
  have h2mem : a2 ∈ A.erase a1 :=
    Finset.mem_erase.mpr ⟨Ne.symm hne12, ha2⟩
  have hprod5 : ((((A.erase a1).erase a2).erase a3).erase a4).prod (fun x => x) = a5 * P := by
    simpa [hPdef] using (Finset.mul_prod_erase ((((A.erase a1).erase a2).erase a3).erase a4) (fun x : ℕ => x) h5mem).symm
  have hprod4 : (((A.erase a1).erase a2).erase a3).prod (fun x => x) = a4 * ((((A.erase a1).erase a2).erase a3).erase a4).prod (fun x => x) := by
    simpa using (Finset.mul_prod_erase (((A.erase a1).erase a2).erase a3) (fun x : ℕ => x) h4mem).symm
  have hprod3 : ((A.erase a1).erase a2).prod (fun x => x) = a3 * (((A.erase a1).erase a2).erase a3).prod (fun x => x) := by
    simpa using (Finset.mul_prod_erase ((A.erase a1).erase a2) (fun x : ℕ => x) h3mem).symm
  have hprod2 : (A.erase a1).prod (fun x => x) = a2 * ((A.erase a1).erase a2).prod (fun x => x) := by
    simpa using (Finset.mul_prod_erase (A.erase a1) (fun x : ℕ => x) h2mem).symm
  have hprodA : A.prod (fun x => x) = a1 * (A.erase a1).prod (fun x => x) := by
    simpa using (Finset.mul_prod_erase A (fun x : ℕ => x) ha1).symm
  have hPAmult : PA = a1 * (a2 * (a3 * (a4 * (a5 * P)))) := by
    unfold PA
    rw [hprodA, hprod2, hprod3, hprod4, hprod5]
  have hPAmult' : PA = a1 * a2 * a3 * a4 * a5 * P := by rw [hPAmult]; ring
  have hPAq : (PA:ℚ) = (a1:ℚ)*(a2:ℚ)*(a3:ℚ)*(a4:ℚ)*(a5:ℚ)*(P:ℚ) := by
    rw [hPAmult']; push_cast; ring
  have hPpos : 0 < P := by
    rw [hPdef]
    apply Finset.prod_pos
    intro x hx
    have hy1 : x ∈ ((((A.erase a1).erase a2).erase a3).erase a4) := Finset.mem_of_mem_erase hx
    have hy2 : x ∈ (((A.erase a1).erase a2).erase a3) := Finset.mem_of_mem_erase hy1
    have hy3 : x ∈ ((A.erase a1).erase a2) := Finset.mem_of_mem_erase hy2
    have hy4 : x ∈ (A.erase a1) := Finset.mem_of_mem_erase hy3
    have hy5 : x ∈ A := Finset.mem_of_mem_erase hy4
    exact A_pos x hy5
  have hPne : P ≠ 0 := Nat.pos_iff_ne_zero.mp hPpos
  have hPq_ne : (P:ℚ) ≠ 0 := by exact_mod_cast hPne
  have hPAne : PA ≠ 0 := Nat.pos_iff_ne_zero.mp PA_pos
  have hPAq_ne : (PA:ℚ) ≠ 0 := by exact_mod_cast hPAne
  have hderiv : (PA:ℚ) * (∑ p ∈ A, (1:ℚ)/p) = ∑ p ∈ A, ((PA/p:ℕ):ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpdiv : p ∣ PA := by
      refine ⟨(A.erase p).prod (fun x => x), ?_⟩
      unfold PA; rw [mul_comm]
      exact (Finset.prod_erase_mul A (fun x : ℕ => x) hp).symm
    have hpp : PA = p * (PA/p) := by
      rw [mul_comm]; exact (Nat.div_mul_cancel hpdiv).symm
    have hp0 : (p:ℚ) ≠ 0 := by have := A_pos p hp; exact_mod_cast (this.ne')
    have hcast : (PA:ℚ) = (p:ℚ)*((PA/p:ℕ):ℚ) := by
      have hc := congrArg (fun x : ℕ => (x:ℚ)) hpp
      rw [Nat.cast_mul] at hc
      exact hc
    rw [hcast]
    have hcomm : (p:ℚ) * ((PA/p:ℕ):ℚ) * (1/(p:ℚ)) = ((PA/p:ℕ):ℚ) * ((p:ℚ)*(1/(p:ℚ))) := by ring
    rw [hcomm]
    have hpp1 : (p:ℚ) * (1/(p:ℚ)) = 1 := by field_simp
    rw [hpp1, mul_one]
  have hd31 : ((PA/31:ℕ):ℚ) = (PA:ℚ)/31 := by
    have hpp31 : PA = 31 * (PA/31) := by
      rw [mul_comm]; exact (Nat.div_mul_cancel PA_dvd31).symm
    have hcast31 : (PA:ℚ) = (31:ℚ)*((PA/31:ℕ):ℚ) := by
      have hc := congrArg (fun x : ℕ => (x:ℚ)) hpp31
      rw [Nat.cast_mul] at hc
      exact hc
    rw [hcast31]; field_simp
  have hGAeq : (GAn:ℚ) = (PA:ℚ)*(∑ p ∈ A, (1:ℚ)/p) - 30*(PA:ℚ)/31 := by
    rw [hderiv]; unfold GAn
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [hd31]; ring
  have hkey : (GAn:ℚ) = (PA:ℚ)*((∑ p ∈ A, (1:ℚ)/p) - 30/31) := by
    rw [hGAeq]; ring
  have hSrel : (∑ p ∈ A, (1:ℚ)/p) - 30/31
      = 1/(a1:ℚ) + 1/(a2:ℚ) + 1/(a3:ℚ) + 1/(a4:ℚ) + 1/(a5:ℚ)
        - 1/(b1:ℚ) - 1/(b2:ℚ) - 1/(b3:ℚ) - 1/(b4:ℚ) - 1/(b5:ℚ)
        - 900/(31*(P:ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) := by
    linear_combination hA
  have hGAd : (GAn:ℚ)
      = (PA:ℚ)*(1/(a1:ℚ)+1/(a2:ℚ)+1/(a3:ℚ)+1/(a4:ℚ)+1/(a5:ℚ)-1/(b1:ℚ)-1/(b2:ℚ)-1/(b3:ℚ)-1/(b4:ℚ)-1/(b5:ℚ))
        - 900*(a1:ℚ)*(a2:ℚ)*(a3:ℚ)*(a4:ℚ)*(a5:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) := by
    rw [hkey, hSrel, hPAq]
    field_simp
  have hmul_div : ∀ p ∈ A, (PA:ℚ)*(1/(p:ℚ)) = ((PA/p:ℕ):ℚ) := by
    intro p hp
    have hpdiv : p ∣ PA := by
      refine ⟨(A.erase p).prod (fun x => x), ?_⟩
      unfold PA; rw [mul_comm]
      exact (Finset.prod_erase_mul A (fun x : ℕ => x) hp).symm
    have hpp : PA = p * (PA/p) := by
      rw [mul_comm]; exact (Nat.div_mul_cancel hpdiv).symm
    have hp0 : (p:ℚ) ≠ 0 := by have := A_pos p hp; exact_mod_cast (this.ne')
    have hcast : (PA:ℚ) = (p:ℚ)*((PA/p:ℕ):ℚ) := by
      have hc := congrArg (fun x : ℕ => (x:ℚ)) hpp
      rw [Nat.cast_mul] at hc
      exact hc
    rw [hcast]
    have hcomm : (p:ℚ) * ((PA/p:ℕ):ℚ) * (1/(p:ℚ)) = ((PA/p:ℕ):ℚ) * ((p:ℚ)*(1/(p:ℚ))) := by ring
    rw [hcomm]
    have hpp1 : (p:ℚ) * (1/(p:ℚ)) = 1 := by field_simp
    rw [hpp1, mul_one]
  set X : ℤ := (b1:ℤ)*(b2:ℤ)*(b3:ℤ)*(b4:ℤ)*(b5:ℤ)*GAn
      - (b1:ℤ)*(b2:ℤ)*(b3:ℤ)*(b4:ℤ)*(b5:ℤ)*( ((PA/a1:ℕ):ℤ) + ((PA/a2:ℕ):ℤ) + ((PA/a3:ℕ):ℤ) + ((PA/a4:ℕ):ℤ) + ((PA/a5:ℕ):ℤ) )
      + (PA:ℤ)*( (b2:ℤ)*(b3:ℤ)*(b4:ℤ)*(b5:ℤ) + (b1:ℤ)*(b3:ℤ)*(b4:ℤ)*(b5:ℤ) + (b1:ℤ)*(b2:ℤ)*(b4:ℤ)*(b5:ℤ) + (b1:ℤ)*(b2:ℤ)*(b3:ℤ)*(b5:ℤ) + (b1:ℤ)*(b2:ℤ)*(b3:ℤ)*(b4:ℤ) ) with hXdef
  have hXq : (X:ℚ) = -900*(a1:ℚ)*(a2:ℚ)*(a3:ℚ)*(a4:ℚ)*(a5:ℚ)/31 := by
    rw [hXdef]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    have h1 := hmul_div a1 ha1
    have h2 := hmul_div a2 ha2
    have h3 := hmul_div a3 ha3
    have h4 := hmul_div a4 ha4
    have h5 := hmul_div a5 ha5
    rw [← h1, ← h2, ← h3, ← h4, ← h5]
    rw [hGAd]
    field_simp
    ring
  have hXd : (31:ℤ)*X = -900*(a1:ℤ)*(a2:ℤ)*(a3:ℤ)*(a4:ℤ)*(a5:ℤ) := by
    have h2 : (31:ℚ)*(X:ℚ) = (((-900*(a1:ℤ)*(a2:ℤ)*(a3:ℤ)*(a4:ℤ)*(a5:ℤ)) : ℤ) : ℚ) := by
      rw [hXq]; push_cast; ring
    exact_mod_cast h2
  have hdvd : (31:ℤ) ∣ 900*(a1:ℤ)*(a2:ℤ)*(a3:ℤ)*(a4:ℤ)*(a5:ℤ) := by
    refine ⟨-X, ?_⟩
    linear_combination hXd
  have h31pZ : Prime (31:ℤ) := by
    have h31p : Nat.Prime 31 := by norm_num
    exact Nat.prime_iff_prime_int.mp h31p
  have hndvd900 : ¬ ((31:ℤ) ∣ 900) := by decide
  have hdvd2 : (31:ℤ) ∣ 900*((a1:ℤ)*((a2:ℤ)*((a3:ℤ)*((a4:ℤ)*(a5:ℤ))))) := by
    have hpeq : (900:ℤ)*(a1:ℤ)*(a2:ℤ)*(a3:ℤ)*(a4:ℤ)*(a5:ℤ) = 900*((a1:ℤ)*((a2:ℤ)*((a3:ℤ)*((a4:ℤ)*(a5:ℤ))))) := by ring
    rw [← hpeq]; exact hdvd
  rcases h31pZ.dvd_mul.mp hdvd2 with hc | hc
  · exact absurd hc hndvd900
  · rcases h31pZ.dvd_mul.mp hc with hd | hd
    · exact Or.inl (A_div31 a1 ha1 (by exact_mod_cast hd))
    · rcases h31pZ.dvd_mul.mp hd with he | he
      · exact Or.inr (Or.inl (A_div31 a2 ha2 (by exact_mod_cast he)))
      · rcases h31pZ.dvd_mul.mp he with hf | hf
        · exact Or.inr (Or.inr (Or.inl (A_div31 a3 ha3 (by exact_mod_cast hf))))
        · rcases h31pZ.dvd_mul.mp hf with hg | hg
          · exact Or.inr (Or.inr (Or.inr (Or.inl (A_div31 a4 ha4 (by exact_mod_cast hg)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (A_div31 a5 ha5 (by exact_mod_cast hg)))))
-- simp.AI include end: card56_five_swap_needs_31

-- simp.AI include begin: card56_five_swap_31_ineq_excluded sha256=9e5f87b5795e1a4073a7adc2fabfdb957040af91f66e918c56473eebd6d80789
def AY : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,231,233,239,241,251,257,263,269,271,277}

theorem A_sum_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := by
  change (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p) < 99/100
  norm_num [Finset.sum_insert]

theorem A_le277 : ∀ p ∈ A, p ≤ 277 := by decide
theorem A_posA : ∀ p ∈ A, 0 < p := by decide
theorem AY_le277 : ∀ p ∈ AY, p ≤ 277 := by decide
theorem AY_posA : ∀ p ∈ AY, 0 < p := by decide

theorem card56_five_swap_31_ineq_excluded (x y z w b1 b2 b3 b4 b5 : ℕ)
    (hx : x ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hy : y ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,231,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hz : z ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hw : w ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hb1 : 281 ≤ b1) (hb2 : 281 ≤ b2) (hb3 : 281 ≤ b3) (hb4 : 281 ≤ b4) (hb5 : 281 ≤ b5)
    (h : 1 - (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))) : False := by
  have h' : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) := h
  have hxA : x ∈ A := hx
  have hzA : z ∈ A := hz
  have hwA : w ∈ A := hw
  have hyAY : y ∈ AY := hy
  have hL1 : (1:ℚ)/100 ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) := by linarith [A_sum_lt]
  have h2x : (1:ℚ)/277 ≤ 1/(x:ℚ) := by
    apply one_div_le_one_div_of_le (a := (x:ℚ)) (b := 277)
    · exact_mod_cast A_posA x hxA
    · exact_mod_cast A_le277 x hxA
  have h2y : (1:ℚ)/277 ≤ 1/(y:ℚ) := by
    apply one_div_le_one_div_of_le (a := (y:ℚ)) (b := 277)
    · exact_mod_cast AY_posA y hyAY
    · exact_mod_cast AY_le277 y hyAY
  have h2z : (1:ℚ)/277 ≤ 1/(z:ℚ) := by
    apply one_div_le_one_div_of_le (a := (z:ℚ)) (b := 277)
    · exact_mod_cast A_posA z hzA
    · exact_mod_cast A_le277 z hzA
  have h2w : (1:ℚ)/277 ≤ 1/(w:ℚ) := by
    apply one_div_le_one_div_of_le (a := (w:ℚ)) (b := 277)
    · exact_mod_cast A_posA w hwA
    · exact_mod_cast A_le277 w hwA
  have hb1q : (281:ℚ) ≤ (b1:ℚ) := by exact_mod_cast hb1
  have hb2q : (281:ℚ) ≤ (b2:ℚ) := by exact_mod_cast hb2
  have hb3q : (281:ℚ) ≤ (b3:ℚ) := by exact_mod_cast hb3
  have hb4q : (281:ℚ) ≤ (b4:ℚ) := by exact_mod_cast hb4
  have hb5q : (281:ℚ) ≤ (b5:ℚ) := by exact_mod_cast hb5
  have hb12 : (281:ℚ)*281 ≤ (b1:ℚ)*(b2:ℚ) :=
    mul_le_mul hb1q hb2q (by norm_num) (by positivity)
  have hb123 : (281:ℚ)*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by
    have hh := mul_le_mul hb12 hb3q (by norm_num : (0:ℚ) ≤ 281) (by positivity)
    simpa [mul_assoc] using hh
  have hb1234 : (281:ℚ)*281*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ) := by
    have hh := mul_le_mul hb123 hb4q (by norm_num : (0:ℚ) ≤ 281) (by positivity)
    simpa [mul_assoc] using hh
  have hb12345 : (281:ℚ)*281*281*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ) := by
    have hh := mul_le_mul hb1234 hb5q (by norm_num : (0:ℚ) ≤ 281) (by positivity)
    simpa [mul_assoc] using hh
  have hden : (31:ℚ)*(281:ℚ)^5 ≤ 31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ) := by
    have h1 : (281:ℚ)^5 = (281:ℚ)*281*281*281*281 := by norm_num
    rw [h1]
    have hm := mul_le_mul_of_nonneg_left hb12345 (by norm_num : (0:ℚ) ≤ 31)
    nlinarith [hm]
  have hinv : (1:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) ≤ 1/(31*(281:ℚ)^5) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact hden
  have htiny : (900:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) ≤ 900/(31*(281:ℚ)^5) := by
    have hp := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℚ) ≤ 900)
    simpa only [mul_one_div] using hp
  have h2b1 : (1:ℚ)/(b1:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b1:ℚ))
    · norm_num
    · exact_mod_cast hb1
  have h2b2 : (1:ℚ)/(b2:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b2:ℚ))
    · norm_num
    · exact_mod_cast hb2
  have h2b3 : (1:ℚ)/(b3:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b3:ℚ))
    · norm_num
    · exact_mod_cast hb3
  have h2b4 : (1:ℚ)/(b4:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b4:ℚ))
    · norm_num
    · exact_mod_cast hb4
  have h2b5 : (1:ℚ)/(b5:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b5:ℚ))
    · norm_num
    · exact_mod_cast hb5
  have hRHS : (1:ℚ)/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))
       ≤ 5/281 + 900/(31*(281:ℚ)^5) := by
    linarith [h2b1, h2b2, h2b3, h2b4, h2b5, htiny]
  have hLHS : (1:ℚ)/100 + 4/277
       ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ) := by
    linarith [hL1, h2x, h2y, h2z, h2w]
  have hgt : (5/281 : ℚ) + 900/(31*(281:ℚ)^5) < (1:ℚ)/100 + 4/277 := by norm_num
  linarith [h', hLHS, hRHS, hgt]
-- simp.AI include end: card56_five_swap_31_ineq_excluded

def P5 (a b c d e : ℕ) : ℕ := (((((A.erase a).erase b).erase c).erase d).erase e).prod (fun x => x)

theorem P5_swap12 : ∀ a b c d e : ℕ, P5 a b c d e = P5 b a c d e := by
  intro a b c d e; unfold P5; rw [Finset.erase_right_comm (a := a) (b := b)]

theorem P5_swap23 : ∀ a b c d e : ℕ, P5 a b c d e = P5 a c b d e := by
  intro a b c d e; unfold P5; rw [Finset.erase_right_comm (s := A.erase a) (a := b) (b := c)]

theorem P5_swap34 : ∀ a b c d e : ℕ, P5 a b c d e = P5 a b d c e := by
  intro a b c d e; unfold P5; rw [Finset.erase_right_comm (s := (A.erase a).erase b) (a := c) (b := d)]

theorem P5_swap45 : ∀ a b c d e : ℕ, P5 a b c d e = P5 a b c e d := by
  intro a b c d e; unfold P5; rw [Finset.erase_right_comm (s := ((A.erase a).erase b).erase c) (a := d) (b := e)]

theorem A_sub_AY : A ⊆ AY := by decide

theorem card56_five_swap_excluded (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ)
    (ha1 : a1 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha2 : a2 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha3 : a3 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha4 : a4 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha5 : a5 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hne12 : a1 ≠ a2) (hne13 : a1 ≠ a3) (hne14 : a1 ≠ a4) (hne15 : a1 ≠ a5)
    (hne23 : a2 ≠ a3) (hne24 : a2 ≠ a4) (hne25 : a2 ≠ a5)
    (hne34 : a3 ≠ a4) (hne35 : a3 ≠ a5) (hne45 : a4 ≠ a5)
    (hb1 : 281 ≤ b1) (hb2 : 281 ≤ b2) (hb3 : 281 ≤ b3) (hb4 : 281 ≤ b4) (hb5 : 281 ≤ b5)
    (h : (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p)
          - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ) - 1/(a4:ℚ) - 1/(a5:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
          = (30:ℚ)/31 - 900 / (31 * (((((((({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ).erase a1).erase a2).erase a3).erase a4).erase a5).prod (fun x => x) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ))) :
    False := by
  have ha1A : a1 ∈ A := ha1
  have ha2A : a2 ∈ A := ha2
  have ha3A : a3 ∈ A := ha3
  have ha4A : a4 ∈ A := ha4
  have ha5A : a5 ∈ A := ha5
  have hA : (∑ p ∈ A, (1:ℚ)/p) - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ) - 1/(a4:ℚ) - 1/(a5:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P5 a1 a2 a3 a4 a5 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ)) := h
  have hb1ne : b1 ≠ 0 := by omega
  have hb2ne : b2 ≠ 0 := by omega
  have hb3ne : b3 ≠ 0 := by omega
  have hb4ne : b4 ≠ 0 := by omega
  have hb5ne : b5 ≠ 0 := by omega
  have key : ∀ (x y z w : ℕ), x ∈ A → y ∈ A → z ∈ A → w ∈ A →
      ((∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(x:ℚ) - 1/(y:ℚ) - 1/(z:ℚ) - 1/(w:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P5 31 x y z w : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ))) → False := by
    intro x y z w hx hy hz hw hxyzw
    have hid : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ)
         = 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
           + (900:ℚ)/(31 * (P5 31 x y z w : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ)) := by
      linear_combination -hxyzw
    have hPpos : 0 < P5 31 x y z w := by
      unfold P5
      apply Finset.prod_pos
      intro t ht
      have h1 : t ∈ ((((A.erase 31).erase x).erase y).erase z) := Finset.mem_of_mem_erase ht
      have h2 : t ∈ (((A.erase 31).erase x).erase y) := Finset.mem_of_mem_erase h1
      have h3 : t ∈ ((A.erase 31).erase x) := Finset.mem_of_mem_erase h2
      have h4 : t ∈ (A.erase 31) := Finset.mem_of_mem_erase h3
      have h5 : t ∈ A := Finset.mem_of_mem_erase h4
      exact A_posA t h5
    have hP1 : (1:ℚ) ≤ (P5 31 x y z w : ℚ) := by
      have : (1:ℕ) ≤ P5 31 x y z w := hPpos
      exact_mod_cast this
    have hBpos : (0:ℚ) < (b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ) := by positivity
    have hscale : 1 * ((b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))
        ≤ (P5 31 x y z w : ℚ) * ((b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) :=
      mul_le_mul_of_nonneg_right hP1 (by positivity : (0:ℚ) ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))
    have hden : (31:ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)
        ≤ 31*(P5 31 x y z w : ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ) := by nlinarith [hscale]
    have hinv : (1:ℚ)/(31*(P5 31 x y z w : ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))
        ≤ 1/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) := by
      apply one_div_le_one_div_of_le
      · nlinarith [hBpos]
      · exact hden
    have hsmall : (900:ℚ)/(31*(P5 31 x y z w : ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))
        ≤ 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) := by
      have hp := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℚ) ≤ 900)
      simpa only [mul_one_div] using hp
    have hineq : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
          + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) := by
      linarith [hid, hsmall]
    exact card56_five_swap_31_ineq_excluded x y z w b1 b2 b3 b4 b5 hx (A_sub_AY hy) hz hw hb1 hb2 hb3 hb4 hb5 hineq
  have h31 := card56_five_swap_needs_31 a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 ha1 ha2 ha3 ha4 ha5 hne12 hne13 hne14 hne15 hne23 hne24 hne25 hne34 hne35 hne45 hb1ne hb2ne hb3ne hb4ne hb5ne h
  rcases h31 with h1 | h2 | h3 | h4 | h5
  · subst a1
    exact key a2 a3 a4 a5 ha2A ha3A ha4A ha5A hA
  · subst a2
    rw [P5_swap12 a1 31 a3 a4 a5] at hA
    have hnorm : (∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a3:ℚ) - 1/(a4:ℚ) - 1/(a5:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P5 31 a1 a3 a4 a5 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ)) := by
      linear_combination hA
    exact key a1 a3 a4 a5 ha1A ha3A ha4A ha5A hnorm
  · subst a3
    rw [P5_swap23 a1 a2 31 a4 a5, P5_swap12 a1 31 a2 a4 a5] at hA
    have hnorm : (∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a4:ℚ) - 1/(a5:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P5 31 a1 a2 a4 a5 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ)) := by
      linear_combination hA
    exact key a1 a2 a4 a5 ha1A ha2A ha4A ha5A hnorm
  · subst a4
    rw [P5_swap34 a1 a2 a3 31 a5, P5_swap23 a1 a2 31 a3 a5, P5_swap12 a1 31 a2 a3 a5] at hA
    have hnorm : (∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ) - 1/(a5:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P5 31 a1 a2 a3 a5 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ)) := by
      linear_combination hA
    exact key a1 a2 a3 a5 ha1A ha2A ha3A ha5A hnorm
  · subst a5
    rw [P5_swap45 a1 a2 a3 a4 31, P5_swap34 a1 a2 a3 31 a4, P5_swap23 a1 a2 31 a3 a4, P5_swap12 a1 31 a2 a3 a4] at hA
    have hnorm : (∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ) - 1/(a4:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P5 31 a1 a2 a3 a4 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) * (b4:ℚ) * (b5:ℚ)) := by
      linear_combination hA
    exact key a1 a2 a3 a4 ha1A ha2A ha3A ha4A hnorm
