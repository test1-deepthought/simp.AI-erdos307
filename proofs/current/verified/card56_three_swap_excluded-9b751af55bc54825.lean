import Mathlib

open Finset

-- simp.AI include begin: card56_three_swap_needs_31 sha256=01986a250fc644d1d5e17604a8e938d972ebcf534fab0fb3d5d4e67ff2a4d21e
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def A : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def PA : ℕ := A.prod (fun x => x)
def GAn : ℤ := (∑ p ∈ A, ((PA / p : ℕ) : ℤ)) - 30 * ((PA / 31 : ℕ) : ℤ)

theorem A_pos : ∀ p ∈ A, 0 < p := by decide
theorem A_div31 : ∀ p ∈ A, 31 ∣ p → p = 31 := by decide
theorem PA_pos : 0 < PA := by
  unfold PA
  exact Finset.prod_pos (fun p hp => A_pos p hp)
theorem PA_dvd31 : 31 ∣ PA := by
  unfold PA
  exact Finset.dvd_prod_of_mem (fun x => x) (by decide : (31:ℕ) ∈ A)

theorem card56_three_swap_needs_31 (a1 a2 a3 b1 b2 b3 : ℕ)
    (ha1 : a1 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha2 : a2 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha3 : a3 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hne12 : a1 ≠ a2) (hne13 : a1 ≠ a3) (hne23 : a2 ≠ a3)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (h : (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p)
          - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
          = (30:ℚ)/31 - 900 / (31 * ((((((({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ).erase a1).erase a2).erase a3).prod (fun x => x)) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ))) :
    a1 = 31 ∨ a2 = 31 ∨ a3 = 31 := by
  have ha1N : a1 ≠ 0 := (A_pos a1 ha1).ne'
  have ha2N : a2 ≠ 0 := (A_pos a2 ha2).ne'
  have ha3N : a3 ≠ 0 := (A_pos a3 ha3).ne'
  have ha1q : (a1:ℚ) ≠ 0 := by exact_mod_cast ha1N
  have ha2q : (a2:ℚ) ≠ 0 := by exact_mod_cast ha2N
  have ha3q : (a3:ℚ) ≠ 0 := by exact_mod_cast ha3N
  have hb1q : (b1:ℚ) ≠ 0 := by exact_mod_cast hb1
  have hb2q : (b2:ℚ) ≠ 0 := by exact_mod_cast hb2
  have hb3q : (b3:ℚ) ≠ 0 := by exact_mod_cast hb3
  have h31q : (31:ℚ) ≠ 0 := by norm_num
  set P : ℕ := (((A.erase a1).erase a2).erase a3).prod (fun x => x) with hPdef
  have hA : (∑ p ∈ A, (1:ℚ)/p) - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
          = (30:ℚ)/31 - 900 / (31 * ((((((A.erase a1).erase a2).erase a3).prod (fun x => x)) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := h
  rw [← hPdef] at hA
  have h3mem : a3 ∈ (A.erase a1).erase a2 :=
    Finset.mem_erase.mpr ⟨Ne.symm hne23, Finset.mem_erase.mpr ⟨Ne.symm hne13, ha3⟩⟩
  have h2mem : a2 ∈ A.erase a1 := Finset.mem_erase.mpr ⟨Ne.symm hne12, ha2⟩
  have hprod3 : ((A.erase a1).erase a2).prod (fun x => x) = a3 * P := by
    simpa using (Finset.mul_prod_erase ((A.erase a1).erase a2) (fun x : ℕ => x) h3mem).symm
  have hprod2 : (A.erase a1).prod (fun x => x) = a2 * (((A.erase a1).erase a2).prod (fun x => x)) := by
    simpa using (Finset.mul_prod_erase (A.erase a1) (fun x : ℕ => x) h2mem).symm
  have hprodA : A.prod (fun x => x) = a1 * (A.erase a1).prod (fun x => x) := by
    simpa using (Finset.mul_prod_erase A (fun x : ℕ => x) ha1).symm
  have hPAmult : PA = a1 * (a2 * (a3 * P)) := by
    unfold PA
    rw [hprodA, hprod2, hprod3]
  have hPAmult' : PA = a1 * a2 * a3 * P := by rw [hPAmult]; ring
  have hPAq : (PA:ℚ) = (a1:ℚ)*(a2:ℚ)*(a3:ℚ)*(P:ℚ) := by
    rw [hPAmult']; push_cast; ring
  have hPpos : 0 < P := by
    rw [hPdef]
    apply Finset.prod_pos
    intro x hx
    have hy1 : x ∈ (A.erase a1).erase a2 := Finset.mem_of_mem_erase hx
    have hy2 : x ∈ A.erase a1 := Finset.mem_of_mem_erase hy1
    have hy3 : x ∈ A := Finset.mem_of_mem_erase hy2
    exact A_pos x hy3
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
      = 1/(a1:ℚ) + 1/(a2:ℚ) + 1/(a3:ℚ) - 1/(b1:ℚ) - 1/(b2:ℚ) - 1/(b3:ℚ)
        - 900/(31*(P:ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) := by
    linear_combination hA
  have hGAd : (GAn:ℚ)
      = (PA:ℚ)*(1/(a1:ℚ)+1/(a2:ℚ)+1/(a3:ℚ)-1/(b1:ℚ)-1/(b2:ℚ)-1/(b3:ℚ))
        - 900*(a1:ℚ)*(a2:ℚ)*(a3:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) := by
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
  set X : ℤ := (b1:ℤ)*(b2:ℤ)*(b3:ℤ)*GAn
      - (b1:ℤ)*(b2:ℤ)*(b3:ℤ)*( ((PA/a1:ℕ):ℤ) + ((PA/a2:ℕ):ℤ) + ((PA/a3:ℕ):ℤ) )
      + (PA:ℤ)*( (b2:ℤ)*(b3:ℤ) + (b1:ℤ)*(b3:ℤ) + (b1:ℤ)*(b2:ℤ) ) with hXdef
  have hXq : (X:ℚ) = -900*(a1:ℚ)*(a2:ℚ)*(a3:ℚ)/31 := by
    rw [hXdef]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    have h1 := hmul_div a1 ha1
    have h2 := hmul_div a2 ha2
    have h3 := hmul_div a3 ha3
    rw [← h1, ← h2, ← h3]
    rw [hGAd]
    field_simp
    ring
  have hXd : (31:ℤ)*X = -900*(a1:ℤ)*(a2:ℤ)*(a3:ℤ) := by
    have h2 : (31:ℚ)*(X:ℚ) = (((-900*(a1:ℤ)*(a2:ℤ)*(a3:ℤ)) : ℤ) : ℚ) := by
      rw [hXq]; push_cast; ring
    exact_mod_cast h2
  have hdvd : (31:ℤ) ∣ 900*(a1:ℤ)*(a2:ℤ)*(a3:ℤ) := by
    refine ⟨-X, ?_⟩
    linear_combination hXd
  have h31pZ : Prime (31:ℤ) := by
    have h31p : Nat.Prime 31 := by norm_num
    exact Nat.prime_iff_prime_int.mp h31p
  have hndvd900 : ¬ ((31:ℤ) ∣ 900) := by decide
  have hpeq : (900:ℤ)*(a1:ℤ)*(a2:ℤ)*(a3:ℤ) = 900*((a1:ℤ)*((a2:ℤ)*(a3:ℤ))) := by ring
  have hdvd2 : (31:ℤ) ∣ 900*((a1:ℤ)*((a2:ℤ)*(a3:ℤ))) := by
    rw [← hpeq]; exact hdvd
  rcases h31pZ.dvd_mul.mp hdvd2 with hc | hc
  · exact absurd hc hndvd900
  · rcases h31pZ.dvd_mul.mp hc with hd | hd
    · exact Or.inl (A_div31 a1 ha1 (by exact_mod_cast hd))
    · rcases h31pZ.dvd_mul.mp hd with he | he
      · exact Or.inr (Or.inl (A_div31 a2 ha2 (by exact_mod_cast he)))
      · exact Or.inr (Or.inr (A_div31 a3 ha3 (by exact_mod_cast he)))
-- simp.AI include end: card56_three_swap_needs_31

-- simp.AI include begin: card56_three_swap_31_ineq_excluded sha256=75dfeabc9d87084a37198a8a0c6e81136776c687cba4330ceff29044db0d9831
def LA : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277]

theorem LA_nodup : LA.Nodup := by decide
theorem LA_ge7 : ∀ p ∈ LA, 7 ≤ p := by decide
theorem LA_le277 : ∀ p ∈ LA, p ≤ 277 := by decide
theorem A_eq : A = LA.toFinset := by decide

theorem A_sum_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := by
  have h := List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) LA_nodup
  rw [A_eq, h]
  simp only [LA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem card56_three_swap_31_ineq_excluded (a2 a3 b1 b2 b3 : ℕ)
    (ha2 : a2 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha3 : a3 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hb1 : 281 ≤ b1) (hb2 : 281 ≤ b2) (hb3 : 281 ≤ b3)
    (h : 1 - (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p) + 1/(a2:ℚ) + 1/(a3:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ))) : False := by
  have h' : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a2:ℚ) + 1/(a3:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) := h
  have hS_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := A_sum_lt
  have ha2L : a2 ∈ LA := (List.mem_toFinset).mp (by rw [← A_eq]; exact ha2)
  have ha3L : a3 ∈ LA := (List.mem_toFinset).mp (by rw [← A_eq]; exact ha3)
  have ha2_le : a2 ≤ 277 := LA_le277 a2 ha2L
  have ha3_le : a3 ≤ 277 := LA_le277 a3 ha3L
  have ha2q_pos : (0:ℚ) < (a2:ℚ) := by
    have : 0 < a2 := by have := LA_ge7 a2 ha2L; omega
    exact_mod_cast this
  have ha3q_pos : (0:ℚ) < (a3:ℚ) := by
    have : 0 < a3 := by have := LA_ge7 a3 ha3L; omega
    exact_mod_cast this
  have hb1q : (0:ℚ) < (b1:ℚ) := by exact_mod_cast (by omega : 0 < b1)
  have hb2q : (0:ℚ) < (b2:ℚ) := by exact_mod_cast (by omega : 0 < b2)
  have hb3q : (0:ℚ) < (b3:ℚ) := by exact_mod_cast (by omega : 0 < b3)
  have hL1 : (1:ℚ)/100 ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) := by linarith [hS_lt]
  have hL2 : (1:ℚ)/277 ≤ 1/(a2:ℚ) := by
    apply one_div_le_one_div_of_le (a := (a2:ℚ)) (b := 277)
    · exact ha2q_pos
    · exact_mod_cast ha2_le
  have hL3 : (1:ℚ)/277 ≤ 1/(a3:ℚ) := by
    apply one_div_le_one_div_of_le (a := (a3:ℚ)) (b := 277)
    · exact ha3q_pos
    · exact_mod_cast ha3_le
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
  have hb1c : (281:ℚ) ≤ (b1:ℚ) := by exact_mod_cast hb1
  have hb2c : (281:ℚ) ≤ (b2:ℚ) := by exact_mod_cast hb2
  have hb3c : (281:ℚ) ≤ (b3:ℚ) := by exact_mod_cast hb3
  have hb12 : (281:ℚ)*281 ≤ (b1:ℚ)*(b2:ℚ) :=
    mul_le_mul hb1c hb2c (by norm_num) (by positivity)
  have hb123 : (281:ℚ)*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by
    have h1 := mul_le_mul hb12 hb3c (by norm_num : (0:ℚ) ≤ 281) (by positivity)
    simpa [mul_assoc] using h1
  have hden : (31:ℚ)*281*281*281 ≤ 31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by nlinarith [hb123]
  have hinv : (1:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) ≤ 1/(31*281*281*281) := by
    apply one_div_le_one_div_of_le
    · norm_num
    · exact hden
  have htiny : (900:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) ≤ 900/(31*281*281*281) := by
    have hp := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℚ) ≤ 900)
    simpa only [mul_one_div] using hp
  have hRHS : (1:ℚ)/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ))
       ≤ 3/281 + 900/(31*281*281*281) := by
    linarith [h2b1, h2b2, h2b3, htiny]
  have hLHS : (1:ℚ)/100 + 1/277 + 1/277
       ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a2:ℚ) + 1/(a3:ℚ) := by
    linarith [hL1, hL2, hL3]
  have hgt : (3/281 : ℚ) + 900/(31 * 281 * 281 * 281) < (1:ℚ)/100 + 1/277 + 1/277 := by norm_num
  linarith [h', hLHS, hRHS, hgt]
-- simp.AI include end: card56_three_swap_31_ineq_excluded
def P3 (a b c : ℕ) : ℕ := (((A.erase a).erase b).erase c).prod (fun x => x)

theorem card56_three_swap_excluded (a1 a2 a3 b1 b2 b3 : ℕ)
    (ha1 : a1 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha2 : a2 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha3 : a3 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hne12 : a1 ≠ a2) (hne13 : a1 ≠ a3) (hne23 : a2 ≠ a3)
    (hb1 : 281 ≤ b1) (hb2 : 281 ≤ b2) (hb3 : 281 ≤ b3)
    (h : (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p)
          - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
          = (30:ℚ)/31 - 900 / (31 * ((((((({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ).erase a1).erase a2).erase a3).prod (fun x => x)) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)))
    : False := by
  have hA : (∑ p ∈ A, (1:ℚ)/p)
          - 1/(a1:ℚ) - 1/(a2:ℚ) - 1/(a3:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
          = (30:ℚ)/31 - 900 / (31 * (P3 a1 a2 a3 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := h
  have swap12 : ∀ a b c : ℕ, P3 a b c = P3 b a c := by
    intro a b c
    unfold P3
    rw [Finset.erase_right_comm (a := a) (b := b)]
  have swap23 : ∀ a b c : ℕ, P3 a b c = P3 a c b := by
    intro a b c
    unfold P3
    rw [Finset.erase_right_comm (s := A.erase a) (a := b) (b := c)]
  have hb1ne : b1 ≠ 0 := by omega
  have hb2ne : b2 ≠ 0 := by omega
  have hb3ne : b3 ≠ 0 := by omega
  have key : ∀ (x y : ℕ), x ∈ A → y ∈ A →
      ((∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(x:ℚ) - 1/(y:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P3 31 x y : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ))) → False := by
    intro x y hx hy hxy
    have hid : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ)
         = 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
           + (900:ℚ)/(31 * (P3 31 x y : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := by
      linear_combination -hxy
    have hPpos : 0 < P3 31 x y := by
      unfold P3
      apply Finset.prod_pos
      intro z hz
      have hz3 : z ∈ (A.erase 31).erase x := Finset.mem_of_mem_erase hz
      have hz2 : z ∈ A.erase 31 := Finset.mem_of_mem_erase hz3
      have hz1 : z ∈ A := Finset.mem_of_mem_erase hz2
      have hzL : z ∈ LA := (List.mem_toFinset).mp (by rw [← A_eq]; exact hz1)
      have h7 := LA_ge7 z hzL
      omega
    have hP1 : (1:ℚ) ≤ (P3 31 x y : ℚ) := by
      have : (1:ℕ) ≤ P3 31 x y := hPpos
      exact_mod_cast this
    have hBpos : (0:ℚ) < (b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by positivity
    have hscale : 1 * ((b1:ℚ)*(b2:ℚ)*(b3:ℚ))
        ≤ (P3 31 x y : ℚ) * ((b1:ℚ)*(b2:ℚ)*(b3:ℚ)) :=
      mul_le_mul_of_nonneg_right hP1 (by positivity : (0:ℚ) ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ))
    have hden : (31:ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)
        ≤ 31*(P3 31 x y : ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by nlinarith [hscale]
    have hinv : (1:ℚ)/(31*(P3 31 x y : ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ))
        ≤ 1/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) := by
      apply one_div_le_one_div_of_le
      · nlinarith [hBpos]
      · exact hden
    have hsmall : (900:ℚ)/(31*(P3 31 x y : ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ))
        ≤ 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) := by
      have hp := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℚ) ≤ 900)
      simpa only [mul_one_div] using hp
    have hineq : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)) := by
      linarith [hid, hsmall]
    exact card56_three_swap_31_ineq_excluded x y b1 b2 b3 hx hy hb1 hb2 hb3 hineq
  have h31 := card56_three_swap_needs_31 a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hne12 hne13 hne23 hb1ne hb2ne hb3ne h
  rcases h31 with h1 | h2 | h3
  · subst a1
    exact key a2 a3 ha2 ha3 hA
  · subst a2
    rw [swap12 a1 31 a3] at hA
    have hnorm : (∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a3:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P3 31 a1 a3 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := by
      linear_combination hA
    exact key a1 a3 ha1 ha3 hnorm
  · subst a3
    rw [swap23 a1 a2 31, swap12 a1 31 a2] at hA
    have hnorm : (∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a2:ℚ)
        + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
        = (30:ℚ)/31 - 900 / (31 * (P3 31 a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := by
      linear_combination hA
    exact key a1 a2 ha1 ha2 hnorm
