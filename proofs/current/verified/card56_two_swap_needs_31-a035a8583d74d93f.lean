import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open Finset

def A : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def PA : ℕ := A.prod (fun x => x)
def GAn : ℤ := (∑ p ∈ A, ((PA / p : ℕ) : ℤ)) - 30 * ((PA / 31 : ℕ) : ℤ)

theorem A_pos : ∀ p ∈ A, 0 < p := by decide
theorem A_31mem : (31:ℕ) ∈ A := by decide
theorem A_div31 : ∀ p ∈ A, 31 ∣ p → p = 31 := by decide
theorem PA_dvd31 : 31 ∣ PA := by
  unfold PA
  exact Finset.dvd_prod_of_mem (fun x => x) A_31mem
theorem PA_pos : 0 < PA := by
  unfold PA
  exact Finset.prod_pos (fun p hp => A_pos p hp)

theorem card56_two_swap_needs_31_aux (a1 a2 b1 b2 : ℕ)
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hne : a1 ≠ a2)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (h : (∑ p ∈ A, (1:ℚ)/p) - 1/(a1:ℚ) - 1/(a2:ℚ) + 1/(b1:ℚ) + 1/(b2:ℚ)
          = (30:ℚ)/31 - 900 / (31 * (((((A.erase a1).erase a2).prod (fun x => x)) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ))) :
    a1 = 31 ∨ a2 = 31 := by
  have ha1N : a1 ≠ 0 := (A_pos a1 ha1).ne'
  have ha2N : a2 ≠ 0 := (A_pos a2 ha2).ne'
  have ha1q : (a1:ℚ) ≠ 0 := by exact_mod_cast ha1N
  have ha2q : (a2:ℚ) ≠ 0 := by exact_mod_cast ha2N
  have hb1q : (b1:ℚ) ≠ 0 := by exact_mod_cast hb1
  have hb2q : (b2:ℚ) ≠ 0 := by exact_mod_cast hb2
  have h31q : (31:ℚ) ≠ 0 := by norm_num
  set P2v : ℕ := ((A.erase a1).erase a2).prod (fun x => x) with hP2def
  have hP2cast : (((((A.erase a1).erase a2).prod (fun x => x)) : ℕ) : ℚ) = (P2v:ℚ) := by rw [hP2def]
  rw [hP2cast] at h
  have hP2pos : 0 < P2v := by
    rw [hP2def]
    exact Finset.prod_pos (fun x hx => A_pos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
  have hP2q : (P2v:ℚ) ≠ 0 := by exact_mod_cast hP2pos.ne'
  have hA1 : (A.erase a1).prod (fun x => x) = a2 * P2v := by
    have hset : insert a2 ((A.erase a1).erase a2) = A.erase a1 :=
      Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hne, ha2⟩)
    rw [← hset]
    rw [Finset.prod_insert (s := (A.erase a1).erase a2) (f := fun x : ℕ => x) (by simp)]
  have hA0 : A.prod (fun x => x) = a1 * (A.erase a1).prod (fun x => x) := by
    have hins := Finset.prod_insert (s := A.erase a1) (f := fun x : ℕ => x) (a := a1) (by simp)
    rw [Finset.insert_erase ha1] at hins
    exact hins
  have hPAmult : P2v * a1 * a2 = PA := by
    unfold PA
    rw [hA0, hA1]
    ring
  have hPAq : (PA:ℚ) = (P2v:ℚ)*(a1:ℚ)*(a2:ℚ) := by
    rw [← hPAmult]; push_cast; ring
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
  have h1 : (∑ p ∈ A, (1:ℚ)/p) - 30/31
      = 1/(a1:ℚ) + 1/(a2:ℚ) - 1/(b1:ℚ) - 1/(b2:ℚ)
        - 900/(31*(P2v:ℚ)*(b1:ℚ)*(b2:ℚ)) := by
    linear_combination h
  have hG : (GAn:ℚ) = (PA:ℚ)*(1/(a1:ℚ) + 1/(a2:ℚ) - 1/(b1:ℚ) - 1/(b2:ℚ)
        - 900/(31*(P2v:ℚ)*(b1:ℚ)*(b2:ℚ))) := by
    rw [hkey, h1]
  have hfin : (31:ℚ)*(b1:ℚ)*(b2:ℚ)*(GAn:ℚ)
      - 31*(P2v:ℚ)*(a2:ℚ)*(b1:ℚ)*(b2:ℚ)
      - 31*(P2v:ℚ)*(a1:ℚ)*(b1:ℚ)*(b2:ℚ)
      + 31*(P2v:ℚ)*(a1:ℚ)*(a2:ℚ)*(b2:ℚ)
      + 31*(P2v:ℚ)*(a1:ℚ)*(a2:ℚ)*(b1:ℚ)
      = -900*(a1:ℚ)*(a2:ℚ) := by
    have hm := congrArg (fun x : ℚ => x * (31*(b1:ℚ)*(b2:ℚ))) hG
    rw [hPAq] at hm
    field_simp at hm
    linear_combination hm
  let M : ℤ := (b1:ℤ)*(b2:ℤ)*GAn
      - (P2v:ℤ)*(a2:ℤ)*(b1:ℤ)*(b2:ℤ)
      - (P2v:ℤ)*(a1:ℤ)*(b1:ℤ)*(b2:ℤ)
      + (a1:ℤ)*(a2:ℤ)*(P2v:ℤ)*(b2:ℤ)
      + (a1:ℤ)*(a2:ℤ)*(P2v:ℤ)*(b1:ℤ)
  have hMcast : (31:ℚ)*(M:ℚ) = -900*(a1:ℚ)*(a2:ℚ) := by
    have hMq : (M:ℚ) = (b1:ℚ)*(b2:ℚ)*(GAn:ℚ)
        - (P2v:ℚ)*(a2:ℚ)*(b1:ℚ)*(b2:ℚ)
        - (P2v:ℚ)*(a1:ℚ)*(b1:ℚ)*(b2:ℚ)
        + (a1:ℚ)*(a2:ℚ)*(P2v:ℚ)*(b2:ℚ)
        + (a1:ℚ)*(a2:ℚ)*(P2v:ℚ)*(b1:ℚ) := by
      simp only [M]; push_cast; ring
    rw [hMq]
    linear_combination hfin
  have hMd : (31:ℤ)*M = -900*(a1:ℤ)*(a2:ℤ) := by
    have h2 : (31:ℚ)*(M:ℚ) = ((-900*(a1:ℤ)*(a2:ℤ) : ℤ) : ℚ) := by
      rw [hMcast]; push_cast; ring
    exact_mod_cast h2
  have hdvdZ : (31:ℤ) ∣ 900*(a1:ℤ)*(a2:ℤ) := by
    refine ⟨-M, ?_⟩
    linear_combination hMd
  have h31pZ : Prime (31:ℤ) := by
    have h31p : Nat.Prime 31 := by norm_num
    exact Nat.prime_iff_prime_int.mp h31p
  have hndvd900 : ¬ ((31:ℤ) ∣ 900) := by decide
  rcases h31pZ.dvd_mul.mp hdvdZ with hc | hc
  · rcases h31pZ.dvd_mul.mp hc with hd | hd
    · exact absurd hd hndvd900
    · exact Or.inl (A_div31 a1 ha1 (by exact_mod_cast hd))
  · exact Or.inr (A_div31 a2 ha2 (by exact_mod_cast hc))

theorem card56_two_swap_needs_31 (a1 a2 b1 b2 : ℕ) : (a1 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ)) → (a2 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ)) → a1 ≠ a2 → b1 ≠ 0 → b2 ≠ 0 → ((∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p) - 1/(a1:ℚ) - 1/(a2:ℚ) + 1/(b1:ℚ) + 1/(b2:ℚ) = (30:ℚ)/31 - 900 / (31 * (((((({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ).erase a1).erase a2).prod (fun x => x)) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ))) → a1 = 31 ∨ a2 = 31 := by
  intro ha1 ha2 hne hb1 hb2 h
  exact card56_two_swap_needs_31_aux a1 a2 b1 b2 ha1 ha2 hne hb1 hb2 h
