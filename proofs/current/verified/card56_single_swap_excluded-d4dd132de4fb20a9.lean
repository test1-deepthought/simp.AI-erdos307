import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open Finset

def A : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def PA : ℕ := A.prod (fun x => x)
def GAn : ℤ := (∑ p ∈ A, ((PA / p : ℕ) : ℤ)) - 30 * ((PA / 31 : ℕ) : ℤ)
def D1 : ℤ := ((PA / 31 : ℕ) : ℤ) - GAn
def N1 : ℤ := 900 + 31 * ((PA / 31 : ℕ) : ℤ)

theorem A_pos : ∀ p ∈ A, 0 < p := by decide
theorem A_31mem : (31:ℕ) ∈ A := by decide
theorem A_div31 : ∀ p ∈ A, 31 ∣ p → p = 31 := by decide
theorem PA_dvd31 : 31 ∣ PA := by
  unfold PA
  exact Finset.dvd_prod_of_mem (fun x => x) A_31mem
theorem no_integer_b : ¬ (D1 ∣ N1) := by decide
theorem PA_pos : 0 < PA := by
  unfold PA
  exact Finset.prod_pos (fun p hp => A_pos p hp)

theorem card56_single_swap_excluded (a b : ℕ) (ha : a ∈ A) (hb : b ≠ 0)
    (h : (∑ p ∈ A, (1:ℚ)/p) - 1/(a:ℚ) + 1/(b:ℚ)
          = (30:ℚ)/31 - 900 / (31 * (((A.erase a).prod (fun x => x) : ℕ) : ℚ) * (b:ℚ))) :
    False := by
  have haN : a ≠ 0 := (A_pos a ha).ne'
  have ha0q : (a:ℚ) ≠ 0 := by exact_mod_cast haN
  have hb0q : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have h31q : (31:ℚ) ≠ 0 := by norm_num
  set Pa : ℕ := (A.erase a).prod (fun x => x) with hPa
  set S : ℚ := ∑ p ∈ A, (1:ℚ)/p with hS
  have hPaN : Pa * a = PA := by
    rw [hPa]; unfold PA
    exact Finset.prod_erase_mul A (fun x : ℕ => x) ha
  have hPAq : (PA:ℚ) = (Pa:ℚ)*(a:ℚ) := by
    rw [← hPaN]; push_cast; ring
  have Pa0q : (Pa:ℚ) ≠ 0 := by
    have hP : Pa ≠ 0 := by
      intro hzero
      have hPA0 : PA = 0 := by rw [← hPaN, hzero, zero_mul]
      exact (ne_of_gt PA_pos) hPA0
    exact_mod_cast hP
  have hderiv : (PA:ℚ) * S = ∑ p ∈ A, ((PA/p:ℕ):ℚ) := by
    rw [hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpdiv : p ∣ PA := by
      refine ⟨(A.erase p).prod (fun x => x), ?_⟩
      unfold PA; rw [mul_comm]
      exact (Finset.prod_erase_mul A (fun x : ℕ => x) hp).symm
    have hpp : PA = p * (PA/p) := by
      rw [mul_comm]; exact (Nat.div_mul_cancel hpdiv).symm
    have hp0 : (p:ℚ) ≠ 0 := by
      have := A_pos p hp; exact_mod_cast (this.ne')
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
  have hGAeq : (GAn : ℚ) = (PA:ℚ)*S - 30*(PA:ℚ)/31 := by
    rw [hderiv]; unfold GAn
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [hd31]; ring
  have key : (PA:ℚ) * (S - 30/31) = (GAn:ℚ) := by
    rw [hGAeq]; ring
  have key3 : (PA:ℚ) / (a:ℚ) = (Pa:ℚ) := by
    rw [hPAq]; field_simp
  have e1 : (1:ℚ)/(a:ℚ) * (PA:ℚ) = (Pa:ℚ) := by
    rw [one_div, inv_mul_eq_div]; exact key3
  have e2 : (1:ℚ)/(b:ℚ) * (PA:ℚ) = (PA:ℚ)/(b:ℚ) := by
    rw [one_div, inv_mul_eq_div]
  have e3 : (S - 30/31)*(PA:ℚ) = (GAn:ℚ) := by rw [mul_comm]; exact key
  have e4 : (900/(31*(Pa:ℚ)*(b:ℚ)))*(PA:ℚ) = 900*(a:ℚ)/(31*(b:ℚ)) := by
    rw [hPAq]; field_simp
  have h1 : (1:ℚ)/(a:ℚ) - 1/(b:ℚ) = S - 30/31 + 900/(31*(Pa:ℚ)*(b:ℚ)) := by
    linear_combination -h
  have h2 : (Pa:ℚ) - (PA:ℚ)/(b:ℚ) = (GAn:ℚ) + 900*(a:ℚ)/(31*(b:ℚ)) := by
    have hm := congrArg (fun x : ℚ => x * (PA:ℚ)) h1
    rw [sub_mul, add_mul, e1, e2, e3, e4] at hm
    exact hm
  have hE : (31:ℚ)*(Pa:ℚ)*(b:ℚ) - 31*(Pa:ℚ)*(a:ℚ) - 31*(GAn:ℚ)*(b:ℚ) = 900*(a:ℚ) := by
    have hh := h2
    field_simp at hh
    rw [hPAq] at hh
    linear_combination hh
  set K : ℤ := (Pa:ℤ)*((b:ℤ)-(a:ℤ)) - GAn*(b:ℤ) with hKdef
  have h2c : ((31:ℤ)*K : ℚ) = 900*(a:ℚ) := by
    rw [hKdef]; push_cast
    linear_combination hE
  have hK : (31:ℤ)*K = 900*(a:ℤ) := by exact_mod_cast h2c
  have h31p : Nat.Prime 31 := by norm_num
  have h31pZ : Prime (31:ℤ) := Nat.prime_iff_prime_int.mp h31p
  have hdvd : (31:ℤ) ∣ 900*(a:ℤ) := ⟨K, hK.symm⟩
  have hndvd900 : ¬ ((31:ℤ) ∣ 900) := by decide
  have h31aZ : (31:ℤ) ∣ (a:ℤ) := by
    rcases h31pZ.dvd_mul.mp hdvd with hc | hca
    · exact absurd hc hndvd900
    · exact hca
  have h31a : (31:ℕ) ∣ a := by exact_mod_cast h31aZ
  have ha31 : a = 31 := A_div31 a ha h31a
  subst ha31
  have hPa31 : (A.erase 31).prod (fun x => x) = (PA/31 : ℕ) := by
    have hpp2 : (A.erase 31).prod (fun x => x) * 31 = PA := by
      unfold PA; exact Finset.prod_erase_mul A (fun x : ℕ => x) A_31mem
    have hpp3 : PA/31 * 31 = PA := Nat.div_mul_cancel PA_dvd31
    have heq : (A.erase 31).prod (fun x => x) * 31 = PA/31 * 31 := by rw [hpp2, hpp3]
    exact mul_right_cancel₀ (by decide : (31:ℕ) ≠ 0) heq
  have hPa_eq : Pa = (PA/31 : ℕ) := by rw [hPa]; exact hPa31
  have hK900 : K = 900 := by omega
  have hKpa : (Pa:ℤ)*((b:ℤ)-31) - GAn*(b:ℤ) = 900 := by
    rw [hK900] at hKdef
    simpa using hKdef.symm
  have hbD : (b:ℤ) * D1 = N1 := by
    have hc : ((PA/31:ℕ):ℤ)*((b:ℤ)-31) - GAn*(b:ℤ)
        = (b:ℤ)*(((PA/31:ℕ):ℤ) - GAn) - 31*((PA/31:ℕ):ℤ) := by ring
    have h' := hKpa
    rw [hPa_eq] at h'
    rw [hc] at h'
    unfold D1 N1
    omega
  have hdvdD : D1 ∣ N1 := ⟨(b:ℤ), by rw [mul_comm]; exact hbD.symm⟩
  exact no_integer_b hdvdD
