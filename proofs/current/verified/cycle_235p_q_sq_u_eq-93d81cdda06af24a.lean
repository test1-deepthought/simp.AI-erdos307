import Mathlib
open Finset

theorem cycle_235p_q_sq_u_eq (p N q : ℕ)
    (hN : N = 31 * p + 30)
    (hderiv : (∑ u ∈ N.primeFactors, N / u) = 30 * p)
    (hq : q ∈ N.primeFactors) :
    ∃ u : ℤ, 1 ≤ u ∧ (q : ℤ) ^ 2 * u = (p : ℤ) * (30 * (q : ℤ) - 31) - 30 := by
  obtain ⟨hpq, hqN, hN0⟩ := Nat.mem_primeFactors.mp hq
  have hq2 : 2 ≤ q := hpq.two_le
  have hqm : (N / q) * q = N := Nat.div_mul_cancel hqN
  have hsplit : (∑ u ∈ N.primeFactors, N / u)
      = N / q + ∑ u ∈ N.primeFactors.erase q, N / u :=
    (Finset.add_sum_erase _ _ hq).symm
  have hne : (N.primeFactors.erase q).Nonempty := by
    by_contra hcon
    have hempty : N.primeFactors.erase q = ∅ := by
      by_contra hne2
      exact hcon (Finset.ne_empty_iff_nonempty.mp hne2)
    have hT : N.primeFactors = {q} := by
      rw [← Finset.insert_erase hq, hempty, Finset.insert_empty]
    have hsum : (∑ u ∈ N.primeFactors, N / u) = N / q := by
      rw [hT, Finset.sum_singleton]
    rw [hsum] at hderiv
    have h1 : q * (30 * p) = N := by
      rw [← hderiv, mul_comm]
      exact hqm
    rw [hN] at h1
    have h2 : 2 * (30 * p) ≤ 31 * p + 30 := by
      have h3 := Nat.mul_le_mul_right (30 * p) hq2
      rw [h1] at h3
      exact h3
    have hp1 : p ≤ 1 := by omega
    interval_cases p <;> omega
  have hcast : ((N / q : ℕ) : ℤ) + ∑ u ∈ N.primeFactors.erase q, ((N / u : ℕ) : ℤ)
      = ((30 * p : ℕ) : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hderiv
    rw [hsplit, Nat.cast_add, Nat.cast_sum] at h
    exact h
  have hAeq : ((30 * p : ℕ) : ℤ) - ((N / q : ℕ) : ℤ)
      = ∑ u ∈ N.primeFactors.erase q, ((N / u : ℕ) : ℤ) := by linarith
  have hApos : (0 : ℤ) < ((30 * p : ℕ) : ℤ) - ((N / q : ℕ) : ℤ) := by
    rw [hAeq]
    obtain ⟨u', hu'⟩ := hne
    have hu'T : u' ∈ N.primeFactors := Finset.mem_of_mem_erase hu'
    obtain ⟨hu'p, hu'dvd, _⟩ := Nat.mem_primeFactors.mp hu'T
    have h1 : 0 < N / u' :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hu'dvd) hu'p.pos
    have h2 : (0 : ℤ) < ((N / u' : ℕ) : ℤ) := by exact_mod_cast h1
    have h3 : ((N / u' : ℕ) : ℤ)
        ≤ ∑ u ∈ N.primeFactors.erase q, ((N / u : ℕ) : ℤ) :=
      Finset.single_le_sum (f := fun u : ℕ => ((N / u : ℕ) : ℤ))
        (fun u _ => by positivity) hu'
    linarith [h2, h3]
  have hterm : ∀ u ∈ N.primeFactors.erase q, (q : ℤ) ∣ ((N / u : ℕ) : ℤ) := by
    intro u hu
    obtain ⟨hune, huT⟩ := Finset.mem_erase.mp hu
    obtain ⟨hpu, huN, _⟩ := Nat.mem_primeFactors.mp huT
    have hNu : (N / u) * u = N := Nat.div_mul_cancel huN
    have hdvd : q ∣ (N / u) * u := by rw [hNu]; exact hqN
    rcases hpq.dvd_mul.mp hdvd with h | h
    · exact_mod_cast h
    · rcases hpu.eq_one_or_self_of_dvd q h with h1 | h1
      · omega
      · exact absurd h1 hune.symm
  have hdvd_sum : (q : ℤ) ∣ ∑ u ∈ N.primeFactors.erase q, ((N / u : ℕ) : ℤ) :=
    Finset.dvd_sum hterm
  have hdvdA : (q : ℤ) ∣ ((30 * p : ℕ) : ℤ) - ((N / q : ℕ) : ℤ) := by
    rw [hAeq]
    exact hdvd_sum
  obtain ⟨w, hw⟩ := hdvdA
  have hw' : (q : ℤ) * w = ((30 * p : ℕ) : ℤ) - ((N / q : ℕ) : ℤ) := hw.symm
  have hqposZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hpq.pos
  have hwge : 1 ≤ w := by
    by_contra hcon
    have hwle : w ≤ 0 := by omega
    have hle : (q : ℤ) * w ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hqposZ) hwle
    linarith [hw', hApos, hle]
  refine ⟨w, hwge, ?_⟩
  have h30 : ((30 * p : ℕ) : ℤ) = 30 * (p : ℤ) := by push_cast; ring
  have hqmq : (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hqm
    rw [Nat.cast_mul] at h
    rw [mul_comm (q : ℤ) ((N / q : ℕ) : ℤ)]
    exact h
  have hc : (N : ℤ) = 31 * (p : ℤ) + 30 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hN
    rw [Nat.cast_add, Nat.cast_mul] at h
    norm_num at h
    exact h
  have hinv : (q : ℤ) ^ 2 * w = (q : ℤ) * ((q : ℤ) * w) := by ring
  rw [hinv, hw']
  have hstep : (q : ℤ) * (((30 * p : ℕ) : ℤ) - ((N / q : ℕ) : ℤ))
      = (q : ℤ) * ((30 * p : ℕ) : ℤ) - (q : ℤ) * ((N / q : ℕ) : ℤ) := by ring
  rw [hstep, h30, hqmq, hc]
  ring
