import Mathlib

theorem cycle_det_quotient_positive_corrected (M N r s u v : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) : 1 ≤ u ∧ 1 ≤ v := by
  have hrs4 : 4 ≤ r * s := by
    have h1' : 2 * s ≤ r * s := Nat.mul_le_mul_right s hr
    omega
  have hcopS : Nat.Coprime (s ^ 2) (r * s - 1) := by
    have hg : Nat.Coprime s (r * s - 1) := by
      unfold Nat.Coprime
      have hdg := Nat.gcd_dvd_left s (r * s - 1)
      have hdr := Nat.gcd_dvd_right s (r * s - 1)
      have hd1 : Nat.gcd s (r * s - 1) ∣ r * s := by
        simpa [Nat.mul_comm] using dvd_mul_of_dvd_left hdg r
      have hsub : Nat.gcd s (r * s - 1) ∣ r * s - (r * s - 1) :=
        Nat.dvd_sub hd1 hdr
      have hone : r * s - (r * s - 1) = 1 := by omega
      rw [hone] at hsub
      exact Nat.dvd_one.mp hsub
    exact hg.pow_left 2
  constructor
  · by_contra hlt
    have hu : u = 0 := by omega
    rw [hu] at h1
    have hMeq : M = r * N := by
      have h : r * N = M := by simpa using h1
      exact h.symm
    rw [hMeq] at h2
    have hmul : s * (r * N) = r * s * N := by ring
    rw [hmul] at h2
    have hkey : s ^ 2 * v = (r * s - 1) * N := by
      have hrs1 : 1 ≤ r * s := by omega
      have ha : (r * s - 1) * N + N = r * s * N := by
        calc (r * s - 1) * N + N = (r * s - 1 + 1) * N := by ring
          _ = r * s * N := by rw [Nat.sub_add_cancel hrs1]
      omega
    have hdvd : s ^ 2 ∣ (r * s - 1) * N := ⟨v, hkey.symm⟩
    have hdvdN : s ^ 2 ∣ N := hcopS.dvd_of_dvd_mul_left hdvd
    have hss : s * s ∣ N := by simpa [pow_two] using hdvdN
    have hunit : IsUnit s := hsqN s hss
    have hs1 : s = 1 := by simpa using hunit
    omega
  · by_contra hlt
    have hv : v = 0 := by omega
    rw [hv] at h2
    have hNeq : N = s * M := by
      have h : s * M = N := by simpa using h2
      exact h.symm
    rw [hNeq] at h1
    have hmul : r * (s * M) = r * s * M := by ring
    rw [hmul] at h1
    have hcopR : Nat.Coprime (r ^ 2) (r * s - 1) := by
      have hg : Nat.Coprime r (r * s - 1) := by
        unfold Nat.Coprime
        have hdg := Nat.gcd_dvd_left r (r * s - 1)
        have hdr := Nat.gcd_dvd_right r (r * s - 1)
        have hd1 : Nat.gcd r (r * s - 1) ∣ r * s := by
          simpa [Nat.mul_comm] using dvd_mul_of_dvd_right hdg s
        have hsub : Nat.gcd r (r * s - 1) ∣ r * s - (r * s - 1) :=
          Nat.dvd_sub hd1 hdr
        have hone : r * s - (r * s - 1) = 1 := by omega
        rw [hone] at hsub
        exact Nat.dvd_one.mp hsub
      exact hg.pow_left 2
    have hkey : r ^ 2 * u = (r * s - 1) * M := by
      have hrs1 : 1 ≤ r * s := by omega
      have ha : (r * s - 1) * M + M = r * s * M := by
        calc (r * s - 1) * M + M = (r * s - 1 + 1) * M := by ring
          _ = r * s * M := by rw [Nat.sub_add_cancel hrs1]
      omega
    have hdvd : r ^ 2 ∣ (r * s - 1) * M := ⟨u, hkey.symm⟩
    have hdvdM : r ^ 2 ∣ M := hcopR.dvd_of_dvd_mul_left hdvd
    have hrr : r * r ∣ M := by simpa [pow_two] using hdvdM
    have hunit : IsUnit r := hsqM r hrr
    have hr1 : r = 1 := by simpa using hunit
    omega
