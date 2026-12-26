import Mathlib

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem sqf_of_prime (p : ℕ) (hp : Nat.Prime p) : Squarefree p := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  have hxmem : x ∣ p := dvd_trans (dvd_mul_right x x) hdvd
  rcases hp.eq_one_or_self_of_dvd x hxmem with h1 | h1
  · exact hx.ne_one h1
  · subst h1
    have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]

theorem pf_of_prime (p : ℕ) (hp : Nat.Prime p) : p.primeFactors = {p} := by
  simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) hp

theorem pf_210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  have e1 : (210 : ℕ) = 2 * 105 := by norm_num
  have e2 : (105 : ℕ) = 3 * 35 := by norm_num
  have e3 : (35 : ℕ) = 5 * 7 := by norm_num
  rw [e1, Nat.primeFactors_mul (by norm_num) (by norm_num), e2,
    Nat.primeFactors_mul (by norm_num) (by norm_num), e3,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    pf_of_prime 2 (by norm_num), pf_of_prime 3 (by norm_num),
    pf_of_prime 5 (by norm_num), pf_of_prime 7 (by norm_num)]
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

theorem pf_247 : (247 : ℕ).primeFactors = {13, 19} := by
  have e : (247 : ℕ) = 13 * 19 := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
    pf_of_prime 13 (by norm_num), pf_of_prime 19 (by norm_num)]
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

theorem deficiency_210_base :
    Squarefree 210 ∧
      Nat.Coprime 210 (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) ∧
      (1 : ℚ) < ∑ p ∈ (210 : ℕ).primeFactors, (p : ℚ)⁻¹ ∧
      (∑ q ∈ (∑ p ∈ (210 : ℕ).primeFactors, 210 / p).primeFactors,
          (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) / q) < 210 := by
  have hd : (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) = 247 := by
    rw [pf_210]
    simp
  have hd2 : (∑ q ∈ (247 : ℕ).primeFactors, 247 / q) = 32 := by
    rw [pf_247]
    simp
  have hsq : Squarefree 210 := by
    have e : (210 : ℕ) = 7 * (5 * (3 * 2)) := by norm_num
    rw [e]
    rw [Nat.squarefree_mul (by norm_num : Nat.Coprime 7 (5 * (3 * 2)))]
    refine ⟨sqf_of_prime 7 (by norm_num), ?_⟩
    rw [Nat.squarefree_mul (by norm_num : Nat.Coprime 5 (3 * 2))]
    refine ⟨sqf_of_prime 5 (by norm_num), ?_⟩
    rw [Nat.squarefree_mul (by norm_num : Nat.Coprime 3 2)]
    exact ⟨sqf_of_prime 3 (by norm_num), sqf_of_prime 2 (by norm_num)⟩
  refine ⟨hsq, ?_, ?_, ?_⟩
  · rw [hd]
    norm_num
  · rw [pf_210]
    simp
    norm_num
  · rw [hd, hd2]
    norm_num
