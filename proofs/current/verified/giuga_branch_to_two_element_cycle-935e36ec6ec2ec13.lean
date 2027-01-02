theorem giuga_branch_to_two_element_cycle (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M) (hp : Nat.Prime (M - 2))
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∃ N : ℕ, 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧
      (∑ q ∈ N.primeFactors, N / q) = M ∧
      N.primeFactors.card = 2 ∧ 2 ∈ N.primeFactors := by
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  set q := M - 2 with hqdef
  have hqval : q = 2 * (k - 1) + 1 := by omega
  have hMq : M = q + 2 := by omega
  have hqodd : Odd q := ⟨k - 1, hqval⟩
  have hp' : Nat.Prime q := by rw [hqdef]; exact hp
  have hqne : q ≠ 2 := by omega
  have hcop2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hqodd
  have hq2le : 2 ≤ q := hp'.two_le
  have hpf : (2 * q).primeFactors = {2, q} := by
    have hp2 : Nat.Prime 2 := by norm_num
    rw [Nat.Coprime.primeFactors_mul hcop2q, Nat.Prime.primeFactors hp',
      Nat.Prime.primeFactors hp2]
    simp
  refine ⟨2 * q, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMq, Nat.coprime_mul_iff_right]
    constructor
    · rw [Nat.coprime_two_right]
      exact ⟨k, by omega⟩
    · rw [show q + 2 = 2 + q by omega, Nat.coprime_add_self_left]
      exact hcop2q
  · rw [Nat.squarefree_mul hcop2q]
    exact ⟨Nat.squarefree_two, hp'.squarefree⟩
  · rw [h, hMq]
    omega
  · rw [hpf, Finset.sum_pair (Ne.symm hqne)]
    have hd1 : (2 * q) / 2 = q := Nat.mul_div_right q (by norm_num)
    have hd2 : (2 * q) / q = 2 := Nat.mul_div_cancel 2 (by omega)
    rw [hd1, hd2]
    omega
  · rw [hpf, Finset.card_pair (Ne.symm hqne)]
  · rw [hpf]
    simp
