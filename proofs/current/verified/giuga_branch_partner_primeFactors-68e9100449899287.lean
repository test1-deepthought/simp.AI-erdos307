theorem giuga_branch_partner_primeFactors (M : ℕ) (hodd : Odd M)
    (hprime : Nat.Prime (M - 2)) :
    (2 * (M - 2)).primeFactors = {2, M - 2} ∧
      (2 * (M - 2)).primeFactors.card = 2 := by
  have hm : M % 2 = 1 := Nat.odd_iff.mp hodd
  have h2le : 2 ≤ M - 2 := hprime.two_le
  have hm2 : (M - 2) % 2 = 1 := by omega
  have hodd' : Odd (M - 2) := Nat.odd_iff.mpr hm2
  have hne : M - 2 ≠ 2 := by omega
  have hcop : Nat.Coprime 2 (M - 2) := Nat.coprime_two_left.mpr hodd'
  have h2ne0 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2ne0 : M - 2 ≠ 0 := hprime.ne_zero
  have hpf : (2 * (M - 2)).primeFactors = {2, M - 2} := by
    rw [Nat.primeFactors_mul h2ne0 hm2ne0, Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors hprime]
    ext x
    simp
  refine ⟨hpf, ?_⟩
  rw [hpf]
  exact Finset.card_pair hne.symm
