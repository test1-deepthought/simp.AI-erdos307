theorem sq_mod_eight_of_odd (a : ℕ) (ha : a % 2 = 1) : a * a % 8 = 1 := by
  have hcases : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
    have haeq : a = a % 8 + 8 * (a / 8) := (Nat.mod_add_div a 8).symm
    have h2 : a % 8 % 2 = 1 := by
      have h3 : a % 2 = (a % 8) % 2 := by
        conv_lhs => rw [haeq]
        rw [Nat.add_mod, Nat.mul_mod]
        norm_num
      omega
    have hlt : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
    omega
  have hsq : a * a % 8 = a % 8 * (a % 8) % 8 := by rw [Nat.mul_mod]
  rw [hsq]
  rcases hcases with h | h | h | h <;> rw [h]

theorem cycle_235p_sum_primes_mod_eight (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    (∑ q ∈ N.primeFactors, q) % 8 = 6 := by
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hN2 : N % 2 = 1 := by rw [hN]; omega
  have hqodd : ∀ q ∈ N.primeFactors, q % 2 = 1 := by
    intro q hq
    obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    rcases hqp.eq_two_or_odd with h | h
    · obtain ⟨c, hc⟩ := hqd
      rw [h] at hc
      rw [hc] at hN2
      omega
    · exact h
  have hterm : ∀ q ∈ N.primeFactors, (N / q) % 8 = (N * q) % 8 := by
    intro q hq
    obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    have hqq : q * q % 8 = 1 := sq_mod_eight_of_odd q (hqodd q hq)
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hqd
    have h1 : N * q = (N / q) * (q * q) := by
      have h2 := congrArg (fun x => x * q) hmul
      rw [← h2]
      ring
    have h2 : (N * q) % 8 = (N / q) % 8 := by
      rw [h1, Nat.mul_mod, hqq, Nat.mul_one]
      have := Nat.mod_lt (N / q) (by norm_num : 0 < 8)
      omega
    exact h2.symm
  have hsum : (∑ q ∈ N.primeFactors, N / q) % 8
      = (N * (∑ q ∈ N.primeFactors, q)) % 8 := by
    have aux : ∀ s : Finset ℕ, (∀ q ∈ s, (N / q) % 8 = (N * q) % 8) →
        (∑ q ∈ s, N / q) % 8 = (∑ q ∈ s, N * q) % 8 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro h
        have h1 : (N / a) % 8 = (N * a) % 8 := h a (Finset.mem_insert_self a s)
        have h2 : (∑ q ∈ s, N / q) % 8 = (∑ q ∈ s, N * q) % 8 :=
          ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        omega
    rw [aux N.primeFactors hterm, Finset.mul_sum]
  have key : (N % 8) * ((∑ q ∈ N.primeFactors, q) % 8) % 8
      = (30 % 8) * (p % 8) % 8 := by
    have h1 : (N * (∑ q ∈ N.primeFactors, q)) % 8 = (30 * p) % 8 := by
      rw [← hsum, hderiv]
    have h2 : (N * (∑ q ∈ N.primeFactors, q)) % 8
        = (N % 8) * ((∑ q ∈ N.primeFactors, q) % 8) % 8 := Nat.mul_mod _ _ _
    have h3 : (30 * p) % 8 = (30 % 8) * (p % 8) % 8 := Nat.mul_mod _ _ _
    exact h2.symm.trans (h1.trans h3)
  have hp8 : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  have hNmod : N % 8 = (31 * (p % 8) + 30) % 8 := by
    conv_lhs => rw [hN, hp8]
    have hr : 31 * (8 * (p / 8) + p % 8) + 30
        = (31 * (p % 8) + 30) + 8 * (31 * (p / 8)) := by ring
    rw [hr, Nat.add_mod, Nat.mul_mod]
    norm_num
  rw [hNmod] at key
  set s := (∑ q ∈ N.primeFactors, q) % 8 with hs
  have hs8 : s < 8 := by rw [hs]; exact Nat.mod_lt _ (by norm_num)
  have hrcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have hp8mod : p % 8 % 2 = 1 := by
      have h3 : p % 2 = (p % 8) % 2 := by
        conv_lhs => rw [hp8]
        rw [Nat.add_mod, Nat.mul_mod]
        norm_num
      omega
    have hlt : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    omega
  rcases hrcases with h | h | h | h
  · rw [h] at key
    norm_num at key
    interval_cases s <;> omega
  · rw [h] at key
    norm_num at key
    interval_cases s <;> omega
  · rw [h] at key
    norm_num at key
    interval_cases s <;> omega
  · rw [h] at key
    norm_num at key
    interval_cases s <;> omega
