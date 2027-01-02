import Mathlib

-- simp.AI include begin: cycle_235p_prime_sq_le sha256=5f7af4892f01f06068bef157082909bb4cd5413374a50ce4f33059cf0a6751b5
theorem cycle_235p_per_prime_congruence (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hq : q ∈ N.primeFactors) : q ∣ 31 * (N / q) + 900 := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  set S := ∑ q' ∈ N.primeFactors.erase q, N / q' with hS
  have hsplit : (∑ q' ∈ N.primeFactors, N / q') = N / q + S := by
    rw [hS]
    exact (Finset.add_sum_erase N.primeFactors (fun x => N / x) hq).symm
  have heq : N / q + S = 30 * p := hsplit.symm.trans hNM
  have hSdvd : q ∣ S := by
    rw [hS]
    apply Finset.dvd_sum
    intro q' hq'
    rw [Finset.mem_erase] at hq'
    obtain ⟨hne, hmem⟩ := hq'
    have hq'prime : Nat.Prime q' := Nat.prime_of_mem_primeFactors hmem
    have hq'N : q' ∣ N := Nat.dvd_of_mem_primeFactors hmem
    have hcop : Nat.Coprime q q' := (Nat.coprime_primes hqprime hq'prime).mpr (Ne.symm hne)
    have hmul : q * q' ∣ N := hcop.mul_dvd_of_dvd_of_dvd hqN hq'N
    have hmul' : q' * q ∣ N := by rw [mul_comm q' q]; exact hmul
    exact Nat.dvd_div_of_mul_dvd hmul'
  have hmul_eq : 31 * (N / q) + 900 + 31 * S = 30 * N := by
    have h1 := heq; have h2 := hN; omega
  have hN30 : N ∣ 30 * N := ⟨30, by ring⟩
  have hdvd1 : q ∣ 30 * N := dvd_trans hqN hN30
  have hS31 : S ∣ 31 * S := ⟨31, by ring⟩
  have hdvd2 : q ∣ 31 * S := dvd_trans hSdvd hS31
  have hEq : 30 * N - 31 * S = 31 * (N / q) + 900 := by omega
  have hsub : q ∣ 30 * N - 31 * S := Nat.dvd_sub hdvd1 hdvd2
  rw [hEq] at hsub
  exact hsub

theorem cycle_235p_prime_sq_le (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hq : q ∈ N.primeFactors) : q ^ 2 ≤ 31 * N + 900 * q := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hcong : q ∣ 31 * (N / q) + 900 :=
    cycle_235p_per_prime_congruence p N q hp hp7 hsq hN hNM hq
  have hNpos : 0 < N := by
    have : 7 ≤ p := hp7
    rw [hN]; omega
  have hdivpos : 0 < N / q :=
    Nat.div_pos (Nat.le_of_dvd hNpos hqN) hqprime.pos
  have hpos : 0 < 31 * (N / q) + 900 := by omega
  have hle : q ≤ 31 * (N / q) + 900 := Nat.le_of_dvd hpos hcong
  have hmul : q * q ≤ q * (31 * (N / q) + 900) := Nat.mul_le_mul_left q hle
  have hqeq : q * (N / q) = N := Nat.mul_div_cancel' hqN
  calc q ^ 2 = q * q := by rw [pow_two]
    _ ≤ q * (31 * (N / q) + 900) := hmul
    _ = 31 * (q * (N / q)) + 900 * q := by ring
    _ = 31 * N + 900 * q := by rw [hqeq]
-- simp.AI include end: cycle_235p_prime_sq_le

-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem primeFactors_235p_ge_seven (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors) : 7 ≤ r := by
  have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  rw [hN] at hrd
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hn2 : ¬ (2 : ℕ) ∣ 31 * p + 30 := by
    intro h
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨c, hc⟩ := h
    omega
  have hn3 : ¬ (3 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h3p : (3 : ℕ) ∣ p := by omega
    have hpe : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
    omega
  have hn5 : ¬ (5 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h5p : (5 : ℕ) ∣ p := by omega
    have hpe : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5p).symm
    omega
  have h2 : r ≠ 2 := fun h => hn2 (by rw [h] at hrd; exact hrd)
  have h3 : r ≠ 3 := fun h => hn3 (by rw [h] at hrd; exact hrd)
  have h5 : r ≠ 5 := fun h => hn5 (by rw [h] at hrd; exact hrd)
  have h4 : r ≠ 4 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have h6 : r ≠ 6 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have hle : 2 ≤ r := hrp.two_le
  omega
-- simp.AI include end: primeFactors_235p_ge_seven

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: seven_pow_card_le_of_primeFactors_ge_seven sha256=ed2458243d333a524ae4550494f19b9fd6db83e4c63f1798de5438968ceadf17
theorem seven_pow_card_le_of_primeFactors_ge_seven (N : ℕ) (hsq : Squarefree N)
    (hge : ∀ r ∈ N.primeFactors, 7 ≤ r) : 7 ^ N.primeFactors.card ≤ N := by
  have hN : N = ∏ p ∈ N.primeFactors, p := prod_primeFactors_squarefree N hsq
  calc 7 ^ N.primeFactors.card
      = ∏ _p ∈ N.primeFactors, (7 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => hge p hp)
    _ = N := hN.symm
-- simp.AI include end: seven_pow_card_le_of_primeFactors_ge_seven

theorem cycle_235p_prime_sq_le_sharp (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hcard : 66 ≤ N.primeFactors.card)
    (hq : q ∈ N.primeFactors) : q ^ 2 ≤ 32 * N := by
  have hge : ∀ r ∈ N.primeFactors, 7 ≤ r :=
    fun r hr => primeFactors_235p_ge_seven p N r hp hp7 hN hr
  have hbase : q ^ 2 ≤ 31 * N + 900 * q :=
    cycle_235p_prime_sq_le p N q hp hp7 hsq hN hNM hq
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqprime.pos
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hkey : ∀ s : Finset ℕ, (∀ r ∈ s, 7 ≤ r) → 7 ^ s.card ≤ ∏ r ∈ s, r := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro h
        have h1 : 7 ≤ a := h a (Finset.mem_insert_self a s)
        have h2 : 7 ^ s.card ≤ ∏ r ∈ s, r := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
        have h3 : 7 ^ (insert a s).card = 7 * 7 ^ s.card := by
          rw [Finset.card_insert_of_notMem ha, pow_succ']
        rw [Finset.prod_insert ha, h3]
        exact Nat.mul_le_mul h1 h2
  have hsplit : N = q * ∏ r ∈ N.primeFactors.erase q, r := by
    have hmul : ∏ r ∈ N.primeFactors, r = q * ∏ r ∈ N.primeFactors.erase q, r :=
      (Finset.mul_prod_erase N.primeFactors (fun x => x) hq).symm
    exact (prod_primeFactors_squarefree N hsq).trans hmul
  have hcarderase : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hq
  have hPge : (7 : ℕ) ^ 65 ≤ ∏ r ∈ N.primeFactors.erase q, r := by
    have h1 : (7 : ℕ) ^ 65 ≤ 7 ^ (N.primeFactors.erase q).card := by
      rw [hcarderase]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h1 (hkey _ (fun r hr => hge r (Finset.mem_of_mem_erase hr)))
  have h900 : (900 : ℕ) ≤ 7 ^ 65 := by norm_num
  have h900q : 900 * q ≤ N := by
    have step1 : 900 * q ≤ (∏ r ∈ N.primeFactors.erase q, r) * q :=
      Nat.mul_le_mul_right q (le_trans h900 hPge)
    have step2 : (∏ r ∈ N.primeFactors.erase q, r) * q = N := by
      rw [mul_comm]; exact hsplit.symm
    rwa [step2] at step1
  omega
