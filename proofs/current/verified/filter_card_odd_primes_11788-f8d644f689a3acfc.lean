set_option maxRecDepth 400000
set_option maxHeartbeats 30000000

def okList3 : List ℕ := (List.range 107).map (fun i => i + 2)

lemma okList3_bnd {p : ℕ} (hp : p ∈ okList3) : 2 ≤ p ∧ p ≤ 108 := by
  unfold okList3 at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  omega

lemma okList3_mem {p : ℕ} (h2 : 2 ≤ p) (h108 : p ≤ 108) : p ∈ okList3 := by
  unfold okList3
  rw [List.mem_map]
  exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩

def smallOK3 (n : ℕ) : Bool :=
  decide (2 ≤ n) && okList3.all (fun p => decide (n % p ≠ 0 ∨ n = p))

lemma smallOK3_of_prime {n : ℕ} (hn : Nat.Prime n) : smallOK3 n = true := by
  unfold smallOK3
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp108⟩ := okList3_bnd hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hn).mp hdvd with h | h
    · omega
    · exact hpn h.symm

lemma prime_of_smallOK3 {n : ℕ} (hn : n ≤ 11789) (h : smallOK3 n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK3 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 108 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq108 hqdvd hqne
    have hcond := hall q (okList3_mem hq2 hq108)
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at hmdvd
      have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
      omega
    omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  have hpdm : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  have pdvd : p ∣ n := dvd_trans hpdvd hmdvd
  have plt : p < n := lt_of_le_of_lt hpdm hmlt
  have hp2 : 2 ≤ p := hpprime.two_le
  by_cases hp108 : p ≤ 108
  · exact key p hp2 hp108 pdvd (by omega)
  · have hp109 : 109 ≤ p := by omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' pdvd
    have hdiv2 : 2 ≤ n / p := by
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) pdvd) hpprime.pos
      by_contra hlt
      have h1 : n / p = 1 := by omega
      rw [h1, mul_one] at hmul
      omega
    have hdiv108 : n / p ≤ 108 := by
      have hle : 109 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp109
      rw [hmul] at hle
      omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show n / p ≠ 1 by omega)
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqle : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd
    have hq108 : q ≤ 108 := le_trans hqle hdiv108
    have hqdn : q ∣ n := by
      obtain ⟨k, hk⟩ := hqdvd
      exact ⟨p * k, by rw [← hmul, hk]; ring⟩
    have hqne : q ≠ n := by
      have hlt : n / p < n := Nat.div_lt_self (by omega) hpprime.one_lt
      omega
    exact key q hq2 hq108 hqdn hqne

def oddFast3 (n : ℕ) : Prop :=
  (n ≤ 11789 ∧ smallOK3 n = true ∧ n ≠ 2) ∨ (11789 < n ∧ Nat.Prime n ∧ n ≠ 2)

instance oddFast3Decidable (n : ℕ) : Decidable (oddFast3 n) := by
  unfold oddFast3
  infer_instance

lemma oddFast3_iff (n : ℕ) : oddFast3 n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold oddFast3
  by_cases hn : n ≤ 11789
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _, _⟩)
      · exact ⟨prime_of_smallOK3 hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK3_of_prime hp, hne⟩
  · constructor
    · rintro (⟨hle, _, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

def pinS4 : Finset ℕ := (Finset.range 11789).filter oddFast3

lemma pinS4_eq : pinS4 = (Finset.range 11789).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
  unfold pinS4
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hr⟩
    exact ⟨hq, (oddFast3_iff q).mp hr⟩
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (oddFast3_iff q).mpr hp⟩

theorem filter_card_odd_primes_11788 :
    ((Finset.range 11789).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 1411 := by
  rw [← pinS4_eq]
  decide
