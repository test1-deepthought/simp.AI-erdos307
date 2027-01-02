import Mathlib

set_option maxRecDepth 400000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1024

def spList2 : List ℕ := (List.range 107).map (fun i => i + 2)
def smallOK2 (n : ℕ) : Bool :=
  decide (2 ≤ n) && spList2.all (fun p => decide (n % p ≠ 0 ∨ n = p))
def rfast2 (n : ℕ) : Prop :=
  (n ≤ 11789 ∧ smallOK2 n = true ∧ n ≠ 2) ∨ (11789 < n ∧ Nat.Prime n ∧ n ≠ 2)
instance rfast2Decidable (n : ℕ) : Decidable (rfast2 n) := by
  unfold rfast2
  infer_instance

theorem spList2_bounds {p : ℕ} (hp : p ∈ spList2) : 2 ≤ p ∧ p ≤ 108 := by
  unfold spList2 at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  omega

theorem spList2_mem {p : ℕ} (h2 : 2 ≤ p) (h108 : p ≤ 108) : p ∈ spList2 := by
  unfold spList2
  rw [List.mem_map]
  exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩

theorem smallOK2_of_prime {n : ℕ} (hn : Nat.Prime n) : smallOK2 n = true := by
  unfold smallOK2
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp108⟩ := spList2_bounds hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : p = 1 ∨ p = n := (Nat.dvd_prime hn).mp hdvd
    rcases h1 with h | h
    · omega
    · exact hpn h.symm

theorem prime_of_smallOK2 {n : ℕ} (hn : n ≤ 11789) (h : smallOK2 n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK2 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 108 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq108 hqdvd hqne
    have hmem : q ∈ spList2 := spList2_mem hq2 hq108
    have hcond := hall q hmem
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hmdvd
    have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
    omega
  have hm2 : 2 ≤ m := by omega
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

theorem rfast2_iff (n : ℕ) : rfast2 n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast2
  by_cases hn : n ≤ 11789
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _, _⟩)
      · exact ⟨prime_of_smallOK2 hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK2_of_prime hp, hne⟩
  · constructor
    · rintro (⟨hle, _, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

def pinInv (p u : ℕ) : ℕ := Nat.powMod u (p - 2) p
def pinC (p u : ℕ) : ℕ := (p - (4 * pinInv p u) % p) % p
def pinTerm (W p : ℕ) : ℕ :=
  let u := W / p
  pinC p u * u * pinInv p u
def pinS : Finset ℕ := (Finset.range 9101).filter rfast2
def pinR (W : ℕ) : ℕ := (∑ p ∈ pinS, pinTerm W p) % W

theorem pinS_eq : pinS = (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
  unfold pinS
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hr⟩
    exact ⟨hq, (rfast2_iff q).mp hr⟩
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (rfast2_iff q).mpr hp⟩

theorem pinInv_spec (p u : ℕ) (hp : Nat.Prime p) (h : ¬ p ∣ u) :
    (u * pinInv p u) % p = 1 := by
  have hcop : u.Coprime p := (hp.coprime_iff_not_dvd.mpr h).symm
  have hpin : pinInv p u = u ^ (p - 2) % p := by
    unfold pinInv
    exact Nat.powMod_def u (p - 2) p
  have h1 : u * pinInv p u ≡ u * u ^ (p - 2) [MOD p] := by
    rw [hpin]
    apply Nat.ModEq.mul_left
    exact Nat.mod_modEq (u ^ (p - 2)) p
  have hexp : u * u ^ (p - 2) = u ^ (p - 1) := by
    have hpe : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
    rw [hpe, pow_succ]
    ring
  rw [hexp] at h1
  have h2 : u ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have h3 : u * pinInv p u ≡ 1 [MOD p] := h1.trans h2
  have h4 : (u * pinInv p u) % p = 1 % p := h3
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.two_le; omega)
  omega

theorem pinC_spec (p u : ℕ) (hp : 0 < p) :
    (pinC p u + 4 * pinInv p u) % p = 0 := by
  have hxlt : (4 * pinInv p u) % p < p := Nat.mod_lt _ hp
  by_cases ht : (4 * pinInv p u) % p = 0
  · have hpin : pinC p u = 0 := by
      unfold pinC; rw [ht, Nat.sub_zero, Nat.mod_self]
    rw [hpin, Nat.zero_add, ht]
  · have hpos : 0 < (4 * pinInv p u) % p := Nat.pos_of_ne_zero ht
    have hlt : p - (4 * pinInv p u) % p < p := Nat.sub_lt hp hpos
    have hpin : pinC p u = p - (4 * pinInv p u) % p := by
      unfold pinC; rw [Nat.mod_eq_of_lt hlt]
    rw [hpin]
    have hd : p ∣ (4 * pinInv p u) - (4 * pinInv p u) % p := Nat.dvd_sub_mod _
    have heq : p - (4 * pinInv p u) % p + 4 * pinInv p u = p + ((4 * pinInv p u) - (4 * pinInv p u) % p) := by
      have hle : (4 * pinInv p u) % p ≤ 4 * pinInv p u := Nat.mod_le _ _
      omega
    rw [heq]
    exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_refl p) hd)

theorem pinS_ne_zero : pinS.prod id ≠ 0 := by
  unfold pinS
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact ((rfast2_iff p).mp (Finset.mem_filter.mp hp).2).1.ne_zero

theorem pinS_squarefree : Squarefree (pinS.prod id) := by
  set W := pinS.prod id with hW
  have hpf : W.primeFactors = pinS := by
    ext q
    constructor
    · intro hq
      have hqq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
      have hdvd : q ∣ W := Nat.dvd_of_mem_primeFactors hq
      have hdvd' : q ∣ pinS.prod id := by rw [← hW]; exact hdvd
      obtain ⟨a, ha, hqa⟩ := Prime.exists_mem_finset_dvd hqq.prime hdvd'
      have hap : Nat.Prime a := ((rfast2_iff a).mp (Finset.mem_filter.mp ha).2).1
      have hqeq : q = a := (Nat.prime_dvd_prime_iff_eq hqq hap).mp hqa
      rw [hqeq]
      exact ha
    · intro hq
      have hqp : Nat.Prime q := ((rfast2_iff q).mp (Finset.mem_filter.mp hq).2).1
      have hdvd : q ∣ W := by rw [hW]; exact Finset.dvd_prod_of_mem id hq
      exact (Nat.mem_primeFactors).mpr ⟨hqp, hdvd, by rw [hW]; exact pinS_ne_zero⟩
  have hWeq : W = ∏ p ∈ W.primeFactors, p := by rw [hpf, hW]; rfl
  rw [hWeq]
  exact Nat.squarefree_prod_primeFactors W

theorem mod_mod_of_dvd (a W p : ℕ) (hpW : p ∣ W) :
    (a % W) % p = a % p := by
  have hEq : W * (a / W) + a % W = a := Nat.div_add_mod a W
  have h1 : (W * (a / W) + a % W) % p = (a % W) % p := by
    rw [Nat.add_mod]
    obtain ⟨k, hk⟩ := hpW
    have hm : (W * (a / W)) % p = 0 := by
      rw [hk, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hm, Nat.zero_add, Nat.mod_mod]
  rw [hEq] at h1
  exact h1.symm

theorem sum_mod_single (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) (f : ℕ → ℕ)
    (hd : ∀ q ∈ S, q ≠ p → p ∣ f q) :
    (∑ q ∈ S, f q) % p = f p % p := by
  have hdvd_erase : p ∣ ∑ q ∈ S.erase p, f q := by
    apply Finset.dvd_sum
    intro q hq
    exact hd q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
  have hsplit := Finset.sum_erase_add S f hp
  rw [← hsplit, Nat.add_mod]
  have h0 : (∑ q ∈ S.erase p, f q) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_erase
  rw [h0, Nat.zero_add, Nat.mod_mod]

theorem pin_congruence (p : ℕ) (hp : p ∈ pinS) :
    p ∣ (pinS.prod id / p) * pinR (pinS.prod id) + 4 := by
  have hpinfo := (rfast2_iff p).mp (Finset.mem_filter.mp hp).2
  have hpprime : Nat.Prime p := hpinfo.1
  have hpW0 : p ∣ pinS.prod id := Finset.dvd_prod_of_mem id hp
  set W := pinS.prod id with hW
  set u := W / p with hu
  have hpW : p ∣ W := hpW0
  have hWsplit : W = p * u := (Nat.mul_div_cancel' hpW).symm
  have hndvdu : ¬ p ∣ u := by
    intro hd
    have hsq := pinS_squarefree
    have hpp : p * p ∣ W := by rw [hWsplit]; exact mul_dvd_mul_left p hd
    exact ((Nat.squarefree_iff_prime_squarefree.mp hsq) p hpprime) hpp
  have hu_mul : (u * pinInv p u) % p = 1 := pinInv_spec p u hpprime hndvdu
  have hR_mod : pinR W % p = (∑ q ∈ pinS, pinTerm W q) % p := by
    unfold pinR
    exact mod_mod_of_dvd _ W p hpW
  have hsum_mod : (∑ q ∈ pinS, pinTerm W q) % p = pinTerm W p % p := by
    refine sum_mod_single pinS p hp (fun q => pinTerm W q) ?_
    intro q hqmem hqne
    have hqprime : Nat.Prime q := ((rfast2_iff q).mp (Finset.mem_filter.mp hqmem).2).1
    have hqW : q ∣ W := by rw [hW]; exact Finset.dvd_prod_of_mem id hqmem
    have hpq : ¬ p ∣ q := by
      intro hd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hd
      exact hqne heq.symm
    have hqfac : W = q * (W / q) := (Nat.mul_div_cancel' hqW).symm
    have hpdvd : p ∣ q * (W / q) := by rw [← hqfac]; exact hpW
    rcases (hpprime.dvd_mul).mp hpdvd with h | h
    · exact absurd h hpq
    · have hterm : pinTerm W q = pinC q (W / q) * (W / q) * pinInv q (W / q) := rfl
      rw [hterm]
      exact (h.mul_left (pinC q (W / q))).mul_right (pinInv q (W / q))
  have h1 : (u * pinTerm W p) % p = (pinC p u * u) % p := by
    have heq : u * pinTerm W p = pinC p u * u * (u * pinInv p u) := by
      unfold pinTerm
      rw [hu]
      ring
    rw [heq, Nat.mul_mod, hu_mul]
    rw [Nat.mul_one, Nat.mod_mod]
  have hCspec : (pinC p u + 4 * pinInv p u) % p = 0 := pinC_spec p u hpprime.pos
  have hExp : u * (pinC p u + 4 * pinInv p u) = pinC p u * u + 4 * (u * pinInv p u) := by ring
  have h2 : (pinC p u * u + 4 * (u * pinInv p u)) % p = 0 := by
    rw [← hExp, Nat.mul_mod, hCspec]
    simp
  have hb : (4 * (u * pinInv p u)) % p = 4 % p := by
    rw [Nat.mul_mod, hu_mul, Nat.mul_one, Nat.mod_mod]
  have hCu4 : (pinC p u * u + 4) % p = 0 := by
    have s1 : (pinC p u * u + 4) % p
        = ((pinC p u * u) % p + 4 % p) % p := Nat.add_mod _ _ p
    have s2 : ((pinC p u * u) % p + 4 % p) % p
        = ((pinC p u * u) % p + (4 * (u * pinInv p u)) % p) % p := by rw [hb]
    have s3 : ((pinC p u * u) % p + (4 * (u * pinInv p u)) % p) % p
        = (pinC p u * u + 4 * (u * pinInv p u)) % p := (Nat.add_mod _ _ p).symm
    rw [s1, s2, s3, h2]
  have h4 : (u * pinTerm W p + 4) % p = 0 := by
    have s1 : (u * pinTerm W p + 4) % p
        = ((u * pinTerm W p) % p + 4 % p) % p := Nat.add_mod _ _ p
    have s2 : ((u * pinTerm W p) % p + 4 % p) % p
        = ((pinC p u * u) % p + 4 % p) % p := by rw [h1]
    have s3 : ((pinC p u * u) % p + 4 % p) % p
        = (pinC p u * u + 4) % p := (Nat.add_mod _ _ p).symm
    rw [s1, s2, s3, hCu4]
  have hRterm : pinR W % p = pinTerm W p % p := hR_mod.trans hsum_mod
  have hfinal : (u * pinR W + 4) % p = 0 := by
    have hh : (u * pinR W) % p = (u * pinTerm W p) % p := by
      calc (u * pinR W) % p
          = (u % p) * (pinR W % p) % p := Nat.mul_mod _ _ p
        _ = (u % p) * (pinTerm W p % p) % p := by rw [hRterm]
        _ = (u * pinTerm W p) % p := (Nat.mul_mod _ _ p).symm
    have s1 : (u * pinR W + 4) % p
        = ((u * pinR W) % p + 4 % p) % p := Nat.add_mod _ _ p
    have s2 : ((u * pinR W) % p + 4 % p) % p
        = ((u * pinTerm W p) % p + 4 % p) % p := by rw [hh]
    have s3 : ((u * pinTerm W p) % p + 4 % p) % p
        = (u * pinTerm W p + 4) % p := (Nat.add_mod _ _ p).symm
    rw [s1, s2, s3, h4]
  exact Nat.dvd_of_mod_eq_zero hfinal

theorem crt_pin_residue_exists :
    ∃ R : ℕ,
      (∀ p ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2),
        p ∣ (((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id / p) * R + 4) ∧
      R < ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id ∧
      15594 ^ 285 < R := by
  refine ⟨pinR (pinS.prod id), ?_, ?_, ?_⟩
  · intro p hp
    rw [← pinS_eq] at hp ⊢
    exact pin_congruence p hp
  · rw [← pinS_eq]
    unfold pinR
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero pinS_ne_zero)
  · decide
