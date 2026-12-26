
theorem coprime_sym_sum_prod (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    Nat.Coprime (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) (∏ x ∈ Q, x) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have key : ∀ (T : Finset ℕ), p ∣ ∏ x ∈ T, x → ∃ x ∈ T, p ∣ x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro h
        exact absurd h (by simpa using Nat.Prime.not_dvd_one hp)
    | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨x, hx, hpx⟩ := ih h2
          exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
  have hpE : p ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x :=
    dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpN : p ∣ ∏ x ∈ Q, x := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨x, hxQ, hpx⟩ := key Q hpN
  have hxp : p = x := (Nat.prime_dvd_prime_iff_eq hp (hQ x hxQ)).mp hpx
  have hpQ : p ∈ Q := hxp ▸ hxQ
  have hsum : ∑ q ∈ Q, ∏ x ∈ Q.erase q, x
      = (∏ x ∈ Q.erase p, x) + ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x :=
    (Finset.add_sum_erase Q (fun q => ∏ x ∈ Q.erase q, x) hpQ).symm
  have hterm : ∀ q ∈ Q.erase p, p ∣ ∏ x ∈ Q.erase q, x := by
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hpinq : p ∈ Q.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqp, hpQ⟩
    exact Finset.dvd_prod_of_mem (fun y => y) hpinq
  have hsum2 : p ∣ ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x := Finset.dvd_sum hterm
  have hprod : p ∣ ∏ x ∈ Q.erase p, x := by
    rw [hsum] at hpE
    have hd := Nat.dvd_sub hpE hsum2
    have heq : ((∏ x ∈ Q.erase p, x) + ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x)
        - (∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x) = ∏ x ∈ Q.erase p, x := by omega
    rwa [heq] at hd
  have hnot : ¬ p ∣ ∏ x ∈ Q.erase p, x := by
    intro hd
    obtain ⟨y, hy, hpy⟩ := key (Q.erase p) hd
    have hyprime : Nat.Prime y := hQ y (Finset.mem_of_mem_erase hy)
    have hpy' : p = y := (Nat.prime_dvd_prime_iff_eq hp hyprime).mp hpy
    exact (Finset.notMem_erase p Q) (hpy' ▸ hy)
  exact hnot hprod
