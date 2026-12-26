
theorem one_set_sym_sum_mod_max_prime (Q : Finset ℕ) (qmax : ℕ) (hqmax : qmax ∈ Q) :
    (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ≡ (∏ x ∈ Q.erase qmax, x) [MOD qmax] := by
  have hsplit := Finset.add_sum_erase Q (fun q => ∏ x ∈ Q.erase q, x) hqmax
  have hdvd : qmax ∣ ∑ q ∈ Q.erase qmax, ∏ x ∈ Q.erase q, x := by
    refine Finset.dvd_sum ?_
    intro q hq
    obtain ⟨hne, -⟩ := Finset.mem_erase.mp hq
    have hmem : qmax ∈ Q.erase q := Finset.mem_erase.mpr ⟨Ne.symm hne, hqmax⟩
    have hfac : ∏ x ∈ Q.erase q, x = qmax * ∏ x ∈ (Q.erase q).erase qmax, x :=
      (Finset.mul_prod_erase (Q.erase q) (fun x => x) hmem).symm
    rw [hfac]
    exact dvd_mul_right _ _
  obtain ⟨k, hk⟩ := hdvd
  show (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) % qmax = (∏ x ∈ Q.erase qmax, x) % qmax
  rw [← hsplit, hk, Nat.add_mul_mod_self_left]

theorem one_set_sym_sum_divisor_residue (Q : Finset ℕ) (r k qmax : ℕ) (hqmax : qmax ∈ Q)
    (hdiv : ∑ q ∈ Q, ∏ x ∈ Q.erase q, x = r * k) :
    (r * k) % qmax = (∏ x ∈ Q.erase qmax, x) % qmax := by
  have h := one_set_sym_sum_mod_max_prime Q qmax hqmax
  show (r * k) % qmax = (∏ x ∈ Q.erase qmax, x) % qmax
  rw [← hdiv]
  exact h
