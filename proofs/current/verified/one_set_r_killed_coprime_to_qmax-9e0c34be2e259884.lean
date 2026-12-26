theorem one_set_r_killed_coprime_to_qmax (Q : Finset ℕ) (r k qmax : ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hqmax : qmax ∈ Q) (hr : Nat.Prime r) (hrQ : r ∉ Q)
    (hdiv : ∑ q ∈ Q, ∏ x ∈ Q.erase q, x = r * k) : ¬ qmax ∣ r := by
  have hqmp : Nat.Prime qmax := hQ qmax hqmax
  intro hd
  rcases (Nat.dvd_prime hr).1 hd with h1 | h2
  · exact hqmp.ne_one h1
  · exact hrQ (h2 ▸ hqmax)
