import Mathlib

-- simp.AI include begin: card_four_41q42_cofactor_window sha256=62062a86459f2f4b792cc2b3e9853242308c87c04002312b931ea912cd286df1
theorem card_four_41q42_cofactor_window (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hsqN : Squarefree N)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = 42 * q)
    (hcard : 16 ≤ N.primeFactors.card) :
    ∀ r ∈ N.primeFactors, r ≤ 42 * q ∧ N / r ≤ 42 * q := by
  intro r hr
  have hp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hrdvd : r ∣ N := (Nat.mem_primeFactors.mp hr).2.1
  have hNpos : 0 < N := by omega
  have hrle : r ≤ N := Nat.le_of_dvd hNpos hrdvd
  have hge1 : 1 ≤ N / r := Nat.div_pos hrle hp.pos
  have hr2le : 2 ≤ N / r := by
    by_contra hlt
    have heq : N / r = 1 := by omega
    have hNr : N = r := by
      have hmul : N / r * r = N := Nat.div_mul_cancel hrdvd
      rw [heq, one_mul] at hmul
      exact hmul.symm
    have hprime : Nat.Prime N := hNr ▸ hp
    have hpfall : N.primeFactors = {N} := hprime.primeFactors
    have hsum : (∑ s ∈ N.primeFactors, N / s) = 1 := by
      rw [hpfall]
      simp [Nat.div_self hNpos]
    omega
  have hr42 : r ≤ 42 * q := by
    have hu : N / r * r ≤ N := Nat.div_mul_le_self N r
    have h2 : 2 * r ≤ N / r * r := by
      have := Nat.mul_le_mul_right r hr2le
      simpa [Nat.mul_comm] using this
    omega
  have hNr : N / r ≤ 42 * q := by
    have hr2 : 2 ≤ r := hp.two_le
    have hu : N / r * r ≤ N := Nat.div_mul_le_self N r
    have h2 : N / r * 2 ≤ N / r * r := Nat.mul_le_mul_left _ hr2
    have hle : N ≤ 2 * (42 * q) := by omega
    omega
  exact ⟨hr42, hNr⟩
-- simp.AI include end: card_four_41q42_cofactor_window

theorem card_four_41q42_cofactor_window_prod (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hsqN : Squarefree N)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = 42 * q)
    (hcard : 16 ≤ N.primeFactors.card) :
    (∏ r ∈ N.primeFactors, (42 * q - N / r)) ≤ (42 * q) ^ N.primeFactors.card ∧
      N.primeFactors.card ≤ N.primeFactors.card := by
  have hwin := card_four_41q42_cofactor_window q N hq hq11 hN hsqN hNM hcard
  have hle : ∀ r ∈ N.primeFactors, (42 * q - N / r) ≤ 42 * q := by
    intro r hr
    exact Nat.sub_le _ _
  have hmain : ∀ s : Finset ℕ, s ⊆ N.primeFactors →
      ∏ r ∈ s, (42 * q - N / r) ≤ ∏ _r ∈ s, (42 * q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a t ha ih =>
      intro hs
      have ht : t ⊆ N.primeFactors := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hmem : a ∈ N.primeFactors := hs (Finset.mem_insert_self a t)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_le_mul (hle a hmem) (ih ht)
  constructor
  · calc ∏ r ∈ N.primeFactors, (42 * q - N / r)
        ≤ ∏ _r ∈ N.primeFactors, (42 * q) := hmain N.primeFactors (fun _ hx => hx)
      _ = (42 * q) ^ N.primeFactors.card := Finset.prod_const (42 * q)
  · exact le_rfl
