import OMAReductions.R_Green14_W_3_16_R2_H3_R1

/-!
Source: Green14.W_3_16, the case w(2;3,16) recorded by Ahmed, Kullmann and
Snevily (2014). This reduction addresses only the central block case H4.
Credit: @Daikine-yurp

Take a smallest subset of the red cells that still meets every 16-term
progression. Deleting any one of its cells now exposes a progression meeting
the subset only at that cell. This gives a local certificate at every red
cell, without imposing the original reflected-window tests on the subset.
The interval from 111 to 126 forces a surviving red cell in its last ten
places. Split according to whether a unit-step certificate exists there.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R1_H4_R1

/-- A central red cell is the sole hit in a consecutive block of sixteen. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.range 238 →
    (∀ x ∈ S, x < 111 ∨ 117 ≤ x) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ∃ t : ℕ, t ≤ 15 ∧ a + t * d ∈ S) →
    (∀ x ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 15 * d < 238 ∧
      ∀ t : ℕ, t ≤ 15 → a + t * d ∈ S → a + t * d = x) →
    ∀ x ∈ S, 117 ≤ x → x ≤ 126 →
    (∃ a : ℕ, a + 15 < 238 ∧ ∀ t : ℕ, t ≤ 15 → a + t ∈ S → a + t = x) →
    False

/-- Every consecutive block has a hit other than the chosen cell. Its
private progression therefore has a larger step, at most fifteen. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.range 238 →
    (∀ x ∈ S, x < 111 ∨ 117 ≤ x) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ∃ t : ℕ, t ≤ 15 ∧ a + t * d ∈ S) →
    (∀ x ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 15 * d < 238 ∧
      ∀ t : ℕ, t ≤ 15 → a + t * d ∈ S → a + t * d = x) →
    ∀ x ∈ S, 117 ≤ x → x ≤ 126 →
    (∀ a : ℕ, a + 15 < 238 → ∃ t : ℕ, t ≤ 15 ∧ a + t ∈ S ∧ a + t ≠ x) →
    (∃ a d : ℕ, 2 ≤ d ∧ d ≤ 15 ∧ a + 15 * d < 238 ∧
      ∀ t : ℕ, t ≤ 15 → a + t * d ∈ S → a + t * d = x) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R1.H4 := by
  classical
  intro hUnit hLong c i hi _ _ hEarly hRed hBlue _
  let R := (Finset.range 238).filter (fun x => c x = true)
  let hits : Finset ℕ → Prop := fun S =>
    ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ∃ t : ℕ, t ≤ 15 ∧ a + t * d ∈ S
  have hR : hits R := by
    intro a d hd ha
    by_contra miss
    apply hBlue a d hd ha
    intro t ht
    cases hc : c (a + t * d) with
    | false => rfl
    | true =>
      have hmul : t * d ≤ 15 * d := Nat.mul_le_mul_right d ht
      have hlt : a + t * d < 238 := by omega
      exact False.elim (miss ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hc⟩⟩)
  let possible : ℕ → Prop := fun k => ∃ S : Finset ℕ, S ⊆ R ∧ hits S ∧ S.card = k
  have existsSize : ∃ k, possible k := ⟨R.card, R, fun _ h => h, hR, rfl⟩
  obtain ⟨S, sub, cover, size⟩ : possible (Nat.find existsSize) := Nat.find_spec existsSize
  have essential : ∀ x ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 15 * d < 238 ∧
      ∀ t : ℕ, t ≤ 15 → a + t * d ∈ S → a + t * d = x := by
    intro x hx
    by_contra none
    have smaller : hits (S.erase x) := by
      intro a d hd ha
      by_contra miss
      apply none
      refine ⟨a, d, hd, ha, ?_⟩
      intro t ht hm
      by_contra ne
      exact miss ⟨t, ht, Finset.mem_erase.mpr ⟨ne, hm⟩⟩
    have lt : (S.erase x).card < Nat.find existsSize := by
      rw [← size]
      exact Finset.card_erase_lt_of_mem hx
    exact Nat.find_min existsSize lt
      ⟨S.erase x, fun _ h => sub (Finset.mem_of_mem_erase h), smaller, rfl⟩
  have inside : S ⊆ Finset.range 238 := fun _ h => (Finset.mem_filter.mp (sub h)).1
  have red : ∀ x ∈ S, c x = true := fun _ h => (Finset.mem_filter.mp (sub h)).2
  have outside : ∀ x ∈ S, x < 111 ∨ 117 ≤ x := by
    intro x hx
    by_contra bad
    have h := hEarly x (by omega) (by omega)
    rw [red x hx] at h
    contradiction
  have free : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → a ∈ S → a + d ∈ S → a + 2 * d ∉ S := by
    intro a d hd ha h0 h1 h2
    apply hRed a d hd ha
    intro t ht
    interval_cases t
    · simpa using red a h0
    · simpa using red (a + d) h1
    · exact red _ h2
  obtain ⟨j, hj, hx⟩ := cover 111 1 (by decide) (by decide)
  rw [Nat.mul_one] at hx
  let x := 111 + j
  have lo : 117 ≤ x := (outside x hx).resolve_left (by unfold x; omega)
  have hi' : x ≤ 126 := by unfold x; omega
  by_cases unit : ∃ a : ℕ, a + 15 < 238 ∧ ∀ t : ℕ, t ≤ 15 → a + t ∈ S → a + t = x
  · exact hUnit S inside outside free cover essential x hx lo hi' unit
  apply hLong S inside outside free cover essential x hx lo hi'
  · intro a ha
    by_contra miss
    apply unit
    refine ⟨a, ha, ?_⟩
    intro t ht hm
    by_contra ne
    exact miss ⟨t, ht, hm, ne⟩
  · obtain ⟨a, d, hd, ha, uniqueHit⟩ := essential x hx
    have ne : d ≠ 1 := by
      rintro rfl
      exact unit ⟨a, by simpa using ha, by simpa using uniqueHit⟩
    exact ⟨a, d, by omega, by omega, ha, uniqueHit⟩

end OMA.R_Green14_W_3_16_R2_H3_R1_H4_R1
