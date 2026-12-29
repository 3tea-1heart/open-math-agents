import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4
import Mathlib

-- Credit: @Zauberio

/-!
# Karp's Reduction (1972) via Gallai's Identity: `Half-Vertex-Cover ≤_p Half-Clique` (`R1.H2.R1.H2.R4.H2`)

Reduces one-sided detection hardness of `Half-Clique`
(`OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4.H2`) to one-sided detection hardness of
`Half-Vertex-Cover` via Karp's classical graph-complement reduction (`x ↦ x.map Bool.not`).

For an `m × m` Boolean adjacency matrix `x` (`m ≥ 1`, edges encoded in the upper triangle
`i < j`):

* `vcover x` holds iff there is a vertex cover `c ⊆ {0, …, m - 1}` of size `|c| ≤ ⌊m / 2⌋`
  (equivalently `2 * c.length ≤ m`) covering every edge `(i, j)` with `i < j` and
  `x[i * m + j]? = some true`.
* Taking the vertex complement `s := {0, …, m - 1} \ c` gives a set of size `m - |c| ≥ ⌈m / 2⌉`
  (equivalently `m ≤ 2 * s.length`) whose pairs `(i, j)` with `i < j` all satisfy
  `x[i * m + j]? = some false`, i.e., `(x.map Bool.not)[i * m + j]? = some true` — a clique of
  size at least `m / 2` in the complement graph `x.map Bool.not`.
* Conversely, the vertex complement `c := {0, …, m - 1} \ s` of any `Half-Clique` `s` in
  `x.map Bool.not` is a `Half-Vertex-Cover` of `x`.

Consequently, precomposing any sound polynomial-time `Half-Clique` detector `D` with bitwise
complement yields a sound polynomial-time `Half-Vertex-Cover` detector `D' x := D (x.map Bool.not)`.
Any positive `Half-Vertex-Cover` instance `x` missed by `D'` produces a positive `Half-Clique`
instance `x.map Bool.not` missed by `D`.

## Hypotheses

* **`H1`** (provable TM2 closure): precomposing any polynomial-time decider `D` with bitwise
  complement (`x ↦ x.map Bool.not`) preserves `IsPolyTime`.
* **`H2`** (open core): one-sided polynomial-time hardness of `Half-Vertex-Cover`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1

open ComplexityTheory

/-- Precomposing any polynomial-time decider with bitwise complement (`x ↦ x.map Bool.not`)
preserves polynomial-time computability. -/
def H1 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun x : List Bool => D (x.map Bool.not))

/-- One-sided polynomial-time hardness of `Half-Vertex-Cover`: every sound polynomial-time
detector for graphs admitting a vertex cover of size at most `m / 2` misses at least one
positive instance. -/
def H2 : Prop :=
  let vcover : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 2 * c.length ≤ m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → vcover x) → ∃ x, vcover x ∧ D x = false

theorem complement_list_props (m : ℕ) (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < m) :
    let comp := (List.range m).filter (fun v => !decide (v ∈ l))
    comp.Nodup ∧ (∀ i ∈ comp, i < m) ∧ comp.length + l.length = m := by
  intro comp
  have hcomp_nd : comp.Nodup := List.nodup_range.filter _
  have hcomp_lt : ∀ i ∈ comp, i < m := by
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  have hsub : l.toFinset ⊆ Finset.range m := by
    intro i hi
    exact Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))
  have htoF : comp.toFinset = Finset.range m \ l.toFinset := by
    ext v
    simp [comp, Finset.mem_sdiff, Finset.mem_range]
  have hcard : comp.length + l.length = m := by
    have hc1 : comp.toFinset.card = comp.length := List.toFinset_card_of_nodup hcomp_nd
    have hc2 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range] at hs
    rw [← hc1, ← hc2, htoF]
    exact hs
  exact ⟨hcomp_nd, hcomp_lt, hcard⟩

theorem idx_lt_sq {m i j : ℕ} (hi : i < m) (hj : j < m) : i * m + j < m * m := by
  have h1 : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi
  have h2 : (i + 1) * m = i * m + m := by ring
  omega

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4.H2 := by
  intro hComp hVC D hDP hDsound
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 2 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  let vcover : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 2 * c.length ≤ m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c
  have hEquiv : ∀ x : List Bool, vcover x ↔ clique (x.map Bool.not) := by
    intro x
    constructor
    · rintro ⟨m, c, hmPos, hxLen, hcNd, hcSz, hcLt, hcCov⟩
      obtain ⟨hsNd, hsLt, hsLen⟩ := complement_list_props m c hcNd hcLt
      let s := (List.range m).filter (fun v => !decide (v ∈ c))
      change s.length + c.length = m at hsLen
      refine ⟨m, s, hmPos, by simp [hxLen], hsNd, by omega, hsLt, ?_⟩
      intro i hi j hj hij
      have hi' := List.mem_filter.mp hi
      have hj' := List.mem_filter.mp hj
      have hiNotC : i ∉ c := by simpa using hi'.2
      have hjNotC : j ∉ c := by simpa using hj'.2
      have hiLt : i < m := List.mem_range.mp hi'.1
      have hjLt : j < m := List.mem_range.mp hj'.1
      have hidx : i * m + j < x.length := by rw [hxLen]; exact idx_lt_sq hiLt hjLt
      rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some]
      cases hb : x[i * m + j] with
      | false => rfl
      | true =>
        have htrue : x[i * m + j]? = some true := by
          rw [List.getElem?_eq_getElem hidx, hb]
        rcases hcCov i hiLt j hjLt hij htrue with hci | hcj
        · exact absurd hci hiNotC
        · exact absurd hcj hjNotC
    · rintro ⟨m, s, hmPos, hxLen, hsNd, hsSz, hsLt, hsClq⟩
      have hxLen' : x.length = m * m := by simpa using hxLen
      obtain ⟨hcNd, hcLt, hcLen⟩ := complement_list_props m s hsNd hsLt
      let c := (List.range m).filter (fun v => !decide (v ∈ s))
      change c.length + s.length = m at hcLen
      refine ⟨m, c, hmPos, hxLen', hcNd, by omega, hcLt, ?_⟩
      intro i hiLt j hjLt hij hEdge
      by_cases hiS : i ∈ s
      · by_cases hjS : j ∈ s
        · exfalso
          have hcomp := hsClq i hiS j hjS hij
          rw [List.getElem?_map, hEdge] at hcomp
          simp at hcomp
        · right
          exact List.mem_filter.mpr ⟨List.mem_range.mpr hjLt, by simp [hjS]⟩
      · left
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hiLt, by simp [hiS]⟩
  have hD'P : IsPolyTime (fun x : List Bool => D (x.map Bool.not)) := hComp D hDP
  have hD'sound : ∀ x, D (x.map Bool.not) = true → vcover x := fun x hx =>
    (hEquiv x).mpr (hDsound (x.map Bool.not) hx)
  obtain ⟨x, hxVC, hxMiss⟩ := hVC (fun x => D (x.map Bool.not)) hD'P hD'sound
  exact ⟨x.map Bool.not, (hEquiv x).mp hxVC, hxMiss⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1
