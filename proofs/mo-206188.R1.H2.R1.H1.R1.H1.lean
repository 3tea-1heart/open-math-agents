import OMAReductions.R_mo_206188_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex

open Finset

/- For a proper subgroup of a simple group the coset action is faithful.
This excludes small indices even without classifying small simple groups. -/
private def possibleOrders (n : ℕ) : Finset ℕ :=
  (range (n / 2 + 1)).filter fun d =>
    d ∣ n ∧ (n ≤ 2 ∨ 3 * d ≤ n) ∧ (n ≤ 6 ∨ 4 * d ≤ n)

private theorem sum_possible_orders_lt : ∀ n : Fin 101, 0 < n.val → ∑ d ∈ possibleOrders n.val, d < n.val := by
  decide +kernel

private theorem mem_possibleOrders {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (K : Subgroup G) (hK : K ≠ ⊤) : Nat.card K ∈ possibleOrders (Nat.card G) := by
  have hc : K.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore K.normalCore_normal).resolve_right
      fun e => hK (top_unique (e ▸ K.normalCore_le))
  have hd : Nat.card G ∣ K.index.factorial := by
    rw [← Subgroup.index_bot, ← hc, Subgroup.normalCore_eq_ker,
      Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  have hi := Subgroup.one_lt_index_of_ne_top hK
  have bound (a : ℕ) (ha : a ≤ K.index) : a * Nat.card K ≤ Nat.card G :=
    (Nat.mul_le_mul_right _ ha).trans_eq K.index_mul_card
  have hs := Nat.le_of_dvd (Nat.factorial_pos _) hd
  refine mem_filter.mpr ⟨mem_range.mpr ?_, K.card_subgroup_dvd_card, ?_, ?_⟩
  · have := bound 2 hi
    omega
  · by_cases h : 3 ≤ K.index
    · exact Or.inr (bound _ h)
    · rw [show K.index = 2 by omega] at hs
      exact Or.inl hs
  · by_cases h : 4 ≤ K.index
    · exact Or.inr (bound _ h)
    · exact Or.inl (hs.trans (Nat.factorial_le (show K.index ≤ 3 by omega)))

theorem OMA.solution : OMA.R_mo_206188_R1_H2_R1_H1_R1.H1 := by
  classical
  intro G _ _ _ H hn _ uniqueSize
  by_contra! bad
  let _ := Fintype.ofFinite G
  let K (g : G) := H ⊔ Subgroup.zpowers g
  let size (g : G) := Nat.card (K g)
  have maps : Set.MapsTo size (↑(univ : Finset G)) (↑(possibleOrders (Nat.card G))) :=
    fun g _ => mem_possibleOrders (K g) (bad g)
  suffices Nat.card G ≤ ∑ d ∈ possibleOrders (Nat.card G), d by
    exact (sum_possible_orders_lt ⟨Nat.card G, by omega⟩ Nat.card_pos).not_ge this
  calc
    Nat.card G = (univ : Finset G).card := by rw [card_univ, Nat.card_eq_fintype_card]
    _ = ∑ d ∈ possibleOrders (Nat.card G), #{g : G | size g = d} := card_eq_sum_card_fiberwise maps
    _ ≤ _ := by
      refine sum_le_sum fun d _ => ?_
      let A := univ.filter fun g => size g = d
      change A.card ≤ d
      rcases A.eq_empty_or_nonempty with h | ⟨g, hg⟩
      · simp [h]
      have aux (x : G) (hx : x ∈ A) : Nat.card (K x) = d := (mem_filter.mp hx).2
      have mem (x : G) (hx : x ∈ A) : x ∈ K g := by
        rw [← uniqueSize (K x) (K g) le_sup_left le_sup_left ((aux x hx).trans (aux g hg).symm)]
        exact (show Subgroup.zpowers x ≤ K x from le_sup_right) (Subgroup.mem_zpowers x)
      rw [← aux g hg, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective (fun x : A => (⟨x.val, mem x x.property⟩ : K g))
        fun _ _ e => Subtype.ext (congrArg (fun y : K g => y.val) e)
