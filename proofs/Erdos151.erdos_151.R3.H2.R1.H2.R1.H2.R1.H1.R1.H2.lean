import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! An obstruction to a balanced signing passes to any tight subfamily.
Use positive row weights to turn a proposed signing into a kernel vector.
On a square incidence system, injectivity of the full map forces
injectivity on the smaller square block by two applications of rank-nullity. -/

namespace TightFamily
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

private def value (S : Finset α) (x : S → ℝ) (e : α) :=
  if h : e ∈ S then x ⟨e,h⟩ else 0

private def rowMap (E : β → Finset α) (A : β → α → ℝ) (B : Finset β) (S : Finset α) :
    (S → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun x t := ∑ e ∈ E t, A t e * value S x e
  map_add' x y := by
    funext t
    simp only [Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ S <;> simp [value,h,mul_add]
  map_smul' c x := by
    funext t
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ S <;> simp [value,h,mul_left_comm]

omit [DecidableEq β] in
private theorem square (E : β → Finset α) (A : β → α → ℝ) (B : Finset β) (S : Finset α)
    (h : S.card = B.card) :
    Function.Injective (rowMap E A B S) ↔ Function.Surjective (rowMap E A B S) :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h])

private theorem block (E : β → Finset α) (A : β → α → ℝ) (U T : Finset β) (V W : Finset α)
    (sub : T ⊆ U) (full : V.card = U.card) (tight : W.card = T.card)
    (closed : ∀ t ∈ T, E t ⊆ W) (inj : Function.Injective (rowMap E A U V)) :
    Function.Injective (rowMap E A T W) := by
  apply (square E A T W tight).mpr
  intro y
  obtain ⟨x,hx⟩ := (square E A U V full).mp inj (fun t => value T y t)
  refine ⟨fun e => value V x e, ?_⟩
  funext t
  have eq := congrFun hx ⟨t,sub t.property⟩
  change (∑ e ∈ E t, A t e * value V x e) = value T y t.val at eq
  rw [show value T y t.val = y t by simp [value]] at eq
  refine Eq.trans ?_ eq
  change (∑ e ∈ E t, A t e * value W (fun j => value V x j) e) = _
  refine sum_congr rfl fun e he => ?_
  rw [value, dif_pos (closed t t.property he)]

private def hits (E : β → Finset α) (X : Finset α) (t : β) := ∃ e ∈ X, e ∈ E t

omit [DecidableEq β] in
private theorem signs (E : β → Finset α) (A : β → α → ℝ) (U : Finset β) (V : Finset α)
    (pos : ∀ t, ∀ e ∈ E t, 0 < A t e) (closed : ∀ t ∈ U, E t ⊆ V)
    (no : ∀ P ⊆ V, ∀ N ⊆ V, Disjoint P N → N.Nonempty →
      (∀ t ∈ U, hits E P t ↔ hits E N t) → False) :
    Function.Injective (rowMap E A U V) := by
  have side (x : V → ℝ) (hx : rowMap E A U V x = 0) (j : V) : 0 ≤ x j := by
    by_contra! neg
    let P := V.filter fun e => 0 < value V x e
    let N := V.filter fun e => value V x e < 0
    apply no P (filter_subset _ _) N (filter_subset _ _)
    · apply disjoint_left.mpr
      intro e ep en
      exact (mem_filter.mp ep).2.not_gt (mem_filter.mp en).2
    · exact ⟨j,mem_filter.mpr ⟨j.property,by simpa [value] using neg⟩⟩
    intro t ht
    have eq : (∑ e ∈ E t, A t e * value V x e) = 0 := congrFun hx ⟨t,ht⟩
    constructor
    · rintro ⟨e,ep,he⟩
      by_contra none
      apply eq.symm.not_lt
      refine sum_pos' (fun f hf => mul_nonneg (pos t f hf).le ?_)
        ⟨e,he,mul_pos (pos t e he) (mem_filter.mp ep).2⟩
      exact le_of_not_gt fun h => none ⟨f,mem_filter.mpr ⟨closed t ht hf,h⟩,hf⟩
    · rintro ⟨e,en,he⟩
      by_contra none
      have eq' : (∑ e ∈ E t, -(A t e * value V x e)) = 0 := by rw [sum_neg_distrib,eq,neg_zero]
      apply eq'.symm.not_lt
      refine sum_pos' (fun f hf => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pos t f hf).le ?_))
        ⟨e,he,neg_pos.mpr (mul_neg_of_pos_of_neg (pos t e he) (mem_filter.mp en).2)⟩
      exact le_of_not_gt fun h => none ⟨f,mem_filter.mpr ⟨closed t ht hf,h⟩,hf⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  funext j
  have h := side (-x) (by rw [map_neg,hx,neg_zero]) j
  exact le_antisymm (neg_nonneg.mp h) (side x hx j)

private theorem restrictSigns (E : β → Finset α) (U T : Finset β)
    (sub : T ⊆ U) (full : (U.biUnion E).card = U.card) (tight : (T.biUnion E).card = T.card)
    (no : ∀ P ⊆ U.biUnion E, ∀ N ⊆ U.biUnion E, Disjoint P N → N.Nonempty →
      (∀ t ∈ U, hits E P t ↔ hits E N t) → False)
    (P N : Finset α) (hn : N ⊆ T.biUnion E) (dj : Disjoint P N) (ne : N.Nonempty)
    (same : ∀ t ∈ T, hits E P t ↔ hits E N t) : False := by
  let W := T.biUnion E
  let c := fun (X : Finset α) (t : β) => ∑ e ∈ E t, if e ∈ X then (1:ℝ) else 0
  have cp (X : Finset α) (t : β) (h : hits E X t) : 0 < c X t := by
    obtain ⟨e,hx,he⟩ := h
    exact sum_pos' (fun j _ => by split <;> norm_num) ⟨e,he,by simp [hx]⟩
  -- In each row count the entries of the opposite sign.
  let A := fun t e => if t ∈ T then
      (if e ∈ P then c N t else if e ∈ N then c P t else 1) else 1
  have pos (t : β) (e : α) (he : e ∈ E t) : 0 < A t e := by
    unfold A
    split_ifs with ht hp hq
    · exact cp N t ((same t ht).mp ⟨e,hp,he⟩)
    · exact cp P t ((same t ht).mpr ⟨e,hq,he⟩)
    · exact one_pos
    · exact one_pos
  have closed (B : Finset β) (t : β) (ht : t ∈ B) : E t ⊆ B.biUnion E :=
    fun _ he => mem_biUnion.mpr ⟨t,ht,he⟩
  have inj := block E A U T _ _ sub full tight (closed T) (signs E A _ _ pos (closed U) no)
  let x : W → ℝ := fun e => if e.val ∈ P then 1 else if e.val ∈ N then -1 else 0
  have eq : rowMap E A T W x = 0 := by
    funext t
    change (∑ e ∈ E t, A t e * value W x e) = (0:ℝ)
    calc
      _ = ∑ e ∈ E t, (c N t * (if e ∈ P then (1:ℝ) else 0) -
          c P t * (if e ∈ N then (1:ℝ) else 0)) := by
        refine sum_congr rfl fun e he => ?_
        have hw : e ∈ W := closed T t t.property he
        by_cases hp : e ∈ P
        · have ha : e ∉ N := disjoint_left.mp dj hp
          simp [value,hw,x,A,hp,ha]
        by_cases ha : e ∈ N <;> simp [value,hw,x,A,hp,ha]
      _ = 0 := by
        rw [sum_sub_distrib,← mul_sum,← mul_sum]
        exact sub_eq_zero.mpr (mul_comm (c N t) (c P t))
  have zero : x = 0 := inj (eq.trans (map_zero _).symm)
  obtain ⟨e,he⟩ := ne
  have hp : e ∉ P := fun h => disjoint_left.mp dj h he
  have v := congrFun zero ⟨e,hn he⟩
  simp [x,hp,he] at v

end TightFamily

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n U T E hit V W sub full tight _ no P _ N hn dj ne same
  exact TightFamily.restrictSigns E U T sub full tight no P N hn dj ne same
