import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1

-- Credit: @yi908478-oss
-- The catalogue formulation and its four families are due to @Amaya12138.
/-
Use a maximal set of coordinates of the family D on which every trace
has at most two entries. A deleted coordinate can still be recovered
from any of its saturated pairs. Counting absences and exchanging
coordinates rules out repeated traces in each maximum layer.

The final count uses parity over ZMod 2 to force a pair of traces
differing by exactly two exchanges. The opposite layer then injects
into D, using one of two possible intersections as the code whenever
the common part is hit. The height condition is on D alone.
-/

namespace FrankPrism

open Finset Classical

variable {α : Type}

noncomputable def tr (C : Finset (Set α)) (A : Set α) : Finset (Set α) :=
  C.filter fun K => A ⊆ K

def Good (D C : Finset (Set α)) : Prop := ∀ W ∈ D, (tr C W).card ≤ 2

def Best (D Z C : Finset (Set α)) : Prop :=
  C ⊆ Z ∧ Good D C ∧ ∀ B ⊆ Z, Good D B → B.card ≤ C.card

def PairEq (D Z : Finset (Set α)) : Prop :=
  ∀ W ∈ D, ∀ V ∈ D, ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j →
    W ⊆ i → W ⊆ j → V ⊆ i → V ⊆ j → W = V

lemma tr_mem {K A : Set α} {C : Finset (Set α)} : K ∈ tr C A ↔ K ∈ C ∧ A ⊆ K :=
  mem_filter

lemma tr_sub (C : Finset (Set α)) (A : Set α) : tr C A ⊆ C :=
  filter_subset _ _

lemma tr_union (C : Finset (Set α)) (A B : Set α) :
    tr C (A ∪ B) = tr C A ∩ tr C B := by
  ext K
  simp only [tr_mem, mem_inter, Set.union_subset_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

end FrankPrism

namespace FrankPrism

open Finset Classical

variable {α : Type}

/-- A parity test forces two rows to differ by two exchanges. -/
lemma two_swaps {X C : Finset (Set α)} {p : ℕ}
    (hX : ∀ A ∈ X, (tr C A).card = p)
    (ix : Set.InjOn (tr C) (↑X : Set (Set α)))
    (far : ∀ A ∈ X, ∀ B ∈ X, (tr C A \ tr C B).card ≤ 3)
    (many : C.card + 2 ≤ X.card) :
    ∃ A ∈ X, ∃ B ∈ X, (tr C A \ tr C B).card = 2 := by
  by_contra bad
  have dot (A) (hA : A ∈ X) (B) (hB : B ∈ X) :
      ((tr C A ∩ tr C B).card : ZMod 2) =
        (p : ZMod 2) - 1 + (if B = A then 1 else 0) := by
    by_cases e : B = A
    · subst B
      simp [hX A hA]
    rw [if_neg e, add_zero]
    have h := card_sdiff_add_card_inter (tr C A) (tr C B)
    rw [hX A hA] at h
    have h0 : (tr C A \ tr C B).card ≠ 0 := by
      intro hz
      have he := eq_of_subset_of_card_le
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz))
        ((hX B hB).trans (hX A hA).symm).le
      exact e (ix hA hB he).symm
    have h2 : (tr C A \ tr C B).card ≠ 2 := fun ht => bad ⟨A,hA,B,hB,ht⟩
    have h3 := far A hA B hB
    have hp : p = (tr C A ∩ tr C B).card + 1 ∨
        p = (tr C A ∩ tr C B).card + 3 := by omega
    rcases hp with hp|hp
    · rw [hp, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    · rw [hp, Nat.cast_add, show ((3 : ℕ) : ZMod 2) = 1 by decide, add_sub_cancel_right]
  let val (S : Finset (Set α)) (K : Set α) : ZMod 2 :=
    ∑ B ∈ S, if K ∈ tr C B then 1 else 0
  have eval (S : Finset (Set α)) (hs : S ⊆ X) (A) (ha : A ∈ X) :
      ∑ K ∈ tr C A, val S K =
        (S.card : ZMod 2) * (p - 1) + if A ∈ S then 1 else 0 := by
    dsimp only [val]
    rw [sum_comm]
    have inner (B) (hb : B ∈ S) :
        (∑ K ∈ tr C A, if K ∈ tr C B then (1 : ZMod 2) else 0) =
        (p : ZMod 2) - 1 + (if B = A then 1 else 0) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← dot A ha B (hs hb)]
      congr 2
    rw [sum_congr rfl inner, sum_add_distrib, sum_const, nsmul_eq_mul]
    simp
  let code (S : Finset (Set α)) := ((S.card : ZMod 2), C.filter fun K => val S K = 1)
  have inj : Set.InjOn code (↑X.powerset : Set (Finset (Set α))) := by
    intro S hs T ht h
    have s := mem_powerset.mp hs
    have t := mem_powerset.mp ht
    have cp : (S.card : ZMod 2) = T.card := congrArg Prod.fst h
    have cv (K) (hk : K ∈ C) : val S K = val T K := by
      have he : (C.filter fun K => val S K = 1) = C.filter fun K => val T K = 1 :=
        congrArg Prod.snd h
      have hi : val S K = 1 ↔ val T K = 1 := by
        simpa only [mem_filter, hk, true_and] using (Finset.ext_iff.mp he K)
      exact (show ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ hi
    ext A
    by_cases ha : A ∈ X
    · have eq := sum_congr (s₁ := tr C A) (s₂ := tr C A) rfl
          (fun K hk => cv K (tr_sub C A hk))
      rw [eval S s A ha, eval T t A ha, cp] at eq
      have hv := add_left_cancel eq
      by_cases h₁ : A ∈ S <;> by_cases h₂ : A ∈ T <;> simp [h₁,h₂] at hv ⊢
    · exact ⟨fun h => (ha (s h)).elim, fun h => (ha (t h)).elim⟩
  have map : Set.MapsTo code (↑X.powerset : Set (Finset (Set α)))
      (↑((univ : Finset (ZMod 2)) ×ˢ C.powerset) : Set (ZMod 2 × Finset (Set α))) :=
    fun _ _ => mem_product.mpr ⟨mem_univ _, mem_powerset.mpr (filter_subset _ _)⟩
  have hc := card_le_card_of_injOn code map inj
  rw [card_powerset,card_product,card_powerset,card_univ,ZMod.card,mul_comm,← pow_succ] at hc
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show C.card + 1 < X.card by omega)).not_ge hc

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {β : Type}

-- Numerical consequences of a pair of maximum rows.
lemma near_totals {C U V R : Finset β} (u : U ⊆ C) (v : V ⊆ C) (r : R ⊆ C)
    (hu : U.card + R.card = C.card + 1) (hv : V.card = U.card)
    (ur : (U ∩ R).card ≤ 2) (vr : (V ∩ R).card ≤ 2) :
    (U \ V).card ≤ 3 ∧
    ((U \ V).card = 2 → (U ∩ V ∩ R).Nonempty →
    (U ∩ V ∩ R).card = 1 ∧ ((U \ V) ∩ R).card = 1 ∧
    ((V \ U) ∩ R).card = 1 ∧ U ∪ V ∪ R = C) := by
  have r1 := card_sdiff_add_card_inter U V
  have r2 := card_union_add_card_inter U V
  have r3 := card_union_add_card_inter (U ∪ V) R
  have r4 := card_union_add_card_inter (U ∩ R) (V ∩ R)
  have r5 := card_sdiff_add_card_inter (U ∩ R) V
  have r6 := card_sdiff_add_card_inter (V ∩ R) U
  rw [show U ∩ R ∪ V ∩ R = (U ∪ V) ∩ R by ext; simp; tauto,
    show (U ∩ R) ∩ (V ∩ R) = U ∩ V ∩ R by ext; simp] at r4
  rw [show (U ∩ R) \ V = (U \ V) ∩ R by ext; simp; tauto,
    show U ∩ R ∩ V = U ∩ V ∩ R by ext; simp; tauto] at r5
  rw [show (V ∩ R) \ U = (V \ U) ∩ R by ext; simp; tauto,
    show V ∩ R ∩ U = U ∩ V ∩ R by ext; simp; tauto] at r6
  have le := union_subset (union_subset u v) r
  have hc := card_le_card le
  refine ⟨by omega, fun _ hd => ?_⟩
  have h := card_pos.mpr hd
  exact ⟨by omega, by omega, by omega, eq_of_subset_of_card_le le (by omega)⟩

lemma pair_code {P A B : Finset β} {k : β} (p : P.card = 2) (hk : k ∈ P)
    (a : (P ∩ A).card = 1) (b : (P ∩ B).card = 1) (e : k ∈ A ↔ k ∈ B) :
    P ∩ A = P ∩ B := by
  by_cases ha : k ∈ A
  · have s : ({k} : Finset β) ⊆ P ∩ A := singleton_subset_iff.mpr (mem_inter.mpr ⟨hk,ha⟩)
    have t : ({k} : Finset β) ⊆ P ∩ B := singleton_subset_iff.mpr (mem_inter.mpr ⟨hk,e.mp ha⟩)
    exact (eq_of_subset_of_card_le s (by simp [a])).symm.trans
      (eq_of_subset_of_card_le t (by simp [b]))
  · have s : P ∩ A ⊆ P.erase k := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨fun eq => ha (eq ▸ h₂),h₁⟩
    have t : P ∩ B ⊆ P.erase k := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨fun eq => ha (e.mpr (eq ▸ h₂)),h₁⟩
    have n := card_erase_of_mem hk
    exact (eq_of_subset_of_card_le s (by omega)).trans (eq_of_subset_of_card_le t (by omega)).symm

def Keep (U V R C : Finset β) : Prop :=
  (U ∩ V ∩ R).Nonempty ∧ ((U \ V) ∩ R).card = 1 ∧
  ((V \ U) ∩ R).card = 1 ∧ U ∪ V ∪ R = C

noncomputable def sideCode (U V R : Finset β) (x y : β) : Finset β :=
  if x ∈ R ↔ y ∈ R then U ∩ R else V ∩ R

lemma sideCode_hits {U V R C : Finset β} {x y : β} (h : Keep U V R C) :
    ∃ i, i ∈ U ∩ V ∧ i ∈ sideCode U V R x y := by
  obtain ⟨i,hi⟩ := h.1
  have m := mem_inter.mp hi
  refine ⟨i,m.1,?_⟩
  unfold sideCode
  split
  · exact mem_inter.mpr ⟨(mem_inter.mp m.1).1,m.2⟩
  · exact mem_inter.mpr ⟨(mem_inter.mp m.1).2,m.2⟩

lemma recover_both {U V R S : Finset β}
    (part : U ∪ V ∪ R = U ∪ V ∪ S) (g : U ∩ R = U ∩ S)
    (k : (V \ U) ∩ R = (V \ U) ∩ S) : R = S := by
  ext i
  by_cases hu : i ∈ U
  · simpa only [mem_inter,hu,true_and] using Finset.ext_iff.mp g i
  by_cases hv : i ∈ V
  · have hm := mem_sdiff.mpr ⟨hv,hu⟩
    simpa only [mem_inter,hm,true_and] using Finset.ext_iff.mp k i
  simpa only [mem_union,hu,hv,false_or] using Finset.ext_iff.mp part i

lemma sideCode_recover {U V R S C : Finset β} {x y : β}
    (d : (U \ V).card = 2) (e : (V \ U).card = 2)
    (u : x ∈ U \ V) (v : y ∈ V \ U)
    (r : Keep U V R C) (s : Keep U V S C)
    (h : sideCode U V R x y = sideCode U V S x y) : R = S := by
  have cross {P Q : Finset β} (hp : Keep U V P C) : U ∩ P ≠ V ∩ Q := by
    intro h'
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((U \ V) ∩ P).card by rw [hp.2.1]; decide)
    obtain ⟨hj,hk⟩ := mem_inter.mp hi
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hj
    have he : i ∈ U ∩ P := mem_inter.mpr ⟨hu,hk⟩
    rw [h'] at he
    exact hv (mem_inter.mp he).1
  have part := r.2.2.2.trans s.2.2.2.symm
  have opposite : V ∪ U ∪ R = V ∪ U ∪ S := by rw [union_comm V U]; exact part
  unfold sideCode at h
  split at h <;> rename_i hR <;> split at h <;> rename_i hS
  · apply recover_both part h
    have hi : x ∈ R ↔ x ∈ S := by
      simpa only [mem_inter, (mem_sdiff.mp u).1,true_and] using (Finset.ext_iff.mp h x)
    exact pair_code e v r.2.2.1 s.2.2.1 (hR.symm.trans (hi.trans hS))
  · exact (cross r h).elim
  · exact (cross s h.symm).elim
  · apply recover_both opposite h
    have hi : y ∈ R ↔ y ∈ S := by
      simpa only [mem_inter, (mem_sdiff.mp v).1,true_and] using (Finset.ext_iff.mp h y)
    exact pair_code d u r.2.1 s.2.1 (by
      by_cases hr : y ∈ R
      · have hs := hi.mp hr
        simp only [hr,hs,iff_true] at hR hS
        simp [hR,hS]
      · have hs : y ∉ S := fun c => hr (hi.mpr c)
        simp only [hr,hs,iff_false,not_not] at hR hS
        simp [hR,hS])

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type}

def hitJ (C J : Finset (Set α)) (B : Set α) : Prop := (J ∩ tr C B).Nonempty

def regularCode (Y C J : Finset (Set α)) (W B : Set α) : Prop :=
  ¬ hitJ C J W ∧
  (tr C W = ∅ → ∀ A ∈ Y, ¬ hitJ C J A → B = A) ∧
  (tr C W ≠ ∅ → C \ (J ∪ tr C B) = {W})

lemma reg_eq {Y C J : Finset (Set α)} {B A : Set α}
    (iy : Set.InjOn (tr C) (↑Y : Set (Set α)))
    (a : A ∈ Y) (b : B ∈ Y) (ra : ¬ hitJ C J A) (rb : ¬ hitJ C J B)
    (he : C \ (J ∪ tr C A) = C \ (J ∪ tr C B)) : A = B := by
  apply iy a b
  ext K
  have ha : K ∈ tr C A → K ∈ C := fun h => tr_sub C A h
  have hb : K ∈ tr C B → K ∈ C := fun h => tr_sub C B h
  have ja : K ∈ J → K ∉ tr C A := fun j i => ra ⟨K,mem_inter.mpr ⟨j,i⟩⟩
  have jb : K ∈ J → K ∉ tr C B := fun j i => rb ⟨K,mem_inter.mpr ⟨j,i⟩⟩
  have hk := Finset.ext_iff.mp he K
  simp only [mem_sdiff,mem_union] at hk
  tauto

lemma reg_unique {Y C J : Finset (Set α)} {W B A : Set α}
    (iy : Set.InjOn (tr C) (↑Y : Set (Set α)))
    (a : A ∈ Y) (b : B ∈ Y) (ra : ¬ hitJ C J A) (rb : ¬ hitJ C J B)
    (wa : regularCode Y C J W A) (wb : regularCode Y C J W B) : A = B := by
  by_cases h : tr C W = ∅
  · exact wa.2.1 h B b rb
  have he := (wa.2.2 h).trans (wb.2.2 h).symm
  exact reg_eq iy a b ra rb he

lemma reg_exists {Y D C J : Finset (Set α)} {T : Set α}
    (cd : C ⊆ D) (ht : T ∈ D) (top : tr C T = ∅) (jc : J ⊆ C)
    (iy : Set.InjOn (tr C) (↑Y : Set (Set α)))
    (bal : ∀ B ∈ Y, J.card + (tr C B).card + 1 = C.card)
    {B : Set α} (hb : B ∈ Y) (rb : ¬ hitJ C J B) :
    ∃ W ∈ D, regularCode Y C J W B := by
  have one (A) (ha : A ∈ Y) (ra : ¬ hitJ C J A) :
      (C \ (J ∪ tr C A)).card = 1 := by
    have eq := card_union_add_card_inter J (tr C A)
    have hz : J ∩ tr C A = ∅ := not_nonempty_iff_eq_empty.mp ra
    rw [hz,card_empty] at eq
    rw [card_sdiff_of_subset (union_subset jc (tr_sub C A))]
    have m := bal A ha
    omega
  obtain ⟨t,tm⟩ := card_eq_one.mp (one B hb rb)
  have tc : t ∈ C \ (J ∪ tr C B) := by rw [tm]; exact mem_singleton_self _
  obtain ⟨ct,nt⟩ := mem_sdiff.mp tc
  by_cases tj : hitJ C J t
  · obtain ⟨i,hi⟩ := tj
    obtain ⟨ij,it⟩ := mem_inter.mp hi
    refine ⟨T,ht,?_,?_,fun ne => (ne top).elim⟩
    · simp [hitJ,top]
    intro _ A ha ra
    have na : t ∉ tr C A := by
      intro h
      have m := tr_mem.mp it
      exact ra ⟨i,mem_inter.mpr ⟨ij,tr_mem.mpr ⟨m.1,(tr_mem.mp h).2.trans m.2⟩⟩⟩
    have sub : ({t} : Finset (Set α)) ⊆ C \ (J ∪ tr C A) :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ct,fun h =>
        (mem_union.mp h).elim (fun j => nt (mem_union_left _ j)) na⟩)
    have tam := (eq_of_subset_of_card_le sub (by simp [one A ha ra])).symm
    exact reg_eq iy hb ha rb ra (tm.trans tam.symm)
  · have hn : t ∈ tr C t := tr_mem.mpr ⟨ct,Set.Subset.rfl⟩
    exact ⟨t,cd ct,tj,fun h => (notMem_empty t (h ▸ hn)).elim,fun _ => tm⟩

end FrankPrism

namespace FrankPrism
open Finset Classical

theorem finish {α : Type} {X Y D C : Finset (Set α)} {T : Set α} {p q : ℕ}
    (hCD : C ⊆ D) (hT : T ∈ D) (htt : tr C T = ∅) (good : Good D C)
    (join : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (hX : ∀ A ∈ X, (tr C A).card = p) (hY : ∀ B ∈ Y, (tr C B).card = q)
    (ix : Set.InjOn (tr C) (↑X : Set (Set α)))
    (iy : Set.InjOn (tr C) (↑Y : Set (Set α)))
    (eq : p + q = C.card + 1)
    (ax : D.card + 2 ≤ X.card) (ay : D.card + 2 ≤ Y.card) : False := by
  have cap (A) (a : A ∈ X) (B) (b : B ∈ Y) : (tr C A ∩ tr C B).card ≤ 2 := by
    rw [← tr_union]
    exact good _ (join A a B b)
  have pair (A) (a : A ∈ X) (A') (a' : A' ∈ X) (B) (b : B ∈ Y) :=
    near_totals (tr_sub C A) (tr_sub C A') (tr_sub C B)
      (by rw [hX A a,hY B b,eq]) ((hX A' a').trans (hX A a).symm)
      (cap A a B b) (cap A' a' B b)
  obtain ⟨B₀,h₀⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨A,a,A',a',d⟩ := two_swaps hX ix
    (fun U u V v => (pair U u V v B₀ h₀).1)
    (by have := card_le_card hCD; omega)
  let U := tr C A
  let V := tr C A'
  let J := U ∩ V
  have ucard : U.card = p := hX _ a
  have vcard : V.card = p := hX _ a'
  change (U \ V).card = 2 at d
  have du := card_sdiff_add_card_inter U V
  have dv := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at dv
  have e : (V \ U).card = 2 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U \ V).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (V \ U).card by omega)
  have jc : J ⊆ C := fun _ h => tr_sub C A (mem_inter.mp h).1
  have bal (B) (b : B ∈ Y) : J.card + (tr C B).card + 1 = C.card := by
    rw [hY B b]
    dsimp only [J]
    omega
  have keep (B) (b : B ∈ Y) (t : hitJ C J B) : Keep U V (tr C B) C :=
    ⟨t,((pair A a A' a' B b).2 d t).2⟩
  have enc (B) (b : B ∈ Y) : ∃ W ∈ D,
      (hitJ C J B ∧ tr C W = sideCode U V (tr C B) x y) ∨
      (¬ hitJ C J B ∧ regularCode Y C J W B) := by
    by_cases t : hitJ C J B
    · unfold sideCode
      split
      · exact ⟨A ∪ B,join A a B b,Or.inl ⟨t,tr_union C A B⟩⟩
      · exact ⟨A' ∪ B,join A' a' B b,Or.inl ⟨t,tr_union C A' B⟩⟩
    · obtain ⟨W,w,g⟩ := reg_exists hCD hT htt jc iy bal b t
      exact ⟨W,w,Or.inr ⟨t,g⟩⟩
  choose! f mf cf using enc
  have ex (B W : Set α) (b : B ∈ Y) (t : hitJ C J B)
      (hw : tr C W = sideCode U V (tr C B) x y) : hitJ C J W := by
    obtain ⟨i,hj,hi⟩ := sideCode_hits (x:=x) (y:=y) (keep B b t)
    rw [← hw] at hi
    exact ⟨i,mem_inter.mpr ⟨hj,hi⟩⟩
  have inj : Set.InjOn f (↑Y : Set (Set α)) := by
    intro B b R r he
    have g := cf R r
    rw [← he] at g
    rcases cf B b with ⟨h₁,w₁⟩|⟨h₁,w₁⟩ <;> rcases g with ⟨h₂,w₂⟩|⟨h₂,w₂⟩
    · exact iy b r (sideCode_recover d e hx hy (keep B b h₁) (keep R r h₂) (w₁.symm.trans w₂))
    · exact (w₂.1 (ex B _ b h₁ w₁)).elim
    · exact (w₁.1 (ex R _ r h₂ w₂)).elim
    · exact reg_unique iy b r h₁ h₂ w₁ w₂
  have bound : Y.card ≤ D.card := card_le_card_of_injOn f (fun _ h => mf _ h) inj
  omega

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F D Z C : Finset (Set α)} {T : Set α}

/-- Proper rows with an element common to all their strict upper bounds.
Such an element witnesses the complementary frequency of the coordinate. -/
noncomputable def keys (D : Finset (Set α)) (T : Set α) : Finset (Set α) :=
  D.filter fun K => K ≠ T ∧ ∃ z : α, z ∉ K ∧ ∀ V ∈ D, K ⊂ V → z ∈ V

structure Plane (F D Z : Finset (Set α)) : Prop where
  subD : D ⊆ F
  subZ : Z ⊆ D
  join : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D
  pair : PairEq D Z
  sep : Set.InjOn (tr Z) (↑D : Set (Set α))
  coord : ∀ K ∈ Z, ∃ z : α, ∀ A ∈ F, A ⊆ K ↔ z ∉ A

lemma top_exists (sub : D ⊆ F) (join : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D)
    (ne : D.Nonempty) : ∃ T ∈ D, ∀ W ∈ D, W ⊆ T := by
  obtain ⟨U, hu, hm⟩ := D.exists_maximal ne
  refine ⟨U, hu, fun W hw => ?_⟩
  exact Set.Subset.trans Set.subset_union_left (hm (join W (sub hw) U hu) Set.subset_union_right)

lemma key_sep (top : ∀ W ∈ D, W ⊆ T) {W V : Set α}
    (hw : W ∈ D) (hv : V ∈ D) (h : tr (keys D T) W ⊆ tr (keys D T) V) : V ⊆ W := by
  by_contra bad
  let E := D.filter fun K => W ⊆ K ∧ ¬ V ⊆ K
  have ne : E.Nonempty := ⟨W, mem_filter.mpr ⟨hw, Set.Subset.rfl, bad⟩⟩
  obtain ⟨K, hk, hm⟩ := E.exists_maximal ne
  obtain ⟨hkd, hwk, hvk⟩ := mem_filter.mp hk
  obtain ⟨z, hz, hzk⟩ := Set.not_subset.mp hvk
  have ht : K ≠ T := by
    rintro rfl
    exact hvk (top V hv)
  have ku : K ∈ keys D T := by
    refine mem_filter.mpr ⟨hkd, ht, z, hzk, ?_⟩
    intro U hu hku
    by_contra hzu
    exact hku.2 (hm (mem_filter.mpr ⟨hu, hwk.trans hku.1, fun v => hzu (v hz)⟩) hku.1)
  exact hvk (tr_mem.mp (h (tr_mem.mpr ⟨ku, hwk⟩))).2

lemma plane_keys (sub : D ⊆ F) (join : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D)
    (ht : T ∈ D) (top : ∀ W ∈ D, W ⊆ T)
    (height : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ R ∈ D,
      U ⊂ V ∧ V ⊂ W ∧ W ⊂ R)) :
    Plane F D (keys D T) ∧ tr (keys D T) T = ∅ := by
  constructor
  · refine ⟨sub, filter_subset _ _, join, ?_, ?_, ?_⟩
    · intro W hw V hv K hk L hl ne hwk hwl hvk hvl
      by_contra diff
      have hj := join W (sub hw) V hv
      have strict : ∃ A ∈ D, A ⊂ W ∪ V := by
        by_cases e : W ∪ V ⊆ W
        · exact ⟨V, hv, Set.subset_union_right, fun f => diff
            (Set.Subset.antisymm (Set.subset_union_left.trans f)
              (Set.subset_union_right.trans e))⟩
        · exact ⟨W, hw, Set.subset_union_left, e⟩
      obtain ⟨A, ha, lt⟩ := strict
      have unique : ∀ U ∈ keys D T, W ∪ V ⊆ U → W ∪ V = U := by
        intro U hu le
        obtain ⟨hud, une, _⟩ := mem_filter.mp hu
        apply Set.Subset.antisymm le
        intro z hz
        by_contra bad
        exact height ⟨A, ha, W ∪ V, hj, U, hud, T, ht, lt, ⟨le, fun g => bad (g hz)⟩,
          top U hud, fun g => une (Set.Subset.antisymm (top U hud) g)⟩
      exact ne ((unique K hk (Set.union_subset hwk hvk)).symm.trans
        (unique L hl (Set.union_subset hwl hvl)))
    · intro W hw V hv he
      exact Set.Subset.antisymm (key_sep top hv hw he.ge) (key_sep top hw hv he.le)
    · intro K hk
      obtain ⟨hkd, _, z, hz, hall⟩ := mem_filter.mp hk
      refine ⟨z, ?_⟩
      intro A ha
      constructor
      · exact fun le hza => hz (le hza)
      · intro hza
        by_contra bad
        have h := hall (A ∪ K) (join A ha K hkd)
          ⟨Set.subset_union_right, fun g => bad (Set.subset_union_left.trans g)⟩
        exact h.elim hza hz
  · apply eq_empty_of_forall_notMem
    intro K htK
    obtain ⟨hk, le⟩ := tr_mem.mp htK
    obtain ⟨hkd, ne, _⟩ := mem_filter.mp hk
    exact ne (Set.Subset.antisymm (top K hkd) le)

lemma best_exists (D Z : Finset (Set α)) : ∃ C, Best D Z C := by
  let E := Z.powerset.filter (Good D)
  have ne : E.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro W _
    simp [tr]
  obtain ⟨C, hc, big⟩ := E.exists_max_image card ne
  obtain ⟨hp, hg⟩ := mem_filter.mp hc
  exact ⟨C, mem_powerset.mp hp, hg, fun B hb gb =>
    big B (mem_filter.mpr ⟨mem_powerset.mpr hb, gb⟩)⟩

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F N X Y D C : Finset (Set α)} {m n p : ℕ}

noncomputable def mass (C R : Finset (Set α)) : ℕ := ∑ A ∈ R, (tr C A).card

noncomputable def peak (C R : Finset (Set α)) (p : ℕ) :=
  R.filter fun A => (tr C A).card = p

lemma peak_sub (C R : Finset (Set α)) (p : ℕ) : peak C R p ⊆ R := filter_subset _ _

lemma total_split (F : Finset (Set α)) (x y : α) (w : Set α → ℕ) :
    (∑ A ∈ F, w A) =
      (∑ A ∈ F.filter (fun A => x ∉ A ∧ y ∉ A), w A) +
      (∑ A ∈ F.filter (fun A => x ∈ A ∧ y ∉ A), w A) +
      (∑ A ∈ F.filter (fun A => x ∉ A ∧ y ∈ A), w A) +
      (∑ A ∈ F.filter (fun A => x ∈ A ∧ y ∈ A), w A) := by
  have a := sum_filter_add_sum_filter_not F (fun A => x ∈ A) w
  have b := sum_filter_add_sum_filter_not (F.filter fun A => x ∈ A) (fun A => y ∈ A) w
  have c := sum_filter_add_sum_filter_not (F.filter fun A => x ∉ A) (fun A => y ∈ A) w
  simp only [filter_filter] at b c
  omega

lemma mass_large (high : ∀ k ∈ C, n ≤ (F.filter fun A => A ⊆ k).card) :
    C.card * n ≤ mass C F := by
  have col : ∀ k : Set α,
      (F.filter fun A => A ⊆ k).card = ∑ A ∈ F, if A ⊆ k then 1 else (0 : ℕ) := by
    intro k
    rw [← sum_filter]
    simp
  have row : ∀ A : Set α,
      (tr C A).card = ∑ k ∈ C, if A ⊆ k then 1 else (0 : ℕ) := by
    intro A
    rw [← sum_filter]
    simp [tr]
  unfold mass
  simp only [row]
  rw [sum_comm]
  have h := sum_le_sum (s := C) (f := fun _ => n) (g := fun k =>
    (F.filter fun A => A ⊆ k).card) high
  simpa only [sum_const, Nat.nsmul_eq_mul, col] using h

lemma charge {β : Type} (S : Finset β) (f : β → ℕ) (u : β → Prop) [DecidablePred u]
    (k p : ℕ) (h : ∀ A ∈ S, f A + (if u A then k else 0) ≤ p) :
    (∑ A ∈ S, f A) + (S.filter u).card * k ≤ S.card * p := by
  have t := sum_le_sum (s := S) (f := fun A => f A + if u A then k else 0)
    (g := fun _ => p) h
  rw [sum_add_distrib, ← sum_filter] at t
  simpa only [sum_const, Nat.nsmul_eq_mul] using t

lemma neutral_cost (cn : N.card = m + 1)
    (deficit : ∀ A ∈ N, A ≠ ∅ → (tr C A).card + 3 ≤ C.card) :
    mass C N + 3 * m ≤ (m+1) * C.card := by
  have cost := charge N (fun A => (tr C A).card) (fun A => ¬ A = ∅) 3 C.card (by
    intro A ha
    split
    next ne => exact deficit A ha ne
    next => simpa only [Nat.add_zero] using card_le_card (tr_sub C A))
  have tiny : (N.filter fun A => A = ∅).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have split := card_filter_add_card_filter_not (s := N) (fun A => A = ∅)
  rw [cn] at cost
  unfold mass
  omega

lemma double_cost {T : Set α} (cd : D.card = m) (ht : T ∈ D)
    (et : tr C T = ∅) (good : Good D C) : mass C D + 2 ≤ 2*m := by
  have cost := charge D (fun A => (tr C A).card) (fun A => A = T) 2 2 (by
    intro A ha
    split
    next e => rw [e, et, card_empty]
    next => simpa only [Nat.add_zero] using good A ha)
  have pos : 0 < (D.filter fun A => A = T).card :=
    card_pos.mpr ⟨T, mem_filter.mpr ⟨ht, rfl⟩⟩
  rw [cd] at cost
  unfold mass
  omega

lemma peak_cost (cn : X.card = n) (h : ∀ A ∈ X, (tr C A).card ≤ p) :
    mass C X + n ≤ p*n + (peak C X p).card := by
  have cost := charge X (fun A => (tr C A).card) (fun A => ¬ (tr C A).card = p) 1 p (by
    intro A ha
    have := h A ha
    split <;> omega)
  have split := card_filter_add_card_filter_not (s := X) (fun A => (tr C A).card = p)
  rw [cn, Nat.mul_comm n] at cost
  unfold peak mass
  omega

lemma total_lower (t : mass C F = mass C N + mass C X + mass C Y + mass C D)
    (cols : C.card * (m+n+1) ≤ mass C F)
    (hn : mass C N + 3*m ≤ (m+1)*C.card) (hd : mass C D + 2 ≤ 2*m) :
    C.card * n + m + 2 ≤ mass C X + mass C Y := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at cols
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m] at hn
  omega

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F D Z C : Finset (Set α)}
  {W A B H i j k : Set α}

def Covers (C : Finset (Set α)) (H A : Set α) : Prop :=
  ∀ i ∈ C, ¬ H ⊆ i → A ⊆ i

lemma covers_iff : Covers C H A ↔ tr C H ∪ tr C A = C := by
  constructor
  · intro h
    apply Subset.antisymm (union_subset (tr_sub _ _) (tr_sub _ _))
    intro i hi
    by_cases e : H ⊆ i
    · exact mem_union.mpr (.inl (tr_mem.mpr ⟨hi, e⟩))
    · exact mem_union.mpr (.inr (tr_mem.mpr ⟨hi, h i hi e⟩))
  · intro h i hi ne
    have t : i ∈ tr C H ∪ tr C A := by rw [h]; exact hi
    exact (tr_mem.mp ((mem_union.mp t).resolve_left fun a => ne (tr_mem.mp a).2)).2

lemma tr_insert (k : Set α) (C : Finset (Set α)) (W : Set α) :
    tr (insert k C) W = if W ⊆ k then insert k (tr C W) else tr C W :=
  filter_insert _ _ _

lemma tr_erase (j : Set α) (C : Finset (Set α)) (W : Set α) :
    tr (C.erase j) W = (tr C W).erase j := by
  ext z
  simp only [tr_mem, mem_erase, and_assoc]

/-- Maximality forces each omitted coordinate to be on a row already
using two retained coordinates. -/
lemma Best.guard (bc : Best D Z C) (hk : k ∈ Z) (out : k ∉ C) :
    ∃ W ∈ D, W ⊆ k ∧ (tr C W).card = 2 := by
  by_contra bad
  have good : Good D (insert k C) := by
    intro U hu
    have le := bc.2.1 U hu
    rw [tr_insert]
    split
    next s =>
      have ne : (tr C U).card ≠ 2 := fun e => bad ⟨U, hu, s, e⟩
      have := card_insert_le k (tr C U)
      omega
    next => exact le
  have cap := bc.2.2 (insert k C) (insert_subset hk bc.1) good
  rw [card_insert_of_notMem out] at cap
  omega

lemma Plane.force (P : Plane F D Z) (hw : W ∈ D) (ha : A ∈ F)
    (hi : i ∈ Z) (hj : j ∈ Z) (ne : i ≠ j)
    (wi : W ⊆ i) (wj : W ⊆ j) (ai : A ⊆ i) (aj : A ⊆ j) : A ⊆ W := by
  have eq := P.pair (A ∪ W) (P.join A ha W hw) W hw i hi j hj ne
    (Set.union_subset ai wi) (Set.union_subset aj wj) wi wj
  exact Set.Subset.trans Set.subset_union_left eq.le

lemma Plane.decode (P : Plane F D Z) (bc : Best D Z C)
    (hw : W ∈ D) (wk : W ⊆ k) (hk : k ∈ Z) (out : k ∉ C)
    (hi : i ∈ tr C W) (hj : j ∈ tr C W) (ne : i ≠ j)
    (ha : A ∈ F) (ai : A ⊆ i) : A ⊆ k ↔ A ⊆ j := by
  obtain ⟨ic, wi⟩ := tr_mem.mp hi
  obtain ⟨jc, wj⟩ := tr_mem.mp hj
  have ik : i ≠ k := fun e => out (e ▸ ic)
  exact ⟨fun ak => (P.force hw ha (bc.1 ic) hk ik wi wk ai ak).trans wj,
    fun aj => (P.force hw ha (bc.1 ic) (bc.1 jc) ne wi wj ai aj).trans wk⟩

lemma Plane.restore (P : Plane F D Z) (bc : Best D Z C) (ha : A ∈ F)
    (all : ∀ i ∈ C, A ⊆ i) : ∀ i ∈ Z, A ⊆ i := by
  intro k hk
  by_cases kc : k ∈ C
  · exact all k kc
  obtain ⟨W, hw, wk, count⟩ := bc.guard hk kc
  obtain ⟨i, j, hi, hj, ne⟩ := one_lt_card_iff.mp (by omega : 1 < (tr C W).card)
  exact (P.decode bc hw wk hk kc hi hj ne ha (all i (tr_sub _ _ hi))).mpr
    (all j (tr_sub _ _ hj))

/-- If both pairs cover the retained coordinates, the union determines
the other complete trace. This also applies when H is in the neutral class. -/
lemma Plane.recover (P : Plane F D Z) (bc : Best D Z C) (hh : H ∈ F)
    (ha : A ∈ F) (hb : B ∈ F) (ca : Covers C H A) (cb : Covers C H B)
    (eq : H ∪ A = H ∪ B) : tr Z A = tr Z B := by
  have transfer : ∀ k : Set α, H ⊆ k → (A ⊆ k ↔ B ⊆ k) := by
    intro k hk
    exact ⟨fun x => Set.Subset.trans Set.subset_union_right
      (eq.ge.trans (Set.union_subset hk x)),
      fun x => Set.Subset.trans Set.subset_union_right (eq.le.trans (Set.union_subset hk x))⟩
  have retained : ∀ k ∈ C, A ⊆ k ↔ B ⊆ k := by
    intro k hk
    by_cases e : H ⊆ k
    · exact transfer k e
    · exact iff_of_true (ca k hk e) (cb k hk e)
  ext k
  rw [tr_mem, tr_mem]
  apply and_congr_right
  intro hk
  by_cases kc : k ∈ C
  · exact retained k kc
  obtain ⟨W, hw, wk, count⟩ := bc.guard hk kc
  obtain ⟨i, j, hi, hj, ne⟩ := one_lt_card_iff.mp (by omega : 1 < (tr C W).card)
  have step : ∀ a ∈ tr C W, ∀ b ∈ tr C W, a ≠ b → ¬ H ⊆ a → (A ⊆ k ↔ B ⊆ k) := by
    intro a h1 b h2 diff na
    have ac := tr_sub _ _ h1
    exact (P.decode bc hw wk hk kc h1 h2 diff ha (ca a ac na)).trans
      ((retained b (tr_sub _ _ h2)).trans
        (P.decode bc hw wk hk kc h1 h2 diff hb (cb a ac na)).symm)
  by_cases h1 : H ⊆ i
  · by_cases h2 : H ⊆ j
    · obtain ⟨ic, wi⟩ := tr_mem.mp hi
      obtain ⟨jc, wj⟩ := tr_mem.mp hj
      exact transfer k ((P.force hw hh (bc.1 ic) (bc.1 jc) ne wi wj h1 h2).trans wk)
    · exact step j hj i hi ne.symm h2
  · exact step i hi j hj ne h1

lemma Plane.join_eq (P : Plane F D Z) (ha : A ∈ F) (hb : B ∈ F)
    (e : tr Z A = tr Z B) (hw : W ∈ D) : A ∪ W = B ∪ W := by
  apply P.sep (P.join A ha W hw) (P.join B hb W hw)
  rw [tr_union, tr_union, e]

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F N X D Z C : Finset (Set α)}
  {A B H : Set α}

/-- Two coordinates that are each present in a strict majority cannot
support an injection from the rows carrying both to the rows carrying neither. -/
lemma two_majorities {β : Type} {S L R : Finset β} [DecidableEq β]
    (sl : L ⊆ S) (sr : R ⊆ S) (cl : S.card < 2 * L.card)
    (cr : S.card < 2 * R.card)
    (h : (L ∩ R).card ≤ (S \ (L ∪ R)).card) : False := by
  have eq := card_union_add_card_inter L R
  have sd := card_sdiff_add_card_eq_card (union_subset sl sr)
  omega

lemma Plane.neutral (P : Plane F D Z) (bc : Best D Z C)
    (high : ∀ i ∈ Z, F.card < 2 * (F.filter fun A => A ⊆ i).card)
    (hh : H ∈ F) (add : ∀ A ∈ F, H ∪ A ∈ F)
    (sep : ∀ A ∈ F, ∀ B ∈ F, H ∪ A = H ∪ B → tr Z A = tr Z B → A = B)
    (gap : ¬ ∀ i ∈ Z, H ⊆ i) : (tr C H).card + 3 ≤ C.card := by
  let J := C \ tr C H
  have pos : 0 < J.card := by
    by_contra bad
    apply gap
    apply P.restore bc hh
    intro i hi
    by_contra miss
    exact bad (card_pos.mpr ⟨i, mem_sdiff.mpr ⟨hi, fun h => miss (tr_mem.mp h).2⟩⟩)
  have count : J.card + (tr C H).card = C.card :=
    card_sdiff_add_card_eq_card (tr_sub _ _)
  by_contra bad
  obtain ⟨i, j, hi, hj, pair⟩ : ∃ i j, i ∈ J ∧ j ∈ J ∧ ∀ k ∈ J, k = i ∨ k = j := by
    by_cases one : J.card = 1
    · obtain ⟨i, e⟩ := card_eq_one.mp one
      exact ⟨i, i, by rw [e]; simp, by rw [e]; simp, by rw [e]; simp⟩
    · obtain ⟨i, j, _, e⟩ := card_eq_two.mp (by omega : J.card = 2)
      exact ⟨i, j, by rw [e]; simp, by rw [e]; simp, by rw [e]; simp⟩
  obtain ⟨ic, ih⟩ := mem_sdiff.mp hi
  obtain ⟨jc, jh⟩ := mem_sdiff.mp hj
  let L := F.filter fun A => A ⊆ i
  let R := F.filter fun A => A ⊆ j
  have cov : ∀ A ∈ L ∩ R, Covers C H A := by
    intro A ha k kc miss
    obtain ⟨al, ar⟩ := mem_inter.mp ha
    have kj : k ∈ J := mem_sdiff.mpr ⟨kc, fun h => miss (tr_mem.mp h).2⟩
    rcases pair k kj with rfl | rfl
    · exact (mem_filter.mp al).2
    · exact (mem_filter.mp ar).2
  have inF : ∀ A ∈ L ∩ R, A ∈ F :=
    fun _ ha => (mem_filter.mp (mem_inter.mp ha).1).1
  apply two_majorities (L := L) (R := R) (filter_subset _ _) (filter_subset _ _)
    (high i (bc.1 ic)) (high j (bc.1 jc))
  apply card_le_card_of_injOn (fun A => H ∪ A)
  · intro A ha
    refine mem_sdiff.mpr ⟨add A (inF A ha), ?_⟩
    intro h
    rcases mem_union.mp h with hl | hr
    · exact ih (tr_mem.mpr ⟨ic, Set.subset_union_left.trans (mem_filter.mp hl).2⟩)
    · exact jh (tr_mem.mpr ⟨jc, Set.subset_union_left.trans (mem_filter.mp hr).2⟩)
  · intro A ha B hb e
    exact sep A (inF A ha) B (inF B hb) e
      (P.recover bc hh (inF A ha) (inF B hb) (cov A ha) (cov B hb) e)

lemma Plane.side_inj (P : Plane F D Z) (sub : X ⊆ F)
    (reflect : ∀ L ∈ X, ∀ M ∈ X, tr D M ⊆ tr D L → L ⊆ M) :
    Set.InjOn (tr Z) (↑X : Set (Set α)) := by
  have step : ∀ L ∈ X, ∀ M ∈ X, tr Z L = tr Z M → L ⊆ M := by
    intro L hl M hm eq
    apply reflect L hl M hm
    intro W hw
    obtain ⟨wd, mw⟩ := tr_mem.mp hw
    have e := P.join_eq (sub hl) (sub hm) eq wd
    exact tr_mem.mpr ⟨wd, Set.subset_union_left.trans
      (e.le.trans (Set.union_subset mw Set.Subset.rfl))⟩
  intro L hl M hm e
  exact Set.Subset.antisymm (step L hl M hm e) (step M hm L hl e.symm)

lemma Plane.neutral_inj (P : Plane F D Z) (sub : N ⊆ F)
    (avoid : ∀ A ∈ N, ∀ z ∈ A, ∃ W ∈ D, z ∉ W) :
    Set.InjOn (tr Z) (↑N : Set (Set α)) := by
  have step : ∀ L ∈ N, ∀ M ∈ N, tr Z L = tr Z M → L ⊆ M := by
    intro L hl M hm eq z hz
    obtain ⟨W, hw, out⟩ := avoid L hl z hz
    have e := P.join_eq (sub hl) (sub hm) eq hw
    have h : z ∈ M ∪ W := e ▸ (show z ∈ L ∪ W from Or.inl hz)
    exact h.resolve_right out
  intro L hl M hm e
  exact Set.Subset.antisymm (step L hl M hm e) (step M hm L hl e.symm)

lemma Plane.neutral_gap (P : Plane F D Z) (ha : A ∈ F)
    (avoid : ∀ z ∈ A, ∃ W ∈ D, z ∉ W) (ne : A ≠ ∅) :
    ¬ ∀ i ∈ Z, A ⊆ i := by
  intro h
  have full : tr Z A = Z := by
    apply Subset.antisymm (tr_sub _ _)
    exact fun i hi => tr_mem.mpr ⟨hi, h i hi⟩
  apply ne
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨W, hw, out⟩ := avoid z hz
  have e : A ∪ W = W := by
    apply P.sep (P.join A ha W hw) hw
    rw [tr_union, full, inter_eq_right.mpr (tr_sub _ _)]
  exact out (Set.union_eq_right.mp e hz)

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F N X Y D Z C : Finset (Set α)} {m n : ℕ} {x y : α}

structure Stack (F N X Y D : Finset (Set α)) (x y : α) (m n : ℕ) : Prop where
  closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
  neutral : N = F.filter fun A => x ∉ A ∧ y ∉ A
  left : X = F.filter fun A => x ∈ A ∧ y ∉ A
  right : Y = F.filter fun A => x ∉ A ∧ y ∈ A
  both : D = F.filter fun A => x ∈ A ∧ y ∈ A
  cn : N.card = m+1
  cx : X.card = n
  cy : Y.card = n
  cd : D.card = m
  rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ m+n

structure Scheme (F X Y D Z : Finset (Set α)) (n : ℕ) : Prop where
  plane : Plane F D Z
  subX : X ⊆ F
  subY : Y ⊆ F
  cx : X.card = n
  cy : Y.card = n
  pos : 0 < n
  cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D
  ix : Set.InjOn (tr Z) (↑X : Set (Set α))
  iy : Set.InjOn (tr Z) (↑Y : Set (Set α))
  top : ∃ T ∈ D, tr Z T = ∅
  energy : ∀ C, Best D Z C → C.card*n + D.card + 2 ≤ mass C X + mass C Y

namespace Stack
variable (S : Stack F N X Y D x y m n)
include S

lemma nm {A : Set α} : A ∈ N ↔ A ∈ F ∧ x ∉ A ∧ y ∉ A := by
  rw [S.neutral, mem_filter]

lemma xm {A : Set α} : A ∈ X ↔ A ∈ F ∧ x ∈ A ∧ y ∉ A := by
  rw [S.left, mem_filter]

lemma ym {A : Set α} : A ∈ Y ↔ A ∈ F ∧ x ∉ A ∧ y ∈ A := by
  rw [S.right, mem_filter]

lemma dm {A : Set α} : A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A := by
  rw [S.both, mem_filter]

lemma subN : N ⊆ F := fun _ h => (S.nm.mp h).1
lemma subX : X ⊆ F := fun _ h => (S.xm.mp h).1
lemma subY : Y ⊆ F := fun _ h => (S.ym.mp h).1
lemma subD : D ⊆ F := fun _ h => (S.dm.mp h).1

lemma enter : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D := by
  intro A ha W hw
  obtain ⟨wf, wx, wy⟩ := S.dm.mp hw
  exact S.dm.mpr ⟨S.closed A ha W wf, Or.inr wx, Or.inr wy⟩

lemma cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D := by
  intro A ha B hb
  obtain ⟨af, ax, _⟩ := S.xm.mp ha
  obtain ⟨bf, _, by'⟩ := S.ym.mp hb
  exact S.dm.mpr ⟨S.closed A af B bf, Or.inl ax, Or.inr by'⟩

lemma avoid : ∀ H ∈ N, ∀ z ∈ H, ∃ W ∈ D, z ∉ W := by
  intro H hh z hz
  obtain ⟨hf, hx, hy⟩ := S.nm.mp hh
  have rare := S.rare z (fun e => hx (e ▸ hz)) (fun e => hy (e ▸ hz))
  by_contra bad
  have all : ∀ W ∈ D, z ∈ W := by
    intro W hw
    by_contra out
    exact bad ⟨W, hw, out⟩
  have noSide : ∀ R : Finset (Set α), R ⊆ F → R.card = n → H ∉ R →
      Disjoint D R → (∀ A ∈ R, z ∈ A) → False := by
    intro R rs cr hr dis hit
    have nd : H ∉ D := fun h => hx (S.dm.mp h).2.1
    have nu : H ∉ D ∪ R := fun h => (mem_union.mp h).elim nd hr
    have sub : insert H (D ∪ R) ⊆ F.filter (fun A => z ∈ A) := by
      apply insert_subset (mem_filter.mpr ⟨hf, hz⟩)
      intro A ha
      rcases mem_union.mp ha with ad | ar
      · exact mem_filter.mpr ⟨S.subD ad, all A ad⟩
      · exact mem_filter.mpr ⟨rs ar, hit A ar⟩
    have c := card_le_card sub
    rw [card_insert_of_notMem nu, card_union_of_disjoint dis, S.cd, cr] at c
    omega
  by_cases allX : ∀ A ∈ X, z ∈ A
  · exact noSide X S.subX S.cx (fun h => hx (S.xm.mp h).2.1)
      (disjoint_left.mpr fun _ hd h => (S.xm.mp h).2.2 (S.dm.mp hd).2.2) allX
  · apply noSide Y S.subY S.cy (fun h => hy (S.ym.mp h).2.2)
      (disjoint_left.mpr fun _ hd h => (S.ym.mp h).2.1 (S.dm.mp hd).2.1)
    intro B hb
    by_contra zb
    apply allX
    intro A ha
    exact (all (A ∪ B) (S.cross A ha B hb)).resolve_right zb

lemma split (w : Set α → ℕ) : (∑ A ∈ F, w A) =
    (∑ A ∈ N, w A) + (∑ A ∈ X, w A) + (∑ A ∈ Y, w A) + (∑ A ∈ D, w A) := by
  rw [S.neutral, S.left, S.right, S.both]
  exact total_split F x y w

lemma size : F.card = 2 * (m+n) + 1 := by
  have s := S.split (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, S.cn, S.cx, S.cy, S.cd] at s
  omega

lemma majority (P : Plane F D Z) : ∀ K ∈ Z, m+n+1 ≤ (F.filter fun A => A ⊆ K).card := by
  intro K hk
  obtain ⟨z, witness⟩ := P.coord K hk
  have h := S.dm.mp (P.subZ hk)
  have zK : z ∉ K := (witness K h.1).mp Set.Subset.rfl
  have rare := S.rare z (fun e => zK (e.symm ▸ h.2.1)) (fun e => zK (e.symm ▸ h.2.2))
  have eq : (F.filter fun A => A ⊆ K) = F.filter (fun A => z ∉ A) := by
    ext A
    rw [mem_filter, mem_filter]
    exact and_congr_right (witness A)
  rw [eq]
  have s := card_filter_add_card_filter_not (s := F) (fun A => z ∈ A)
  have := S.size
  omega

lemma separate (P : Plane F D Z) (ix : Set.InjOn (tr Z) (↑X : Set (Set α)))
    (iy : Set.InjOn (tr Z) (↑Y : Set (Set α))) :
    ∀ H ∈ N, ∀ A ∈ F, ∀ B ∈ F, H ∪ A = H ∪ B → tr Z A = tr Z B → A = B := by
  intro H hh A ha B hb e eq
  obtain ⟨_, hx, hy⟩ := S.nm.mp hh
  have ax : x ∈ A ↔ x ∈ B := by
    have t : x ∈ H ∪ A ↔ x ∈ H ∪ B := by rw [e]
    simpa only [Set.mem_union, hx, false_or] using t
  have ay : y ∈ A ↔ y ∈ B := by
    have t : y ∈ H ∪ A ↔ y ∈ H ∪ B := by rw [e]
    simpa only [Set.mem_union, hy, false_or] using t
  by_cases u : x ∈ A
  · by_cases v : y ∈ A
    · exact P.sep (S.dm.mpr ⟨ha, u, v⟩) (S.dm.mpr ⟨hb, ax.mp u, ay.mp v⟩) eq
    · exact ix (S.xm.mpr ⟨ha, u, v⟩) (S.xm.mpr ⟨hb, ax.mp u, ay.not.mp v⟩) eq
  · by_cases v : y ∈ A
    · exact iy (S.ym.mpr ⟨ha, u, v⟩) (S.ym.mpr ⟨hb, ax.not.mp u, ay.mp v⟩) eq
    · exact P.neutral_inj S.subN S.avoid (S.nm.mpr ⟨ha, u, v⟩)
        (S.nm.mpr ⟨hb, ax.not.mp u, ay.not.mp v⟩) eq

lemma make (pos : 0 < n) (non : 0 < m)
    (hx : ∀ L ∈ X, ∀ M ∈ X, tr D M ⊆ tr D L → L ⊆ M)
    (hy : ∀ L ∈ Y, ∀ M ∈ Y, tr D M ⊆ tr D L → L ⊆ M)
    (height : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ R ∈ D,
      U ⊂ V ∧ V ⊂ W ∧ W ⊂ R)) : ∃ Z, Scheme F X Y D Z n := by
  obtain ⟨T, ht, top⟩ := top_exists S.subD S.enter (card_pos.mp (S.cd.symm ▸ non))
  obtain ⟨P, et⟩ := plane_keys S.subD S.enter ht top height
  have ix := P.side_inj S.subX hx
  have iy := P.side_inj S.subY hy
  refine ⟨keys D T, P, S.subX, S.subY, S.cx, S.cy, pos, S.cross, ix, iy, ⟨T, ht, et⟩, ?_⟩
  intro C bc
  rw [S.cd]
  apply total_lower (S.split (fun A => (tr C A).card))
  · exact mass_large (fun k hk => S.majority P k (bc.1 hk))
  · apply neutral_cost S.cn
    intro A ha ne
    have af := S.subN ha
    exact P.neutral bc (fun i hi => by have := S.majority P i hi; have := S.size; omega)
      af (S.closed A af) (S.separate P ix iy A ha) (P.neutral_gap af (S.avoid A ha) ne)
  · have tc : tr C T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨ic, ti⟩ := tr_mem.mp hi
      have h : i ∈ tr (keys D T) T := tr_mem.mpr ⟨bc.1 ic, ti⟩
      rw [et] at h
      exact notMem_empty i h
    exact double_cost S.cd ht tc bc.2.1

end Stack
end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F X Y D Z C : Finset (Set α)}
  {A B W V : Set α} {p q n : ℕ}

lemma tr_width (good : Good D C) (join : A ∪ B ∈ D) :
    (tr C A).card + (tr C B).card ≤ C.card + 2 := by
  have cap := good _ join
  rw [tr_union] at cap
  have sub := card_le_card (union_subset (tr_sub C A) (tr_sub C B))
  have := card_union_add_card_inter (tr C A) (tr C B)
  omega

lemma tr_widest (good : Good D C) (join : A ∪ B ∈ D)
    (size : (tr C A).card + (tr C B).card = C.card + 2) :
    Covers C A B ∧ (tr C (A ∪ B)).card = 2 := by
  have cap := good _ join
  rw [tr_union] at cap ⊢
  have sub := union_subset (tr_sub C A) (tr_sub C B)
  have le := card_le_card sub
  have := card_union_add_card_inter (tr C A) (tr C B)
  exact ⟨covers_iff.mpr (eq_of_subset_of_card_le sub (by omega)), by omega⟩

lemma Plane.same_pair (P : Plane F D Z) (sub : C ⊆ Z)
    (hw : W ∈ D) (hv : V ∈ D) (size : (tr C W).card = 2)
    (le : tr C W ⊆ tr C V) : W = V := by
  obtain ⟨i, j, hi, hj, ne⟩ := one_lt_card_iff.mp (by omega : 1 < (tr C W).card)
  exact P.pair W hw V hv i (sub (tr_sub _ _ hi)) j (sub (tr_sub _ _ hj)) ne
    (tr_mem.mp hi).2 (tr_mem.mp hj).2 (tr_mem.mp (le hi)).2 (tr_mem.mp (le hj)).2

lemma Plane.codes (P : Plane F D Z) (bc : Best D Z C)
    (ha : A ∈ F) (sy : Y ⊆ F) (iy : Set.InjOn (tr Z) (↑Y : Set (Set α)))
    (cov : ∀ B ∈ Y, Covers C A B) : (Y.image (fun B => A ∪ B)).card = Y.card := by
  apply card_image_of_injOn
  intro B hb B' hb' e
  exact iy hb hb' (P.recover bc ha (sy hb) (sy hb') (cov B hb) (cov B' hb') e)

lemma Plane.saturated (P : Plane F D Z) (bc : Best D Z C)
    (sx : X ⊆ F) (sy : Y ⊆ F)
    (ix : Set.InjOn (tr Z) (↑X : Set (Set α))) (iy : Set.InjOn (tr Z) (↑Y : Set (Set α)))
    (ha : A ∈ X) (hb : B ∈ Y) (join : ∀ U ∈ X, ∀ V ∈ Y, U ∪ V ∈ D)
    (wide : ∀ U ∈ X, ∀ V ∈ Y, (tr C U).card + (tr C V).card = C.card + 2) :
    X.card + Y.card ≤ D.card + 1 := by
  let L := X.image fun U => B ∪ U
  let R := Y.image fun V => A ∪ V
  have lsize : L.card = X.card := by
    apply P.codes bc (sy hb) sx ix
    intro U hu
    apply covers_iff.mpr
    rw [union_comm]
    exact covers_iff.mp (tr_widest bc.2.1 (join U hu B hb) (wide U hu B hb)).1
  have rsize : R.card = Y.card :=
    P.codes bc (sx ha) sy iy (fun V hv =>
      (tr_widest bc.2.1 (join A ha V hv) (wide A ha V hv)).1)
  have left : L ⊆ D := by
    intro U hu
    obtain ⟨U, h, rfl⟩ := mem_image.mp hu
    rw [Set.union_comm]
    exact join U h B hb
  have right : R ⊆ D := by
    intro V hv
    obtain ⟨V, h, rfl⟩ := mem_image.mp hv
    exact join A ha V h
  have only : ∀ W ∈ L ∩ R, W = A ∪ B := by
    intro W hw
    obtain ⟨hl, hr⟩ := mem_inter.mp hw
    obtain ⟨U, hu, eu⟩ := mem_image.mp hl
    obtain ⟨V, hv, ev⟩ := mem_image.mp hr
    apply P.same_pair bc.1 (left hl) (join A ha B hb)
    · rw [← ev]
      exact (tr_widest bc.2.1 (join A ha V hv) (wide A ha V hv)).2
    · intro K hk
      obtain ⟨kc, wk⟩ := tr_mem.mp hk
      exact tr_mem.mpr ⟨kc, Set.union_subset (Set.subset_union_left.trans (ev.le.trans wk))
        (Set.subset_union_left.trans (eu.le.trans wk))⟩
  have one : (L ∩ R).card ≤ 1 :=
    card_le_one.mpr fun U hu V hv => (only U hu).trans (only V hv).symm
  have lv := card_le_card (union_subset left right)
  have eq := card_union_add_card_inter L R
  omega

lemma peak_exists (C : Finset (Set α)) (ne : X.Nonempty) :
    ∃ p, (∀ A ∈ X, (tr C A).card ≤ p) ∧ (peak C X p).Nonempty := by
  obtain ⟨A, ha, big⟩ := X.exists_max_image (fun A => (tr C A).card) ne
  exact ⟨_, big, A, mem_filter.mpr ⟨ha, rfl⟩⟩

lemma Plane.bound (P : Plane F D Z) (bc : Best D Z C)
    (sx : X ⊆ F) (sy : Y ⊆ F)
    (ix : Set.InjOn (tr Z) (↑X : Set (Set α))) (iy : Set.InjOn (tr Z) (↑Y : Set (Set α)))
    (join : ∀ U ∈ X, ∀ V ∈ Y, U ∪ V ∈ D)
    (cx : X.card = n) (cy : Y.card = n)
    (energy : C.card*n + D.card + 2 ≤ mass C X + mass C Y)
    (u : ∀ A ∈ X, (tr C A).card ≤ p) (v : ∀ B ∈ Y, (tr C B).card ≤ q)
    (nx : (peak C X p).Nonempty) (ny : (peak C Y q).Nonempty) :
    p + q = C.card + 1 ∧ D.card + 2 ≤ (peak C X p).card ∧
      D.card + 2 ≤ (peak C Y q).card := by
  have lx := peak_cost cx u
  have ly := peak_cost cy v
  have ax := card_le_card (peak_sub C X p)
  have ay := card_le_card (peak_sub C Y q)
  obtain ⟨A, ha⟩ := nx
  obtain ⟨B, hb⟩ := ny
  obtain ⟨hax, pa⟩ := mem_filter.mp ha
  obtain ⟨hby, qb⟩ := mem_filter.mp hb
  have le := tr_width bc.2.1 (join A hax B hby)
  rw [pa, qb] at le
  have gt : C.card < p+q := by
    by_contra bad
    have l := Nat.mul_le_mul_right n (Nat.le_of_not_gt bad)
    rw [Nat.add_mul] at l
    omega
  have eq : p+q = C.card+1 := by
    by_contra bad
    have wide : p+q = C.card+2 := by omega
    have t := P.saturated (X := peak C X p) (Y := peak C Y q) bc (fun _ h => sx (peak_sub _ _ _ h))
      (fun _ h => sy (peak_sub _ _ _ h))
      (fun _ h _ g e => ix (peak_sub _ _ _ h) (peak_sub _ _ _ g) e)
      (fun _ h _ g e => iy (peak_sub _ _ _ h) (peak_sub _ _ _ g) e)
      ha hb (fun U hu V hv => join U (peak_sub _ _ _ hu) V (peak_sub _ _ _ hv))
      (fun U hu V hv => by rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, wide])
    have mul := congrArg (fun k : ℕ => k*n) wide
    change (p+q)*n = (C.card+2)*n at mul
    rw [Nat.add_mul, Nat.add_mul] at mul
    omega
  have mul := congrArg (fun k : ℕ => k*n) eq
  change (p+q)*n = (C.card+1)*n at mul
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at mul
  omega

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F X Y D Z C : Finset (Set α)}
  {A A' B j k : Set α}

/-- A pair in the next-to-widest case that misses any coordinate
misses exactly one, and has a two-coordinate intersection. -/
lemma one_missing (good : Good D C) (join : A ∪ B ∈ D)
    (wide : (tr C A).card + (tr C B).card = C.card + 1)
    (miss : ¬ Covers C A B) :
    (tr C (A ∪ B)).card = 2 ∧ ∃ j ∈ C, ¬ A ⊆ j ∧ ¬ B ⊆ j ∧
      ∀ i ∈ C, i ≠ j → ¬ A ⊆ i → B ⊆ i := by
  let U := tr C A ∪ tr C B
  have cap := good _ join
  rw [tr_union] at cap
  have sub : U ⊆ C := union_subset (tr_sub C A) (tr_sub C B)
  have lt : U.card < C.card := by
    by_contra h
    exact miss (covers_iff.mpr (eq_of_subset_of_card_le sub (Nat.le_of_not_gt h)))
  have sum : U.card + (tr C A ∩ tr C B).card = (tr C A).card + (tr C B).card :=
    card_union_add_card_inter _ _
  have gap := card_sdiff_add_card_eq_card sub
  obtain ⟨i, eq⟩ := card_eq_one.mp (by omega : (C \ U).card = 1)
  have t : i ∈ C \ U := by rw [eq]; exact mem_singleton_self _
  obtain ⟨ic, nu⟩ := mem_sdiff.mp t
  rw [tr_union]
  refine ⟨by omega, i, ic,
    fun a => nu (mem_union.mpr (.inl (tr_mem.mpr ⟨ic,a⟩))),
    fun b => nu (mem_union.mpr (.inr (tr_mem.mpr ⟨ic,b⟩))), ?_⟩
  intro l lc diff na
  by_contra nb
  have hl : l ∈ C \ U := by
    refine mem_sdiff.mpr ⟨lc, fun h => ?_⟩
    exact (mem_union.mp h).elim (fun a => na (tr_mem.mp a).2) (fun b => nb (tr_mem.mp b).2)
  rw [eq] at hl
  exact diff (mem_singleton.mp hl)

lemma Best.exchange (bc : Best D Z C) (jc : j ∈ C) (kz : k ∈ Z) (kc : k ∉ C)
    (hit : ∀ W ∈ D, W ⊆ k → (tr C W).card = 2 → W ⊆ j) :
    Best D Z (insert k (C.erase j)) ∧ (insert k (C.erase j)).card = C.card := by
  have cs : C.erase j ⊆ C := erase_subset _ _
  have eq : (insert k (C.erase j)).card = C.card := by
    rw [card_insert_of_notMem (fun h => kc (cs h)), card_erase_of_mem jc]
    have := card_pos.mpr ⟨j, jc⟩
    omega
  refine ⟨⟨insert_subset kz (Subset.trans cs bc.1), ?_, ?_⟩, eq⟩
  · intro W hw
    have cap := bc.2.1 W hw
    have le := card_le_card (erase_subset j (tr C W))
    rw [tr_insert, tr_erase]
    split
    next wk =>
      have small : ((tr C W).erase j).card ≤ 1 := by
        by_cases sat : (tr C W).card = 2
        · rw [card_erase_of_mem (tr_mem.mpr ⟨jc, hit W hw wk sat⟩)]
          omega
        · omega
      exact (card_insert_le _ _).trans (by omega)
    next => exact le.trans cap
  · intro L hL good
    rw [eq]
    exact bc.2.2 L hL good

lemma tr_gain (kc : k ∉ C) (miss : ¬ A ⊆ j) :
    (tr (insert k (C.erase j)) A).card =
      (tr C A).card + if A ⊆ k then 1 else 0 := by
  have ja : j ∉ tr C A := fun h => miss (tr_mem.mp h).2
  have ka : k ∉ tr C A := fun h => kc (tr_mem.mp h).1
  rw [tr_insert, tr_erase, erase_eq_of_notMem ja]
  split
  next => exact card_insert_of_notMem ka
  next => exact (Nat.add_zero _).symm

/-- Each saturated row defending k must contain the unique missing
coordinate j. Otherwise the two retained coordinates force k on B. -/
lemma Plane.defenders (P : Plane F D Z) (bc : Best D Z C)
    (ha : A ∈ F) (ha' : A' ∈ F) (hb : B ∈ F)
    (eq : tr C A = tr C A') (kz : k ∈ Z) (kc : k ∉ C)
    (ak : A ⊆ k) (nk : ¬ A' ⊆ k) (bk : ¬ B ⊆ k)
    (missing : ∀ i ∈ C, i ≠ j → ¬ A ⊆ i → B ⊆ i) :
    ∀ W ∈ D, W ⊆ k → (tr C W).card = 2 → W ⊆ j := by
  intro W hw wk size
  by_contra bad
  obtain ⟨i, l, hi, hl, ne⟩ := one_lt_card_iff.mp (by omega : 1 < (tr C W).card)
  obtain ⟨ic, wi⟩ := tr_mem.mp hi
  obtain ⟨lc, wl⟩ := tr_mem.mp hl
  have nw : ¬ A ⊆ W := by
    intro aw
    have ia : i ∈ tr C A' := by rw [← eq]; exact tr_mem.mpr ⟨ic, aw.trans wi⟩
    have la : l ∈ tr C A' := by rw [← eq]; exact tr_mem.mpr ⟨lc, aw.trans wl⟩
    exact nk ((P.force hw ha' (bc.1 ic) (bc.1 lc) ne wi wl
      (tr_mem.mp ia).2 (tr_mem.mp la).2).trans wk)
  have other : ∀ t ∈ tr C W, B ⊆ t := by
    intro t ht
    obtain ⟨tc, wt⟩ := tr_mem.mp ht
    have diff : t ≠ j := fun e => bad (e ▸ wt)
    apply missing t tc diff
    intro at'
    exact nw (P.force hw ha (bc.1 tc) kz (fun e => kc (e ▸ tc)) wt wk at' ak)
  exact bk ((P.force hw hb (bc.1 ic) (bc.1 lc) ne wi wl
    (other i hi) (other l hl)).trans wk)

lemma Plane.unique_peak (P : Plane F D Z) (bc : Best D Z C)
    (sx : X ⊆ F) (sy : Y ⊆ F)
    (ix : Set.InjOn (tr Z) (↑X : Set (Set α))) (iy : Set.InjOn (tr Z) (↑Y : Set (Set α)))
    (join : ∀ U ∈ X, ∀ V ∈ Y, U ∪ V ∈ D)
    (wide : ∀ U ∈ X, ∀ V ∈ Y, (tr C U).card + (tr C V).card = C.card + 1)
    (upper : ∀ L, Best D Z L → ∀ U ∈ X, ∀ V ∈ Y,
      (tr L U).card + (tr L V).card ≤ L.card + 1)
    (many : D.card < Y.card) : Set.InjOn (tr C) (↑X : Set (Set α)) := by
  have step : ∀ U ∈ X, ∀ V ∈ X, tr C U = tr C V → tr Z U ⊆ tr Z V := by
    intro A ha A' ha' eq k hk
    obtain ⟨kz, ak⟩ := tr_mem.mp hk
    refine tr_mem.mpr ⟨kz, ?_⟩
    by_contra nk
    have kc : k ∉ C := by
      intro h
      have t : k ∈ tr C A' := by rw [← eq]; exact tr_mem.mpr ⟨h, ak⟩
      exact nk (tr_mem.mp t).2
    obtain ⟨B, hb, miss⟩ : ∃ B ∈ Y, ¬ Covers C A B := by
      by_contra bad
      have all : ∀ B ∈ Y, Covers C A B := by
        intro B hb
        by_contra fail
        exact bad ⟨B, hb, fail⟩
      have card := P.codes bc (sx ha) sy iy all
      have sub : (Y.image fun B => A ∪ B) ⊆ D := by
        intro W hw
        obtain ⟨B, h, rfl⟩ := mem_image.mp hw
        exact join A ha B h
      exact (Nat.not_le_of_gt many) (card ▸ card_le_card sub)
    obtain ⟨size, j, jc, ja, jb, missing⟩ :=
      one_missing bc.2.1 (join A ha B hb) (wide A ha B hb) miss
    have equal : A ∪ B = A' ∪ B := by
      apply P.same_pair bc.1 (join A ha B hb) (join A' ha' B hb) size
      rw [tr_union, tr_union, eq]
    have bk : ¬ B ⊆ k := fun h => nk
      (Set.subset_union_left.trans (equal.ge.trans (Set.union_subset ak h)))
    have controls := P.defenders bc (sx ha) (sx ha') (sy hb) eq kz kc ak nk bk missing
    obtain ⟨best, same⟩ := bc.exchange jc kz kc controls
    have larger := upper _ best A ha B hb
    rw [tr_gain kc ja, tr_gain kc jb, if_pos ak, if_neg bk, same] at larger
    have := wide A ha B hb
    omega
  intro U hu V hv e
  exact ix hu hv (Subset.antisymm (step U hu V hv e) (step V hv U hu e.symm))

end FrankPrism

namespace FrankPrism
open Finset Classical

variable {α : Type} {F X Y D Z C : Finset (Set α)} {n : ℕ}

def Terminal (α : Type) : Prop :=
  ∀ {X Y D C : Finset (Set α)} {T : Set α} {p q : ℕ},
  C ⊆ D → T ∈ D → tr C T = ∅ → Good D C →
  (∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D) →
  (∀ A ∈ X, (tr C A).card = p) → (∀ B ∈ Y, (tr C B).card = q) →
  Set.InjOn (tr C) (↑X : Set (Set α)) → Set.InjOn (tr C) (↑Y : Set (Set α)) →
  p+q = C.card+1 → D.card+2 ≤ X.card → D.card+2 ≤ Y.card → False

lemma Scheme.upper (S : Scheme F X Y D Z n) (bc : Best D Z C) :
    ∀ A ∈ X, ∀ B ∈ Y, (tr C A).card + (tr C B).card ≤ C.card+1 := by
  have xp : X.Nonempty := card_pos.mp (by rw [S.cx]; exact S.pos)
  have yp : Y.Nonempty := card_pos.mp (by rw [S.cy]; exact S.pos)
  obtain ⟨p, u, nx⟩ := peak_exists C xp
  obtain ⟨q, v, ny⟩ := peak_exists C yp
  obtain ⟨e, _, _⟩ := S.plane.bound bc S.subX S.subY S.ix S.iy S.cross
    S.cx S.cy (S.energy C bc) u v nx ny
  intro A ha B hb
  exact (Nat.add_le_add (u A ha) (v B hb)).trans e.le

lemma Scheme.impossible (S : Scheme F X Y D Z n) (ending : Terminal α) : False := by
  obtain ⟨C, bc⟩ := best_exists D Z
  obtain ⟨T, ht, st⟩ := S.top
  have xp : X.Nonempty := card_pos.mp (by rw [S.cx]; exact S.pos)
  have yp : Y.Nonempty := card_pos.mp (by rw [S.cy]; exact S.pos)
  obtain ⟨p, u, nx⟩ := peak_exists C xp
  obtain ⟨q, v, ny⟩ := peak_exists C yp
  obtain ⟨e, ax, ay⟩ := S.plane.bound bc S.subX S.subY S.ix S.iy S.cross
    S.cx S.cy (S.energy C bc) u v nx ny
  let L := peak C X p
  let R := peak C Y q
  change D.card + 2 ≤ L.card at ax
  change D.card + 2 ≤ R.card at ay
  have lx : L ⊆ X := peak_sub _ _ _
  have ry : R ⊆ Y := peak_sub _ _ _
  have lf : L ⊆ F := Subset.trans lx S.subX
  have rf : R ⊆ F := Subset.trans ry S.subY
  have li : Set.InjOn (tr Z) (↑L : Set (Set α)) :=
    fun _ a _ b g => S.ix (lx a) (lx b) g
  have ri : Set.InjOn (tr Z) (↑R : Set (Set α)) :=
    fun _ a _ b g => S.iy (ry a) (ry b) g
  have hL : ∀ A ∈ L, (tr C A).card = p := fun _ ha => (mem_filter.mp ha).2
  have hR : ∀ B ∈ R, (tr C B).card = q := fun _ hb => (mem_filter.mp hb).2
  have join : ∀ A ∈ L, ∀ B ∈ R, A ∪ B ∈ D :=
    fun A ha B hb => S.cross A (lx ha) B (ry hb)
  have wide : ∀ A ∈ L, ∀ B ∈ R, (tr C A).card + (tr C B).card = C.card+1 := by
    intro A ha B hb
    rw [hL A ha, hR B hb, e]
  have upper : ∀ K, Best D Z K → ∀ A ∈ L, ∀ B ∈ R,
      (tr K A).card + (tr K B).card ≤ K.card+1 :=
    fun _ best A ha B hb => S.upper best A (lx ha) B (ry hb)
  have il : Set.InjOn (tr C) (↑L : Set (Set α)) :=
    S.plane.unique_peak bc lf rf li ri join wide upper (by omega)
  have ir : Set.InjOn (tr C) (↑R : Set (Set α)) := by
    apply S.plane.unique_peak bc rf lf ri li
    · intro B hb A ha
      rw [Set.union_comm]
      exact join A ha B hb
    · intro B hb A ha
      rw [Nat.add_comm]
      exact wide A ha B hb
    · intro K best B hb A ha
      rw [Nat.add_comm]
      exact upper K best A ha B hb
    · omega
  have tc : tr C T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨ic, ti⟩ := tr_mem.mp hi
    have t : i ∈ tr Z T := tr_mem.mpr ⟨bc.1 ic, ti⟩
    rw [st] at t
    exact notMem_empty i t
  exact ending (Subset.trans bc.1 S.plane.subZ) ht tc bc.2.1 join hL hR il ir e ax ay

theorem solve {α : Type} (ending : Terminal α)
    (F : Finset (Set α)) (x y : α) (m t : ℕ)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hm : 5 ≤ m) :
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m+1 → X.card = m+1+t → Y.card = m+1+t → D.card = m →
    (∀ L ∈ X, ∀ M ∈ X, tr D M ⊆ tr D L → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, tr D M ⊆ tr D L → L ⊆ M) →
    (¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ R ∈ D,
      U ⊂ V ∧ V ⊂ W ∧ W ⊂ R)) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := by
  intro N X Y D cn cx cy cd sx sy height
  by_contra bad
  have rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ m + (m+1+t) := by
    intro z zx zy
    by_contra high
    exact bad ⟨z,zx,zy,by omega⟩
  have S : Stack F N X Y D x y m (m+1+t) :=
    ⟨closed, rfl, rfl, rfl, rfl, cn, cx, cy, cd, rare⟩
  obtain ⟨Z, shape⟩ := S.make (by omega) (by omega) sx sy height
  exact shape.impossible ending

end FrankPrism

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R3_H1_R1.H1 := by
  intro α F x y m t closed _ hm _ _ _ _ cn cx cy cd _ _ _ _ sx sy _ _ height _ _ _ _ _
  exact FrankPrism.solve (@FrankPrism.finish α) F x y m t closed hm cn cx cy cd sx sy height
