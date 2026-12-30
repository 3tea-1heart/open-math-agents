import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# Recovering the two auxiliary coordinates from edge differences

Keep the two lists Z and Y which determine all target intercepts.
The additive equations prescribe differences of X along S and differences
of W along S after inverting P. For each graph choose a smallest set meeting
every nonempty invariant subset. Each chosen vertex has a neighbour outside
the set, with different vertices using different neighbours, so at most
three seed values suffice. Given these seeds, both lists are unique.

Thus a connected pair needs only two extra scalar entries. If a graph needs
more, it has an invariant cut of size two or three. The corresponding subset
of the opposite labels has a constant sum across all six matchings.
The inverse functions in the tests denote unique solutions of linear systems
with seven unknowns. The tests explicitly check their equations.

Original statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
open Finset Function
open scoped Classical

theorem seeds (E : Fin 6 → Equiv.Perm (Fin 7)) (mv : ∀ i, ∃ h, E h i ≠ i) :
    ∃ R : Finset (Fin 7), R.card ≤ 3 ∧
    Function.Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (E h i)), (fun i : R => X i))) ∧
    (1 < R.card → ∃ T : Finset (Fin 7), 2 ≤ T.card ∧ T.card ≤ 3 ∧
       ∀ h i, E h i ∈ T ↔ i ∈ T) := by
  let stable := fun T : Finset (Fin 7) => ∀ h i, E h i ∈ T ↔ i ∈ T
  let covers := fun A : Finset (Fin 7) =>
    ∀ T, stable T → T.Nonempty → ∃ i ∈ A, i ∈ T
  let C := univ.filter covers
  have full : (univ : Finset (Fin 7)) ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro T _ ⟨i, hi⟩
    exact ⟨i,mem_univ _,hi⟩
  obtain ⟨R,hR,minimal⟩ := exists_min_image C card ⟨_,full⟩
  have cover : covers R := (mem_filter.mp hR).2
  have witness (A : Finset (Fin 7)) (small : A.card < R.card) :
      ∃ T, stable T ∧ T.Nonempty ∧ ∀ j ∈ A, j ∉ T := by
    by_contra! bad
    have a : covers A := by
      intro T ht ne
      exact bad T ht ne
    exact small.not_ge (minimal _ (mem_filter.mpr ⟨mem_univ _,a⟩))
  have own (i : Fin 7) (hi : i ∈ R) :
      ∃ T, stable T ∧ i ∈ T ∧ ∀ j ∈ R, j ∈ T → j = i := by
    obtain ⟨T,ht,ne,miss⟩ := witness (R.erase i) (card_erase_lt_of_mem hi)
    have only : ∀ j ∈ R, j ∈ T → j = i :=
      fun j hj tj => by_contra fun n => miss j (mem_erase.mpr ⟨n,hj⟩) tj
    obtain ⟨j,hj,tj⟩ := cover T ht ne
    exact ⟨T,ht,only j hj tj ▸ tj,only⟩
  choose step moved using mv
  let f := fun i => E (step i) i
  have out : R.image f ⊆ univ \ R := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨T,ht,ti,only⟩ := own i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => moved i (only _ h ((ht _ _).mpr ti))⟩
  have inj : Set.InjOn f ↑R := by
    intro i hi j hj eq
    obtain ⟨T,ht,tj,only⟩ := own j hj
    exact only i hi ((ht (step i) i).mp (show f i ∈ T from eq.symm ▸
      (show f j ∈ T from (ht _ _).mpr tj)))
  refine ⟨R, ?_, ?_, ?_⟩
  · have bound := card_le_card out
    rw [card_image_iff.mpr inj, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin] at bound
    omega
  · intro X Y same
    have diff : ∀ h i, X i - X (E h i) = Y i - Y (E h i) :=
      fun h i => congrFun (congrFun (congrArg Prod.fst same) h) i
    have val : ∀ i ∈ R, X i = Y i :=
      fun i hi => congrFun (congrArg Prod.snd same) ⟨i,hi⟩
    funext i
    let T := univ.filter fun j => X j - Y j = X i - Y i
    have st : stable T := by
      intro h j
      simp only [T,mem_filter,mem_univ,true_and]
      constructor <;> intro e <;> linarith only [e,diff h j]
    obtain ⟨j,hj,eq⟩ := cover T st ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact sub_eq_zero.mp (((mem_filter.mp eq).2).symm.trans (sub_eq_zero.mpr (val j hj)))
  · intro big
    obtain ⟨T,ht,ne,miss⟩ := witness {0} (by simpa using big)
    have two (A : Finset (Fin 7)) (ha : stable A) (na : A.Nonempty) : 2 ≤ A.card := by
      obtain ⟨i,hi⟩ := na
      exact one_lt_card.mpr ⟨f i,(ha (step i) i).mpr hi,i,hi,moved i⟩
    by_cases sm : T.card ≤ 3
    · exact ⟨T,two T ht ne,sm,ht⟩
    · have hc : stable (univ \ T) := by
        intro h i
        simp only [mem_sdiff,mem_univ,true_and,ht h i]
      refine ⟨univ \ T,two _ hc ⟨0,mem_sdiff.mpr ⟨mem_univ _,miss _ (mem_singleton_self _)⟩⟩,?_,hc⟩
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega

theorem cut_sum (E : Fin 6 → Equiv.Perm (Fin 7)) (T : Finset (Fin 7))
    (st : ∀ h i, E h i ∈ T ↔ i ∈ T)
    (A B : Fin 7 → ℚ) (F : Fin 6 → Fin 7 → ℚ)
    (eq : ∀ h i, A i + F h i = A (E h i) + B (E h i)) (h : Fin 6) :
    (∑ i ∈ T, F h i) = ∑ i ∈ T, B i := by
  have im : T.image (E h) = T := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (st h i).mpr hi
    · intro hj
      exact mem_image.mpr ⟨(E h).symm j, (st h _).mp (by simpa using hj),
        (E h).apply_symm_apply j⟩
  have sum := sum_congr (s₁ := T) rfl (fun i _ => eq h i)
  have reindex : (∑ i ∈ T, (A (E h i) + B (E h i))) = ∑ i ∈ T, (A i + B i) := by
    have aux := sum_image (f := fun i => A i + B i)
      (show Set.InjOn (E h) ↑T from (E h).injective.injOn)
    rw [im] at aux
    exact aux.symm
  rw [reindex,sum_add_distrib,sum_add_distrib] at sum
  exact add_left_cancel sum


/-- Both graphs use at most one seed. -/
def H1 : Prop :=
  ¬ ∃ (y z:Fin 7 → Fin (2 * 5^12+1))
      (R Q:Finset (Fin 7)) (x:R → Fin (2 * 5^12+1)) (w:Q → Fin (2 * 5^12+1))
      (pc:Fin 6 → Fin 7 × Fin 7)
      (P S:Fin 6 → Equiv.Perm (Fin 7)) (pos:Bool),
    let Y := fun i => ((y i).val:ℚ)
    let Z := fun i => ((z i).val:ℚ)
    let E := fun h => (P h).symm.trans (S h)
    let dx := fun X:Fin 7 → ℚ => ((fun h i => X i - X (S h i)), fun i:R => X i)
    let dw := fun W:Fin 7 → ℚ => ((fun h i => W i - W (E h i)), fun i:Q => W i)
    let bx := ((fun h i => Y (S h i) - Y (P h i)), fun i:R => ((x i).val:ℚ))
    let bw := ((fun h i => Z (E h i) - Z ((P h).symm i)), fun i:Q => ((w i).val:ℚ))
    let X := invFun dx bx
    let W := invFun dw bw
    R.card≤1 ∧ Q.card≤1 ∧
    Injective dx ∧ Injective dw ∧ dx X=bx ∧ dw W=bw ∧
    let c := fun j => Z (pc j).1+Y (pc j).2
    let twin := fun A B:Fin 7 → ℚ => ∀ i j, (A i=A j ↔ B i=B j) ∧
      (A i < A j → (pos=true → B i < B j) ∧ (pos=false → B j < B i))
    let u := fun h i => Z i+Y (P h i)
    let extra := fun h z => (∃ i, u h i=z) ∧
      ((∀ j, c j≠z) ∨ ∃ i j, i≠j ∧ u h i=z ∧ u h j=z)
    ¬ (∀ a b:Fin 7 → Fin (2 * 5^6+1),
      let A := fun i => ((a i).val:ℚ)
      let B := fun i => ((b i).val:ℚ)
      ((∀ h i, A i+B (P h i)=A (S h i)+B (S h i)) ∧
       (∀ i j, X i+Y i=X j+Y j → A i+B i=A j+B j)) →
      a 0=a 1 → ∀ i, a i=a 0 ∧ b i=b 0) ∧
    Injective X ∧ Injective Y ∧ Injective c ∧
    Injective (fun i => X i - Z i) ∧
    twin X Z ∧ twin Y W ∧ twin (fun i => X i+Y i) (fun i => Z i+W i) ∧
    P 0=Equiv.refl _ ∧ S 0=Equiv.refl _ ∧
    6≤(univ.image (fun i => X i+Y i)).card ∧
    (∀ h j, (∃ i, u h i=c j) ↔ j≠h) ∧
    (∀ i, ∃ h, P h i≠i) ∧
    (∀ h k, h≠k → ∀ i, extra h (u h i) → extra k (u h i) → False)

/-- A small invariant subset forces a constant partial sum. -/
def H2 : Prop :=
  ¬ ∃ (y z:Fin 7 → Fin (2 * 5^12+1))
      (R Q:Finset (Fin 7)) (x:R → Fin (2 * 5^12+1)) (w:Q → Fin (2 * 5^12+1))
      (pc:Fin 6 → Fin 7 × Fin 7)
      (P S:Fin 6 → Equiv.Perm (Fin 7)) (pos:Bool),
    let Y := fun i => ((y i).val:ℚ)
    let Z := fun i => ((z i).val:ℚ)
    let E := fun h => (P h).symm.trans (S h)
    let dx := fun X:Fin 7 → ℚ => ((fun h i => X i - X (S h i)), fun i:R => X i)
    let dw := fun W:Fin 7 → ℚ => ((fun h i => W i - W (E h i)), fun i:Q => W i)
    let bx := ((fun h i => Y (S h i) - Y (P h i)), fun i:R => ((x i).val:ℚ))
    let bw := ((fun h i => Z (E h i) - Z ((P h).symm i)), fun i:Q => ((w i).val:ℚ))
    let X := invFun dx bx
    let W := invFun dw bw
    R.card≤3 ∧ Q.card≤3 ∧
    (∃ T:Finset (Fin 7), 2≤T.card ∧ T.card≤3 ∧
      (((∀ h i, S h i ∈ T ↔ i ∈ T) ∧ (∀ h, (∑ i ∈ T, Y (P h i))=∑ i ∈ T, Y i)) ∨
       ((∀ h i, E h i ∈ T ↔ i ∈ T) ∧ (∀ h, (∑ i ∈ T, Z ((P h).symm i))=∑ i ∈ T, Z i)))) ∧
    Injective dx ∧ Injective dw ∧ dx X=bx ∧ dw W=bw ∧
    let c := fun j => Z (pc j).1+Y (pc j).2
    let twin := fun A B:Fin 7 → ℚ => ∀ i j, (A i=A j ↔ B i=B j) ∧
      (A i < A j → (pos=true → B i < B j) ∧ (pos=false → B j < B i))
    let u := fun h i => Z i+Y (P h i)
    let extra := fun h z => (∃ i, u h i=z) ∧
      ((∀ j, c j≠z) ∨ ∃ i j, i≠j ∧ u h i=z ∧ u h j=z)
    ¬ (∀ a b:Fin 7 → Fin (2 * 5^6+1),
      let A := fun i => ((a i).val:ℚ)
      let B := fun i => ((b i).val:ℚ)
      ((∀ h i, A i+B (P h i)=A (S h i)+B (S h i)) ∧
       (∀ i j, X i+Y i=X j+Y j → A i+B i=A j+B j)) →
      a 0=a 1 → ∀ i, a i=a 0 ∧ b i=b 0) ∧
    Injective X ∧ Injective Y ∧ Injective c ∧
    Injective (fun i => X i - Z i) ∧
    twin X Z ∧ twin Y W ∧ twin (fun i => X i+Y i) (fun i => Z i+W i) ∧
    P 0=Equiv.refl _ ∧ S 0=Equiv.refl _ ∧
    6≤(univ.image (fun i => X i+Y i)).card ∧
    (∀ h j, (∃ i, u h i=c j) ↔ j≠h) ∧
    (∀ i, ∃ h, P h i≠i) ∧
    (∀ h k, h≠k → ∀ i, extra h (u h i) → extra k (u h i) → False)

set_option maxHeartbeats 2100000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  rintro small large ⟨a,pc,P,S,pos,net⟩
  let X := fun i => ((a 0 i).val : ℚ)
  let Y := fun i => ((a 1 i).val : ℚ)
  let Z := fun i => ((a 2 i).val : ℚ)
  let W := fun i => ((a 3 i).val : ℚ)
  let E := fun h => (P h).symm.trans (S h)
  have core := net
  obtain ⟨_,_,xi,yi,_,_,_,_,_,_,_,_,add,dual,_,move,_⟩ := core
  have smove (i : Fin 7) : ∃ h, S h i ≠ i := by
    obtain ⟨h,ne⟩ := move i
    refine ⟨h,?_⟩
    intro e
    have ha := add h i
    rw [e] at ha
    exact ne (yi (add_left_cancel ha))
  have emove (i : Fin 7) : ∃ h, E h i ≠ i := by
    obtain ⟨h,ne⟩ := move i
    refine ⟨h,?_⟩
    intro eq
    change S h ((P h).symm i) = i at eq
    have e := add h ((P h).symm i)
    rw [Equiv.apply_symm_apply,eq] at e
    have t := xi (add_right_cancel e)
    exact ne (by rw [← t, Equiv.apply_symm_apply]; exact t.symm)
  obtain ⟨R,szR,ri,cutR⟩ := seeds S smove
  obtain ⟨Q,szQ,qi,cutQ⟩ := seeds E emove
  have dual' (h : Fin 6) (i : Fin 7) :
      W i + Z ((P h).symm i) = W (E h i) + Z (E h i) := by
    rw [add_comm,add_comm (W _)]
    simpa only [E,Equiv.trans_apply,Equiv.apply_symm_apply] using dual h ((P h).symm i)
  let dx := fun T : Fin 7 → ℚ => ((fun h i => T i - T (S h i)), fun i : R => T i)
  let dw := fun T : Fin 7 → ℚ => ((fun h i => T i - T (E h i)), fun i : Q => T i)
  let bx := ((fun h i => Y (S h i) - Y (P h i)), fun i : R => X i)
  let bw := ((fun h i => Z (E h i) - Z ((P h).symm i)), fun i : Q => W i)
  have ex : dx X = bx := by
    refine Prod.ext ?_ rfl
    funext h i
    change X i - X (S h i) = Y (S h i) - Y (P h i)
    have e : X i + Y (P h i) = X (S h i) + Y (S h i) := add h i
    linarith only [e]
  have ew : dw W = bw := by
    refine Prod.ext ?_ rfl
    funext h i
    change W i - W (E h i) = Z (E h i) - Z ((P h).symm i)
    linarith only [dual' h i]
  have rx : Function.invFun dx bx = X := ex ▸ Function.leftInverse_invFun ri X
  have rw' : Function.invFun dw bw = W := ew ▸ Function.leftInverse_invFun qi W
  by_cases sm : R.card ≤ 1 ∧ Q.card ≤ 1
  · apply small
    refine ⟨a 1,a 2,R,Q,(fun i => a 0 i),(fun i => a 3 i),pc,P,S,pos,?_⟩
    refine ⟨sm.1,sm.2,ri,qi,?_,?_,?_⟩
    · rw [rx]; exact ex
    · rw [rw']; exact ew
    · dsimp only
      rw [rx,rw']
      obtain ⟨a1,_,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,_,_,rest⟩ := net
      exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,rest⟩
  · have cond : ∃ T : Finset (Fin 7), 2 ≤ T.card ∧ T.card ≤ 3 ∧
      (((∀ h i, S h i ∈ T ↔ i ∈ T) ∧ (∀ h, (∑ i ∈ T, Y (P h i)) = ∑ i ∈ T, Y i)) ∨
       ((∀ h i, E h i ∈ T ↔ i ∈ T) ∧ (∀ h, (∑ i ∈ T, Z ((P h).symm i)) = ∑ i ∈ T, Z i))) := by
      by_cases hr : 1 < R.card
      · obtain ⟨T,lo,hi,st⟩ := cutR hr
        exact ⟨T,lo,hi,Or.inl ⟨st,cut_sum S T st X Y (fun h i => Y (P h i)) add⟩⟩
      · obtain ⟨T,lo,hi,st⟩ := cutQ (by omega)
        exact ⟨T,lo,hi,Or.inr ⟨st,cut_sum E T st W Z (fun h i => Z ((P h).symm i)) dual'⟩⟩
    apply large
    refine ⟨a 1,a 2,R,Q,(fun i => a 0 i),(fun i => a 3 i),pc,P,S,pos,?_⟩
    refine ⟨szR,szQ,cond,ri,qi,?_,?_,?_⟩
    · rw [rx]; exact ex
    · rw [rw']; exact ew
    · dsimp only
      rw [rx,rw']
      obtain ⟨a1,_,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,_,_,rest⟩ := net
      exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,rest⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
