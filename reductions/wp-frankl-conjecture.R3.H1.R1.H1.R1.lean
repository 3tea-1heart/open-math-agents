import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1

-- Credit: @Amaya12138
/-!
# The join of two minima in height three

If W and V are the only minima and J = W ∪ V is proper, height three
makes J a coatom. Below J each of the two union projections has just
two values. In each exclusive cell and the double cell their joint
image omits (W,V), and the projections are jointly injective. The
neither cell can also use (W,V), giving at most 3+3+3+4 = 13 rows.
Outside J every row contains any fixed point of the top outside J.
Width at least three forces at least six double rows, so at least
fourteen rows must lie below J. This rules out the proper join.
-/
namespace OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1
open Classical Finset OMA.R_wp_frankl_conjecture_R3 OMA.R_wp_frankl_conjecture_R3_H1_R1

lemma six {α : Type} (D : Finset (Set α)) (W V J T : Set α)
    (dw : W ∈ D) (dv : V ∈ D) (dj : J ∈ D) (dt : T ∈ D)
    (wv : ¬ W ⊆ V) (vw : ¬ V ⊆ W) (wj : W ⊆ J) (vj : V ⊆ J)
    (jt : J ⊂ T) (top : ∀ R ∈ D, R ⊆ T) (cov : ∀ R ∈ D, W ⊆ R ∨ V ⊆ R)
    (width : ∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) : 6 ≤ D.card := by
  obtain ⟨A,da,B,db,C,dc,ab,ba,ac,ca,bc,cb⟩ := width
  let S : Finset (Set α) := {A,B,C}
  have sd : S ⊆ D := insert_subset da (insert_subset db (singleton_subset_iff.mpr dc))
  have sz : S.card = 3 := by
    have e : A ≠ B := fun e => ab (by rw [e])
    have f : A ≠ C := fun e => ac (by rw [e])
    have g : B ≠ C := fun e => bc (by rw [e])
    simp [S,e,f,g]
  have anti : ∀ L ∈ S, ∀ R ∈ S, L ⊆ R → L = R := by
    simp only [S,mem_insert,mem_singleton]
    rintro L (rfl|rfl|rfl) R (rfl|rfl|rfl) h <;> first | rfl | contradiction
  have nt : T ∉ S := by
    intro h
    exact ab ((anti A (by simp [S]) T h (top A da)) ▸
      (show T ⊆ B from (anti B (by simp [S]) T h (top B db)).symm.subset))
  have notboth : W ∈ S → V ∈ S → False := by
    intro sw sv
    have le : S ⊆ ({W,V} : Finset (Set α)) := by
      intro R hr
      rcases cov R (sd hr) with wr|vr
      · exact mem_insert.mpr (Or.inl (anti W sw R hr wr).symm)
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (anti V sv R hr vr).symm))
    have := card_le_card le
    have := card_insert_le W ({V} : Finset (Set α))
    have : ({V} : Finset (Set α)).card = 1 := card_singleton _
    omega
  have add : ∀ L ∈ D, ∀ R ∈ D, L ∉ S → R ∉ S → L ≠ R → L ⊆ J → R ⊆ J → 6 ≤ D.card := by
    intro L dl R dr ls rs lr lj rj
    have tl : T ≠ L := fun e => jt.2 (e.symm ▸ lj)
    have tr : T ≠ R := fun e => jt.2 (e.symm ▸ rj)
    have sub : insert T (insert L (insert R S)) ⊆ D := insert_subset dt (insert_subset dl (insert_subset dr sd))
    have h := card_le_card sub
    rw [card_insert_of_notMem (by simp [tl,tr,nt]),card_insert_of_notMem (by simp [lr,ls]),
      card_insert_of_notMem rs,sz] at h
    exact h
  have wne : W ≠ J := fun e => vw (e.symm ▸ vj)
  have vne : V ≠ J := fun e => wv (e.symm ▸ wj)
  by_cases js : J ∈ S
  · exact add W dw V dv (fun h => wne (anti W h J js wj)) (fun h => vne (anti V h J js vj))
      (fun e => wv (by rw [e])) wj vj
  by_cases sw : W ∈ S
  · exact add V dv J dj (notboth sw) js vne vj Set.Subset.rfl
  exact add W dw J dj sw js wne wj Set.Subset.rfl

def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    (∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) →
    (∃ W ∈ E, ∃ V ∈ E, W ≠ V ∧ E = {W,V} ∧ ∀ A ∈ D, A ⊆ W ∪ V) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    (∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) →
    3 ≤ E.card →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3_H1_R1.H1 := by
  intro h₃ h₄ α F x y m t hc xy big
  let N := F.filter fun A => x ∉ A ∧ y ∉ A
  let X := F.filter fun A => x ∈ A ∧ y ∉ A
  let Y := F.filter fun A => x ∉ A ∧ y ∈ A
  let D := F.filter fun A => x ∈ A ∧ y ∈ A
  intro _ _ _ _ cn cx cy cd left right nl count sx sy bound chain height branch _ pairs forks width
  change N.card = m + 1 at cn
  change X.card = m + 1 + t at cx
  change Y.card = m + 1 + t at cy
  change D.card = m at cd
  let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
  by_cases many : 3 ≤ E.card
  · exact h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain height branch pairs forks width many
  by_contra bad
  have rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ 2*m+1+t := by
    intro z zx zy
    have h : ¬ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := fun ge => bad ⟨z,zx,zy,ge⟩
    omega
  have act : ∀ W ∈ D, ∀ A ∈ F, W ∪ A ∈ D := by
    intro W hw A ha
    obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hc W fw A ha,Or.inl xw,Or.inl yw⟩
  obtain ⟨T,ht,top⟩ := top_row D (card_pos.mp (by omega))
    (fun W hw A ha => act W hw A (mem_filter.mp ha).1)
  obtain ⟨W,dw,_,mw⟩ := descend D T ht
  obtain ⟨H,dh,wh⟩ : ∃ H ∈ D, ¬ W ⊆ H := by
    by_contra n
    exact nl W dw (fun R dr => by_contra fun h => n ⟨R,dr,h⟩)
  obtain ⟨V,dv,vh,mv⟩ := descend D H dh
  have wv : ¬ W ⊆ V := fun h => wh (fun _ e => vh (h e))
  have ne : W ≠ V := fun e => wv (by rw [e])
  have vw : ¬ V ⊆ W := fun h => ne (mw V dv h).symm
  have ew : W ∈ E := mem_filter.mpr ⟨dw,mw⟩
  have ev : V ∈ E := mem_filter.mpr ⟨dv,mv⟩
  have eq : E = {W,V} := (eq_of_subset_of_card_le
    (insert_subset ew (singleton_subset_iff.mpr ev)) (by rw [card_pair ne]; omega)).symm
  have cov : ∀ R ∈ D, W ⊆ R ∨ V ⊆ R := by
    intro R dr
    obtain ⟨L,dl,lr,ml⟩ := descend D R dr
    have el : L ∈ E := mem_filter.mpr ⟨dl,ml⟩
    rw [eq,mem_insert,mem_singleton] at el
    rcases el with rfl|rfl
    · exact Or.inl lr
    exact Or.inr lr
  let J := W ∪ V
  have dj : J ∈ D := act W dw V (mem_filter.mp dv).1
  have wj : W ⊆ J := Set.subset_union_left
  have vj : V ⊆ J := Set.subset_union_right
  have jt : J ⊂ T := by
    refine ⟨top J dj,?_⟩
    intro tj
    exact bad (h₃ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound
      chain height branch pairs forks width ⟨W,ew,V,ev,ne,eq,fun R dr _ h => tj (top R dr h)⟩)
  have size := six D W V J T dw dv dj ht wv vw wj vj jt top cov width
  have edge : ∀ L ∈ D, L ⊆ J → ∀ A ∈ F, A ⊆ J → L ∪ A = L ∨ L ∪ A = J := by
    intro L dl lj A fa aj
    by_cases al : L ∪ A ⊆ L
    · exact Or.inl (Set.Subset.antisymm al Set.subset_union_left)
    have sub := Set.union_subset_iff.mpr ⟨lj,aj⟩
    exact Or.inr (Set.Subset.antisymm sub (by_contra fun n => height
      ⟨L,dl,_,act L dl A fa,J,dj,T,ht,⟨Set.subset_union_left,al⟩,⟨sub,n⟩,jt⟩))
  let f := fun A : Set α => (W ∪ A,V ∪ A)
  let P := ({W,J} : Finset (Set α)) ×ˢ ({V,J} : Finset (Set α))
  have cp : P.card = 4 := by
    unfold P
    rw [card_product,card_pair (show W ≠ J from fun e => vw (e.symm ▸ vj)),
      card_pair (show V ≠ J from fun e => wv (e.symm ▸ wj))]
  have maps : ∀ A ∈ F, A ⊆ J → f A ∈ P := by
    intro A fa aj
    simp only [P,f,mem_product,mem_insert,mem_singleton]
    exact ⟨edge W dw wj A fa aj,edge V dv vj A fa aj⟩
  have refl : ∀ A B : Set α, f A = f B →
      (D.filter fun R => B ⊆ R) ⊆ (D.filter fun R => A ⊆ R) := by
    intro A B e R hr
    obtain ⟨dr,br⟩ := mem_filter.mp hr
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    refine mem_filter.mpr ⟨dr,?_⟩
    rcases cov R dr with wr|vr
    · have h : W ∪ A ⊆ R := by rw [e₁]; exact Set.union_subset_iff.mpr ⟨wr,br⟩
      exact fun _ a => h (Or.inr a)
    have h : V ∪ A ⊆ R := by rw [e₂]; exact Set.union_subset_iff.mpr ⟨vr,br⟩
    exact fun _ a => h (Or.inr a)
  have core : ∀ A : Set α, f A = (W,V) → ∀ R ∈ D, A ⊆ R := by
    intro A e R dr
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    rcases cov R dr with wr|vr
    · exact fun _ a => wr ((show W ∪ A ⊆ W from e₁.subset) (Or.inr a))
    exact fun _ a => vr ((show V ∪ A ⊆ V from e₂.subset) (Or.inr a))
  have inj : ∀ S : Finset (Set α),
      (∀ L ∈ S, ∀ M ∈ S, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
      Set.InjOn f (↑S : Set (Set α)) := by
    intro S r A ha B hb e
    exact Set.Subset.antisymm (r A ha B hb (refl A B e)) (r B hb A ha (refl B A e.symm))
  have joinInj : ∀ S : Finset (Set α), Set.InjOn f (↑S : Set (Set α)) →
      ∀ A : Set α, f A = (W,V) → Set.InjOn (fun B => A ∪ B) (↑S : Set (Set α)) := by
    intro S i A e B hb C hc' u
    change A ∪ B = A ∪ C at u
    apply i hb hc'
    have aux : ∀ L ∈ D, L ∪ B = L ∪ C := by
      intro L dl
      have la := Set.Subset.antisymm (Set.union_subset_iff.mpr ⟨Set.Subset.rfl,core A e L dl⟩)
        Set.subset_union_left
      calc
        L ∪ B = (L ∪ A) ∪ B := by rw [la]
        _ = L ∪ C := by rw [Set.union_assoc,u,← Set.union_assoc,la]
    exact Prod.ext (aux W dw) (aux V dv)
  have three : ∀ S : Finset (Set α), S ⊆ F → Set.InjOn f (↑S : Set (Set α)) →
      (∀ A ∈ S, f A ≠ (W,V)) → (S.filter fun A => A ⊆ J).card ≤ 3 := by
    intro S sf i no
    have mem : (W,V) ∈ P := by simp [P]
    have := card_erase_add_one mem
    refine le_trans (b := (P.erase (W,V)).card) ?_ (by omega)
    apply card_le_card_of_injOn f
    · intro A ha
      obtain ⟨sa,aj⟩ := mem_filter.mp ha
      exact mem_erase.mpr ⟨no A sa,maps A (sf sa) aj⟩
    exact fun _ ha _ hb => i (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have bx := three X (filter_subset _ _) (inj X sx) (fun A ha e => left A ha (joinInj Y (inj Y sy) A e))
  have by' := three Y (filter_subset _ _) (inj Y sy) (fun A ha e => right A ha (by
    intro B hb C hc' u
    change B ∪ A = C ∪ A at u
    rw [Set.union_comm B,Set.union_comm C] at u
    exact joinInj X (inj X sx) A e hb hc' u))
  have bd := three D (filter_subset _ _) (inj D (by
    intro L dl M dm h
    exact (mem_filter.mp (h (mem_filter.mpr ⟨dm,Set.Subset.rfl⟩))).2))
    (fun A da e => nl A da (core A e))
  have off : ∀ A ∈ N, ∀ z ∈ A, ¬ (z ∈ W ∧ z ∈ V) := by
    intro A na z za both
    obtain ⟨fa,xa,ya⟩ := mem_filter.mp na
    have dis : Disjoint X Y := disjoint_left.mpr fun _ a b =>
      (mem_filter.mp b).2.1 (mem_filter.mp a).2.1
    have sub : X ∪ Y ⊆ F.filter fun B => z ∈ B := by
      intro B hb
      have freq := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
      have forced : ∀ C ∈ F, x ∈ C → y ∈ C → z ∈ C := by
        intro C fc xc yc
        exact (cov C (mem_filter.mpr ⟨fc,xc,yc⟩)).elim (fun w => w both.1) (fun v => v both.2)
      rcases mem_union.mp hb with xb|yb
      · obtain ⟨fb,xB,yB⟩ := mem_filter.mp xb
        refine mem_filter.mpr ⟨fb,?_⟩
        by_contra n
        have le : Y ∪ D ⊆ F.filter fun C => z ∈ C := by
          intro C hC
          rcases mem_union.mp hC with a|a
          · obtain ⟨fc,_,yc⟩ := mem_filter.mp a
            exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inl xB) (Or.inr yc)).resolve_left n⟩
          obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
        have strict : Y ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
          (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
            (fun h => ya (mem_filter.mp h).2.2) (fun h => xa (mem_filter.mp h).2.1)⟩
        have high := card_lt_card strict
        rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
          (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)] at high
        omega
      obtain ⟨fb,xB,yB⟩ := mem_filter.mp yb
      refine mem_filter.mpr ⟨fb,?_⟩
      by_contra n
      have le : X ∪ D ⊆ F.filter fun C => z ∈ C := by
        intro C hC
        rcases mem_union.mp hC with a|a
        · obtain ⟨fc,xc,_⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inr xc) (Or.inl yB)).resolve_left n⟩
        obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
      have strict : X ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
        (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
          (fun h => xa (mem_filter.mp h).2.1) (fun h => xa (mem_filter.mp h).2.1)⟩
      have high := card_lt_card strict
      rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
        (mem_filter.mp a).2.2 (mem_filter.mp b).2.2)] at high
      omega
    have high := card_le_card sub
    rw [card_union_of_disjoint dis] at high
    have := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
    omega
  have bn : (N.filter fun A => A ⊆ J).card ≤ 4 := by
    rw [← cp]
    apply card_le_card_of_injOn f
    · intro A ha
      exact maps A (mem_filter.mp (mem_filter.mp ha).1).1 (mem_filter.mp ha).2
    have sub : ∀ A ∈ N, ∀ B : Set α, f A = f B → A ⊆ B := by
      intro A na B e z za
      obtain ⟨a,b⟩ := Prod.mk.inj e
      by_contra n
      exact off A na z za ⟨(show z ∈ W ∪ B from a.subset (Or.inr za)).resolve_right n,
        (show z ∈ V ∪ B from b.subset (Or.inr za)).resolve_right n⟩
    intro A ha B hb e
    exact Set.Subset.antisymm (sub A (mem_filter.mp ha).1 B e) (sub B (mem_filter.mp hb).1 A e.symm)
  obtain ⟨z,zt,zj⟩ := Set.not_subset.mp jt.2
  have low := rare z (fun e => zj (e.symm ▸ wj (mem_filter.mp dw).2.1))
    (fun e => zj (e.symm ▸ wj (mem_filter.mp dw).2.2))
  have out : F.filter (fun A => ¬ A ⊆ J) ⊆ F.filter fun A => z ∈ A := by
    intro A ha
    obtain ⟨fa,aj⟩ := mem_filter.mp ha
    have d := act J dj A fa
    have tj : T ⊆ J ∪ A := by_contra fun n => height
      ⟨W,dw,J,dj,_,d,T,ht,⟨wj,fun h => vw (fun _ e => h (vj e))⟩,
        ⟨Set.subset_union_left,fun h => aj (fun _ e => h (Or.inr e))⟩,top _ d,n⟩
    exact mem_filter.mpr ⟨fa,(tj zt).resolve_left zj⟩
  have split : ∀ S : Finset (Set α), S.card = (S.filter fun A => x ∈ A ∧ y ∈ A).card +
      (S.filter fun A => x ∈ A ∧ y ∉ A).card + ((S.filter fun A => x ∉ A ∧ y ∈ A).card +
      (S.filter fun A => x ∉ A ∧ y ∉ A).card) := by
    intro S
    have h := card_filter_add_card_filter_not (s := S) (fun A => x ∈ A)
    have a := card_filter_add_card_filter_not (s := S.filter fun A => x ∈ A) (fun A => y ∈ A)
    have b := card_filter_add_card_filter_not (s := S.filter fun A => x ∉ A) (fun A => y ∈ A)
    simp only [filter_filter] at a b
    rw [a,b,h]
  have tot : F.card = D.card + X.card + (Y.card + N.card) := split F
  have inside := split (F.filter fun A => A ⊆ J)
  simp only [filter_filter] at inside
  simp only [N,D,X,Y,filter_filter,and_comm,and_assoc] at inside bn bx by' bd
  have := card_le_card out
  have := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ J)
  omega

end OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1
