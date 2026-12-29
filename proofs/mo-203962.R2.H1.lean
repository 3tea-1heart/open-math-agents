import OMAReductions.R_mo_203962_R2

-- Step mo-203962.R2.H1: hypothesis H1 of reduction mo-203962.R2
-- Credit: @KirAnRumyantsev1
-- The first-four theorem and missing-diagonal framework are from T. Y. Chow and M. G. Tiefenbruck,
-- The Latin Tableau Conjecture, arXiv:2408.04086. The Hall/min-cut implementation and
-- fixed-fourth-diagonal, residual-matching constructions below were independently formalized.

namespace FerrersFirst4
open Classical
def Stable {D : YoungDiagram} (S : Finset D.cells) : Prop :=
  (∀ x ∈ S,∀ y∈S, x.val.1=y.val.1 → x = y) ∧
  (∀ x ∈ S,∀ y∈S, x.val.2=y.val.2 → x = y)
theorem exists_gap (D : YoungDiagram) : ∃ k : ℕ, ∃ i j : ℕ, i+j = k ∧ (i,j)∉D :=
  ⟨D.rowLen 0,0,D.rowLen 0, by omega, by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    exact lt_irrefl _⟩
noncomputable def mainK (D : YoungDiagram) : ℕ := Nat.find (exists_gap D)
theorem gap_at (D : YoungDiagram) : ∃ i j, i+j = mainK D ∧ (i,j)∉D :=
  Nat.find_spec (exists_gap D)
theorem below_main (D : YoungDiagram) {i j : ℕ} (h : i+j < mainK D) : (i,j)∈D := by
  by_contra hn
  exact (Nat.find_min (exists_gap D) h) ⟨i,j,rfl,hn⟩
theorem gap_covers {D : YoungDiagram} {i j : ℕ} (hgap : (i,j)∉D) (x : D.cells) :
    x.val.1 < i ∨ x.val.2 < j := by
  by_contra! h
  exact hgap (D.up_left_mem h.1 h.2 x.property)
theorem gap_stable_bound {D : YoungDiagram} {i j : ℕ}
    (hgap : (i,j)∉D) {S : Finset D.cells} (hS : Stable S) : S.card ≤ i+j := by
  let f (x : S) : Fin i ⊕ Fin j :=
    if h : x.val.val.1 < i then Sum.inl ⟨x.val.val.1,h⟩
    else Sum.inr ⟨x.val.val.2, (gap_covers hgap x.val).resolve_left h⟩
  have hf : Function.Injective f := by
    intro x y he
    dsimp only [f] at he
    split at he <;> split at he
    · injection he with he'
      apply Subtype.ext
      exact hS.1 x.val x.property y.val y.property (congrArg Fin.val he')
    · contradiction
    · contradiction
    · injection he with he'
      apply Subtype.ext
      exact hS.2 x.val x.property y.val y.property (congrArg Fin.val he')
  simpa using Fintype.card_le_of_injective f hf
theorem stable_bound {D : YoungDiagram} {S : Finset D.cells} (hS : Stable S) :
    S.card ≤ mainK D := by
  obtain ⟨i,j,hi,hg⟩ := gap_at D
  rw [←hi]
  exact gap_stable_bound hg hS
noncomputable def mainCell (D : YoungDiagram) (i : Fin (mainK D)) : D.cells :=
  ⟨(i.val,mainK D-1-i.val),below_main D (by have := i.isLt; omega)⟩
theorem mainCell_inj (D : YoungDiagram) : Function.Injective (mainCell D) := by
  intro i j h
  exact Fin.ext (congrArg (fun x : D.cells => x.val.1) h)
theorem main_stable (D : YoungDiagram) :
    ∃ S : Finset D.cells, Stable S ∧ S.card = mainK D := by
  classical
  let S := Finset.univ.image (mainCell D)
  refine ⟨S, ?_, ?_⟩
  · constructor <;> intro x hx y hy he
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact congrArg (mainCell D) (Fin.ext he)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      have h : mainK D-1-i.val=mainK D-1-j.val := he
      have hi := i.isLt
      have hj := j.isLt
      exact congrArg (mainCell D) (Fin.ext (by omega))
  · simp [S, Finset.card_image_of_injective _ (mainCell_inj D)]

def FamilyGood {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) : Prop :=
  (∀ i, Stable (F i)) ∧ ∀ i j, i ≠ j → Disjoint (F i) (F j)
def familySize {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) : ℕ :=
  ∑ i, (F i).card
noncomputable def candidates (D : YoungDiagram) (n : ℕ) :
    Finset (Fin n → Finset D.cells) :=
  Finset.univ.filter FamilyGood
noncomputable def alpha (D : YoungDiagram) (n : ℕ) : ℕ :=
  (candidates D n).sup familySize
theorem empty_good (D : YoungDiagram) (n : ℕ) :
    FamilyGood (fun _ : Fin n => (∅ : Finset D.cells)) := by
  constructor
  · intro i
    simp [Stable]
  · intros; simp
theorem exists_alpha (D : YoungDiagram) (n : ℕ) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = alpha D n := by
  classical
  have hn : (candidates D n).Nonempty :=
    ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty_good D n⟩⟩
  obtain ⟨F,hF,he⟩ := Finset.exists_mem_eq_sup (candidates D n) hn familySize
  exact ⟨F,(Finset.mem_filter.mp hF).2,he.symm⟩
theorem size_le_alpha {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) : familySize F ≤ alpha D n := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF⟩
theorem family_card_union {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells)
    (hF : FamilyGood F) (s : Finset (Fin n)) :
    (s.biUnion F).card = ∑ i ∈ s, (F i).card := by
  classical
  apply Finset.card_biUnion
  intro i hi j hj hne
  exact hF.2 i j hne
def Proper {D : YoungDiagram} (c : D.cells → ℕ) : Prop :=
  ∀ x y, x ≠ y → (x.val.1=y.val.1 ∨ x.val.2=y.val.2) → c x ≠ c y
noncomputable def colorFamily {D : YoungDiagram} (n : ℕ) (c : D.cells → ℕ) :
    Fin n → Finset D.cells :=
  fun i => Finset.univ.filter fun x => c x = i.val
theorem color_good {D : YoungDiagram} {c : D.cells → ℕ} (hp : Proper c) (n : ℕ) :
    FamilyGood (colorFamily n c) := by
  classical
  constructor
  · intro i
    constructor <;> intro x hx y hy he
    · have hcx := (Finset.mem_filter.mp hx).2
      have hcy := (Finset.mem_filter.mp hy).2
      by_contra hn
      exact hp x y hn (Or.inl he) (hcx.trans hcy.symm)
    · have hcx := (Finset.mem_filter.mp hx).2
      have hcy := (Finset.mem_filter.mp hy).2
      by_contra hn
      exact hp x y hn (Or.inr he) (hcx.trans hcy.symm)
  · intro i j hne
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hne (Fin.ext ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2))
noncomputable def pCount {D : YoungDiagram} (c : D.cells → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x => c x < n).card
theorem colorFamily_size {D : YoungDiagram} {c : D.cells → ℕ} (hp : Proper c) (n : ℕ) :
    familySize (colorFamily n c) = pCount c n := by
  classical
  have hEq : Finset.univ.biUnion (colorFamily n c) = Finset.univ.filter (fun x => c x < n) := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_filter,colorFamily]
    constructor
    · rintro ⟨i,hi⟩
      exact hi ▸ i.isLt
    · intro hx
      exact ⟨⟨c x,hx⟩,rfl⟩
  unfold pCount
  rw [← hEq, family_card_union _ (color_good hp n)]
  rfl
theorem color_count_le {D : YoungDiagram} {c : D.cells → ℕ} (hp : Proper c) (n : ℕ) :
    pCount c n ≤ alpha D n := by
  rw [← colorFamily_size hp n]
  exact size_le_alpha (color_good hp n)

theorem family_unique {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) {x : D.cells} {i j : Fin n}
    (hi : x ∈ F i) (hj : x ∈ F j) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (hF.2 i j hn) hi hj
noncomputable def complete {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells)
    (x : D.cells) : ℕ :=
  if h : ∃ i, x ∈ F i then (Classical.choose h).val
  else n+(Fintype.equivFin D.cells x).val
theorem complete_iff {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (x : D.cells) (i : Fin n) : complete F x = i.val ↔ x ∈ F i := by
  classical
  by_cases h : ∃ j, x ∈ F j
  · rw [complete,dif_pos h]
    constructor
    · intro he
      have hh : Classical.choose h = i := Fin.ext he
      simpa only [hh] using Classical.choose_spec h
    · intro hi
      exact congrArg Fin.val (family_unique hF (Classical.choose_spec h) hi)
  · rw [complete,dif_neg h]
    constructor
    · intro he
      have hi := i.isLt
      omega
    · intro hi
      exact (h ⟨i,hi⟩).elim
theorem complete_proper {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) : Proper (complete F) := by
  classical
  intro x y hne hxy he
  by_cases hx : ∃ i, x ∈ F i
  · obtain ⟨i,hi⟩ := hx
    have hc := (complete_iff hF x i).2 hi
    have hj := (complete_iff hF y i).1 (he.symm.trans hc)
    rcases hxy with hr | hs
    · exact hne ((hF.1 i).1 x hi y hj hr)
    · exact hne ((hF.1 i).2 x hi y hj hs)
  · by_cases hy : ∃ i, y∈F i
    · obtain ⟨i,hi⟩ := hy
      have hc := (complete_iff hF y i).2 hi
      exact hx ⟨i,(complete_iff hF x i).1 (he.trans hc)⟩
    · rw [complete,dif_neg hx,complete,dif_neg hy] at he
      exact hne ((Fintype.equivFin D.cells).injective (Fin.ext (by omega)))
theorem complete_prefix {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) {k : ℕ} (hk : k ≤ n) :
    pCount (complete F) k = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (F i).card := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => i.val < k)
  have he : Finset.univ.filter (fun x => complete F x < k) = s.biUnion F := by
    ext x
    simp only [s,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · intro hx
      let i : Fin n := ⟨complete F x,hx.trans_le hk⟩
      exact ⟨i,hx,(complete_iff hF x i).1 rfl⟩
    · rintro ⟨i,hi,hx⟩
      rwa [(complete_iff hF x i).2 hx]
  unfold pCount
  rw [he,family_card_union F hF]
theorem exists_color_alpha (D : YoungDiagram) (n : ℕ) :
    ∃ c : D.cells → ℕ, Proper c ∧ pCount c n = alpha D n := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  exact ⟨complete F,complete_proper hF,by
    rw [complete_prefix hF (le_refl n)]
    simpa [familySize] using hsize⟩

noncomputable def forbiddenRow {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (r : ℕ) :
    Finset ℕ :=
  Finset.univ.biUnion (fun i => ((F i).filter (fun x => x.val.1=r)).image (fun x => x.val.2))
theorem card_forbiddenRow {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (r : ℕ) : (forbiddenRow F r).card ≤ n := by
  classical
  unfold forbiddenRow
  calc
    _ ≤ ∑ i : Fin n, (((F i).filter (fun x => x.val.1=r)).image (fun x => x.val.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.card_image_le.trans
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact (hF.1 i).1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    _ = n := by simp
theorem mem_forbiddenRow {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    {x : D.cells} {i : Fin n} (hx : x ∈ F i) :
    x.val.2 ∈ forbiddenRow F x.val.1 := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ?_⟩
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
set_option maxHeartbeats 400000 in
theorem greedy_aux {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (p : ℕ) (hp : p ≤ mainK D-n) :
    ∃ T : Finset D.cells, Stable T ∧ T.card = p ∧
      (∀ i, Disjoint T (F i)) ∧ ∀ x ∈ T, mainK D-n-p ≤ x.val.1 := by
  classical
  induction p with
  | zero =>
    exact ⟨∅,by simp [Stable],by simp,by simp,by simp⟩
  | succ p ih =>
    obtain ⟨T,hT,hcard,hdis,hrows⟩ := ih (by omega)
    let r := mainK D-n-(p+1)
    let ban := forbiddenRow F r ∪ T.image (fun x => x.val.2)
    have hcardT : (T.image (fun x : D.cells => x.val.2)).card ≤ p := by
      exact Finset.card_image_le.trans (le_of_eq hcard)
    have hban : ban.card ≤ n+p := by
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_forbiddenRow hF r) hcardT)
    have hlt : n+p < mainK D-r := by
      dsimp [r]
      omega
    have hex : ∃ c ∈ Finset.range (mainK D-r), c ∉ ban := by
      by_contra! h
      have hh : Finset.range (mainK D-r)  ⊆  ban := h
      have hc := Finset.card_le_card hh
      simp only [Finset.card_range] at hc
      omega
    obtain ⟨c,hc,hnb⟩ := hex
    have hcd : c < mainK D-r := Finset.mem_range.mp hc
    let x : D.cells := ⟨(r,c),below_main D (by omega)⟩
    have hxF (i : Fin n) : x ∉ F i := by
      intro hx
      have hm : x.val.2 ∈ forbiddenRow F x.val.1 :=
        mem_forbiddenRow (F := F) (x := x) (i := i) hx
      change c ∈ forbiddenRow F r at hm
      apply hnb
      exact Finset.mem_union.mpr (Or.inl hm)
    have hxT : x ∉ T := by
      intro hx
      have h := hrows x hx
      change mainK D-n-p ≤ r at h
      dsimp [r] at h
      omega
    refine ⟨insert x T, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro u hu v hv he
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
        · rfl
        · have hh := hrows v hv
          change r = v.val.1 at he
          dsimp [r] at he
          omega
        · have hh := hrows u hu
          change u.val.1 = r at he
          dsimp [r] at he
          omega
        · exact hT.1 u hu v hv he
      · intro u hu v hv he
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
        · rfl
        · exfalso
          have he' : v.val.2 = c := he.symm
          apply hnb
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hv,he'⟩))
        · exfalso
          have he' : u.val.2 = c := he
          apply hnb
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨u,hu,he'⟩))
        · exact hT.2 u hu v hv he
    · rw [Finset.card_insert_of_notMem hxT,hcard]
    · intro i
      rw [Finset.disjoint_left]
      intro u hu huf
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hxF i huf
      · exact Finset.disjoint_left.mp (hdis i) hu huf
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · change mainK D-n-(p+1) ≤ r
        exact le_rfl
      · have hh := hrows u hu
        omega
theorem greedy_extend {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) :
    ∃ T : Finset D.cells, Stable T ∧ T.card = mainK D-n ∧ ∀ i, Disjoint T (F i) := by
  obtain ⟨T,ht,hc,hd,_⟩ := greedy_aux hF (mainK D-n) (le_refl _)
  exact ⟨T,ht,hc,hd⟩

def appendFamily {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (T : Finset D.cells) :
    Fin (n+1) → Finset D.cells := Fin.lastCases T F
theorem append_good {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} {T : Finset D.cells}
    (hF : FamilyGood F) (hT : Stable T) (hdis : ∀ i, Disjoint T (F i)) :
    FamilyGood (appendFamily F T) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [appendFamily] using hT
    · simpa [appendFamily] using hF.1 j
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h
        exact (h rfl).elim
      · intro _
        simpa [appendFamily] using hdis j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simpa [appendFamily] using (hdis i).symm
      · intro h
        have hn : i ≠ j := fun e => h (congrArg Fin.castSucc e)
        simpa [appendFamily] using hF.2 i j hn
theorem append_size {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (T : Finset D.cells) :
    familySize (appendFamily F T) = familySize F+T.card := by
  unfold familySize appendFamily
  rw [Fin.sum_univ_castSucc]
  simp
theorem alpha_greedy (D : YoungDiagram) (n : ℕ) :
    alpha D n+(mainK D-n) ≤ alpha D (n+1) := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  obtain ⟨T,hT,hcard,hdis⟩ := greedy_extend hF
  have H := size_le_alpha (append_good hF hT hdis)
  rw [append_size,hsize,hcard] at H
  exact H
theorem alpha_zero (D : YoungDiagram) : alpha D 0 = 0 := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D 0
  rw [←hsize]
  simp [familySize]
theorem alpha_one (D : YoungDiagram) : alpha D 1 = mainK D := by
  apply le_antisymm
  · obtain ⟨F,hF,hsize⟩ := exists_alpha D 1
    rw [←hsize]
    simpa [familySize] using stable_bound (hF.1 0)
  · simpa [alpha_zero] using alpha_greedy D 0
theorem alpha_upper (D : YoungDiagram) (n : ℕ) : alpha D n ≤ n*mainK D := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  rw [←hsize]
  unfold familySize
  calc
    _ ≤ ∑ _ : Fin n, mainK D := by
      exact Finset.sum_le_sum (fun i _ => stable_bound (hF.1 i))
    _ = _ := by simp
end FerrersFirst4
namespace FerrersRegular
open Finset
theorem regular_matching {m n : ℕ} (w : Fin m → Fin m → ℕ) (hn : 0 < n)
    (hr : ∀ i, ∑ j, w i j = n) (hc : ∀ j, ∑ i, w i j = n) :
    ∃ g : Fin m → Fin m, Function.Bijective g ∧ ∀ i, 0 < w i (g i) := by
  classical
  let R (i j : Fin m) := 0 < w i j
  letI : DecidableRel R := fun i j => Classical.propDecidable (R i j)
  have hHall (s : Finset (Fin m)) :
      s.card ≤ (Finset.univ.filter fun j => ∃ i ∈ s,R i j).card := by
    let N := Finset.univ.filter fun j => ∃ i ∈ s,R i j
    have hrowS (i : Fin m) (hi : i ∈ s) : ∑ j ∈ N,w i j = n := by
      rw [←hr i]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hnj
      have hw : ¬ 0 < w i j := by
        intro h
        exact hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,hi,h⟩⟩)
      omega
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      s.card*n = ∑ _∈s,n := by simp
      _ = ∑ i ∈ s,∑ j ∈ N,w i j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hrowS i hi).symm
      _ = ∑ j ∈ N,∑ i ∈ s,w i j := Finset.sum_comm
      _ ≤ ∑ j ∈ N,n := by
        apply Finset.sum_le_sum
        intro j hj
        rw [←hc j]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = N.card*n := by simp
  have hH := (Fintype.all_card_le_filter_rel_iff_exists_injective R)
  obtain ⟨g,hg,hR⟩ := hH.mp (by
    intro A
    convert hHall A using 1
    congr 1
    ext b
    simp)
  exact ⟨g,⟨hg,Finite.surjective_of_injective hg⟩,hR⟩
theorem regular_slots {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j, w i j = n) (hc : ∀ j, ∑ i, w i j = n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ t, Function.Bijective (f t)) ∧
      ∀ i j, (Finset.univ.filter fun t => f t i = j).card = w i j := by
  classical
  induction n generalizing w with
  | zero =>
    refine ⟨fun t => t.elim0,fun t => t.elim0,?_⟩
    intro i j
    have h := Finset.single_le_sum (f := w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hr i] at h
    simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    obtain ⟨g,hg,hw⟩ := regular_matching w (Nat.succ_pos n) hr hc
    let v (i j : Fin m) := w i j - if g i = j then 1 else 0
    have he (i j : Fin m) : v i j + (if g i = j then 1 else 0) = w i j := by
      dsimp [v]
      split
      · have := hw i
        rename_i h
        rw [h] at this
        omega
      · simp
    have hrV (i : Fin m) : ∑ j,v i j = n := by
      have hsum : ∑ j, (v i j + (if g i = j then 1 else 0)) = n+1 := by
        simpa [he] using hr i
      rw [Finset.sum_add_distrib] at hsum
      have hOne : ∑ j : Fin m, (if g i = j then (1:ℕ) else 0)=1 := by
        simp [eq_comm]
      rw [hOne] at hsum
      omega
    have hcV (j : Fin m) : ∑ i,v i j = n := by
      have hsum : ∑ i,(v i j + (if g i = j then 1 else 0))=n+1 := by
        simpa [he] using hc j
      rw [Finset.sum_add_distrib] at hsum
      obtain ⟨i0,hi0⟩ := hg.2 j
      have hOne : ∑ i : Fin m, (if g i = j then (1:ℕ) else 0)=1 := by
        rw [←hi0]
        simp [hg.1.eq_iff]
      rw [hOne] at hsum
      omega
    obtain ⟨f,hf,hfreq⟩ := ih v hrV hcV
    let F : Fin (n+1) → Fin m → Fin m := Fin.cases g f
    refine ⟨F,?_,?_⟩
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · simpa [F] using hg
      · simpa [F] using hf t
    · intro i j
      have hsum : (∑ t : Fin (n+1), (if F t i = j then 1 else 0 : ℕ)) =
          (Finset.univ.filter fun t => F t i = j).card := by simp
      rw [←hsum,Fin.sum_univ_succ]
      have hzero : (if F 0 i = j then (1:ℕ) else 0) = (if g i=j then 1 else 0) := by rfl
      have hnext (t : Fin n) : (if F t.succ i=j then (1:ℕ) else 0) =
          (if f t i = j then 1 else 0) := by rfl
      rw [hzero]
      simp_rw [hnext]
      have hsum2 : (∑ t : Fin n, (if f t i = j then 1 else 0 : ℕ)) = v i j := by
        simpa using hfreq i j
      rw [hsum2, Nat.add_comm]
      exact he i j

theorem transport_pad {m : ℕ} (a b : Fin m → ℕ)
    (h : ∑ i, a i = ∑ j, b j) :
    ∃ p : Fin m → Fin m → ℕ, (∀ i, ∑ j,p i j = a i) ∧ (∀ j, ∑ i,p i j = b j) := by
  classical
  let A := Σ i : Fin m, Fin (a i)
  let B := Σ j : Fin m, Fin (b j)
  have he : Fintype.card A = Fintype.card B := by
    simpa [A,B,Fintype.card_sigma] using h
  let e : A ≃ B := Fintype.equivOfCardEq he
  let p (i j : Fin m) : ℕ := ∑ t : Fin (a i), if (e ⟨i,t⟩).1 = j then 1 else 0
  refine ⟨p,?_,?_⟩
  · intro i
    unfold p
    rw [Finset.sum_comm]
    simp
  · intro j
    unfold p
    calc
      _ = ∑ t : A, (if (e t).1=j then (1:ℕ) else 0) := by
        rw [Fintype.sum_sigma]
      _ = ∑ t : B, (if t.1 = j then (1:ℕ) else 0) := by
        apply Fintype.sum_equiv e
        intro x
        rfl
      _ = b j := by
        rw [Fintype.sum_sigma]
        calc
          _ = ∑ x : Fin m, (if x = j then b x else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxj : x = j <;> simp [hxj]
          _ = b j := by simp
theorem pad_to_regular {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j,w i j ≤ n) (hc : ∀ j, ∑ i,w i j ≤ n) :
    ∃ W : Fin m → Fin m → ℕ, (∀ i j, w i j ≤ W i j) ∧
      (∀ i, ∑ j,W i j = n) ∧ ∀ j, ∑ i,W i j = n := by
  classical
  let a i := n - ∑ j,w i j
  let b j := n - ∑ i,w i j
  have ha (i : Fin m) : a i + ∑ j,w i j = n := Nat.sub_add_cancel (hr i)
  have hb (j : Fin m) : b j + ∑ i,w i j = n := Nat.sub_add_cancel (hc j)
  have hEq : ∑ i, a i = ∑ j, b j := by
    have H1 : (∑ i, a i) + ∑ i,∑ j,w i j = m*n := by
      rw [←Finset.sum_add_distrib]
      simp [ha]
    have H2 : (∑ j, b j) + ∑ j,∑ i,w i j = m*n := by
      rw [←Finset.sum_add_distrib]
      simp [hb]
    rw [Finset.sum_comm] at H1
    omega
  obtain ⟨p,hp,hpc⟩ := transport_pad a b hEq
  refine ⟨fun i j => w i j+p i j,fun _ _ => Nat.le_add_right _ _,?_,?_⟩
  · intro i
    rw [Finset.sum_add_distrib,hp,Nat.add_comm]
    exact ha i
  · intro j
    rw [Finset.sum_add_distrib,hpc,Nat.add_comm]
    exact hb j
theorem subregular_slots {m n : ℕ} (w : Fin m → Fin m → ℕ)
    (hr : ∀ i, ∑ j,w i j ≤ n) (hc : ∀ j, ∑ i,w i j ≤ n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ t, Function.Bijective (f t)) ∧
      ∀ i j, w i j ≤ (Finset.univ.filter fun t => f t i = j).card := by
  obtain ⟨W,hw,hrW,hcW⟩ := pad_to_regular w hr hc
  obtain ⟨f,hf,hfreq⟩ := regular_slots W hrW hcW
  exact ⟨f,hf,fun i j => (hfreq i j).symm ▸ hw i j⟩
end FerrersRegular
namespace FerrersFirst4
open Classical
noncomputable def axisN (D : YoungDiagram) := max (D.colLen 0) (D.rowLen 0)
def rowIndex {D : YoungDiagram} (x : D.cells) : Fin (axisN D) :=
  ⟨x.val.1,(YoungDiagram.mem_iff_lt_colLen.mp x.property).trans_le
    ((D.colLen_anti 0 x.val.2 (Nat.zero_le _)).trans (le_max_left _ _))⟩
def colIndex {D : YoungDiagram} (x : D.cells) : Fin (axisN D) :=
  ⟨x.val.2,(YoungDiagram.mem_iff_lt_rowLen.mp x.property).trans_le
    ((D.rowLen_anti 0 x.val.1 (Nat.zero_le _)).trans (le_max_right _ _))⟩
theorem coords_inj {D : YoungDiagram} {x y : D.cells} (hr : rowIndex x=rowIndex y)
    (hc : colIndex x=colIndex y) : x = y := by
  apply Subtype.ext
  exact Prod.ext (congrArg Fin.val hr) (congrArg Fin.val hc)
def DegreeCap {D : YoungDiagram} (S : Finset D.cells) (n : ℕ) : Prop :=
  (∀ i : Fin (axisN D), (S.filter fun x=>rowIndex x = i).card ≤ n) ∧
  ∀ j : Fin (axisN D), (S.filter fun x=>colIndex x = j).card ≤ n
theorem family_of_degreeCap_sub {D : YoungDiagram} {S : Finset D.cells} {n : ℕ}
    (hS : DegreeCap S n) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = S.card ∧ ∀ i,F i ⊆ S := by
  classical
  let w (i j : Fin (axisN D)) :=
    (S.filter fun x => rowIndex x = i ∧ colIndex x = j).card
  have hr (i : Fin (axisN D)) : ∑ j,w i j ≤ n := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f := fun x : D.cells => colIndex x) (s := S.filter fun x=>rowIndex x = i)
      (t := Finset.univ) (by simp)
    have H' : (S.filter fun x=>rowIndex x = i).card = ∑ j,w i j := by
      simpa [w,Finset.filter_filter,and_comm] using H
    exact H'.symm ▸ hS.1 i
  have hc (j : Fin (axisN D)) : ∑ i,w i j ≤ n := by
    have H := Finset.card_eq_sum_card_fiberwise
      (f := fun x : D.cells => rowIndex x) (s := S.filter fun x=>colIndex x = j)
      (t := Finset.univ) (by simp)
    have H' : (S.filter fun x=>colIndex x = j).card = ∑ i,w i j := by
      simpa [w,Finset.filter_filter,and_comm] using H
    exact H'.symm ▸ hS.2 j
  obtain ⟨f,hf,hw⟩ := FerrersRegular.subregular_slots w hr hc
  have havail (x : S) : ∃ t : Fin n, f t (rowIndex x.val) = colIndex x.val := by
    have hx : x.val ∈ S.filter (fun y=>rowIndex y=rowIndex x.val ∧ colIndex y=colIndex x.val) :=
      Finset.mem_filter.mpr ⟨x.property,rfl,rfl⟩
    have hpos : 0 < w (rowIndex x.val) (colIndex x.val) :=
      Finset.card_pos.mpr ⟨_,hx⟩
    have hh := hpos.trans_le (hw (rowIndex x.val) (colIndex x.val))
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hh
    exact ⟨t,(Finset.mem_filter.mp ht).2⟩
  choose t ht using havail
  let F (i : Fin n) : Finset D.cells := S.filter fun x=>∃ h : x ∈ S, t ⟨x,h⟩ = i
  have hm (i : Fin n) {x : D.cells} (hx : x ∈ F i) :
      f i (rowIndex x)=colIndex x := by
    obtain ⟨h,hh⟩ := (Finset.mem_filter.mp hx).2
    exact hh ▸ ht ⟨x,h⟩
  have hF : FamilyGood F := by
    constructor
    · intro i
      constructor
      · intro x hx y hy he
        have hr : rowIndex x = rowIndex y := Fin.ext he
        apply coords_inj hr
        rw [←hm i hx,←hm i hy,hr]
      · intro x hx y hy he
        have hc : colIndex x = colIndex y := Fin.ext he
        apply coords_inj _ hc
        exact (hf i).1 ((hm i hx).trans (hc.trans (hm i hy).symm))
    · intro i j hne
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨h,hh⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨h',hh'⟩ := (Finset.mem_filter.mp hy).2
      exact hne (hh.symm.trans hh')
  refine ⟨F,hF,?_,?_⟩
  · have hU : Finset.univ.biUnion F = S := by
      ext x
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,F,Finset.mem_filter]
      constructor
      · rintro ⟨i,hx,_⟩
        exact hx
      · intro hx
        exact ⟨t ⟨x,hx⟩,hx,⟨hx,rfl⟩⟩
    unfold familySize
    rw [←family_card_union F hF Finset.univ,hU]
  · intro i
    exact Finset.filter_subset _ _
theorem family_of_degreeCap {D : YoungDiagram} {S : Finset D.cells} {n : ℕ}
    (hS : DegreeCap S n) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = S.card := by
  obtain ⟨F,hF,hs,_⟩ := family_of_degreeCap_sub hS
  exact ⟨F,hF,hs⟩
theorem degreeCap_le_alpha {D : YoungDiagram} {S : Finset D.cells} {n : ℕ} (hS : DegreeCap S n) :
    S.card ≤ alpha D n := by
  obtain ⟨F,hF,he⟩ := family_of_degreeCap hS
  rw [←he]
  exact size_le_alpha hF
end FerrersFirst4

namespace FerrersFirst4
open Classical
noncomputable def cutVal (D : YoungDiagram) (n : ℕ) (R C : Finset (Fin (axisN D))) : ℕ :=
  n*(R.card+C.card)+(Finset.univ.filter fun x : D.cells => rowIndex x ∉ R ∧ colIndex x ∉ C).card
abbrev LeftSlot (D : YoungDiagram) (n : ℕ) := (Fin (axisN D) × Fin n) ⊕ D.cells
abbrev RightSlot (D : YoungDiagram) (n d : ℕ) := ((Fin (axisN D) × Fin n) ⊕ D.cells) ⊕ Fin d
def gadgetRel {D : YoungDiagram} {n d : ℕ} : LeftSlot D n → RightSlot D n d → Prop
  | _, .inr _ => True
  | .inl r, .inl (.inr x) => r.1 = rowIndex x
  | .inr x, .inl (.inl c) => colIndex x = c.1
  | .inr x, .inl (.inr y) => x = y
  | .inl _, .inl (.inl _) => False
theorem gadget_arith {m n b r c l k e : ℕ}
    (hr : r ≤ m) (hb : b ≤ m*n) (hl : l ≤ r*n)
    (hcut : b ≤ n*(m-r+c)+e) :
    l+k ≤ c*n+e+k+(m*n-b) := by
  have hh : n*(m-r+c)+r*n=m*n+c*n := by
    rw [Nat.mul_add,Nat.mul_sub_left_distrib]
    have hm := Nat.mul_le_mul_left n hr
    rw [Nat.mul_comm m n,Nat.mul_comm c n,Nat.mul_comm r n]
    omega
  omega

theorem gadget_b_le (D : YoungDiagram) (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (axisN D)), b ≤ cutVal D n R C) :
    b ≤ axisN D*n := by
  classical
  have hh := hcut Finset.univ ∅
  simpa [cutVal,Nat.mul_comm] using hh
theorem gadget_hall (D : YoungDiagram) (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (axisN D)), b ≤ cutVal D n R C)
    (s : Finset (LeftSlot D n)) :
    s.card ≤ (Finset.univ.filter fun y : RightSlot D n (axisN D*n-b) =>
      ∃ x ∈ s,gadgetRel x y).card := by
  classical
  let m := axisN D
  let d := m*n-b
  let N := Finset.univ.filter fun y : RightSlot D n d => ∃ x ∈ s,gadgetRel x y
  change s.card ≤ N.card
  by_cases hs : s.Nonempty
  · obtain ⟨x0,hx0⟩ := hs
    let rs := s.toLeft.image Prod.fst
    let es := s.toRight
    let cs := es.image colIndex
    let Rcells := Finset.univ.filter fun e : D.cells => rowIndex e ∈ rs
    let U := Rcells ∪ es
    let W := cs.product (Finset.univ : Finset (Fin n))
    let ec : D.cells ↪ RightSlot D n d :=
      ⟨fun x=>Sum.inl (Sum.inr x),by intro x y h; injection h with h'; injection h'⟩
    let ew : (Fin m × Fin n) ↪ RightSlot D n d :=
      ⟨fun x=>Sum.inl (Sum.inl x),by intro x y h; injection h with h'; injection h'⟩
    let ed : Fin d ↪ RightSlot D n d :=
      ⟨fun x=>Sum.inr x,by intro x y h; injection h⟩
    let NC := U.map ec
    let NW := W.map ew
    let ND := (Finset.univ : Finset (Fin d)).map ed
    have hcN : NC ⊆ N := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      rcases Finset.mem_union.mp he with he | he
      · have hr := (Finset.mem_filter.mp he).2
        obtain ⟨p,hp,hrow⟩ := Finset.mem_image.mp hr
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,⟨Sum.inl p,Finset.mem_toLeft.mp hp,hrow⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,rfl⟩⟩
    have hwN : NW ⊆ N := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hy
      have hh := (Finset.mem_product.mp hp).1
      obtain ⟨e,he,hcol⟩ := Finset.mem_image.mp hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,hcol⟩⟩
    have hdN : ND ⊆ N := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x0,hx0,trivial⟩⟩
    have hcw : Disjoint NC NW := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy'
      change (Sum.inl (Sum.inl p) : RightSlot D n d) = Sum.inl (Sum.inr e) at hEq
      have hh : (Sum.inl p : (Fin m × Fin n) ⊕ D.cells) = Sum.inr e := Sum.inl.inj hEq
      exact Sum.inl_ne_inr hh
    have hcd : Disjoint (NC ∪ NW) ND := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy'
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨e,he,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inr e) = Sum.inr i at hEq
        contradiction
      · obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inl p) = Sum.inr i at hEq
        contradiction
    have hN : U.card+cs.card*n+d ≤ N.card := by
      have hsub : (NC ∪ NW) ∪ ND ⊆ N := Finset.union_subset (Finset.union_subset hcN hwN) hdN
      have H := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hcd,Finset.card_union_of_disjoint hcw] at H
      simpa [NC,NW,ND,W] using H
    have hL : s.toLeft.card≤rs.card*n := by
      have hsub : s.toLeft ⊆ rs.product (Finset.univ : Finset (Fin n)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,Finset.mem_univ _⟩
      simpa using Finset.card_le_card hsub
    let rem := Finset.univ.filter fun x : D.cells => rowIndex x ∉ rsᶜ ∧ colIndex x ∉ cs
    have hrem : rem ⊆ Rcells\es := by
      intro e he
      have h := (Finset.mem_filter.mp he).2
      have hr : rowIndex e ∈ rs := by simpa using h.1
      have hc : e ∉ es := by
        intro hh
        exact h.2 (Finset.mem_image.mpr ⟨e,hh,rfl⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,hc⟩
    have hu : rem.card+es.card ≤ U.card := by
      rw [←Finset.card_sdiff_add_card Rcells es]
      exact Nat.add_le_add_right (Finset.card_le_card hrem) _
    have hcut' : b ≤ n*(m-rs.card+cs.card)+rem.card := by
      have hh := hcut rsᶜ cs
      unfold cutVal at hh
      rw [Finset.card_compl] at hh
      simpa [rem,m] using hh
    have hr : rs.card ≤ m := by
      simpa [m] using Finset.card_le_univ rs
    have hb : b ≤ m*n := gadget_b_le D n b hcut
    have hA := gadget_arith (k := es.card) hr hb hL hcut'
    rw [←Finset.card_toLeft_add_card_toRight]
    change s.toLeft.card+es.card ≤ N.card
    exact hA.trans (by omega)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

theorem gadget_extract (D : YoungDiagram) (n b : ℕ) (hb : b ≤ axisN D*n)
    (g : LeftSlot D n → RightSlot D n (axisN D*n-b))
    (hg : Function.Injective g) (hs : ∀ a, gadgetRel a (g a)) :
    ∃ S : Finset D.cells, DegreeCap S n ∧ b ≤ S.card := by
  classical
  let m := axisN D
  let d := m*n-b
  let inc (x : D.cells) : Prop :=
    ∃ p : Fin m × Fin n, g (.inl p) = .inl (.inr x)
  let out (x : D.cells) : Prop :=
    ∃ p : Fin m × Fin n, g (.inr x) = .inl (.inl p)
  let S := Finset.univ.filter fun x => inc x ∧ out x
  have rowReal (p : Fin m × Fin n) (hd : ¬∃ i : Fin d,g (.inl p)=.inr i) :
      ∃ x : D.cells, g (.inl p)=.inl (.inr x) := by
    rcases h : g (Sum.inl p) with (q|x)|i
    · have hR := hs (.inl p)
      rw [h] at hR
      exact False.elim hR
    · exact ⟨x,rfl⟩
    · exact (hd ⟨i,h⟩).elim
  have cellSel (x : D.cells) (hi : inc x) (hd : ¬∃ i : Fin d,g (.inr x)=.inr i) :
      x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,?_⟩
    rcases h : g (Sum.inr x) with (q|y)|i
    · exact ⟨q,h⟩
    · have hR := hs (.inr x)
      rw [h] at hR
      change x = y at hR
      subst y
      obtain ⟨p,hp⟩ := hi
      have hh := hg (hp.trans h.symm)
      contradiction
    · exact (hd ⟨i,h⟩).elim
  let realEnc : (a : LeftSlot D n) → (¬∃ i : Fin d,g a=.inr i) → D.cells ⊕ S
    | .inl p,hd => .inl (Classical.choose (rowReal p hd))
    | .inr x,hd => if hi : inc x then .inr ⟨x,cellSel x hi hd⟩ else .inl x
  let enc (a : LeftSlot D n) : Fin d ⊕ (D.cells ⊕ S) :=
    if h : ∃ i : Fin d,g a=.inr i then .inl (Classical.choose h)
    else .inr (realEnc a h)
  have heI : Function.Injective enc := by
    intro a b he
    by_cases ha : ∃ i : Fin d,g a=.inr i
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · have hh : Classical.choose ha=Classical.choose hb' := by
          simpa [enc,ha,hb'] using he
        exact hg ((Classical.choose_spec ha).trans ((congrArg Sum.inr hh).trans (Classical.choose_spec hb').symm))
      · simp [enc,ha,hb'] at he
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · simp [enc,ha,hb'] at he
      · have hh : realEnc a ha=realEnc b hb' := by
          simpa [enc,ha,hb'] using he
        rcases a with p|x <;> rcases b with q|y
        · change Sum.inl (Classical.choose (rowReal p ha)) =
            Sum.inl (Classical.choose (rowReal q hb')) at hh
          have hq := Sum.inl.inj hh
          exact hg ((Classical.choose_spec (rowReal p ha)).trans
            ((congrArg (fun z : D.cells => Sum.inl (Sum.inr z)) hq).trans
              (Classical.choose_spec (rowReal q hb')).symm))
        · by_cases hi : inc y
          · simp [realEnc,hi] at hh
          · have hy : Classical.choose (rowReal p ha)=y := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨p,(Classical.choose_spec (rowReal p ha)).trans
              (congrArg (fun z : D.cells => Sum.inl (Sum.inr z)) hy)⟩
        · by_cases hi : inc x
          · simp [realEnc,hi] at hh
          · have hx : x=Classical.choose (rowReal q hb') := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨q,(Classical.choose_spec (rowReal q hb')).trans
              (congrArg (fun z : D.cells => Sum.inl (Sum.inr z)) hx.symm)⟩
        · by_cases hx : inc x <;> by_cases hy : inc y
          · have H : (⟨x,cellSel x hx ha⟩ : S) = ⟨y,cellSel y hy hb'⟩ := by
              simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr (congrArg Subtype.val H)
          · simp [realEnc,hx,hy] at hh
          · simp [realEnc,hx,hy] at hh
          · have H : x = y := by simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr H
  have hcard := Fintype.card_le_of_injective enc heI
  have hsize : b ≤ S.card := by
    simp [LeftSlot,Fintype.card_sum,Fintype.card_prod,m,d] at hcard
    omega
  have hDegree : DegreeCap S n := by
    constructor
    · intro i
      let A := S.filter (fun x => rowIndex x = i)
      have hinc (x : A) : inc x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).1
      choose p hp using hinc
      have hpRow (x : A) : (p x).1=i := by
        have hR := hs (.inl (p x))
        rw [hp x] at hR
        change (p x).1=rowIndex x.val at hR
        exact hR.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpRow x).trans (hpRow y).symm) he
        apply Subtype.ext
        have hEq := (hp x).symm.trans ((congrArg (fun z => g (.inl z)) hh).trans (hp y))
        injection hEq with hEq'
        injection hEq'
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
    · intro j
      let A := S.filter (fun x => colIndex x = j)
      have hout (x : A) : out x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).2
      choose p hp using hout
      have hpCol (x : A) : (p x).1=j := by
        have hR := hs (.inr x.val)
        rw [hp x] at hR
        change colIndex x.val=(p x).1 at hR
        exact hR.symm.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpCol x).trans (hpCol y).symm) he
        apply Subtype.ext
        have hEq := hg ((hp x).trans ((congrArg (fun z => Sum.inl (Sum.inl z)) hh).trans (hp y).symm))
        injection hEq
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
  exact ⟨S,hDegree,hsize⟩

theorem stable_row_subset_bound {D : YoungDiagram} {S : Finset D.cells}
    (hS : Stable S) (R : Finset (Fin (axisN D))) :
    (S.filter fun x => rowIndex x ∈ R).card ≤ R.card := by
  classical
  let T := S.filter fun x => rowIndex x ∈ R
  have he : (T.image rowIndex).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact hS.1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (congrArg Fin.val he)
  rw [←he]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp hx).2
theorem stable_col_subset_bound {D : YoungDiagram} {S : Finset D.cells}
    (hS : Stable S) (C : Finset (Fin (axisN D))) :
    (S.filter fun x => colIndex x ∈ C).card ≤ C.card := by
  classical
  let T := S.filter fun x => colIndex x ∈ C
  have he : (T.image colIndex).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact hS.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (congrArg Fin.val he)
  rw [←he]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp hx).2
theorem family_le_cut {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (R C : Finset (Fin (axisN D))) :
    familySize F ≤ cutVal D n R C := by
  classical
  let Z (i : Fin n) := (F i).filter fun x=>rowIndex x ∉ R ∧ colIndex x ∉ C
  let E := Finset.univ.filter fun x : D.cells => rowIndex x ∉ R ∧ colIndex x ∉ C
  have hi (i : Fin n) : (F i).card ≤ R.card+C.card+(Z i).card := by
    let A := (F i).filter fun x=>rowIndex x ∈ R
    let B := (F i).filter fun x=>colIndex x ∈ C
    have hs : F i ⊆ (A∪B)∪Z i := by
      intro x hx
      by_cases hr : rowIndex x ∈ R
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hr⟩))))
      · by_cases hc : colIndex x ∈ C
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hc⟩))))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hr,hc⟩))
    calc
      _ ≤ ((A∪B)∪Z i).card := Finset.card_le_card hs
      _ ≤ (A∪B).card+(Z i).card := Finset.card_union_le _ _
      _ ≤ A.card+B.card+(Z i).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add (stable_row_subset_bound (hF.1 i) R)
        (stable_col_subset_bound (hF.1 i) C)) _
  have hdis : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Z := by
    intro i hi j hj hne
    exact (hF.2 i j hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hz : ∑ i,(Z i).card ≤ E.card := by
    rw [←Finset.card_biUnion hdis]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx').2⟩
  unfold familySize cutVal
  calc
    _ ≤ ∑ i : Fin n, (R.card+C.card+(Z i).card) := Finset.sum_le_sum (fun i _ => hi i)
    _ = n*(R.card+C.card)+∑ i,(Z i).card := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ n*(R.card+C.card)+E.card := Nat.add_le_add_left hz _
theorem alpha_le_cut (D : YoungDiagram) (n : ℕ) (R C : Finset (Fin (axisN D))) :
    alpha D n ≤ cutVal D n R C := by
  obtain ⟨F,hF,hsize⟩ := exists_alpha D n
  rw [←hsize]
  exact family_le_cut hF R C

theorem alpha_ge_of_cut (D : YoungDiagram) (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (axisN D)), b ≤ cutVal D n R C) : b ≤ alpha D n := by
  classical
  let R : LeftSlot D n → RightSlot D n (axisN D*n-b) → Prop := gadgetRel
  letI : DecidableRel R := fun x y => Classical.propDecidable (R x y)
  have H (s : Finset (LeftSlot D n)) :
      s.card ≤ (Finset.univ.filter fun y=>∃ x ∈ s,R x y).card := by
    convert gadget_hall D n b hcut s using 1
  have HH := Fintype.all_card_le_filter_rel_iff_exists_injective R
  obtain ⟨g,hg,hR⟩ := HH.mp (by
    intro s
    convert H s using 1)
  obtain ⟨S,hS,hb⟩ := gadget_extract D n b (gadget_b_le D n b hcut) g hg hR
  exact hb.trans (degreeCap_le_alpha hS)
theorem alpha_concave (D : YoungDiagram) (n : ℕ) :
    alpha D n + alpha D (n+2) ≤ 2*alpha D (n+1) := by
  let b := (alpha D n + alpha D (n+2)+1)/2
  have hc (R C : Finset (Fin (axisN D))) : b ≤ cutVal D (n+1) R C := by
    have H1 := alpha_le_cut D n R C
    have H2 := alpha_le_cut D (n+2) R C
    have he : cutVal D n R C+cutVal D (n+2) R C = 2*cutVal D (n+1) R C := by
      unfold cutVal
      ring
    dsimp [b]
    omega
  have h := alpha_ge_of_cut D (n+1) b hc
  dsimp [b] at h
  omega
theorem exists_tight_cut (D : YoungDiagram) (n : ℕ) :
    ∃ R C : Finset (Fin (axisN D)), cutVal D n R C = alpha D n := by
  by_contra! h
  have hh (R C : Finset (Fin (axisN D))) : alpha D n+1 ≤ cutVal D n R C := by
    have H := alpha_le_cut D n R C
    have ne := h R C
    omega
  have := alpha_ge_of_cut D n (alpha D n+1) hh
  omega
end FerrersFirst4
namespace FerrersFirst4
open Classical
theorem reindex_good {D : YoungDiagram} {m n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (e : Fin m → Fin n) (he : Function.Injective e) :
    FamilyGood (F ∘ e) := by
  constructor
  · intro i
    exact hF.1 (e i)
  · intro i j hn
    exact hF.2 (e i) (e j) (he.ne hn)
theorem subset_sum_le_alpha {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : FamilyGood F) (s : Finset (Fin n)) :
    ∑ i ∈ s,(F i).card ≤ alpha D s.card := by
  classical
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let G (i : Fin s.card) := F (e i).val
  have hG : FamilyGood G := reindex_good hF (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  have heq : familySize G = ∑ i ∈ s,(F i).card := by
    unfold familySize G
    calc
      _ = ∑ i : s,(F i.val).card := by
        apply Fintype.sum_equiv e
        intro x
        rfl
      _ = _ := by
        change ∑ i ∈ s.attach, (F i.val).card = ∑ i ∈ s, (F i).card
        exact Finset.sum_attach s (fun i => (F i).card)
  rw [←heq]
  exact size_le_alpha hG
noncomputable def sortFamily {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    Fin n → Finset D.cells :=
  F ∘ Tuple.sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card)
theorem sort_good {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} (hF : FamilyGood F) :
    FamilyGood (sortFamily F) :=
  reindex_good hF _ (Tuple.sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card)).injective
theorem sort_size {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    familySize (sortFamily F) = familySize F := by
  unfold familySize sortFamily
  apply Fintype.sum_equiv (Tuple.sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card))
  intro x
  rfl
theorem sort_antitone {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    Antitone (fun i => (sortFamily F i).card) :=
  (Tuple.monotone_sort (α := OrderDual ℕ) (fun i => OrderDual.toDual (F i).card))
theorem sorted_optimum (D : YoungDiagram) (n : ℕ) :
    ∃ F : Fin n → Finset D.cells, FamilyGood F ∧ familySize F = alpha D n ∧ Antitone (fun i => (F i).card) := by
  obtain ⟨F,hF,hs⟩ := exists_alpha D n
  exact ⟨sortFamily F,sort_good hF,(sort_size F).trans hs,sort_antitone F⟩
end FerrersFirst4
namespace FerrersFirst4
theorem numeric2 {k a b A : ℕ} (h1:a≤k)(h2:b≤a)(h3:a+b = A)
    (h4:k+(k-1)≤A) : a = k := by omega
theorem numeric3 {k a b c A B : ℕ} (h1:a≤k)(h2:b≤a)(h3:c≤b)
    (hs:a+b+c = B)(hpair:a+b≤A)(hlo:k+(k-1)≤A)(hhi:A≤2*k)
    (hcon:k+B≤2*A)(hgreedy:B>A+(k-2)) : a = k ∧ a+b = A := by omega
theorem numeric4 {k a b c d A B C : ℕ} (h1:a≤k)(h2:b≤a)(h3:c≤b)(h4:d≤c)
    (hs:a+b+c+d=C)(hpair:a+b≤A)(htriple:a+b+c≤B)
    (hlo:k+(k-1)≤A)(hhi:A≤2*k)
    (hcon1:k+B≤2*A)(hcon2:A+C≤2*B)
    (hgreedy:C>B+(k-2)) : a = k ∧ a+b = A ∧ a+b+c = B := by omega
end FerrersFirst4
namespace FerrersFirst4
open Classical
noncomputable def prefixSize {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) (k : ℕ) :=
  ∑ i : Fin n, if i.val < k then (F i).card else 0
def BestFamily {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) : Prop :=
  FamilyGood F ∧ ∀ k ≤ n,prefixSize F k = alpha D k
theorem prefixSize_zero {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    prefixSize F 0 = 0 := by simp [prefixSize]
theorem prefixSize_full {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells) :
    prefixSize F n = familySize F := by
  simp [prefixSize,familySize,Fin.isLt]
theorem prefixSize_append {D : YoungDiagram} {n : ℕ} (F : Fin n → Finset D.cells)
    (T : Finset D.cells) {k : ℕ} (hk : k ≤ n) :
    prefixSize (appendFamily F T) k=prefixSize F k := by
  unfold prefixSize appendFamily
  rw [Fin.sum_univ_castSucc]
  simp [Nat.not_lt.mpr hk]
theorem bestSize {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells} (hF : BestFamily F) :
    familySize F = alpha D n := by
  rw [←prefixSize_full]
  exact hF.2 n (le_refl _)
theorem append_best_greedy {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) (he : alpha D (n+1)=alpha D n+(mainK D-n)) :
    ∃ G : Fin (n+1) → Finset D.cells, BestFamily G := by
  obtain ⟨T,hT,hcard,hdis⟩ := greedy_extend hF.1
  refine ⟨appendFamily F T,append_good hF.1 hT hdis,?_⟩
  intro k hk
  by_cases hk' : k ≤ n
  · rw [prefixSize_append _ _ hk']
    exact hF.2 k hk'
  · have hh : k=n+1 := by omega
    subst k
    rw [prefixSize_full,append_size,bestSize hF,hcard,he]
theorem best_two (D : YoungDiagram) : ∃ F : Fin 2 → Finset D.cells, BestFamily F := by
  obtain ⟨F,hF,hs,ha⟩ := sorted_optimum D 2
  have H0 := stable_bound (hF.1 0)
  have H1 := ha (show (0:Fin 2)≤1 by decide)
  have Hs : (F 0).card+(F 1).card=alpha D 2 := by
    simpa [familySize,Fin.sum_univ_two] using hs
  have Hlow := alpha_greedy D 1
  rw [alpha_one] at Hlow
  have H := numeric2 H0 H1 Hs Hlow
  refine ⟨F,hF,?_⟩
  intro k hk
  have cases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases cases with rfl|rfl|rfl
  · simp [prefixSize_zero,alpha_zero]
  · simpa [prefixSize,Fin.sum_univ_two,alpha_one] using H
  · exact (prefixSize_full F).trans hs
theorem best_three (D : YoungDiagram) : ∃ F : Fin 3 → Finset D.cells, BestFamily F := by
  by_cases he : alpha D 3=alpha D 2+(mainK D-2)
  · obtain ⟨F,hF⟩ := best_two D
    exact append_best_greedy hF he
  · obtain ⟨F,hF,hs,ha⟩ := sorted_optimum D 3
    have H0 := stable_bound (hF.1 0)
    have H1 := ha (show (0:Fin 3)≤1 by decide)
    have H2 := ha (show (1:Fin 3)≤2 by decide)
    have Hs : (F 0).card+(F 1).card+(F 2).card=alpha D 3 := by
      simpa [familySize,Fin.sum_univ_succ,Nat.add_assoc] using hs
    have Hpair : (F 0).card+(F 1).card≤alpha D 2 := by
      have hh := subset_sum_le_alpha hF ({0,1}:Finset (Fin 3))
      simpa using hh
    have Hlow := alpha_greedy D 1
    rw [alpha_one] at Hlow
    have Hhi := alpha_upper D 2
    have Hcon := alpha_concave D 1
    rw [alpha_one] at Hcon
    have Hg := alpha_greedy D 2
    norm_num at Hg
    have Hg' : alpha D 3>alpha D 2+(mainK D-2) := by omega
    obtain ⟨Hone,Htwo⟩ := numeric3 H0 H1 H2 Hs Hpair Hlow Hhi Hcon Hg'
    refine ⟨F,hF,?_⟩
    intro k hk
    have cases : k=0∨k=1∨k=2∨k=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · simp [prefixSize_zero,alpha_zero]
    · simpa [prefixSize,Fin.sum_univ_succ,alpha_one] using Hone
    · simpa [prefixSize,Fin.sum_univ_succ,Nat.add_assoc] using Htwo
    · exact (prefixSize_full F).trans hs
theorem best_four_easy (D : YoungDiagram) (he : alpha D 4=alpha D 3+(mainK D-3) ∨
    alpha D 4>alpha D 3+(mainK D-2)) :
    ∃ F : Fin 4 → Finset D.cells, BestFamily F := by
  rcases he with he|he
  · obtain ⟨F,hF⟩ := best_three D
    exact append_best_greedy hF he
  · obtain ⟨F,hF,hs,ha⟩ := sorted_optimum D 4
    have H0 := stable_bound (hF.1 0)
    have H1 := ha (show (0:Fin 4)≤1 by decide)
    have H2 := ha (show (1:Fin 4)≤2 by decide)
    have H3 := ha (show (2:Fin 4)≤3 by decide)
    have Hs : (F 0).card+(F 1).card+(F 2).card+(F 3).card=alpha D 4 := by
      simpa [familySize,Fin.sum_univ_succ,Nat.add_assoc] using hs
    have Hpair : (F 0).card+(F 1).card≤alpha D 2 := by
      have hh := subset_sum_le_alpha hF ({0,1}:Finset (Fin 4))
      simpa using hh
    have Htriple : (F 0).card+(F 1).card+(F 2).card≤alpha D 3 := by
      have hh := subset_sum_le_alpha hF ({0,1,2}:Finset (Fin 4))
      simpa [Nat.add_assoc] using hh
    have Hlow := alpha_greedy D 1
    rw [alpha_one] at Hlow
    have Hhi := alpha_upper D 2
    have Hcon1 := alpha_concave D 1
    rw [alpha_one] at Hcon1
    have Hcon2 := alpha_concave D 2
    obtain ⟨Hone,Htwo,Hthree⟩ := numeric4 H0 H1 H2 H3 Hs Hpair Htriple Hlow Hhi Hcon1 Hcon2 he
    refine ⟨F,hF,?_⟩
    intro k hk
    have cases : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · simp [prefixSize_zero,alpha_zero]
    · simpa [prefixSize,Fin.sum_univ_succ,alpha_one] using Hone
    · simpa [prefixSize,Fin.sum_univ_succ,Nat.add_assoc] using Htwo
    · simpa [prefixSize,Fin.sum_univ_succ,Nat.add_assoc] using Hthree
    · exact (prefixSize_full F).trans hs
theorem best_completes {D : YoungDiagram} {n : ℕ} {F : Fin n → Finset D.cells}
    (hF : BestFamily F) :
    ∃ c : D.cells → ℕ, Proper c ∧ ∀ other : D.cells→ℕ, Proper other →
      ∀ k ≤ n,pCount other k≤pCount c k := by
  refine ⟨complete F,complete_proper hF.1,?_⟩
  intro other ho k hk
  apply (color_count_le ho k).trans
  rw [complete_prefix hF.1 hk]
  rw [Finset.sum_filter]
  exact le_of_eq (hF.2 k hk).symm
end FerrersFirst4
namespace FerrersFirst4
open Classical
noncomputable def diagSet (D : YoungDiagram) (t : ℕ) : Finset D.cells :=
  Finset.univ.filter fun x => x.val.1+x.val.2=t
theorem diag_stable (D : YoungDiagram) (t : ℕ) : Stable (diagSet D t) := by
  constructor <;> intro x hx y hy he
  · have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    exact Subtype.ext (Prod.ext he (by omega))
  · have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    exact Subtype.ext (Prod.ext (by omega) he)
theorem diag_disjoint (D : YoungDiagram) {a b : ℕ} (h : a ≠ b) :
    Disjoint (diagSet D a) (diagSet D b) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  exact h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
theorem diag_full_card (D : YoungDiagram) (t : ℕ) (ht : t < mainK D) :
    (diagSet D t).card = t+1 := by
  classical
  let f (i : Fin (t+1)) : D.cells := ⟨(i.val,t-i.val),below_main D (by have := i.isLt; omega)⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun x : D.cells=>x.val.1) h)
  have he : Finset.univ.image f = diagSet D t := by
    ext x
    simp only [diagSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      change i.val+(t-i.val)=t
      have := i.isLt
      omega
    · intro h
      let i : Fin (t+1) := ⟨x.val.1,by omega⟩
      refine ⟨i,?_⟩
      apply Subtype.ext
      exact Prod.ext rfl (by change t-x.val.1=x.val.2;omega)
  rw [←he,Finset.card_image_of_injective _ hf]
  simp
noncomputable def missRows (D : YoungDiagram) : Finset ℕ :=
  (Finset.range (mainK D+1)).filter fun i => (i,mainK D-i) ∉ D
noncomputable def missOrder (D : YoungDiagram) : Fin (missRows D).card ↪o ℕ :=
  (missRows D).orderEmbOfFin rfl
theorem missOrder_bound (D : YoungDiagram) (i : Fin (missRows D).card) :
    missOrder D i ≤ mainK D := by
  have h := Finset.orderEmbOfFin_mem (missRows D) rfl i
  have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  change ((missRows D).orderEmbOfFin rfl i) ≤ mainK D
  omega
theorem missOrder_gap (D : YoungDiagram) (i : Fin (missRows D).card) :
    (missOrder D i,mainK D-missOrder D i) ∉ D :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (missRows D) rfl i)).2
theorem miss_nonempty (D : YoungDiagram) : (missRows D).Nonempty := by
  obtain ⟨i,j,h,hg⟩ := gap_at D
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
  have h' : mainK D-i=j := by omega
  simpa [h'] using hg
theorem diag_next_card (D : YoungDiagram) :
    (diagSet D (mainK D)).card+(missRows D).card = mainK D+1 := by
  classical
  let P := (diagSet D (mainK D)).image (fun x=>x.val.1)
  have hP : P.card=(diagSet D (mainK D)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    exact (diag_stable D _).1 x hx y hy h
  have hUnion : P ∪ missRows D = Finset.range (mainK D+1) := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hi|hi
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
        have h := (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (by omega)
      · exact (Finset.mem_filter.mp hi).1
    · intro hi
      have hi' := Finset.mem_range.mp hi
      by_cases h : (i,mainK D-i) ∈ D
      · let x : D.cells := ⟨_,h⟩
        apply Finset.mem_union.mpr
        apply Or.inl
        refine Finset.mem_image.mpr ⟨x,?_ ,rfl⟩
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        change i+(mainK D-i)=mainK D
        omega
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,h⟩))
  have hDis : Disjoint P (missRows D) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have hsum := (Finset.mem_filter.mp hx).2
    have h := (Finset.mem_filter.mp hj).2
    apply h
    have hh : mainK D-x.val.1=x.val.2 := by omega
    simpa [hh] using x.property
  have hc := congrArg Finset.card hUnion
  rw [Finset.card_union_of_disjoint hDis,hP,Finset.card_range] at hc
  exact hc
end FerrersFirst4
namespace FerrersFirst4
open Classical
def corner (D : YoungDiagram) (r c : ℕ) : Finset D.cells :=
  Finset.univ.filter fun x => r ≤ x.val.1 ∧ c ≤ x.val.2
theorem alpha_le_corner (D : YoungDiagram) (n r c : ℕ) :
    alpha D n ≤ n*(r+c)+(corner D r c).card := by
  classical
  let R : Finset (Fin (axisN D)) := Finset.univ.filter fun x=>x.val<r
  let C : Finset (Fin (axisN D)) := Finset.univ.filter fun x=>x.val<c
  have hr : R.card≤r := by
    have H : (R.image Fin.val).card=R.card := Finset.card_image_of_injective _ Fin.val_injective
    rw [←H,←Finset.card_range r]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hc : C.card≤c := by
    have H : (C.image Fin.val).card=C.card := Finset.card_image_of_injective _ Fin.val_injective
    rw [←H,←Finset.card_range c]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have he : (Finset.univ.filter fun x : D.cells => rowIndex x ∉ R ∧ colIndex x ∉ C)=corner D r c := by
    ext x
    simp [corner,R,C,rowIndex,colIndex,not_lt]
  have H := alpha_le_cut D n R C
  rw [cutVal,he] at H
  exact H.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.add_le_add hr hc)) _)
def boxMask (d : ℕ) (gaps : Finset ℕ) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun x => ∀ j ∈ gaps, x.1.val<j ∨ x.2.val<d-j
theorem corner_bound (D : YoungDiagram) (r c d : ℕ) (gaps : Finset ℕ)
    (hx : (r+d,c)∉D) (hy : (r,c+d)∉D)
    (hg : ∀ j ∈ gaps,(r+j,c+(d-j))∉D) :
    (corner D r c).card ≤ (boxMask d gaps).card := by
  classical
  let f (x : corner D r c) : boxMask d gaps := by
    have H := (Finset.mem_filter.mp x.property).2
    have Hx : x.val.val.1<r+d := by
      by_contra! h
      exact hx (D.up_left_mem h H.2 x.val.property)
    have Hy : x.val.val.2<c+d := by
      by_contra! h
      exact hy (D.up_left_mem H.1 h x.val.property)
    refine ⟨(⟨x.val.val.1-r,by omega⟩,⟨x.val.val.2-c,by omega⟩),?_⟩
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro j hj
    change x.val.val.1-r<j ∨ x.val.val.2-c<d-j
    by_contra! hh
    have hR : r ≤ x.val.val.1 := H.1
    have hC : c ≤ x.val.val.2 := H.2
    have hR' : r+j ≤ x.val.val.1 := by omega
    have hC' : c+(d-j) ≤ x.val.val.2 := by omega
    exact hg j hj (D.up_left_mem hR' hC' x.val.property)
  have hf : Function.Injective f := by
    intro x y he
    have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    have hr := congrArg (fun z : boxMask d gaps => z.val.1.val) he
    have hc := congrArg (fun z : boxMask d gaps => z.val.2.val) he
    change x.val.val.1-r=y.val.val.1-r at hr
    change x.val.val.2-c=y.val.val.2-c at hc
    exact Subtype.ext (Subtype.ext (Prod.ext (by omega) (by omega)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
theorem hard_cases (D : YoungDiagram)
    (he : ¬ (alpha D 4=alpha D 3+(mainK D-3) ∨ alpha D 4>alpha D 3+(mainK D-2))) :
    3 ≤ mainK D ∧ (
      (alpha D 2=2*mainK D ∧ alpha D 3=3*mainK D ∧ alpha D 4=4*mainK D-2) ∨
      (alpha D 2=2*mainK D ∧ alpha D 3=3*mainK D-1 ∧ alpha D 4=4*mainK D-3) ∨
      (alpha D 2=2*mainK D ∧ alpha D 3=3*mainK D-2 ∧ alpha D 4=4*mainK D-4) ∨
      (alpha D 2=2*mainK D-1 ∧ alpha D 3=3*mainK D-2 ∧ alpha D 4=4*mainK D-4) ∨
      (alpha D 2=2*mainK D-1 ∧ alpha D 3=3*mainK D-3 ∧ alpha D 4=4*mainK D-5)) := by
  have H1 := alpha_greedy D 1
  have H2 := alpha_greedy D 2
  have H3 := alpha_greedy D 3
  have C0 := alpha_concave D 0
  have C1 := alpha_concave D 1
  have C2 := alpha_concave D 2
  have H0 := alpha_one D
  have H00 := alpha_zero D
  norm_num at H1 H2 H3 C0 C1 C2
  omega
end FerrersFirst4

namespace FerrersFirst4
open Classical
noncomputable def missAt (D : YoungDiagram) (g : ℕ) (p : Fin ((missRows D).card-g)) (j : ℕ) (hj : j  ≤  g) : ℕ :=
  missOrder D ⟨p.val+j,by have := p.isLt; omega⟩
theorem missAt_bound (D : YoungDiagram) (g : ℕ) (p : Fin ((missRows D).card-g)) (j : ℕ) (hj : j  ≤  g) :
    missAt D g p j hj  ≤  mainK D := missOrder_bound D _
theorem missAt_gap (D : YoungDiagram) (g : ℕ) (p : Fin ((missRows D).card-g)) (j : ℕ) (hj : j  ≤  g) :
    (missAt D g p j hj,mainK D-missAt D g p j hj) ∉ D := missOrder_gap D _
theorem missAt_lt (D : YoungDiagram) (g : ℕ) (p : Fin ((missRows D).card-g)) {i j : ℕ}
    (hi : i  ≤  g) (hj : j  ≤  g) (h : i  <  j) : missAt D g p i hi  <  missAt D g p j hj :=
  (missOrder D).strictMono (by change p.val+i < p.val+j;omega)
theorem missAt_inj (D : YoungDiagram) (g j : ℕ) (hj : j  ≤  g) :
    Function.Injective (fun p => missAt D g p j hj) := by
  intro p q h
  have he := (missOrder D).injective h
  apply Fin.ext
  have he' := congrArg Fin.val he
  change p.val+j=q.val+j at he'
  omega
noncomputable def shiftCell (D : YoungDiagram) (g : ℕ) (hg : 0  <  g) (p : Fin ((missRows D).card-g)) : D.cells :=
  ⟨(missAt D g p 0 (Nat.zero_le _),mainK D-missAt D g p g (le_refl _)),
    below_main D (by have H := missAt_lt D g p (Nat.zero_le _) (le_refl _) hg
                     have H' := missAt_bound D g p g (le_refl _)
                     omega)⟩
noncomputable def shifted (D : YoungDiagram) (g : ℕ) (hg : 0  <  g) : Finset D.cells :=
  Finset.univ.image (shiftCell D g hg)
theorem shifted_card (D : YoungDiagram) (g : ℕ) (hg : 0  <  g) :
    (shifted D g hg).card=(missRows D).card-g := by
  unfold shifted
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q he
    exact missAt_inj D g 0 (Nat.zero_le _) (congrArg (fun x : D.cells=>x.val.1) he)
theorem shifted_stable (D : YoungDiagram) (g : ℕ) (hg : 0  <  g) : Stable (shifted D g hg) := by
  constructor  <;> intro x hx y hy he
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
    have H := missAt_inj D g 0 (Nat.zero_le _) he
    rw [H]
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
    change mainK D-missAt D g p g (le_refl _)=mainK D-missAt D g q g (le_refl _) at he
    have H := missAt_bound D g p g (le_refl _)
    have H' := missAt_bound D g q g (le_refl _)
    have e : p=q := missAt_inj D g g (le_refl _) (by change missAt D g p g (le_refl _) = missAt D g q g (le_refl _); omega)
    rw [e]
theorem shifted_avoid (D : YoungDiagram) (g : ℕ) (hg : 0  <  g)
    {t : ℕ} (ht : 0  <  t) (hgap : ∀ p : Fin ((missRows D).card-g),
      missAt D g p 0 (Nat.zero_le _) + t  ≤  missAt D g p g (le_refl _)) :
    ∀ x  ∈  shifted D g hg,x.val.1+x.val.2+t  ≤  mainK D := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
  change missAt D g p 0 (Nat.zero_le _)+(mainK D-missAt D g p g (le_refl _))+t ≤ mainK D
  have H := missAt_bound D g p g (le_refl _)
  have := hgap p
  omega
theorem shift_cross (D : YoungDiagram) (g : ℕ) (hg : 0  <  g)
    (x : D.cells) (hx : x ∈ diagSet D (mainK D)) (y : D.cells) (hy : y ∈ shifted D g hg) :
    x.val.1 ≠ y.val.1 ∧ x.val.2 ≠ y.val.2 := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
  have hsum := (Finset.mem_filter.mp hx).2
  constructor
  · intro he
    change x.val.1=missAt D g p 0 (Nat.zero_le _) at he
    have H := missAt_gap D g p 0 (Nat.zero_le _)
    apply H
    have h2 : mainK D-missAt D g p 0 (Nat.zero_le _)=x.val.2 := by omega
    have eq : (missAt D g p 0 (Nat.zero_le _),mainK D-missAt D g p 0 (Nat.zero_le _)) = x.val := Prod.ext he.symm h2
    rw [eq]
    exact x.property
  · intro he
    change x.val.2=mainK D-missAt D g p g (le_refl _) at he
    have H := missAt_gap D g p g (le_refl _)
    have H' := missAt_bound D g p g (le_refl _)
    apply H
    have h1 : x.val.1=missAt D g p g (le_refl _) := by omega
    have eq : (missAt D g p g (le_refl _),mainK D-missAt D g p g (le_refl _)) = x.val := Prod.ext h1.symm he.symm
    rw [eq]
    exact x.property
noncomputable def shiftedDiag (D : YoungDiagram) (g : ℕ) (hg : 0  <  g) :=
  diagSet D (mainK D) ∪ shifted D g hg
theorem shiftedDiag_stable (D : YoungDiagram) (g : ℕ) (hg : 0  <  g) :
    Stable (shiftedDiag D g hg) := by
  constructor  <;> intro x hx y hy he  <;>
    rcases Finset.mem_union.mp hx with hx|hx  <;> rcases Finset.mem_union.mp hy with hy|hy
  · exact (diag_stable D _).1 _ hx _ hy he
  · exact ((shift_cross D g hg _ hx _ hy).1 he).elim
  · exact ((shift_cross D g hg _ hy _ hx).1 he.symm).elim
  · exact (shifted_stable D g hg).1 _ hx _ hy he
  · exact (diag_stable D _).2 _ hx _ hy he
  · exact ((shift_cross D g hg _ hx _ hy).2 he).elim
  · exact ((shift_cross D g hg _ hy _ hx).2 he.symm).elim
  · exact (shifted_stable D g hg).2 _ hx _ hy he
theorem shiftedDiag_card (D : YoungDiagram) (g : ℕ) (hg : 0  <  g) (hs : g  ≤  (missRows D).card) :
    (shiftedDiag D g hg).card=mainK D+1-g := by
  classical
  have hd : Disjoint (diagSet D (mainK D)) (shifted D g hg) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (shift_cross D g hg x hx x hy).1 rfl
  unfold shiftedDiag
  rw [Finset.card_union_of_disjoint hd,shifted_card]
  have := diag_next_card D
  omega
theorem shiftedDiag_disjoint (D : YoungDiagram) (g : ℕ) (hg : 0  <  g)
    {t i : ℕ} (hi : i < mainK D) (ht : mainK D < i+t)
    (hgap : ∀ p : Fin ((missRows D).card-g),
      missAt D g p 0 (Nat.zero_le _) + t  ≤  missAt D g p g (le_refl _)) :
    Disjoint (shiftedDiag D g hg) (diagSet D i) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases Finset.mem_union.mp hx with hx|hx
  · exact Finset.disjoint_left.mp (diag_disjoint D (by omega : mainK D ≠ i)) hx hy
  · have H := shifted_avoid D g hg (by omega : 0 < t) hgap x hx
    have HH := (Finset.mem_filter.mp hy).2
    omega
end FerrersFirst4

namespace FerrersFirst4
open Classical
theorem span_bound (D : YoungDiagram) (n a b : ℕ) (gaps : Finset ℕ)
    (hab : a  ≤  b) (hb : b  ≤  mainK D)
    (ha : (a,mainK D-a)∉D) (he : (b,mainK D-b)∉D)
    (hg : ∀ j ∈ gaps,j  ≤  b-a ∧ (a+j,mainK D-(a+j))∉D) :
    alpha D n  ≤  n*(mainK D-(b-a))+(boxMask (b-a) gaps).card := by
  have H := alpha_le_corner D n a (mainK D-b)
  have heq : a+(mainK D-b)=mainK D-(b-a) := by omega
  rw [heq] at H
  apply H.trans (Nat.add_le_add_left (corner_bound D a (mainK D-b) (b-a) gaps ?_ ?_ ?_) _)
  · have h : a+(b-a)=b := by omega
    simpa [h] using he
  · have h : mainK D-b+(b-a)=mainK D-a := by omega
    simpa [h] using ha
  · intro j hj
    have H := hg j hj
    have h : mainK D-b+(b-a-j)=mainK D-(a+j) := by omega
    simpa [h] using H.2
theorem gap2_span (D : YoungDiagram) (h3 : alpha D 3=3*mainK D-2)
    (h4 : alpha D 4=4*mainK D-4) (p : Fin ((missRows D).card-2)) :
    missAt D 2 p 0 (by decide)+4  ≤  missAt D 2 p 2 (by decide) := by
  let a := missAt D 2 p 0 (by decide)
  let b := missAt D 2 p 1 (by decide)
  let c := missAt D 2 p 2 (by decide)
  have hab : a < b := missAt_lt D 2 p (by decide) (by decide) (by decide)
  have hbc : b < c := missAt_lt D 2 p (by decide) (by decide) (by decide)
  have ha : (a,mainK D-a)∉D := missAt_gap D 2 p 0 (by decide)
  have hb : (b,mainK D-b)∉D := missAt_gap D 2 p 1 (by decide)
  have hc : (c,mainK D-c)∉D := missAt_gap D 2 p 2 (by decide)
  have hcb : c ≤ mainK D := missAt_bound D 2 p 2 (by decide)
  change a+4 ≤ c
  by_contra! h
  have H (g : ℕ) (hbg : a+g=b) :
      ∀ j ∈ ({g}:Finset ℕ),j ≤ c-a ∧ (a+j,mainK D-(a+j))∉D := by
    intro j hj
    rw [Finset.mem_singleton] at hj
    subst j
    constructor
    · omega
    · simpa [hbg] using hb
  by_cases h2 : c-a=2
  · have hh : a+1=b := by omega
    have H' := span_bound D 3 a c {1} (by omega) hcb ha hc (H 1 hh)
    rw [h2,show (boxMask 2 {1}).card=3 by decide] at H'
    omega
  · have hc3 : c-a=3 := by omega
    by_cases h1 : a+1=b
    · have H' := span_bound D 4 a c {1} (by omega) hcb ha hc (H 1 h1)
      rw [hc3,show (boxMask 3 {1}).card=7 by decide] at H'
      omega
    · have hh : a+2=b := by omega
      have H' := span_bound D 4 a c {2} (by omega) hcb ha hc (H 2 hh)
      rw [hc3,show (boxMask 3 {2}).card=7 by decide] at H'
      omega
theorem gap3_span (D : YoungDiagram) (h4 : alpha D 4=4*mainK D-5)
    (p : Fin ((missRows D).card-3)) :
    missAt D 3 p 0 (by decide)+4  ≤  missAt D 3 p 3 (by decide) := by
  let a := missAt D 3 p 0 (by decide)
  let b := missAt D 3 p 1 (by decide)
  let c := missAt D 3 p 2 (by decide)
  let d := missAt D 3 p 3 (by decide)
  have hab : a < b := missAt_lt D 3 p (by decide) (by decide) (by decide)
  have hbc : b < c := missAt_lt D 3 p (by decide) (by decide) (by decide)
  have hcd : c < d := missAt_lt D 3 p (by decide) (by decide) (by decide)
  have ha : (a,mainK D-a)∉D := missAt_gap D 3 p 0 (by decide)
  have hb : (b,mainK D-b)∉D := missAt_gap D 3 p 1 (by decide)
  have hc : (c,mainK D-c)∉D := missAt_gap D 3 p 2 (by decide)
  have hd : (d,mainK D-d)∉D := missAt_gap D 3 p 3 (by decide)
  have hdb : d ≤ mainK D := missAt_bound D 3 p 3 (by decide)
  change a+4 ≤ d
  by_contra! h
  have h3 : d-a=3 := by omega
  have hg (j : ℕ) (hj : j∈({1,2}:Finset ℕ)) : j ≤ d-a ∧ (a+j,mainK D-(a+j))∉D := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · have hh : a+1=b := by omega
      rw [hh]
      exact ⟨by omega,hb⟩
    · have hh : a+2=c := by omega
      rw [hh]
      exact ⟨by omega,hc⟩
  have H := span_bound D 4 a d {1,2} (by omega) hdb ha hd hg
  rw [h3,show (boxMask 3 {1,2}).card=6 by decide] at H
  omega
theorem goodPair {D : YoungDiagram} {A B : Finset D.cells}
    (hA : Stable A) (hB : Stable B) (hAB : Disjoint A B) :
    FamilyGood (![A,B] : Fin 2 → Finset D.cells) := by
  constructor
  · intro i
    fin_cases i <;> simp_all
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]
theorem goodTriple {D : YoungDiagram} {A B C : Finset D.cells}
    (hA : Stable A) (hB : Stable B) (hC : Stable C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    FamilyGood (![A,B,C] : Fin 3 → Finset D.cells) := by
  constructor
  · intro i
    fin_cases i <;> simp_all
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]
theorem bestQuad {D : YoungDiagram} {A B C E : Finset D.cells}
    (hA : Stable A) (hB : Stable B) (hC : Stable C) (hE : Stable E)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBE : Disjoint B E) (hCE : Disjoint C E)
    (h1 : A.card=alpha D 1) (h2 : A.card+B.card=alpha D 2)
    (h3 : A.card+B.card+C.card=alpha D 3)
    (h4 : A.card+B.card+C.card+E.card=alpha D 4) :
    BestFamily (![A,B,C,E] : Fin 4 → Finset D.cells) := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> simp_all
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]
  · intro k hk
    interval_cases k <;> simp [prefixSize,Fin.sum_univ_succ,alpha_zero,Nat.add_assoc] at * <;> assumption
theorem miss_ge_two (D : YoungDiagram) (hk : 1  ≤  mainK D) (h2 : alpha D 2 < 2*mainK D) :
    2 ≤ (missRows D).card := by
  have hs := diag_next_card D
  have hP := goodPair (diag_stable D (mainK D-1)) (diag_stable D (mainK D))
    (diag_disjoint D (by omega : mainK D-1 ≠ mainK D))
  have H := size_le_alpha hP
  simp [familySize,Fin.sum_univ_succ,diag_full_card D (mainK D-1) (by omega : mainK D-1 < mainK D)] at H
  omega
theorem miss_ge_three (D : YoungDiagram) (hk : 2  ≤  mainK D) (h3 : alpha D 3 < 3*mainK D-2) :
    3 ≤ (missRows D).card := by
  have hs := diag_next_card D
  have hP := goodTriple (diag_stable D (mainK D-1)) (diag_stable D (mainK D-2)) (diag_stable D (mainK D))
    (diag_disjoint D (by omega : mainK D-1 ≠ mainK D-2))
    (diag_disjoint D (by omega : mainK D-1 ≠ mainK D))
    (diag_disjoint D (by omega : mainK D-2 ≠ mainK D))
  have H := size_le_alpha hP
  simp [familySize,Fin.sum_univ_succ,diag_full_card D (mainK D-1) (by omega : mainK D-1 < mainK D),
    diag_full_card D (mainK D-2) (by omega : mainK D-2 < mainK D)] at H
  omega
theorem best_four_11 (D : YoungDiagram) (hk : 3  ≤  mainK D)
    (h2 : alpha D 2=2*mainK D-1) (h3 : alpha D 3=3*mainK D-2) (h4 : alpha D 4=4*mainK D-4) :
    ∃ F : Fin 4 → Finset D.cells, BestFamily F := by
  let A := diagSet D (mainK D-1)
  let B := diagSet D (mainK D-2)
  let C := shiftedDiag D 2 (by decide)
  let E := diagSet D (mainK D-3)
  have hA := diag_full_card D (mainK D-1) (by omega)
  have hB := diag_full_card D (mainK D-2) (by omega)
  have hC := shiftedDiag_card D 2 (by decide) (miss_ge_two D (by omega) (by omega))
  have hE := diag_full_card D (mainK D-3) (by omega)
  have hg := gap2_span D h3 h4
  have H1 := shiftedDiag_disjoint D 2 (by decide) (i:=mainK D-1) (t:=4) (by omega) (by omega) hg
  have H2 := shiftedDiag_disjoint D 2 (by decide) (i:=mainK D-2) (t:=4) (by omega) (by omega) hg
  have H3 := shiftedDiag_disjoint D 2 (by decide) (i:=mainK D-3) (t:=4) (by omega) (by omega) hg
  refine ⟨![A,B,C,E],bestQuad (diag_stable D _) (diag_stable D _) (shiftedDiag_stable D _ _) (diag_stable D _)
    (diag_disjoint D (by omega)) H1.symm (diag_disjoint D (by omega))
    H2.symm (diag_disjoint D (by omega)) H3 ?_ ?_ ?_ ?_⟩ <;>
      dsimp [A,B,C,E] <;> (try rw [alpha_one]) <;> omega
theorem best_four_12 (D : YoungDiagram) (hk : 3  ≤  mainK D)
    (h2 : alpha D 2=2*mainK D-1) (h3 : alpha D 3=3*mainK D-3) (h4 : alpha D 4=4*mainK D-5) :
    ∃ F : Fin 4 → Finset D.cells, BestFamily F := by
  let A := diagSet D (mainK D-1)
  let B := diagSet D (mainK D-2)
  let C := diagSet D (mainK D-3)
  let E := shiftedDiag D 3 (by decide)
  have hA := diag_full_card D (mainK D-1) (by omega)
  have hB := diag_full_card D (mainK D-2) (by omega)
  have hC := diag_full_card D (mainK D-3) (by omega)
  have hE := shiftedDiag_card D 3 (by decide) (miss_ge_three D (by omega) (by omega))
  have hg := gap3_span D h4
  have H1 := shiftedDiag_disjoint D 3 (by decide) (i:=mainK D-1) (t:=4) (by omega) (by omega) hg
  have H2 := shiftedDiag_disjoint D 3 (by decide) (i:=mainK D-2) (t:=4) (by omega) (by omega) hg
  have H3 := shiftedDiag_disjoint D 3 (by decide) (i:=mainK D-3) (t:=4) (by omega) (by omega) hg
  refine ⟨![A,B,C,E],bestQuad (diag_stable D _) (diag_stable D _) (diag_stable D _) (shiftedDiag_stable D _ _)
    (diag_disjoint D (by omega)) (diag_disjoint D (by omega)) H1.symm
    (diag_disjoint D (by omega)) H2.symm H3.symm ?_ ?_ ?_ ?_⟩ <;>
      dsimp [A,B,C,E] <;> (try rw [alpha_one]) <;> omega
end FerrersFirst4

namespace FerrersLocal3
def rowNbr (d r : ℕ) : Finset ℕ :=
  if d=4 then
    if r=0 then {0,1,3} else if r=1 then {0,1,2} else if r=2 then {0,2,3} else {1,2,3}
  else if d=5 then
    if r=0 then {0,1,3} else if r=1 then {0,1,4} else if r=2 then {0,1,2} else {2,3,4}
  else if d=6 then
    if r=0 then {0,1,5} else if r=1 ∨ r=2 then {0,1,2} else if r=3 then {2,3,4} else {3,4,5}
  else
    if r=0 then {0,1,3}
    else if r=2 then {0,1,2}
    else if r=d-4 then {r-1,r,d-1}
    else if r=d-1 then {d-3,d-2,d-1}
    else {r-1,r,r+1}
def colNbr (d t : ℕ) : Finset ℕ :=
  if d=4 then
    if t=0 then {0,1,2} else if t=1 then {0,1,3} else if t=2 then {1,2,3} else {0,2,3}
  else if d=5 then
    if t=0 ∨ t=1 then {0,1,2} else if t=2 then {2,3,4} else if t=3 then {0,3,4} else {1,3,4}
  else if d=6 then
    if t=0 ∨ t=1 then {0,1,2} else if t=2 then {1,2,3} else if t=3 ∨ t=4 then {3,4,5} else {0,4,5}
  else
    if t=0 then {0,1,2}
    else if t=3 then {0,3,4}
    else if t=d-3 then {t,t+1,d-1}
    else if t=d-1 then {d-4,d-2,d-1}
    else {t-1,t,t+1}
theorem small_checks (d : ℕ) (hd : 4  ≤  d) (hd' : d  ≤  6) :
    ∀ r : Fin d, (rowNbr d r.val).card=3 ∧ ∀ t∈rowNbr d r.val,
      t  <  d ∧ t ≠ r.val+2 ∧ (r.val ≤ t+1 ∨ (r.val=2∧t=0) ∨ (r.val=d-1∧t=d-3)) ∧ r.val∈colNbr d t := by
  interval_cases d <;> decide
theorem card_triple {a b c : ℕ} (h1 : a < b) (h2 : b < c) : ({a,b,c}:Finset ℕ).card=3 := by
  have h3 : a ≠ b := by omega
  have h4 : b ≠ c := by omega
  have h5 : a ≠ c := by omega
  simp [Finset.card_insert_of_notMem,h3,h4,h5]
theorem rowCard (d r : ℕ) (hd : 4  ≤  d) (hr : r  <  d) : (rowNbr d r).card=3 := by
  by_cases h : d  ≤  6
  · exact (small_checks d hd h ⟨r,hr⟩).1
  · have H : 7  ≤  d := by omega
    unfold rowNbr
    simp only [show d ≠ 4 by omega,show d ≠ 5 by omega,show d ≠ 6 by omega,if_false]
    split <;> try decide
    split <;> try decide
    split
    · apply card_triple <;> omega
    · split
      · apply card_triple <;> omega
      · apply card_triple <;> omega
theorem triple_le (a b c : ℕ) : ({a,b,c}:Finset ℕ).card ≤ 3 := by
  calc
    _ ≤ ({b,c}:Finset ℕ).card+1 := Finset.card_insert_le _ _
    _ ≤ ({c}:Finset ℕ).card+1+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ = 3 := by simp
theorem colCard (d t : ℕ) : (colNbr d t).card ≤ 3 := by
  unfold colNbr
  split_ifs <;> apply triple_le
theorem big_checks (d r t : ℕ) (hd : 7  ≤  d) (hr : r  <  d) (ht : t∈rowNbr d r) :
    t  <  d ∧ t ≠ r+2 ∧ (r ≤ t+1 ∨ (r=2∧t=0) ∨ (r=d-1∧t=d-3)) ∧ r∈colNbr d t := by
  unfold rowNbr at ht
  simp only [show d ≠ 4 by omega,show d ≠ 5 by omega,show d ≠ 6 by omega,if_false] at ht
  unfold colNbr
  simp only [show d ≠ 4 by omega,show d ≠ 5 by omega,show d ≠ 6 by omega,if_false]
  split_ifs at ht ⊢ <;> simp only [Finset.mem_insert,Finset.mem_singleton] at * <;> omega
theorem rowValid (d r t : ℕ) (hd : 4 ≤ d) (hr : r < d) (ht : t∈rowNbr d r) :
    t < d ∧ t ≠ r+2 ∧ (r ≤ t+1 ∨ (r=2∧t=0) ∨ (r=d-1∧t=d-3)) ∧ r∈colNbr d t := by
  by_cases h : d ≤ 6
  · exact (small_checks d hd h ⟨r,hr⟩).2 t ht
  · exact big_checks d r t (by omega) hr ht
def topNbr (d r : ℕ) : Finset ℕ :=
  if d=1 then {0,1,2}
  else if d=2 then {1,2,3}
  else if d=3 then if r=0 then {1,2,3} else {2,3,4}
  else if r=d-4 then {r+1,r+2,d+1}
  else if r=d-1 then {d-1,d,d+1}
  else {r+1,r+2,r+3}
def topCol (d q : ℕ) : Finset ℕ :=
  if d=1 then {0}
  else if d=2 then {0,1}
  else if d=3 then {0,1,2}
  else if q=d-1 then {q-2,q-1,d-1}
  else if q=d+1 then {d-4,d-2,d-1}
  else {q-1,q-2,q-3}
theorem topSmall (d : ℕ) (hd : 1 ≤ d) (h3 : d ≤ 3) :
    ∀ r : Fin d,(topNbr d r.val).card=3 ∧ ∀ q∈topNbr d r.val,
      q ≤ d+1 ∧ q ≠ r.val+4 ∧ (r.val+1 ≤ q ∨ (r.val=d-1∧q=d-1)) ∧ r.val∈topCol d q := by
  interval_cases d <;> decide
theorem topRowCard (d r : ℕ) (hd : 1 ≤ d) (hr : r < d) : (topNbr d r).card=3 := by
  by_cases h : d ≤ 3
  · exact (topSmall d hd h ⟨r,hr⟩).1
  · unfold topNbr
    simp only [show d ≠ 1 by omega,show d ≠ 2 by omega,show d ≠ 3 by omega,if_false]
    split <;> try (apply card_triple <;> omega)
    split <;> apply card_triple <;> omega
theorem topColCard (d q : ℕ) : (topCol d q).card ≤ 3 := by
  unfold topCol
  split_ifs <;> first | decide | apply triple_le
theorem topBig (d r q : ℕ) (hd : 4 ≤ d) (hr : r < d) (ht : q∈topNbr d r) :
      q ≤ d+1 ∧ q ≠ r+4 ∧ (r+1 ≤ q ∨ (r=d-1∧q=d-1)) ∧ r∈topCol d q := by
  unfold topNbr at ht
  simp only [show d ≠ 1 by omega,show d ≠ 2 by omega,show d ≠ 3 by omega,if_false] at ht
  unfold topCol
  simp only [show d ≠ 1 by omega,show d ≠ 2 by omega,show d ≠ 3 by omega,if_false]
  split_ifs at ht ⊢ <;> simp only [Finset.mem_insert,Finset.mem_singleton] at * <;> omega
theorem topValid (d r q : ℕ) (hd : 1 ≤ d) (hr : r < d) (ht : q∈topNbr d r) :
    q ≤ d+1 ∧ q ≠ r+4 ∧ (r+1 ≤ q ∨ (r=d-1∧q=d-1)) ∧ r∈topCol d q := by
  by_cases h : d ≤ 3
  · exact (topSmall d hd h ⟨r,hr⟩).2 q ht
  · exact topBig d r q (by omega) hr ht
end FerrersLocal3

namespace FerrersLocal3
def support (d : ℕ) (N : ℕ → Finset ℕ) : Finset (ℕ×ℕ) :=
  (Finset.range d).biUnion fun r=> (N r).image (Prod.mk r)
theorem mem_support {d : ℕ} {N : ℕ→Finset ℕ} {x : ℕ×ℕ} :
    x∈support d N ↔ x.1 < d ∧ x.2∈N x.1 := by
  constructor
  · intro hx
    obtain ⟨r,hr,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Finset.mem_range.mp hr,ht⟩
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨x.1,Finset.mem_range.mpr hx.1,
      Finset.mem_image.mpr ⟨x.2,hx.2,Prod.ext rfl rfl⟩⟩
theorem support_card (d : ℕ) (N : ℕ→Finset ℕ)
    (h : ∀ r < d,(N r).card=3) : (support d N).card=3*d := by
  classical
  have H : (↑(Finset.range d) : Set ℕ).PairwiseDisjoint (fun r=>(N r).image (Prod.mk r)) := by
    intro i hi j hj hne
    change Disjoint ((N i).image (Prod.mk i)) ((N j).image (Prod.mk j))
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hxj
    exact hne (congrArg Prod.fst he).symm
  unfold support
  rw [Finset.card_biUnion H]
  have HE (r : ℕ) : ((N r).image (Prod.mk r)).card=(N r).card :=
    Finset.card_image_of_injective _ (fun x y h=>congrArg Prod.snd h)
  simp_rw [HE]
  calc
    _ = ∑ r∈Finset.range d,3 := by
      exact Finset.sum_congr rfl fun r hr=>h r (Finset.mem_range.mp hr)
    _ = _ := by simp [Nat.mul_comm]
theorem support_row (d : ℕ) (N : ℕ→Finset ℕ)
    (h : ∀ r < d,(N r).card ≤ 3) (r : ℕ) :
    ((support d N).filter fun x=>x.1=r).card ≤ 3 := by
  classical
  by_cases hr : r < d
  · let A := (support d N).filter fun x=>x.1=r
    let f (x : A) : N r := ⟨x.val.2,by
      have hh := Finset.mem_filter.mp x.property
      rw [←hh.2]
      exact (mem_support.mp hh.1).2⟩
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      exact Prod.ext ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm)
        (congrArg Subtype.val he)
    exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf :
      A.card ≤ (N r).card).trans (h r hr)
  · have H : (support d N).filter (fun x=>x.1=r)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hr ((Finset.mem_filter.mp hx).2 ▸ (mem_support.mp (Finset.mem_filter.mp hx).1).1)
    simp [H]
theorem support_col (d : ℕ) (N C : ℕ→Finset ℕ)
    (h : ∀ r < d,∀ t∈N r,r∈C t) (hC : ∀ t,(C t).card ≤ 3) (t : ℕ) :
    ((support d N).filter fun x=>x.2=t).card ≤ 3 := by
  classical
  let A := (support d N).filter fun x=>x.2=t
  let f (x : A) : C t := ⟨x.val.1,by
    have hh := Finset.mem_filter.mp x.property
    have H := mem_support.mp hh.1
    rw [←hh.2]
    exact h _ H.1 _ H.2⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val he)
      ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm)
  exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf :
    A.card ≤ (C t).card).trans (hC t)
end FerrersLocal3

namespace FerrersFirst4
open Classical
theorem corner_rect (D : YoungDiagram) (r c h w : ℕ)
    (hx : (r+h,c)∉D) (hy : (r,c+w)∉D) : (corner D r c).card ≤ h*w := by
  classical
  let f (x : corner D r c) : Fin h × Fin w := by
    have H := (Finset.mem_filter.mp x.property).2
    have Hx : x.val.val.1 < r+h := by
      by_contra! hh
      exact hx (D.up_left_mem hh H.2 x.val.property)
    have Hy : x.val.val.2 < c+w := by
      by_contra! hh
      exact hy (D.up_left_mem H.1 hh x.val.property)
    exact (⟨x.val.val.1-r,by omega⟩,⟨x.val.val.2-c,by omega⟩)
  have hf : Function.Injective f := by
    intro x y he
    have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    have hr := congrArg (fun z : Fin h × Fin w=>z.1.val) he
    have hc := congrArg (fun z : Fin h × Fin w=>z.2.val) he
    change x.val.val.1-r=y.val.val.1-r at hr
    change x.val.val.2-c=y.val.val.2-c at hc
    exact Subtype.ext (Subtype.ext (Prod.ext (by omega) (by omega)))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hf
theorem corner_rect_full (D : YoungDiagram) (r c h w : ℕ)
    (hx : (r+h,c)∉D) (hy : (r,c+w)∉D) (hc : h*w ≤ (corner D r c).card)
    (i j : ℕ) (hi : i < h) (hj : j < w) : (r+i,c+j)∈D := by
  classical
  let f (x : corner D r c) : Fin h × Fin w := by
    have H := (Finset.mem_filter.mp x.property).2
    have Hx : x.val.val.1 < r+h := by
      by_contra! hh
      exact hx (D.up_left_mem hh H.2 x.val.property)
    have Hy : x.val.val.2 < c+w := by
      by_contra! hh
      exact hy (D.up_left_mem H.1 hh x.val.property)
    exact (⟨x.val.val.1-r,by omega⟩,⟨x.val.val.2-c,by omega⟩)
  have hf : Function.Injective f := by
    intro x y he
    have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    have hr := congrArg (fun z : Fin h × Fin w=>z.1.val) he
    have hc := congrArg (fun z : Fin h × Fin w=>z.2.val) he
    change x.val.val.1-r=y.val.val.1-r at hr
    change x.val.val.2-c=y.val.val.2-c at hc
    exact Subtype.ext (Subtype.ext (Prod.ext (by omega) (by omega)))
  have he : Fintype.card (corner D r c)=Fintype.card (Fin h × Fin w) := by
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin]
    exact le_antisymm (corner_rect D r c h w hx hy) hc
  have hs : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,he⟩ |>.2
  obtain ⟨x,he⟩ := hs (⟨i,hi⟩,⟨j,hj⟩)
  have H := (Finset.mem_filter.mp x.property).2
  have hr := congrArg (fun z : Fin h × Fin w=>z.1.val) he
  have hc' := congrArg (fun z : Fin h × Fin w=>z.2.val) he
  change x.val.val.1-r=i at hr
  change x.val.val.2-c=j at hc'
  have eq : (r+i,c+j)=x.val.val := Prod.ext (by omega) (by omega)
  rw [eq]
  exact x.val.property
theorem missing_pair_area (D : YoungDiagram) {a b : ℕ}
    (hab : a < b) (hb : b ≤ mainK D)
    (ha : (a,mainK D-a)∉D) (he : (b,mainK D-b)∉D) (n : ℕ) :
    alpha D n ≤ n*(mainK D-(b-a))+(b-a)*(b-a) := by
  have H := alpha_le_corner D n a (mainK D-b)
  have ha' : (a,mainK D-b+(b-a))∉D := by
    rwa [show mainK D-b+(b-a)=mainK D-a by omega]
  have hb' : (a+(b-a),mainK D-b)∉D := by
    rwa [show a+(b-a)=b by omega]
  have HC := corner_rect D a (mainK D-b) (b-a) (b-a) hb' ha'
  rw [show a+(mainK D-b)=mainK D-(b-a) by omega] at H
  exact H.trans (Nat.add_le_add_left HC _)
theorem pair_gap2 (D : YoungDiagram) (h2 : alpha D 2=2*mainK D) {a b : ℕ}
    (hab : a < b) (hb : b ≤ mainK D)
    (ha : (a,mainK D-a)∉D) (he : (b,mainK D-b)∉D) : a+2 ≤ b := by
  by_contra! hn
  have H := missing_pair_area D hab hb ha he 2
  rw [show b-a=1 by omega] at H
  omega
theorem pair_gap3 (D : YoungDiagram) (h2 : alpha D 2=2*mainK D)
    (h3 : 3*mainK D-1 ≤ alpha D 3) {a b : ℕ}
    (hab : a < b) (hb : b ≤ mainK D)
    (ha : (a,mainK D-a)∉D) (he : (b,mainK D-b)∉D) : a+3 ≤ b := by
  have H2 := pair_gap2 D h2 hab hb ha he
  by_contra! hn
  have H := missing_pair_area D hab hb ha he 3
  rw [show b-a=2 by omega] at H
  omega
theorem pair_gap4 (D : YoungDiagram) (h2 : alpha D 2=2*mainK D)
    (h3 : alpha D 3=3*mainK D) (h4 : alpha D 4=4*mainK D-2)
    {a b : ℕ} (hab : a < b) (hb : b ≤ mainK D)
    (ha : (a,mainK D-a)∉D) (he : (b,mainK D-b)∉D) : a+4 ≤ b := by
  have H3 := pair_gap3 D h2 (by omega) hab hb ha he
  by_contra! hn
  have H := missing_pair_area D hab hb ha he 4
  rw [show b-a=3 by omega] at H
  omega
theorem gap3_full (D : YoungDiagram) (h4 : alpha D 4=4*mainK D-3) {a b : ℕ}
    (hab : a+3=b) (hb : b ≤ mainK D)
    (ha : (a,mainK D-a)∉D) (he : (b,mainK D-b)∉D) :
    ∀ i j : ℕ,i < 3→j < 3→(a+i,mainK D-b+j)∈D := by
  have H := alpha_le_corner D 4 a (mainK D-b)
  have hc : 9  ≤  (corner D a (mainK D-b)).card := by omega
  have hX : (a+3,mainK D-b)∉D := by rwa [hab]
  have hY : (a,mainK D-b+3)∉D := by rwa [show mainK D-b+3=mainK D-a by omega]
  exact corner_rect_full D a (mainK D-b) 3 3 hX hY hc
theorem forced_right (D : YoungDiagram) (h3 : alpha D 3=3*mainK D) {a : ℕ}
    (ha : a < mainK D) (hg : (a,mainK D-a)∉D) : (a+2,mainK D-a-1)∈D := by
  by_contra h
  have hY : (a,(mainK D-a-1)+1)∉D := by rwa [show mainK D-a-1+1=mainK D-a by omega]
  have H := corner_rect D a (mainK D-a-1) 2 1 h hY
  have HH := alpha_le_corner D 3 a (mainK D-a-1)
  omega
theorem forced_left (D : YoungDiagram) (h3 : alpha D 3=3*mainK D) {b : ℕ}
    (hb : 0 < b) (hg : (b,mainK D-b)∉D) (hk : b ≤ mainK D) : (b-1,mainK D-b+2)∈D := by
  by_contra h
  have hX : (b-1+1,mainK D-b)∉D := by rwa [show b-1+1=b by omega]
  have H := corner_rect D (b-1) (mainK D-b) 1 2 hX h
  have HH := alpha_le_corner D 3 (b-1) (mainK D-b)
  omega
end FerrersFirst4

namespace FerrersFirst4
open Classical
def NatCap (D : YoungDiagram) (S : Finset D.cells) (n : ℕ) : Prop :=
  (∀ i : ℕ,(S.filter fun x=>x.val.1=i).card ≤ n) ∧
  ∀ j : ℕ,(S.filter fun x=>x.val.2=j).card ≤ n
theorem natCap_degree {D : YoungDiagram} {S : Finset D.cells} {n : ℕ} (h : NatCap D S n) :
    DegreeCap S n := by
  constructor
  · intro i
    simpa [rowIndex,Fin.ext_iff] using h.1 i.val
  · intro j
    simpa [colIndex,Fin.ext_iff] using h.2 j.val
theorem realize_support {D : YoungDiagram} (L : Finset (ℕ×ℕ))
    (f : L  →  D.cells) (n : ℕ) (r c : ℕ×ℕ → ℕ)
    (hCoord : ∀ x y,r x=r y → c x=c y → x=y)
    (hrow : ∀ i : ℕ,(L.filter fun z=>r z=i).card ≤ n)
    (hcol : ∀ j : ℕ,(L.filter fun z=>c z=j).card ≤ n)
    (hr : ∀ x y, (f x).val.1=(f y).val.1 → r x.val=r y.val)
    (hc : ∀ x y, (f x).val.2=(f y).val.2 → c x.val=c y.val) :
    ∃ S : Finset D.cells,S.card=L.card ∧ NatCap D S n ∧ ∀ x∈S,∃ z : L,f z=x := by
  classical
  let S := Finset.univ.image f
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hCoord _ _ (hr x y (congrArg (fun z:D.cells=>z.val.1) he))
      (hc x y (congrArg (fun z:D.cells=>z.val.2) he)))
  have hs : S.card=L.card := by
    simp [S,Finset.card_image_of_injective _ hf]
  have hpre (x : D.cells) (hx : x∈S) : ∃ z : L,f z=x := by
    obtain ⟨z,_,he⟩ := Finset.mem_image.mp hx
    exact ⟨z,he⟩
  refine ⟨S,hs,?_,hpre⟩
  constructor
  · intro i
    let A := S.filter fun x=>x.val.1=i
    by_cases hA : A.Nonempty
    · obtain ⟨x0,hx0⟩ := hA
      obtain ⟨z0,hz0⟩ := hpre x0 (Finset.mem_filter.mp hx0).1
      have hZ (x : A) : ∃ z : L,f z=x.val := hpre x.val (Finset.mem_filter.mp x.property).1
      choose z hz using hZ
      let g (x : A) : (L.filter fun y=>r y=r z0.val) := ⟨(z x).val,
        Finset.mem_filter.mpr ⟨(z x).property,hr _ _ (by
          rw [hz x,hz0]
          exact (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp hx0).2.symm)⟩⟩
      have hg : Function.Injective g := by
        intro x y he
        have he' : (z x).val = (z y).val := congrArg (fun w => w.val) he
        have h : z x=z y := Subtype.ext he'
        exact Subtype.ext ((hz x).symm.trans ((congrArg f h).trans (hz y)))
      exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg :
        A.card ≤ (L.filter fun y=>r y=r z0.val).card).trans (hrow _)
    · have hA' := Finset.not_nonempty_iff_eq_empty.mp hA
      change A.card ≤ n
      simp [hA']
  · intro j
    let A := S.filter fun x=>x.val.2=j
    by_cases hA : A.Nonempty
    · obtain ⟨x0,hx0⟩ := hA
      obtain ⟨z0,hz0⟩ := hpre x0 (Finset.mem_filter.mp hx0).1
      have hZ (x : A) : ∃ z : L,f z=x.val := hpre x.val (Finset.mem_filter.mp x.property).1
      choose z hz using hZ
      let g (x : A) : (L.filter fun y=>c y=c z0.val) := ⟨(z x).val,
        Finset.mem_filter.mpr ⟨(z x).property,hc _ _ (by
          rw [hz x,hz0]
          exact (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp hx0).2.symm)⟩⟩
      have hg : Function.Injective g := by
        intro x y he
        have he' : (z x).val = (z y).val := congrArg (fun w => w.val) he
        have h : z x=z y := Subtype.ext he'
        exact Subtype.ext ((hz x).symm.trans ((congrArg f h).trans (hz y)))
      exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg :
        A.card ≤ (L.filter fun y=>c y=c z0.val).card).trans (hcol _)
    · have hA' := Finset.not_nonempty_iff_eq_empty.mp hA
      simp [A,hA'] at *
theorem natCap_biUnion {D : YoungDiagram} {I : Type*} [DecidableEq I]
    (J : Finset I) (F : I → Finset D.cells) (n : ℕ)
    (hC : ∀ i∈J,NatCap D (F i) n)
    (hR : ∀ i∈J,∀ j∈J,i ≠ j → ∀ x∈F i,∀ y∈F j,x.val.1 ≠ y.val.1)
    (hK : ∀ i∈J,∀ j∈J,i ≠ j → ∀ x∈F i,∀ y∈F j,x.val.2 ≠ y.val.2) :
    NatCap D (J.biUnion F) n := by
  classical
  constructor
  · intro i
    let A := (J.biUnion F).filter fun x=>x.val.1=i
    by_cases hA : A.Nonempty
    · obtain ⟨x0,hx0⟩ := hA
      obtain ⟨p,hp,hxP⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx0).1
      have hsub : A⊆(F p).filter (fun x=>x.val.1=i) := by
        intro x hx
        have H := Finset.mem_filter.mp hx
        obtain ⟨q,hq,hxQ⟩ := Finset.mem_biUnion.mp H.1
        have he : q=p := by
          by_contra hn
          exact hR _ hq _ hp hn _ hxQ _ hxP (H.2.trans (Finset.mem_filter.mp hx0).2.symm)
        subst q
        exact Finset.mem_filter.mpr ⟨hxQ,H.2⟩
      exact (Finset.card_le_card hsub).trans ((hC p hp).1 i)
    · have hA' : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      change A.card ≤ n
      simp [hA']
  · intro j
    let A := (J.biUnion F).filter fun x=>x.val.2=j
    by_cases hA : A.Nonempty
    · obtain ⟨x0,hx0⟩ := hA
      obtain ⟨p,hp,hxP⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx0).1
      have hsub : A⊆(F p).filter (fun x=>x.val.2=j) := by
        intro x hx
        have H := Finset.mem_filter.mp hx
        obtain ⟨q,hq,hxQ⟩ := Finset.mem_biUnion.mp H.1
        have he : q=p := by
          by_contra hn
          exact hK _ hq _ hp hn _ hxQ _ hxP (H.2.trans (Finset.mem_filter.mp hx0).2.symm)
        subst q
        exact Finset.mem_filter.mpr ⟨hxQ,H.2⟩
      exact (Finset.card_le_card hsub).trans ((hC p hp).2 j)
    · have hA' : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      change A.card ≤ n
      simp [hA']
theorem natCap_union {D : YoungDiagram} {S T : Finset D.cells} {n : ℕ}
    (hS : NatCap D S n) (hT : NatCap D T n)
    (hR : ∀ x∈S,∀ y∈T,x.val.1 ≠ y.val.1)
    (hC : ∀ x∈S,∀ y∈T,x.val.2 ≠ y.val.2) : NatCap D (S∪T) n := by
  classical
  let F : Fin 2  →  Finset D.cells := ![S,T]
  have H := natCap_biUnion (Finset.univ : Finset (Fin 2)) F n
    (by intro i hi; fin_cases i <;> first | exact hS | exact hT)
    (by
      intro i hi j hj hne
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact hR
      · intro x hx y hy he
        exact hR _ hy _ hx he.symm
      · exact (hne rfl).elim)
    (by
      intro i hi j hj hne
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact hC
      · intro x hx y hy he
        exact hC _ hy _ hx he.symm
      · exact (hne rfl).elim)
  have he : (Finset.univ : Finset (Fin 2)).biUnion F=S∪T := by
    ext x
    simp [Finset.mem_biUnion,F,Fin.exists_fin_succ]
  rwa [he] at H
end FerrersFirst4

namespace FerrersFirst4
open Classical FerrersLocal3
theorem interior_piece (D : YoungDiagram) {a b : ℕ} (hab : a < b) (hb : b ≤ mainK D)
    (h2 : alpha D 2=2*mainK D) (h3 : alpha D 3=3*mainK D) (h4 : alpha D 4=4*mainK D-2)
    (ha : (a,mainK D-a)∉D) (he : (b,mainK D-b)∉D)
    (hNo : ∀ i,a < i→i < b→(i,mainK D-i)∈D) :
    ∃ S : Finset D.cells,S.card=3*(b-a) ∧ NatCap D S 3 ∧ ∀ x∈S,
      a ≤ x.val.1 ∧ x.val.1 < b ∧ mainK D-b ≤ x.val.2 ∧ x.val.2 < mainK D-a ∧
      x.val.1+x.val.2 ≠ mainK D-3 := by
  let d := b-a
  have hd : 4 ≤ d := by
    have := pair_gap4 D h2 h3 h4 hab hb ha he
    omega
  let L := support d (rowNbr d)
  let f (z : L) : D.cells := by
    have H := mem_support.mp z.property
    have V := rowValid d z.val.1 z.val.2 hd H.1 H.2
    refine ⟨(a+z.val.1,mainK D-a-1-z.val.2),?_⟩
    rcases V.2.2.1 with h|h|h
    · by_cases hh : z.val.1 ≤ z.val.2
      · apply below_main D
        change a+z.val.1+(mainK D-a-1-z.val.2) < mainK D
        omega
      · have er : a+z.val.1+ (mainK D-a-1-z.val.2)=mainK D := by omega
        have hN := hNo (a+z.val.1) (by omega) (by omega)
        have eq : mainK D-(a+z.val.1)=mainK D-a-1-z.val.2 := by omega
        rw [eq] at hN
        exact hN
    · rw [h.1,h.2]
      simp only [Nat.sub_zero]
      exact forced_right D h3 (by omega) ha
    · have hR : a+z.val.1=b-1 := by omega
      have hC : mainK D-a-1-z.val.2=mainK D-b+2 := by omega
      rw [hR,hC]
      exact forced_left D h3 (by omega) he hb
  have hL : L.card=3*d := support_card d (rowNbr d) (fun r hr=>rowCard d r hd hr)
  have hR r : (L.filter fun z=>z.1=r).card ≤ 3 :=
    support_row d (rowNbr d) (fun r hr=>(rowCard d r hd hr).le) r
  have hC t : (L.filter fun z=>z.2=t).card ≤ 3 :=
    support_col d (rowNbr d) (colNbr d) (fun r hr t ht=>(rowValid d r t hd hr ht).2.2.2) (colCard d) t
  obtain ⟨S,hS,hcap,hf⟩ := realize_support L f 3 Prod.fst Prod.snd
    (fun x y hr hc=>Prod.ext hr hc) hR hC
    (by intro x y he; change a+x.val.1=a+y.val.1 at he; omega)
    (by
      intro x y he
      change mainK D-a-1-x.val.2=mainK D-a-1-y.val.2 at he
      have Hx := mem_support.mp x.property
      have Hy := mem_support.mp y.property
      have Vx := (rowValid d _ _ hd Hx.1 Hx.2).1
      have Vy := (rowValid d _ _ hd Hy.1 Hy.2).1
      omega)
  refine ⟨S,hS.trans hL,hcap,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := hf x hx
  have H := mem_support.mp z.property
  have V := rowValid d _ _ hd H.1 H.2
  change a ≤ a+z.val.1 ∧ a+z.val.1 < b ∧ mainK D-b ≤ mainK D-a-1-z.val.2 ∧
    mainK D-a-1-z.val.2 < mainK D-a ∧
    a+z.val.1+(mainK D-a-1-z.val.2) ≠ mainK D-3
  omega
theorem top_piece (D : YoungDiagram) {d : ℕ} (hd : d ≤ mainK D) (hk : 3 ≤ mainK D)
    (h3 : alpha D 3=3*mainK D) (he : (d,mainK D-d)∉D)
    (hNo : ∀ i,i < d→(i,mainK D-i)∈D) :
    ∃ S : Finset D.cells,S.card=3*d ∧ NatCap D S 3 ∧ ∀ x∈S,
      x.val.1 < d ∧ mainK D-d ≤ x.val.2 ∧ x.val.1+x.val.2 ≠ mainK D-3 := by
  by_cases hz : d=0
  · subst d; exact ⟨∅,by simp,by simp [NatCap],by simp⟩
  have hd' : 1 ≤ d := by omega
  let L := support d (topNbr d)
  let f (z : L) : D.cells := by
    have H := mem_support.mp z.property
    have V := topValid d _ _ hd' H.1 H.2
    refine ⟨(z.val.1,mainK D+1-z.val.2),?_⟩
    rcases V.2.2.1 with h|h
    · by_cases hh : z.val.1+2 ≤ z.val.2
      · apply below_main D
        change z.val.1+(mainK D+1-z.val.2) < mainK D
        omega
      · have N := hNo z.val.1 H.1
        have eq : mainK D-z.val.1=mainK D+1-z.val.2 := by omega
        rw [eq] at N
        exact N
    · have hr : z.val.1=d-1 := h.1
      have hc : mainK D+1-z.val.2=mainK D-d+2 := by omega
      rw [hr,hc]
      exact forced_left D h3 (by omega) he hd
  have hL : L.card=3*d := support_card d (topNbr d) (fun r hr=>topRowCard d r hd' hr)
  have hR r : (L.filter fun z=>z.1=r).card ≤ 3 :=
    support_row d (topNbr d) (fun r hr=>(topRowCard d r hd' hr).le) r
  have hC t : (L.filter fun z=>z.2=t).card ≤ 3 :=
    support_col d (topNbr d) (topCol d) (fun r hr t ht=>(topValid d r t hd' hr ht).2.2.2) (topColCard d) t
  obtain ⟨S,hS,hcap,hf⟩ := realize_support L f 3 Prod.fst Prod.snd
    (fun x y hr hc=>Prod.ext hr hc) hR hC (fun x y h=>h)
    (by
      intro x y he
      change mainK D+1-x.val.2=mainK D+1-y.val.2 at he
      have Hx := mem_support.mp x.property
      have Hy := mem_support.mp y.property
      have Vx := (topValid d _ _ hd' Hx.1 Hx.2).1
      have Vy := (topValid d _ _ hd' Hy.1 Hy.2).1
      omega)
  refine ⟨S,hS.trans hL,hcap,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := hf x hx
  have H := mem_support.mp z.property
  have V := topValid d _ _ hd' H.1 H.2
  change z.val.1 < d ∧ mainK D-d ≤ mainK D+1-z.val.2 ∧
    z.val.1+(mainK D+1-z.val.2) ≠ mainK D-3
  omega
theorem bottom_piece (D : YoungDiagram) {a : ℕ} (ha : a ≤ mainK D) (hk : 3 ≤ mainK D)
    (h3 : alpha D 3=3*mainK D) (he : (a,mainK D-a)∉D)
    (hNo : ∀ i,a < i→i ≤ mainK D→(i,mainK D-i)∈D) :
    ∃ S : Finset D.cells,S.card=3*(mainK D-a) ∧ NatCap D S 3 ∧ ∀ x∈S,
      a ≤ x.val.1 ∧ x.val.2 < mainK D-a ∧ x.val.1+x.val.2 ≠ mainK D-3 := by
  let d := mainK D-a
  by_cases hz : d=0
  · refine ⟨∅,?_,by simp [NatCap],by simp⟩
    simp [←show d=mainK D-a from rfl,hz]
  have hd' : 1 ≤ d := by omega
  let L := support d (topNbr d)
  let f (z : L) : D.cells := by
    have H := mem_support.mp z.property
    have V := topValid d _ _ hd' H.1 H.2
    refine ⟨(mainK D+1-z.val.2,z.val.1),?_⟩
    rcases V.2.2.1 with h|h
    · by_cases hh : z.val.1+2 ≤ z.val.2
      · apply below_main D
        change mainK D+1-z.val.2+z.val.1 < mainK D
        omega
      · let r := mainK D+1-z.val.2
        have N := hNo r (by omega) (by omega)
        have eq : mainK D-r=z.val.1 := by omega
        change (r,z.val.1)∈D
        rw [eq] at N
        exact N
    · have hr : mainK D+1-z.val.2=a+2 := by omega
      have hc : z.val.1=mainK D-a-1 := by omega
      rw [hr,hc]
      exact forced_right D h3 (by omega) he
  have hL : L.card=3*d := support_card d (topNbr d) (fun r hr=>topRowCard d r hd' hr)
  have hR r : (L.filter fun z=>z.1=r).card ≤ 3 :=
    support_row d (topNbr d) (fun r hr=>(topRowCard d r hd' hr).le) r
  have hC t : (L.filter fun z=>z.2=t).card ≤ 3 :=
    support_col d (topNbr d) (topCol d) (fun r hr t ht=>(topValid d r t hd' hr ht).2.2.2) (topColCard d) t
  obtain ⟨S,hS,hcap,hf⟩ := realize_support L f 3 Prod.snd Prod.fst
    (fun x y hr hc=>Prod.ext hc hr) hC hR
    (by
      intro x y he
      change mainK D+1-x.val.2=mainK D+1-y.val.2 at he
      have Hx := mem_support.mp x.property
      have Hy := mem_support.mp y.property
      have Vx := (topValid d _ _ hd' Hx.1 Hx.2).1
      have Vy := (topValid d _ _ hd' Hy.1 Hy.2).1
      omega)
    (fun x y h=>h)
  refine ⟨S,hS.trans hL,hcap,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := hf x hx
  have H := mem_support.mp z.property
  have V := topValid d _ _ hd' H.1 H.2
  change a ≤ mainK D+1-z.val.2 ∧ z.val.1 < mainK D-a ∧
    mainK D+1-z.val.2+z.val.1 ≠ mainK D-3
  omega
end FerrersFirst4

namespace FerrersFirst4
open Classical 
theorem miss_card_pos (D : YoungDiagram) : 0 < (missRows D).card := Finset.card_pos.mpr (miss_nonempty D)
noncomputable def firstGap (D : YoungDiagram) : ℕ :=
  missOrder D ⟨0,miss_card_pos D⟩
noncomputable def lastGap (D : YoungDiagram) : ℕ :=
  missOrder D ⟨(missRows D).card-1,by have := miss_card_pos D;omega⟩
theorem firstGap_bound (D : YoungDiagram) : firstGap D ≤ mainK D := missOrder_bound D _
theorem lastGap_bound (D : YoungDiagram) : lastGap D ≤ mainK D := missOrder_bound D _
theorem firstGap_missing (D : YoungDiagram) : (firstGap D,mainK D-firstGap D)∉D := missOrder_gap D _
theorem lastGap_missing (D : YoungDiagram) : (lastGap D,mainK D-lastGap D)∉D := missOrder_gap D _
theorem miss_index (D : YoungDiagram) {a : ℕ} (h : a∈missRows D) :
    ∃ i : Fin (missRows D).card,missOrder D i=a := by
  have H : a ∈ Set.range (missOrder D) := by
    unfold missOrder
    rw [Finset.range_orderEmbOfFin]
    exact h
  exact H
theorem before_first (D : YoungDiagram) (i : ℕ) (hi : i < firstGap D) :
    (i,mainK D-i)∈D := by
  by_contra hn
  have hb := firstGap_bound D
  have hM : i∈missRows D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
  obtain ⟨j,hj⟩ := miss_index D hM
  have H : firstGap D ≤ missOrder D j := (missOrder D).monotone (by change 0 ≤ j.val; omega)
  omega
theorem after_last (D : YoungDiagram) (i : ℕ) (hi : lastGap D < i) (hb : i ≤ mainK D) :
    (i,mainK D-i)∈D := by
  by_contra hn
  have hM : i∈missRows D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
  obtain ⟨j,hj⟩ := miss_index D hM
  have H : missOrder D j ≤ lastGap D :=
    (missOrder D).monotone (by change j.val ≤ (missRows D).card-1; have := j.isLt; omega)
  omega
theorem between_miss (D : YoungDiagram) (p : Fin ((missRows D).card-1)) (i : ℕ)
    (hi : missAt D 1 p 0 (by decide) < i) (hj : i < missAt D 1 p 1 (by decide)) :
    (i,mainK D-i)∈D := by
  by_contra hn
  have H := missAt_bound D 1 p 1 (by decide)
  have hM : i∈missRows D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
  obtain ⟨j,hj'⟩ := miss_index D hM
  by_cases h : j.val ≤ p.val
  · have hh : missOrder D j ≤ missAt D 1 p 0 (by decide) :=
      (missOrder D).monotone (by change j.val ≤ p.val+0;omega)
    omega
  · have hh : missAt D 1 p 1 (by decide) ≤ missOrder D j :=
      (missOrder D).monotone (by change p.val+1 ≤ j.val;omega)
    omega
noncomputable def missNat (D : YoungDiagram) (i : ℕ) : ℕ :=
  if hi : i < (missRows D).card then missOrder D ⟨i,hi⟩ else mainK D
theorem missNat_mono (D : YoungDiagram) : Monotone (missNat D) := by
  intro i j hij
  unfold missNat
  split_ifs with hi hj hj
  · exact (missOrder D).monotone (by exact hij)
  · exact missOrder_bound D _
  · omega
  · rfl
theorem missNat_first (D : YoungDiagram) : missNat D 0=firstGap D := by
  simp [missNat,firstGap,miss_nonempty D]
theorem missNat_last (D : YoungDiagram) : missNat D ((missRows D).card-1)=lastGap D := by
  have h : (missRows D).card-1 < (missRows D).card := by have := miss_card_pos D;omega
  simp [missNat,lastGap,h]
theorem missNat_eq (D : YoungDiagram) (p : Fin ((missRows D).card-1)) (j : ℕ) (hj : j ≤ 1) :
    missNat D (p.val+j)=missAt D 1 p j hj := by
  have h : p.val+j < (missRows D).card := by have := p.isLt;omega
  simp [missNat,missAt,h]
theorem telescoping_diff (f : ℕ→ℕ) (hf : Monotone f) (n : ℕ) :
    (∑ i∈Finset.range n,(f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have h1 := hf (Nat.zero_le n)
    have h2 : f n ≤ f (n+1) := hf (by omega)
    change f n-f 0+(f (n+1)-f n)=f (n+1)-f 0
    omega
theorem miss_span_sum (D : YoungDiagram) :
    (∑ p : Fin ((missRows D).card-1),
      (missAt D 1 p 1 (by decide)-missAt D 1 p 0 (by decide)))=lastGap D-firstGap D := by
  have H (p : Fin ((missRows D).card-1)) :
      missAt D 1 p 1 (by decide)-missAt D 1 p 0 (by decide)=missNat D (p.val+1)-missNat D p.val := by
    rw [←missNat_eq D p 1 (by decide),←missNat_eq D p 0 (by decide)]
    rfl
  simp_rw [H]
  rw [Fin.sum_univ_eq_sum_range (fun i=>missNat D (i+1)-missNat D i),telescoping_diff _ (missNat_mono D),missNat_first,missNat_last]
theorem miss_first_le (D : YoungDiagram) (p : Fin ((missRows D).card-1)) :
    firstGap D ≤ missAt D 1 p 0 (by decide) :=
  (missOrder D).monotone (by change 0 ≤ p.val+0;omega)
theorem miss_le_last (D : YoungDiagram) (p : Fin ((missRows D).card-1)) :
    missAt D 1 p 1 (by decide) ≤ lastGap D :=
  (missOrder D).monotone (by change p.val+1 ≤ (missRows D).card-1;have := p.isLt;omega)
theorem miss_first_last (D : YoungDiagram) : firstGap D ≤ lastGap D :=
  (missOrder D).monotone (by change 0 ≤ (missRows D).card-1;omega)
theorem miss_between_order (D : YoungDiagram) {p q : Fin ((missRows D).card-1)} (h : p < q) :
    missAt D 1 p 1 (by decide) ≤ missAt D 1 q 0 (by decide) :=
  (missOrder D).monotone (by change p.val+1 ≤ q.val+0; omega)
theorem triple_block_support (D : YoungDiagram) (hk : 3 ≤ mainK D)
    (h2 : alpha D 2=2*mainK D) (h3 : alpha D 3=3*mainK D) (h4 : alpha D 4=4*mainK D-2) :
    ∃ S : Finset D.cells,S.card=3*mainK D ∧ NatCap D S 3 ∧ Disjoint S (diagSet D (mainK D-3)) := by
  classical
  obtain ⟨T,hT,hTc,hTp⟩ := top_piece D (firstGap_bound D) hk h3 (firstGap_missing D) (before_first D)
  obtain ⟨B,hB,hBc,hBp⟩ := bottom_piece D (lastGap_bound D) hk h3 (lastGap_missing D) (after_last D)
  let I := Fin ((missRows D).card-1)
  let a (p : I) := missAt D 1 p 0 (by decide)
  let b (p : I) := missAt D 1 p 1 (by decide)
  have hI (p : I) := interior_piece D (missAt_lt D 1 p (by decide) (by decide) (by decide))
    (missAt_bound D 1 p 1 (by decide)) h2 h3 h4 (missAt_gap D 1 p 0 (by decide))
    (missAt_gap D 1 p 1 (by decide)) (between_miss D p)
  choose F hF using hI
  let U := (Finset.univ : Finset I).biUnion F
  have hR : ∀ p : I,∀ q : I,p ≠ q→∀ x∈F p,∀ y∈F q,x.val.1 ≠ y.val.1 := by
    intro p q hpq x hx y hy he
    have X := (hF p).2.2 x hx
    have Y := (hF q).2.2 y hy
    rcases lt_or_gt_of_ne hpq with h|h
    · have H := miss_between_order D h
      omega
    · have H := miss_between_order D h
      omega
  have hC : ∀ p : I,∀ q : I,p ≠ q→∀ x∈F p,∀ y∈F q,x.val.2 ≠ y.val.2 := by
    intro p q hpq x hx y hy he
    have X := (hF p).2.2 x hx
    have Y := (hF q).2.2 y hy
    rcases lt_or_gt_of_ne hpq with h|h
    · have H := miss_between_order D h
      omega
    · have H := miss_between_order D h
      omega
  have hUc : NatCap D U 3 := natCap_biUnion _ _ _
    (fun p _=>(hF p).2.1) (fun p _ q _ h=>hR p q h) (fun p _ q _ h=>hC p q h)
  have hDis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro p hp q hq hne
    change Disjoint (F p) (F q)
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hR _ _ hne _ hx _ hy rfl
  have hU : U.card=3*(lastGap D-firstGap D) := by
    unfold U
    rw [Finset.card_biUnion hDis]
    simp_rw [fun p : I=>(hF p).1,←Finset.mul_sum]
    rw [miss_span_sum]
  have hUr x (hx : x∈U) : firstGap D ≤ x.val.1 ∧ x.val.1 < lastGap D ∧
      mainK D-lastGap D ≤ x.val.2 ∧ x.val.2 < mainK D-firstGap D ∧
      x.val.1+x.val.2 ≠ mainK D-3 := by
    obtain ⟨p,hp,hxP⟩ := Finset.mem_biUnion.mp hx
    have X := (hF p).2.2 x hxP
    have H1 := miss_first_le D p
    have H2 := miss_le_last D p
    omega
  have hFL := miss_first_last D
  have hTB := lastGap_bound D
  have hRTU : ∀ x∈T,∀ y∈U,x.val.1 ≠ y.val.1 := by
    intro x hx y hy he
    have := hTp x hx
    have := hUr y hy
    omega
  have hCTU : ∀ x∈T,∀ y∈U,x.val.2 ≠ y.val.2 := by
    intro x hx y hy he
    have := hTp x hx
    have := hUr y hy
    omega
  have hRTB : ∀ x∈T,∀ y∈B,x.val.1 ≠ y.val.1 := by
    intro x hx y hy he
    have := hTp x hx
    have := hBp y hy
    omega
  have hCTB : ∀ x∈T,∀ y∈B,x.val.2 ≠ y.val.2 := by
    intro x hx y hy he
    have := hTp x hx
    have := hBp y hy
    omega
  have hRUB : ∀ x∈U,∀ y∈B,x.val.1 ≠ y.val.1 := by
    intro x hx y hy he
    have := hUr x hx
    have := hBp y hy
    omega
  have hCUB : ∀ x∈U,∀ y∈B,x.val.2 ≠ y.val.2 := by
    intro x hx y hy he
    have := hUr x hx
    have := hBp y hy
    omega
  have hR' : ∀ x∈T∪U,∀ y∈B,x.val.1 ≠ y.val.1 := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hRTB _ hx _ hy
    · exact hRUB _ hx _ hy
  have hC' : ∀ x∈T∪U,∀ y∈B,x.val.2 ≠ y.val.2 := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hCTB _ hx _ hy
    · exact hCUB _ hx _ hy
  have hDTU : Disjoint T U := Finset.disjoint_left.mpr (fun x hx hy=>hRTU _ hx _ hy rfl)
  have hD' : Disjoint (T∪U) B := Finset.disjoint_left.mpr (fun x hx hy=>hR' _ hx _ hy rfl)
  refine ⟨T∪U∪B,?_,natCap_union (natCap_union hTc hUc hRTU hCTU) hBc hR' hC',?_⟩
  · rw [Finset.card_union_of_disjoint hD',Finset.card_union_of_disjoint hDTU,hT,hU,hB]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    have hsum := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hx with hx|hx
      · exact (hTp x hx).2.2 hsum
      · exact (hUr x hx).2.2.2.2 hsum
    · exact (hBp x hx).2.2 hsum
theorem best_four_00 (D : YoungDiagram) (hk : 3 ≤ mainK D)
    (h2 : alpha D 2=2*mainK D) (h3 : alpha D 3=3*mainK D) (h4 : alpha D 4=4*mainK D-2) :
    ∃ F : Fin 4 → Finset D.cells,BestFamily F := by
  obtain ⟨S,hS,hcap,hdis⟩ := triple_block_support D hk h2 h3 h4
  obtain ⟨F,hF,hSize,hsub⟩ := family_of_degreeCap_sub (natCap_degree hcap)
  have h0 := stable_bound (hF.1 0)
  have h1 := stable_bound (hF.1 1)
  have h2' := stable_bound (hF.1 2)
  have hsum : (F 0).card+(F 1).card+(F 2).card=3*mainK D := by
    simpa [familySize,Fin.sum_univ_succ,Nat.add_assoc,hS] using hSize
  let E := diagSet D (mainK D-3)
  have hE := diag_full_card D (mainK D-3) (by omega)
  have hDE (i : Fin 3) : Disjoint (F i) E := hdis.mono_left (hsub i)
  refine ⟨![F 0,F 1,F 2,E],bestQuad (hF.1 0) (hF.1 1) (hF.1 2) (diag_stable D _)
    (hF.2 0 1 (by decide)) (hF.2 0 2 (by decide)) (hDE 0)
    (hF.2 1 2 (by decide)) (hDE 1) (hDE 2) ?_ ?_ ?_ ?_⟩ <;>
      (try dsimp [E]) <;> (try rw [alpha_one]) <;> omega
end FerrersFirst4

namespace FerrersFirst4
open Classical
def Available (D : YoungDiagram) (U : Finset D.cells) (r c : Fin (mainK D)) : Prop :=
  (r.val,c.val)∈D ∧ ∀ x∈U,x.val ≠ (r.val,c.val)
noncomputable def neighbors (D : YoungDiagram) (U : Finset D.cells)
    (S : Finset (Fin (mainK D))) : Finset (Fin (mainK D)) :=
  Finset.univ.filter fun c=>∃ r∈S,Available D U r c
theorem matching_two_dummies (D : YoungDiagram) (U : Finset D.cells)
    (hHall : ∀ S : Finset (Fin (mainK D)),S.card ≤ (neighbors D U S).card+2) :
    ∃ E : Finset D.cells,Stable E ∧ Disjoint E U ∧ mainK D-2 ≤ E.card := by
  classical
  let R (r : Fin (mainK D)) (c : Fin (mainK D) ⊕ Fin 2) : Prop :=
    match c with
    | .inl j => Available D U r j
    | .inr _ => True
  letI : DecidableRel R := fun x y=>Classical.propDecidable (R x y)
  have H (S : Finset (Fin (mainK D))) : S.card  ≤  (Finset.univ.filter fun c=>∃ r∈S,R r c).card := by
    by_cases hS : S.Nonempty
    · obtain ⟨r,hr⟩ := hS
      have he : (Finset.univ.filter fun c=>∃ r∈S,R r c) =
          (neighbors D U S).disjSum (Finset.univ : Finset (Fin 2)) := by
        ext c
        rcases c with j|j
        · simp [neighbors,R]
        · simp [R]
          exact ⟨r,hr⟩
      rw [he,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]
      simpa using hHall S
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  obtain ⟨g,hg,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp (by
    intro S
    convert H S using 1
    congr 1
    ext c
    simp)
  let A := (Finset.univ : Finset (Fin (mainK D))).filter fun r=>∃ j,g r=.inl j
  have ha (r : A) : ∃ j,g r.val=.inl j := (Finset.mem_filter.mp r.property).2
  choose j hj using ha
  have hAvail (r : A) : Available D U r.val (j r) := by
    have H := hR r.val
    rw [hj r] at H
    exact H
  let f (r : A) : D.cells := ⟨(r.val.val,(j r).val),(hAvail r).1⟩
  let E := Finset.univ.image f
  have hf : Function.Injective f := by
    intro r s he
    exact Subtype.ext (Fin.ext (congrArg (fun x : D.cells=>x.val.1) he))
  have hcard : E.card=A.card := by simp [E,Finset.card_image_of_injective _ hf]
  have hcompl : (Aᶜ : Finset (Fin (mainK D))).card ≤ 2 := by
    have hDummy (r : (Aᶜ : Finset (Fin (mainK D)))) : ∃ j : Fin 2,g r.val=.inr j := by
      have h := Finset.mem_compl.mp r.property
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and] at h
      rcases he : g r.val with j|j
      · exact (h ⟨j,he⟩).elim
      · exact ⟨j,rfl⟩
    choose q hq using hDummy
    have hi : Function.Injective q := by
      intro r s he
      apply Subtype.ext
      exact hg ((hq r).trans ((congrArg Sum.inr he).trans (hq s).symm))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective q hi
  refine ⟨E,?_,?_,?_⟩
  · constructor
    · intro x hx y hy he
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
      have hr : r=s := Subtype.ext (Fin.ext he)
      rw [hr]
    · intro x hx y hy he
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
      have hj' : j r=j s := Fin.ext he
      have hr : r=s := Subtype.ext (hg ((hj r).trans ((congrArg Sum.inl hj').trans (hj s).symm)))
      rw [hr]
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hAvail r).2 _ hy rfl
  · rw [hcard]
    have H := Finset.card_compl A
    simp at H
    omega
theorem fin_prefix_card (k m : ℕ) (hm : m ≤ k) :
    ((Finset.univ : Finset (Fin k)).filter fun c=>c.val < m).card=m := by
  classical
  let A := (Finset.univ : Finset (Fin k)).filter fun c=>c.val < m
  let f (c : Fin m) : A := ⟨⟨c.val,c.isLt.trans_le hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.isLt⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Fin.ext (congrArg (fun x : A=>x.val.val) he)
    · intro x
      exact ⟨⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩,Subtype.ext (Fin.ext rfl)⟩
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_of_bijective hf).symm
theorem fin_suffix_card_le (k : ℕ) (r : Fin k) :
    ((Finset.univ : Finset (Fin k)).filter fun x=>r.val ≤ x.val).card ≤ k-r.val := by
  classical
  let A := (Finset.univ : Finset (Fin k)).filter fun x=>r.val ≤ x.val
  let f (x : A) : Fin (k-r.val) := ⟨x.val.val-r.val,by
    have H := (Finset.mem_filter.mp x.property).2
    have := x.val.isLt
    omega⟩
  have hf : Function.Injective f := by
    intro x y he
    have Hx := (Finset.mem_filter.mp x.property).2
    have Hy := (Finset.mem_filter.mp y.property).2
    have he' := congrArg Fin.val he
    change x.val.val-r.val=y.val.val-r.val at he'
    exact Subtype.ext (Fin.ext (by omega))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf
theorem blocked_row_injection (D : YoungDiagram) {n : ℕ} (F : Fin n → Finset D.cells)
    (hF : FamilyGood F) (S : Finset (Fin (mainK D))) (r : Fin (mainK D)) (hr : r∈S) :
    ∃ f : ↥(((Finset.univ : Finset (Fin (mainK D))).filter fun c=>c.val < mainK D-r.val) \
        neighbors D (Finset.univ.biUnion F) S)  →  Fin n,Function.Injective f ∧
      ∀ c,∃ x∈F (f c),x.val=(r.val,c.val.val) := by
  classical
  let A := ((Finset.univ : Finset (Fin (mainK D))).filter fun c=>c.val < mainK D-r.val) \
    neighbors D (Finset.univ.biUnion F) S
  have H (c : A) : ∃ i : Fin n,∃ x∈F i,x.val=(r.val,c.val.val) := by
    have hc := Finset.mem_sdiff.mp c.property
    have Hc := (Finset.mem_filter.mp hc.1).2
    have hD : (r.val,c.val.val)∈D := below_main D (by have := r.isLt;omega)
    by_contra! h
    apply hc.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,hr,hD,?_⟩⟩
    intro x hx
    obtain ⟨i,hi,hxF⟩ := Finset.mem_biUnion.mp hx
    exact h i x hxF
  choose f hf using H
  refine ⟨f,?_,hf⟩
  intro c d he
  obtain ⟨x,hx,hx'⟩ := hf c
  obtain ⟨y,hy,hy'⟩ := hf d
  rw [←he] at hy
  have e : x=y := (hF.1 (f c)).1 _ hx _ hy (by rw [hx',hy'])
  apply Subtype.ext
  apply Fin.ext
  have he' := congrArg (fun z:D.cells=>z.val.2) e
  simpa [hx',hy'] using he'
end FerrersFirst4

namespace FerrersFirst4
open Classical
theorem hall_case01 (D : YoungDiagram) (hk : 3 ≤ mainK D)
    (h2 : alpha D 2=2*mainK D) (h3 : alpha D 3=3*mainK D-1) (h4 : alpha D 4=4*mainK D-3) :
    let F : Fin 3 → Finset D.cells := ![diagSet D (mainK D-1),shiftedDiag D 1 (by decide),diagSet D (mainK D-2)]
    FamilyGood F ∧ ∀ S : Finset (Fin (mainK D)),S.card ≤ (neighbors D (Finset.univ.biUnion F) S).card+2 := by
  classical
  let k := mainK D
  let A := diagSet D (k-1)
  let B := shiftedDiag D 1 (by decide)
  let C := diagSet D (k-2)
  let F : Fin 3 → Finset D.cells := ![A,B,C]
  have hgap (p : Fin ((missRows D).card-1)) :
      missAt D 1 p 0 (by decide)+3 ≤ missAt D 1 p 1 (by decide) :=
    pair_gap3 D h2 (by omega) (missAt_lt D 1 p (by decide) (by decide) (by decide))
      (missAt_bound D 1 p 1 (by decide)) (missAt_gap D 1 p 0 (by decide)) (missAt_gap D 1 p 1 (by decide))
  have hF : FamilyGood F := goodTriple (diag_stable D _) (shiftedDiag_stable D _ _) (diag_stable D _)
    (shiftedDiag_disjoint D 1 (by decide) (i:=k-1) (t:=3) (by omega) (by omega) hgap).symm
    (diag_disjoint D (by omega))
    (shiftedDiag_disjoint D 1 (by decide) (i:=k-2) (t:=3) (by omega) (by omega) hgap)
  change FamilyGood F ∧ _
  refine ⟨hF,?_⟩
  intro S
  by_cases hS : S.Nonempty
  · let r := S.min' hS
    have hr : r∈S := Finset.min'_mem _ _
    let N := neighbors D (Finset.univ.biUnion F) S
    let m := k-r.val
    let J := (Finset.univ : Finset (Fin k)).filter fun c=>c.val < m
    let Q := J\N
    let W := (Finset.univ : Finset (Fin k)).filter fun c=>r.val ≤ c.val
    have hSW : S⊆W := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show r ≤ x from Finset.min'_le _ _ hx⟩
    have hW : W.card ≤ m := fin_suffix_card_le k r
    have hSm := (Finset.card_le_card hSW).trans hW
    have hJ : J.card=m := fin_prefix_card k m (by omega)
    obtain ⟨g,hg,hxg⟩ := blocked_row_injection D F hF S r hr
    have hQg : Q.card ≤ 3 := by
      simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g hg
    have hJN : J⊆Q∪N := by
      intro x hx
      by_cases h : x∈N
      · exact Finset.mem_union.mpr (Or.inr h)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    have hJQ : m ≤ Q.card+N.card := by
      rw [←hJ]
      exact (Finset.card_le_card hJN).trans (Finset.card_union_le _ _)
    change S.card ≤ N.card+2
    by_contra! hbad
    have hSq : S.card=m := by omega
    have hQ : Q.card=3 := by omega
    have hm : 3 ≤ m := by omega
    have hWS : W=S := (Finset.eq_of_subset_of_card_le hSW (by omega)).symm
    have hBij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg,by simpa only [Fintype.card_fin,Fintype.card_coe] using hQ⟩
    obtain ⟨qB,hqB⟩ := hBij.2 (1:Fin 3)
    obtain ⟨qA,hqA⟩ := hBij.2 (0:Fin 3)
    obtain ⟨xB,hxB,hxB'⟩ := hxg qB
    obtain ⟨xA,hxA,hxA'⟩ := hxg qA
    rw [hqB] at hxB
    rw [hqA] at hxA
    change xB∈B at hxB
    change xA∈A at hxA
    have hqBn := (Finset.mem_sdiff.mp qB.property).2
    have hqAn := (Finset.mem_sdiff.mp qA.property).2
    have hqBm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp qB.property).1).2
    have hqAm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp qA.property).1).2
    have hsumA := (Finset.mem_filter.mp hxA).2
    rw [hxA'] at hsumA
    have hqAeq : qA.val.val=m-1 := by omega
    rcases Finset.mem_union.mp hxB with hB|hB
    · have hsum := (Finset.mem_filter.mp hB).2
      rw [hxB'] at hsum
      omega
    · obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hB
      have hep : (shiftCell D 1 (by decide) p).val=(r.val,qB.val.val) :=
        (congrArg Subtype.val hpx).trans hxB'
      let a := missAt D 1 p 0 (by decide)
      let b := missAt D 1 p 1 (by decide)
      have er : a=r.val := congrArg Prod.fst hep
      have ec : k-b=qB.val.val := congrArg Prod.snd hep
      have hab : a+3 ≤ b := hgap p
      have hb := missAt_bound D 1 p 1 (by decide)
      have haGap : (a,k-a)∉D := missAt_gap D 1 p 0 (by decide)
      have hbGap : (b,k-b)∉D := missAt_gap D 1 p 1 (by decide)
      by_cases hlarge : a+4 ≤ b
      · let r' : Fin k := ⟨r.val+1,by omega⟩
        have hr' : r'∈S := by
          rw [←hWS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [r'];omega⟩
        have ha' : (r'.val,k-r'.val)∈D := between_miss D p _ (by change a < r.val+1;omega)
          (by change r.val+1 < b;omega)
        apply hqBn
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r',hr',?_⟩⟩
        constructor
        · apply below_main D
          change r.val+1+qB.val.val < k
          omega
        · intro x hx he
          obtain ⟨i,hi,hxF⟩ := Finset.mem_biUnion.mp hx
          fin_cases i
          · change x∈A at hxF
            have hh := (Finset.mem_filter.mp hxF).2
            rw [he] at hh
            change r.val+1+qB.val.val=k-1 at hh
            omega
          · change x∈B at hxF
            rcases Finset.mem_union.mp hxF with hxF|hxF
            · have hh := (Finset.mem_filter.mp hxF).2
              rw [he] at hh
              change r.val+1+qB.val.val=k at hh
              omega
            · obtain ⟨q,hq,hqx⟩ := Finset.mem_image.mp hxF
              have hrow : missAt D 1 q 0 (by decide)=r'.val :=
                congrArg (fun x : D.cells=>x.val.1) hqx |>.trans (congrArg Prod.fst he)
              exact (missAt_gap D 1 q 0 (by decide)) (by rw [hrow];exact ha')
          · change x∈C at hxF
            have hh := (Finset.mem_filter.mp hxF).2
            rw [he] at hh
            change r.val+1+qB.val.val=k-2 at hh
            omega
      · have hb3 : a+3=b := by omega
        let r' : Fin k := ⟨r.val+2,by omega⟩
        have hr' : r'∈S := by
          rw [←hWS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [r'];omega⟩
        apply hqAn
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r',hr',?_⟩⟩
        constructor
        · have H := gap3_full D h4 hb3 hb haGap hbGap 2 2 (by decide) (by decide)
          have he : (a+2,k-b+2)=(r'.val,qA.val.val) := Prod.ext (by dsimp [r'];omega) (by omega)
          rw [he] at H
          exact H
        · intro x hx he
          obtain ⟨i,hi,hxF⟩ := Finset.mem_biUnion.mp hx
          fin_cases i
          · change x∈A at hxF
            have H := (Finset.mem_filter.mp hxF).2
            rw [he] at H
            change r.val+2+qA.val.val=k-1 at H
            omega
          · change x∈B at hxF
            rcases Finset.mem_union.mp hxF with hxF|hxF
            · have H := (Finset.mem_filter.mp hxF).2
              rw [he] at H
              change r.val+2+qA.val.val=k at H
              omega
            · have H := shifted_avoid D 1 (by decide) (t:=3) (by decide) hgap x hxF
              rw [he] at H
              change r.val+2+qA.val.val+3 ≤ k at H
              omega
          · change x∈C at hxF
            have H := (Finset.mem_filter.mp hxF).2
            rw [he] at H
            change r.val+2+qA.val.val=k-2 at H
            omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
theorem best_four_01 (D : YoungDiagram) (hk : 3 ≤ mainK D)
    (h2 : alpha D 2=2*mainK D) (h3 : alpha D 3=3*mainK D-1) (h4 : alpha D 4=4*mainK D-3) :
    ∃ F : Fin 4  →  Finset D.cells,BestFamily F := by
  let A := diagSet D (mainK D-1)
  let B := shiftedDiag D 1 (by decide)
  let C := diagSet D (mainK D-2)
  let F : Fin 3 → Finset D.cells := ![A,B,C]
  obtain ⟨hF,hHall⟩ := hall_case01 D hk h2 h3 h4
  change FamilyGood F at hF
  change ∀ S : Finset (Fin (mainK D)),S.card ≤ (neighbors D (Finset.univ.biUnion F) S).card+2 at hHall
  obtain ⟨E,hE,hD,hcard⟩ := matching_two_dummies D (Finset.univ.biUnion F) hHall
  have hd (i : Fin 3) : Disjoint (F i) E := hD.symm.mono_left (by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
  have hA := diag_full_card D (mainK D-1) (by omega)
  have hB := shiftedDiag_card D 1 (by decide) (miss_card_pos D)
  have hC := diag_full_card D (mainK D-2) (by omega)
  have hU := size_le_alpha (append_good hF hE (by
    intro i
    exact (hd i).symm))
  rw [append_size] at hU
  have hsum : familySize F=A.card+B.card+C.card := by simp [familySize,F,Fin.sum_univ_succ,Nat.add_assoc]
  rw [hsum] at hU
  refine ⟨![A,B,C,E],bestQuad (hF.1 0) (hF.1 1) (hF.1 2) hE
    (hF.2 0 1 (by decide)) (hF.2 0 2 (by decide)) (hd 0)
    (hF.2 1 2 (by decide)) (hd 1) (hd 2) ?_ ?_ ?_ ?_⟩ <;>
      dsimp [A,B,C] at * <;> (try rw [alpha_one]) <;> omega
end FerrersFirst4

namespace FerrersGeneric
open Classical
variable (E : Type*) [Fintype E] (M : ℕ) (row col : E  →  Fin M)
def DegreeCap (S : Finset E) (n : ℕ) :=
  (∀ i : Fin M,(S.filter fun x=>row x=i).card ≤ n) ∧
  ∀ j : Fin M,(S.filter fun x=>col x=j).card ≤ n
def cutVal (n : ℕ) (R C : Finset (Fin (M))) : ℕ :=
  n*(R.card+C.card)+(Finset.univ.filter fun x : E => row x ∉ R ∧ col x ∉ C).card
abbrev LeftSlot (n : ℕ) := (Fin (M) × Fin n) ⊕ E
abbrev RightSlot (n d : ℕ) := ((Fin (M) × Fin n) ⊕ E) ⊕ Fin d
def gadgetRel  {n d : ℕ} : LeftSlot E M n  →  RightSlot E M n d  →  Prop
  | _, .inr _ => True
  | .inl r, .inl (.inr x) => r.1 = row x
  | .inr x, .inl (.inl c) => col x = c.1
  | .inr x, .inl (.inr y) => x = y
  | .inl _, .inl (.inl _) => False
theorem gadget_arith {m n b r c l k e : ℕ}
    (hr : r ≤ m) (hb : b ≤ m*n) (hl : l ≤ r*n)
    (hcut : b ≤ n*(m-r+c)+e) :
    l+k ≤ c*n+e+k+(m*n-b) := by
  have hh : n*(m-r+c)+r*n=m*n+c*n := by
    rw [Nat.mul_add,Nat.mul_sub_left_distrib]
    have hm := Nat.mul_le_mul_left n hr
    rw [Nat.mul_comm m n,Nat.mul_comm c n,Nat.mul_comm r n]
    omega
  omega

theorem gadget_b_le  (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (M)), b ≤ cutVal E M row col n R C) :
    b ≤ M*n := by
  classical
  have hh := hcut Finset.univ ∅
  simpa [cutVal,Nat.mul_comm] using hh
theorem gadget_hall  (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin (M)), b ≤ cutVal E M row col n R C)
    (s : Finset (LeftSlot E M n)) :
    s.card ≤ (Finset.univ.filter fun y : RightSlot E M n (M*n-b) =>
      ∃ x ∈ s,gadgetRel E M row col x y).card := by
  classical
  let m := M
  let d := m*n-b
  let N := Finset.univ.filter fun y : RightSlot E M n d => ∃ x ∈ s,gadgetRel E M row col x y
  change s.card ≤ N.card
  by_cases hs : s.Nonempty
  · obtain ⟨x0,hx0⟩ := hs
    let rs := s.toLeft.image Prod.fst
    let es := s.toRight
    let cs := es.image col
    let Rcells := Finset.univ.filter fun e : E => row e ∈ rs
    let U := Rcells ∪ es
    let W := cs.product (Finset.univ : Finset (Fin n))
    let ec : E ↪ RightSlot E M n d :=
      ⟨fun x=>Sum.inl (Sum.inr x),by intro x y h; injection h with h'; injection h'⟩
    let ew : (Fin m × Fin n) ↪ RightSlot E M n d :=
      ⟨fun x=>Sum.inl (Sum.inl x),by intro x y h; injection h with h'; injection h'⟩
    let ed : Fin d ↪ RightSlot E M n d :=
      ⟨fun x=>Sum.inr x,by intro x y h; injection h⟩
    let NC := U.map ec
    let NW := W.map ew
    let ND := (Finset.univ : Finset (Fin d)).map ed
    have hcN : NC ⊆ N := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      rcases Finset.mem_union.mp he with he | he
      · have hr := (Finset.mem_filter.mp he).2
        obtain ⟨p,hp,hrow⟩ := Finset.mem_image.mp hr
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,⟨Sum.inl p,Finset.mem_toLeft.mp hp,hrow⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,rfl⟩⟩
    have hwN : NW ⊆ N := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hy
      have hh := (Finset.mem_product.mp hp).1
      obtain ⟨e,he,hcol⟩ := Finset.mem_image.mp hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Sum.inr e,Finset.mem_toRight.mp he,hcol⟩⟩
    have hdN : ND ⊆ N := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x0,hx0,trivial⟩⟩
    have hcw : Disjoint NC NW := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy'
      change (Sum.inl (Sum.inl p) : RightSlot E M n d) = Sum.inl (Sum.inr e) at hEq
      have hh : (Sum.inl p : (Fin m × Fin n) ⊕ E) = Sum.inr e := Sum.inl.inj hEq
      exact Sum.inl_ne_inr hh
    have hcd : Disjoint (NC ∪ NW) ND := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy'
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨e,he,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inr e) = Sum.inr i at hEq
        contradiction
      · obtain ⟨p,hp,hEq⟩ := Finset.mem_map.mp hy
        change Sum.inl (Sum.inl p) = Sum.inr i at hEq
        contradiction
    have hN : U.card+cs.card*n+d ≤ N.card := by
      have hsub : (NC ∪ NW) ∪ ND ⊆ N := Finset.union_subset (Finset.union_subset hcN hwN) hdN
      have H := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hcd,Finset.card_union_of_disjoint hcw] at H
      simpa [NC,NW,ND,W] using H
    have hL : s.toLeft.card≤rs.card*n := by
      have hsub : s.toLeft ⊆ rs.product (Finset.univ : Finset (Fin n)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,Finset.mem_univ _⟩
      simpa using Finset.card_le_card hsub
    let rem := Finset.univ.filter fun x : E => row x ∉ rsᶜ ∧ col x ∉ cs
    have hrem : rem ⊆ Rcells\es := by
      intro e he
      have h := (Finset.mem_filter.mp he).2
      have hr : row e ∈ rs := by simpa using h.1
      have hc : e ∉ es := by
        intro hh
        exact h.2 (Finset.mem_image.mpr ⟨e,hh,rfl⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,hc⟩
    have hu : rem.card+es.card ≤ U.card := by
      rw [←Finset.card_sdiff_add_card Rcells es]
      exact Nat.add_le_add_right (Finset.card_le_card hrem) _
    have hcut' : b ≤ n*(m-rs.card+cs.card)+rem.card := by
      have hh := hcut rsᶜ cs
      unfold cutVal at hh
      rw [Finset.card_compl] at hh
      simpa [rem,m] using hh
    have hr : rs.card ≤ m := by
      simpa [m] using Finset.card_le_univ rs
    have hb : b ≤ m*n := gadget_b_le E M row col n b hcut
    have hA := gadget_arith (k := es.card) hr hb hL hcut'
    rw [←Finset.card_toLeft_add_card_toRight]
    change s.toLeft.card+es.card ≤ N.card
    exact hA.trans (by omega)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

theorem gadget_extract  (n b : ℕ) (hb : b ≤ M*n)
    (g : LeftSlot E M n  →  RightSlot E M n (M*n-b))
    (hg : Function.Injective g) (hs : ∀ a, gadgetRel E M row col a (g a)) :
    ∃ S : Finset E, DegreeCap E M row col S n ∧ b ≤ S.card := by
  classical
  let m := M
  let d := m*n-b
  let inc (x : E) : Prop :=
    ∃ p : Fin m × Fin n, g (.inl p) = .inl (.inr x)
  let out (x : E) : Prop :=
    ∃ p : Fin m × Fin n, g (.inr x) = .inl (.inl p)
  let S := Finset.univ.filter fun x => inc x ∧ out x
  have rowReal (p : Fin m × Fin n) (hd : ¬∃ i : Fin d,g (.inl p)=.inr i) :
      ∃ x : E, g (.inl p)=.inl (.inr x) := by
    rcases h : g (Sum.inl p) with (q|x)|i
    · have hR := hs (.inl p)
      rw [h] at hR
      exact False.elim hR
    · exact ⟨x,rfl⟩
    · exact (hd ⟨i,h⟩).elim
  have cellSel (x : E) (hi : inc x) (hd : ¬∃ i : Fin d,g (.inr x)=.inr i) :
      x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,?_⟩
    rcases h : g (Sum.inr x) with (q|y)|i
    · exact ⟨q,h⟩
    · have hR := hs (.inr x)
      rw [h] at hR
      change x = y at hR
      subst y
      obtain ⟨p,hp⟩ := hi
      have hh := hg (hp.trans h.symm)
      contradiction
    · exact (hd ⟨i,h⟩).elim
  let realEnc : (a : LeftSlot E M n)  →  (¬∃ i : Fin d,g a=.inr i)  →  E ⊕ S
    | .inl p,hd => .inl (Classical.choose (rowReal p hd))
    | .inr x,hd => if hi : inc x then .inr ⟨x,cellSel x hi hd⟩ else .inl x
  let enc (a : LeftSlot E M n) : Fin d ⊕ (E ⊕ S) :=
    if h : ∃ i : Fin d,g a=.inr i then .inl (Classical.choose h)
    else .inr (realEnc a h)
  have heI : Function.Injective enc := by
    intro a b he
    by_cases ha : ∃ i : Fin d,g a=.inr i
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · have hh : Classical.choose ha=Classical.choose hb' := by
          simpa [enc,ha,hb'] using he
        exact hg ((Classical.choose_spec ha).trans ((congrArg Sum.inr hh).trans (Classical.choose_spec hb').symm))
      · simp [enc,ha,hb'] at he
    · by_cases hb' : ∃ i : Fin d,g b=.inr i
      · simp [enc,ha,hb'] at he
      · have hh : realEnc a ha=realEnc b hb' := by
          simpa [enc,ha,hb'] using he
        rcases a with p|x <;> rcases b with q|y
        · change Sum.inl (Classical.choose (rowReal p ha)) =
            Sum.inl (Classical.choose (rowReal q hb')) at hh
          have hq := Sum.inl.inj hh
          exact hg ((Classical.choose_spec (rowReal p ha)).trans
            ((congrArg (fun z : E => Sum.inl (Sum.inr z)) hq).trans
              (Classical.choose_spec (rowReal q hb')).symm))
        · by_cases hi : inc y
          · simp [realEnc,hi] at hh
          · have hy : Classical.choose (rowReal p ha)=y := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨p,(Classical.choose_spec (rowReal p ha)).trans
              (congrArg (fun z : E => Sum.inl (Sum.inr z)) hy)⟩
        · by_cases hi : inc x
          · simp [realEnc,hi] at hh
          · have hx : x=Classical.choose (rowReal q hb') := by
              simpa [realEnc,hi] using hh
            exfalso
            exact hi ⟨q,(Classical.choose_spec (rowReal q hb')).trans
              (congrArg (fun z : E => Sum.inl (Sum.inr z)) hx.symm)⟩
        · by_cases hx : inc x <;> by_cases hy : inc y
          · have H : (⟨x,cellSel x hx ha⟩ : S) = ⟨y,cellSel y hy hb'⟩ := by
              simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr (congrArg Subtype.val H)
          · simp [realEnc,hx,hy] at hh
          · simp [realEnc,hx,hy] at hh
          · have H : x = y := by simpa [realEnc,hx,hy] using hh
            exact congrArg Sum.inr H
  have hcard := Fintype.card_le_of_injective enc heI
  have hsize : b ≤ S.card := by
    simp [LeftSlot,Fintype.card_sum,Fintype.card_prod,m,d] at hcard
    omega
  have hDegree : DegreeCap E M row col S n := by
    constructor
    · intro i
      let A := S.filter (fun x => row x = i)
      have hinc (x : A) : inc x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).1
      choose p hp using hinc
      have hpRow (x : A) : (p x).1=i := by
        have hR := hs (.inl (p x))
        rw [hp x] at hR
        change (p x).1=row x.val at hR
        exact hR.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpRow x).trans (hpRow y).symm) he
        apply Subtype.ext
        have hEq := (hp x).symm.trans ((congrArg (fun z => g (.inl z)) hh).trans (hp y))
        injection hEq with hEq'
        injection hEq'
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
    · intro j
      let A := S.filter (fun x => col x = j)
      have hout (x : A) : out x.val := ((Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2).2
      choose p hp using hout
      have hpCol (x : A) : (p x).1=j := by
        have hR := hs (.inr x.val)
        rw [hp x] at hR
        change col x.val=(p x).1 at hR
        exact hR.symm.trans (Finset.mem_filter.mp x.property).2
      have hI : Function.Injective (fun x : A => (p x).2) := by
        intro x y he
        have hh : p x = p y := Prod.ext ((hpCol x).trans (hpCol y).symm) he
        apply Subtype.ext
        have hEq := hg ((hp x).trans ((congrArg (fun z => Sum.inl (Sum.inl z)) hh).trans (hp y).symm))
        injection hEq
      have HH := Fintype.card_le_of_injective (fun x : A => (p x).2) hI
      rw [Fintype.card_coe, Fintype.card_fin] at HH
      exact HH
  exact ⟨S,hDegree,hsize⟩


theorem factor (n b : ℕ)
    (hcut : ∀ R C : Finset (Fin M),b ≤ cutVal E M row col n R C) :
    ∃ S : Finset E, DegreeCap E M row col S n ∧ b ≤ S.card := by
  classical
  let R : LeftSlot E M n  →  RightSlot E M n (M*n-b)  →  Prop := gadgetRel E M row col
  letI : DecidableRel R := fun x y => Classical.propDecidable (R x y)
  have H (s : Finset (LeftSlot E M n)) :
      s.card ≤ (Finset.univ.filter fun y=>∃ x ∈ s,R x y).card := by
    convert gadget_hall E M row col n b hcut s using 1
  obtain ⟨g,hg,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp (by
    intro s
    convert H s using 1)
  exact gadget_extract E M row col n b (gadget_b_le E M row col n b hcut) g hg hR
end FerrersGeneric

namespace FerrersTriangle2
open Classical FerrersFirst4
noncomputable def compAt {h : ℕ} (R : Finset (Fin h)) : Fin (h-R.card) ↪o Fin h :=
  (Rᶜ : Finset (Fin h)).orderEmbOfFin (by simp [Finset.card_compl])
theorem compAt_mem {h : ℕ} (R : Finset (Fin h)) (i : Fin (h-R.card)) : compAt R i∉R := by
  have H := Finset.orderEmbOfFin_mem (Rᶜ : Finset (Fin h)) (by simp [Finset.card_compl]) i
  exact Finset.mem_compl.mp H
theorem compAt_index {h : ℕ} (R : Finset (Fin h)) {x : Fin h} (hx : x∉R) :
    ∃ i : Fin (h-R.card),compAt R i=x := by
  have H : x∈Set.range (compAt R) := by
    unfold compAt
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_compl.mpr hx
  exact H
theorem compAt_bound {h : ℕ} (R : Finset (Fin h)) (i : Fin (h-R.card)) :
    (compAt R i).val ≤ R.card+i.val := by
  classical
  let P := (Finset.univ : Finset (Fin h)).filter fun x=>x.val < (compAt R i).val
  let Q := P\R
  have hP : P.card=(compAt R i).val := fin_prefix_card h _ (compAt R i).isLt.le
  have hPQ : P⊆Q∪R := by
    intro x hx
    by_cases hr : x∈R
    · exact Finset.mem_union.mpr (Or.inr hr)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx,hr⟩))
  have hPQ' := (Finset.card_le_card hPQ).trans (Finset.card_union_le _ _)
  have HI (x : Q) : ∃ j : Fin (h-R.card),compAt R j=x.val := compAt_index R (Finset.mem_sdiff.mp x.property).2
  choose j hj using HI
  have hlt (x : Q) : (j x).val < i.val := by
    have H := (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.property).1).2
    have hh : compAt R (j x) < compAt R i := by rw [hj x];exact H
    exact (compAt R).lt_iff_lt.mp hh
  let f (x : Q) : Fin i.val := ⟨(j x).val,hlt x⟩
  have hf : Function.Injective f := by
    intro x y he
    have he' := congrArg (fun w : Fin i.val=>w.val) he
    change (j x).val=(j y).val at he'
    have hh : j x=j y := Fin.ext he'
    exact Subtype.ext ((hj x).symm.trans ((congrArg (compAt R) hh).trans (hj y)))
  have hQ : Q.card ≤ i.val := by simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf
  omega
def Triangle (t : ℕ) : Finset (ℕ×ℕ) :=
  FerrersLocal3.support t (fun i=>Finset.range (t-i))
theorem tri_mem {t : ℕ} {x : ℕ×ℕ} : x∈Triangle t ↔ x.1+x.2 < t := by
  rw [Triangle,FerrersLocal3.mem_support,Finset.mem_range]
  omega
theorem tri_card_small {t : ℕ} (ht : 2 ≤ t) (ht' : t ≤ 3) :
    (Triangle t).card=t*(t+1)/2 := by interval_cases t <;> decide
theorem tri_four_rows {t : ℕ} (ht : 4 ≤ t) :
    4*t-6 ≤ (Triangle t).card := by
  classical
  let A := (Finset.range 4).biUnion fun i=>(Finset.range (t-i)).image (Prod.mk i)
  have hsub : A⊆Triangle t := by
    intro x hx
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    apply tri_mem.mpr
    have H := Finset.mem_range.mp hi
    have H' := Finset.mem_range.mp hj
    omega
  have hD : (↑(Finset.range 4) : Set ℕ).PairwiseDisjoint (fun i=>(Finset.range (t-i)).image (Prod.mk i)) := by
    intro i hi j hj hne
    change Disjoint ((Finset.range (t-i)).image (Prod.mk i)) ((Finset.range (t-j)).image (Prod.mk j))
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg Prod.fst he).symm
  have hA : A.card=4*t-6 := by
    unfold A
    rw [Finset.card_biUnion hD]
    have H (i : ℕ) : ((Finset.range (t-i)).image (Prod.mk i)).card=t-i := by
      rw [Finset.card_image_of_injective _ (fun x y h=>congrArg Prod.snd h),Finset.card_range]
    simp_rw [H]
    norm_num [Finset.sum_range_succ] <;> omega
  exact hA.symm ▸ Finset.card_le_card hsub
def Spaced {h : ℕ} (W : Finset (Fin h×Fin h)) : Prop :=
  ∀ x∈W,∀ y∈W,x ≠ y → 
    (x.1.val+1 < y.1.val ∨ y.1.val+1 < x.1.val) ∧
    (x.2.val+1 < y.2.val ∨ y.2.val+1 < x.2.val)
def Allowed (h : ℕ) (W : Finset (Fin h×Fin h)) : Finset (Fin h×Fin h) :=
  Finset.univ.filter fun x=>x.1.val+x.2.val < h ∧ x∉W
end FerrersTriangle2

namespace FerrersTriangle2
open Classical FerrersFirst4
theorem triangle_residual_cut (h : ℕ) (W : Finset (Fin h×Fin h)) (hW : Spaced W)
    (R C : Finset (Fin h)) :
    2*h-2 ≤ 2*(R.card+C.card)+(Finset.univ.filter fun z : Allowed h W=>z.val.1∉R ∧ z.val.2∉C).card := by
  classical
  by_cases he : h-1 ≤ R.card+C.card
  · omega
  let t := h-R.card-C.card
  have ht : 2 ≤ t := by omega
  have hr : R.card ≤ h := by simpa using Finset.card_le_univ R
  have hc : C.card ≤ h := by simpa using Finset.card_le_univ C
  let u (i : Fin t) : Fin h := compAt R ⟨i.val,by have := i.isLt;omega⟩
  let v (i : Fin t) : Fin h := compAt C ⟨i.val,by have := i.isLt;omega⟩
  have hu (i : Fin t) : (u i).val ≤ R.card+i.val := compAt_bound R _
  have hv (i : Fin t) : (v i).val ≤ C.card+i.val := compAt_bound C _
  have huMem (i : Fin t) : u i∉R := compAt_mem R _
  have hvMem (i : Fin t) : v i∉C := compAt_mem C _
  have huMono : StrictMono u := by intro i j hh;exact (compAt R).strictMono hh
  have hvMono : StrictMono v := by intro i j hh;exact (compAt C).strictMono hh
  let A := Triangle t
  let ri (x : A) : Fin t := ⟨x.val.1,by have := tri_mem.mp x.property;omega⟩
  let ci (x : A) : Fin t := ⟨x.val.2,by have := tri_mem.mp x.property;omega⟩
  let f (x : A) : Fin h×Fin h := (u (ri x),v (ci x))
  have hf : Function.Injective f := by
    intro x y he
    have H1 := huMono.injective (congrArg Prod.fst he)
    have H2 := hvMono.injective (congrArg Prod.snd he)
    exact Subtype.ext (Prod.ext (congrArg Fin.val H1) (congrArg Fin.val H2))
  have htri (x : A) : (f x).1.val+(f x).2.val < h := by
    have H := tri_mem.mp x.property
    have H1 := hu (ri x)
    have H2 := hv (ci x)
    change (u (ri x)).val+(v (ci x)).val < h
    have hri : (ri x).val=x.val.1 := rfl
    have hci : (ci x).val=x.val.2 := rfl
    rw [hri] at H1
    rw [hci] at H2
    omega
  let Bad := (Finset.univ : Finset A).filter fun x=>f x∈W
  let Good := Badᶜ
  let Out := Finset.univ.filter fun x : Allowed h W=>x.val.1∉R ∧ x.val.2∉C
  have hPart : Bad.card+Good.card=A.card := by
    have H := Finset.card_compl Bad
    simp only [Fintype.card_coe] at H
    have hb : Bad.card ≤ A.card := by simpa using Finset.card_le_univ Bad
    change Bad.card+(Badᶜ : Finset A).card=A.card
    omega
  let rb (x : Bad) := ri x.val
  have hrb : Function.Injective rb := by
    intro x y he
    apply Subtype.ext
    apply hf
    by_contra hn
    have H := (hW _ (Finset.mem_filter.mp x.property).2 _ (Finset.mem_filter.mp y.property).2 hn).1
    have hh : (f x.val).1=(f y.val).1 := congrArg u he
    omega
  have hBad : Bad.card ≤ t := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective rb hrb
  let G (x : Good) : Out := by
    have hB := Finset.mem_compl.mp x.property
    have hNot : f x.val∉W := by
      intro hx
      exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    exact ⟨⟨f x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,htri x.val,hNot⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,huMem (ri x.val),hvMem (ci x.val)⟩⟩
  have hG : Function.Injective G := by
    intro x y he
    exact Subtype.ext (hf (congrArg (fun z:Out=>z.val.val) he))
  have hGoodOut : Good.card ≤ Out.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective G hG
  change 2*h-2 ≤ 2*(R.card+C.card)+Out.card
  by_cases hbig : 4 ≤ t
  · have H := tri_four_rows hbig
    change 4*t-6 ≤ A.card at H
    omega
  · have ht3 : t ≤ 3 := by omega
    have hA := tri_card_small ht ht3
    change A.card=t*(t+1)/2 at hA
    by_contra! hfail
    have hB : Bad.card=t := by
      have hsmall : t=2 ∨ t=3 := by omega
      rcases hsmall with hsmall|hsmall <;> rw [hsmall] at hA <;> norm_num at hA <;> omega
    have hrbSurj : Function.Surjective rb := ((Fintype.bijective_iff_injective_and_card rb).mpr
      ⟨hrb,by simpa only [Fintype.card_coe,Fintype.card_fin] using hB⟩).2
    have hSep (i j : Fin t) (hij : i < j) : (u i).val+2 ≤ (u j).val := by
      obtain ⟨x,hx⟩ := hrbSurj i
      obtain ⟨y,hy⟩ := hrbSurj j
      have hxy : f x.val ≠ f y.val := by
        intro he
        have hxy' := hf he
        have hh : rb x=rb y := congrArg ri hxy'
        rw [hx,hy] at hh
        exact (ne_of_lt hij) hh
      have H := (hW _ (Finset.mem_filter.mp x.property).2 _ (Finset.mem_filter.mp y.property).2 hxy).1
      change ((u (rb x)).val+1 < (u (rb y)).val ∨ (u (rb y)).val+1 < (u (rb x)).val) at H
      rw [hx,hy] at H
      have H' := huMono hij
      omega
    let i0 : Fin t := ⟨0,by omega⟩
    have Hlin (j : ℕ) (hj : j < t) :
        (u i0).val+2*j ≤ (u ⟨j,hj⟩).val := by
      induction j with
      | zero => simp [i0]
      | succ j ih =>
        have hj' : j < t := by omega
        have H := hSep ⟨j,hj'⟩ ⟨j+1,hj⟩ (by exact Nat.lt_succ_self _)
        have H' := ih hj'
        omega
    have H1 := Hlin (t-1) (by omega)
    have H2 := hu ⟨t-1,by omega⟩
    have hr0 : (u i0).val+(t-1) ≤ R.card := by omega
    have hve : t < h-C.card := by omega
    let ve := compAt C ⟨t,hve⟩
    have hvE : ve.val ≤ C.card+t := compAt_bound C _
    have hvEM : ve∉C := compAt_mem C _
    let z : Fin h×Fin h := (u i0,ve)
    have hzT : z.1.val+z.2.val < h := by dsimp [z];omega
    obtain ⟨x,hx⟩ := hrbSurj i0
    have hzW : z∉W := by
      intro hz
      have hEx : f x.val=z := by
        by_contra hn
        have H := (hW _ (Finset.mem_filter.mp x.property).2 _ hz hn).1
        change ((u (rb x)).val+1 < (u i0).val ∨ (u i0).val+1 < (u (rb x)).val) at H
        rw [hx] at H
        omega
      have heq : v (ci x.val)=ve := congrArg Prod.snd hEx
      have H := (compAt C).injective heq
      have hh := congrArg Fin.val H
      change (ci x.val).val=t at hh
      have := (ci x.val).isLt
      omega
    let ze : Out := ⟨⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzT,hzW⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,huMem i0,hvEM⟩⟩
    have hExtra (x : Good) : G x ≠ ze := by
      intro he
      have he' : v (ci x.val)=ve := congrArg (fun x:Out=>x.val.val.2) he
      have H := (compAt C).injective he'
      have hh := congrArg Fin.val H
      change (ci x.val).val=t at hh
      have := (ci x.val).isLt
      omega
    let enc : Option Good → Out := fun x=>match x with | none=>ze | some y=>G y
    have henc : Function.Injective enc := by
      intro x y he
      rcases x with _|x <;> rcases y with _|y
      · rfl
      · exact (hExtra y he.symm).elim
      · exact (hExtra x he).elim
      · exact congrArg some (hG he)
    have hcard := Fintype.card_le_of_injective enc henc
    simp only [Fintype.card_option,Fintype.card_coe] at hcard
    have hsmall : t=2 ∨ t=3 := by omega
    rcases hsmall with hsmall|hsmall <;> rw [hsmall] at hA <;> norm_num at hA <;> omega
end FerrersTriangle2

namespace FerrersFirst4
open Classical FerrersTriangle2
theorem residual_two (D : YoungDiagram) (hk : 3 ≤ mainK D)
    (h2 : alpha D 2=2*mainK D) :
    ∃ G : Finset D.cells,NatCap D G 2 ∧ 2*(mainK D-1)-2 ≤ G.card ∧
      Disjoint G (diagSet D (mainK D-1)∪shiftedDiag D 1 (by decide)) := by
  classical
  let k := mainK D
  let h := k-1
  let I := Fin ((missRows D).card-1)
  let a (p : I) := missAt D 1 p 0 (by decide)
  let b (p : I) := missAt D 1 p 1 (by decide)
  have hg (p : I) : a p+2 ≤ b p := pair_gap2 D h2
    (missAt_lt D 1 p (by decide) (by decide) (by decide))
    (missAt_bound D 1 p 1 (by decide)) (missAt_gap D 1 p 0 (by decide)) (missAt_gap D 1 p 1 (by decide))
  let w (p : I) : Fin h×Fin h := (⟨a p,by have := hg p;have Hb : b p≤k := missAt_bound D 1 p 1 (by decide);omega⟩,
    ⟨k-b p,by have := hg p;omega⟩)
  let W := Finset.univ.image w
  have hW : Spaced W := by
    intro x hx y hy hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun he=>hn (congrArg w he)
    rcases lt_or_gt_of_ne hpq with ho|ho
    · have hA : a p < a q := (missOrder D).strictMono (by exact ho)
      have hB : b p < b q := (missOrder D).strictMono (by change p.val+1 < q.val+1; exact Nat.add_lt_add_right (show p.val<q.val from ho) 1)
      have H1 := pair_gap2 D h2 hA (missAt_bound D 1 q 0 (by decide))
        (missAt_gap D 1 p 0 (by decide)) (missAt_gap D 1 q 0 (by decide))
      have H2 := pair_gap2 D h2 hB (missAt_bound D 1 q 1 (by decide))
        (missAt_gap D 1 p 1 (by decide)) (missAt_gap D 1 q 1 (by decide))
      change (a p+1 < a q ∨ a q+1 < a p) ∧ (k-b p+1 < k-b q ∨ k-b q+1 < k-b p)
      have H3 : b q≤k := missAt_bound D 1 q 1 (by decide)
      omega
    · have hA : a q < a p := (missOrder D).strictMono (by exact ho)
      have hB : b q < b p := (missOrder D).strictMono (by change q.val+1 < p.val+1; exact Nat.add_lt_add_right (show q.val<p.val from ho) 1)
      have H1 := pair_gap2 D h2 hA (missAt_bound D 1 p 0 (by decide))
        (missAt_gap D 1 q 0 (by decide)) (missAt_gap D 1 p 0 (by decide))
      have H2 := pair_gap2 D h2 hB (missAt_bound D 1 p 1 (by decide))
        (missAt_gap D 1 q 1 (by decide)) (missAt_gap D 1 p 1 (by decide))
      change (a p+1 < a q ∨ a q+1 < a p) ∧ (k-b p+1 < k-b q ∨ k-b q+1 < k-b p)
      have H3 : b p≤k := missAt_bound D 1 p 1 (by decide)
      omega
  obtain ⟨S,hS,hcard⟩ := FerrersGeneric.factor (Allowed h W) h (fun x=>x.val.1) (fun x=>x.val.2)
    2 (2*h-2) (fun R C=>triangle_residual_cut h W hW R C)
  let f (z : Allowed h W) : D.cells :=
    ⟨(z.val.1.val,z.val.2.val),below_main D (by have := (Finset.mem_filter.mp z.property).2.1;omega)⟩
  let G := S.image f
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun z:D.cells=>z.val.1) he))
      (Fin.ext (congrArg (fun z:D.cells=>z.val.2) he)))
  have hG : G.card=S.card := Finset.card_image_of_injective _ hf
  refine ⟨G,?_,hG.symm ▸ hcard,?_⟩
  · constructor
    · intro i
      by_cases hi : i < h
      · let j : Fin h := ⟨i,hi⟩
        have hsub : (G.filter fun x=>x.val.1=i)⊆(S.filter fun z=>z.val.1=j).image f := by
          intro x hx
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
          exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,Fin.ext (Finset.mem_filter.mp hx).2⟩,rfl⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (hS.1 j))
      · have he : G.filter (fun x=>x.val.1=i)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
          have H := z.val.1.isLt
          have H' := (Finset.mem_filter.mp hx).2
          change z.val.1.val=i at H'
          omega
        simp [he]
    · intro j
      by_cases hj : j < h
      · let i : Fin h := ⟨j,hj⟩
        have hsub : (G.filter fun x=>x.val.2=j)⊆(S.filter fun z=>z.val.2=i).image f := by
          intro x hx
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
          exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,Fin.ext (Finset.mem_filter.mp hx).2⟩,rfl⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (hS.2 i))
      · have he : G.filter (fun x=>x.val.2=j)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
          have H := z.val.2.isLt
          have H' := (Finset.mem_filter.mp hx).2
          change z.val.2.val=j at H'
          omega
        simp [he]
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have H := (Finset.mem_filter.mp z.property).2
    rcases Finset.mem_union.mp hy with hy|hy
    · have H' := (Finset.mem_filter.mp hy).2
      change z.val.1.val+z.val.2.val=k-1 at H'
      omega
    · rcases Finset.mem_union.mp hy with hy|hy
      · have H' := (Finset.mem_filter.mp hy).2
        change z.val.1.val+z.val.2.val=k at H'
        omega
      · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hy
        have hR : a p=z.val.1.val := congrArg (fun x:D.cells=>x.val.1) he
        have hC : k-b p=z.val.2.val := congrArg (fun x:D.cells=>x.val.2) he
        exact H.2 (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,Prod.ext (Fin.ext hR) (Fin.ext hC)⟩)
theorem best_four_02 (D : YoungDiagram) (hk : 3 ≤ mainK D)
    (h2 : alpha D 2=2*mainK D) (h3 : alpha D 3=3*mainK D-2) (h4 : alpha D 4=4*mainK D-4) :
    ∃ F : Fin 4  →  Finset D.cells,BestFamily F := by
  let A := diagSet D (mainK D-1)
  let B := shiftedDiag D 1 (by decide)
  have hgap (p : Fin ((missRows D).card-1)) :
      missAt D 1 p 0 (by decide)+2 ≤ missAt D 1 p 1 (by decide) :=
    pair_gap2 D h2 (missAt_lt D 1 p (by decide) (by decide) (by decide))
      (missAt_bound D 1 p 1 (by decide)) (missAt_gap D 1 p 0 (by decide)) (missAt_gap D 1 p 1 (by decide))
  have hAB : Disjoint A B := (shiftedDiag_disjoint D 1 (by decide) (i:=mainK D-1) (t:=2) (by omega) (by omega) hgap).symm
  have hA := diag_full_card D (mainK D-1) (by omega)
  have hB := shiftedDiag_card D 1 (by decide) (miss_card_pos D)
  obtain ⟨G,hGc,hG,hdis⟩ := residual_two D hk h2
  obtain ⟨F,hF,hSize,hsub⟩ := family_of_degreeCap_sub (natCap_degree hGc)
  have hdA (i : Fin 2) : Disjoint A (F i) := (hdis.mono (hsub i) Finset.subset_union_left).symm
  have hdB (i : Fin 2) : Disjoint B (F i) := (hdis.mono (hsub i) Finset.subset_union_right).symm
  have hsum : (F 0).card+(F 1).card=G.card := by simpa [familySize,Fin.sum_univ_succ] using hSize
  have hMax (i : Fin 2) : (F i).card ≤ mainK D-2 := by
    have H := size_le_alpha (goodTriple (diag_stable D (mainK D-1)) (shiftedDiag_stable D _ _)
      (hF.1 i) hAB (hdA i) (hdB i))
    simp [familySize,Fin.sum_univ_succ] at H
    omega
  refine ⟨![A,B,F 0,F 1],bestQuad (diag_stable D _) (shiftedDiag_stable D _ _) (hF.1 0) (hF.1 1)
    hAB (hdA 0) (hdA 1) (hdB 0) (hdB 1) (hF.2 0 1 (by decide)) ?_ ?_ ?_ ?_⟩
  all_goals
    try dsimp [A,B]
    try rw [alpha_one]
    have H0 := hMax 0
    have H1 := hMax 1
    omega
theorem best_four_all (D : YoungDiagram) : ∃ F : Fin 4 → Finset D.cells,BestFamily F := by
  by_cases h : alpha D 4=alpha D 3+(mainK D-3) ∨ alpha D 4>alpha D 3+(mainK D-2)
  · exact best_four_easy D h
  · obtain ⟨hk,H⟩ := hard_cases D h
    rcases H with ⟨h2,h3,h4⟩|⟨h2,h3,h4⟩|⟨h2,h3,h4⟩|⟨h2,h3,h4⟩|⟨h2,h3,h4⟩
    · exact best_four_00 D hk h2 h3 h4
    · exact best_four_01 D hk h2 h3 h4
    · exact best_four_02 D hk h2 h3 h4
    · exact best_four_11 D hk h2 h3 h4
    · exact best_four_12 D hk h2 h3 h4
end FerrersFirst4

namespace FerrersFirst4
theorem pCount_set {D : YoungDiagram} (c : D.cells → ℕ) (n : ℕ) :
    pCount c n = ({x : D.cells | c x < n}:Set D.cells).ncard := by
  classical
  unfold pCount
  have he : (↑(Finset.univ.filter (fun x : D.cells=>c x < n)):Set D.cells)={x | c x < n} := by
    ext x
    simp
  rw [←he,Set.ncard_coe_finset]
end FerrersFirst4

theorem OMA.solution : OMA.R_mo_203962_R2.H1 := by
  intro D _ _ _
  obtain ⟨F,hF⟩ := FerrersFirst4.best_four_all D
  obtain ⟨c,hc,hopt⟩ := FerrersFirst4.best_completes hF
  refine ⟨c,hc,?_⟩
  intro other ho rank hr
  have H := hopt other ho rank hr
  simpa only [FerrersFirst4.pCount_set,OMA.S_mo_203962.prefixCount] using H

