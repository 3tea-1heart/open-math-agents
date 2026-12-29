import OMAReductions.R_oeis_a371823_R2

-- An old-row criterion for doubling, by qtyan0721 with OpenAI Codex.
-- Based on the pattern model in R2 after the R1 work by bdharris26.
-- The rank and crossing arguments adapt our previously posted lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373851 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/cfbf6d38840526c465e7 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/2aa5e025d7e471357196 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/822b913c49e6facf3e19 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/162e467e6e69b8c222a6 (via LTS Wiki)

namespace OMA.R_oeis_a371823_R2_H2_R1
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2 Finset
open scoped Classical

-- Cut a | b. For each old occurrence delete its largest entry x.
-- R t i j records the remaining type t, the old position i of x
-- and the number j of remaining entries to the left of the cut.
-- Two distinct attainable cut ranks without outgoing moves pay
-- one extra unit. A loop is a move that preserves its rank.
/-- Find a cut where parents with two open ranks outnumber loop
parents by at least a quarter. Only sublists of the old row occur. -/
def H1 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
  ∀ m : ℕ, 32 ≤ m → ∃ a b : List ℕ, row m = a++b ∧
    let D := (a++b).sublists.toFinset.image F
    let R := fun (t : List ℕ) (i j : ℕ) =>
      ∃ u v x l r, (u ++ x::v).Sublist (a++b) ∧ (∀ y ∈ u++v, y < x) ∧
        F (u++v) = t ∧ u.length = i ∧ u++v = l++r ∧
        l.Sublist a ∧ r.Sublist b ∧ l.length = j
    let A := fun (t : List ℕ) (i : ℕ) =>
      ∃ l r, l.Sublist a ∧ r.Sublist b ∧ F (l++r) = t ∧ l.length = i
    let L := D.filter fun t => ∃ i, R t i i
    let T := @Finset.filter (List ℕ) (fun t : List ℕ =>
      ∃ i j : ℕ, i < j ∧ A t i ∧ A t j ∧ (¬ ∃ k : ℕ, R t i k) ∧ (¬ ∃ k : ℕ, R t j k)) (fun _ => Classical.propDecidable _) D
    5 * L.card ≤ 4 * T.card

/-- Uniform bound on the exceptional, loop-free parents with two
opposing moves that each reach or pass the other's starting point.
There is no test for free ranks or for complete blockage here. -/
def H2 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
  ∀ m : ℕ, 32 ≤ m → ∀ a b, row m = a++b →
    let D := (a++b).sublists.toFinset.image F
    let R := fun (t : List ℕ) (i j : ℕ) =>
      ∃ u v x l r, (u ++ x::v).Sublist (a++b) ∧ (∀ y ∈ u++v, y < x) ∧
        F (u++v) = t ∧ u.length = i ∧ u++v = l++r ∧
        l.Sublist a ∧ r.Sublist b ∧ l.length = j
    let L := D.filter fun t => ∃ i, R t i i
    let Z := D.filter fun t =>
      (¬ ∃ i, R t i i) ∧ ∃ i j u v : ℕ, i < j ∧ j ≤ u ∧ v ≤ i ∧ R t i u ∧ R t j v
    4 * Z.card ≤ L.card

/-- Every point has an outgoing edge. Then some edge is a loop, or two
edges from consecutive *attainable* points cross in opposite directions. -/
theorem discrete (A : Finset ℕ) (E : ℕ → ℕ → Prop) (hn : A.Nonempty)
    (out : ∀ i ∈ A, ∃ j ∈ A, E i j) :
    (∃ i ∈ A, E i i) ∨
    ∃ i ∈ A, ∃ j ∈ A, i < j ∧ (∀ k ∈ A, i < k → j ≤ k) ∧
      (∃ u ∈ A, j ≤ u ∧ E i u) ∧ (∃ v ∈ A, v ≤ i ∧ E j v) := by
  classical
  by_cases h : ∃ i ∈ A, E i i
  · exact Or.inl h
  right
  have ne (i) (hi : i ∈ A) (j) (e : E i j) : i ≠ j := by
    rintro rfl
    exact h ⟨i,hi,e⟩
  let L := A.filter (fun i => ∃ k ∈ A, i < k ∧ E i k)
  have hl : L.Nonempty := by
    obtain ⟨u,hu,e⟩ := out _ (min'_mem A hn)
    exact ⟨_,mem_filter.mpr ⟨min'_mem A hn, u,hu,
      lt_of_le_of_ne (min'_le A u hu) (ne _ (min'_mem A hn) u e),e⟩⟩
  let i := L.max' hl
  have hi : i ∈ L := max'_mem L hl
  obtain ⟨ia,u,hu,iu,eu⟩ := mem_filter.mp hi
  let R := A.filter (i < ·)
  have hr : R.Nonempty := ⟨u,mem_filter.mpr ⟨hu,iu⟩⟩
  let j := R.min' hr
  obtain ⟨ja,ij⟩ := mem_filter.mp (show j ∈ R from min'_mem R hr)
  have gap (k) (hk : k ∈ A) (h : i < k) : j ≤ k := min'_le R _ (mem_filter.mpr ⟨hk,h⟩)
  obtain ⟨v,hv,ev⟩ := out j ja
  refine ⟨i,ia,j,ja,ij,gap,⟨u,hu,gap u hu iu,eu⟩,⟨v,hv,?_,ev⟩⟩
  by_contra! hv'
  have jv := lt_of_le_of_ne (gap v hv hv') (ne j ja v ev)
  exact ij.not_ge (le_max' L j (mem_filter.mpr ⟨ja,v,hv,jv,ev⟩))

private theorem get_iff {x y : List ℕ} : SamePattern x y ↔ x.length = y.length ∧
    ∀ i j : ℕ, i < x.length → j < x.length →
      (x.getD i 0 < x.getD j 0 ↔ y.getD i 0 < y.getD j 0) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun i j hi hj => ?_⟩
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show i < y.length by omega),
      List.getD_eq_getElem _ _ (show j < y.length by omega)]
    exact h i j hi hj
  · rintro ⟨e,h⟩
    refine ⟨e,fun i j hi hj => ?_⟩
    have v := h i j hi hj
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show i < y.length by omega),
      List.getD_eq_getElem _ _ (show j < y.length by omega)] at v
    exact v

private theorem cut_get (a b : List ℕ) (M i : ℕ) :
    (a ++ M :: b).getD i 0 =
    if i = a.length then M else (a ++ b).getD ((if i < a.length then i else i-1)) 0 := by
  split
  · subst i
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
    rfl
  · split
    · rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),
        show i-a.length = (i-1-a.length)+1 by omega,List.getD_cons_succ]

private theorem lt_off {a b : List ℕ} {M i : ℕ} (h : ∀ v ∈ a ++ b, v < M)
    (hi : i < (a ++ M :: b).length) (hne : i ≠ a.length) :
    (a ++ M :: b).getD i 0 < M := by
  rw [cut_get,if_neg hne]
  simp only [List.length_append,List.length_cons] at hi
  have h' : (if i < a.length then i else i-1) < (a ++ b).length := by
    rw [List.length_append]
    split <;> omega
  rw [List.getD_eq_getElem _ _ h']
  exact h _ (List.getElem_mem h')

theorem peak_erase {a b c d : List ℕ} {M x : ℕ}
    (h : ∀ v ∈ a ++ b, v < M) (h' : ∀ v ∈ c ++ d, v < x) :
    SamePattern (a ++ M :: b) (c ++ x :: d) →
      SamePattern (a ++ b) (c ++ d) ∧ a.length = c.length := by
  rw [get_iff,get_iff]
  simp only [List.length_append,List.length_cons]
  · rintro ⟨e,H⟩
    have eq : a.length = c.length := by
      by_contra hn
      have t := H c.length a.length (by omega) (by omega)
      have l := lt_off (i := c.length) h (by simp; omega) (Ne.symm hn)
      have r := lt_off (i := a.length) h' (by simp; omega) hn
      have p (x y : List ℕ) (w : ℕ) : (x ++ w :: y).getD x.length 0 = w := by simp
      rw [p a b M,p c d x] at t
      exact (not_lt_of_ge r.le) (t.mp l)
    refine ⟨⟨by omega,?_⟩,eq⟩
    intro i j hi hj
    let up := fun (r k : ℕ) => if k < r then k else k+1
    have un (r k : ℕ) : up r k ≠ r ∧ (if up r k < r then up r k else up r k - 1) = k := by
      unfold up
      split_ifs <;> omega
    have z := H (up a.length i) (up a.length j)
      (by unfold up; split <;> omega) (by unfold up; split <;> omega)
    simp only [cut_get,← eq,if_neg (un _ _).1,(un _ _).2] at z
    exact z

theorem unpeak {a b w : List ℕ} {M : ℕ} (hm : ∀ x ∈ a ++ b, x < M)
    (h : SamePattern (a ++ M::b) w) :
    ∃ u v x, w = u ++ x::v ∧ u.length = a.length ∧
      (∀ y ∈ u ++ v, y < x) ∧ SamePattern (a ++ b) (u ++ v) := by
  have hl : a.length < w.length := by
    have e := h.1
    simp only [List.length_append,List.length_cons] at e
    omega
  let u := w.take a.length
  have hu : u.length = a.length := by simp [u,hl.le]
  have ex : ∃ x v, w = u ++ x::v := by
    have e : w = u ++ w.drop a.length := (List.take_append_drop _ _).symm
    cases t : w.drop a.length with
    | nil =>
      rw [t,List.append_nil] at e
      have := congrArg List.length e
      omega
    | cons x v => exact ⟨x,v,by rwa [t] at e⟩
  obtain ⟨x,v,e⟩ := ex
  rw [e] at h
  have hs : ∀ y ∈ u ++ v, y < x := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hy
    let j := if k < u.length then k else k+1
    have hj : j ≠ a.length := by unfold j; split <;> omega
    have hl' := h.1
    have hj' : j < (a ++ M::b).length := by
      rw [hl']
      simp only [List.length_append,List.length_cons] at hk ⊢
      unfold j
      split <;> omega
    have h0 := ((get_iff.mp h).2 j a.length hj' (by simp))
    have eM : (a ++ M::b).getD a.length 0 = M := by rw [cut_get,if_pos rfl]
    rw [eM] at h0
    have t := h0.mp (lt_off hm hj' hj)
    rw [cut_get,if_neg (show j ≠ u.length by omega),cut_get,if_pos hu.symm] at t
    have hjk : (if j < u.length then j else j-1) = k := by
      unfold j
      split_ifs <;> omega
    rwa [hjk,List.getD_eq_getElem _ _ hk] at t
  exact ⟨u,v,x,e,hu,hs,(peak_erase hm hs h).1⟩

/-- Counting disjoint contributions. Parents outside the two loss
families contribute once, and the profit family contributes twice. -/
theorem tally {α : Type} [DecidableEq α] (D N T L Z : Finset α) (W : α → Finset α)
    (st : T ⊆ D) (sl : L ⊆ D) (sz : Z ⊆ D)
    (sub : ∀ t ∈ D, W t ⊆ N)
    (dis : (D : Set α).PairwiseDisjoint W)
    (one : ∀ t ∈ D, t ∉ L → t ∉ Z → (W t).Nonempty)
    (two : ∀ t ∈ T, 1 < (W t).card) :
    D.card + T.card ≤ N.card + L.card + Z.card := by
  classical
  let f := fun (V : Finset α) (x : α) => if x ∈ V then (1:ℕ) else 0
  have eval (V : Finset α) (hv : V ⊆ D) : (∑ x ∈ D, f V x) = V.card := by
    have h : D.filter (· ∈ V) = V := by
      ext x
      exact mem_filter.trans ⟨fun t => t.2,fun e => ⟨hv e,e⟩⟩
    unfold f
    rw [← sum_filter,h]
    simp
  have size : (∑ t ∈ D, (W t).card) ≤ N.card := by
    rw [← card_biUnion dis]
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    exact sub i hi h
  have sum : (∑ t ∈ D, (1 + f T t)) ≤
      ∑ t ∈ D, ((W t).card + f L t + f Z t) := by
    apply sum_le_sum
    intro t ht
    have h1 : t ∉ L → t ∉ Z → 0 < (W t).card :=
      fun u v => card_pos.mpr (one _ ht u v)
    by_cases et : t ∈ T
    · have h2 := two t et
      unfold f
      rw [if_pos et]
      omega
    · unfold f
      rw [if_neg et]
      by_cases el : t ∈ L
      · rw [if_pos el]
        omega
      · by_cases ez : t ∈ Z
        · rw [if_pos ez]
          omega
        · have h := h1 el ez
          omega
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,eval T st,eval L sl,eval Z sz] at sum
  have count : (∑ _t ∈ D, (1:ℕ)) = D.card := by simp
  rw [count] at sum
  omega

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a371823_R2.H2 := by
  classical
  intro h1 h2 m hm
  obtain ⟨F,form,back,_,score⟩ := pattern_model
  have hf : ∀ x y, F x = F y ↔ SamePattern x y := fun _ _ => ⟨back,form⟩
  obtain ⟨a,b,eq,gain⟩ := h1 F hf m hm
  have loss := h2 F hf m hm a b eq
  let D := (a++b).sublists.toFinset.image F
  let R := fun (t : List ℕ) (i j : ℕ) =>
    ∃ u v x l r, (u ++ x::v).Sublist (a++b) ∧ (∀ y ∈ u++v, y < x) ∧
      F (u++v) = t ∧ u.length = i ∧ u++v = l++r ∧
      l.Sublist a ∧ r.Sublist b ∧ l.length = j
  let A := fun (t : List ℕ) (i : ℕ) =>
    ∃ l r, l.Sublist a ∧ r.Sublist b ∧ F (l++r) = t ∧ l.length = i
  let L := D.filter fun t => ∃ i, R t i i
  let T := @Finset.filter (List ℕ) (fun t : List ℕ =>
    ∃ i j : ℕ, i < j ∧ A t i ∧ A t j ∧ (¬ ∃ k : ℕ, R t i k) ∧ (¬ ∃ k : ℕ, R t j k)) (fun _ => Classical.propDecidable _) D
  let Z := D.filter fun t =>
    (¬ ∃ i, R t i i) ∧ ∃ i j u v : ℕ, i < j ∧ j ≤ u ∧ v ≤ i ∧ R t i u ∧ R t j v
  change 5 * L.card ≤ 4 * T.card at gain
  change 4 * Z.card ≤ L.card at loss
  let M := m+1
  let E := (a++M::b).sublists.toFinset.image F
  have hp := row_perm m
  rw [eq] at hp
  have low : ∀ x ∈ a++b, x < M := fun x hx => Nat.lt_succ_of_le (hp.2.2 x hx).2
  have base : D ⊆ E := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨s,List.mem_toFinset.mpr (List.mem_sublists.mpr
      ((List.mem_sublists.mp (List.mem_toFinset.mp hs)).trans
        ((List.Sublist.refl (a++b)).middle M))),rfl⟩
  let Q := fun (t : List ℕ) (i : ℕ) (w : List ℕ) =>
    ∃ u v, u.Sublist a ∧ v.Sublist b ∧ F (u++v) = t ∧ u.length = i ∧ F (u++M::v) = w
  let W := fun t => (E \ D).filter fun w => ∃ i, Q t i w
  have uniq {t t' w : List ℕ} {i j : ℕ} (hi : Q t i w) (hj : Q t' j w) :
      t = t' ∧ i = j := by
    obtain ⟨u,v,hu,hv,rfl,rfl,e⟩ := hi
    obtain ⟨x,y,hx,hy,rfl,rfl,e'⟩ := hj
    obtain ⟨p,l⟩ := peak_erase (fun z hz => low z ((hu.append hv).subset hz))
      (fun z hz => low z ((hx.append hy).subset hz)) (back (e.trans e'.symm))
    exact ⟨form p,l⟩
  have dis : (D : Set (List ℕ)).PairwiseDisjoint W := by
    intro t _ s _ ne
    apply disjoint_left.mpr
    intro w ht hs
    obtain ⟨i,hi⟩ := (mem_filter.mp ht).2
    obtain ⟨j,hj⟩ := (mem_filter.mp hs).2
    exact ne (uniq hi hj).1
  have available {t : List ℕ} {i : ℕ} (hi : A t i) (none : ¬ ∃ j, R t i j) :
      ∃ w ∈ W t, Q t i w := by
    obtain ⟨u,v,hu,hv,e,rfl⟩ := hi
    have q : Q t u.length (F (u++M::v)) := ⟨u,v,hu,hv,e,rfl,rfl⟩
    have yes : F (u++M::v) ∈ E :=
      mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr
        (hu.append (hv.cons_cons M))),rfl⟩
    refine ⟨_,mem_filter.mpr ⟨mem_sdiff.mpr ⟨yes,?_⟩,_,q⟩,q⟩
    intro old
    obtain ⟨w,hw,e'⟩ := mem_image.mp old
    have sub := List.mem_sublists.mp (List.mem_toFinset.mp hw)
    obtain ⟨c,d,x,ew,lc,top,pt⟩ := unpeak (fun z hz => low _ ((hu.append hv).subset hz))
      (back e'.symm)
    have s : (c++x::d).Sublist (a++b) := by rwa [← ew]
    obtain ⟨l,r,lr,hl,hr⟩ := List.sublist_append_iff.mp
      (((List.Sublist.refl (c++d)).middle x).trans s)
    exact none ⟨l.length,c,d,x,l,r,s,top,(form pt).symm.trans e,lc,lr,hl,hr,rfl⟩
  have two : ∀ t ∈ T, 1 < (W t).card := by
    intro t ht
    obtain ⟨_,i,j,lt,hi,hj,ni,nj⟩ := mem_filter.mp ht
    obtain ⟨x,hx,qx⟩ := available hi ni
    obtain ⟨y,hy,qy⟩ := available hj nj
    refine one_lt_card.mpr ⟨x,hx,y,hy,?_⟩
    rintro rfl
    exact lt.ne (uniq qx qy).2
  have one : ∀ t ∈ D, t ∉ L → t ∉ Z → (W t).Nonempty := by
    intro t ht nl nz
    by_contra empty
    let V := (range (a.length+1)).filter (A t)
    have bound {i : ℕ} (h : A t i) : i ∈ V := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
      obtain ⟨u,_,hu,_,_,rfl⟩ := h
      exact Nat.lt_succ_of_le hu.length_le
    have nonempty : V.Nonempty := by
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨u,v,h,hu,hv⟩ := List.sublist_append_iff.mp
        (List.mem_sublists.mp (List.mem_toFinset.mp hs))
      exact ⟨_,bound ⟨u,v,hu,hv,by rw [h],rfl⟩⟩
    have out : ∀ i ∈ V, ∃ j ∈ V, R t i j := by
      intro i hi
      have ex : ∃ j, R t i j := by
        by_contra no
        obtain ⟨w,hw,_⟩ := available (mem_filter.mp hi).2 no
        exact empty ⟨w,hw⟩
      obtain ⟨j,hj⟩ := ex
      refine ⟨j,bound ?_,hj⟩
      obtain ⟨u,v,x,l,r,_,_,f,_,e,hl,hr,len⟩ := hj
      exact ⟨l,r,hl,hr,by rwa [← e],len⟩
    rcases discrete V (R t) nonempty out with ⟨i,_,h⟩ | ⟨i,_,j,_,lt,_,⟨u,_,up,pu⟩,⟨v,_,dn,pv⟩⟩
    · exact nl (mem_filter.mpr ⟨ht,i,h⟩)
    · exact nz (mem_filter.mpr ⟨ht,fun e => nl (mem_filter.mpr ⟨ht,e⟩),i,j,u,v,lt,up,dn,pu,pv⟩)
  have tc := tally D (E \ D) T L Z W (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
    (fun _ _ => filter_subset _ _) dis one two
  have total := card_sdiff_add_card_eq_card base
  have nd := List.nodup_cons.mpr ⟨show M ∉ a++b from fun h => (Nat.lt_irrefl M) (low _ h),hp.2.1⟩
  have hn : (a++M::b).Nodup :=
    (List.perm_middle (a:=M) (l₁:=a) (l₂:=b)).nodup_iff.mpr nd
  have cut : insertAt a.length M (a++b) = a++M::b := by
    simp only [insertAt,List.take_left,List.drop_left]
  rw [eq]
  refine ⟨a++M::b,List.mem_flatMap.mpr ⟨a.length,List.mem_range.mpr (by simp),
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by rw [cut]; simp),by simp; exact cut⟩⟩,?_⟩
  rw [score _ hp.2.1,score _ hn]
  change 2 * D.card ≤ E.card
  omega

end OMA.R_oeis_a371823_R2_H2_R1
