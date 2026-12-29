import OMAReductions.R_oeis_a371823_R2

-- Two placements of the old maximum and the ranks of newly created parents.
-- Credit: @qtyan0721 with OpenAI Codex. The peak deletion argument is adapted from
-- our first doubling reduction, using R2 and the pattern model from R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/205871 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373851 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385019 (via LTS Wiki)
-- Thanks to @bdharris26 for R1.

namespace OMA.R_oeis_a371823_R2_H2_R2
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2 Finset

-- Remove m from the current row. X is the resulting deck, Y the current
-- deck and Z the deck when the maximum is placed at the proposed cut.
-- W counts attainable cut ranks of parents in Y outside X. Thus
-- W.card minus the number of these parents is their rank surplus.
-- The exponent in B counts positions outside the two cuts in the
-- shorter row. A mask marking the same rank at both cuts uses only
-- those positions. Different masks can also yield common types.

/-- Find a competing placement whose shortfall from twice the shorter
score, plus the outside mask budget, fits in half the rank surplus. -/
def H1 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∃ a b : List ℕ, row m = a++b ∧
    let l := a.filter (· < m)
    let r := b.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++b).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ b.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let B := 2 ^ ((l++r).length - Nat.dist l.length ((a++b).idxOf m))
    4 * X.card + 2 * B + (Y \ X).card ≤ 2 * Z.card + W.card

/-- At every cut only the overlap beyond the shorter deck is charged.
Allow the outside masks plus half the rank surplus for this overlap. -/
def H2 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∀ a b : List ℕ, row m = a++b →
    let l := a.filter (· < m)
    let r := b.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++b).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ b.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let B := 2 ^ ((l++r).length - Nat.dist l.length ((a++b).idxOf m))
    2 * (Y ∩ Z).card + (Y \ X).card ≤ 2 * X.card + 2 * B + W.card
theorem get_iff {x y : List ℕ} : SamePattern x y ↔ x.length = y.length ∧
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

/-- Deleting the largest member of an old occurrence leaves only
labels below m. This works both before and after moving the peak. -/
theorem remove_top {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {p u v : List ℕ} {m t : ℕ}
    (low : ∀ x ∈ u++v, x < m+1)
    (bound : ∀ x ∈ p, x ≤ t)
    (hit : F (u++(m+1)::v) ∈ p.sublists.toFinset.image F) :
    F (u++v) ∈ (p.filter (· < t)).sublists.toFinset.image F := by
  obtain ⟨w,hw,ew⟩ := mem_image.mp hit
  obtain ⟨c,d,x,e,_,top,pt⟩ := unpeak low ((hf _ _).mp ew.symm)
  have sub : (c++x::d).Sublist p := by
    rw [← e]
    exact List.mem_sublists.mp (List.mem_toFinset.mp hw)
  have sx := bound x (sub.subset (by simp))
  have s : (c++d).Sublist p := ((List.Sublist.refl (c++d)).middle x).trans sub
  have keep : (c++d).filter (· < t) = c++d := by
    apply List.filter_eq_self.mpr
    intro y hy
    exact decide_eq_true (by have := top y hy; omega)
  have st := s.filter (fun y => decide (y < t))
  rw [keep] at st
  exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr st),((hf _ _).mpr pt).symm⟩

theorem mono_deck (F : List ℕ → List ℕ) {p q : List ℕ} (h : p.Sublist q) :
    p.sublists.toFinset.image F ⊆ q.sublists.toFinset.image F := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨s,List.mem_toFinset.mpr (List.mem_sublists.mpr
    ((List.mem_sublists.mp (List.mem_toFinset.mp hs)).trans h)),rfl⟩

/-- For arbitrary lists bounded by m, one extension contains both
old decks and a disjoint copy of all marked new parents. -/
theorem transfer {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {m : ℕ} {a b : List ℕ} (hi : ∀ x ∈ a++b, x ≤ m) :
    let l := a.filter (· < m)
    let r := b.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++b).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ b.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    (Y ∪ Z).card + W.card ≤ ((a++(m+1)::b).sublists.toFinset.image F).card := by
  intro l r X Y Z S W
  let N := (a++(m+1)::b).sublists.toFinset.image F
  let P := S.filter fun p => F (p.1++p.2) ∉ X
  let code := fun p : List ℕ × List ℕ => (F (p.1++p.2), p.1.length)
  let peak := fun p : List ℕ × List ℕ => F (p.1++(m+1)::p.2)
  have ha : l.Sublist a := List.filter_sublist
  have hb : r.Sublist b := List.filter_sublist
  have inc : Y ∪ Z ⊆ N := union_subset
    (mono_deck F ((List.Sublist.refl (a++b)).middle (m+1)))
    (mono_deck F (ha.append (hb.cons_cons (m+1))))
  have low (p : List ℕ × List ℕ) (hp : p ∈ P) : ∀ x ∈ p.1++p.2, x < m+1 := by
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
    have h := (List.mem_sublists.mp (List.mem_toFinset.mp hu)).append
      (List.mem_sublists.mp (List.mem_toFinset.mp hv))
    exact fun x hx => Nat.lt_succ_of_le (hi x (h.subset hx))
  have hZ : ∀ x ∈ l++(m+1)::r, x ≤ m+1 := by
    intro x hx
    have hx' := (ha.append (hb.cons_cons (m+1))).subset hx
    rcases List.mem_append.mp hx' with h | h
    · exact Nat.le_succ_of_le (hi x (List.mem_append_left _ h))
    · rcases List.mem_cons.mp h with e | h
      · exact e.le
      · exact Nat.le_succ_of_le (hi x (List.mem_append_right _ h))
  have cut : (l++(m+1)::r).filter (· < m+1) = l++r := by
    have eq (p : List ℕ) : (p.filter (· < m)).filter (· < m+1) = p.filter (· < m) := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true (List.mem_filter.mp hx).2))
    simp only [List.filter_append,List.filter_cons,lt_self_iff_false,decide_false,
      Bool.false_eq_true,if_false,l,r,eq]
  have incl : P.image peak ⊆ N \ (Y ∪ Z) := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hs,no⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hs
    have h := (List.mem_sublists.mp (List.mem_toFinset.mp hu)).append
      ((List.mem_sublists.mp (List.mem_toFinset.mp hv)).cons_cons (m+1))
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr h),rfl⟩,?_⟩
    intro hit
    apply no
    rcases mem_union.mp hit with e | e
    · have hx := remove_top hf (low p hp) hi e
      rw [List.filter_append] at hx
      exact hx
    · have hx := remove_top hf (low p hp) hZ e
      rw [cut] at hx
      exact hx
  have marked : W.card ≤ (P.image peak).card := by
    have rep : ∀ y ∈ W, ∃ p ∈ P, code p = y := fun _ hy => mem_image.mp hy
    choose f h e using rep
    refine card_le_card_of_injOn (fun y => if hy : y ∈ W then peak (f y hy) else []) ?_ ?_
    · intro y hy
      have hy' : y ∈ W := hy
      simp only [dif_pos hy']
      exact mem_image_of_mem peak (h y hy)
    · intro x hx y hy he
      have hx' : x ∈ W := hx
      have hy' : y ∈ W := hy
      simp only [dif_pos hx',dif_pos hy'] at he
      obtain ⟨pt,lc⟩ := peak_erase (low _ (h x hx)) (low _ (h y hy)) ((hf _ _).mp he)
      exact (e x hx).symm.trans ((Prod.ext ((hf _ _).mpr pt) lc).trans (e y hy))
  have h := marked.trans (card_le_card incl)
  exact (Nat.add_le_add_left h _).trans_eq (by rw [Nat.add_comm,card_sdiff_add_card_eq_card inc])

theorem main : H1 → H2 → OMA.R_oeis_a371823_R2.H2 := by
  intro h1 h2 m hm
  obtain ⟨F,form,back,_,score⟩ := pattern_model
  have hf : ∀ x y, F x = F y ↔ SamePattern x y := fun _ _ => ⟨back,form⟩
  obtain ⟨a,b,eq,gain⟩ := h1 F hf m hm
  have cost := h2 F hf m hm a b eq
  have hp := row_perm m
  rw [eq] at hp
  have hi : ∀ x ∈ a++b, x ≤ m := fun x hx => (hp.2.2 x hx).2
  have bound := transfer hf hi
  let l := a.filter (· < m)
  let r := b.filter (· < m)
  let X := (l++r).sublists.toFinset.image F
  let Y := (a++b).sublists.toFinset.image F
  let Z := (l++(m+1)::r).sublists.toFinset.image F
  have sub : X ⊆ Y := mono_deck F
    ((show l.Sublist a from List.filter_sublist).append (show r.Sublist b from List.filter_sublist))
  have base := card_sdiff_add_card_eq_card sub
  have total := card_union_add_card_inter Y Z
  have nd := List.nodup_cons.mpr ⟨show m+1 ∉ a++b from fun h =>
    Nat.not_succ_le_self m (hi _ h),hp.2.1⟩
  have hn : (a++(m+1)::b).Nodup :=
    (List.perm_middle (a:=m+1) (l₁:=a) (l₂:=b)).nodup_iff.mpr nd
  have cut : insertAt a.length (m+1) (a++b) = a++(m+1)::b := by
    simp only [insertAt,List.take_left,List.drop_left]
  rw [eq]
  refine ⟨a++(m+1)::b,List.mem_flatMap.mpr ⟨a.length,List.mem_range.mpr (by simp),
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by rw [cut]; simp),by simp; exact cut⟩⟩,?_⟩
  rw [score _ hp.2.1,score _ hn]
  dsimp only [X,Y,Z,l,r] at base total
  dsimp only at gain cost bound
  omega

end OMA.R_oeis_a371823_R2_H2_R2
