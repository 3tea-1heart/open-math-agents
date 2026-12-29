import OMAReductions.R_mo_509392_R1_H2_R1_H1_R1

-- Credit: @adamtaheri
-- AI assistance: Codex (gpt-6).
-- The directed-layer target is due to @bigdegenenergy and @mariebks.

namespace OMA.R_mo_509392_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_509392
open scoped Classical

/-- Each rejected contour uses a different forbidden vertex. -/
private theorem skipBad (C : ℕ → Finset Cell) (E : Finset Cell) (h f : ℕ)
    (small : E.card ≤ f)
    (apart : ∀ i j, i < j → j ≤ h+f → Disjoint (C i) (C j)) :
    ∃ a : ℕ → ℕ, (∀ i ≤ h, a i ≤ h+f ∧ Disjoint (C (a i)) E) ∧
      ∀ i j, i < j → j ≤ h → a i < a j := by
  let R := Finset.range (h+f+1)
  let good := R.filter fun i => Disjoint (C i) E
  let bad := R.filter fun i => ¬ Disjoint (C i) E
  have witness : ∀ i, ∃ p : Cell, i ∈ bad → p ∈ C i ∧ p ∈ E := by
    intro i
    by_cases hi : i ∈ bad
    · obtain ⟨p,hp,he⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    · exact ⟨(0,0),fun h' => (hi h').elim⟩
  choose w hw using witness
  have cost : bad.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn w (fun i hi => (hw i hi).2)
    intro i hi j hj eq
    have bi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have bj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hwi := (hw i hi).1
    have hwj := (hw j hj).1
    rcases lt_trichotomy i j with l|e|l
    · exact (Finset.disjoint_left.mp (apart i j l (by omega)) hwi (eq.symm ▸ hwj)).elim
    · exact e
    · exact (Finset.disjoint_left.mp (apart j i l (by omega)) hwj (eq ▸ hwi)).elim
  have total : good.card + bad.card = h+f+1 := by
    exact (Finset.card_filter_add_card_filter_not (s := R) (fun i => Disjoint (C i) E)).trans
      (Finset.card_range _)
  let a := fun i : ℕ => if hi : i < good.card then good.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  refine ⟨a,?_,?_⟩
  · intro i hi
    have lt : i < good.card := by omega
    have ha : a i ∈ good := by
      dsimp only [a]
      rw [dif_pos lt]
      exact good.orderEmbOfFin_mem rfl _
    obtain ⟨bi,ok⟩ := Finset.mem_filter.mp ha
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp bi),ok⟩
  · intro i j hij hj
    dsimp only [a]
    rw [dif_pos (show i < good.card by omega), dif_pos (show j < good.card by omega)]
    exact (good.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

/-- Prepending an arc to a simple route may revisit its source. In that case,
keep just the suffix starting there. -/
private theorem extendRoute (d : Cell → Cell → Prop) (A : Set Cell) (D : Finset Cell)
    (p q : Cell) (edge : d p q) (hq : q ∈ A)
    (route : ∃ (b : List Cell) (y : Cell), y ∈ D ∧ (q :: (b ++ [y])).IsChain d ∧
      (q :: b).Nodup ∧ ∀ v ∈ b, v ∈ A) :
    ∃ (b : List Cell) (y : Cell), y ∈ D ∧ (p :: (b ++ [y])).IsChain d ∧
      (p :: b).Nodup ∧ ∀ v ∈ b, v ∈ A := by
  obtain ⟨b,y,hy,hc,hn,hA⟩ := route
  have allA : ∀ v ∈ q :: b, v ∈ A := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | ht
    · exact hq
    · exact hA v ht
  by_cases hp : p ∈ q :: b
  · obtain ⟨u,t,eq⟩ := List.append_of_mem hp
    change ((q :: b) ++ [y]).IsChain d at hc
    rw [eq, List.append_assoc] at hc
    rw [eq] at hn allA
    refine ⟨t,y,hy,hc.right_of_append,(List.nodup_append'.mp hn).2.1,?_⟩
    exact fun v hv => allA v (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
  · exact ⟨q :: b,y,hy,List.isChain_cons_cons.mpr ⟨edge,hc⟩,List.nodup_cons.mpr ⟨hp,hn⟩,allA⟩

/-- Flood the annulus backwards from its inner contour. The reachable set, including
the whole inner region, can only be entered through E or through a successful port.
No simultaneous disjoint routing between successive contours is needed. -/
private theorem portsOfCut (n : ℕ) (d : Cell → Cell → Prop)
    (grid : ∀ p q, d p q → adjacent p q)
    (cuts : ∀ T X : Finset Cell,
      (∀ p ∈ T, 0 < p.1 ∧ p.1+1 < n ∧ 0 < p.2 ∧ p.2+1 < n) →
      n ≤ 16 * (T.image Prod.snd).card →
      (∀ p q, onBoard n p → p ∉ T → q ∈ T → d p q → p ∈ X ∨ q ∈ X) →
      n ≤ 200 * X.card)
    (C I D J E : Finset Cell) (small : 500 * E.card ≤ n)
    (wide : n ≤ 16 * (J.image Prod.snd).card)
    (inside : ∀ p ∈ J, p ∈ I ∧ p ∉ C)
    (outer : ∀ p ∈ I, p ∉ C →
      (0 < p.1 ∧ p.1+1 < n ∧ 0 < p.2 ∧ p.2+1 < n) ∧
      ∀ q, adjacent q p → q ∈ I)
    (inner : ∀ p ∈ J, p ∉ D → ∀ q, adjacent q p → q ∈ J) :
    ∃ P : Finset Cell, (n+399)/400 ≤ P.card ∧ (∀ x ∈ P, x ∈ C) ∧
      ∀ x ∈ P, ∃ (b : List Cell) (y : Cell), y ∈ D ∧
        (x :: (b ++ [y])).IsChain d ∧ b.Nodup ∧
        ∀ v ∈ b, (v ∈ I ∧ v ∉ J ∧ v ∉ E) ∧ v ∉ C := by
  let A : Set Cell := {v | (v ∈ I ∧ v ∉ J ∧ v ∉ E) ∧ v ∉ C}
  let route := fun p : Cell => ∃ (b : List Cell) (y : Cell), y ∈ D ∧
    (p :: (b ++ [y])).IsChain d ∧ (p :: b).Nodup ∧ ∀ v ∈ b, v ∈ A
  let P := C.filter route
  let T := J ∪ I.filter (fun v => v ∈ A ∧ route v)
  have sub : J ⊆ T := Finset.subset_union_left
  have loc : ∀ v ∈ T, v ∈ I ∧ v ∉ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with hj|ha
    · exact inside v hj
    · obtain ⟨hi,hvA,_⟩ := Finset.mem_filter.mp ha
      exact ⟨hi,hvA.2⟩
  have bound : n ≤ 200 * (P ∪ E).card := by
    apply cuts T (P ∪ E)
    · intro p hp
      exact (outer p (loc p hp).1 (loc p hp).2).1
    · exact wide.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.image_mono Prod.snd sub)))
    · intro p q _ hp hq hd
      have hpJ : p ∉ J := fun h => hp (sub h)
      have hpI := (outer q (loc q hq).1 (loc q hq).2).2 p (grid p q hd)
      have ok : route p := by
        rcases Finset.mem_union.mp hq with hj|ha
        · have hD : q ∈ D := by
            by_contra h
            exact hpJ (inner q hj h p (grid p q hd))
          exact ⟨[],q,hD,List.isChain_cons_cons.mpr ⟨hd,by simp⟩,by simp,by simp⟩
        · obtain ⟨_,hqA,run⟩ := Finset.mem_filter.mp ha
          exact extendRoute d A D p q hd hqA run
      left
      by_cases he : p ∈ E
      · exact Finset.mem_union_right _ he
      by_cases hc : p ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc,ok⟩)
      exact (hp (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hpI,⟨⟨hpI,hpJ,he⟩,hc⟩,ok⟩))).elim
  have card := Finset.card_union_le P E
  refine ⟨P,by omega,fun _ h => (Finset.mem_filter.mp h).1,?_⟩
  intro x hx
  obtain ⟨b,y,hy,hc,hn,ha⟩ := (Finset.mem_filter.mp hx).2
  exact ⟨b,y,hy,hc,hn.of_cons,ha⟩

private theorem cut_degree (p : Cell) (S : Finset Cell) :
    (∑ q ∈ S, if adjacent p q then (1 : ℤ) else 0) ≤ 4 ∧
    (0 < p.1 → 0 < p.2 → (∀ q, adjacent p q → q ∈ S) →
      (∑ q ∈ S, if adjacent p q then (1 : ℤ) else 0) = 4) := by
  let a : Cell := (p.1 - 1, p.2)
  let b : Cell := (p.1 + 1, p.2)
  let c : Cell := (p.1, p.2 - 1)
  let d : Cell := (p.1, p.2 + 1)
  let B : Finset Cell := {a, b, c, d}
  let F := S.filter (adjacent p)
  have hsub : F ⊆ B := by
    intro q hq
    have h := (Finset.mem_filter.mp hq).2
    simp only [B, a, b, c, d, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    unfold adjacent at h
    omega
  simp only [Finset.sum_boole]
  constructor
  · have hle : B.card ≤ 4 := by
      have h₁ := Finset.card_insert_le a ({b, c, d} : Finset Cell)
      have h₂ := Finset.card_insert_le b ({c, d} : Finset Cell)
      have h₃ := Finset.card_insert_le c ({d} : Finset Cell)
      have h₄ := Finset.card_singleton d
      unfold B
      omega
    exact_mod_cast (Finset.card_le_card hsub).trans hle
  · intro hp hq hall
    have hrev : B ⊆ F := by
      intro q hq'
      have h : adjacent p q := by
        simp only [B, a, b, c, d, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hq'
        unfold adjacent
        omega
      exact Finset.mem_filter.mpr ⟨hall q h, h⟩
    have ha : a ∉ ({b, c, d} : Finset Cell) := by
      simp only [a,b,c,d,Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      omega
    have hb : b ∉ ({c, d} : Finset Cell) := by
      simp only [b,c,d,Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      omega
    have hc : c ∉ ({d} : Finset Cell) := by
      simp only [c,d,Finset.mem_singleton, Prod.ext_iff]
      omega
    change (F.card : ℤ) = 4
    rw [Finset.Subset.antisymm hsub hrev]
    simp [B, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc]

private theorem cut_perimeter (n : ℕ) (T : Finset Cell)
    (inner : ∀ p ∈ T, 0 < p.1 ∧ p.1+1 < n ∧ 0 < p.2 ∧ p.2+1 < n) :
    2 * ((T.image Prod.snd).card : ℤ) ≤
      ∑ p ∈ T, ∑ q ∈ (Finset.range n ×ˢ Finset.range n) \ T,
        if adjacent p q then (1 : ℤ) else 0 := by
  let U := (Finset.range n ×ˢ Finset.range n) \ T
  let a (p : Cell) : Cell := (p.1 - 1, p.2)
  let b (p : Cell) : Cell := (p.1 + 1, p.2)
  have high : T.image Prod.snd ⊆ (T.filter fun p => a p ∈ U).image Prod.snd := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image (T.filter fun q => q.2 = p.2) Prod.fst
      ⟨p, Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inner v ht
    refine Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨ht,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩,he⟩
    · simp only [a, Finset.mem_product, Finset.mem_range]
      omega
    · intro h
      have hh := hmin (a v) (Finset.mem_filter.mpr ⟨h,he⟩)
      dsimp [a] at hh
      omega
  have low : T.image Prod.snd ⊆ (T.filter fun p => b p ∈ U).image Prod.snd := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image (T.filter fun q => q.2 = p.2) Prod.fst
      ⟨p, Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inner v ht
    refine Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨ht,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩,he⟩
    · simp only [b, Finset.mem_product, Finset.mem_range]
      omega
    · intro h
      have hh := hmax (b v) (Finset.mem_filter.mpr ⟨h,he⟩)
      dsimp [b] at hh
      omega
  calc
    _ ≤ ∑ p ∈ T, ((if a p ∈ U then (1:ℤ) else 0) + (if b p ∈ U then (1:ℤ) else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
      have hu := (Finset.card_le_card high).trans Finset.card_image_le
      have hd := (Finset.card_le_card low).trans Finset.card_image_le
      omega
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpos := (inner p hp).1
      have hi : a p ≠ b p := by
        intro h
        have he := congrArg Prod.fst h
        dsimp [a,b] at he
        omega
      have ha : adjacent p (a p) := by unfold adjacent a; omega
      have hb : adjacent p (b p) := by unfold adjacent b; omega
      rw [← Finset.sum_ite_eq U (a p) (fun _ => (1:ℤ)), ← Finset.sum_ite_eq U (b p) (fun _ => (1:ℤ)),
          ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases h : a p = q
      · subst q
        simp [ha,Ne.symm hi]
      by_cases g : b p = q
      · subst q
        simp [hb,hi]
      simp [h,g]
      split <;> norm_num

/-- Each interior matched cell has zero net flux. Weight its black-to-white
matched edge by 3 and the other white-to-black edges by 1. An uncovered
cell contributes at most 4, and each cut cell can cost at most 16. -/
private theorem cut_bound (n : ℕ) (m : Cell → Cell) (hm : packing n m)
    (few : 100 * ((Finset.range n ×ˢ Finset.range n).filter fun p => m p = p).card ≤ n)
    (T X : Finset Cell)
    (inner : ∀ p ∈ T, 0 < p.1 ∧ p.1+1 < n ∧ 0 < p.2 ∧ p.2+1 < n)
    (width : n ≤ 16 * (T.image Prod.snd).card)
    (cut : ∀ p q, onBoard n p → p ∉ T → q ∈ T →
      (adjacent p q ∧ ((p.1+p.2)%2 = 0 → m p = q) ∧ (¬ (q.1+q.2)%2 = 0 → m q = p)) →
      p ∈ X ∨ q ∈ X) : n ≤ 200 * X.card := by
  let S : Finset Cell := Finset.range n ×ˢ Finset.range n
  let U := S \ T
  have hS (p : Cell) : p ∈ S ↔ onBoard n p := by simp [S, onBoard]
  have hT : T ⊆ S := by
    intro p hp
    obtain ⟨_,h₁,_,h₂⟩ := inner p hp
    exact (hS p).mpr ⟨by omega,by omega⟩
  let w (p q : Cell) : ℤ := if adjacent p q then 1 else 0
  let e (p q : Cell) : ℤ := if m p = q then w p q else 0
  let f (p q : Cell) : ℤ :=
    if (p.1+p.2)%2 = 0 then 4 * e p q - w p q else w p q - 4 * e p q
  let fee (p q : Cell) : ℤ := if p ∈ X then 4 * w p q else 0
  have sym (p q : Cell) : adjacent p q ↔ adjacent q p := by unfold adjacent; omega
  have inv (p q : Cell) (hp : p ∈ S) (hq : q ∈ S) : m q = p ↔ m p = q := by
    constructor
    · intro h
      rw [← h]
      exact (hm q ((hS q).mp hq)).2.1
    · intro h
      rw [← h]
      exact (hm p ((hS p).mp hp)).2.1
  have flip (p q : Cell) (ha : adjacent p q) :
      (q.1+q.2)%2 = 0 ↔ ¬ (p.1+p.2)%2 = 0 := by unfold adjacent at ha; omega
  have skew (p q : Cell) (hp : p ∈ S) (hq : q ∈ S) : f q p = -f p q := by
    by_cases ha : adjacent p q
    · have hw : w q p = w p q := by simp only [w, ← sym p q]
      have he : e q p = e p q := by simp only [e, inv p q hp hq, hw]
      simp only [f, flip p q ha, he, hw]
      split_ifs <;> omega
    · have hb := (sym p q).not.mp ha
      simp [f,e,w,ha,hb]
  have cancel : (∑ p ∈ T, ∑ q ∈ T, f p q) = 0 := by
    have hh : (∑ p ∈ T, ∑ q ∈ T, f p q) = -(∑ p ∈ T, ∑ q ∈ T, f p q) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q hq => skew p q (hT hp) (hT hq)
    omega
  have div (p : Cell) (hp : p ∈ T) :
      (∑ q ∈ S, f p q) ≤ 4 * (if m p = p then (1 : ℤ) else 0) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inner p hp
    have deg : (∑ q ∈ S, w p q) = 4 := by
      refine (cut_degree p S).2 h₁ h₃ fun q ha => (hS q).mpr ?_
      unfold adjacent at ha
      unfold onBoard
      omega
    obtain ⟨hmem,_,hadj⟩ := hm p ((hS p).mp (hT hp))
    have pair : (∑ q ∈ S, e p q) = w p (m p) :=
      Finset.sum_ite_eq_of_mem S (m p) (w p) ((hS _).mpr hmem)
    have matched : w p (m p) = (if m p = p then 0 else 1) := by
      rcases hadj with h | h
      · have na : ¬ adjacent p p := by unfold adjacent; omega
        simp [w,h,na]
      · have ne : m p ≠ p := by
          intro he
          rw [he] at h
          unfold adjacent at h
          omega
        simp [w,h,ne]
    by_cases h : (p.1+p.2)%2 = 0
    · simp only [f,h,if_true,Finset.sum_sub_distrib,← Finset.mul_sum,pair,matched,deg]
      split <;> omega
    · simp only [f,h,if_false,Finset.sum_sub_distrib,← Finset.mul_sum,pair,matched,deg]
      split <;> omega
  have flux : (∑ p ∈ T, ∑ q ∈ U, f p q) ≤
      4 * ((S.filter fun p => m p = p).card : ℤ) := by
    calc
      _ = ∑ p ∈ T, ∑ q ∈ S, f p q := by
        rw [← add_zero (∑ p ∈ T, ∑ q ∈ U, f p q), ← cancel, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_sdiff hT
      _ ≤ ∑ p ∈ T, 4 * (if m p = p then (1 : ℤ) else 0) := Finset.sum_le_sum div
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_boole]
        have hf := Finset.card_le_card (Finset.filter_subset_filter (fun p => m p = p) hT)
        omega
  have cover (p q : Cell) (hp : p ∈ T) (hq : q ∈ U) :
      w p q ≤ f p q + fee p q + fee q p := by
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hq
    by_cases ha : adjacent p q
    · have hb := (sym p q).mp ha
      by_cases hx : p ∈ X
      · simp only [fee,f,e,w,ha,hb,hx,if_true]
        split_ifs <;> norm_num
      by_cases hy : q ∈ X
      · simp only [fee,f,e,w,ha,hb,hx,hy,if_true,if_false]
        split_ifs <;> norm_num
      have no : ¬ (((q.1+q.2)%2 = 0 → m q = p) ∧ (¬ (p.1+p.2)%2 = 0 → m p = q)) := by
        intro h
        exact (cut q p ((hS q).mp hs) ht hp ⟨hb,h⟩).elim hy hx
      rw [flip p q ha,inv p q (hT hp) hs] at no
      by_cases col : (p.1+p.2)%2 = 0
      · exact (no ⟨fun h => (h col).elim, fun h => (h col).elim⟩).elim
      · have ne : m p ≠ q := fun h => no ⟨fun _ => h, fun _ => h⟩
        norm_num [fee,f,e,w,ha,hb,hx,hy,col,ne]
    · have hb := (sym p q).not.mp ha
      simp [fee,f,e,w,ha,hb]
  have caps (A B : Finset Cell) :
      (∑ p ∈ A, ∑ q ∈ B, fee p q) ≤ ∑ p ∈ A, 16 * (if p ∈ X then (1:ℤ) else 0) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : p ∈ X
    · have hd : (∑ q ∈ B, w p q) ≤ 4 := (cut_degree p B).1
      simp only [fee,h,if_true,← Finset.mul_sum]
      omega
    · simp [fee,h]
  have cost : (∑ p ∈ T, ∑ q ∈ U, fee p q) + (∑ p ∈ T, ∑ q ∈ U, fee q p) ≤
      16 * (X.card : ℤ) := by
    rw [add_comm, Finset.sum_comm]
    refine (add_le_add (caps U T) (caps T U)).trans ?_
    unfold U
    rw [Finset.sum_sdiff hT, ← Finset.mul_sum, Finset.sum_boole]
    have hh : (S.filter fun p => p ∈ X) ⊆ X := fun _ hp => (Finset.mem_filter.mp hp).2
    have := Finset.card_le_card hh
    omega
  have total : (∑ p ∈ T, ∑ q ∈ U, w p q) ≤
      ∑ p ∈ T, ∑ q ∈ U, (f p q + fee p q + fee q p) :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => cover p q hp hq
  simp only [Finset.sum_add_distrib] at total
  have lower : 2 * ((T.image Prod.snd).card : ℤ) ≤ ∑ p ∈ T, ∑ q ∈ U, w p q :=
    cut_perimeter n T inner
  change 100 * (S.filter fun p => m p = p).card ≤ n at few
  omega

/-- Unit changes across the vertical edges bound the loss along a row of faces. -/
private theorem rowLoss (u : Cell → ℤ) (r n : ℕ)
    (step : ∀ j < n, |u (r,j+1) - u (r,j)| ≤ 1)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    |u (r,b) - u (r,a)| ≤ (b : ℤ) - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h := step b (by omega)
    have h' := ih (by omega)
    have tri := abs_sub_le (u (r,b+1)) (u (r,b)) (u (r,a))
    omega

/-- The dual face (i,j) has lower right vertex (i,j). Faces on the rim
represent the exterior. A unit drop from the left face to the right face of an
oriented edge permits that edge in the alternating orientation. The centre
may have either sign. This is an integer feasibility problem with no paths. -/
def H1 : Prop :=
  ∀ n ≥ 1000, ∀ m : Cell → Cell, packing n m →
    100 * ((Finset.range n ×ˢ Finset.range n).filter fun p => m p = p).card ≤ n →
    let black := fun p : Cell => (p.1 + p.2) % 2 = 0
    let ok := fun (p q : Cell) (a b : ℤ) => |a-b| ≤ 1 ∧
      (b < a → (black p ↔ m p = q)) ∧ (a < b → (black q ↔ m q = p))
    ∃ u : Cell → ℤ, (n : ℤ) ≤ 22 * |u (n/2,n/2)| ∧
      (∀ p : Cell, (p.1 = 0 ∨ p.2 = 0 ∨ n ≤ p.1 ∨ n ≤ p.2) → u p = 0) ∧
      (∀ i < n, ∀ j < n,
        ok (i,j) (i,j+1) (u (i,j+1)) (u (i+1,j+1)) ∧
        ok (i,j) (i+1,j) (u (i+1,j+1)) (u (i+1,j)))

/-- Contour extraction for an arbitrary packing, with no bound on its holes.
The segment of high absolute values supplies a common core for the nested
contours. I is the enclosed region including its contour C. -/
def H2 : Prop :=
  ∀ n ≥ 1000, ∀ m : Cell → Cell, packing n m →
    let black := fun p : Cell => (p.1 + p.2) % 2 = 0
    let d := fun p q : Cell => adjacent p q ∧ (black p → m p = q) ∧ (¬ black q → m q = p)
    let L := (n+199)/200 + n/500
    let ok := fun (p q : Cell) (a b : ℤ) => |a-b| ≤ 1 ∧
      (b < a → (black p ↔ m p = q)) ∧ (a < b → (black q ↔ m q = p))
    ∀ u : Cell → ℤ,
      (∀ p : Cell, (p.1 = 0 ∨ p.2 = 0 ∨ n ≤ p.1 ∨ n ≤ p.2) → u p = 0) →
      (∀ i < n, ∀ j < n,
        ok (i,j) (i,j+1) (u (i,j+1)) (u (i+1,j+1)) ∧
        ok (i,j) (i+1,j) (u (i+1,j+1)) (u (i+1,j))) →
      (∀ j : ℕ, n/2 - n/32 ≤ j → j ≤ n/2 + n/32 → (L : ℤ) < |u (n/2,j)|) →
    ∃ C I : ℕ → Finset Cell,
      (∀ i ≤ L, C i ⊆ I i) ∧
      (∀ i ≤ L, ∀ p ∈ I i, onBoard n p) ∧
      (∀ i ≤ L, n ≤ 16 * ((I i).image Prod.snd).card) ∧
      (∀ i ≤ L, ∀ p ∈ I i, p ∉ C i →
        (0 < p.1 ∧ p.1+1 < n ∧ 0 < p.2 ∧ p.2+1 < n) ∧
        ∀ q, adjacent q p → q ∈ I i) ∧
      (∀ i j, i < j → j ≤ L → ∀ p ∈ I j, p ∈ I i ∧ p ∉ C i) ∧
      (∀ i ≤ L, ∃ s ∈ C i, black s) ∧
      (∀ i ≤ L, ∀ x ∈ C i, ∃ t : List Cell,
        (x :: t).IsChain d ∧ (x :: t).Nodup ∧ ∀ v, v ∈ x :: t ↔ v ∈ C i) ∧
      (∀ i ≤ L, ∀ y ∈ C i, black y → ∃ w ∈ C i, d y w ∧ ¬ black w)

theorem main : H1 → H2 → OMA.R_mo_509392_R1_H2_R1_H1_R1.H1 := by
  intro height contours n hn m hm few E small
  obtain ⟨u,peak,rim,slope⟩ := height n hn m hm few
  have mid : n/2 < n := by omega
  have step : ∀ j < n, |u (n/2,j+1) - u (n/2,j)| ≤ 1 :=
    fun j hj => by
      simpa only [show n/2-1+1 = n/2 by omega] using
        (slope (n/2-1) (by omega) j hj).2.1
  have core : ∀ j : ℕ, n/2 - n/32 ≤ j → j ≤ n/2 + n/32 →
      (((n+199)/200 + n/500 : ℕ) : ℤ) < |u (n/2,j)| := by
    intro j lo hi
    have tri := abs_sub_abs_le_abs_sub (u (n/2,n/2)) (u (n/2,j))
    rcases le_total j (n/2) with h|h
    · have loss := rowLoss u (n/2) n step j (n/2) h mid.le
      omega
    · have loss := rowLoss u (n/2) n step (n/2) j h (by omega)
      rw [abs_sub_comm] at loss
      omega
  let black := fun p : Cell => (p.1 + p.2) % 2 = 0
  let d := fun p q : Cell => adjacent p q ∧ (black p → m p = q) ∧ (¬ black q → m q = p)
  let h := (n+199)/200
  let f := n/500
  obtain ⟨C,I,sub,board,wide,bdy,nest,start,walk,last⟩ :=
    contours n hn m hm u rim slope core
  have apart : ∀ i j, i < j → j ≤ h+f → Disjoint (C i) (C j) := by
    intro i j hij hj
    exact Finset.disjoint_left.mpr fun p hp hq => (nest i j hij hj p (sub j hj hq)).2 hp
  obtain ⟨a,good,inc⟩ := skipBad C E h f (by omega) apart
  let cycle := fun i => (↑(C (a i)) : Set Cell)
  let band := fun i => {p : Cell | p ∈ I (a i) ∧ (i < h → p ∉ I (a (i+1))) ∧ p ∉ E}
  obtain ⟨s,hs,bs⟩ := start (a 0) (good 0 (Nat.zero_le h)).1
  refine ⟨h,(n+399)/400,cycle,band,s,by omega,by omega,by omega,hs,bs,?_,?_,?_,?_,?_,?_⟩
  · intro i hi p hp
    have hg := good i hi
    refine ⟨sub (a i) hg.1 hp,?_,Finset.disjoint_left.mp hg.2 hp⟩
    intro ilt hnext
    exact (nest (a i) (a (i+1)) (inc i (i+1) (by omega) ilt)
      (good (i+1) ilt).1 p hnext).2 hp
  · intro i hi p hp
    exact ⟨board (a i) (good i hi).1 p hp.1,hp.2.2⟩
  · intro i j hij hj
    apply Set.disjoint_left.mpr
    intro p hp hq
    apply hp.2.1 (by omega)
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ j by omega) with eq|lt
    · rw [eq]
      exact hq.1
    · exact (nest (a (i+1)) (a j) (inc (i+1) j lt hj) (good j hj).1 p hq.1).1
  · intro i hi
    exact walk (a i) (good i hi.le).1
  · intro i hi
    have hi' := (good i hi.le).1
    have hj' := (good (i+1) hi).1
    obtain ⟨P,hP,inC,paths⟩ := portsOfCut n d (fun _ _ hv => hv.1)
      (cut_bound n m hm few) (C (a i)) (I (a i)) (C (a (i+1))) (I (a (i+1))) E
      small (wide (a (i+1)) hj')
      (nest (a i) (a (i+1)) (inc i (i+1) (by omega) hi) hj')
      (bdy (a i) hi') (fun p hp hd => (bdy (a (i+1)) hj' p hp hd).2)
    refine ⟨P,hP,inC,?_⟩
    intro x hx
    obtain ⟨b,y,hy,hc,hd,hb⟩ := paths x hx
    refine ⟨b,y,hy,hc,hd,?_⟩
    intro v hv
    obtain ⟨⟨hin,hout,he⟩,ho⟩ := hb v hv
    exact ⟨⟨hin,fun _ => hout,he⟩,ho⟩
  · exact last (a h) (good h le_rfl).1

end OMA.R_mo_509392_R1_H2_R1_H1_R1_H1_R1
