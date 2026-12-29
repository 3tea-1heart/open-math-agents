import OMAReductions.R_neural_code_max_closed_dimension_grows_R2
import Mathlib

-- Credit: @Ocin12345
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399056
/-!
Reduction of the missing-intersection step of @Alex-Bouchet for the closed
case of Jeffs, arXiv:2111.01010, Conjecture 6.2 (site convention n ≥ 2).
The formulation of the parent code is by @Qwert-ly.

We count forced words on a line through two maximal-pattern witnesses.
For each fixed set of active neurons, every cut of the words containing
them is crossed by a comparable pair. This uses the connectedness idea
of twoMeet in #399056. The four extra neuron count is related to the
bound in #400442 by @PythonProgrammer77. The quantitative section argument
accounts for every additional word required to recover the original rank.

A gap between maxima costs at least five words beyond the dimension,
or seven if no two intermediate exits have a common upper word. We count
the empty word. Both estimates concern minimum closed dimension. The
remaining hypotheses ask for growth on the resulting two classes.
-/
namespace OMA.R_neural_code_max_closed_dimension_grows_R2_H2_R1
open OMA.S_neural_code_max_closed_dimension_grows

variable {n d : ℕ} {C : Set (Finset (Fin n))}

/-- Comparability connectivity in the words extending I, expressed by cuts. -/
lemma crossing (r : RealizableIn C d) {I a b : Finset (Fin n)}
    (ha : a ∈ C) (hb : b ∈ C) (ia : I ⊆ a) (ib : I ⊆ b)
    (P : Finset (Fin n) → Prop) (pa : P a) (pb : ¬ P b) :
    ∃ u ∈ C, ∃ v ∈ C, I ⊆ u ∧ I ⊆ v ∧ P u ∧ ¬ P v ∧ (u ⊆ v ∨ v ⊆ u) := by
  classical
  obtain ⟨U, hu, hg⟩ := r
  let K (s : Finset (Fin n)) := ⋂ i ∈ s, U i
  let W (Q : Finset (Fin n) → Prop) :=
    ⋃ s ∈ {s ∈ C | I ⊆ s ∧ Q s}, K s
  have closed (Q) : IsClosed (W Q) :=
    (Set.toFinite _).isClosed_biUnion fun s _ =>
      isClosed_iInter fun i => isClosed_iInter fun _ => (hg i).1
  have hit (s) (hs : s ∈ C) (si : I ⊆ s) (Q : Finset (Fin n) → Prop) (qs : Q s) : (K I ∩ W Q).Nonempty := by
    obtain ⟨x, hx⟩ := (hu s).mp hs
    exact ⟨x, Set.mem_iInter₂.mpr fun i hi => (hx i).mpr (si hi),
      Set.mem_iUnion₂.mpr ⟨s, ⟨hs,si,qs⟩, Set.mem_iInter₂.mpr fun i hi => (hx i).mpr hi⟩⟩
  let label (x : EuclideanSpace ℝ (Fin d)) := Finset.univ.filter fun i => x ∈ U i
  have word (x) : label x ∈ C := (hu _).mpr ⟨x, fun i => by simp [label]⟩
  have sub {x s} (h : x ∈ K s) : s ⊆ label x :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_iInter₂.mp h i hi⟩
  let N := fun s => ¬ P s
  have cover : K I ⊆ W P ∪ W N := by
    intro x hx
    have h : x ∈ K (label x) :=
      Set.mem_iInter₂.mpr fun _ hi => (Finset.mem_filter.mp hi).2
    by_cases t : P (label x)
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨_, ⟨word x, sub hx, t⟩, h⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, ⟨word x, sub hx, t⟩, h⟩)
  have cv : Convex ℝ (K I) := convex_iInter₂ fun i _ => (hg i).2
  obtain ⟨x,hx,xp,xn⟩ := isPreconnected_closed_iff.mp cv.isPreconnected _ _
    (closed P) (closed N) cover (hit a ha ia P pa) (hit b hb ib N pb)
  obtain ⟨u,⟨uc,iu,pu⟩,hu'⟩ := Set.mem_iUnion₂.mp xp
  obtain ⟨v,⟨vc,iv,nv⟩,hv'⟩ := Set.mem_iUnion₂.mp xn
  by_cases t : P (label x)
  · exact ⟨_,word x,v,vc,sub hx,iv,t,nv,Or.inr (sub hv')⟩
  · exact ⟨u,uc,_,word x,iu,sub hx,pu,t,Or.inl (sub hu')⟩

/-- A missing overlap forces a transition through a smaller actual word
inside a. That word also occurs inside a third maximal pattern. -/
lemma bridge (r : RealizableIn C d) {a b : Finset (Fin n)}
    (ha : Maximal (· ∈ C) a) (hb : Maximal (· ∈ C) b) (miss : a ∩ b ∉ C) :
    ∃ w ∈ C, a ∩ b ⊂ w ∧ w ⊂ a ∧
      ∃ c, Maximal (· ∈ C) c ∧ w ⊂ c ∧ ¬ c ⊆ a ∧ ¬ c ⊆ b := by
  have ba : ¬ b ⊆ a := fun h => miss ((Finset.inter_eq_right.mpr h).symm ▸ hb.1)
  obtain ⟨w,hw,v,hv,iw,_,wa,va,rel⟩ := crossing r ha.1 hb.1
    Finset.inter_subset_left Finset.inter_subset_right (fun s => s ⊆ a) (Finset.Subset.refl _) ba
  have wv : w ⊆ v := rel.resolve_right fun h => va (h.trans wa)
  have wb : ¬ w ⊆ b := fun h => miss ((Finset.Subset.antisymm (Finset.subset_inter wa h) iw) ▸ hw)
  let T := {t ∈ C | v ⊆ t}
  obtain ⟨c,hc⟩ := (Set.toFinite T).exists_maximal ⟨v,hv,Finset.Subset.refl _⟩
  have vc : v ⊆ c := hc.1.2
  have wc := wv.trans vc
  exact ⟨w,hw,⟨iw,fun h => wb (h.trans Finset.inter_subset_right)⟩,
    ⟨wa,fun h => va (ha.2 hv (h.trans wv))⟩,c,
    ⟨hc.1.1,fun _ ht h => hc.2 ⟨ht,vc.trans h⟩ h⟩,
    ⟨wc,fun h => va (vc.trans (h.trans wa))⟩,fun h => va (vc.trans h),fun h => wb (wc.trans h)⟩

/-- Realize a section in any positive dimension at least its rank. The
bounded truncation ensures that the empty word is available for free. -/
lemma pullSection {U : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hu : Codes C U) (hg : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (he : ∅ ∈ C) (o : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hk : 0 < k)
    (len : Module.finrank ℝ V ≤ k) (S : Set (Finset (Fin n)))
    (v : S → V) (hp : ∀ s : S, ∀ i, (v s).val + o ∈ U i ↔ i ∈ s.val) :
    ∃ B : Set (Finset (Fin n)), ∅ ∈ B ∧ S ⊆ B ∧ B ⊆ C ∧
      (∀ s ∈ B, s ≠ ∅ → ∃ w : V, ∀ i, w.val + o ∈ U i ↔ i ∈ s) ∧ RealizableIn B k := by
  classical
  have cmp : Module.finrank ℝ V ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rwa [finrank_euclideanSpace_fin]
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp cmp
  obtain ⟨g,hg'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let F : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (V.subtype.comp g).toAffineMap + AffineMap.const ℝ _ o
  have fp (s : S) : F (f (v s)) = (v s).val + o := by
    change V.subtype ((g.comp f) (v s)) + o = (v s).val + o
    rw [hg']
    rfl
  obtain ⟨R,hR⟩ := (Set.finite_range (fun s : S => ‖f (v s)‖)).bddAbove
  let W (i : Fin n) := (F ⁻¹' U i) ∩ Metric.closedBall 0 R
  let B := {s : Finset (Fin n) | ∃ x, ∀ i, x ∈ W i ↔ i ∈ s}
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨z,hz⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin k)) R
  refine ⟨B, ⟨z, fun i => iff_of_false (fun hi => ?_) (Finset.notMem_empty _)⟩, ?_, ?_, ?_,
    W, fun _ => Iff.rfl, fun i => ⟨((hg i).1.preimage F.continuous_of_finiteDimensional).inter
    Metric.isClosed_closedBall, (Convex.affine_preimage F (hg i).2).inter (convex_closedBall _ _)⟩⟩
  · exact hz.not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hi.2)
  · intro s h
    let t : S := ⟨s,h⟩
    have inside : f (v t) ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hR (Set.mem_range_self t)
    refine ⟨f (v t), fun i => ?_⟩
    change (F (f (v t)) ∈ U i ∧ f (v t) ∈ Metric.closedBall 0 R) ↔ i ∈ t.val
    rw [fp, and_iff_left inside]
    exact hp t i
  · rintro s ⟨x,hx⟩
    by_cases h : x ∈ Metric.closedBall 0 R
    · refine (hu s).mpr ⟨F x, fun i => ?_⟩
      exact ⟨fun t => (hx i).mp ⟨t,h⟩, fun t => ((hx i).mpr t).1⟩
    · have e : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => h ((hx i).mpr hi).2
      rwa [e]
  · rintro s ⟨x,hx⟩ ne
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    have h := ((hx j).mpr hj).2
    exact ⟨g x, fun i => ⟨fun t => (hx i).mp ⟨t,h⟩, fun t => ((hx i).mpr t).1⟩⟩

/-- Quantitative section bound. Any k+1 prescribed words survive together
in a k-dimensional subcode B. Every word omitted by that section costs
at most one more dimension to recover in the original realization. -/
lemma smallSection (hd : IsLeast {r | RealizableIn C r} d) (he : ∅ ∈ C)
    {k : ℕ} (hk : 0 < k) {S : Set (Finset (Fin n))} (sc : S ⊆ C)
    (hs : S.Nonempty) (small : S.ncard ≤ k + 1) :
    ∃ B : Set (Finset (Fin n)), ∅ ∈ B ∧ S ⊆ B ∧ B ⊆ C ∧ RealizableIn B k ∧
      d + B.ncard ≤ k + C.ncard := by
  classical
  obtain ⟨U,hu,hg⟩ := hd.1
  have hit (s : S) := (hu s.val).mp (sc s.property)
  choose p hp using hit
  let j : S := ⟨hs.choose,hs.choose_spec⟩
  have : Nonempty S := ⟨j⟩
  let V := vectorSpan ℝ (Set.range p)
  have vl : Module.finrank ℝ V ≤ k := by
    have h := finrank_vectorSpan_range_add_one_le ℝ p
    rw [Set.fintypeCard_eq_ncard] at h
    exact Nat.le_of_succ_le_succ (h.trans small)
  let v (s : S) : V :=
    ⟨p s - p j, vsub_mem_vectorSpan ℝ (Set.mem_range_self s) (Set.mem_range_self j)⟩
  obtain ⟨B,be,sb,bc,traceB,rb⟩ := pullSection hu hg he (p j) V hk vl S v (by
    intro s i
    change p s - p j + p j ∈ U i ↔ i ∈ s.val
    rw [sub_add_cancel]
    exact hp s i)
  refine ⟨B,be,sb,bc,rb,?_⟩
  let T := C \ B
  have other (s : T) := (hu s.val).mp s.property.1
  choose q hq using other
  let W := Submodule.span ℝ (Set.range (fun s : T => q s - p j))
  have wl : Module.finrank ℝ W ≤ T.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    exact finrank_range_le_card (R := ℝ) (fun s : T => q s - p j)
  let L := V ⊔ W
  have ll : Module.finrank ℝ L ≤ k + T.ncard := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    exact (Nat.le.intro h).trans (Nat.add_le_add vl wl)
  let A := {s ∈ C | s ≠ ∅}
  have full (s : A) : ∃ w : L, ∀ i, w.val + p j ∈ U i ↔ i ∈ s.val := by
    by_cases h : s.val ∈ B
    · obtain ⟨w,hw⟩ := traceB s.val h s.property.2
      exact ⟨⟨w.val,(show V ≤ L from le_sup_left) w.property⟩,hw⟩
    · let t : T := ⟨s.val,s.property.1,h⟩
      have m : q t - p j ∈ W := Submodule.subset_span (Set.mem_range_self t)
      refine ⟨⟨_,(show W ≤ L from le_sup_right) m⟩, fun i => ?_⟩
      change q t - p j + p j ∈ U i ↔ i ∈ t.val
      rw [sub_add_cancel]
      exact hq t i
  choose w hw using full
  obtain ⟨D,de,ad,dc,_,rd⟩ := pullSection hu hg he (p j) L
    (Nat.add_pos_left hk T.ncard) ll A w hw
  have eq : C = D := Set.Subset.antisymm (fun s h => by
    by_cases e : s = ∅
    · rwa [e]
    · exact ad ⟨h,e⟩) dc
  have bound : d ≤ k + T.ncard := hd.2 (eq.symm ▸ rd)
  rw [← Set.ncard_sdiff_add_ncard_of_subset bc, ← Nat.add_assoc]
  exact Nat.add_le_add_right bound _

/-- Three distinct words contain the exit word: the exit itself, the
original maximum and another maximum extending it. -/
lemma branchCount {w a c : Finset (Fin n)}
    (hw : w ∈ C) (ha : a ∈ C) (hc : c ∈ C) (wa : w ⊂ a)
    (wc : w ⊂ c) (ca : ¬ c ⊆ a) :
    3 ≤ {s ∈ C | w ⊆ s}.ncard := by
  have ne : a ≠ c := fun h => ca (h ▸ Finset.Subset.refl a)
  have no : w ∉ ({a,c} : Set (Finset (Fin n))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact not_or.mpr ⟨(Finset.ssubset_iff_subset_ne.mp wa).2, (Finset.ssubset_iff_subset_ne.mp wc).2⟩
  have h : ({w,a,c} : Set (Finset (Fin n))) ⊆ {s ∈ C | w ⊆ s} := by
    rintro s (rfl|rfl|h)
    · exact ⟨hw,Finset.Subset.refl _⟩
    · exact ⟨ha,wa.1⟩
    · obtain rfl : s = c := h
      exact ⟨hc,wc.1⟩
  have hs := Set.ncard_le_ncard h
  rw [Set.ncard_insert_of_notMem no,Set.ncard_insert_of_notMem
    (show a ∉ ({c} : Set (Finset (Fin n))) from ne),Set.ncard_singleton] at hs
  exact hs

/-- Five nonempty words are forced. If no word can link the two exits,
the two branches are disjoint and a further word lies between them. -/
lemma countTrace (r : RealizableIn C d) (he : ∅ ∈ C) {a b : Finset (Fin n)}
    (ha : Maximal (· ∈ C) a) (hb : Maximal (· ∈ C) b) (miss : a ∩ b ∉ C) :
    6 ≤ C.ncard ∧
    ((∃ w ∈ C, ∃ t ∈ C, ∃ u ∈ C,
      a ∩ b ⊂ w ∧ w ⊂ a ∧ a ∩ b ⊂ t ∧ t ⊂ b ∧ w ⊆ u ∧ t ⊆ u) ∨
      8 ≤ C.ncard) := by
  classical
  obtain ⟨w,hw,iw,wa,c,hc,wc,ca,_⟩ := bridge r ha hb miss
  obtain ⟨t,ht,it,tb,e,he',te,eb,_⟩ := bridge r hb ha (by rwa [Finset.inter_comm])
  rw [Finset.inter_comm b a] at it
  have wb : ¬ w ⊆ b := fun h => iw.2 (Finset.subset_inter wa.1 h)
  have ta : ¬ t ⊆ a := fun h => it.2 (Finset.subset_inter h tb.1)
  have ino : ¬ a ∩ b ⊆ ∅ := fun h => miss ((Finset.Subset.antisymm h (Finset.empty_subset _)).symm ▸ he)
  let X := {s ∈ C | w ⊆ s}
  let Y := {s ∈ C | t ⊆ s}
  have x3 : 3 ≤ X.ncard := branchCount hw ha.1 hc.1 wa wc ca
  have y3 : 3 ≤ Y.ncard := branchCount ht hb.1 he'.1 tb te eb
  have x0 : ∅ ∉ X := fun h => ino (iw.1.trans h.2)
  have y0 : ∅ ∉ Y := fun h => ino (it.1.trans h.2)
  have sub : insert t (insert b (insert ∅ X)) ⊆ C :=
    Set.insert_subset ht (Set.insert_subset hb.1 (Set.insert_subset he fun _ h => h.1))
  have t0 : t ≠ ∅ := fun h => y0 (h ▸ (show t ∈ Y from ⟨ht,Finset.Subset.refl _⟩))
  have b0 : b ≠ ∅ := fun h => y0 (h ▸ (show b ∈ Y from ⟨hb.1,tb.1⟩))
  have nx : t ∉ insert b (insert ∅ X) := by
    simp only [Set.mem_insert_iff]
    exact not_or.mpr ⟨(Finset.ssubset_iff_subset_ne.mp tb).2,
      not_or.mpr ⟨t0,fun h => wb (h.2.trans tb.1)⟩⟩
  have nb : b ∉ insert ∅ X := by
    rw [Set.mem_insert_iff]
    exact not_or.mpr ⟨b0,fun h => wb h.2⟩
  constructor
  · have h := Set.ncard_le_ncard sub
    rw [Set.ncard_insert_of_notMem nx,Set.ncard_insert_of_notMem nb,
      Set.ncard_insert_of_notMem x0] at h
    omega
  by_cases common : ∃ u ∈ C, w ⊆ u ∧ t ⊆ u
  · obtain ⟨u,hu,wu,tu⟩ := common
    exact Or.inl ⟨w,hw,t,ht,u,hu,iw,wa,it,tb,wu,tu⟩
  right
  have dis : Disjoint X Y := Set.disjoint_left.mpr fun u h g => common ⟨u,h.1,h.2,g.2⟩
  obtain ⟨u,hu,v,hv,_,iv,wu,wv,rel⟩ := crossing r ha.1 hb.1
    Finset.inter_subset_left Finset.inter_subset_right (fun s => w ⊆ s) wa.1 wb
  have vu : v ⊆ u := rel.resolve_left fun h => wv (wu.trans h)
  have nov : v ∉ X ∪ Y := by
    rintro (h|h)
    · exact wv h.2
    · exact common ⟨u,hu,wu,h.2.trans vu⟩
  have no0 : ∅ ∉ insert v (X ∪ Y) := by
    rw [Set.mem_insert_iff,Set.mem_union]
    exact not_or.mpr ⟨fun h => ino (h.symm ▸ iv),not_or.mpr ⟨x0,y0⟩⟩
  have sub' : insert ∅ (insert v (X ∪ Y)) ⊆ C :=
    Set.insert_subset he (Set.insert_subset hv (Set.union_subset (fun _ h => h.1) (fun _ h => h.1)))
  have h := Set.ncard_le_ncard sub'
  rw [Set.ncard_insert_of_notMem no0,Set.ncard_insert_of_notMem nov,
    Set.ncard_union_eq dis] at h
  omega

/-- For one missing overlap, pass to a line before counting. The count
then yields an additive saving over the bound from one point per word. -/
lemma gapBound (hd : IsLeast {r | RealizableIn C r} d) (he : ∅ ∈ C)
    {a b : Finset (Fin n)} (ha : Maximal (· ∈ C) a)
    (hb : Maximal (· ∈ C) b) (miss : a ∩ b ∉ C) :
    5 ≤ n ∧ d + 5 ≤ C.ncard ∧
    ((∃ w ∈ C, ∃ t ∈ C, ∃ u ∈ C, a ∩ b ⊂ w ∧ w ⊂ a ∧ a ∩ b ⊂ t ∧
      t ⊂ b ∧ w ⊆ u ∧ t ⊆ u) ∨ d + 7 ≤ C.ncard) := by
  have ab : ({a,b} : Set (Finset (Fin n))) ⊆ C :=
    Set.insert_subset ha.1 (Set.singleton_subset_iff.mpr hb.1)
  have card : ({a,b} : Set (Finset (Fin n))).ncard ≤ 1 + 1 := by
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le a ({b} : Set (Finset (Fin n)))
  obtain ⟨B,be,sb,bc,rb,h⟩ := smallSection hd he (by decide : 0 < 1) ab
    ⟨a,Set.mem_insert _ _⟩ card
  have am : Maximal (· ∈ B) a := ⟨sb (Set.mem_insert _ _),fun _ hx => ha.2 (bc hx)⟩
  have bm : Maximal (· ∈ B) b :=
    ⟨sb (Set.mem_insert_of_mem _ rfl),fun _ hx => hb.2 (bc hx)⟩
  have gap : a ∩ b ∉ B := fun h => miss (bc h)
  obtain ⟨six,alt⟩ := countTrace rb be am bm gap
  refine ⟨?_,by omega,?_⟩
  · obtain ⟨w,_,iw,wa,_⟩ := bridge rb am bm gap
    obtain ⟨t,_,it,tb,_⟩ := bridge rb bm am (by rwa [Finset.inter_comm])
    rw [Finset.inter_comm b a] at it
    have ip := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (show a ∩ b ≠ ∅ from fun e => gap (e.symm ▸ be)))
    have u := Finset.card_union_add_card_inter a b
    have upper := Finset.card_le_univ (a ∪ b)
    rw [Fintype.card_fin] at upper
    have := Finset.card_lt_card iw
    have := Finset.card_lt_card wa
    have := Finset.card_lt_card it
    have := Finset.card_lt_card tb
    omega
  · rcases alt with ⟨w,hw,t,ht,u,hu,path⟩|long
    · exact Or.inl ⟨w,bc hw,t,bc ht,u,bc hu,path⟩
    · exact Or.inr (by omega)

/-- Every missing overlap of maxima has a five-word route a, w, u, t, b.
The section bound and the minimum number of words are available. -/
def H1 : Prop :=
  ∀ (n d : ℕ), 5 ≤ n → n ≤ d → ∀ C : Set (Finset (Fin n)),
    ∅ ∈ C → IsLeast {k | RealizableIn C k} d →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → (∃ k, RealizableIn B k) → RealizableIn B d) →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → B.ncard < C.ncard →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ B : Set (Finset (Fin (n - 1))), ∅ ∈ B →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) →
    (∀ k : ℕ, 0 < k → ∀ S ⊆ C, S.Nonempty → S.ncard ≤ k + 1 →
      ∃ B : Set (Finset (Fin n)), ∅ ∈ B ∧ S ⊆ B ∧ B ⊆ C ∧ RealizableIn B k ∧
        d + B.ncard ≤ k + C.ncard) →
    d + 5 ≤ C.ncard →
    (∃ a b, Maximal (· ∈ C) a ∧ Maximal (· ∈ C) b ∧ a ∩ b ∉ C) →
    (∀ a b, Maximal (· ∈ C) a → Maximal (· ∈ C) b → a ∩ b ∉ C →
      ∃ w ∈ C, ∃ t ∈ C, ∃ u ∈ C,
        a ∩ b ⊂ w ∧ w ⊂ a ∧ a ∩ b ⊂ t ∧ t ⊂ b ∧ w ⊆ u ∧ t ⊆ u) →
    ∃ D : Set (Finset (Fin (n + 1))), ∅ ∈ D ∧ (∃ k, RealizableIn D k) ∧ ¬ RealizableIn D d

/-- A missing overlap needs a longer route. In particular this case has
two more words available than the general lower bound requires. -/
def H2 : Prop :=
  ∀ (n d : ℕ), 5 ≤ n → n ≤ d → ∀ C : Set (Finset (Fin n)),
    ∅ ∈ C → IsLeast {k | RealizableIn C k} d →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → (∃ k, RealizableIn B k) → RealizableIn B d) →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → B.ncard < C.ncard →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ B : Set (Finset (Fin (n - 1))), ∅ ∈ B →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) →
    (∀ k : ℕ, 0 < k → ∀ S ⊆ C, S.Nonempty → S.ncard ≤ k + 1 →
      ∃ B : Set (Finset (Fin n)), ∅ ∈ B ∧ S ⊆ B ∧ B ⊆ C ∧ RealizableIn B k ∧
        d + B.ncard ≤ k + C.ncard) →
    d + 7 ≤ C.ncard →
    (∃ a b, Maximal (· ∈ C) a ∧ Maximal (· ∈ C) b ∧ a ∩ b ∉ C ∧
      ¬ (∃ w ∈ C, ∃ t ∈ C, ∃ u ∈ C,
        a ∩ b ⊂ w ∧ w ⊂ a ∧ a ∩ b ⊂ t ∧ t ⊂ b ∧ w ⊆ u ∧ t ⊆ u)) →
    ∃ D : Set (Finset (Fin (n + 1))), ∅ ∈ D ∧ (∃ k, RealizableIn D k) ∧ ¬ RealizableIn D d

theorem main : H1 → H2 → OMA.R_neural_code_max_closed_dimension_grows_R2.H2 := by
  classical
  intro short long n d _ nd C he hd top few prev wide _ gap
  have sections : ∀ k : ℕ, 0 < k → ∀ S ⊆ C, S.Nonempty → S.ncard ≤ k + 1 →
      ∃ B : Set (Finset (Fin n)), ∅ ∈ B ∧ S ⊆ B ∧ B ⊆ C ∧ RealizableIn B k ∧
        d + B.ncard ≤ k + C.ncard :=
    fun _ hk _ sc hs small => smallSection hd he hk sc hs small
  obtain ⟨a,b,ha,hb,miss⟩ := gap
  obtain ⟨hn,card,_⟩ := gapBound hd he ha hb miss
  by_cases allShort : ∀ x y, Maximal (· ∈ C) x → Maximal (· ∈ C) y → x ∩ y ∉ C →
      ∃ w ∈ C, ∃ t ∈ C, ∃ u ∈ C,
        x ∩ y ⊂ w ∧ w ⊂ x ∧ x ∩ y ⊂ t ∧ t ⊂ y ∧ w ⊆ u ∧ t ⊆ u
  · exact short n d hn nd C he hd top few prev wide sections card ⟨a,b,ha,hb,miss⟩ allShort
  · obtain ⟨x,neg⟩ := not_forall.mp allShort
    obtain ⟨y,neg⟩ := not_forall.mp neg
    obtain ⟨hx,neg⟩ := Classical.not_imp.mp neg
    obtain ⟨hy,neg⟩ := Classical.not_imp.mp neg
    obtain ⟨absent,noPath⟩ := Classical.not_imp.mp neg
    have big := (gapBound hd he hx hy absent).2.2.resolve_left noPath
    exact long n d hn nd C he hd top few prev wide sections big ⟨x,y,hx,hy,absent,noPath⟩

end OMA.R_neural_code_max_closed_dimension_grows_R2_H2_R1
