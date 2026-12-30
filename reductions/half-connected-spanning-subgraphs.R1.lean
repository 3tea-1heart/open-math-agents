import OMAStatements.S_half_connected_spanning_subgraphs
import Mathlib

/-!
# Reduction to dyadic points and a two-terminal realization problem

Source: Philip Weiss, MathOverflow 516850. OMA statement by cenyejinxi.
Credit: @Magicalliuning. Developed with OpenAI Codex.
The anchor and the double-copy conic are from yuka30240, Left to Solve
board note 3296440. The gluing lemmas adapt the author's earlier work.
See https://github.com/Magicalliuning/math-research-supplements/tree/7366db55b4761d2db34c4c893e29f6a29a09804f/increments/half

The first step asks for positive dyadic second coordinates approaching
zero. The second is exact realization near zero, a sufficient condition
stronger than realizing a subsequence. Approximation is insufficient.
The third is a finite anchor check (suggested edges 01,02,03,13,14,24,34).
No claim that failure of this approach would disprove the conjecture.
-/

namespace OMA.R_half_connected_spanning_subgraphs_R1
open OMA.S_half_connected_spanning_subgraphs
open SimpleGraph
open scoped Classical
variable {k l n : ℕ} {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
variable {a b : Fin k} {c d : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

theorem all_count (G : SimpleGraph (Fin n)) :
    {K : SimpleGraph (Fin n) | K ≤ G}.ncard = 2 ^ G.edgeSet.ncard := by
  rw [← Set.ncard_powerset G.edgeSet]
  apply Set.ncard_congr (fun K _ => K.edgeSet)
  · exact fun _ h => edgeSet_mono h
  · exact fun _ _ _ _ h => edgeSet_injective h
  · intro S h
    have hs : S ⊆ G.edgeSet := h
    have he : (fromEdgeSet S).edgeSet = S := by
      rw [edgeSet_fromEdgeSet]
      exact Set.ext fun _ =>
        ⟨fun ha => ha.1, fun ha => ⟨ha, G.not_isDiag_of_mem_edgeSet (hs ha)⟩⟩
    refine ⟨fromEdgeSet S, ?_, he⟩
    exact edgeSet_subset_edgeSet.mp (he.symm ▸ hs : (fromEdgeSet S).edgeSet ⊆ G.edgeSet)

lemma propagate {G : SimpleGraph (Fin n)}
    (p : Fin n → Prop) (hp : ∀ i j, G.Adj i j → (p i ↔ p j))
    (i j : Fin n) (hr : G.Reachable i j) : p i ↔ p j := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Iff.rfl
  | cons he _ ih => exact (hp _ _ he).trans ih

private lemma glue (F : (f a = g c ∧ f b = g d ∧
    (∀ i j, f i = g j → (i = a ∧ j = c) ∨ (i = b ∧ j = d)) ∧
    (∀ z, (∃ i, f i = z) ∨ ∃ j, g j = z))) (hc : ∀ i, (H.map f ⊔ K.map g).Reachable (f a) i ∨
    (H.map f ⊔ K.map g).Reachable (f b) i)
    (P : Fin k → Prop) (Q : Fin l → Prop)
    (hP : ∀ i j, H.Adj i j → (P i ↔ P j)) (hQ : ∀ i j, K.Adj i j → (Q i ↔ Q j))
    (hs : P a ↔ Q c) (ht : P b ↔ Q d) (h : P a) (hbase : P b ∨ ∀ i, (H.map f ⊔ K.map g).Reachable (f a) i) : (∀ i, P i) ∧ ∀ j, Q j := by
  let R := fun z => (∃ i, f i = z ∧ P i) ∨ (∃ j, g j = z ∧ Q j)
  have hf (i) : R (f i) ↔ P i := by
    constructor
    · rintro (⟨i',he,h'⟩|⟨j,he,h'⟩)
      · exact f.injective he ▸ h'
      · rcases F.2.2.1 i j he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hs.mpr h'
        · exact ht.mpr h'
    · exact fun hi => Or.inl ⟨i,rfl,hi⟩
  have hg (j) : R (g j) ↔ Q j := by
    constructor
    · rintro (⟨i,he,h'⟩|⟨j',he,h'⟩)
      · rcases F.2.2.1 i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hs.mp h'
        · exact ht.mp h'
      · exact g.injective he ▸ h'
    · exact fun hj => Or.inr ⟨j,rfl,hj⟩
  have he : ∀ u v, (H.map f ⊔ K.map g).Adj u v → (R u ↔ R v) := by
    intro u v huv
    rcases (sup_adj _ _ _ _).mp huv with h₁|h₂
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj f H _ _).mp h₁
      exact (hf _).trans ((hP _ _ hij).trans (hf _).symm)
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj g K _ _).mp h₂
      exact (hg _).trans ((hQ _ _ hij).trans (hg _).symm)
  have hall (z) : R z := by
    rcases hc z with hr|hr
    · exact (propagate R he (f a) z hr).mp ((hf a).mpr h)
    · rcases hbase with hp|hp
      · exact (propagate R he (f b) z hr).mp ((hf b).mpr hp)
      · exact (propagate R he (f a) z (hp z)).mp ((hf a).mpr h)
  exact ⟨fun i => (hf i).mp (hall _), fun j => (hg j).mp (hall _)⟩

lemma reach_iff {x y : Fin k} (r : Fin k) (he : H.Adj x y) :
    H.Reachable r x ↔ H.Reachable r y :=
  ⟨fun h => h.trans he.reachable, fun h => h.trans he.symm.reachable⟩

lemma reach_map (f : Fin k ↪ Fin n) (h : H.Reachable a b) :
    (H.map f).Reachable (f a) (f b) := by
  let φ : H →g H.map f := ⟨f, fun {_ _} h => SimpleGraph.map_adj_apply.mpr h⟩
  exact h.map φ

theorem joined_touches (F : (f a = g c ∧ f b = g d ∧
    (∀ i j, f i = g j → (i = a ∧ j = c) ∨ (i = b ∧ j = d)) ∧
    (∀ z, (∃ i, f i = z) ∨ ∃ j, g j = z))) :
    (∀ i, (H.map f ⊔ K.map g).Reachable (f a) i ∨ (H.map f ⊔ K.map g).Reachable (f b) i) ↔
      (∀ i, H.Reachable a i ∨ H.Reachable b i) ∧ (∀ i, K.Reachable c i ∨ K.Reachable d i) := by
  constructor
  · intro hc
    let P i := H.Reachable a i ∨ H.Reachable b i
    let Q j := K.Reachable c j ∨ K.Reachable d j
    have hp : ∀ i j, H.Adj i j → (P i ↔ P j) := fun _ _ e =>
      or_congr (reach_iff a e) (reach_iff b e)
    have hq : ∀ i j, K.Adj i j → (Q i ↔ Q j) := fun _ _ e =>
      or_congr (reach_iff c e) (reach_iff d e)
    have pa : P a := Or.inl (Reachable.refl _)
    have pb : P b := Or.inr (Reachable.refl _)
    have qc : Q c := Or.inl (Reachable.refl _)
    have qd : Q d := Or.inr (Reachable.refl _)
    have hcov := glue F hc P Q hp hq (iff_of_true pa qc) (iff_of_true pb qd) pa (Or.inl pb)
    exact hcov
  · rintro ⟨hp,hq⟩ z
    rcases F.2.2.2 z with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact (hp i).imp (fun h => (reach_map f h).mono le_sup_left)
        (fun h => (reach_map f h).mono le_sup_left)
    · rw [F.1,F.2.1]
      exact (hq j).imp (fun h => (reach_map g h).mono le_sup_right)
        (fun h => (reach_map g h).mono le_sup_right)

theorem joined_connected (F : (f a = g c ∧ f b = g d ∧
    (∀ i j, f i = g j → (i = a ∧ j = c) ∨ (i = b ∧ j = d)) ∧
    (∀ z, (∃ i, f i = z) ∨ ∃ j, g j = z))) :
    (H.map f ⊔ K.map g).Connected ↔
      (∀ i, H.Reachable a i ∨ H.Reachable b i) ∧ (∀ i, K.Reachable c i ∨ K.Reachable d i) ∧ (H.Reachable a b ∨ K.Reachable c d) := by
  constructor
  · intro hc
    have hh (i) := Or.inl (hc (f a) i) (b := (H.map f ⊔ K.map g).Reachable (f b) i)
    let P i := H.Reachable a i ∨ H.Reachable b i
    let Q j := K.Reachable c j ∨ K.Reachable d j
    have hp : ∀ i j, H.Adj i j → (P i ↔ P j) := fun _ _ e =>
      or_congr (reach_iff a e) (reach_iff b e)
    have hq : ∀ i j, K.Adj i j → (Q i ↔ Q j) := fun _ _ e =>
      or_congr (reach_iff c e) (reach_iff d e)
    have pa : P a := Or.inl (Reachable.refl _)
    have pb : P b := Or.inr (Reachable.refl _)
    have qc : Q c := Or.inl (Reachable.refl _)
    have qd : Q d := Or.inr (Reachable.refl _)
    have hcov := glue F hh P Q hp hq (iff_of_true pa qc) (iff_of_true pb qd) pa (Or.inl pb)
    refine ⟨hcov.1, hcov.2, ?_⟩
    by_contra ho
    obtain ⟨h₁,h₂⟩ := not_or.mp ho
    have ht := glue F (fun i => Or.inl (hc (f a) i)) (H.Reachable a) (K.Reachable c)
      (fun _ _ e => reach_iff a e) (fun _ _ e => reach_iff c e)
      (iff_of_true (Reachable.refl _) (Reachable.refl _)) (iff_of_false h₁ h₂)
      (Reachable.refl _) (Or.inr (fun i => hc (f a) i))
    exact h₁ (ht.1 b)
  · rintro ⟨hp,hq,hs⟩
    let G := H.map f ⊔ K.map g
    have he : G.Reachable (f a) (f b) := by
      rcases hs with h | h
      · exact (reach_map f h).mono le_sup_left
      · rw [F.1, F.2.1]
        exact (reach_map g h).mono le_sup_right
    rw [connected_iff_exists_forall_reachable]
    refine ⟨f a, ?_⟩
    intro z
    rcases F.2.2.2 z with ⟨i,rfl⟩|⟨j,rfl⟩
    · rcases hp i with hi|hi
      · exact (reach_map f hi).mono le_sup_left
      · exact he.trans ((reach_map f hi).mono le_sup_left)
    · rcases hq j with hj|hj
      · rw [F.1]
        exact (reach_map g hj).mono le_sup_right
      · refine he.trans ?_
        rw [F.2.1]
        exact (reach_map g hj).mono le_sup_right

theorem frame_disjoint (F : (f a = g c ∧ f b = g d ∧
    (∀ i j, f i = g j → (i = a ∧ j = c) ∨ (i = b ∧ j = d)) ∧
    (∀ z, (∃ i, f i = z) ∨ ∃ j, g j = z))) (H : SimpleGraph (Fin k))
    (hn : ¬K.Adj c d) : Disjoint (H.map f) (K.map g) := by
  rw [disjoint_iff_inf_le]
  intro x y he
  obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj f H x y).mp he.1
  obtain ⟨u,v,huv,hu,hv⟩ := (SimpleGraph.map_adj g K _ _).mp he.2
  rcases F.2.2.1 i u hu.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases F.2.2.1 j v hv.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hij.ne rfl).elim
  · exact (hn huv).elim
  · exact (hn huv.symm).elim
  · exact (hij.ne rfl).elim

private lemma restrict_map (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n)
    (G : SimpleGraph (Fin n)) :
    (H ⊓ G.comap f).map f = H.map f ⊓ G := by
  ext x y
  rw [SimpleGraph.map_adj f, inf_adj, SimpleGraph.map_adj f]
  constructor
  · rintro ⟨i,j,he,rfl,rfl⟩
    exact ⟨⟨i,j,he.1,rfl,rfl⟩,he.2⟩
  · rintro ⟨⟨i,j,he,rfl,rfl⟩,hg⟩
    exact ⟨i,j,⟨he,hg⟩,rfl,rfl⟩

private lemma count_pairs (hd : Disjoint (H.map f) (K.map g))
    (P : SimpleGraph (Fin n) → Prop) :
    {G | G ≤ H.map f ⊔ K.map g ∧ P G}.ncard =
    {z : SimpleGraph (Fin k) × SimpleGraph (Fin l) |
      z.1 ≤ H ∧ z.2 ≤ K ∧ P (z.1.map f ⊔ z.2.map g)}.ncard := by
  symm
  refine Set.ncard_congr (fun z _ => z.1.map f ⊔ z.2.map g) ?_ ?_ ?_
  · rintro ⟨A,B⟩ ⟨hA,hB,hp⟩
    exact ⟨sup_le_sup (map_monotone f hA) (map_monotone g hB),hp⟩
  · rintro ⟨A,B⟩ ⟨C,D⟩ ⟨hA,hB,_⟩ ⟨hC,hD,_⟩ he
    change A.map f ⊔ B.map g = C.map f ⊔ D.map g at he
    have h₁ := congrArg (fun G => G ⊓ H.map f) he
    have h₂ := congrArg (fun G => G ⊓ K.map g) he
    rw [inf_sup_right, (hd.symm.mono_left (map_monotone g hB)).eq_bot,
      inf_eq_left.mpr (map_monotone f hA), sup_bot_eq, inf_sup_right,
      (hd.symm.mono_left (map_monotone g hD)).eq_bot,
      inf_eq_left.mpr (map_monotone f hC),sup_bot_eq] at h₁
    rw [inf_sup_right, (hd.mono_left (map_monotone f hA)).eq_bot,
      inf_eq_left.mpr (map_monotone g hB),bot_sup_eq, inf_sup_right,
      (hd.mono_left (map_monotone f hC)).eq_bot,
      inf_eq_left.mpr (map_monotone g hD),bot_sup_eq] at h₂
    exact Prod.ext (SimpleGraph.map_injective f h₁) (SimpleGraph.map_injective g h₂)
  · rintro G ⟨hG,hp⟩
    have he : (H ⊓ G.comap f).map f ⊔ (K ⊓ G.comap g).map g = G := by
      rw [restrict_map, restrict_map, ← inf_sup_right, inf_eq_right.mpr hG]
    exact ⟨(H ⊓ G.comap f, K ⊓ G.comap g), ⟨inf_le_left, inf_le_left,
      show P ((H ⊓ G.comap f).map f ⊔ (K ⊓ G.comap g).map g) by rw [he]; exact hp⟩, he⟩

theorem joined_total (hd : Disjoint (H.map f) (K.map g)) :
    2 ^ (H.map f ⊔ K.map g).edgeSet.ncard =
      2 ^ H.edgeSet.ncard * 2 ^ K.edgeSet.ncard := by
  have ht := count_pairs hd (fun _ => True)
  simp only [and_true] at ht
  rw [← all_count, ← all_count, ← all_count, ← Set.ncard_prod]
  exact ht


private theorem parallel {k l : ℕ} (H : SimpleGraph (Fin (k+2))) (K : SimpleGraph (Fin (l+2)))
    (hn : ¬K.Adj 0 1) :
    ∃ G : SimpleGraph (Fin (k+l+2)), 2 ^ G.edgeSet.ncard = 2 ^ H.edgeSet.ncard * 2 ^ K.edgeSet.ncard ∧
      {A | A ≤ G ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard = {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard * {A | A ≤ K ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard ∧
      connectingCount G + {A | (A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬A.Reachable 0 1}.ncard * {A | (A ≤ K ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬A.Reachable 0 1}.ncard = {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard * {A | A ≤ K ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard := by
  let f : Fin (k+2) ↪ Fin (k+l+2) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val (k+l+2)) h)⟩
  let g : Fin (l+2) ↪ Fin (k+l+2) :=
    ⟨fun i => ⟨if i.val < 2 then i.val else k+i.val, by split <;> omega⟩, by
      intro i j he
      have h : (if i.val < 2 then i.val else k+i.val) =
          (if j.val < 2 then j.val else k+j.val) := congrArg Fin.val he
      apply Fin.ext
      split_ifs at h <;> omega⟩
  have F : f 0 = g 0 ∧ f 1 = g 1 ∧
      (∀ i j, f i = g j → (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) ∧
      (∀ z, (∃ i, f i = z) ∨ ∃ j, g j = z) := by
    refine ⟨rfl,rfl,?_,?_⟩
    · intro i j he
      have h : i.val = (if j.val < 2 then j.val else k+j.val) := congrArg Fin.val he
      split at h
      · by_cases hi : i.val = 0
        · left; exact ⟨Fin.ext hi, Fin.ext (h.symm.trans hi)⟩
        · right; exact ⟨Fin.ext (show i.val = 1 by omega), Fin.ext (show j.val = 1 by omega)⟩
      · omega
    · intro z
      by_cases h : z.val < k+2
      · exact Or.inl ⟨⟨z.val,h⟩,rfl⟩
      · refine Or.inr ⟨⟨z.val-k,by omega⟩, Fin.ext ?_⟩
        change (if z.val-k < 2 then z.val-k else k+(z.val-k)) = z.val
        split <;> omega
  have hd := frame_disjoint F H hn
  let WH := {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}
  let WK := {A | A ≤ K ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}
  let W := WH ×ˢ WK
  let BH := {A | A ∈ WH ∧ ¬ A.Reachable 0 1}
  let BK := {A | A ∈ WK ∧ ¬ A.Reachable 0 1}
  let B := BH ×ˢ BK
  have sub : B ⊆ W := fun _ h => ⟨h.1.1,h.2.1⟩
  refine ⟨H.map f ⊔ K.map g, joined_total hd, ?_, ?_⟩
  · change _ = WH.ncard * WK.ncard
    rw [count_pairs hd, ← Set.ncard_prod]
    apply congrArg Set.ncard
    apply Set.ext
    rintro ⟨A,C⟩
    change (A ≤ H ∧ C ≤ K ∧ ∀ i, (A.map f ⊔ C.map g).Reachable (f 0) i ∨
      (A.map f ⊔ C.map g).Reachable (f 1) i) ↔
      ((A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧
       (C ≤ K ∧ ∀ i, C.Reachable 0 i ∨ C.Reachable 1 i))
    rw [joined_touches F]
    tauto
  have he : connectingCount (H.map f ⊔ K.map g) = (W \ B).ncard := by
    unfold connectingCount
    rw [count_pairs hd (fun G => G.Connected)]
    apply congrArg Set.ncard
    apply Set.ext
    rintro ⟨A,C⟩
    change (A ≤ H ∧ C ≤ K ∧ (A.map f ⊔ C.map g).Connected) ↔
      ((A ∈ WH ∧ C ∈ WK) ∧ ¬(A ∈ BH ∧ C ∈ BK))
    rw [joined_connected F]
    constructor
    · rintro ⟨hA,hC,ha,hc,h⟩
      exact ⟨⟨⟨hA,ha⟩,⟨hC,hc⟩⟩,fun hp => h.elim hp.1.2 hp.2.2⟩
    · rintro ⟨⟨hA,hC⟩,h⟩
      refine ⟨hA.1,hC.1,hA.2,hC.2,?_⟩
      by_contra ho
      exact h ⟨⟨hA,(not_or.mp ho).1⟩,⟨hC,(not_or.mp ho).2⟩⟩
  change _ + BH.ncard * BK.ncard = WH.ncard * WK.ncard
  rw [he, ← Set.ncard_prod, ← Set.ncard_prod]
  exact Set.ncard_sdiff_add_ncard_of_subset sub

private lemma identity {r : ℕ} (H : SimpleGraph (Fin (r+2))) :
    {A | (A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬A.Reachable 0 1}.ncard + connectingCount H = {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard := by
  let W := {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}
  let C := {A | A ≤ H ∧ A.Connected}
  have hs : C ⊆ W := fun _ h => ⟨h.1, fun i => Or.inl (h.2 0 i)⟩
  have he : {A | A ∈ W ∧ ¬ A.Reachable 0 1} = W \ C := by
    ext A
    constructor
    · exact fun h => ⟨h.1,fun hc => h.2 (hc.2 0 1)⟩
    · rintro ⟨hw,hc⟩
      refine ⟨hw,fun hx => hc ⟨hw.1,?_⟩⟩
      rw [connected_iff_exists_forall_reachable]
      exact ⟨0,fun i => (hw.2 i).elim id (fun h => hx.trans h)⟩
  change {A | A ∈ W ∧ ¬ A.Reachable 0 1}.ncard + C.ncard = W.ncard
  rw [he]
  exact Set.ncard_sdiff_add_ncard_of_subset hs

private theorem conic_clear {q x y T Y B : ℕ} (hq : 0 < q)
    (he : 17*x^2 = 16*q^2 + 4*y^2)
    (hx : q*Y = x*T) (hy : q*B = y*T) :
    17 * Y^2 = 16*T^2 + 4*B^2 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q^2 by positivity)
  calc
    _ = 17 * (q*Y)^2 := by ring
    _ = (17*x^2)*T^2 := by rw [hx]; ring
    _ = 16*q^2*T^2 + 4*(q*B)^2 := by rw [he,hy]; ring
    _ = _ := by ring

def H1 : Prop :=
  ∀ M : ℕ, ∃ h x y : ℕ, 0 < y ∧ M*y < 2^h ∧ x < 2^h ∧
    17*x^2 = 16*(2^h)^2 + 4*y^2

def H2 : Prop :=
  ∃ L : ℕ, ∀ h x y : ℕ, 0 < y → L*y < 2^h → x < 2^h →
    17*x^2 = 16*(2^h)^2 + 4*y^2 →
      ∃ k : ℕ, ∃ H : SimpleGraph (Fin (k+2)), ¬H.Adj 0 1 ∧
        2^h * {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard = x * 2^H.edgeSet.ncard ∧
        2^h * {A | (A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬A.Reachable 0 1}.ncard = y * 2^H.edgeSet.ncard

def H3 : Prop :=
  ∃ D : SimpleGraph (Fin 5), 2^D.edgeSet.ncard = 128 ∧
    {A | A ≤ D ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard = 68 ∧ {A | (A ≤ D ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬A.Reachable 0 1}.ncard = 16

theorem main : H1 → H2 → H3 → type_of% @OMA.S_half_connected_spanning_subgraphs.main := by
  rintro har ⟨L,hreal⟩ ⟨D,ht,hu,hv⟩
  intro hfin
  obtain ⟨N,hN⟩ := hfin.bddAbove
  let bound := (Finset.range (N+1)).sup fun r => 2^Nat.card (Sym2 (Fin (r+2)))
  obtain ⟨h,x,y,hy,hsmall,hx,hconic⟩ := har (L+bound)
  obtain ⟨k,H,hf,hY,hB⟩ := hreal h x y hy
    (lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_add_right _ _)) hsmall) hx hconic
  let T := 2^H.edgeSet.ncard
  let Y := {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard
  let B := {A | (A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬A.Reachable 0 1}.ncard
  have hn : 17*Y^2 = 16*T^2+4*B^2 := conic_clear (Nat.two_pow_pos h) hconic hY hB
  obtain ⟨K,hKt,hKy,hKc⟩ := parallel (k:=3) D H hf
  obtain ⟨G,hGt,hGy,hGc⟩ := parallel K H hf
  rw [ht] at hKt
  rw [hu] at hKy
  rw [hu,hv] at hKc
  have hKb := identity K
  have hb : {A | (A ≤ K ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬A.Reachable 0 1}.ncard = 16*B := by
    unfold B
    omega
  have hg : IsHalfConnected G := by
    unfold IsHalfConnected
    rw [hGt,hKt]
    rw [hKy,hb] at hGc
    change connectingCount G + 16*B*B = 68*Y*Y at hGc
    change 2 * connectingCount G = 128*T*T
    linarith only [hn,hGc]
  have hn' : 3+k+k+2 ≤ N := hN (show 3+k+k+2 ∈
    {n : ℕ | ∃ A : SimpleGraph (Fin n), IsHalfConnected A} from ⟨G,hg⟩)
  have ht' : T ≤ bound := by
    have hs : H.edgeSet.ncard ≤ Nat.card (Sym2 (Fin (k+2))) := Set.ncard_le_card _
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
      (Finset.le_sup (f:=fun r => 2^Nat.card (Sym2 (Fin (r+2))))
        (Finset.mem_range.mpr (show k < N+1 by omega)))
  change 2^h*B = y*T at hB
  have hp : 0 < B := Nat.pos_of_mul_pos_left (hB.symm ▸
    (Nat.mul_pos hy (show 0 < T by unfold T; positivity)) : 0 < 2^h*B)
  have hle : 2^h ≤ (L+bound)*y := by
    calc
      _ ≤ 2^h*B := Nat.le_mul_of_pos_right _ hp
      _ = T*y := by rw [hB,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right y (by omega)
  exact (not_lt_of_ge hle) hsmall

end OMA.R_half_connected_spanning_subgraphs_R1
