import OMAStatements.S_packing_edge_colourings_maximum_degree_four
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open OMA.S_packing_edge_colourings_maximum_degree_four

namespace PackingFour

/-! ### Section 1: Lower bound and reduction to `17 ∈ sufficient 1` -/

private def near (x y : Fin 10) : Prop :=
  (x.val / 2 + 1) % 5 = y.val / 2 ∨ (y.val / 2 + 1) % 5 = x.val / 2

private instance (x y : Fin 10) : Decidable (near x y) := by
  unfold near
  infer_instance

private def pent : SimpleGraph (Fin 10) where
  Adj := near
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel pent.Adj := fun x y => inferInstanceAs (Decidable (near x y))

private def src (i : Fin 20) : Fin 10 := ⟨i.val / 2, by omega⟩
private def dst (i : Fin 20) : Fin 10 :=
  ⟨(2 * (i.val / 4 + 1) + i.val % 2) % 10, by omega⟩

private def ed (i : Fin 20) : pent.edgeSet :=
  ⟨s(src i, dst i),
    ((by decide : ∀ n : Fin 20, near (src n) (dst n)) i)⟩

private theorem ed_inj : Function.Injective ed := by
  intro i j h
  have h' := Sym2.eq_iff.mp (show s(src i, dst i) = s(src j, dst j)
    from congrArg Subtype.val h)
  exact (by decide +kernel : ∀ i j : Fin 20,
    (src i = src j ∧ dst i = dst j ∨ src i = dst j ∧ dst i = src j) → i = j) i j h'

private def endpoint (i : Fin 20) (b : Bool) := if b then src i else dst i

private theorem endpoint_mem (i : Fin 20) (b : Bool) : endpoint i b ∈ (ed i).val := by
  change endpoint i b ∈ s(src i, dst i)
  cases b <;> simp [endpoint]

private theorem touches (i j : Fin 20) :
    ∃ a b : Bool, pent.Adj (endpoint i a) (endpoint j b) := by
  revert i j
  decide +kernel

theorem lower {j k : ℕ} (h : k ∈ sufficient j) : 20 ≤ 5 * j + k := by
  have hd : pent.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    decide +kernel
  obtain ⟨c, hc⟩ := h _ pent hd
  let key : Fin 20 × Bool → (Fin j × Fin 10) ⊕ (Fin k × Bool) :=
    fun (i, b) => Sum.map (fun r => (r, endpoint i b)) (fun r => (r, b)) (c (ed i))
  have hi : Function.Injective key := by
    rintro ⟨i, a⟩ ⟨l, b⟩ he
    by_cases hil : i = l
    · subst l
      cases hz : c (ed i) <;> simp [key, hz] at he
      · have hn : src i ≠ dst i := (show pent.Adj (src i) (dst i) from (ed i).property).ne
        cases a <;> cases b <;> simp_all [endpoint, Ne.symm hn]
      · rw [he]
    have hn : ed i ≠ ed l := fun h => hil (ed_inj h)
    cases ha : c (ed i) <;> cases hb : c (ed l) <;> simp [key, ha, hb] at he
    · obtain ⟨rfl, heq⟩ := he
      exact False.elim ((hc _ _ hn (ha.trans hb.symm) _ (endpoint_mem i a)
        _ (endpoint_mem l b)).1 heq)
    · obtain ⟨rfl, _⟩ := he
      obtain ⟨u, v, huv⟩ := touches i l
      exact False.elim ((hc _ _ hn (ha.trans hb.symm) _ (endpoint_mem i u)
        _ (endpoint_mem l v)).2 _ ha huv)
  have hn := Fintype.card_le_of_injective key hi
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool] at hn
  omega

private def move : Fin 1 ⊕ Fin 17 → Fin 2 ⊕ Fin 16
  | .inl _ => .inl 0
  | .inr i => if hi : i.val = 0 then .inl 1 else .inr ⟨i.val - 1, by omega⟩

theorem second (h : 17 ∈ sufficient 1) : 16 ∈ sufficient 2 := by
  intro V _ G _ hg
  obtain ⟨c, hc⟩ := h V G hg
  refine ⟨move ∘ c, ?_⟩
  intro e f hef hmov x hx y hy
  have hsame : c e = c f :=
    (by decide +kernel : ∀ u v, move u = move v → u = v) _ _ hmov
  obtain ⟨hne, hi⟩ := hc e f hef hsame x hx y hy
  refine ⟨hne, ?_⟩
  intro r hr
  cases ha : c e with
  | inl _ => simp [Function.comp, ha, move] at hr
  | inr s => exact hi s ha

private theorem getLeast {j b : ℕ} (h : b ∈ sufficient j) :
    ∃ m, IsLeast (sufficient j) m ∧ 20 ≤ 5 * j + m ∧ m ≤ b := by
  classical
  have ex : ∃ m, m ∈ sufficient j := ⟨b, h⟩
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ hm => Nat.find_min' ex hm⟩,
    lower (Nat.find_spec ex), Nat.find_min' ex h⟩

theorem of_upper (h : 17 ∈ sufficient 1) :
    type_of% @OMA.S_packing_edge_colourings_maximum_degree_four.main := by
  constructor
  · obtain ⟨m, hm, hl, hu⟩ := getLeast h
    have : 15 ≤ m := by omega
    interval_cases m <;> exact (by tauto)
  · obtain ⟨m, hm, hl, hu⟩ := getLeast (second h)
    have : 10 ≤ m := by omega
    interval_cases m <;> exact (by tauto)

/-! ### Section 2: Core packing, extension, double-counting, and permutation lemmas -/

open Finset

def apart {V : Type} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y

instance instDecidableApart {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e f : Sym2 V) : Decidable (apart G e f) := by
  unfold apart
  infer_instance

lemma flip_apart {V : Type} {G : SimpleGraph V} {e f : Sym2 V} (h : apart G e f) :
    apart G f e := by
  intro x hx y hy
  obtain ⟨hn, ha⟩ := h y hy x hx
  exact ⟨Ne.symm hn, fun h' => ha h'.symm⟩

lemma hasPacking_mono {V : Type} {G H : SimpleGraph V} {j k : ℕ}
    (hle : G ≤ H) (h : HasPacking H j k) : HasPacking G j k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => c ⟨e.val, SimpleGraph.edgeSet_mono hle e.property⟩, ?_⟩
  intro e f hef hcol x hx y hy
  have hef' : (⟨e.val, SimpleGraph.edgeSet_mono hle e.property⟩ : H.edgeSet) ≠
      ⟨f.val, SimpleGraph.edgeSet_mono hle f.property⟩ :=
    fun h' => hef (Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 V) h'))
  obtain ⟨hne, ha⟩ := hc _ _ hef' hcol x hx y hy
  exact ⟨hne, fun r hr hadj => ha r hr (hle hadj)⟩

lemma hasPacking_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {j k : ℕ}
    (φ : G ≃g H) (h : HasPacking H j k) : HasPacking G j k := by
  obtain ⟨c, hc⟩ := h
  let mapE : G.edgeSet → H.edgeSet := fun e =>
    ⟨Sym2.map φ e.val, by
      rcases e with ⟨e, he⟩
      induction e with
      | h u v => exact (φ.map_rel_iff).mpr he⟩
  have hmap_inj : Function.Injective mapE := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ heq
    apply Subtype.ext
    have hval : Sym2.map φ e = Sym2.map φ f := congrArg Subtype.val heq
    exact Sym2.map.injective φ.injective hval
  refine ⟨c ∘ mapE, ?_⟩
  intro e f hef hcol x hx y hy
  have hne : mapE e ≠ mapE f := fun h' => hef (hmap_inj h')
  have hx' : φ x ∈ (mapE e).val := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  have hy' : φ y ∈ (mapE f).val := Sym2.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨hxy, ha⟩ := hc (mapE e) (mapE f) hne hcol (φ x) hx' (φ y) hy'
  exact ⟨fun h' => hxy (congrArg φ h'), fun r hr hadj => ha r hr (φ.map_rel_iff.mpr hadj)⟩

lemma hasPacking_of_card_edgeFinset_le {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.edgeFinset.card ≤ 17) : HasPacking G 1 17 := by
  have hcard : Fintype.card G.edgeSet ≤ 17 := by
    simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using h
  let e : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  refine ⟨fun x => Sum.inr (Fin.castLE hcard (e x)), ?_⟩
  intro a b hab hcol
  have h1 : Fin.castLE hcard (e a) = Fin.castLE hcard (e b) := Sum.inr.inj hcol
  have h2 : e a = e b := Fin.ext (by simpa using congrArg Fin.val h1)
  exact False.elim (hab (e.injective h2))

lemma hasPacking_of_card_le_eight {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : Fintype.card V ≤ 8) (hd : G.maxDegree ≤ 4) :
    HasPacking G 1 17 := by
  apply hasPacking_of_card_edgeFinset_le
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, 4 :=
    Finset.sum_le_sum (fun v _ => (G.degree_le_maxDegree v).trans hd)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

def IsValidOn {V : Type} (G : SimpleGraph V) (A : Finset (Sym2 V))
    (c : Sym2 V → Fin 1 ⊕ Fin 17) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, e ≠ f → c e = c f →
    ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ (∀ k : Fin 17, c e = Sum.inr k → ¬ G.Adj x y)

lemma validOn_mono {V : Type} {G : SimpleGraph V} {A B : Finset (Sym2 V)}
    {c : Sym2 V → Fin 1 ⊕ Fin 17} (hsub : A ⊆ B) (hc : IsValidOn G B c) :
    IsValidOn G A c :=
  fun e he f hf => hc e (hsub he) f (hsub hf)

lemma validOn_perm {V : Type} {G : SimpleGraph V} {A : Finset (Sym2 V)}
    {c : Sym2 V → Fin 1 ⊕ Fin 17} (σ : Equiv.Perm (Fin 17)) (hc : IsValidOn G A c) :
    IsValidOn G A (Sum.map id σ ∘ c) := by
  intro e he f hf hef hcol x hx y hy
  have hinj : Function.Injective (Sum.map (id : Fin 1 → Fin 1) σ) := by
    rintro (a | a) (b | b) h <;> simp at h <;> rw [h]
  obtain ⟨hne, ha⟩ := hc e he f hf hef (hinj hcol) x hx y hy
  refine ⟨hne, fun k hk => ?_⟩
  cases hce : c e with
  | inl _ => simp [Function.comp, hce] at hk
  | inr r => exact ha r hce

lemma hasPacking_of_validOn {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → Fin 1 ⊕ Fin 17} (hc : IsValidOn G G.edgeFinset c) : HasPacking G 1 17 := by
  refine ⟨fun e => c e.val, ?_⟩
  intro e f hef hcol x hx y hy
  exact hc e.val (SimpleGraph.mem_edgeFinset.mpr e.property)
    f.val (SimpleGraph.mem_edgeFinset.mpr f.property)
    (fun h => hef (Subtype.ext h)) hcol x hx y hy

lemma validOn_of_hasPacking {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : HasPacking G 1 17) : ∃ c : Sym2 V → Fin 1 ⊕ Fin 17, IsValidOn G G.edgeFinset c := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => if he : e ∈ G.edgeSet then c ⟨e, he⟩ else Sum.inl 0, ?_⟩
  intro e he f hf hef hcol x hx y hy
  have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hf' : f ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hf
  simp only [dif_pos he', dif_pos hf'] at hcol ⊢
  exact hc ⟨e, he'⟩ ⟨f, hf'⟩ (fun h' => hef (congrArg Subtype.val h')) hcol x hx y hy

lemma validOn_extend_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset (Sym2 V)} {c : Sym2 V → Fin 1 ⊕ Fin 17}
    (hc : IsValidOn G A c) (e : Sym2 V) (he : e ∉ A)
    (hcard : (A.filter (fun f => ¬ apart G e f)).card ≤ 16) :
    ∃ k : Fin 17, IsValidOn G (insert e A) (fun f => if f = e then Sum.inr k else c f) := by
  let proj : Fin 1 ⊕ Fin 17 → Fin 17 := fun x => match x with | .inl _ => 0 | .inr k => k
  have hlim : ((A.filter (fun f => ¬ apart G e f)).image (proj ∘ c)).card <
      (univ : Finset (Fin 17)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlim
  refine ⟨k, ?_⟩
  have hsafe : ∀ f ∈ A, c f = Sum.inr k → apart G e f := by
    intro f hf hcf
    by_contra hbad
    exact hk (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hbad⟩, by simp [proj, hcf]⟩)
  intro a ha b hb hab hcol x hx y hy
  rcases mem_insert.mp ha with rfl | ha'
  · have hb' : b ∈ A := (mem_insert.mp hb).resolve_left (Ne.symm hab)
    simp only [↓reduceIte, if_neg (Ne.symm hab)] at hcol ⊢
    have hap := hsafe b hb' hcol.symm x hx y hy
    exact ⟨hap.1, fun _ _ => hap.2⟩
  · rcases mem_insert.mp hb with rfl | hb'
    · simp only [↓reduceIte, if_neg hab] at hcol ⊢
      have hap := flip_apart (hsafe a ha' hcol) x hx y hy
      exact ⟨hap.1, fun _ _ => hap.2⟩
    · have hne_a : a ≠ e := fun h => he (h ▸ ha')
      have hne_b : b ≠ e := fun h => he (h ▸ hb')
      simp only [if_neg hne_a, if_neg hne_b] at hcol ⊢
      exact hc a ha' b hb' hab hcol x hx y hy

private lemma boundary {V : Type} {G : SimpleGraph V} (conn : G.Preconnected)
    (T : Finset (Sym2 V)) (hT : T.Nonempty) (r : V) (hr : ∀ e ∈ T, r ∉ e) :
    ∃ x y z, s(x, y) ∈ T ∧ G.Adj x z ∧ ∀ e ∈ T, z ∉ e := by
  let P (v : V) := ∃ f ∈ T, v ∈ f
  by_contra fail
  have step : ∀ u v, G.Adj u v → P u → P v := by
    rintro u v huv ⟨e, he, hu⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hu
    by_contra hp
    exact fail ⟨u, y, v, he, huv, fun f hf hv => hp ⟨f, hf, hv⟩⟩
  have prop : ∀ u v, G.Walk u v → P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hp => ih (step _ _ h hp)
  obtain ⟨e, he⟩ := hT
  induction e with
  | h u v =>
    obtain ⟨w⟩ := conn u r
    obtain ⟨f, hf, hfr⟩ := prop u r w ⟨_, he, Sym2.mem_mk_left _ _⟩
    exact hr f hf hfr

lemma cover {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hne : e ≠ s(x, y)) {a b : V} (ha : a ∈ s(x, y)) (hb : b ∈ e)
    (h : a = b ∨ G.Adj a b) :
    ∃ v ∈ (G.neighborFinset x).erase y ∪ (G.neighborFinset y).erase x, v ∈ e := by
  obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp hb
  change G.Adj b d at he
  simp only [Sym2.mem_iff] at ha
  simp only [ne_eq, Sym2.eq_iff] at hne
  simp only [mem_union, mem_erase, SimpleGraph.mem_neighborFinset, Sym2.mem_iff]
  by_cases hbx : b = x
  · exact ⟨d, by grind⟩
  by_cases hby : b = y
  · exact ⟨d, by grind⟩
  exact ⟨b, by grind⟩

lemma cover_not_apart {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} {e : Sym2 V} (he : e ∈ G.edgeSet) (hne : e ≠ s(x, y))
    (hbad : ¬ apart G s(x, y) e) :
    ∃ v ∈ (G.neighborFinset x).erase y ∪ (G.neighborFinset y).erase x, v ∈ e := by
  unfold apart at hbad
  push Not at hbad
  obtain ⟨a, ha, b, hb, h⟩ := hbad
  have hor : a = b ∨ G.Adj a b := by tauto
  exact cover he hne ha hb hor

theorem interior {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (conn : G.Preconnected) (hd : G.maxDegree ≤ 4)
    (r : V) (T : Finset (Sym2 V)) (hG : ∀ e ∈ T, e ∈ G.edgeSet)
    (hr : ∀ e ∈ T, r ∉ e) (h3 : ∀ v : V, (T.filter (fun e => v ∈ e)).card ≤ 3) :
    ∃ c : Sym2 V → Fin 16, ∀ e ∈ T, ∀ f ∈ T, e ≠ f → c e = c f → apart G e f := by
  classical
  induction T using Finset.eraseInduction with
  | H T ih =>
    by_cases ht : T.Nonempty
    case neg =>
      exact ⟨fun _ => 0, fun _ he => False.elim (ht ⟨_, he⟩)⟩
    obtain ⟨x, y, z, hxy, hxz, hz⟩ := boundary conn T ht r hr
    have adj : G.Adj x y := hG _ hxy
    have hyz : z ≠ y := fun h => hz _ hxy (h.symm ▸ Sym2.mem_mk_right x y)
    have hs := erase_subset s(x, y) T
    obtain ⟨c, hc⟩ := ih _ hxy (fun e he => hG e (hs he)) (fun e he => hr e (hs he))
      (fun v => le_trans (card_le_card (filter_subset_filter _ hs)) (h3 v))
    let N := ((G.neighborFinset x).erase y ∪ (G.neighborFinset y).erase x).erase z
    have hN : N.card ≤ 5 := by
      have hx := (G.degree_le_maxDegree x).trans hd
      have hy := (G.degree_le_maxDegree y).trans hd
      have hu := card_union_le ((G.neighborFinset x).erase y) ((G.neighborFinset y).erase x)
      rw [card_erase_of_mem ((G.mem_neighborFinset x y).mpr adj),
        card_erase_of_mem ((G.mem_neighborFinset y x).mpr adj.symm),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hu
      unfold N
      rw [card_erase_of_mem (mem_union_left _ (mem_erase.mpr
        ⟨hyz, (G.mem_neighborFinset x z).mpr hxz⟩))]
      omega
    let B := N.biUnion (fun v => T.filter (fun e => v ∈ e))
    have hB : B.card ≤ N.card * 3 :=
      card_biUnion_le_card_mul _ _ _ (fun v _ => h3 v)
    have lim : (B.image c).card < (univ : Finset (Fin 16)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card lim
    have safe : ∀ f ∈ T, f ≠ s(x, y) → c f = k → apart G s(x, y) f := by
      intro f hf hne hfcolor a ha b hb
      by_contra hbad
      have hor : a = b ∨ G.Adj a b := by tauto
      obtain ⟨v, hv, hvf⟩ := cover (hG f hf) hne ha hb hor
      have hvz : v ≠ z := fun h => hz f hf (h ▸ hvf)
      exact hk (mem_image.mpr ⟨f, mem_biUnion.mpr
        ⟨v, mem_erase.mpr ⟨hvz, hv⟩, mem_filter.mpr ⟨hf, hvf⟩⟩, hfcolor⟩)
    refine ⟨fun e => if e = s(x, y) then k else c e, ?_⟩
    intro e he f hf hef hcol
    by_cases h₁ : e = s(x, y)
    · subst e
      simp only [if_neg (Ne.symm hef)] at hcol
      exact safe f hf (Ne.symm hef) hcol.symm
    by_cases h₂ : f = s(x, y)
    · subst f
      simp only [if_neg h₁] at hcol
      exact flip_apart (safe e he h₁ hcol)
    simp only [if_neg h₁, if_neg h₂] at hcol
    exact hc _ (mem_erase.mpr ⟨h₁, he⟩) _ (mem_erase.mpr ⟨h₂, hf⟩) hef hcol

lemma extend_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : Finset (Sym2 V)) (c : Sym2 V → Fin 17)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a = c b → apart G a b)
    (e : Sym2 V) (he : e ∉ A)
    (hcard : ((A.filter (fun f => ¬ apart G e f)).image c).card ≤ 16) :
    ∃ c' : Sym2 V → Fin 17,
      (∀ a ∈ insert e A, ∀ b ∈ insert e A, a ≠ b → c' a = c' b → apart G a b) ∧
      (∀ a ∈ A, c' a = c a) := by
  have hlim : ((A.filter (fun f => ¬ apart G e f)).image c).card <
      (univ : Finset (Fin 17)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlim
  have hsafe : ∀ f ∈ A, c f = k → apart G e f := by
    intro f hf hcf
    by_contra hbad
    exact hk (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hbad⟩, hcf⟩)
  refine ⟨fun f => if f = e then k else c f, ?_, ?_⟩
  · intro a ha b hb hab hcol
    rcases mem_insert.mp ha with rfl | ha'
    · have hb' : b ∈ A := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      simp only [↓reduceIte, if_neg (Ne.symm hab)] at hcol
      exact hsafe b hb' hcol.symm
    · rcases mem_insert.mp hb with rfl | hb'
      · simp only [↓reduceIte, if_neg hab] at hcol
        exact flip_apart (hsafe a ha' hcol)
      · have hne_a : a ≠ e := fun h => he (h ▸ ha')
        have hne_b : b ≠ e := fun h => he (h ▸ hb')
        simp only [if_neg hne_a, if_neg hne_b] at hcol
        exact hc a ha' b hb' hab hcol
  · intro a ha
    exact if_neg (fun (h : a = e) => he (h ▸ ha))

lemma bad_image_insert_le {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A : Finset (Sym2 V)) (c c' : Sym2 V → Fin 17)
    (hagree : ∀ a ∈ A, c' a = c a) (e₁ e₂ : Sym2 V) :
    (((insert e₁ A).filter (fun f => ¬ apart G e₂ f)).image c').card ≤
    ((A.filter (fun f => ¬ apart G e₂ f)).image c).card + 1 := by
  have hsub : ((insert e₁ A).filter (fun f => ¬ apart G e₂ f)).image c' ⊆
      insert (c' e₁) ((A.filter (fun f => ¬ apart G e₂ f)).image c) := by
    intro k hk
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hk
    obtain ⟨hf_ins, hbad⟩ := mem_filter.mp hf
    rcases mem_insert.mp hf_ins with rfl | hfA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.mpr ⟨f, mem_filter.mpr ⟨hfA, hbad⟩, (hagree f hfA).symm⟩)
  exact (card_le_card hsub).trans (card_insert_le _ _)

lemma extend_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : Finset (Sym2 V)) (c : Sym2 V → Fin 17)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a = c b → apart G a b)
    (e₁ e₂ e₃ : Sym2 V)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hm1 : e₁ ∉ A) (hm2 : e₂ ∉ A) (hm3 : e₃ ∉ A)
    (hb1 : ((A.filter (fun f => ¬ apart G e₁ f)).image c).card ≤ 16)
    (hb2 : ((A.filter (fun f => ¬ apart G e₂ f)).image c).card ≤ 15)
    (hb3 : ((A.filter (fun f => ¬ apart G e₃ f)).image c).card ≤ 14) :
    ∃ c' : Sym2 V → Fin 17,
      ∀ a ∈ insert e₃ (insert e₂ (insert e₁ A)),
      ∀ b ∈ insert e₃ (insert e₂ (insert e₁ A)),
      a ≠ b → c' a = c' b → apart G a b := by
  obtain ⟨c₁, hc₁, ha₁⟩ := extend_one A c hc e₁ hm1 hb1
  have hm2' : e₂ ∉ insert e₁ A := by simp [Ne.symm h12, hm2]
  have hb2' : (((insert e₁ A).filter (fun f => ¬ apart G e₂ f)).image c₁).card ≤ 16 :=
    (bad_image_insert_le A c c₁ ha₁ e₁ e₂).trans (by omega)
  obtain ⟨c₂, hc₂, ha₂⟩ := extend_one (insert e₁ A) c₁ hc₁ e₂ hm2' hb2'
  have hm3' : e₃ ∉ insert e₂ (insert e₁ A) := by simp [Ne.symm h13, Ne.symm h23, hm3]
  have hb3' : (((insert e₂ (insert e₁ A)).filter (fun f => ¬ apart G e₃ f)).image c₂).card ≤ 16 := by
    calc (((insert e₂ (insert e₁ A)).filter (fun f => ¬ apart G e₃ f)).image c₂).card
        ≤ (((insert e₁ A).filter (fun f => ¬ apart G e₃ f)).image c₁).card + 1 :=
          bad_image_insert_le _ _ _ ha₂ e₂ e₃
      _ ≤ ((A.filter (fun f => ¬ apart G e₃ f)).image c).card + 1 + 1 :=
          Nat.add_le_add_right (bad_image_insert_le _ _ _ ha₁ e₁ e₃) 1
      _ ≤ 16 := by omega
  obtain ⟨c₃, hc₃, _⟩ := extend_one (insert e₂ (insert e₁ A)) c₂ hc₂ e₃ hm3' hb3'
  exact ⟨c₃, hc₃⟩

lemma extend_four {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : Finset (Sym2 V)) (c : Sym2 V → Fin 17)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a = c b → apart G a b)
    (e₁ e₂ e₃ e₄ : Sym2 V)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (hm1 : e₁ ∉ A) (hm2 : e₂ ∉ A) (hm3 : e₃ ∉ A) (hm4 : e₄ ∉ A)
    (hb1 : ((A.filter (fun f => ¬ apart G e₁ f)).image c).card ≤ 16)
    (hb2 : ((A.filter (fun f => ¬ apart G e₂ f)).image c).card ≤ 15)
    (hb3 : ((A.filter (fun f => ¬ apart G e₃ f)).image c).card ≤ 14)
    (hb4 : ((A.filter (fun f => ¬ apart G e₄ f)).image c).card ≤ 13) :
    ∃ c' : Sym2 V → Fin 17,
      ∀ a ∈ insert e₄ (insert e₃ (insert e₂ (insert e₁ A))),
      ∀ b ∈ insert e₄ (insert e₃ (insert e₂ (insert e₁ A))),
      a ≠ b → c' a = c' b → apart G a b := by
  obtain ⟨c₁, hc₁, ha₁⟩ := extend_one A c hc e₁ hm1 hb1
  have hm2' : e₂ ∉ insert e₁ A := by simp [Ne.symm h12, hm2]
  have hb2' : (((insert e₁ A).filter (fun f => ¬ apart G e₂ f)).image c₁).card ≤ 16 :=
    (bad_image_insert_le A c c₁ ha₁ e₁ e₂).trans (by omega)
  obtain ⟨c₂, hc₂, ha₂⟩ := extend_one (insert e₁ A) c₁ hc₁ e₂ hm2' hb2'
  have hm3' : e₃ ∉ insert e₂ (insert e₁ A) := by simp [Ne.symm h13, Ne.symm h23, hm3]
  have hb3' : (((insert e₂ (insert e₁ A)).filter (fun f => ¬ apart G e₃ f)).image c₂).card ≤ 16 := by
    calc (((insert e₂ (insert e₁ A)).filter (fun f => ¬ apart G e₃ f)).image c₂).card
        ≤ (((insert e₁ A).filter (fun f => ¬ apart G e₃ f)).image c₁).card + 1 :=
          bad_image_insert_le _ _ _ ha₂ e₂ e₃
      _ ≤ ((A.filter (fun f => ¬ apart G e₃ f)).image c).card + 1 + 1 :=
          Nat.add_le_add_right (bad_image_insert_le _ _ _ ha₁ e₁ e₃) 1
      _ ≤ 16 := by omega
  obtain ⟨c₃, hc₃, ha₃⟩ := extend_one (insert e₂ (insert e₁ A)) c₂ hc₂ e₃ hm3' hb3'
  have hm4' : e₄ ∉ insert e₃ (insert e₂ (insert e₁ A)) := by
    simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, hm4]
  have hb4' : (((insert e₃ (insert e₂ (insert e₁ A))).filter (fun f => ¬ apart G e₄ f)).image c₃).card ≤ 16 := by
    calc (((insert e₃ (insert e₂ (insert e₁ A))).filter (fun f => ¬ apart G e₄ f)).image c₃).card
        ≤ (((insert e₂ (insert e₁ A)).filter (fun f => ¬ apart G e₄ f)).image c₂).card + 1 :=
          bad_image_insert_le _ _ _ ha₃ e₃ e₄
      _ ≤ (((insert e₁ A).filter (fun f => ¬ apart G e₄ f)).image c₁).card + 1 + 1 :=
          Nat.add_le_add_right (bad_image_insert_le _ _ _ ha₂ e₂ e₄) 1
      _ ≤ ((A.filter (fun f => ¬ apart G e₄ f)).image c).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (bad_image_insert_le _ _ _ ha₁ e₁ e₄) 1) 1
      _ ≤ 16 := by omega
  obtain ⟨c₄, hc₄, _⟩ := extend_one (insert e₃ (insert e₂ (insert e₁ A))) c₃ hc₃ e₄ hm4' hb4'
  exact ⟨c₄, hc₄⟩

lemma packing_of_M_and_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M A : Finset (Sym2 V))
    (hcov : ∀ e ∈ G.edgeFinset, e ∈ M ∨ e ∈ A)
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    (c : Sym2 V → Fin 17)
    (hA : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → c e = c f → apart G e f) :
    HasPacking G 1 17 := by
  apply hasPacking_of_validOn (c := fun e => if e ∈ M then Sum.inl 0 else Sum.inr (c e))
  intro e he f hf hef hcol x hx y hy
  by_cases em : e ∈ M
  · have fm : f ∈ M := by
      by_contra hfm
      simp [em, hfm] at hcol
    exact ⟨hM e em f fm hef x hx y hy, by simp [em]⟩
  · have fm : f ∉ M := by
      intro hfm
      simp [em, hfm] at hcol
    simp only [if_neg em, if_neg fm, Sum.inr.injEq] at hcol
    have hap := hA e ((hcov e he).resolve_left em) f ((hcov f hf).resolve_left fm) hef hcol x hx y hy
    exact ⟨hap.1, fun _ _ => hap.2⟩

lemma card_inc_le {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : Finset (Sym2 V)) (hG : ∀ e ∈ T, e ∈ G.edgeSet) (S : Finset V) :
    (T.filter (fun e => ∃ z ∈ S, z ∈ e)).card +
    (T.filter (fun e => ∀ z ∈ e, z ∈ S)).card ≤
    ∑ z ∈ S, (T.filter (fun e => z ∈ e)).card := by
  have h1 : ∑ z ∈ S, (T.filter (fun e => z ∈ e)).card =
      ∑ e ∈ T, (S.filter (fun z => z ∈ e)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [h1, card_filter, card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  have hne_diag := G.not_isDiag_of_mem_edgeSet (hG e he)
  induction e with
  | h x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hne_diag
    have hfilt : S.filter (fun z => z ∈ s(x, y)) =
        (if x ∈ S then {x} else ∅) ∪ (if y ∈ S then {y} else ∅) := by
      ext z
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
        simp [hx, hy, Sym2.mem_iff] <;> grind
    rw [hfilt]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [hx, hy, ↓reduceIte, Sym2.mem_iff]
      have hc : ({x} ∪ {y} : Finset V).card = 2 := by
        rw [card_union_of_disjoint (disjoint_singleton.mpr hxy), card_singleton, card_singleton]
      rw [hc]
      have h1' : ∃ z ∈ S, z = x ∨ z = y := ⟨x, hx, Or.inl rfl⟩
      have h2' : ∀ z, z = x ∨ z = y → z ∈ S := by rintro z (rfl | rfl) <;> assumption
      rw [if_pos h1', if_pos h2']
    · simp only [hx, hy, ↓reduceIte, union_empty, card_singleton, Sym2.mem_iff]
      have h1' : ∃ z ∈ S, z = x ∨ z = y := ⟨x, hx, Or.inl rfl⟩
      have h2' : ¬ ∀ z, z = x ∨ z = y → z ∈ S := fun h => hy (h y (Or.inr rfl))
      simp only [h1', h2', ↓reduceIte, add_zero, le_refl]
    · simp only [hx, hy, ↓reduceIte, empty_union, card_singleton, Sym2.mem_iff]
      have h1' : ∃ z ∈ S, z = x ∨ z = y := ⟨y, hy, Or.inr rfl⟩
      have h2' : ¬ ∀ z, z = x ∨ z = y → z ∈ S := fun h => hx (h x (Or.inl rfl))
      simp only [h1', h2', ↓reduceIte, add_zero, le_refl]
    · simp only [hx, hy, ↓reduceIte, union_empty, card_empty, Sym2.mem_iff]
      have h1' : ¬ ∃ z ∈ S, z = x ∨ z = y := by
        rintro ⟨z, hz, rfl | rfl⟩ <;> contradiction
      have h2' : ¬ ∀ z, z = x ∨ z = y → z ∈ S := fun h => hx (h x (Or.inl rfl))
      simp only [h1', h2', ↓reduceIte, add_zero, le_refl]

private lemma exists_perm_avoid (P₁ P₂ A₁ A₂ : Finset (Fin 17))
    (eP : P₂ ≃ P₁)
    (h1 : Disjoint P₁ A₁) (h2 : Disjoint P₂ A₂)
    (hcard : A₁.card + A₂.card + P₁.card ≤ 17) :
    ∃ σ : Equiv.Perm (Fin 17),
      (∀ (x : P₂), σ x.1 = (eP x).1) ∧ Disjoint (A₂.image σ) A₁ := by
  classical
  have hPcard : P₂.card = P₁.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr eP
  have hU1 : A₂.card ≤ (univ \ (P₁ ∪ A₁)).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_union_of_disjoint h1]
    omega
  obtain ⟨B₁, hB1sub, hB1card⟩ := exists_subset_card_eq hU1
  have hB1P : Disjoint P₁ B₁ := by
    rw [disjoint_right]
    intro x hx hxp
    exact (mem_sdiff.mp (hB1sub hx)).2 (mem_union_left _ hxp)
  have hB1A : Disjoint B₁ A₁ := by
    rw [disjoint_left]
    intro x hx hxa
    exact (mem_sdiff.mp (hB1sub hx)).2 (mem_union_right _ hxa)
  let eA : A₂ ≃ B₁ := Finset.equivOfCardEq hB1card.symm
  have hRcard : (univ \ (P₂ ∪ A₂)).card = (univ \ (P₁ ∪ B₁)).card := by
    rw [card_sdiff, card_sdiff, inter_univ, inter_univ,
      card_union_of_disjoint h2, card_union_of_disjoint hB1P, hPcard, hB1card]
  let eR : (univ \ (P₂ ∪ A₂) : Finset (Fin 17)) ≃ (univ \ (P₁ ∪ B₁) : Finset (Fin 17)) :=
    Finset.equivOfCardEq hRcard
  let f : Fin 17 → Fin 17 := fun x =>
    if hx : x ∈ P₂ then (eP ⟨x, hx⟩).1
    else if ha : x ∈ A₂ then (eA ⟨x, ha⟩).1
    else (eR ⟨x, mem_sdiff.mpr ⟨mem_univ _, by simp [hx, ha]⟩⟩).1
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ P₂ <;> by_cases hy : y ∈ P₂
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (eP.injective (Subtype.ext hxy))
    · by_cases hay : y ∈ A₂
      · simp only [f, dif_pos hx, dif_neg hy, dif_pos hay] at hxy
        exact False.elim (disjoint_left.mp hB1P (eP ⟨x, hx⟩).2 (hxy ▸ (eA ⟨y, hay⟩).2))
      · simp only [f, dif_pos hx, dif_neg hy, dif_neg hay] at hxy
        have hm := (mem_sdiff.mp (eR ⟨y, mem_sdiff.mpr ⟨mem_univ _, by simp [hy, hay]⟩⟩).2).2
        exact False.elim (hm (mem_union_left _ (hxy ▸ (eP ⟨x, hx⟩).2)))
    · by_cases hax : x ∈ A₂
      · simp only [f, dif_neg hx, dif_pos hax, dif_pos hy] at hxy
        exact False.elim (disjoint_left.mp hB1P (eP ⟨y, hy⟩).2 (hxy.symm ▸ (eA ⟨x, hax⟩).2))
      · simp only [f, dif_neg hx, dif_neg hax, dif_pos hy] at hxy
        have hm := (mem_sdiff.mp (eR ⟨x, mem_sdiff.mpr ⟨mem_univ _, by simp [hx, hax]⟩⟩).2).2
        exact False.elim (hm (mem_union_left _ (hxy.symm ▸ (eP ⟨y, hy⟩).2)))
    · by_cases hax : x ∈ A₂ <;> by_cases hay : y ∈ A₂
      · simp only [f, dif_neg hx, dif_pos hax, dif_neg hy, dif_pos hay] at hxy
        exact congrArg Subtype.val (eA.injective (Subtype.ext hxy))
      · simp only [f, dif_neg hx, dif_pos hax, dif_neg hy, dif_neg hay] at hxy
        have hm := (mem_sdiff.mp (eR ⟨y, mem_sdiff.mpr ⟨mem_univ _, by simp [hy, hay]⟩⟩).2).2
        exact False.elim (hm (mem_union_right _ (hxy ▸ (eA ⟨x, hax⟩).2)))
      · simp only [f, dif_neg hx, dif_neg hax, dif_neg hy, dif_pos hay] at hxy
        have hm := (mem_sdiff.mp (eR ⟨x, mem_sdiff.mpr ⟨mem_univ _, by simp [hx, hax]⟩⟩).2).2
        exact False.elim (hm (mem_union_right _ (hxy.symm ▸ (eA ⟨y, hay⟩).2)))
      · simp only [f, dif_neg hx, dif_neg hax, dif_neg hy, dif_neg hay] at hxy
        exact congrArg Subtype.val (eR.injective (Subtype.ext hxy))
  let σ : Equiv.Perm (Fin 17) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, ?_, ?_⟩
  · intro x
    change f x.1 = (eP x).1
    simp [f, x.2]
  · rw [disjoint_left]
    intro y hy hy1
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxp : x ∉ P₂ := disjoint_right.mp h2 hx
    have hfx : σ x ∈ B₁ := by
      change f x ∈ B₁
      simp [f, hxp, hx]
    exact disjoint_left.mp hB1A hfx hy1

lemma exists_perm_avoid_1 (c₁ c₂ : Fin 17) (A₁ A₂ : Finset (Fin 17))
    (hc₁ : c₁ ∉ A₁) (hc₂ : c₂ ∉ A₂) (hcard : A₁.card + A₂.card + 1 ≤ 17) :
    ∃ σ : Equiv.Perm (Fin 17), σ c₂ = c₁ ∧ Disjoint (A₂.image σ) A₁ := by
  let eP : ({c₂} : Finset (Fin 17)) ≃ ({c₁} : Finset (Fin 17)) :=
    Finset.equivOfCardEq (by simp)
  obtain ⟨σ, hσ, hdisj⟩ := exists_perm_avoid {c₁} {c₂} A₁ A₂ eP
    (disjoint_singleton_left.mpr hc₁) (disjoint_singleton_left.mpr hc₂)
    (by simpa using hcard)
  refine ⟨σ, ?_, hdisj⟩
  have h1 := hσ ⟨c₂, mem_singleton_self c₂⟩
  have h2 := mem_singleton.mp (eP ⟨c₂, mem_singleton_self c₂⟩).2
  exact h1.trans h2

lemma exists_perm_avoid_2 (c₁ c₂ d₁ d₂ : Fin 17) (hc : c₁ ≠ c₂) (hd : d₁ ≠ d₂)
    (A₁ A₂ : Finset (Fin 17))
    (hc₁ : c₁ ∉ A₁) (hc₂ : c₂ ∉ A₁) (hd₁ : d₁ ∉ A₂) (hd₂ : d₂ ∉ A₂)
    (hcard : A₁.card + A₂.card + 2 ≤ 17) :
    ∃ σ : Equiv.Perm (Fin 17), σ d₁ = c₁ ∧ σ d₂ = c₂ ∧ Disjoint (A₂.image σ) A₁ := by
  let P₁ : Finset (Fin 17) := {c₁, c₂}
  let P₂ : Finset (Fin 17) := {d₁, d₂}
  let eP : P₂ ≃ P₁ :=
    { toFun := fun x => if x.1 = d₁ then ⟨c₁, by simp [P₁]⟩ else ⟨c₂, by simp [P₁]⟩
      invFun := fun y => if y.1 = c₁ then ⟨d₁, by simp [P₂]⟩ else ⟨d₂, by simp [P₂]⟩
      left_inv := by
        rintro ⟨x, hx⟩
        simp only [P₂, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [Ne.symm hd, Ne.symm hc]
      right_inv := by
        rintro ⟨y, hy⟩
        simp only [P₁, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp
        · simp [Ne.symm hc, Ne.symm hd] }
  have hP1 : P₁.card = 2 := card_pair hc
  have hdis1 : Disjoint P₁ A₁ := by
    rw [disjoint_left]
    intro x hx
    simp only [P₁, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdis2 : Disjoint P₂ A₂ := by
    rw [disjoint_left]
    intro x hx
    simp only [P₂, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨σ, hσ, hdisj⟩ := exists_perm_avoid P₁ P₂ A₁ A₂ eP hdis1 hdis2 (by omega)
  refine ⟨σ, ?_, ?_, hdisj⟩
  · have h := hσ ⟨d₁, by simp [P₂]⟩
    simpa [eP] using h
  · have h := hσ ⟨d₂, by simp [P₂]⟩
    simpa [eP, Ne.symm hd] using h

/-! ### Section 3: Minimal counterexample structural reductions -/

def cutEdges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∃ x ∈ A, x ∈ e) ∧ (∃ y ∉ A, y ∈ e))

lemma cutEdges_compl {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : cutEdges G Aᶜ = cutEdges G A := by
  ext e
  simp only [cutEdges, mem_filter, mem_compl]
  tauto

lemma mem_cutEdges_mk {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    s(x, y) ∈ cutEdges G A ↔ G.Adj x y := by
  simp only [cutEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  refine ⟨fun h => h.1, fun h => ⟨h, ⟨x, hx, Sym2.mem_mk_left _ _⟩, ⟨y, hy, Sym2.mem_mk_right _ _⟩⟩⟩

lemma exists_endpoints_of_mem_cutEdges {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {e : Sym2 V} (he : e ∈ cutEdges G A) :
    ∃ x ∈ A, ∃ y ∉ A, e = s(x, y) ∧ G.Adj x y := by
  obtain ⟨heG, ⟨x, hxA, hxe⟩, ⟨y, hyA, hye⟩⟩ := mem_filter.mp he
  have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
  have heq : e = s(x, y) := by
    induction e with
    | h u v =>
      simp only [Sym2.mem_iff] at hxe hye
      rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
      · exact False.elim (hxy rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (hxy rfl)
  subst heq
  exact ⟨x, hxA, y, hyA, rfl, SimpleGraph.mem_edgeFinset.mp heG⟩

lemma degree_eq_card_edgeFinset_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.edgeFinset.filter (fun e => v ∈ e)).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun y _ => s(v, y)) ?_ ?_ ?_
  · intro y hy
    rw [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨(G.mem_neighborFinset v y).mp hy, Sym2.mem_mk_left _ _⟩
  · intro y₁ _ y₂ _ h
    exact (Sym2.congr_right).mp h
  · intro e he
    rw [mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    exact ⟨y, (G.mem_neighborFinset v y).mpr he.1, rfl⟩

lemma sum_degrees_subset_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    ∑ x ∈ A, G.degree x =
      2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)).card + (cutEdges G A).card := by
  simp_rw [← degree_eq_card_edgeFinset_filter]
  have h1 : ∑ x ∈ A, (G.edgeFinset.filter (fun e => x ∈ e)).card =
      ∑ e ∈ G.edgeFinset, (A.filter (fun x => x ∈ e)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [h1, cutEdges, card_filter, card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hne := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  induction e with
  | h x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hne
    have hfilt : A.filter (fun z => z ∈ s(x, y)) =
        (if x ∈ A then {x} else ∅) ∪ (if y ∈ A then {y} else ∅) := by
      ext z
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, Sym2.mem_iff] <;> grind
    rw [hfilt]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [hx, hy, ↓reduceIte, Sym2.mem_iff]
      have hc : ({x} ∪ {y} : Finset V).card = 2 := by
        rw [card_union_of_disjoint (disjoint_singleton.mpr hxy), card_singleton, card_singleton]
      rw [hc]
      have ha : ∀ z, z = x ∨ z = y → z ∈ A := by rintro z (rfl | rfl) <;> assumption
      have hb : ¬ ((∃ z ∈ A, z = x ∨ z = y) ∧ (∃ z ∉ A, z = x ∨ z = y)) := by
        rintro ⟨_, z, hz, rfl | rfl⟩ <;> contradiction
      simp [ha, hb]
    · simp only [hx, hy, ↓reduceIte, union_empty, card_singleton, Sym2.mem_iff]
      have ha : ¬ ∀ z, z = x ∨ z = y → z ∈ A := fun h => hy (h y (Or.inr rfl))
      have hb : (∃ z ∈ A, z = x ∨ z = y) ∧ (∃ z ∉ A, z = x ∨ z = y) :=
        ⟨⟨x, hx, Or.inl rfl⟩, ⟨y, hy, Or.inr rfl⟩⟩
      simp only [ha, hb, and_self, ↓reduceIte, mul_zero, zero_add]
    · simp only [hx, hy, ↓reduceIte, empty_union, card_singleton, Sym2.mem_iff]
      have ha : ¬ ∀ z, z = x ∨ z = y → z ∈ A := fun h => hx (h x (Or.inl rfl))
      have hb : (∃ z ∈ A, z = x ∨ z = y) ∧ (∃ z ∉ A, z = x ∨ z = y) :=
        ⟨⟨y, hy, Or.inr rfl⟩, ⟨x, hx, Or.inl rfl⟩⟩
      simp only [ha, hb, and_self, ↓reduceIte, mul_zero, zero_add]
    · simp only [hx, hy, ↓reduceIte, union_empty, card_empty, Sym2.mem_iff]
      have ha : ¬ ∀ z, z = x ∨ z = y → z ∈ A := fun h => hx (h x (Or.inl rfl))
      have hb : ¬ ((∃ z ∈ A, z = x ∨ z = y) ∧ (∃ z ∉ A, z = x ∨ z = y)) := by
        rintro ⟨⟨z, hz, rfl | rfl⟩, _⟩ <;> contradiction
      simp only [ha, hb, ↓reduceIte, mul_zero, add_zero]

/-- Helper: in any graph of max degree ≤ 4, if `u` has degree ≤ 2 and `G - u` has a good
coloring, then `G` has a good coloring, with the edges incident to `u` receiving 2-colors. -/
lemma extend_deg_le_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4) (u : V) (hdu : G.degree u ≤ 2)
    {c₀ : Sym2 V → Fin 1 ⊕ Fin 17}
    (hc₀ : IsValidOn G (G.edgeFinset.filter (fun e => u ∉ e)) c₀) :
    ∃ c : Sym2 V → Fin 1 ⊕ Fin 17,
      IsValidOn G G.edgeFinset c ∧
      (∀ e ∈ G.edgeFinset, u ∉ e → c e = c₀ e) ∧
      (∀ e ∈ G.edgeFinset, u ∈ e → ∃ k : Fin 17, c e = Sum.inr k) := by
  let E₀ := G.edgeFinset.filter (fun e => u ∉ e)
  have hbad_E0 : ∀ w ∈ G.neighborFinset u,
      (E₀.filter (fun f => ¬ apart G s(u, w) f)).card ≤ 15 := by
    intro w hw
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    let Nu := (G.neighborFinset u).erase w
    let Nw := (G.neighborFinset w).erase u
    have hsub : E₀.filter (fun f => ¬ apart G s(u, w) f) ⊆
        (Nu.biUnion (fun z => E₀.filter (fun f => z ∈ f))) ∪
        (Nw.biUnion (fun z => E₀.filter (fun f => z ∈ f))) := by
      intro f hf
      obtain ⟨hfE, hbad⟩ := mem_filter.mp hf
      obtain ⟨hfG, huf⟩ := mem_filter.mp hfE
      have hne : f ≠ s(u, w) := fun h => huf (h ▸ Sym2.mem_mk_left u w)
      obtain ⟨z, hz, hzf⟩ := cover_not_apart (SimpleGraph.mem_edgeFinset.mp hfG) hne hbad
      rcases mem_union.mp hz with hzu | hzw
      · exact mem_union_left _ (mem_biUnion.mpr ⟨z, hzu, mem_filter.mpr ⟨hfE, hzf⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨z, hzw, mem_filter.mpr ⟨hfE, hzf⟩⟩)
    have hNu_deg : ∀ z ∈ Nu, (E₀.filter (fun f => z ∈ f)).card ≤ 3 := by
      intro z hz
      have huz : G.Adj u z := (G.mem_neighborFinset u z).mp (mem_of_mem_erase hz)
      have hsubz : E₀.filter (fun f => z ∈ f) ⊆
          (G.edgeFinset.filter (fun f => z ∈ f)).erase s(u, z) := by
        intro f hf
        obtain ⟨hfE, hzf⟩ := mem_filter.mp hf
        obtain ⟨hfG, huf⟩ := mem_filter.mp hfE
        exact mem_erase.mpr ⟨fun h => huf (h ▸ Sym2.mem_mk_left u z), mem_filter.mpr ⟨hfG, hzf⟩⟩
      have hmem : s(u, z) ∈ G.edgeFinset.filter (fun f => z ∈ f) :=
        mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huz, Sym2.mem_mk_right u z⟩
      have h1 := (card_le_card hsubz).trans (le_of_eq (card_erase_of_mem hmem))
      rw [degree_eq_card_edgeFinset_filter] at h1
      have hdz := (G.degree_le_maxDegree z).trans hd
      omega
    have hNw_deg : ∀ z ∈ Nw, (E₀.filter (fun f => z ∈ f)).card ≤ 4 := by
      intro z _
      have hsubz : E₀.filter (fun f => z ∈ f) ⊆ G.edgeFinset.filter (fun f => z ∈ f) :=
        filter_subset_filter _ (filter_subset _ _)
      have h1 := card_le_card hsubz
      rw [degree_eq_card_edgeFinset_filter] at h1
      exact h1.trans ((G.degree_le_maxDegree z).trans hd)
    have hNu_card : Nu.card ≤ 1 := by
      rw [card_erase_of_mem hw, G.card_neighborFinset_eq_degree]
      omega
    have hNw_card : Nw.card ≤ 3 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm),
        G.card_neighborFinset_eq_degree]
      have hdw := (G.degree_le_maxDegree w).trans hd
      omega
    have hc1 := card_biUnion_le_card_mul Nu (fun z => E₀.filter (fun f => z ∈ f)) 3 hNu_deg
    have hc2 := card_biUnion_le_card_mul Nw (fun z => E₀.filter (fun f => z ∈ f)) 4 hNw_deg
    have hc3 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hcardN : (G.neighborFinset u).card ≤ 2 := by
    rwa [G.card_neighborFinset_eq_degree]
  interval_cases hcn : (G.neighborFinset u).card
  · have hE : G.edgeFinset = E₀ := by
      ext e
      simp only [E₀, mem_filter]
      refine ⟨fun he => ⟨he, fun hu => ?_⟩, fun h => h.1⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
      have hw : w ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u w).mpr (SimpleGraph.mem_edgeFinset.mp he)
      rw [card_eq_zero.mp hcn] at hw
      exact notMem_empty w hw
    refine ⟨c₀, by rwa [hE], fun _ _ _ => rfl, fun e he hu => ?_⟩
    rw [hE] at he
    exact False.elim ((mem_filter.mp he).2 hu)
  · obtain ⟨w, hw⟩ := card_eq_one.mp hcn
    have hwm : w ∈ G.neighborFinset u := by rw [hw]; exact mem_singleton_self w
    have hnot : s(u, w) ∉ E₀ := fun h => (mem_filter.mp h).2 (Sym2.mem_mk_left u w)
    obtain ⟨k, hk⟩ := validOn_extend_two hc₀ s(u, w) hnot ((hbad_E0 w hwm).trans (by omega))
    have hE : G.edgeFinset = insert s(u, w) E₀ := by
      ext e
      simp only [E₀, mem_insert, mem_filter]
      constructor
      · intro he
        by_cases hu : u ∈ e
        · left
          obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hu
          have hz : z ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u z).mpr (SimpleGraph.mem_edgeFinset.mp he)
          rw [hw, mem_singleton] at hz
          rw [hz]
        · exact Or.inr ⟨he, hu⟩
      · rintro (rfl | ⟨he, _⟩)
        · exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset u w).mp hwm)
        · exact he
    have hk' : IsValidOn G G.edgeFinset (fun f => if f = s(u, w) then Sum.inr k else c₀ f) := by
      rwa [hE]
    refine ⟨fun f => if f = s(u, w) then Sum.inr k else c₀ f, hk', ?_, ?_⟩
    · intro e _ hu
      exact if_neg (fun (h : e = s(u, w)) => hu (h ▸ Sym2.mem_mk_left u w))
    · intro e he hu
      rw [hE, mem_insert] at he
      rcases he with rfl | he0
      · exact ⟨k, if_pos rfl⟩
      · exact False.elim ((mem_filter.mp he0).2 hu)
  · obtain ⟨w₁, w₂, hwne, hw⟩ := card_eq_two.mp hcn
    have hw1m : w₁ ∈ G.neighborFinset u := by rw [hw]; simp
    have hw2m : w₂ ∈ G.neighborFinset u := by rw [hw]; simp
    have hnot1 : s(u, w₁) ∉ E₀ := fun h => (mem_filter.mp h).2 (Sym2.mem_mk_left u w₁)
    obtain ⟨k₁, hk₁⟩ := validOn_extend_two hc₀ s(u, w₁) hnot1 ((hbad_E0 w₁ hw1m).trans (by omega))
    have hne12 : s(u, w₂) ≠ s(u, w₁) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h', _⟩
      · exact hwne rfl
      · exact (G.ne_of_adj ((G.mem_neighborFinset u w₁).mp hw1m)) h'
    have hnot2 : s(u, w₂) ∉ insert s(u, w₁) E₀ := by
      simp [hne12, E₀]
    have hbad2 : ((insert s(u, w₁) E₀).filter (fun f => ¬ apart G s(u, w₂) f)).card ≤ 16 := by
      have hsub : (insert s(u, w₁) E₀).filter (fun f => ¬ apart G s(u, w₂) f) ⊆
          insert s(u, w₁) (E₀.filter (fun f => ¬ apart G s(u, w₂) f)) := by
        intro f hf
        obtain ⟨hf1, hbad⟩ := mem_filter.mp hf
        rcases mem_insert.mp hf1 with rfl | hf0
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hf0, hbad⟩)
      have hle := (card_le_card hsub).trans (card_insert_le _ _)
      have hb := hbad_E0 w₂ hw2m
      omega
    obtain ⟨k₂, hk₂⟩ := validOn_extend_two hk₁ s(u, w₂) hnot2 hbad2
    have hE : G.edgeFinset = insert s(u, w₂) (insert s(u, w₁) E₀) := by
      ext e
      simp only [E₀, mem_insert, mem_filter]
      constructor
      · intro he
        by_cases hu : u ∈ e
        · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hu
          have hz : z ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u z).mpr (SimpleGraph.mem_edgeFinset.mp he)
          rw [hw, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨he, hu⟩)
      · rintro (rfl | rfl | ⟨he, _⟩)
        · exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset u w₂).mp hw2m)
        · exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset u w₁).mp hw1m)
        · exact he
    have hk₂' : IsValidOn G G.edgeFinset
        (fun f => if f = s(u, w₂) then Sum.inr k₂ else if f = s(u, w₁) then Sum.inr k₁ else c₀ f) := by
      rwa [hE]
    refine ⟨_, hk₂', ?_, ?_⟩
    · intro e _ hu
      have hne1 : e ≠ s(u, w₁) := fun h => hu (h ▸ Sym2.mem_mk_left u w₁)
      have hne2 : e ≠ s(u, w₂) := fun h => hu (h ▸ Sym2.mem_mk_left u w₂)
      simp [hne1, hne2]
    · intro e he hu
      rw [hE, mem_insert, mem_insert] at he
      rcases he with rfl | rfl | he0
      · exact ⟨k₂, if_pos rfl⟩
      · exact ⟨k₁, by simp [Ne.symm hne12]⟩
      · exact False.elim ((mem_filter.mp he0).2 hu)

lemma hasPacking_of_deg_le_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    (ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (u : V) (hdu : G.degree u ≤ 2) : HasPacking G 1 17 := by
  classical
  let W := {x : V // x ≠ u}
  let H : SimpleGraph W := G.induce {x : V | x ≠ u}
  have hcardW : Fintype.card W < Fintype.card V := by
    have h1 : Fintype.card W = Fintype.card V - 1 := by
      have hc := Fintype.card_subtype_compl (fun x : V => x = u)
      simp [W, Fintype.card_unique] at hc ⊢
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have hdH : H.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    have hsub : (H.neighborFinset x).map (Function.Embedding.subtype _) ⊆ G.neighborFinset x.1 := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset x.1 z.1).mpr ((H.mem_neighborFinset x z).mp hz)
    have hle := card_le_card hsub
    rw [card_map, H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((G.degree_le_maxDegree x.1).trans hd)
  obtain ⟨cH, hcH⟩ := validOn_of_hasPacking (ih_vert H hcardW hdH)
  let f₀ : V → V → Fin 1 ⊕ Fin 17 := fun x y =>
    if hx : x ≠ u then if hy : y ≠ u then cH s(⟨x, hx⟩, ⟨y, hy⟩) else Sum.inl 0
    else Sum.inl 0
  have hf₀_symm : ∀ x y, f₀ x y = f₀ y x := by
    intro x y
    by_cases hx : x = u <;> by_cases hy : y = u <;> simp [f₀, hx, hy, Sym2.eq_swap]
  let c₀ : Sym2 V → Fin 1 ⊕ Fin 17 := Sym2.lift ⟨f₀, hf₀_symm⟩
  have hc₀ : IsValidOn G (G.edgeFinset.filter (fun e => u ∉ e)) c₀ := by
    intro e he f hf hef hcol x hx y hy
    obtain ⟨heG, hue⟩ := mem_filter.mp he
    obtain ⟨hfG, huf⟩ := mem_filter.mp hf
    induction e with
    | h a b =>
      induction f with
      | h c d =>
        have ha : a ≠ u := fun h => hue (h ▸ Sym2.mem_mk_left a b)
        have hb : b ≠ u := fun h => hue (h ▸ Sym2.mem_mk_right a b)
        have hc : c ≠ u := fun h => huf (h ▸ Sym2.mem_mk_left c d)
        have hd' : d ≠ u := fun h => huf (h ▸ Sym2.mem_mk_right c d)
        have he' : s((⟨a, ha⟩ : W), (⟨b, hb⟩ : W)) ∈ H.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp heG : G.Adj a b)
        have hf' : s((⟨c, hc⟩ : W), (⟨d, hd'⟩ : W)) ∈ H.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp hfG : G.Adj c d)
        have hne' : s((⟨a, ha⟩ : W), (⟨b, hb⟩ : W)) ≠ s((⟨c, hc⟩ : W), (⟨d, hd'⟩ : W)) := by
          intro h
          apply hef
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h1; cases h2; rfl
          · cases h1; cases h2; exact Sym2.eq_swap
        have hce : c₀ s(a, b) = cH s(⟨a, ha⟩, ⟨b, hb⟩) := by simp [c₀, f₀, ha, hb]
        have hcf : c₀ s(c, d) = cH s(⟨c, hc⟩, ⟨d, hd'⟩) := by simp [c₀, f₀, hc, hd']
        rw [hce, hcf] at hcol
        rw [hce]
        have hxu : x ≠ u := fun h => hue (h ▸ hx)
        have hyu : y ≠ u := fun h => huf (h ▸ hy)
        have hx' : (⟨x, hxu⟩ : W) ∈ s(⟨a, ha⟩, ⟨b, hb⟩) := by
          simp only [Sym2.mem_iff] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        have hy' : (⟨y, hyu⟩ : W) ∈ s(⟨c, hc⟩, ⟨d, hd'⟩) := by
          simp only [Sym2.mem_iff] at hy ⊢
          rcases hy with rfl | rfl <;> simp
        obtain ⟨hxy, hadj⟩ := hcH _ he' _ hf' hne' hcol ⟨x, hxu⟩ hx' ⟨y, hyu⟩ hy'
        exact ⟨fun h => hxy (Subtype.ext h), fun k hk hg => hadj k hk hg⟩
  obtain ⟨c, hc, _, _⟩ := extend_deg_le_two hd u hdu hc₀
  exact hasPacking_of_validOn hc

lemma hasPacking_of_cut_zero {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    (ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (A : Finset V) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hcut : cutEdges G A = ∅) :
    HasPacking G 1 17 := by
  classical
  let G₁ : SimpleGraph {x : V // x ∈ A} := G.induce {x : V | x ∈ A}
  let G₂ : SimpleGraph {x : V // x ∈ Aᶜ} := G.induce {x : V | x ∈ Aᶜ}
  have hsumA : A.card + Aᶜ.card = Fintype.card V := by
    rw [card_compl, Nat.add_sub_of_le (card_le_univ A)]
  have hc1 : Fintype.card {x : V // x ∈ A} < Fintype.card V := by
    rw [Fintype.card_coe]; have := card_pos.mpr hAc; omega
  have hc2 : Fintype.card {x : V // x ∈ Aᶜ} < Fintype.card V := by
    rw [Fintype.card_coe]; have := card_pos.mpr hA; omega
  have hd1 : G₁.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    have hsub : (G₁.neighborFinset x).map (Function.Embedding.subtype _) ⊆ G.neighborFinset x.1 := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset x.1 z.1).mpr ((G₁.mem_neighborFinset x z).mp hz)
    have hle := card_le_card hsub
    rw [card_map, G₁.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((G.degree_le_maxDegree x.1).trans hd)
  have hd2 : G₂.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    have hsub : (G₂.neighborFinset x).map (Function.Embedding.subtype _) ⊆ G.neighborFinset x.1 := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset x.1 z.1).mpr ((G₂.mem_neighborFinset x z).mp hz)
    have hle := card_le_card hsub
    rw [card_map, G₂.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((G.degree_le_maxDegree x.1).trans hd)
  obtain ⟨c₁, hc₁⟩ := validOn_of_hasPacking (ih_vert G₁ hc1 hd1)
  obtain ⟨c₂, hc₂⟩ := validOn_of_hasPacking (ih_vert G₂ hc2 hd2)
  have hnocross : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∈ A) := by
    intro x y hadj
    constructor
    · intro hx; by_contra hy
      have hm := (mem_cutEdges_mk hx hy).mpr hadj
      rw [hcut] at hm; exact notMem_empty _ hm
    · intro hy; by_contra hx
      have hm := (mem_cutEdges_mk hy hx).mpr hadj.symm
      rw [hcut] at hm; exact notMem_empty _ hm
  let f₀ : V → V → Fin 1 ⊕ Fin 17 := fun x y =>
    if hx : x ∈ A then
      if hy : y ∈ A then c₁ s(⟨x, hx⟩, ⟨y, hy⟩) else Sum.inl 0
    else
      if hy : y ∈ A then Sum.inl 0
      else c₂ s(⟨x, mem_compl.mpr hx⟩, ⟨y, mem_compl.mpr hy⟩)
  have hf₀_symm : ∀ x y, f₀ x y = f₀ y x := by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f₀, hx, hy, Sym2.eq_swap]
  let c : Sym2 V → Fin 1 ⊕ Fin 17 := Sym2.lift ⟨f₀, hf₀_symm⟩
  apply hasPacking_of_validOn (c := c)
  intro e he f hf hef hcol x hx y hy
  induction e with
  | h a b =>
    induction f with
    | h u w =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      have huw : G.Adj u w := SimpleGraph.mem_edgeFinset.mp hf
      by_cases ha : a ∈ A <;> by_cases hu : u ∈ A
      · have hb : b ∈ A := (hnocross a b hab).mp ha
        have hw : w ∈ A := (hnocross u w huw).mp hu
        have hce : c s(a, b) = c₁ s(⟨a, ha⟩, ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
        have hcf : c s(u, w) = c₁ s(⟨u, hu⟩, ⟨w, hw⟩) := by simp [c, f₀, hu, hw]
        rw [hce, hcf] at hcol; rw [hce]
        have hxA : x ∈ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        have hyA : y ∈ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
        have hne' : s((⟨a, ha⟩ : {z // z ∈ A}), (⟨b, hb⟩ : {z // z ∈ A})) ≠
            s((⟨u, hu⟩ : {z // z ∈ A}), (⟨w, hw⟩ : {z // z ∈ A})) := by
          intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h1; cases h2; rfl
          · cases h1; cases h2; exact Sym2.eq_swap
        have hx' : (⟨x, hxA⟩ : {z // z ∈ A}) ∈ s(⟨a, ha⟩, ⟨b, hb⟩) := by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
        have hy' : (⟨y, hyA⟩ : {z // z ∈ A}) ∈ s(⟨u, hu⟩, ⟨w, hw⟩) := by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp
        obtain ⟨hxy, hadj⟩ := hc₁ _ (SimpleGraph.mem_edgeFinset.mpr hab) _
          (SimpleGraph.mem_edgeFinset.mpr huw) hne' hcol ⟨x, hxA⟩ hx' ⟨y, hyA⟩ hy'
        exact ⟨fun h => hxy (Subtype.ext h), fun k hk hg => hadj k hk hg⟩
      · have hb : b ∈ A := (hnocross a b hab).mp ha
        have hw : w ∉ A := fun h => hu ((hnocross u w huw).mpr h)
        have hxA : x ∈ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        have hyA : y ∉ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
        exact ⟨fun h => hyA (h ▸ hxA), fun _ _ hadj => hyA ((hnocross x y hadj).mp hxA)⟩
      · have hb : b ∉ A := fun h => ha ((hnocross a b hab).mpr h)
        have hw : w ∈ A := (hnocross u w huw).mp hu
        have hxA : x ∉ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        have hyA : y ∈ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
        exact ⟨fun h => hxA (h.symm ▸ hyA), fun _ _ hadj => hxA ((hnocross x y hadj).mpr hyA)⟩
      · have hb : b ∉ A := fun h => ha ((hnocross a b hab).mpr h)
        have hw : w ∉ A := fun h => hu ((hnocross u w huw).mpr h)
        have hce : c s(a, b) = c₂ s(⟨a, mem_compl.mpr ha⟩, ⟨b, mem_compl.mpr hb⟩) := by
          simp [c, f₀, ha, hb]
        have hcf : c s(u, w) = c₂ s(⟨u, mem_compl.mpr hu⟩, ⟨w, mem_compl.mpr hw⟩) := by
          simp [c, f₀, hu, hw]
        rw [hce, hcf] at hcol; rw [hce]
        have hxA : x ∈ Aᶜ := by
          rw [mem_compl]; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        have hyA : y ∈ Aᶜ := by
          rw [mem_compl]; rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
        have hne' : s((⟨a, mem_compl.mpr ha⟩ : {z // z ∈ Aᶜ}), (⟨b, mem_compl.mpr hb⟩ : {z // z ∈ Aᶜ})) ≠
            s((⟨u, mem_compl.mpr hu⟩ : {z // z ∈ Aᶜ}), (⟨w, mem_compl.mpr hw⟩ : {z // z ∈ Aᶜ})) := by
          intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h1; cases h2; rfl
          · cases h1; cases h2; exact Sym2.eq_swap
        have hx' : (⟨x, hxA⟩ : {z // z ∈ Aᶜ}) ∈
            s(⟨a, mem_compl.mpr ha⟩, ⟨b, mem_compl.mpr hb⟩) := by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
        have hy' : (⟨y, hyA⟩ : {z // z ∈ Aᶜ}) ∈
            s(⟨u, mem_compl.mpr hu⟩, ⟨w, mem_compl.mpr hw⟩) := by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp
        obtain ⟨hxy, hadj⟩ := hc₂ _ (SimpleGraph.mem_edgeFinset.mpr hab) _
          (SimpleGraph.mem_edgeFinset.mpr huw) hne' hcol ⟨x, hxA⟩ hx' ⟨y, hyA⟩ hy'
        exact ⟨fun h => hxy (Subtype.ext h), fun k hk hg => hadj k hk hg⟩

lemma preconnected_of_cut_nonempty {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → (cutEdges G A).Nonempty) :
    G.Preconnected := by
  classical
  intro u v
  by_contra hnr
  let A : Finset V := univ.filter (fun w => G.Reachable u w)
  have hA : A.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl u⟩⟩
  have hAc : Aᶜ.Nonempty := ⟨v, mem_compl.mpr (fun hv => hnr (mem_filter.mp hv).2)⟩
  obtain ⟨e, he⟩ := hcut A hA hAc
  obtain ⟨x, hxA, y, hyA, _, hxy⟩ := exists_endpoints_of_mem_cutEdges he
  exact hyA (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxA).2.trans hxy.reachable⟩)

private def addApex {V : Type} (G : SimpleGraph V) (A : Finset V) (S : Finset V) :
    SimpleGraph (Option {x : V // x ∈ A}) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x.1 y.1
    | some x, none => x.1 ∈ S
    | none, some y => y.1 ∈ S
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x.1 h⟩

private instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A S : Finset V) : DecidableRel (addApex G A S).Adj := by
  rintro (_ | x) (_ | y) <;> dsimp [addApex] <;> infer_instance

private lemma addApex_degree_none {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (hSA : S ⊆ A) :
    (addApex G A S).degree none = S.card := by
  rw [← (addApex G A S).card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun a ha => match a with
      | some x => x.1
      | none => False.elim (by rw [SimpleGraph.mem_neighborFinset] at ha; exact ha)) ?_ ?_ ?_
  · rintro (_ | x) ha
    · rw [SimpleGraph.mem_neighborFinset] at ha; exact False.elim ha
    · rw [SimpleGraph.mem_neighborFinset] at ha; exact ha
  · rintro (_ | x) ha (_ | y) hb h
    · rfl
    · rw [SimpleGraph.mem_neighborFinset] at ha; exact False.elim ha
    · rw [SimpleGraph.mem_neighborFinset] at hb; exact False.elim hb
    · exact congrArg some (Subtype.ext h)
  · intro s hs
    exact ⟨some ⟨s, hSA hs⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hs, rfl⟩

private lemma addApex_degree_some_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V)
    (hcross : ∀ x ∈ S, ∃ y ∉ A, G.Adj x y) (x : {x : V // x ∈ A}) :
    (addApex G A S).degree (some x) ≤ G.degree x.1 := by
  classical
  rw [← (addApex G A S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases hxS : x.1 ∈ S
  · obtain ⟨y₀, hy₀A, hxy₀⟩ := hcross x.1 hxS
    refine Finset.card_le_card_of_injOn
      (fun a => match a with | some z => z.1 | none => y₀) ?_ ?_
    · rintro (_ | z) hz
      · exact (G.mem_neighborFinset x.1 y₀).mpr hxy₀
      · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz
        exact (G.mem_neighborFinset x.1 z.1).mpr hz
    · rintro (_ | z₁) _ (_ | z₂) _ h
      · rfl
      · dsimp at h; exact False.elim (hy₀A (h ▸ z₂.2))
      · dsimp at h; exact False.elim (hy₀A (h.symm ▸ z₁.2))
      · dsimp at h; exact congrArg some (Subtype.ext h)
  · refine Finset.card_le_card_of_injOn
      (fun a => match a with | some z => z.1 | none => x.1) ?_ ?_
    · rintro (_ | z) hz
      · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz
        exact False.elim (hxS hz)
      · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz
        exact (G.mem_neighborFinset x.1 z.1).mpr hz
    · rintro (_ | z₁) hz₁ (_ | z₂) hz₂ h
      · rfl
      · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz₁
        exact False.elim (hxS hz₁)
      · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz₂
        exact False.elim (hxS hz₂)
      · dsimp at h; exact congrArg some (Subtype.ext h)

private def addTwoLeaves {V : Type} (G : SimpleGraph V) (A : Finset V) (v : V) :
    SimpleGraph ({x : V // x ∈ A} ⊕ Bool) where
  Adj a b := match a, b with
    | .inl x, .inl y => G.Adj x.1 y.1
    | .inl x, .inr _ => x.1 = v
    | .inr _, .inl y => y.1 = v
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (x | b₁) (y | b₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | b) h
    · exact G.loopless.irrefl x.1 h
    · exact h⟩

private instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (v : V) : DecidableRel (addTwoLeaves G A v).Adj := by
  rintro (x | b₁) (y | b₂) <;> dsimp [addTwoLeaves] <;> infer_instance

lemma hasPacking_of_cut_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4) (hmin3 : ∀ v : V, 3 ≤ G.degree v)
    (ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (A : Finset V) (hcut : (cutEdges G A).card = 1) : HasPacking G 1 17 := by
  classical
  obtain ⟨e₀, he₀⟩ := card_eq_one.mp hcut
  have he₀_mem : e₀ ∈ cutEdges G A := by rw [he₀]; exact mem_singleton_self _
  obtain ⟨v, hvA, w, hwA, rfl, hvw⟩ := exists_endpoints_of_mem_cutEdges he₀_mem
  have honly : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = v ∧ y = w := by
    intro x hx y hy hadj
    have hm : s(x, y) ∈ cutEdges G A := (mem_cutEdges_mk hx hy).mpr hadj
    rw [he₀, mem_singleton, Sym2.eq_iff] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hwA hx)
  have hAcard : 3 ≤ A.card := by
    have hsub : (G.neighborFinset v).erase w ⊆ A.erase v := by
      intro z hz
      obtain ⟨hzw, hzv⟩ := mem_erase.mp hz
      have hadj : G.Adj v z := (G.mem_neighborFinset v z).mp hzv
      have hzA : z ∈ A := by
        by_contra hzn
        exact hzw (honly v hvA z hzn hadj).2
      exact mem_erase.mpr ⟨hadj.ne.symm, hzA⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset v w).mpr hvw),
      G.card_neighborFinset_eq_degree, card_erase_of_mem hvA] at hle
    have := hmin3 v; omega
  have hAccard : 3 ≤ Aᶜ.card := by
    have hsub : (G.neighborFinset w).erase v ⊆ Aᶜ.erase w := by
      intro z hz
      obtain ⟨hzv, hzw⟩ := mem_erase.mp hz
      have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hzw
      have hzAc : z ∈ Aᶜ := by
        rw [mem_compl]; intro hzA
        exact hzv (honly z hzA w hwA hadj.symm).1
      exact mem_erase.mpr ⟨hadj.ne.symm, hzAc⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset w v).mpr hvw.symm),
      G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_compl.mpr hwA)] at hle
    have := hmin3 w; omega
  have hsumA : A.card + Aᶜ.card = Fintype.card V := by
    rw [card_compl, Nat.add_sub_of_le (card_le_univ A)]
  let G₁ := addApex G A {v}
  let G₂ := addApex G Aᶜ {w}
  have hc1 : Fintype.card (Option {x : V // x ∈ A}) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  have hc2 : Fintype.card (Option {x : V // x ∈ Aᶜ}) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  have hd1 : G₁.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (_ | x)
    · rw [addApex_degree_none G A {v} (singleton_subset_iff.mpr hvA), card_singleton]; omega
    · refine (addApex_degree_some_le G A {v} ?_ x).trans ((G.degree_le_maxDegree x.1).trans hd)
      intro z hz; rw [mem_singleton.mp hz]; exact ⟨w, hwA, hvw⟩
  have hd2 : G₂.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (_ | x)
    · rw [addApex_degree_none G Aᶜ {w} (singleton_subset_iff.mpr (mem_compl.mpr hwA)),
        card_singleton]; omega
    · refine (addApex_degree_some_le G Aᶜ {w} ?_ x).trans ((G.degree_le_maxDegree x.1).trans hd)
      intro z hz; rw [mem_singleton.mp hz]; exact ⟨v, fun h => (mem_compl.mp h) hvA, hvw.symm⟩
  obtain ⟨c₁₀, hc₁₀⟩ := validOn_of_hasPacking (ih_vert G₁ hc1 hd1)
  obtain ⟨c₂₀, hc₂₀⟩ := validOn_of_hasPacking (ih_vert G₂ hc2 hd2)
  have hdn1 : G₁.degree none ≤ 2 := by
    rw [addApex_degree_none G A {v} (singleton_subset_iff.mpr hvA), card_singleton]; omega
  have hdn2 : G₂.degree none ≤ 2 := by
    rw [addApex_degree_none G Aᶜ {w} (singleton_subset_iff.mpr (mem_compl.mpr hwA)),
      card_singleton]; omega
  obtain ⟨c₁, hc₁, _, htwo1⟩ := extend_deg_le_two hd1 none hdn1 (validOn_mono (filter_subset _ _) hc₁₀)
  obtain ⟨c₂, hc₂, _, htwo2⟩ := extend_deg_le_two hd2 none hdn2 (validOn_mono (filter_subset _ _) hc₂₀)
  let v₁ : Option {x : V // x ∈ A} := some ⟨v, hvA⟩
  let w₂ : Option {x : V // x ∈ Aᶜ} := some ⟨w, mem_compl.mpr hwA⟩
  have he1_mem : s(none, v₁) ∈ G₁.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₁, addApex, v₁])
  have he2_mem : s(none, w₂) ∈ G₂.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₂, addApex, w₂])
  obtain ⟨k₁, hk₁⟩ := htwo1 s(none, v₁) he1_mem (Sym2.mem_mk_left _ _)
  obtain ⟨k₂, hk₂⟩ := htwo2 s(none, w₂) he2_mem (Sym2.mem_mk_left _ _)
  let S₁ := G₁.edgeFinset.filter (fun e => v₁ ∈ e ∧ none ∉ e)
  let S₂ := G₂.edgeFinset.filter (fun e => w₂ ∈ e ∧ none ∉ e)
  let A₁ : Finset (Fin 17) := S₁.biUnion (fun e => match c₁ e with | .inl _ => ∅ | .inr k => {k})
  let A₂ : Finset (Fin 17) := S₂.biUnion (fun e => match c₂ e with | .inl _ => ∅ | .inr k => {k})
  have hk1_nA1 : k₁ ∉ A₁ := by
    intro h
    obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₁ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hv1e, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, v₁) := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      exact (hc₁ e heG s(none, v₁) he1_mem hne (hce.trans hk₁.symm)
        v₁ hv1e v₁ (Sym2.mem_mk_right _ _)).1 rfl
  have hk2_nA2 : k₂ ∉ A₂ := by
    intro h
    obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₂ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hw2e, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, w₂) := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      exact (hc₂ e heG s(none, w₂) he2_mem hne (hce.trans hk₂.symm)
        w₂ hw2e w₂ (Sym2.mem_mk_right _ _)).1 rfl
  have hA1_card : A₁.card ≤ 3 := by
    have h1 : A₁.card ≤ S₁.card * 1 :=
      card_biUnion_le_card_mul S₁ (fun e => match c₁ e with | .inl _ => ∅ | .inr k => {k}) 1
        (fun e _ => by cases c₁ e <;> simp)
    have hsub : S₁ ⊆ (G₁.edgeFinset.filter (fun e => v₁ ∈ e)).erase s(none, v₁) := by
      intro e he
      obtain ⟨heG, hv1e, hnn⟩ := mem_filter.mp he
      exact mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _), mem_filter.mpr ⟨heG, hv1e⟩⟩
    have hle := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem
      (mem_filter.mpr ⟨he1_mem, Sym2.mem_mk_right _ _⟩)))
    rw [degree_eq_card_edgeFinset_filter] at hle
    have := (G₁.degree_le_maxDegree v₁).trans hd1; omega
  have hA2_card : A₂.card ≤ 3 := by
    have h1 : A₂.card ≤ S₂.card * 1 :=
      card_biUnion_le_card_mul S₂ (fun e => match c₂ e with | .inl _ => ∅ | .inr k => {k}) 1
        (fun e _ => by cases c₂ e <;> simp)
    have hsub : S₂ ⊆ (G₂.edgeFinset.filter (fun e => w₂ ∈ e)).erase s(none, w₂) := by
      intro e he
      obtain ⟨heG, hw2e, hnn⟩ := mem_filter.mp he
      exact mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _), mem_filter.mpr ⟨heG, hw2e⟩⟩
    have hle := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem
      (mem_filter.mpr ⟨he2_mem, Sym2.mem_mk_right _ _⟩)))
    rw [degree_eq_card_edgeFinset_filter] at hle
    have := (G₂.degree_le_maxDegree w₂).trans hd2; omega
  obtain ⟨σ, hσk, hσdisj⟩ := exists_perm_avoid_1 k₁ k₂ A₁ A₂ hk1_nA1 hk2_nA2 (by omega)
  let c₂' := Sum.map id σ ∘ c₂
  have hc₂' : IsValidOn G₂ G₂.edgeFinset c₂' := validOn_perm σ hc₂
  have hk₂' : c₂' s(none, w₂) = Sum.inr k₁ := by simp [c₂', hk₂, hσk]
  let f₀ : V → V → Fin 1 ⊕ Fin 17 := fun x y =>
    if hx : x ∈ A then
      if hy : y ∈ A then c₁ s(some ⟨x, hx⟩, some ⟨y, hy⟩) else Sum.inr k₁
    else
      if hy : y ∈ A then Sum.inr k₁
      else c₂' s(some ⟨x, mem_compl.mpr hx⟩, some ⟨y, mem_compl.mpr hy⟩)
  have hf₀_symm : ∀ x y, f₀ x y = f₀ y x := by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f₀, hx, hy, Sym2.eq_swap]
  let c : Sym2 V → Fin 1 ⊕ Fin 17 := Sym2.lift ⟨f₀, hf₀_symm⟩
  let p₁ : Option {x : V // x ∈ A} → V := fun z => match z with | some u => u.1 | none => w
  have hp1_inj : Function.Injective p₁ := by
    rintro (_ | u) (_ | u') h
    · rfl
    · dsimp [p₁] at h; exact False.elim (hwA (h ▸ u'.2))
    · dsimp [p₁] at h; exact False.elim (hwA (h.symm ▸ u.2))
    · dsimp [p₁] at h; exact congrArg some (Subtype.ext h)
  have hp1_adj : ∀ u u', G.Adj (p₁ u) (p₁ u') → G₁.Adj u u' := by
    rintro (_ | u) (_ | u') hadj
    · exact False.elim (G.loopless.irrefl w hadj)
    · exact mem_singleton.mpr (honly u'.1 u'.2 w hwA hadj.symm).1
    · exact mem_singleton.mpr (honly u.1 u.2 w hwA hadj).1
    · exact hadj
  have check_pair_G1 : ∀ (a₁ a₂ b₁ b₂ : Option {x : V // x ∈ A}),
      G₁.Adj a₁ a₂ → G₁.Adj b₁ b₂ → s(a₁, a₂) ≠ s(b₁, b₂) →
      c₁ s(a₁, a₂) = c₁ s(b₁, b₂) →
      ∀ x ∈ s(p₁ a₁, p₁ a₂), ∀ y ∈ s(p₁ b₁, p₁ b₂),
        x ≠ y ∧ (∀ k : Fin 17, c₁ s(a₁, a₂) = Sum.inr k → ¬ G.Adj x y) := by
    intro a₁ a₂ b₁ b₂ ha hb hne hcol x hx y hy
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ s(a₁, a₂), p₁ u = x := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨a₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨a₂, Sym2.mem_mk_right _ _, rfl⟩
    obtain ⟨u', hu', rfl⟩ : ∃ u' ∈ s(b₁, b₂), p₁ u' = y := by
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact ⟨b₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨b₂, Sym2.mem_mk_right _ _, rfl⟩
    obtain ⟨h1, h2⟩ := hc₁ _ (SimpleGraph.mem_edgeFinset.mpr ha) _
      (SimpleGraph.mem_edgeFinset.mpr hb) hne hcol u hu u' hu'
    exact ⟨fun h => h1 (hp1_inj h), fun k hk hg => h2 k hk (hp1_adj u u' hg)⟩
  let p₂ : Option {x : V // x ∈ Aᶜ} → V := fun z => match z with | some u => u.1 | none => v
  have hp2_inj : Function.Injective p₂ := by
    rintro (_ | u) (_ | u') h
    · rfl
    · dsimp [p₂] at h; exact False.elim ((mem_compl.mp u'.2) (h ▸ hvA))
    · dsimp [p₂] at h; exact False.elim ((mem_compl.mp u.2) (h.symm ▸ hvA))
    · dsimp [p₂] at h; exact congrArg some (Subtype.ext h)
  have hp2_adj : ∀ u u', G.Adj (p₂ u) (p₂ u') → G₂.Adj u u' := by
    rintro (_ | u) (_ | u') hadj
    · exact False.elim (G.loopless.irrefl v hadj)
    · exact mem_singleton.mpr (honly v hvA u'.1 (mem_compl.mp u'.2) hadj).2
    · exact mem_singleton.mpr (honly v hvA u.1 (mem_compl.mp u.2) hadj.symm).2
    · exact hadj
  have check_pair_G2 : ∀ (a₁ a₂ b₁ b₂ : Option {x : V // x ∈ Aᶜ}),
      G₂.Adj a₁ a₂ → G₂.Adj b₁ b₂ → s(a₁, a₂) ≠ s(b₁, b₂) →
      c₂' s(a₁, a₂) = c₂' s(b₁, b₂) →
      ∀ x ∈ s(p₂ a₁, p₂ a₂), ∀ y ∈ s(p₂ b₁, p₂ b₂),
        x ≠ y ∧ (∀ k : Fin 17, c₂' s(a₁, a₂) = Sum.inr k → ¬ G.Adj x y) := by
    intro a₁ a₂ b₁ b₂ ha hb hne hcol x hx y hy
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ s(a₁, a₂), p₂ u = x := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨a₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨a₂, Sym2.mem_mk_right _ _, rfl⟩
    obtain ⟨u', hu', rfl⟩ : ∃ u' ∈ s(b₁, b₂), p₂ u' = y := by
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact ⟨b₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨b₂, Sym2.mem_mk_right _ _, rfl⟩
    obtain ⟨h1, h2⟩ := hc₂' _ (SimpleGraph.mem_edgeFinset.mpr ha) _
      (SimpleGraph.mem_edgeFinset.mpr hb) hne hcol u hu u' hu'
    exact ⟨fun h => h1 (hp2_inj h), fun k hk hg => h2 k hk (hp2_adj u u' hg)⟩
  have check_cross : ∀ (a b u z : V) (ha : a ∈ A) (hb : b ∈ A) (hu : u ∉ A) (hz : z ∉ A),
      G.Adj a b → G.Adj u z →
      c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) →
      ∀ x ∈ s(a, b), ∀ y ∈ s(u, z),
        x ≠ y ∧ (∀ k : Fin 17, c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) = Sum.inr k → ¬ G.Adj x y) := by
    intro a b u z ha hb hu hz hab huz hcol x hx y hy
    have hxA : x ∈ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hyA : y ∉ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
    refine ⟨fun h => hyA (h ▸ hxA), fun k hk hadj => ?_⟩
    obtain ⟨rfl, rfl⟩ := honly x hxA y hyA hadj
    have hv1m : v₁ ∈ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [v₁]
    have hw2m : w₂ ∈ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [w₂]
    have hkA1 : k ∈ A₁ := mem_biUnion.mpr ⟨_, mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hab, hv1m, by simp⟩, by simp [hk]⟩
    have hc2f : c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) = Sum.inr k :=
      hcol.symm.trans hk
    cases h2f : c₂ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) with
    | inl _ => simp [c₂', h2f] at hc2f
    | inr r =>
      simp only [c₂', Function.comp, h2f, Sum.map_inr, Sum.inr.injEq] at hc2f
      have hrA2 : r ∈ A₂ := mem_biUnion.mpr ⟨_, mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr huz, hw2m, by simp⟩, by simp [h2f]⟩
      exact disjoint_left.mp hσdisj (mem_image.mpr ⟨r, hrA2, hc2f⟩) hkA1
  have splitE : ∀ e ∈ G.edgeFinset,
      e = s(v, w) ∨
      (∃ a b, ∃ (ha : a ∈ A) (hb : b ∈ A), G.Adj a b ∧ e = s(a, b)) ∨
      (∃ u z, ∃ (hu : u ∉ A) (hz : z ∉ A), G.Adj u z ∧ e = s(u, z)) := by
    intro e he
    induction e with
    | h x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact Or.inr (Or.inl ⟨x, y, hx, hy, hadj, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := honly x hx y hy hadj; exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := honly y hy x hx hadj.symm; exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inr ⟨x, y, hx, hy, hadj, rfl⟩)
  have hcvw : c s(v, w) = Sum.inr k₁ := by simp [c, f₀, hvA, hwA]
  apply hasPacking_of_validOn (c := c)
  intro e he f hf hef hcol x hx y hy
  rcases splitE e he with rfl | ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩ <;>
  rcases splitE f hf with rfl | ⟨u, z, hu, hz, huz, rfl⟩ | ⟨u, z, hu, hz, huz, rfl⟩
  · exact False.elim (hef rfl)
  · have hcf : c s(u, z) = c₁ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hcvw, hcf] at hcol; rw [hcvw, ← hk₁]
    exact check_pair_G1 none v₁ (some ⟨u, hu⟩) (some ⟨z, hz⟩)
      (SimpleGraph.mem_edgeFinset.mp he1_mem) huz (by simp) (hk₁.trans hcol) x
      (by simpa [p₁, v₁, Sym2.eq_swap] using hx) y hy
  · have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hcvw, hcf] at hcol; rw [hcvw, ← hk₂']
    exact check_pair_G2 none w₂ (some ⟨u, mem_compl.mpr hu⟩) (some ⟨z, mem_compl.mpr hz⟩)
      (SimpleGraph.mem_edgeFinset.mp he2_mem) huz (by simp) (hk₂'.trans hcol) x hx y hy
  · have hce : c s(a, b) = c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    rw [hce, hcvw] at hcol; rw [hce]
    exact check_pair_G1 (some ⟨a, ha⟩) (some ⟨b, hb⟩) none v₁
      hab (SimpleGraph.mem_edgeFinset.mp he1_mem) (by simp) (hcol.trans hk₁.symm) x hx y
      (by simpa [p₁, v₁, Sym2.eq_swap] using hy)
  · have hce : c s(a, b) = c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₁ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    have hne' : s(some ⟨a, ha⟩, some ⟨b, hb⟩) ≠
        (s(some ⟨u, hu⟩, some ⟨z, hz⟩) : Sym2 (Option {x : V // x ∈ A})) := by
      intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; rfl
      · cases h1; cases h2; exact Sym2.eq_swap
    exact check_pair_G1 (some ⟨a, ha⟩) (some ⟨b, hb⟩) (some ⟨u, hu⟩) (some ⟨z, hz⟩)
      hab huz hne' hcol x hx y hy
  · have hce : c s(a, b) = c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    exact check_cross a b u z ha hb hu hz hab huz hcol x hx y hy
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    rw [hce, hcvw] at hcol; rw [hce]
    exact check_pair_G2 (some ⟨a, mem_compl.mpr ha⟩) (some ⟨b, mem_compl.mpr hb⟩) none w₂
      hab (SimpleGraph.mem_edgeFinset.mp he2_mem) (by simp) (hcol.trans hk₂'.symm) x hx y hy
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₁ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    obtain ⟨hne, ha'⟩ := check_cross u z a b hu hz ha hb huz hab hcol.symm y hy x hx
    exact ⟨Ne.symm hne, fun k hk hg => ha' k (hcol.symm.trans hk) hg.symm⟩
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    have hne' : s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) ≠
        (s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) : Sym2 (Option {x : V // x ∈ Aᶜ})) := by
      intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; rfl
      · cases h1; cases h2; exact Sym2.eq_swap
    exact check_pair_G2 (some ⟨a, mem_compl.mpr ha⟩) (some ⟨b, mem_compl.mpr hb⟩)
      (some ⟨u, mem_compl.mpr hu⟩) (some ⟨z, mem_compl.mpr hz⟩) hab huz hne' hcol x hx y hy

private lemma hasPacking_of_cut_two_shared {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    (hmin3 : ∀ v : V, 3 ≤ G.degree v)
    (ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (A : Finset V) (v w₁ w₂ : V) (hvA : v ∈ A) (hw1A : w₁ ∉ A) (hw2A : w₂ ∉ A)
    (hwne : w₁ ≠ w₂) (hvw1 : G.Adj v w₁) (hvw2 : G.Adj v w₂)
    (honly : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = v ∧ (y = w₁ ∨ y = w₂)) :
    HasPacking G 1 17 := by
  classical
  have hAcard : 2 ≤ A.card := by
    have hsub : ((G.neighborFinset v).erase w₁).erase w₂ ⊆ A.erase v := by
      intro z hz
      obtain ⟨hzw2, h1⟩ := mem_erase.mp hz
      obtain ⟨hzw1, hzv⟩ := mem_erase.mp h1
      have hadj : G.Adj v z := (G.mem_neighborFinset v z).mp hzv
      have hzA : z ∈ A := by
        by_contra hzn
        rcases (honly v hvA z hzn hadj).2 with rfl | rfl <;> contradiction
      exact mem_erase.mpr ⟨hadj.ne.symm, hzA⟩
    have hle := card_le_card hsub
    have hm1 : w₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v w₁).mpr hvw1
    have hm2 : w₂ ∈ (G.neighborFinset v).erase w₁ :=
      mem_erase.mpr ⟨Ne.symm hwne, (G.mem_neighborFinset v w₂).mpr hvw2⟩
    rw [card_erase_of_mem hm2, card_erase_of_mem hm1, G.card_neighborFinset_eq_degree,
      card_erase_of_mem hvA] at hle
    have := hmin3 v; omega
  have hAccard : 3 ≤ Aᶜ.card := by
    have hsub : (G.neighborFinset w₁).erase v ⊆ Aᶜ.erase w₁ := by
      intro z hz
      obtain ⟨hzv, hzw⟩ := mem_erase.mp hz
      have hadj : G.Adj w₁ z := (G.mem_neighborFinset w₁ z).mp hzw
      have hzAc : z ∈ Aᶜ := by
        rw [mem_compl]; intro hzA
        exact hzv (honly z hzA w₁ hw1A hadj.symm).1
      exact mem_erase.mpr ⟨hadj.ne.symm, hzAc⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset w₁ v).mpr hvw1.symm),
      G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_compl.mpr hw1A)] at hle
    have := hmin3 w₁; omega
  have hsumA : A.card + Aᶜ.card = Fintype.card V := by
    rw [card_compl, Nat.add_sub_of_le (card_le_univ A)]
  let G₁ := addTwoLeaves G A v
  let G₂ := addApex G Aᶜ {w₁, w₂}
  have hc1 : Fintype.card ({x : V // x ∈ A} ⊕ Bool) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]; omega
  have hc2 : Fintype.card (Option {x : V // x ∈ Aᶜ}) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  have hdeg_leaf : ∀ b : Bool, G₁.degree (Sum.inr b) = 1 := by
    intro b
    rw [← G₁.card_neighborFinset_eq_degree]
    have hset : G₁.neighborFinset (Sum.inr b) = {Sum.inl ⟨v, hvA⟩} := by
      ext a
      rw [SimpleGraph.mem_neighborFinset, mem_singleton]
      rcases a with x | b'
      · change x.1 = v ↔ Sum.inl x = (Sum.inl ⟨v, hvA⟩ : {x : V // x ∈ A} ⊕ Bool)
        exact ⟨fun h => congrArg Sum.inl (Subtype.ext h), fun h => congrArg Subtype.val (Sum.inl.inj h)⟩
      · change False ↔ Sum.inr b' = (Sum.inl ⟨v, hvA⟩ : {x : V // x ∈ A} ⊕ Bool)
        simp
    rw [hset, card_singleton]
  have hd1 : G₁.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (x | b)
    · rw [← G₁.card_neighborFinset_eq_degree]
      by_cases hxv : x.1 = v
      · have hle : (G₁.neighborFinset (Sum.inl x)).card ≤ (G.neighborFinset x.1).card := by
          refine Finset.card_le_card_of_injOn
            (fun a => match a with | .inl z => z.1 | .inr false => w₁ | .inr true => w₂) ?_ ?_
          · rintro (z | (_ | _)) hz
            · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz
              exact (G.mem_neighborFinset x.1 z.1).mpr hz
            · exact (G.mem_neighborFinset x.1 w₁).mpr (hxv ▸ hvw1)
            · exact (G.mem_neighborFinset x.1 w₂).mpr (hxv ▸ hvw2)
          · rintro (z₁ | (_ | _)) _ (z₂ | (_ | _)) _ h <;> dsimp at h
            · exact congrArg Sum.inl (Subtype.ext h)
            · exact False.elim (hw1A (h ▸ z₁.2))
            · exact False.elim (hw2A (h ▸ z₁.2))
            · exact False.elim (hw1A (h.symm ▸ z₂.2))
            · rfl
            · exact False.elim (hwne h)
            · exact False.elim (hw2A (h.symm ▸ z₂.2))
            · exact False.elim (hwne h.symm)
            · rfl
        rw [G.card_neighborFinset_eq_degree] at hle
        exact hle.trans ((G.degree_le_maxDegree x.1).trans hd)
      · have hle : (G₁.neighborFinset (Sum.inl x)).card ≤ (G.neighborFinset x.1).card := by
          refine Finset.card_le_card_of_injOn
            (fun a => match a with | .inl z => z.1 | .inr _ => x.1) ?_ ?_
          · rintro (z | b) hz
            · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz
              exact (G.mem_neighborFinset x.1 z.1).mpr hz
            · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz
              exact False.elim (hxv hz)
          · rintro (z₁ | b₁) hz₁ (z₂ | b₂) hz₂ h
            · dsimp at h; exact congrArg Sum.inl (Subtype.ext h)
            · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz₂; exact False.elim (hxv hz₂)
            · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz₁; exact False.elim (hxv hz₁)
            · rw [mem_coe, SimpleGraph.mem_neighborFinset] at hz₁; exact False.elim (hxv hz₁)
        rw [G.card_neighborFinset_eq_degree] at hle
        exact hle.trans ((G.degree_le_maxDegree x.1).trans hd)
    · rw [hdeg_leaf b]; omega
  have hWsub : ({w₁, w₂} : Finset V) ⊆ Aᶜ := by
    intro z hz; rcases mem_insert.mp hz with rfl | h2
    · exact mem_compl.mpr hw1A
    · rw [mem_singleton.mp h2]; exact mem_compl.mpr hw2A
  have hdn2 : G₂.degree none = 2 := by
    rw [addApex_degree_none G Aᶜ {w₁, w₂} hWsub, card_pair hwne]
  have hd2 : G₂.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (_ | x)
    · rw [hdn2]; omega
    · refine (addApex_degree_some_le G Aᶜ {w₁, w₂} ?_ x).trans ((G.degree_le_maxDegree x.1).trans hd)
      intro z hz
      rcases mem_insert.mp hz with rfl | h2
      · exact ⟨v, fun h => (mem_compl.mp h) hvA, hvw1.symm⟩
      · rw [mem_singleton.mp h2]; exact ⟨v, fun h => (mem_compl.mp h) hvA, hvw2.symm⟩
  obtain ⟨c₁₀, hc₁₀⟩ := validOn_of_hasPacking (ih_vert G₁ hc1 hd1)
  obtain ⟨c₂₀, hc₂₀⟩ := validOn_of_hasPacking (ih_vert G₂ hc2 hd2)
  obtain ⟨c₁₁, hc₁₁, _, htwo1f⟩ := extend_deg_le_two hd1 (Sum.inr false)
    (by rw [hdeg_leaf]; omega) (validOn_mono (filter_subset _ _) hc₁₀)
  obtain ⟨c₁, hc₁, hkeep1, htwo1t⟩ := extend_deg_le_two hd1 (Sum.inr true)
    (by rw [hdeg_leaf]; omega) (validOn_mono (filter_subset _ _) hc₁₁)
  obtain ⟨c₂, hc₂, _, htwo2⟩ := extend_deg_le_two hd2 none
    (by rw [hdn2]) (validOn_mono (filter_subset _ _) hc₂₀)
  let v₁ : {x : V // x ∈ A} ⊕ Bool := Sum.inl ⟨v, hvA⟩
  let w₁' : Option {x : V // x ∈ Aᶜ} := some ⟨w₁, mem_compl.mpr hw1A⟩
  let w₂' : Option {x : V // x ∈ Aᶜ} := some ⟨w₂, mem_compl.mpr hw2A⟩
  have he1f : s(v₁, Sum.inr false) ∈ G₁.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₁, addTwoLeaves, v₁])
  have he1t : s(v₁, Sum.inr true) ∈ G₁.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₁, addTwoLeaves, v₁])
  have he21 : s(none, w₁') ∈ G₂.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₂, addApex, w₁'])
  have he22 : s(none, w₂') ∈ G₂.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₂, addApex, w₂'])
  obtain ⟨k₁, hk₁₀⟩ := htwo1f s(v₁, Sum.inr false) he1f (Sym2.mem_mk_right _ _)
  have hk₁ : c₁ s(v₁, Sum.inr false) = Sum.inr k₁ := by
    rw [hkeep1 _ he1f (by simp [v₁]), hk₁₀]
  obtain ⟨k₂, hk₂⟩ := htwo1t s(v₁, Sum.inr true) he1t (Sym2.mem_mk_right _ _)
  obtain ⟨d₁, hd₁'⟩ := htwo2 s(none, w₁') he21 (Sym2.mem_mk_left _ _)
  obtain ⟨d₂, hd₂'⟩ := htwo2 s(none, w₂') he22 (Sym2.mem_mk_left _ _)
  have hk12 : k₁ ≠ k₂ := by
    intro h; subst h
    have hne : s(v₁, Sum.inr false) ≠ s(v₁, Sum.inr true) := by simp
    exact (hc₁ _ he1f _ he1t hne (hk₁.trans hk₂.symm) v₁ (Sym2.mem_mk_left _ _)
      v₁ (Sym2.mem_mk_left _ _)).1 rfl
  have hd12 : d₁ ≠ d₂ := by
    intro h; subst h
    have hne : s(none, w₁') ≠ s(none, w₂') := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwne (congrArg Subtype.val (Option.some.inj h2))
      · dsimp [w₂'] at h1; cases h1
    exact (hc₂ _ he21 _ he22 hne (hd₁'.trans hd₂'.symm) none (Sym2.mem_mk_left _ _)
      none (Sym2.mem_mk_left _ _)).1 rfl
  let S₁ := G₁.edgeFinset.filter (fun e => v₁ ∈ e ∧ Sum.inr false ∉ e ∧ Sum.inr true ∉ e)
  let S₂ := G₂.edgeFinset.filter (fun e => (w₁' ∈ e ∨ w₂' ∈ e) ∧ none ∉ e)
  let A₁ : Finset (Fin 17) := S₁.biUnion (fun e => match c₁ e with | .inl _ => ∅ | .inr k => {k})
  let A₂ : Finset (Fin 17) := S₂.biUnion (fun e => match c₂ e with | .inl _ => ∅ | .inr k => {k})
  have hk1_nA1 : k₁ ∉ A₁ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₁ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hv1e, hnf, _⟩ := mem_filter.mp heS
      have hne : e ≠ s(v₁, Sum.inr false) := fun h' => hnf (h' ▸ Sym2.mem_mk_right _ _)
      exact (hc₁ e heG _ he1f hne (hce.trans hk₁.symm) v₁ hv1e v₁ (Sym2.mem_mk_left _ _)).1 rfl
  have hk2_nA1 : k₂ ∉ A₁ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₁ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hv1e, _, hnt⟩ := mem_filter.mp heS
      have hne : e ≠ s(v₁, Sum.inr true) := fun h' => hnt (h' ▸ Sym2.mem_mk_right _ _)
      exact (hc₁ e heG _ he1t hne (hce.trans hk₂.symm) v₁ hv1e v₁ (Sym2.mem_mk_left _ _)).1 rfl
  have hd1_nA2 : d₁ ∉ A₂ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₂ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hwm, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, w₁') := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      rcases hwm with hw1e | hw2e
      · exact (hc₂ e heG _ he21 hne (hce.trans hd₁'.symm) w₁' hw1e w₁' (Sym2.mem_mk_right _ _)).1 rfl
      · exact (hc₂ e heG _ he21 hne (hce.trans hd₁'.symm) w₂' hw2e none (Sym2.mem_mk_left _ _)).2
          d₁ hce (by simp [G₂, addApex, w₂'])
  have hd2_nA2 : d₂ ∉ A₂ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₂ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hwm, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, w₂') := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      rcases hwm with hw1e | hw2e
      · exact (hc₂ e heG _ he22 hne (hce.trans hd₂'.symm) w₁' hw1e none (Sym2.mem_mk_left _ _)).2
          d₂ hce (by simp [G₂, addApex, w₁'])
      · exact (hc₂ e heG _ he22 hne (hce.trans hd₂'.symm) w₂' hw2e w₂' (Sym2.mem_mk_right _ _)).1 rfl
  have hA1_card : A₁.card ≤ 2 := by
    have h1 : A₁.card ≤ S₁.card * 1 :=
      card_biUnion_le_card_mul S₁ (fun e => match c₁ e with | .inl _ => ∅ | .inr k => {k}) 1
        (fun e _ => by cases c₁ e <;> simp)
    have hsub : S₁ ⊆ ((G₁.edgeFinset.filter (fun e => v₁ ∈ e)).erase s(v₁, Sum.inr false)).erase
        s(v₁, Sum.inr true) := by
      intro e he
      obtain ⟨heG, hv1e, hnf, hnt⟩ := mem_filter.mp he
      exact mem_erase.mpr ⟨fun h => hnt (h ▸ Sym2.mem_mk_right _ _),
        mem_erase.mpr ⟨fun h => hnf (h ▸ Sym2.mem_mk_right _ _), mem_filter.mpr ⟨heG, hv1e⟩⟩⟩
    have hm1 : s(v₁, Sum.inr false) ∈ G₁.edgeFinset.filter (fun e => v₁ ∈ e) :=
      mem_filter.mpr ⟨he1f, Sym2.mem_mk_left _ _⟩
    have hm2 : s(v₁, Sum.inr true) ∈ (G₁.edgeFinset.filter (fun e => v₁ ∈ e)).erase
        s(v₁, Sum.inr false) :=
      mem_erase.mpr ⟨by simp, mem_filter.mpr ⟨he1t, Sym2.mem_mk_left _ _⟩⟩
    have hle := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem hm2))
    rw [card_erase_of_mem hm1, degree_eq_card_edgeFinset_filter] at hle
    have := (G₁.degree_le_maxDegree v₁).trans hd1; omega
  have hA2_card : A₂.card ≤ 6 := by
    have h1 : A₂.card ≤ S₂.card * 1 :=
      card_biUnion_le_card_mul S₂ (fun e => match c₂ e with | .inl _ => ∅ | .inr k => {k}) 1
        (fun e _ => by cases c₂ e <;> simp)
    have hsub : S₂ ⊆ ((G₂.edgeFinset.filter (fun e => w₁' ∈ e)).erase s(none, w₁')) ∪
        ((G₂.edgeFinset.filter (fun e => w₂' ∈ e)).erase s(none, w₂')) := by
      intro e he
      obtain ⟨heG, hwm, hnn⟩ := mem_filter.mp he
      rcases hwm with hw1e | hw2e
      · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _),
          mem_filter.mpr ⟨heG, hw1e⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _),
          mem_filter.mpr ⟨heG, hw2e⟩⟩)
    have hme1 : s(none, w₁') ∈ G₂.edgeFinset.filter (fun e => w₁' ∈ e) :=
      mem_filter.mpr ⟨he21, Sym2.mem_mk_right _ _⟩
    have hme2 : s(none, w₂') ∈ G₂.edgeFinset.filter (fun e => w₂' ∈ e) :=
      mem_filter.mpr ⟨he22, Sym2.mem_mk_right _ _⟩
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hme1, card_erase_of_mem hme2,
      degree_eq_card_edgeFinset_filter, degree_eq_card_edgeFinset_filter] at hle
    have := (G₂.degree_le_maxDegree w₁').trans hd2
    have := (G₂.degree_le_maxDegree w₂').trans hd2; omega
  obtain ⟨σ, hσ1, hσ2, hσdisj⟩ :=
    exists_perm_avoid_2 k₁ k₂ d₁ d₂ hk12 hd12 A₁ A₂ hk1_nA1 hk2_nA1 hd1_nA2 hd2_nA2 (by omega)
  let c₂' := Sum.map id σ ∘ c₂
  have hc₂' : IsValidOn G₂ G₂.edgeFinset c₂' := validOn_perm σ hc₂
  have hd₁'' : c₂' s(none, w₁') = Sum.inr k₁ := by simp [c₂', hd₁', hσ1]
  have hd₂'' : c₂' s(none, w₂') = Sum.inr k₂ := by simp [c₂', hd₂', hσ2]
  let f₀ : V → V → Fin 1 ⊕ Fin 17 := fun x y =>
    if hx : x ∈ A then
      if hy : y ∈ A then c₁ s(Sum.inl ⟨x, hx⟩, Sum.inl ⟨y, hy⟩)
      else if y = w₁ then Sum.inr k₁ else Sum.inr k₂
    else
      if hy : y ∈ A then (if x = w₁ then Sum.inr k₁ else Sum.inr k₂)
      else c₂' s(some ⟨x, mem_compl.mpr hx⟩, some ⟨y, mem_compl.mpr hy⟩)
  have hf₀_symm : ∀ x y, f₀ x y = f₀ y x := by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f₀, hx, hy, Sym2.eq_swap]
  let c : Sym2 V → Fin 1 ⊕ Fin 17 := Sym2.lift ⟨f₀, hf₀_symm⟩
  let p₁ : ({x : V // x ∈ A} ⊕ Bool) → V :=
    fun z => match z with | .inl u => u.1 | .inr false => w₁ | .inr true => w₂
  have hp1_inj : Function.Injective p₁ := by
    rintro (u | (_ | _)) (u' | (_ | _)) h <;> dsimp [p₁] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (hw1A (h ▸ u.2))
    · exact False.elim (hw2A (h ▸ u.2))
    · exact False.elim (hw1A (h.symm ▸ u'.2))
    · rfl
    · exact False.elim (hwne h)
    · exact False.elim (hw2A (h.symm ▸ u'.2))
    · exact False.elim (hwne h.symm)
    · rfl
  -- Note: G.Adj (p₁ u) (p₁ u') → G₁.Adj u u' whenever not BOTH u, u' are inr!
  have hp1_adj : ∀ u u', (∃ x, u = Sum.inl x) ∨ (∃ y, u' = Sum.inl y) →
      G.Adj (p₁ u) (p₁ u') → G₁.Adj u u' := by
    rintro (x | (_ | _)) (y | (_ | _)) hinl hadj
    · exact hadj
    · exact (honly x.1 x.2 w₁ hw1A hadj).1
    · exact (honly x.1 x.2 w₂ hw2A hadj).1
    · exact (honly y.1 y.2 w₁ hw1A hadj.symm).1
    · rcases hinl with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · rcases hinl with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · exact (honly y.1 y.2 w₂ hw2A hadj.symm).1
    · rcases hinl with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · rcases hinl with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have check_G1 : ∀ (a₁ a₂ b₁ b₂ : {x : V // x ∈ A} ⊕ Bool),
      G₁.Adj a₁ a₂ → G₁.Adj b₁ b₂ → s(a₁, a₂) ≠ s(b₁, b₂) →
      c₁ s(a₁, a₂) = c₁ s(b₁, b₂) →
      ((∃ x, a₁ = Sum.inl x) ∧ (∃ y, a₂ = Sum.inl y) ∨
       (∃ x, b₁ = Sum.inl x) ∧ (∃ y, b₂ = Sum.inl y)) →
      ∀ x ∈ s(p₁ a₁, p₁ a₂), ∀ y ∈ s(p₁ b₁, p₁ b₂),
        x ≠ y ∧ (∀ k : Fin 17, c₁ s(a₁, a₂) = Sum.inr k → ¬ G.Adj x y) := by
    intro a₁ a₂ b₁ b₂ ha hb hne hcol hside x hx y hy
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ s(a₁, a₂), p₁ u = x := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨a₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨a₂, Sym2.mem_mk_right _ _, rfl⟩
    obtain ⟨u', hu', rfl⟩ : ∃ u' ∈ s(b₁, b₂), p₁ u' = y := by
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact ⟨b₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨b₂, Sym2.mem_mk_right _ _, rfl⟩
    have hinl : (∃ z, u = Sum.inl z) ∨ (∃ z, u' = Sum.inl z) := by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      · right; rcases Sym2.mem_iff.mp hu' with rfl | rfl <;> assumption
    obtain ⟨h1, h2⟩ := hc₁ _ (SimpleGraph.mem_edgeFinset.mpr ha) _
      (SimpleGraph.mem_edgeFinset.mpr hb) hne hcol u hu u' hu'
    exact ⟨fun h => h1 (hp1_inj h), fun k hk hg => h2 k hk (hp1_adj u u' hinl hg)⟩
  let p₂ : Option {x : V // x ∈ Aᶜ} → V := fun z => match z with | some u => u.1 | none => v
  have hp2_inj : Function.Injective p₂ := by
    rintro (_ | u) (_ | u') h
    · rfl
    · dsimp [p₂] at h; exact False.elim ((mem_compl.mp u'.2) (h ▸ hvA))
    · dsimp [p₂] at h; exact False.elim ((mem_compl.mp u.2) (h.symm ▸ hvA))
    · dsimp [p₂] at h; exact congrArg some (Subtype.ext h)
  have hp2_adj : ∀ u u', G.Adj (p₂ u) (p₂ u') → G₂.Adj u u' := by
    rintro (_ | u) (_ | u') hadj
    · exact False.elim (G.loopless.irrefl v hadj)
    · have h := (honly v hvA u'.1 (mem_compl.mp u'.2) hadj).2
      simpa [G₂, addApex] using h
    · have h := (honly v hvA u.1 (mem_compl.mp u.2) hadj.symm).2
      simpa [G₂, addApex] using h
    · exact hadj
  have check_G2 : ∀ (a₁ a₂ b₁ b₂ : Option {x : V // x ∈ Aᶜ}),
      G₂.Adj a₁ a₂ → G₂.Adj b₁ b₂ → s(a₁, a₂) ≠ s(b₁, b₂) →
      c₂' s(a₁, a₂) = c₂' s(b₁, b₂) →
      ∀ x ∈ s(p₂ a₁, p₂ a₂), ∀ y ∈ s(p₂ b₁, p₂ b₂),
        x ≠ y ∧ (∀ k : Fin 17, c₂' s(a₁, a₂) = Sum.inr k → ¬ G.Adj x y) := by
    intro a₁ a₂ b₁ b₂ ha hb hne hcol x hx y hy
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ s(a₁, a₂), p₂ u = x := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨a₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨a₂, Sym2.mem_mk_right _ _, rfl⟩
    obtain ⟨u', hu', rfl⟩ : ∃ u' ∈ s(b₁, b₂), p₂ u' = y := by
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact ⟨b₁, Sym2.mem_mk_left _ _, rfl⟩
      · exact ⟨b₂, Sym2.mem_mk_right _ _, rfl⟩
    obtain ⟨h1, h2⟩ := hc₂' _ (SimpleGraph.mem_edgeFinset.mpr ha) _
      (SimpleGraph.mem_edgeFinset.mpr hb) hne hcol u hu u' hu'
    exact ⟨fun h => h1 (hp2_inj h), fun k hk hg => h2 k hk (hp2_adj u u' hg)⟩
  have check_cross : ∀ (a b u z : V) (ha : a ∈ A) (hb : b ∈ A) (hu : u ∉ A) (hz : z ∉ A),
      G.Adj a b → G.Adj u z →
      c₁ s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) =
        c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) →
      ∀ x ∈ s(a, b), ∀ y ∈ s(u, z),
        x ≠ y ∧ (∀ k : Fin 17, c₁ s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) = Sum.inr k → ¬ G.Adj x y) := by
    intro a b u z ha hb hu hz hab huz hcol x hx y hy
    have hxA : x ∈ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hyA : y ∉ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
    refine ⟨fun h => hyA (h ▸ hxA), fun k hk hadj => ?_⟩
    obtain ⟨rfl, hyw⟩ := honly x hxA y hyA hadj
    have hv1m : v₁ ∈ s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [v₁]
    have hwm : w₁' ∈ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) ∨
        w₂' ∈ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      rcases hyw with rfl | rfl
      · left; rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [w₁']
      · right; rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [w₂']
    have hkA1 : k ∈ A₁ := mem_biUnion.mpr ⟨_, mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hab, hv1m, by simp, by simp⟩, by simp [hk]⟩
    have hc2f : c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) = Sum.inr k :=
      hcol.symm.trans hk
    cases h2f : c₂ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) with
    | inl _ => simp [c₂', h2f] at hc2f
    | inr r =>
      simp only [c₂', Function.comp, h2f, Sum.map_inr, Sum.inr.injEq] at hc2f
      have hrA2 : r ∈ A₂ := mem_biUnion.mpr ⟨_, mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr huz, hwm, by simp⟩, by simp [h2f]⟩
      exact disjoint_left.mp hσdisj (mem_image.mpr ⟨r, hrA2, hc2f⟩) hkA1
  have splitE : ∀ e ∈ G.edgeFinset,
      e = s(v, w₁) ∨ e = s(v, w₂) ∨
      (∃ a b, ∃ (ha : a ∈ A) (hb : b ∈ A), G.Adj a b ∧ e = s(a, b)) ∨
      (∃ u z, ∃ (hu : u ∉ A) (hz : z ∉ A), G.Adj u z ∧ e = s(u, z)) := by
    intro e he
    induction e with
    | h x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact Or.inr (Or.inr (Or.inl ⟨x, y, hx, hy, hadj, rfl⟩))
      · obtain ⟨rfl, rfl | rfl⟩ := honly x hx y hy hadj
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · obtain ⟨rfl, rfl | rfl⟩ := honly y hy x hx hadj.symm
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, hx, hy, hadj, rfl⟩))
  have hcv1 : c s(v, w₁) = Sum.inr k₁ := by simp [c, f₀, hvA, hw1A]
  have hcv2 : c s(v, w₂) = Sum.inr k₂ := by simp [c, f₀, hvA, hw2A, Ne.symm hwne]
  apply hasPacking_of_validOn (c := c)
  intro e he f hf hef hcol x hx y hy
  rcases splitE e he with rfl | rfl | ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩ <;>
  rcases splitE f hf with rfl | rfl | ⟨u, z, hu, hz, huz, rfl⟩ | ⟨u, z, hu, hz, huz, rfl⟩
  · exact False.elim (hef rfl)
  · rw [hcv1, hcv2] at hcol; exact False.elim (hk12 (Sum.inr.inj hcol))
  · have hcf : c s(u, z) = c₁ s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hcv1, hcf] at hcol; rw [hcv1, ← hk₁]
    exact check_G1 v₁ (Sum.inr false) (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨z, hz⟩)
      (SimpleGraph.mem_edgeFinset.mp he1f) huz (by simp) (hk₁.trans hcol)
      (Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) x hx y hy
  · have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hcv1, hcf] at hcol; rw [hcv1, ← hd₁'']
    exact check_G2 none w₁' (some ⟨u, mem_compl.mpr hu⟩) (some ⟨z, mem_compl.mpr hz⟩)
      (SimpleGraph.mem_edgeFinset.mp he21) huz (by simp) (hd₁''.trans hcol) x hx y hy
  · rw [hcv2, hcv1] at hcol; exact False.elim (hk12 (Sum.inr.inj hcol).symm)
  · exact False.elim (hef rfl)
  · have hcf : c s(u, z) = c₁ s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hcv2, hcf] at hcol; rw [hcv2, ← hk₂]
    exact check_G1 v₁ (Sum.inr true) (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨z, hz⟩)
      (SimpleGraph.mem_edgeFinset.mp he1t) huz (by simp) (hk₂.trans hcol)
      (Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) x hx y hy
  · have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hcv2, hcf] at hcol; rw [hcv2, ← hd₂'']
    exact check_G2 none w₂' (some ⟨u, mem_compl.mpr hu⟩) (some ⟨z, mem_compl.mpr hz⟩)
      (SimpleGraph.mem_edgeFinset.mp he22) huz (by simp) (hd₂''.trans hcol) x hx y hy
  · have hce : c s(a, b) = c₁ s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    rw [hce, hcv1] at hcol; rw [hce]
    exact check_G1 (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) v₁ (Sum.inr false)
      hab (SimpleGraph.mem_edgeFinset.mp he1f) (by simp) (hcol.trans hk₁.symm)
      (Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) x hx y hy
  · have hce : c s(a, b) = c₁ s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    rw [hce, hcv2] at hcol; rw [hce]
    exact check_G1 (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) v₁ (Sum.inr true)
      hab (SimpleGraph.mem_edgeFinset.mp he1t) (by simp) (hcol.trans hk₂.symm)
      (Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) x hx y hy
  · have hce : c s(a, b) = c₁ s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₁ s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    have hne' : s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) ≠
        (s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨z, hz⟩) : Sym2 ({x : V // x ∈ A} ⊕ Bool)) := by
      intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; rfl
      · cases h1; cases h2; exact Sym2.eq_swap
    exact check_G1 (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨z, hz⟩)
      hab huz hne' hcol (Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) x hx y hy
  · have hce : c s(a, b) = c₁ s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    exact check_cross a b u z ha hb hu hz hab huz hcol x hx y hy
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    rw [hce, hcv1] at hcol; rw [hce]
    exact check_G2 (some ⟨a, mem_compl.mpr ha⟩) (some ⟨b, mem_compl.mpr hb⟩) none w₁'
      hab (SimpleGraph.mem_edgeFinset.mp he21) (by simp) (hcol.trans hd₁''.symm) x hx y hy
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    rw [hce, hcv2] at hcol; rw [hce]
    exact check_G2 (some ⟨a, mem_compl.mpr ha⟩) (some ⟨b, mem_compl.mpr hb⟩) none w₂'
      hab (SimpleGraph.mem_edgeFinset.mp he22) (by simp) (hcol.trans hd₂''.symm) x hx y hy
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₁ s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    obtain ⟨hne, ha'⟩ := check_cross u z a b hu hz ha hb huz hab hcol.symm y hy x hx
    exact ⟨Ne.symm hne, fun k hk hg => ha' k (hcol.symm.trans hk) hg.symm⟩
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    have hne' : s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) ≠
        (s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) : Sym2 (Option {x : V // x ∈ Aᶜ})) := by
      intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; rfl
      · cases h1; cases h2; exact Sym2.eq_swap
    exact check_G2 (some ⟨a, mem_compl.mpr ha⟩) (some ⟨b, mem_compl.mpr hb⟩)
      (some ⟨u, mem_compl.mpr hu⟩) (some ⟨z, mem_compl.mpr hz⟩) hab huz hne' hcol x hx y hy

private lemma hasPacking_of_cut_two_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    (ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (A : Finset V) (v₁ v₂ w₁ w₂ : V) (hv1A : v₁ ∈ A) (hv2A : v₂ ∈ A)
    (hw1A : w₁ ∉ A) (hw2A : w₂ ∉ A) (hvne : v₁ ≠ v₂) (hwne : w₁ ≠ w₂)
    (h1 : G.Adj v₁ w₁) (h2 : G.Adj v₂ w₂)
    (honly : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → (x = v₁ ∧ y = w₁) ∨ (x = v₂ ∧ y = w₂)) :
    HasPacking G 1 17 := by
  classical
  have hAcard : 2 ≤ A.card := by
    have hsub : ({v₁, v₂} : Finset V) ⊆ A := by
      intro z hz; rcases mem_insert.mp hz with rfl | h; exact hv1A; rw [mem_singleton.mp h]; exact hv2A
    have := card_le_card hsub; rw [card_pair hvne] at this; exact this
  have hAccard : 2 ≤ Aᶜ.card := by
    have hsub : ({w₁, w₂} : Finset V) ⊆ Aᶜ := by
      intro z hz; rcases mem_insert.mp hz with rfl | h
      · exact mem_compl.mpr hw1A
      · rw [mem_singleton.mp h]; exact mem_compl.mpr hw2A
    have := card_le_card hsub; rw [card_pair hwne] at this; exact this
  have hsumA : A.card + Aᶜ.card = Fintype.card V := by
    rw [card_compl, Nat.add_sub_of_le (card_le_univ A)]
  let G₁ := addApex G A {v₁, v₂}
  let G₂ := addApex G Aᶜ {w₁, w₂}
  have hc1 : Fintype.card (Option {x : V // x ∈ A}) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  have hc2 : Fintype.card (Option {x : V // x ∈ Aᶜ}) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  have hVsub : ({v₁, v₂} : Finset V) ⊆ A := by
    intro z hz; rcases mem_insert.mp hz with rfl | h; exact hv1A; rw [mem_singleton.mp h]; exact hv2A
  have hWsub : ({w₁, w₂} : Finset V) ⊆ Aᶜ := by
    intro z hz; rcases mem_insert.mp hz with rfl | h
    · exact mem_compl.mpr hw1A
    · rw [mem_singleton.mp h]; exact mem_compl.mpr hw2A
  have hdn1 : G₁.degree none = 2 := by
    rw [addApex_degree_none G A {v₁, v₂} hVsub, card_pair hvne]
  have hdn2 : G₂.degree none = 2 := by
    rw [addApex_degree_none G Aᶜ {w₁, w₂} hWsub, card_pair hwne]
  have hd1 : G₁.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (_ | x)
    · rw [hdn1]; omega
    · refine (addApex_degree_some_le G A {v₁, v₂} ?_ x).trans ((G.degree_le_maxDegree x.1).trans hd)
      intro z hz; rcases mem_insert.mp hz with rfl | h
      · exact ⟨w₁, hw1A, h1⟩
      · rw [mem_singleton.mp h]; exact ⟨w₂, hw2A, h2⟩
  have hd2 : G₂.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (_ | x)
    · rw [hdn2]; omega
    · refine (addApex_degree_some_le G Aᶜ {w₁, w₂} ?_ x).trans ((G.degree_le_maxDegree x.1).trans hd)
      intro z hz; rcases mem_insert.mp hz with rfl | h
      · exact ⟨v₁, fun h' => (mem_compl.mp h') hv1A, h1.symm⟩
      · rw [mem_singleton.mp h]; exact ⟨v₂, fun h' => (mem_compl.mp h') hv2A, h2.symm⟩
  obtain ⟨c₁₀, hc₁₀⟩ := validOn_of_hasPacking (ih_vert G₁ hc1 hd1)
  obtain ⟨c₂₀, hc₂₀⟩ := validOn_of_hasPacking (ih_vert G₂ hc2 hd2)
  obtain ⟨c₁, hc₁, _, htwo1⟩ := extend_deg_le_two hd1 none (by rw [hdn1])
    (validOn_mono (filter_subset _ _) hc₁₀)
  obtain ⟨c₂, hc₂, _, htwo2⟩ := extend_deg_le_two hd2 none (by rw [hdn2])
    (validOn_mono (filter_subset _ _) hc₂₀)
  let v₁' : Option {x : V // x ∈ A} := some ⟨v₁, hv1A⟩
  let v₂' : Option {x : V // x ∈ A} := some ⟨v₂, hv2A⟩
  let w₁' : Option {x : V // x ∈ Aᶜ} := some ⟨w₁, mem_compl.mpr hw1A⟩
  let w₂' : Option {x : V // x ∈ Aᶜ} := some ⟨w₂, mem_compl.mpr hw2A⟩
  have he11 : s(none, v₁') ∈ G₁.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₁, addApex, v₁'])
  have he12 : s(none, v₂') ∈ G₁.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₁, addApex, v₂'])
  have he21 : s(none, w₁') ∈ G₂.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₂, addApex, w₁'])
  have he22 : s(none, w₂') ∈ G₂.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (by simp [G₂, addApex, w₂'])
  obtain ⟨k₁, hk₁⟩ := htwo1 s(none, v₁') he11 (Sym2.mem_mk_left _ _)
  obtain ⟨k₂, hk₂⟩ := htwo1 s(none, v₂') he12 (Sym2.mem_mk_left _ _)
  obtain ⟨d₁, hd₁'⟩ := htwo2 s(none, w₁') he21 (Sym2.mem_mk_left _ _)
  obtain ⟨d₂, hd₂'⟩ := htwo2 s(none, w₂') he22 (Sym2.mem_mk_left _ _)
  have hk12 : k₁ ≠ k₂ := by
    intro h; subst h
    have hne : s(none, v₁') ≠ s(none, v₂') := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hvne (congrArg Subtype.val (Option.some.inj h2'))
      · dsimp [v₂'] at h1'; cases h1'
    exact (hc₁ _ he11 _ he12 hne (hk₁.trans hk₂.symm) none (Sym2.mem_mk_left _ _)
      none (Sym2.mem_mk_left _ _)).1 rfl
  have hd12 : d₁ ≠ d₂ := by
    intro h; subst h
    have hne : s(none, w₁') ≠ s(none, w₂') := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hwne (congrArg Subtype.val (Option.some.inj h2'))
      · dsimp [w₂'] at h1'; cases h1'
    exact (hc₂ _ he21 _ he22 hne (hd₁'.trans hd₂'.symm) none (Sym2.mem_mk_left _ _)
      none (Sym2.mem_mk_left _ _)).1 rfl
  let S₁ := G₁.edgeFinset.filter (fun e => (v₁' ∈ e ∨ v₂' ∈ e) ∧ none ∉ e)
  let S₂ := G₂.edgeFinset.filter (fun e => (w₁' ∈ e ∨ w₂' ∈ e) ∧ none ∉ e)
  let A₁ : Finset (Fin 17) := S₁.biUnion (fun e => match c₁ e with | .inl _ => ∅ | .inr k => {k})
  let A₂ : Finset (Fin 17) := S₂.biUnion (fun e => match c₂ e with | .inl _ => ∅ | .inr k => {k})
  have hk1_nA1 : k₁ ∉ A₁ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₁ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hvm, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, v₁') := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      rcases hvm with hv1e | hv2e
      · exact (hc₁ e heG _ he11 hne (hce.trans hk₁.symm) v₁' hv1e v₁' (Sym2.mem_mk_right _ _)).1 rfl
      · exact (hc₁ e heG _ he11 hne (hce.trans hk₁.symm) v₂' hv2e none (Sym2.mem_mk_left _ _)).2
          k₁ hce (by simp [G₁, addApex, v₂'])
  have hk2_nA1 : k₂ ∉ A₁ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₁ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hvm, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, v₂') := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      rcases hvm with hv1e | hv2e
      · exact (hc₁ e heG _ he12 hne (hce.trans hk₂.symm) v₁' hv1e none (Sym2.mem_mk_left _ _)).2
          k₂ hce (by simp [G₁, addApex, v₁'])
      · exact (hc₁ e heG _ he12 hne (hce.trans hk₂.symm) v₂' hv2e v₂' (Sym2.mem_mk_right _ _)).1 rfl
  have hd1_nA2 : d₁ ∉ A₂ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₂ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hwm, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, w₁') := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      rcases hwm with hw1e | hw2e
      · exact (hc₂ e heG _ he21 hne (hce.trans hd₁'.symm) w₁' hw1e w₁' (Sym2.mem_mk_right _ _)).1 rfl
      · exact (hc₂ e heG _ he21 hne (hce.trans hd₁'.symm) w₂' hw2e none (Sym2.mem_mk_left _ _)).2
          d₁ hce (by simp [G₂, addApex, w₂'])
  have hd2_nA2 : d₂ ∉ A₂ := by
    intro h; obtain ⟨e, heS, hke⟩ := mem_biUnion.mp h
    cases hce : c₂ e with
    | inl _ => simp [hce] at hke
    | inr r =>
      simp only [hce, mem_singleton] at hke; subst hke
      obtain ⟨heG, hwm, hnn⟩ := mem_filter.mp heS
      have hne : e ≠ s(none, w₂') := fun h' => hnn (h' ▸ Sym2.mem_mk_left _ _)
      rcases hwm with hw1e | hw2e
      · exact (hc₂ e heG _ he22 hne (hce.trans hd₂'.symm) w₁' hw1e none (Sym2.mem_mk_left _ _)).2
          d₂ hce (by simp [G₂, addApex, w₁'])
      · exact (hc₂ e heG _ he22 hne (hce.trans hd₂'.symm) w₂' hw2e w₂' (Sym2.mem_mk_right _ _)).1 rfl
  have hA1_card : A₁.card ≤ 6 := by
    have h1' : A₁.card ≤ S₁.card * 1 :=
      card_biUnion_le_card_mul S₁ (fun e => match c₁ e with | .inl _ => ∅ | .inr k => {k}) 1
        (fun e _ => by cases c₁ e <;> simp)
    have hsub : S₁ ⊆ ((G₁.edgeFinset.filter (fun e => v₁' ∈ e)).erase s(none, v₁')) ∪
        ((G₁.edgeFinset.filter (fun e => v₂' ∈ e)).erase s(none, v₂')) := by
      intro e he
      obtain ⟨heG, hvm, hnn⟩ := mem_filter.mp he
      rcases hvm with hv1e | hv2e
      · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _),
          mem_filter.mpr ⟨heG, hv1e⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _),
          mem_filter.mpr ⟨heG, hv2e⟩⟩)
    have hmv1 : s(none, v₁') ∈ G₁.edgeFinset.filter (fun e => v₁' ∈ e) :=
      mem_filter.mpr ⟨he11, Sym2.mem_mk_right _ _⟩
    have hmv2 : s(none, v₂') ∈ G₁.edgeFinset.filter (fun e => v₂' ∈ e) :=
      mem_filter.mpr ⟨he12, Sym2.mem_mk_right _ _⟩
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hmv1, card_erase_of_mem hmv2,
      degree_eq_card_edgeFinset_filter, degree_eq_card_edgeFinset_filter] at hle
    have := (G₁.degree_le_maxDegree v₁').trans hd1
    have := (G₁.degree_le_maxDegree v₂').trans hd1; omega
  have hA2_card : A₂.card ≤ 6 := by
    have h1' : A₂.card ≤ S₂.card * 1 :=
      card_biUnion_le_card_mul S₂ (fun e => match c₂ e with | .inl _ => ∅ | .inr k => {k}) 1
        (fun e _ => by cases c₂ e <;> simp)
    have hsub : S₂ ⊆ ((G₂.edgeFinset.filter (fun e => w₁' ∈ e)).erase s(none, w₁')) ∪
        ((G₂.edgeFinset.filter (fun e => w₂' ∈ e)).erase s(none, w₂')) := by
      intro e he
      obtain ⟨heG, hwm, hnn⟩ := mem_filter.mp he
      rcases hwm with hw1e | hw2e
      · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _),
          mem_filter.mpr ⟨heG, hw1e⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hnn (h ▸ Sym2.mem_mk_left _ _),
          mem_filter.mpr ⟨heG, hw2e⟩⟩)
    have hme1 : s(none, w₁') ∈ G₂.edgeFinset.filter (fun e => w₁' ∈ e) :=
      mem_filter.mpr ⟨he21, Sym2.mem_mk_right _ _⟩
    have hme2 : s(none, w₂') ∈ G₂.edgeFinset.filter (fun e => w₂' ∈ e) :=
      mem_filter.mpr ⟨he22, Sym2.mem_mk_right _ _⟩
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hme1, card_erase_of_mem hme2,
      degree_eq_card_edgeFinset_filter, degree_eq_card_edgeFinset_filter] at hle
    have := (G₂.degree_le_maxDegree w₁').trans hd2
    have := (G₂.degree_le_maxDegree w₂').trans hd2; omega
  obtain ⟨σ, hσ1, hσ2, hσdisj⟩ :=
    exists_perm_avoid_2 k₁ k₂ d₁ d₂ hk12 hd12 A₁ A₂ hk1_nA1 hk2_nA1 hd1_nA2 hd2_nA2 (by omega)
  let c₂' := Sum.map id σ ∘ c₂
  have hc₂' : IsValidOn G₂ G₂.edgeFinset c₂' := validOn_perm σ hc₂
  have hd₁'' : c₂' s(none, w₁') = Sum.inr k₁ := by simp [c₂', hd₁', hσ1]
  have hd₂'' : c₂' s(none, w₂') = Sum.inr k₂ := by simp [c₂', hd₂', hσ2]
  let f₀ : V → V → Fin 1 ⊕ Fin 17 := fun x y =>
    if hx : x ∈ A then
      if hy : y ∈ A then c₁ s(some ⟨x, hx⟩, some ⟨y, hy⟩)
      else if x = v₁ ∧ y = w₁ then Sum.inr k₁ else Sum.inr k₂
    else
      if hy : y ∈ A then (if y = v₁ ∧ x = w₁ then Sum.inr k₁ else Sum.inr k₂)
      else c₂' s(some ⟨x, mem_compl.mpr hx⟩, some ⟨y, mem_compl.mpr hy⟩)
  have hf₀_symm : ∀ x y, f₀ x y = f₀ y x := by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f₀, hx, hy, Sym2.eq_swap]
  let c : Sym2 V → Fin 1 ⊕ Fin 17 := Sym2.lift ⟨f₀, hf₀_symm⟩
  -- Check an A-edge against a cut edge (vᵢ, wᵢ)
  have check_A_cut : ∀ (a b : V) (ha : a ∈ A) (hb : b ∈ A) (vi wi : V) (hvi : vi ∈ A) (hwi : wi ∉ A)
      (ki : Fin 17), G.Adj a b → (vi = v₁ ∧ wi = w₁ ∧ ki = k₁ ∨ vi = v₂ ∧ wi = w₂ ∧ ki = k₂) →
      c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) = Sum.inr ki →
      ∀ x ∈ s(a, b), ∀ y ∈ s(vi, wi), x ≠ y ∧ ¬ G.Adj x y := by
    intro a b ha hb vi wi hvi hwi ki hab hwhich hcol x hx y hy
    have hxA : x ∈ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hxe : some (⟨x, hxA⟩ : {z // z ∈ A}) ∈ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    have hki_eq : c₁ s(none, some ⟨vi, hvi⟩) = Sum.inr ki ∧
        s(none, some ⟨vi, hvi⟩) ∈ G₁.edgeFinset := by
      rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨hk₁, he11⟩
      · exact ⟨hk₂, he12⟩
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · have hne : s(some (⟨a, ha⟩ : {z // z ∈ A}), some (⟨b, hb⟩ : {z // z ∈ A})) ≠
          s(none, some (⟨y, hvi⟩ : {z // z ∈ A})) := by simp
      obtain ⟨h1', h2'⟩ := hc₁ _ (SimpleGraph.mem_edgeFinset.mpr hab) _ hki_eq.2 hne
        (hcol.trans hki_eq.1.symm) (some ⟨x, hxA⟩) hxe (some ⟨y, hvi⟩) (Sym2.mem_mk_right _ _)
      exact ⟨fun h => h1' (congrArg some (Subtype.ext h)), fun hg => h2' ki hcol hg⟩
    · refine ⟨fun h => hwi (h ▸ hxA), fun hg => ?_⟩
      have hxvi : x = vi := by
        rcases honly x hxA y hwi hg with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
        · rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rfl
          · exact False.elim (hwne hw.symm)
        · rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact False.elim (hwne hw)
          · rfl
      have hne : s(some (⟨a, ha⟩ : {z // z ∈ A}), some (⟨b, hb⟩ : {z // z ∈ A})) ≠
          s(none, some (⟨vi, hvi⟩ : {z // z ∈ A})) := by simp
      exact (hc₁ _ (SimpleGraph.mem_edgeFinset.mpr hab) _ hki_eq.2 hne
        (hcol.trans hki_eq.1.symm) (some ⟨x, hxA⟩) hxe (some ⟨vi, hvi⟩) (Sym2.mem_mk_right _ _)).1
        (congrArg some (Subtype.ext hxvi))
  have check_Ac_cut : ∀ (a b : V) (ha : a ∉ A) (hb : b ∉ A) (vi wi : V) (hvi : vi ∈ A) (hwi : wi ∉ A)
      (ki : Fin 17), G.Adj a b → (vi = v₁ ∧ wi = w₁ ∧ ki = k₁ ∨ vi = v₂ ∧ wi = w₂ ∧ ki = k₂) →
      c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) = Sum.inr ki →
      ∀ x ∈ s(a, b), ∀ y ∈ s(vi, wi), x ≠ y ∧ ¬ G.Adj x y := by
    intro a b ha hb vi wi hvi hwi ki hab hwhich hcol x hx y hy
    have hxA : x ∉ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hxe : some (⟨x, mem_compl.mpr hxA⟩ : {z // z ∈ Aᶜ}) ∈
        s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    have hki_eq : c₂' s(none, some ⟨wi, mem_compl.mpr hwi⟩) = Sum.inr ki ∧
        s(none, some ⟨wi, mem_compl.mpr hwi⟩) ∈ G₂.edgeFinset := by
      rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨hd₁'', he21⟩
      · exact ⟨hd₂'', he22⟩
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · refine ⟨fun h => hxA (h ▸ hvi), fun hg => ?_⟩
      have hxwi : x = wi := by
        rcases honly y hvi x hxA hg.symm with ⟨hv', rfl⟩ | ⟨hv', rfl⟩
        · rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rfl
          · exact False.elim (hvne hv'.symm)
        · rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact False.elim (hvne hv')
          · rfl
      have hne : s(some (⟨a, mem_compl.mpr ha⟩ : {z // z ∈ Aᶜ}),
            some (⟨b, mem_compl.mpr hb⟩ : {z // z ∈ Aᶜ})) ≠
          s(none, some (⟨wi, mem_compl.mpr hwi⟩ : {z // z ∈ Aᶜ})) := by simp
      exact (hc₂' _ (SimpleGraph.mem_edgeFinset.mpr hab) _ hki_eq.2 hne
        (hcol.trans hki_eq.1.symm) (some ⟨x, mem_compl.mpr hxA⟩) hxe
        (some ⟨wi, mem_compl.mpr hwi⟩) (Sym2.mem_mk_right _ _)).1
        (congrArg some (Subtype.ext hxwi))
    · have hne : s(some (⟨a, mem_compl.mpr ha⟩ : {z // z ∈ Aᶜ}),
            some (⟨b, mem_compl.mpr hb⟩ : {z // z ∈ Aᶜ})) ≠
          s(none, some (⟨y, mem_compl.mpr hwi⟩ : {z // z ∈ Aᶜ})) := by simp
      obtain ⟨h1', h2'⟩ := hc₂' _ (SimpleGraph.mem_edgeFinset.mpr hab) _ hki_eq.2 hne
        (hcol.trans hki_eq.1.symm) (some ⟨x, mem_compl.mpr hxA⟩) hxe
        (some ⟨y, mem_compl.mpr hwi⟩) (Sym2.mem_mk_right _ _)
      exact ⟨fun h => h1' (congrArg some (Subtype.ext h)), fun hg => h2' ki hcol hg⟩
  have check_cross : ∀ (a b u z : V) (ha : a ∈ A) (hb : b ∈ A) (hu : u ∉ A) (hz : z ∉ A),
      G.Adj a b → G.Adj u z →
      c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) =
        c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) →
      ∀ x ∈ s(a, b), ∀ y ∈ s(u, z),
        x ≠ y ∧ (∀ k : Fin 17, c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) = Sum.inr k → ¬ G.Adj x y) := by
    intro a b u z ha hb hu hz hab huz hcol x hx y hy
    have hxA : x ∈ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hyA : y ∉ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
    refine ⟨fun h => hyA (h ▸ hxA), fun k hk hadj => ?_⟩
    have hvm : v₁' ∈ s(some ⟨a, ha⟩, some ⟨b, hb⟩) ∨ v₂' ∈ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by
      rcases honly x hxA y hyA hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [v₁']
      · right; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [v₂']
    have hwm : w₁' ∈ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) ∨
        w₂' ∈ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      rcases honly x hxA y hyA hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [w₁']
      · right; rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [w₂']
    have hkA1 : k ∈ A₁ := mem_biUnion.mpr ⟨_, mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hab, hvm, by simp⟩, by simp [hk]⟩
    have hc2f : c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) = Sum.inr k :=
      hcol.symm.trans hk
    cases h2f : c₂ s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) with
    | inl _ => simp [c₂', h2f] at hc2f
    | inr r =>
      simp only [c₂', Function.comp, h2f, Sum.map_inr, Sum.inr.injEq] at hc2f
      have hrA2 : r ∈ A₂ := mem_biUnion.mpr ⟨_, mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr huz, hwm, by simp⟩, by simp [h2f]⟩
      exact disjoint_left.mp hσdisj (mem_image.mpr ⟨r, hrA2, hc2f⟩) hkA1
  have splitE : ∀ e ∈ G.edgeFinset,
      e = s(v₁, w₁) ∨ e = s(v₂, w₂) ∨
      (∃ a b, ∃ (ha : a ∈ A) (hb : b ∈ A), G.Adj a b ∧ e = s(a, b)) ∨
      (∃ u z, ∃ (hu : u ∉ A) (hz : z ∉ A), G.Adj u z ∧ e = s(u, z)) := by
    intro e he
    induction e with
    | h x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact Or.inr (Or.inr (Or.inl ⟨x, y, hx, hy, hadj, rfl⟩))
      · rcases honly x hx y hy hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases honly y hy x hx hadj.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, hx, hy, hadj, rfl⟩))
  have hcv1 : c s(v₁, w₁) = Sum.inr k₁ := by simp [c, f₀, hv1A, hw1A]
  have hcv2 : c s(v₂, w₂) = Sum.inr k₂ := by simp [c, f₀, hv2A, hw2A, Ne.symm hvne]
  apply hasPacking_of_validOn (c := c)
  intro e he f hf hef hcol x hx y hy
  rcases splitE e he with rfl | rfl | ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩ <;>
  rcases splitE f hf with rfl | rfl | ⟨u, z, hu, hz, huz, rfl⟩ | ⟨u, z, hu, hz, huz, rfl⟩
  · exact False.elim (hef rfl)
  · rw [hcv1, hcv2] at hcol; exact False.elim (hk12 (Sum.inr.inj hcol))
  · have hcf : c s(u, z) = c₁ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hcv1, hcf] at hcol; rw [hcv1]
    obtain ⟨hne, ha'⟩ := check_A_cut u z hu hz v₁ w₁ hv1A hw1A k₁ huz (Or.inl ⟨rfl, rfl, rfl⟩) hcol.symm y hy x hx
    exact ⟨Ne.symm hne, fun _ _ hg => ha' hg.symm⟩
  · have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hcv1, hcf] at hcol; rw [hcv1]
    obtain ⟨hne, ha'⟩ := check_Ac_cut u z hu hz v₁ w₁ hv1A hw1A k₁ huz (Or.inl ⟨rfl, rfl, rfl⟩) hcol.symm y hy x hx
    exact ⟨Ne.symm hne, fun _ _ hg => ha' hg.symm⟩
  · rw [hcv2, hcv1] at hcol; exact False.elim (hk12 (Sum.inr.inj hcol).symm)
  · exact False.elim (hef rfl)
  · have hcf : c s(u, z) = c₁ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hcv2, hcf] at hcol; rw [hcv2]
    obtain ⟨hne, ha'⟩ := check_A_cut u z hu hz v₂ w₂ hv2A hw2A k₂ huz (Or.inr ⟨rfl, rfl, rfl⟩) hcol.symm y hy x hx
    exact ⟨Ne.symm hne, fun _ _ hg => ha' hg.symm⟩
  · have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hcv2, hcf] at hcol; rw [hcv2]
    obtain ⟨hne, ha'⟩ := check_Ac_cut u z hu hz v₂ w₂ hv2A hw2A k₂ huz (Or.inr ⟨rfl, rfl, rfl⟩) hcol.symm y hy x hx
    exact ⟨Ne.symm hne, fun _ _ hg => ha' hg.symm⟩
  · have hce : c s(a, b) = c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    rw [hce, hcv1] at hcol; rw [hce]
    obtain ⟨hne, ha'⟩ := check_A_cut a b ha hb v₁ w₁ hv1A hw1A k₁ hab (Or.inl ⟨rfl, rfl, rfl⟩) hcol x hx y hy
    exact ⟨hne, fun _ _ hg => ha' hg⟩
  · have hce : c s(a, b) = c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    rw [hce, hcv2] at hcol; rw [hce]
    obtain ⟨hne, ha'⟩ := check_A_cut a b ha hb v₂ w₂ hv2A hw2A k₂ hab (Or.inr ⟨rfl, rfl, rfl⟩) hcol x hx y hy
    exact ⟨hne, fun _ _ hg => ha' hg⟩
  · have hce : c s(a, b) = c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₁ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    have hxA : x ∈ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hyA : y ∈ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
    have hne' : s(some ⟨a, ha⟩, some ⟨b, hb⟩) ≠
        (s(some ⟨u, hu⟩, some ⟨z, hz⟩) : Sym2 (Option {x : V // x ∈ A})) := by
      intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · cases h1'; cases h2'; rfl
      · cases h1'; cases h2'; exact Sym2.eq_swap
    have hx' : some (⟨x, hxA⟩ : {z // z ∈ A}) ∈ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    have hy' : some (⟨y, hyA⟩ : {z // z ∈ A}) ∈ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by
      rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp
    obtain ⟨h1', h2'⟩ := hc₁ _ (SimpleGraph.mem_edgeFinset.mpr hab) _
      (SimpleGraph.mem_edgeFinset.mpr huz) hne' hcol (some ⟨x, hxA⟩) hx' (some ⟨y, hyA⟩) hy'
    exact ⟨fun h => h1' (congrArg some (Subtype.ext h)), fun k hk hg => h2' k hk hg⟩
  · have hce : c s(a, b) = c₁ s(some ⟨a, ha⟩, some ⟨b, hb⟩) := by simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    exact check_cross a b u z ha hb hu hz hab huz hcol x hx y hy
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    rw [hce, hcv1] at hcol; rw [hce]
    obtain ⟨hne, ha'⟩ := check_Ac_cut a b ha hb v₁ w₁ hv1A hw1A k₁ hab (Or.inl ⟨rfl, rfl, rfl⟩) hcol x hx y hy
    exact ⟨hne, fun _ _ hg => ha' hg⟩
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    rw [hce, hcv2] at hcol; rw [hce]
    obtain ⟨hne, ha'⟩ := check_Ac_cut a b ha hb v₂ w₂ hv2A hw2A k₂ hab (Or.inr ⟨rfl, rfl, rfl⟩) hcol x hx y hy
    exact ⟨hne, fun _ _ hg => ha' hg⟩
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₁ s(some ⟨u, hu⟩, some ⟨z, hz⟩) := by simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    obtain ⟨hne, ha'⟩ := check_cross u z a b hu hz ha hb huz hab hcol.symm y hy x hx
    exact ⟨Ne.symm hne, fun k hk hg => ha' k (hcol.symm.trans hk) hg.symm⟩
  · have hce : c s(a, b) = c₂' s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      simp [c, f₀, ha, hb]
    have hcf : c s(u, z) = c₂' s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      simp [c, f₀, hu, hz]
    rw [hce, hcf] at hcol; rw [hce]
    have hxA : x ∉ A := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hyA : y ∉ A := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption
    have hne' : s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) ≠
        (s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) : Sym2 (Option {x : V // x ∈ Aᶜ})) := by
      intro h; apply hef; rcases Sym2.eq_iff.mp h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · cases h1'; cases h2'; rfl
      · cases h1'; cases h2'; exact Sym2.eq_swap
    have hx' : some (⟨x, mem_compl.mpr hxA⟩ : {z // z ∈ Aᶜ}) ∈
        s(some ⟨a, mem_compl.mpr ha⟩, some ⟨b, mem_compl.mpr hb⟩) := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    have hy' : some (⟨y, mem_compl.mpr hyA⟩ : {z // z ∈ Aᶜ}) ∈
        s(some ⟨u, mem_compl.mpr hu⟩, some ⟨z, mem_compl.mpr hz⟩) := by
      rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp
    obtain ⟨h1', h2'⟩ := hc₂' _ (SimpleGraph.mem_edgeFinset.mpr hab) _
      (SimpleGraph.mem_edgeFinset.mpr huz) hne' hcol
      (some ⟨x, mem_compl.mpr hxA⟩) hx' (some ⟨y, mem_compl.mpr hyA⟩) hy'
    exact ⟨fun h => h1' (congrArg some (Subtype.ext h)), fun k hk hg => h2' k hk hg⟩

lemma hasPacking_of_cut_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4) (hmin3 : ∀ v : V, 3 ≤ G.degree v)
    (ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (A : Finset V) (hcut : (cutEdges G A).card = 2) : HasPacking G 1 17 := by
  obtain ⟨e₁, e₂, hene, hset⟩ := card_eq_two.mp hcut
  have he1m : e₁ ∈ cutEdges G A := by rw [hset]; simp
  have he2m : e₂ ∈ cutEdges G A := by rw [hset]; simp
  obtain ⟨v₁, hv1A, w₁, hw1A, rfl, h1⟩ := exists_endpoints_of_mem_cutEdges he1m
  obtain ⟨v₂, hv2A, w₂, hw2A, rfl, h2⟩ := exists_endpoints_of_mem_cutEdges he2m
  have honly : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → (x = v₁ ∧ y = w₁) ∨ (x = v₂ ∧ y = w₂) := by
    intro x hx y hy hadj
    have hm : s(x, y) ∈ cutEdges G A := (mem_cutEdges_mk hx hy).mpr hadj
    rw [hset, mem_insert, mem_singleton] at hm
    rcases hm with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (hw1A hx)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hw2A hx)
  by_cases hv : v₁ = v₂
  · subst hv
    have hwne : w₁ ≠ w₂ := fun h => hene (by rw [h])
    refine hasPacking_of_cut_two_shared hd hmin3 ih_vert A v₁ w₁ w₂ hv1A hw1A hw2A hwne h1 h2 ?_
    intro x hx y hy hadj
    rcases honly x hx y hy hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · by_cases hw : w₁ = w₂
    · subst hw
      refine hasPacking_of_cut_two_shared hd hmin3 ih_vert Aᶜ w₁ v₁ v₂
        (mem_compl.mpr hw1A) (by simp [hv1A]) (by simp [hv2A]) hv h1.symm h2.symm ?_
      intro x hx y hy hadj
      rw [mem_compl] at hx hy; push Not at hy
      rcases honly y hy x hx hadj.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩
    · exact hasPacking_of_cut_two_disjoint hd ih_vert A v₁ v₂ w₁ w₂ hv1A hv2A hw1A hw2A
        hv hw h1 h2 honly

/-- Lemma `3v3v`: if two adjacent vertices both have degree 3, then `G` has a good coloring. -/
lemma hasPacking_of_adj_deg_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    (ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (u v : V) (huv : G.Adj u v) (hdu : G.degree u = 3) (hdv : G.degree v = 3) :
    HasPacking G 1 17 := by
  classical
  have huv_ne : u ≠ v := huv.ne
  let W := {x : V // x ≠ v}
  let H : SimpleGraph W :=
    { Adj := fun x y => x ≠ y ∧
        (G.Adj x.1 y.1 ∨ (x.1 = u ∧ G.Adj v y.1) ∨ (y.1 = u ∧ G.Adj v x.1))
      symm := ⟨by
        rintro x y ⟨hne, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨Ne.symm hne, Or.inl h.symm⟩
        · exact ⟨Ne.symm hne, Or.inr (Or.inr ⟨h1, h2⟩)⟩
        · exact ⟨Ne.symm hne, Or.inr (Or.inl ⟨h1, h2⟩)⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcardW : Fintype.card W < Fintype.card V := by
    have h1 : Fintype.card W = Fintype.card V - 1 := by
      have hc := Fintype.card_subtype_compl (fun x : V => x = v)
      simp [W, Fintype.card_unique] at hc ⊢
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hdH : H.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    by_cases hxu : x.1 = u
    · have hsub : (H.neighborFinset x).image Subtype.val ⊆
          (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        obtain ⟨hxy, hadj⟩ := (H.mem_neighborFinset x y).mp hy
        have hyu : y.1 ≠ u := fun h => hxy (Subtype.ext (hxu.trans h.symm))
        rcases hadj with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact mem_union_left _ (mem_erase.mpr ⟨y.2, (G.mem_neighborFinset u y.1).mpr (hxu ▸ h1)⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨hyu, (G.mem_neighborFinset v y.1).mpr h2⟩)
        · exact False.elim (hyu h1)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_image_of_injective _ Subtype.val_injective,
        card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
        card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
      omega
    · by_cases hvx : G.Adj v x.1
      · have hsub : (H.neighborFinset x).image Subtype.val ⊆
            insert u ((G.neighborFinset x.1).erase v) := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
          obtain ⟨_, h1 | ⟨h1, _⟩ | ⟨h1, _⟩⟩ := (H.mem_neighborFinset x y).mp hy
          · exact mem_insert_of_mem (mem_erase.mpr ⟨y.2, (G.mem_neighborFinset x.1 y.1).mpr h1⟩)
          · exact False.elim (hxu h1)
          · rw [h1]; exact mem_insert_self _ _
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        rw [card_image_of_injective _ Subtype.val_injective,
          card_erase_of_mem ((G.mem_neighborFinset x.1 v).mpr hvx.symm),
          G.card_neighborFinset_eq_degree] at hle
        have hdx := (G.degree_le_maxDegree x.1).trans hd
        have hpos : 0 < G.degree x.1 := by
          rw [← G.card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨v, (G.mem_neighborFinset x.1 v).mpr hvx.symm⟩
        omega
      · have hsub : (H.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
          obtain ⟨_, h1 | ⟨h1, _⟩ | ⟨_, h2⟩⟩ := (H.mem_neighborFinset x y).mp hy
          · exact (G.mem_neighborFinset x.1 y.1).mpr h1
          · exact False.elim (hxu h1)
          · exact False.elim (hvx h2)
        have hle := card_le_card hsub
        rw [card_image_of_injective _ Subtype.val_injective, G.card_neighborFinset_eq_degree] at hle
        exact hle.trans ((G.degree_le_maxDegree x.1).trans hd)
  obtain ⟨cH, hcH⟩ := validOn_of_hasPacking (ih_vert H hcardW hdH)
  let φ : V → W := fun x => if hx : x = v then ⟨u, huv_ne⟩ else ⟨x, hx⟩
  have hφ_adj : ∀ a b : V, G.Adj a b → φ a = φ b ∨ H.Adj (φ a) (φ b) := by
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · left; simp [φ, ha, hb]
    · by_cases hbu : b = u
      · left; simp [φ, ha, hbu]
      · right
        have hne : φ a ≠ φ b := by
          intro h; have h' := congrArg Subtype.val h
          simp only [φ, dif_pos ha, dif_neg hb] at h'; exact hbu h'.symm
        refine ⟨hne, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
        · simp [φ, ha]
        · simp [φ, hb, ha ▸ hab]
    · by_cases hau : a = u
      · left; simp [φ, hb, hau]
      · right
        have hne : φ a ≠ φ b := by
          intro h; have h' := congrArg Subtype.val h
          simp only [φ, dif_neg ha, dif_pos hb] at h'; exact hau h'
        refine ⟨hne, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · simp [φ, hb]
        · simp [φ, ha, hb ▸ hab.symm]
    · right
      have hne : φ a ≠ φ b := by
        intro h; have h' := congrArg Subtype.val h
        simp only [φ, dif_neg ha, dif_neg hb] at h'; exact hab.ne h'
      refine ⟨hne, Or.inl ?_⟩
      simp [φ, ha, hb, hab]
  let C : Finset V := G.neighborFinset u ∩ G.neighborFinset v
  let R : Finset (Sym2 V) := C.image (fun x => s(v, x))
  let E₀ : Finset (Sym2 V) := (G.edgeFinset.erase s(u, v)) \ R
  let c₀ : Sym2 V → Fin 1 ⊕ Fin 17 := fun e => cH (Sym2.map φ e)
  have hmap_in_H : ∀ e ∈ E₀, Sym2.map φ e ∈ H.edgeFinset := by
    intro e he
    obtain ⟨he1, _⟩ := mem_sdiff.mp he
    obtain ⟨hne, heG⟩ := mem_erase.mp he1
    induction e with
    | h a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      have hne_φ : φ a ≠ φ b := by
        intro h
        by_cases ha : a = v <;> by_cases hb : b = v
        · exact hab.ne (ha.trans hb.symm)
        · have h' := congrArg Subtype.val h
          simp only [φ, dif_pos ha, dif_neg hb] at h'
          exact hne (by rw [ha, ← h', Sym2.eq_swap])
        · have h' := congrArg Subtype.val h
          simp only [φ, dif_neg ha, dif_pos hb] at h'
          exact hne (by rw [hb, h'])
        · have h' := congrArg Subtype.val h
          simp only [φ, dif_neg ha, dif_neg hb] at h'
          exact hab.ne h'
      exact SimpleGraph.mem_edgeFinset.mpr ((hφ_adj a b hab).resolve_left hne_φ)
  have hmap_inj : ∀ e ∈ E₀, ∀ f ∈ E₀, Sym2.map φ e = Sym2.map φ f → e = f := by
    intro e he f hf heq
    obtain ⟨he1, heR⟩ := mem_sdiff.mp he
    obtain ⟨hf1, hfR⟩ := mem_sdiff.mp hf
    have heG : e ∈ G.edgeFinset := mem_of_mem_erase he1
    have hfG : f ∈ G.edgeFinset := mem_of_mem_erase hf1
    have hφ_eq : ∀ a b : V, φ a = φ b → a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      intro a b h
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact Or.inl (ha.trans hb.symm)
      · have h' := congrArg Subtype.val h
        simp only [φ, dif_pos ha, dif_neg hb] at h'
        exact Or.inr (Or.inr ⟨ha, h'.symm⟩)
      · have h' := congrArg Subtype.val h
        simp only [φ, dif_neg ha, dif_pos hb] at h'
        exact Or.inr (Or.inl ⟨h', hb⟩)
      · have h' := congrArg Subtype.val h
        simp only [φ, dif_neg ha, dif_neg hb] at h'
        exact Or.inl h'
    induction e with
    | h a b =>
      induction f with
      | h c d =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
        have hcd : G.Adj c d := SimpleGraph.mem_edgeFinset.mp hfG
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hbad : ∀ x, G.Adj u x → G.Adj v x → s(v, x) ∈ R := fun x h1 h2 =>
          mem_image.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr h1,
            (G.mem_neighborFinset v x).mpr h2⟩, rfl⟩
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hφ_eq a c h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hφ_eq b d h2 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact False.elim (hfR (hbad a hab.symm hcd.symm |> fun h => Sym2.eq_swap ▸ h))
          · exact False.elim (heR (hbad a hcd.symm hab.symm |> fun h => Sym2.eq_swap ▸ h))
          · exact False.elim (hfR (hbad b hab hcd))
          · exact False.elim (hab.ne rfl)
          · exact False.elim ((mem_erase.mp he1).1 rfl)
          · exact False.elim (heR (hbad b hcd hab))
          · exact False.elim ((mem_erase.mp he1).1 Sym2.eq_swap)
          · exact False.elim (hab.ne rfl)
        · rcases hφ_eq a d h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hφ_eq b c h2 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Sym2.eq_swap
          · exact False.elim (hfR (hbad a hab.symm hcd))
          · exact False.elim (heR (hbad a hcd hab.symm |> fun h => Sym2.eq_swap ▸ h))
          · exact False.elim (hfR (hbad b hab hcd.symm |> fun h => Sym2.eq_swap ▸ h))
          · exact False.elim (hab.ne rfl)
          · exact False.elim ((mem_erase.mp he1).1 rfl)
          · exact False.elim (heR (hbad b hcd.symm hab))
          · exact False.elim ((mem_erase.mp he1).1 Sym2.eq_swap)
          · exact False.elim (hab.ne rfl)
  have hc₀ : IsValidOn G E₀ c₀ := by
    intro e he f hf hef hcol x hx y hy
    have hne' : Sym2.map φ e ≠ Sym2.map φ f := fun h => hef (hmap_inj e he f hf h)
    obtain ⟨h1, h2⟩ := hcH _ (hmap_in_H e he) _ (hmap_in_H f hf) hne' hcol
      (φ x) (Sym2.mem_map.mpr ⟨x, hx, rfl⟩) (φ y) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)
    refine ⟨fun h => h1 (congrArg φ h), fun k hk hadj => ?_⟩
    rcases hφ_adj x y hadj with hφeq | hφadj
    · exact h1 hφeq
    · exact h2 k hk hφadj
  -- Greedily extend c₀ over R (each s(v, x) with x ∈ C has ≤ 15 conflicts in all of G)
  have hextR : ∀ (S : Finset V), S ⊆ C →
      ∃ c₁ : Sym2 V → Fin 1 ⊕ Fin 17, IsValidOn G (E₀ ∪ S.image (fun x => s(v, x))) c₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨c₀, by simpa using hc₀⟩
    | @insert x S' hxS ih =>
      intro hsub
      obtain ⟨c₁, hc₁⟩ := ih ((subset_insert x S').trans hsub)
      have hxC : x ∈ C := hsub (mem_insert_self x S')
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hxC).1
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (mem_inter.mp hxC).2
      have hnot : s(v, x) ∉ E₀ ∪ S'.image (fun y => s(v, y)) := by
        intro hm
        rcases mem_union.mp hm with hE | hS
        · exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨x, hxC, rfl⟩)
        · obtain ⟨y, hyS, hyq⟩ := mem_image.mp hS
          have hxy : y = x := by
            rcases Sym2.eq_iff.mp hyq with ⟨_, rfl⟩ | ⟨h1, _⟩
            · rfl
            · exact False.elim (hvx.ne h1)
          exact hxS (hxy ▸ hyS)
      have hcard_bad : ((E₀ ∪ S'.image (fun y => s(v, y))).filter
          (fun f => ¬ apart G s(v, x) f)).card ≤ 16 := by
        have hsubG : E₀ ∪ S'.image (fun y => s(v, y)) ⊆ G.edgeFinset := by
          intro f hf
          rcases mem_union.mp hf with hE | hS
          · exact mem_of_mem_erase (mem_sdiff.mp hE).1
          · obtain ⟨y, hyS, rfl⟩ := mem_image.mp hS
            have hyC := hsub (mem_insert_of_mem hyS)
            exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset v y).mp (mem_inter.mp hyC).2)
        let Nu := ({u} : Finset V)
        let Nrest := (((G.neighborFinset v).erase x).erase u) ∪ (((G.neighborFinset x).erase v).erase u)
        have hbad_sub : ((E₀ ∪ S'.image (fun y => s(v, y))).filter (fun f => ¬ apart G s(v, x) f)) ⊆
            (G.edgeFinset.filter (fun f => u ∈ f)) ∪
            (Nrest.biUnion (fun z => G.edgeFinset.filter (fun f => z ∈ f))) := by
          intro f hf
          obtain ⟨hfA, hbad⟩ := mem_filter.mp hf
          have hfG : f ∈ G.edgeFinset := hsubG hfA
          have hne : f ≠ s(v, x) := fun h => hnot (h ▸ hfA)
          obtain ⟨z, hz, hzf⟩ := cover_not_apart (SimpleGraph.mem_edgeFinset.mp hfG) hne hbad
          by_cases hzu : z = u
          · subst hzu; exact mem_union_left _ (mem_filter.mpr ⟨hfG, hzf⟩)
          · refine mem_union_right _ (mem_biUnion.mpr ⟨z, ?_, mem_filter.mpr ⟨hfG, hzf⟩⟩)
            rcases mem_union.mp hz with hz1 | hz2
            · exact mem_union_left _ (mem_erase.mpr ⟨hzu, hz1⟩)
            · exact mem_union_right _ (mem_erase.mpr ⟨hzu, hz2⟩)
        have hNrest : Nrest.card ≤ 3 := by
          have h1 : (((G.neighborFinset v).erase x).erase u).card = 1 := by
            have hx_in : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hvx
            have hu_in : u ∈ (G.neighborFinset v).erase x :=
              mem_erase.mpr ⟨hux.ne, (G.mem_neighborFinset v u).mpr huv.symm⟩
            rw [card_erase_of_mem hu_in, card_erase_of_mem hx_in, G.card_neighborFinset_eq_degree]
            omega
          have h2 : (((G.neighborFinset x).erase v).erase u).card ≤ 2 := by
            have hv_in : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hvx.symm
            have hu_in : u ∈ (G.neighborFinset x).erase v :=
              mem_erase.mpr ⟨huv_ne, (G.mem_neighborFinset x u).mpr hux.symm⟩
            rw [card_erase_of_mem hu_in, card_erase_of_mem hv_in, G.card_neighborFinset_eq_degree]
            have := (G.degree_le_maxDegree x).trans hd; omega
          have hu : Nrest.card ≤ (((G.neighborFinset v).erase x).erase u).card +
              (((G.neighborFinset x).erase v).erase u).card :=
            card_union_le _ _
          omega
        have hc_rest : (Nrest.biUnion (fun z => G.edgeFinset.filter (fun f => z ∈ f))).card ≤
            Nrest.card * 4 :=
          card_biUnion_le_card_mul _ _ 4 (fun z _ => by
            rw [degree_eq_card_edgeFinset_filter]; exact (G.degree_le_maxDegree z).trans hd)
        have hc_u : (G.edgeFinset.filter (fun f => u ∈ f)).card = 3 := by
          rw [degree_eq_card_edgeFinset_filter]; exact hdu
        have hc_all := (card_le_card hbad_sub).trans (card_union_le _ _)
        omega
      obtain ⟨k, hk⟩ := validOn_extend_two hc₁ s(v, x) hnot hcard_bad
      have hset : E₀ ∪ (insert x S').image (fun y => s(v, y)) =
          insert s(v, x) (E₀ ∪ S'.image (fun y => s(v, y))) := by
        rw [image_insert, union_insert]
      exact ⟨_, hset ▸ hk⟩
  obtain ⟨c₁, hc₁⟩ := hextR C (Subset.refl C)
  have hE1 : E₀ ∪ R = G.edgeFinset.erase s(u, v) := by
    have hRsub : R ⊆ G.edgeFinset.erase s(u, v) := by
      intro e he
      obtain ⟨x, hxC, rfl⟩ := mem_image.mp he
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hxC).1
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (mem_inter.mp hxC).2
      refine mem_erase.mpr ⟨?_, SimpleGraph.mem_edgeFinset.mpr hvx⟩
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv_ne h1.symm
      · exact hux.ne h2.symm
    exact sdiff_union_of_subset hRsub
  rw [hE1] at hc₁
  -- Finally color s(u, v): ≤ 4 * 4 = 16 conflicts
  have hbad_uv : ((G.edgeFinset.erase s(u, v)).filter (fun f => ¬ apart G s(u, v) f)).card ≤ 16 := by
    let N := (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u
    have hsub : (G.edgeFinset.erase s(u, v)).filter (fun f => ¬ apart G s(u, v) f) ⊆
        N.biUnion (fun z => G.edgeFinset.filter (fun f => z ∈ f)) := by
      intro f hf
      obtain ⟨hf1, hbad⟩ := mem_filter.mp hf
      obtain ⟨hne, hfG⟩ := mem_erase.mp hf1
      obtain ⟨z, hz, hzf⟩ := cover_not_apart (SimpleGraph.mem_edgeFinset.mp hfG) hne hbad
      exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hfG, hzf⟩⟩
    have hN : N.card ≤ 4 := by
      have hu : N.card ≤ ((G.neighborFinset u).erase v).card + ((G.neighborFinset v).erase u).card :=
        card_union_le _ _
      rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
        card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hu
      omega
    have hbi := card_biUnion_le_card_mul N (fun z => G.edgeFinset.filter (fun f => z ∈ f)) 4
      (fun z _ => by rw [degree_eq_card_edgeFinset_filter]; exact (G.degree_le_maxDegree z).trans hd)
    have := card_le_card hsub
    omega
  obtain ⟨k, hk⟩ := validOn_extend_two hc₁ s(u, v) (notMem_erase _ _) hbad_uv
  rw [insert_erase (SimpleGraph.mem_edgeFinset.mpr huv)] at hk
  exact hasPacking_of_validOn hk

/-- Lemma `4-regular`: if every vertex has degree 3 or 4, no two 3-vertices are adjacent,
and strictly denser graphs on `V` have good colorings, then `G` has a good coloring if any
3-vertex exists. -/
lemma hasPacking_of_exists_deg_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    (hmin3 : ∀ v : V, 3 ≤ G.degree v)
    (hno33 : ∀ u v : V, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (ih_edge : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      G.edgeFinset.card < H.edgeFinset.card → H.maxDegree ≤ 4 → HasPacking H 1 17)
    (u : V) (hdu : G.degree u = 3) : HasPacking G 1 17 := by
  classical
  have hodd_u : Odd (G.degree u) := ⟨1, by omega⟩
  obtain ⟨v, huv_ne, hodd_v⟩ := G.exists_ne_odd_degree_of_exists_odd_degree u hodd_u
  have hdv : G.degree v = 3 := by
    have h1 := hmin3 v
    have h2 := (G.degree_le_maxDegree v).trans hd
    rcases hodd_v with ⟨k, hk⟩
    omega
  have hnadj : ¬ G.Adj u v := fun hadj => hno33 u v hadj hdu hdv
  let H : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hle : G ≤ H := le_sup_left
  have hH_adj : ∀ x y : V, H.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y
    simp only [H, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv_ne.symm⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv_ne⟩
  have hlt : G.edgeFinset.card < H.edgeFinset.card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro e he
      exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he))
    · intro heq
      have hm : s(u, v) ∈ H.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((hH_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rw [← heq] at hm
      exact hnadj (SimpleGraph.mem_edgeFinset.mp hm)
  have hdH : H.maxDegree ≤ 4 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    by_cases hxu : x = u
    · subst hxu
      have hset : H.neighborFinset x = insert v (G.neighborFinset x) := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, mem_insert, hH_adj]
        aesop
      rw [hset]
      have := (card_insert_le v (G.neighborFinset x))
      rw [G.card_neighborFinset_eq_degree] at this; omega
    · by_cases hxv : x = v
      · subst hxv
        have hset : H.neighborFinset x = insert u (G.neighborFinset x) := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, mem_insert, hH_adj]
          aesop
        rw [hset]
        have := (card_insert_le u (G.neighborFinset x))
        rw [G.card_neighborFinset_eq_degree] at this; omega
      · have hset : H.neighborFinset x = G.neighborFinset x := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, hH_adj, hxu, hxv, false_and, or_false]
        rw [hset, G.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree x).trans hd
  exact hasPacking_mono hle (ih_edge H (by convert hlt) hdH)

/-! ### Section 4: Existence of a perfect / near-perfect matching via Tutte's theorem -/

private lemma oddComponents_le_card_of_cut4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : ∀ x : V, G.degree x = 4)
    (hcut3 : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cutEdges G A).card)
    (u : Set V) (hu : u.Nonempty) :
    ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ u.ncard := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts u).coe
  let A : H.ConnectedComponent → Finset V := fun C =>
    (univ.filter (fun x : ((⊤ : G.Subgraph).deleteVerts u).verts => H.connectedComponentMk x = C)).image
      Subtype.val
  have hA_ne : ∀ C : H.ConnectedComponent, (A C).Nonempty := by
    intro C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact ⟨x.1, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩⟩
  have hA_not_u : ∀ C : H.ConnectedComponent, ∀ x ∈ A C, x ∉ u := by
    intro C x hx
    obtain ⟨x', _, rfl⟩ := mem_image.mp hx
    exact ((Set.ext_iff.mp SimpleGraph.Subgraph.deleteVerts_verts x'.1).mp x'.2).2
  have hAc_ne : ∀ C : H.ConnectedComponent, (A C)ᶜ.Nonempty := by
    intro C
    obtain ⟨s, hs⟩ := hu
    exact ⟨s, mem_compl.mpr (fun h => hA_not_u C s h hs)⟩
  have hcut4 : ∀ C : H.ConnectedComponent, 4 ≤ (cutEdges G (A C)).card := by
    intro C
    have h3 := hcut3 (A C) (hA_ne C) (hAc_ne C)
    have hsum := sum_degrees_subset_eq G (A C)
    simp_rw [hreg] at hsum
    simp only [sum_const, smul_eq_mul] at hsum
    omega
  have hcut_to_u : ∀ C : H.ConnectedComponent, ∀ x ∈ A C, ∀ y ∉ A C, G.Adj x y → y ∈ u := by
    intro C x hx y hy hadj
    by_contra hyu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    have hy' : y ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := by
      rw [SimpleGraph.Subgraph.deleteVerts_verts]; exact ⟨trivial, hyu⟩
    have hadjH : H.Adj x' ⟨y, hy'⟩ := by
      change ((⊤ : G.Subgraph).deleteVerts u).Adj x'.1 y
      rw [SimpleGraph.Subgraph.deleteVerts_adj]
      exact ⟨trivial, hA_not_u C x'.1 hx, trivial, hyu, hadj⟩
    have hmk : H.connectedComponentMk ⟨y, hy'⟩ = C :=
      (SimpleGraph.ConnectedComponent.eq.mpr hadjH.symm.reachable).trans (mem_filter.mp hx').2
    exact hy (mem_image.mpr ⟨⟨y, hy'⟩, mem_filter.mpr ⟨mem_univ _, hmk⟩, rfl⟩)
  have hdisj : Set.PairwiseDisjoint (univ : Finset H.ConnectedComponent) (fun C => cutEdges G (A C)) := by
    intro C₁ _ C₂ _ hne
    change Disjoint (cutEdges G (A C₁)) (cutEdges G (A C₂))
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl, h1⟩ := exists_endpoints_of_mem_cutEdges he1
    have hy1u : y₁ ∈ u := hcut_to_u C₁ x₁ hx₁ y₁ hy₁ h1
    obtain ⟨x₂, hx₂, _, _, heq, _⟩ := exists_endpoints_of_mem_cutEdges he2
    have hx₂m : x₂ ∈ s(x₁, y₁) := heq ▸ Sym2.mem_mk_left _ _
    have hx₁_in_C2 : x₁ ∈ A C₂ := by
      rcases Sym2.mem_iff.mp hx₂m with rfl | rfl
      · exact hx₂
      · exact False.elim (hA_not_u C₂ x₂ hx₂ hy1u)
    obtain ⟨a₁, ha₁, hax₁⟩ := mem_image.mp hx₁
    obtain ⟨a₂, ha₂, hax₂⟩ := mem_image.mp hx₁_in_C2
    have haeq : a₁ = a₂ := Subtype.ext (hax₁.trans hax₂.symm)
    exact hne ((mem_filter.mp ha₁).2.symm.trans (haeq ▸ (mem_filter.mp ha₂).2))
  let U : Finset V := u.toFinset
  have hbi_sub : (univ : Finset H.ConnectedComponent).biUnion (fun C => cutEdges G (A C)) ⊆
      U.biUnion (fun s => G.edgeFinset.filter (fun e => s ∈ e)) := by
    intro e he
    obtain ⟨C, _, heC⟩ := mem_biUnion.mp he
    obtain ⟨x, hx, y, hy, rfl, hadj⟩ := exists_endpoints_of_mem_cutEdges heC
    have hyu : y ∈ U := Set.mem_toFinset.mpr (hcut_to_u C x hx y hy hadj)
    exact mem_biUnion.mpr ⟨y, hyu, mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
      Sym2.mem_mk_right _ _⟩⟩
  have h1 : 4 * Fintype.card H.ConnectedComponent ≤
      ((univ : Finset H.ConnectedComponent).biUnion (fun C => cutEdges G (A C))).card := by
    rw [card_biUnion hdisj]
    have hle := Finset.sum_le_sum (s := (univ : Finset H.ConnectedComponent))
      (f := fun _ => 4) (g := fun C => (cutEdges G (A C)).card) (fun C _ => hcut4 C)
    simpa [sum_const, smul_eq_mul, mul_comm] using hle
  have h2 : (U.biUnion (fun s => G.edgeFinset.filter (fun e => s ∈ e))).card ≤ 4 * U.card := by
    have := card_biUnion_le_card_mul U (fun s => G.edgeFinset.filter (fun e => s ∈ e)) 4
      (fun s _ => by rw [degree_eq_card_edgeFinset_filter, hreg s])
    omega
  have h3 := card_le_card hbi_sub
  have h4 : H.oddComponents.ncard ≤ Fintype.card H.ConnectedComponent := by
    rw [Set.ncard_eq_toFinset_card']
    exact (card_le_univ _).trans (by simp)
  have h5 : U.card = u.ncard := by
    rw [Set.ncard_eq_toFinset_card']
  change H.oddComponents.ncard ≤ u.ncard
  omega

private lemma oddComponents_ncard_congr {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  classical
  let eC : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map φ.toHom
      invFun := SimpleGraph.ConnectedComponent.map φ.symm.toHom
      left_inv := fun C => by
        induction C using SimpleGraph.ConnectedComponent.ind with
        | h v =>
          simp [SimpleGraph.ConnectedComponent.map_mk]
      right_inv := fun C => by
        induction C using SimpleGraph.ConnectedComponent.ind with
        | h w =>
          simp [SimpleGraph.ConnectedComponent.map_mk] }
  have hsupp : ∀ C : G.ConnectedComponent, (eC C).supp.ncard = C.supp.ncard := by
    intro C
    have himg : (eC C).supp = φ '' C.supp := by
      ext w
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        simp only [eC, Equiv.coe_fn_mk, SimpleGraph.ConnectedComponent.map_mk,
          SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
          Set.mem_image]
        constructor
        · intro hr
          refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
          have hr' := hr.map φ.symm.toHom
          simpa using hr'
        · rintro ⟨x, hx, rfl⟩
          exact hx.map φ.toHom
    rw [himg, Set.ncard_image_of_injective _ φ.injective]
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun C _ => eC C) ?_ ?_ ?_
  · intro C hC
    rw [Set.mem_toFinset] at hC ⊢
    change Odd (eC C).supp.ncard
    rw [hsupp C]; exact hC
  · intro C₁ _ C₂ _ h; exact eC.injective h
  · intro C hC
    refine ⟨eC.symm C, ?_, eC.apply_symm_apply C⟩
    rw [Set.mem_toFinset] at hC ⊢
    change Odd (eC.symm C).supp.ncard
    have := hsupp (eC.symm C)
    rw [eC.apply_symm_apply] at this
    rw [← this]; exact hC

lemma exists_good_matching {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    (hcut3 : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cutEdges G A).card)
    (v : V) :
    ∃ M : Finset (Sym2 V),
      (∀ e ∈ M, e ∈ G.edgeFinset) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y) ∧
      (∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M) := by
  classical
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · have hno_viol : ∀ u : Set V, ¬ G.IsTutteViolator u := by
      intro u hviol
      unfold SimpleGraph.IsTutteViolator at hviol
      by_cases hu : u.Nonempty
      · exact not_lt_of_ge (oddComponents_le_card_of_cut4 hreg hcut3 u hu) hviol
      · rw [Set.not_nonempty_iff_eq_empty] at hu
        subst hu
        rw [Set.ncard_empty] at hviol
        let H := ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).coe
        have hpos : 0 < H.oddComponents.ncard := hviol
        obtain ⟨C, hC⟩ := (Set.ncard_pos (s := H.oddComponents)).mp hpos
        have hconnH : H.Preconnected := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          obtain ⟨w⟩ := hconn a b
          let f : G →g H :=
            { toFun := fun x => ⟨x, by rw [SimpleGraph.Subgraph.deleteVerts_verts]; simp⟩
              map_rel' := by
                intro x y hxy
                change ((⊤ : G.Subgraph).deleteVerts ∅).Adj x y
                rw [SimpleGraph.Subgraph.deleteVerts_adj]
                exact ⟨trivial, by simp, trivial, by simp, hxy⟩ }
          exact ⟨w.map f⟩
        have hsupp : C.supp = Set.univ := by
          ext x
          simp only [Set.mem_univ, iff_true, SimpleGraph.ConnectedComponent.mem_supp_iff]
          induction C using SimpleGraph.ConnectedComponent.ind with
          | h y => exact SimpleGraph.ConnectedComponent.eq.mpr (hconnH x y)
        have hcardC : C.supp.ncard = Fintype.card V := by
          rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
          refine Fintype.card_congr
            { toFun := Subtype.val
              invFun := fun x => ⟨x, by rw [SimpleGraph.Subgraph.deleteVerts_verts]; simp⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hoddC : Odd (Fintype.card V) := hcardC ▸ hC
        exact Nat.not_even_iff_odd.mpr hoddC heven
    obtain ⟨Msub, hMperf⟩ := SimpleGraph.tutte.mpr hno_viol
    let M : Finset (Sym2 V) := G.edgeFinset.filter (fun e => e ∈ Msub.edgeSet)
    refine ⟨M, fun e he => (mem_filter.mp he).1, ?_, ?_⟩
    · intro e he f hf hef x hx y hy hxy
      subst hxy
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hx
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hy
      have hu : Msub.Adj x u := (mem_filter.mp he).2
      have hw : Msub.Adj x w := (mem_filter.mp hf).2
      exact hef (by rw [hMperf.1.eq_of_adj_left hu hw])
    · intro x _
      obtain ⟨y, hxy, _⟩ := hMperf.1 (hMperf.2 x)
      exact ⟨y, mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Msub.adj_sub hxy), hxy⟩⟩
  · let W := {x : V // x ≠ v}
    let G' : SimpleGraph W := G.induce {x : V | x ≠ v}
    have hno_viol : ∀ u' : Set W, ¬ G'.IsTutteViolator u' := by
      intro u' hviol
      unfold SimpleGraph.IsTutteViolator at hviol
      let u : Set V := insert v (Subtype.val '' u')
      have hu_ne : u.Nonempty := ⟨v, Set.mem_insert _ _⟩
      have hv_not : v ∉ Subtype.val '' u' := by rintro ⟨x, _, h⟩; exact x.2 h
      have hu_card : u.ncard = u'.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem hv_not, Set.ncard_image_of_injective _ Subtype.val_injective]
      let H₁ := ((⊤ : G'.Subgraph).deleteVerts u').coe
      let H₂ := ((⊤ : G.Subgraph).deleteVerts u).coe
      have hmem_iff : ∀ x : V, x ∈ ((⊤ : G.Subgraph).deleteVerts u).verts ↔
          ∃ hx : x ≠ v, (⟨x, hx⟩ : W) ∈ ((⊤ : G'.Subgraph).deleteVerts u').verts := by
        intro x
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, true_and, u, Set.mem_insert_iff, Set.mem_image, not_or]
        constructor
        · rintro ⟨hxv, hxu⟩
          exact ⟨hxv, fun hx' => hxu ⟨⟨x, hxv⟩, hx', rfl⟩⟩
        · rintro ⟨hxv, hxu⟩
          refine ⟨hxv, ?_⟩
          rintro ⟨y, hy, hyx⟩
          have hy_eq : y = ⟨x, hxv⟩ := Subtype.ext hyx
          exact hxu (hy_eq ▸ hy)
      let φ : H₁ ≃g H₂ :=
        { toFun := fun a => ⟨a.1.1, (hmem_iff a.1.1).mpr ⟨a.1.2, a.2⟩⟩
          invFun := fun b => ⟨⟨b.1, ((hmem_iff b.1).mp b.2).1⟩, ((hmem_iff b.1).mp b.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            intro a b
            change ((⊤ : G.Subgraph).deleteVerts u).Adj a.1.1 b.1.1 ↔
              ((⊤ : G'.Subgraph).deleteVerts u').Adj a.1 b.1
            simp only [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.verts_top,
              SimpleGraph.Subgraph.top_adj, Set.mem_univ, true_and]
            have ha := ((Set.ext_iff.mp SimpleGraph.Subgraph.deleteVerts_verts a.1).mp a.2).2
            have hb := ((Set.ext_iff.mp SimpleGraph.Subgraph.deleteVerts_verts b.1).mp b.2).2
            have ha2 := ((Set.ext_iff.mp SimpleGraph.Subgraph.deleteVerts_verts a.1.1).mp
              ((hmem_iff a.1.1).mpr ⟨a.1.2, a.2⟩)).2
            have hb2 := ((Set.ext_iff.mp SimpleGraph.Subgraph.deleteVerts_verts b.1.1).mp
              ((hmem_iff b.1.1).mpr ⟨b.1.2, b.2⟩)).2
            simp only [ha, hb, ha2, hb2, not_false_eq_true, true_and]
            rfl }
      have hcongr := oddComponents_ncard_congr φ
      have hle : H₂.oddComponents.ncard ≤ u.ncard := oddComponents_le_card_of_cut4 hreg hcut3 u hu_ne
      have hne_eq : H₂.oddComponents.ncard ≠ u.ncard := by
        intro heq
        have hpar := (SimpleGraph.odd_ncard_oddComponents H₂).mp
        have hpar' := (SimpleGraph.odd_ncard_oddComponents H₂).mpr
        have hsum : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts + u.ncard = Fintype.card V := by
          rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
          have h1 : Fintype.card ((⊤ : G.Subgraph).deleteVerts u).verts = u.toFinsetᶜ.card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun x => ⟨x.1, by
                  have hx := ((Set.ext_iff.mp SimpleGraph.Subgraph.deleteVerts_verts x.1).mp x.2).2
                  exact mem_compl.mpr (fun h => hx (Set.mem_toFinset.mp h))⟩
                invFun := fun x => ⟨x.1, by
                  rw [SimpleGraph.Subgraph.deleteVerts_verts]
                  exact ⟨trivial, fun h => (mem_compl.mp x.2) (Set.mem_toFinset.mpr h)⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1, card_compl, Nat.sub_add_cancel (card_le_univ _)]
        rw [heq] at hpar hpar'
        rcases Nat.even_or_odd u.ncard with ⟨k, hk⟩ | huo
        · have hne_odd : ¬ Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts) :=
            fun ho => (Nat.not_even_iff_odd.mpr (hpar' ho)) ⟨k, hk⟩
          rcases Nat.not_odd_iff_even.mp hne_odd with ⟨m, hm⟩
          rcases hodd with ⟨r, hr⟩
          omega
        · rcases hpar huo with ⟨m, hm⟩
          rcases huo with ⟨k, hk⟩
          rcases hodd with ⟨r, hr⟩
          omega
      change u'.ncard < H₁.oddComponents.ncard at hviol
      omega
    obtain ⟨Msub, hMperf⟩ := SimpleGraph.tutte.mpr hno_viol
    let M : Finset (Sym2 V) := G.edgeFinset.filter (fun e =>
      ∃ (x y : W), e = s(x.1, y.1) ∧ Msub.Adj x y)
    refine ⟨M, fun e he => (mem_filter.mp he).1, ?_, ?_⟩
    · intro e he f hf hef x hx y hy hxy
      subst hxy
      obtain ⟨x₁, y₁, heq1, hadj1⟩ := (mem_filter.mp he).2
      obtain ⟨x₂, y₂, heq2, hadj2⟩ := (mem_filter.mp hf).2
      have hx1 : x = x₁.1 ∨ x = y₁.1 := by simpa [heq1, Sym2.mem_iff] using hx
      have hx2 : x = x₂.1 ∨ x = y₂.1 := by simpa [heq2, Sym2.mem_iff] using hy
      have hbad : ∀ (a b c d : W), Msub.Adj a b → Msub.Adj c d → a.1 = c.1 →
          s(a.1, b.1) = s(c.1, d.1) := by
        intro a b c d hab hcd hac
        have h1 : a = c := Subtype.ext hac
        subst h1
        rw [hMperf.1.eq_of_adj_left hab hcd]
      rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2
      · exact hef (heq1.trans ((hbad x₁ y₁ x₂ y₂ hadj1 hadj2 h2).trans heq2.symm))
      · exact hef (heq1.trans ((hbad x₁ y₁ y₂ x₂ hadj1 hadj2.symm h2).trans
          (Sym2.eq_swap.trans heq2.symm)))
      · exact hef (heq1.trans (Sym2.eq_swap.trans
          ((hbad y₁ x₁ x₂ y₂ hadj1.symm hadj2 h2).trans heq2.symm)))
      · exact hef (heq1.trans (Sym2.eq_swap.trans
          ((hbad y₁ x₁ y₂ x₂ hadj1.symm hadj2.symm h2).trans
          (Sym2.eq_swap.trans heq2.symm))))
    · intro x hxv
      obtain ⟨y, hxy, _⟩ := hMperf.1 (hMperf.2 ⟨x, hxv⟩)
      exact ⟨y.1, mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Msub.adj_sub hxy),
        ⟨⟨x, hxv⟩, y, rfl, hxy⟩⟩⟩

/-! ### Section 5: Star coloring helpers and forbidden subgraphs (`C₃`, `K₂,₃`, `C₄`) -/

private lemma extract_two {α : Type} [DecidableEq α] {S : Finset α} (h : 2 ≤ S.card) :
    ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 : 0 < (S.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := card_pos.mp h1
  obtain ⟨hba, hbS⟩ := mem_erase.mp hb
  exact ⟨a, b, Ne.symm hba, ha, hbS⟩

private lemma extract_four {α : Type} [DecidableEq α] {S : Finset α} (h : S.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have h3 : (S.erase a).card = 3 := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.erase a).card)
  have h2 : ((S.erase a).erase b).card = 2 := by rw [card_erase_of_mem hb]; omega
  obtain ⟨c, d, hcd, hcd_eq⟩ := card_eq_two.mp h2
  obtain ⟨hba, hbS⟩ := mem_erase.mp hb
  have hc2 : c ∈ (S.erase a).erase b := by rw [hcd_eq]; simp
  have hd2 : d ∈ (S.erase a).erase b := by rw [hcd_eq]; simp
  obtain ⟨hcb, hcaS⟩ := mem_erase.mp hc2
  obtain ⟨hca, _⟩ := mem_erase.mp hcaS
  obtain ⟨hdb, hdaS⟩ := mem_erase.mp hd2
  obtain ⟨hda, _⟩ := mem_erase.mp hdaS
  refine ⟨a, b, c, d, Ne.symm hba, Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb, hcd, ?_⟩
  rw [← insert_erase ha, ← insert_erase hb, hcd_eq]

private lemma extract_two_rest {α : Type} [DecidableEq α] {S : Finset α} (h : S.card = 4)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ c d, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have h2 : ((S.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hb', card_erase_of_mem ha]; omega
  obtain ⟨c, d, hcd, hcd_eq⟩ := card_eq_two.mp h2
  have hc2 : c ∈ (S.erase a).erase b := by rw [hcd_eq]; simp
  have hd2 : d ∈ (S.erase a).erase b := by rw [hcd_eq]; simp
  obtain ⟨hcb, hcaS⟩ := mem_erase.mp hc2
  obtain ⟨hca, _⟩ := mem_erase.mp hcaS
  obtain ⟨hdb, hdaS⟩ := mem_erase.mp hd2
  obtain ⟨hda, _⟩ := mem_erase.mp hdaS
  refine ⟨c, d, Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb, hcd, ?_⟩
  rw [← insert_erase ha, ← insert_erase hb', hcd_eq]

private lemma extract_one_rest {α : Type} [DecidableEq α] {S : Finset α} (h : S.card = 4)
    {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hc' : c ∈ (S.erase a).erase b :=
    mem_erase.mpr ⟨Ne.symm hbc, mem_erase.mpr ⟨Ne.symm hac, hc⟩⟩
  have h1 : (((S.erase a).erase b).erase c).card = 1 := by
    rw [card_erase_of_mem hc', card_erase_of_mem hb', card_erase_of_mem ha]; omega
  obtain ⟨d, hd_eq⟩ := card_eq_one.mp h1
  have hd3 : d ∈ ((S.erase a).erase b).erase c := by rw [hd_eq]; simp
  obtain ⟨hdc, h2⟩ := mem_erase.mp hd3
  obtain ⟨hdb, h3⟩ := mem_erase.mp h2
  obtain ⟨hda, _⟩ := mem_erase.mp h3
  refine ⟨d, Ne.symm hda, Ne.symm hdb, Ne.symm hdc, ?_⟩
  rw [← insert_erase ha, ← insert_erase hb', ← insert_erase hc', hd_eq]

private lemma maxDegree_le_four_of_reg {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : ∀ x : V, G.degree x = 4) : G.maxDegree ≤ 4 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (fun x => le_of_eq (hreg x))

private lemma T0_deg_le_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : ∀ x : V, G.degree x = 4)
    {v : V} {M : Finset (Sym2 V)}
    (hMG : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hMcov : ∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M) (z : V) :
    (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun e => z ∈ e)).card ≤ 3 := by
  by_cases hzv : z = v
  · subst hzv
    have hempty : (((G.edgeFinset.filter (fun e => z ∉ e)) \ M).filter (fun e => z ∈ e)) = ∅ := by
      ext e; simp only [mem_filter, mem_sdiff, notMem_empty, iff_false]; rintro ⟨⟨⟨_, h1⟩, _⟩, h2⟩; exact h1 h2
    rw [hempty, card_empty]; omega
  · obtain ⟨y, hyM⟩ := hMcov z hzv
    have hsub : ((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun e => z ∈ e) ⊆
        (G.edgeFinset.filter (fun e => z ∈ e)).erase s(z, y) := by
      intro e he
      obtain ⟨heT, hze⟩ := mem_filter.mp he
      obtain ⟨hef, henM⟩ := mem_sdiff.mp heT
      exact mem_erase.mpr ⟨fun h => henM (h ▸ hyM), mem_filter.mpr ⟨(mem_filter.mp hef).1, hze⟩⟩
    have hmem : s(z, y) ∈ G.edgeFinset.filter (fun e => z ∈ e) :=
      mem_filter.mpr ⟨hMG _ hyM, Sym2.mem_mk_left _ _⟩
    have hle := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem hmem))
    rw [degree_eq_card_edgeFinset_filter, hreg z] at hle; omega

private lemma T0_deg_le_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : ∀ x : V, G.degree x = 4)
    {v : V} {M : Finset (Sym2 V)}
    (hMG : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hMcov : ∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M)
    {x : V} (hvx : G.Adj v x) (hnotM : s(v, x) ∉ M) :
    (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun e => x ∈ e)).card ≤ 2 := by
  obtain ⟨y, hyM⟩ := hMcov x hvx.ne.symm
  have hne : s(x, y) ≠ s(v, x) := fun h => hnotM (h ▸ hyM)
  have hsub : ((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun e => x ∈ e) ⊆
      ((G.edgeFinset.filter (fun e => x ∈ e)).erase s(v, x)).erase s(x, y) := by
    intro e he
    obtain ⟨heT, hxe⟩ := mem_filter.mp he
    obtain ⟨hef, henM⟩ := mem_sdiff.mp heT
    obtain ⟨heG, hve⟩ := mem_filter.mp hef
    exact mem_erase.mpr ⟨fun h => henM (h ▸ hyM),
      mem_erase.mpr ⟨fun h => hve (h ▸ Sym2.mem_mk_left _ _), mem_filter.mpr ⟨heG, hxe⟩⟩⟩
  have hm1 : s(v, x) ∈ G.edgeFinset.filter (fun e => x ∈ e) :=
    mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvx, Sym2.mem_mk_right _ _⟩
  have hm2 : s(x, y) ∈ (G.edgeFinset.filter (fun e => x ∈ e)).erase s(v, x) :=
    mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hMG _ hyM, Sym2.mem_mk_left _ _⟩⟩
  have hle := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem hm2))
  rw [card_erase_of_mem hm1, degree_eq_card_edgeFinset_filter, hreg x] at hle; omega

private lemma T0_bad_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : ∀ x : V, G.degree x = 4)
    {v : V} {M : Finset (Sym2 V)}
    (hMG : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    (hMcov : ∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M)
    {x : V} (hvx : G.Adj v x) (hnotMx : s(v, x) ∉ M)
    (E_in : Finset (Sym2 V))
    (hEin : ∀ e ∈ E_in, e ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M ∧
      ∀ z ∈ e, z ∈ (G.neighborFinset v).erase x ∪ (G.neighborFinset x).erase v) :
    (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).card +
      E_in.card ≤
      (if ∀ y, s(v, y) ∉ M then 6 else 7) +
      (if ∃ y, y ≠ x ∧ G.Adj v y ∧ G.Adj x y then 6 else 9) := by
  classical
  let T₀ := (G.edgeFinset.filter (fun e => v ∉ e)) \ M
  let S₁ := (G.neighborFinset v).erase x
  let S₂ := (G.neighborFinset x).erase v \ S₁
  let S := S₁ ∪ S₂
  have hS_eq : S = (G.neighborFinset v).erase x ∪ (G.neighborFinset x).erase v := by
    ext z; simp only [S, S₁, S₂, mem_union, mem_sdiff]; tauto
  have hT0G : ∀ e ∈ T₀, e ∈ G.edgeSet := fun e he =>
    SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (mem_sdiff.mp he).1).1
  have hsub1 : T₀.filter (fun f => ¬ apart G s(v, x) f) ⊆
      T₀.filter (fun f => ∃ z ∈ S, z ∈ f) := by
    intro f hf
    obtain ⟨hfT, hbad⟩ := mem_filter.mp hf
    have hvf : v ∉ f := (mem_filter.mp (mem_sdiff.mp hfT).1).2
    have hne : f ≠ s(v, x) := fun h => hvf (h ▸ Sym2.mem_mk_left _ _)
    obtain ⟨z, hz, hzf⟩ := cover_not_apart (hT0G f hfT) hne hbad
    exact mem_filter.mpr ⟨hfT, ⟨z, hS_eq.symm ▸ hz, hzf⟩⟩
  have hsub2 : E_in ⊆ T₀.filter (fun f => ∀ z ∈ f, z ∈ S) := by
    intro e he
    obtain ⟨heT, heS⟩ := hEin e he
    exact mem_filter.mpr ⟨heT, fun z hz => hS_eq.symm ▸ heS z hz⟩
  have hdc := card_inc_le T₀ hT0G S
  have hsum_split : ∑ z ∈ S, (T₀.filter (fun e => z ∈ e)).card =
      ∑ z ∈ S₁, (T₀.filter (fun e => z ∈ e)).card +
      ∑ z ∈ S₂, (T₀.filter (fun e => z ∈ e)).card :=
    sum_union disjoint_sdiff
  have hS1_card : S₁.card = 3 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset v x).mpr hvx), G.card_neighborFinset_eq_degree, hreg v]
  have hsum1 : ∑ z ∈ S₁, (T₀.filter (fun e => z ∈ e)).card ≤
      if ∀ y, s(v, y) ∉ M then 6 else 7 := by
    split_ifs with hall
    · have hle := Finset.sum_le_sum (s := S₁)
        (f := fun z => (T₀.filter (fun e => z ∈ e)).card) (g := fun _ => 2) (fun z hz => by
          have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (mem_of_mem_erase hz)
          exact T0_deg_le_two hreg hMG hMcov hvz (hall z))
      simp only [sum_const, hS1_card, smul_eq_mul] at hle; omega
    · push Not at hall
      obtain ⟨u, huM⟩ := hall
      have hvu : G.Adj v u := SimpleGraph.mem_edgeFinset.mp (hMG _ huM)
      have hux : u ≠ x := fun h => hnotMx (h ▸ huM)
      have huS1 : u ∈ S₁ := mem_erase.mpr ⟨hux, (G.mem_neighborFinset v u).mpr hvu⟩
      rw [← add_sum_erase _ _ huS1]
      have hdu : (T₀.filter (fun e => u ∈ e)).card ≤ 3 := T0_deg_le_three hreg hMG hMcov u
      have hrest : ∑ z ∈ S₁.erase u, (T₀.filter (fun e => z ∈ e)).card ≤ 4 := by
        have hle := Finset.sum_le_sum (s := S₁.erase u)
          (f := fun z => (T₀.filter (fun e => z ∈ e)).card) (g := fun _ => 2) (fun z hz => by
            obtain ⟨hzu, hzS1⟩ := mem_erase.mp hz
            have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (mem_of_mem_erase hzS1)
            have hnotz : s(v, z) ∉ M := by
              intro hzM
              have hne : s(v, z) ≠ s(v, u) := by
                intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
                · exact hzu rfl
                · exact hvu.ne h1
              exact (hMm _ hzM _ huM hne v (Sym2.mem_mk_left _ _) v (Sym2.mem_mk_left _ _)) rfl
            exact T0_deg_le_two hreg hMG hMcov hvz hnotz)
        have hcr : (S₁.erase u).card = 2 := by rw [card_erase_of_mem huS1, hS1_card]
        simp only [sum_const, hcr, smul_eq_mul] at hle; omega
      change (T₀.filter (fun e => u ∈ e)).card +
        ∑ z ∈ S₁.erase u, (T₀.filter (fun e => z ∈ e)).card ≤ 7
      omega
  have hsum2 : ∑ z ∈ S₂, (T₀.filter (fun e => z ∈ e)).card ≤
      if ∃ y, y ≠ x ∧ G.Adj v y ∧ G.Adj x y then 6 else 9 := by
    have hle := Finset.sum_le_sum (s := S₂)
      (f := fun z => (T₀.filter (fun e => z ∈ e)).card) (g := fun _ => 3)
      (fun z _ => T0_deg_le_three hreg hMG hMcov z)
    simp only [sum_const, smul_eq_mul] at hle
    have hNx : ((G.neighborFinset x).erase v).card = 3 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset x v).mpr hvx.symm),
        G.card_neighborFinset_eq_degree, hreg x]
    split_ifs with htri
    · obtain ⟨y, hyx, hvy, hxy⟩ := htri
      have hyS1 : y ∈ S₁ := mem_erase.mpr ⟨hyx, (G.mem_neighborFinset v y).mpr hvy⟩
      have hyNx : y ∈ (G.neighborFinset x).erase v :=
        mem_erase.mpr ⟨hvy.ne.symm, (G.mem_neighborFinset x y).mpr hxy⟩
      have hsubS2 : S₂ ⊆ ((G.neighborFinset x).erase v).erase y := by
        intro z hz; obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨fun h => hz2 (h ▸ hyS1), hz1⟩
      have hcS2 : S₂.card ≤ 2 := by
        have := (card_le_card hsubS2).trans (le_of_eq (card_erase_of_mem hyNx))
        omega
      omega
    · have hcS2 : S₂.card ≤ 3 := (card_le_card sdiff_subset).trans (le_of_eq hNx)
      omega
  have hc1 := card_le_card hsub1
  have hc2 := card_le_card hsub2
  change (T₀.filter (fun f => ¬ apart G s(v, x) f)).card + E_in.card ≤ _
  omega

private lemma color_T0_with_F {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    {v : V} {M : Finset (Sym2 V)}
    (hMG : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hMcov : ∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M)
    (F : Finset (Sym2 V))
    (hFT : F ⊆ (G.edgeFinset.filter (fun e => v ∉ e)) \ M)
    (hFap : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → apart G e f)
    (hFnb : ∀ e ∈ F, ∃ y ∈ G.neighborFinset v, y ∈ e) :
    ∃ c : Sym2 V → Fin 17,
      (∀ e ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M,
       ∀ f ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M,
       e ≠ f → c e = c f → apart G e f) ∧
      (∀ x : V, G.Adj v x →
        (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f) |>.image c).card ≤
          (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).card) ∧
      (F.Nonempty → ∀ x : V, G.Adj v x →
        ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).image c).card +
          F.card ≤
        (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).card + 1) := by
  let T₀ := (G.edgeFinset.filter (fun e => v ∉ e)) \ M
  let T := T₀ \ F
  have hTG : ∀ e ∈ T, e ∈ G.edgeSet := fun e he =>
    SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp he).1).1).1
  have hTv : ∀ e ∈ T, v ∉ e := fun e he =>
    (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp he).1).1).2
  have hT3 : ∀ z : V, (T.filter (fun e => z ∈ e)).card ≤ 3 := fun z =>
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (T0_deg_le_three hreg hMG hMcov z)
  obtain ⟨cT, hcT⟩ := interior hconn (maxDegree_le_four_of_reg hreg) v T hTG hTv hT3
  let c : Sym2 V → Fin 17 := fun e => if e ∈ F then 0 else (cT e).succ
  refine ⟨c, ?_, fun x _ => card_image_le, ?_⟩
  · intro e he f hf hef hcol
    by_cases ef : e ∈ F <;> by_cases ff : f ∈ F
    · exact hFap e ef f ff hef
    · simp only [c, if_pos ef, if_neg ff] at hcol
      exact False.elim (Fin.succ_ne_zero _ hcol.symm)
    · simp only [c, if_neg ef, if_pos ff] at hcol
      exact False.elim (Fin.succ_ne_zero _ hcol)
    · simp only [c, if_neg ef, if_neg ff] at hcol
      exact hcT e (mem_sdiff.mpr ⟨he, ef⟩) f (mem_sdiff.mpr ⟨hf, ff⟩) hef (Fin.succ_injective _ hcol)
  · intro _ x hvx
    let B := T₀.filter (fun f => ¬ apart G s(v, x) f)
    have hFB : F ⊆ B := by
      intro e heF
      refine mem_filter.mpr ⟨hFT heF, fun hap => ?_⟩
      obtain ⟨y, hyN, hye⟩ := hFnb e heF
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hyN
      exact (hap v (Sym2.mem_mk_left _ _) y hye).2 hvy
    have hsub : B.image c ⊆ insert 0 ((B \ F).image c) := by
      intro k hk
      obtain ⟨e, heB, rfl⟩ := mem_image.mp hk
      by_cases heF : e ∈ F
      · simp only [c, if_pos heF]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image.mpr ⟨e, mem_sdiff.mpr ⟨heB, heF⟩, rfl⟩)
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    have h2 : ((B \ F).image c).card ≤ (B \ F).card := card_image_le
    have h3 : (B \ F).card + F.card = B.card := card_sdiff_add_card_eq_card hFB
    change (B.image c).card + F.card ≤ B.card + 1
    omega

private lemma finish_star_four {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {M : Finset (Sym2 V)}
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    (_hnoM : ∀ y, s(v, y) ∉ M)
    {x₁ x₂ x₃ x₄ : V} (hN : G.neighborFinset v = {x₁, x₂, x₃, x₄})
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    {c : Sym2 V → Fin 17}
    (hc : ∀ a ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M,
          ∀ b ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M, a ≠ b → c a = c b → apart G a b)
    (hb1 : ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x₁) f)).image c).card ≤ 16)
    (hb2 : ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x₂) f)).image c).card ≤ 15)
    (hb3 : ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x₃) f)).image c).card ≤ 14)
    (hb4 : ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x₄) f)).image c).card ≤ 13) :
    HasPacking G 1 17 := by
  let T₀ := (G.edgeFinset.filter (fun e => v ∉ e)) \ M
  have hne : ∀ a b, a ≠ b → s(v, a) ≠ s(v, b) := fun a b hab h => hab (Sym2.congr_right.mp h)
  have hnot : ∀ a, s(v, a) ∉ T₀ := fun a h => (mem_filter.mp (mem_sdiff.mp h).1).2 (Sym2.mem_mk_left _ _)
  obtain ⟨c', hc'⟩ := extend_four T₀ c hc s(v, x₁) s(v, x₂) s(v, x₃) s(v, x₄)
    (hne _ _ h12) (hne _ _ h13) (hne _ _ h14) (hne _ _ h23) (hne _ _ h24) (hne _ _ h34)
    (hnot x₁) (hnot x₂) (hnot x₃) (hnot x₄) hb1 hb2 hb3 hb4
  refine packing_of_M_and_two M (insert s(v, x₄) (insert s(v, x₃) (insert s(v, x₂) (insert s(v, x₁) T₀))))
    ?_ hMm c' hc'
  intro e he
  by_cases hem : e ∈ M
  · exact Or.inl hem
  · right
    by_cases hve : v ∈ e
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
      have hyN : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr (SimpleGraph.mem_edgeFinset.mp he)
      rw [hN] at hyN
      simp only [mem_insert, mem_singleton] at hyN ⊢
      rcases hyN with rfl | rfl | rfl | rfl <;> tauto
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_sdiff.mpr ⟨mem_filter.mpr ⟨he, hve⟩, hem⟩))))

private lemma finish_star_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {M : Finset (Sym2 V)}
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    {m x₁ x₂ x₃ : V} (hmM : s(v, m) ∈ M) (hN : G.neighborFinset v = {m, x₁, x₂, x₃})
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {c : Sym2 V → Fin 17}
    (hc : ∀ a ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M,
          ∀ b ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M, a ≠ b → c a = c b → apart G a b)
    (hb1 : ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x₁) f)).image c).card ≤ 16)
    (hb2 : ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x₂) f)).image c).card ≤ 15)
    (hb3 : ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x₃) f)).image c).card ≤ 14) :
    HasPacking G 1 17 := by
  let T₀ := (G.edgeFinset.filter (fun e => v ∉ e)) \ M
  have hne : ∀ a b, a ≠ b → s(v, a) ≠ s(v, b) := fun a b hab h => hab (Sym2.congr_right.mp h)
  have hnot : ∀ a, s(v, a) ∉ T₀ := fun a h => (mem_filter.mp (mem_sdiff.mp h).1).2 (Sym2.mem_mk_left _ _)
  obtain ⟨c', hc'⟩ := extend_three T₀ c hc s(v, x₁) s(v, x₂) s(v, x₃)
    (hne _ _ h12) (hne _ _ h13) (hne _ _ h23) (hnot x₁) (hnot x₂) (hnot x₃) hb1 hb2 hb3
  refine packing_of_M_and_two M (insert s(v, x₃) (insert s(v, x₂) (insert s(v, x₁) T₀)))
    ?_ hMm c' hc'
  intro e he
  by_cases hem : e ∈ M
  · exact Or.inl hem
  · right
    by_cases hve : v ∈ e
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
      have hyN : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr (SimpleGraph.mem_edgeFinset.mp he)
      rw [hN] at hyN
      simp only [mem_insert, mem_singleton] at hyN ⊢
      rcases hyN with rfl | rfl | rfl | rfl
      · exact False.elim (hem hmM)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_sdiff.mpr ⟨mem_filter.mpr ⟨he, hve⟩, hem⟩)))

private lemma matching_not_other {V : Type} [DecidableEq V] {M : Finset (Sym2 V)}
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    {u a b : V} (hab : a ≠ b) (haM : s(u, a) ∈ M) : s(u, b) ∉ M := by
  intro hbM
  have hne : s(u, a) ≠ s(u, b) := fun h => hab (Sym2.congr_right.mp h)
  exact hMm _ haM _ hbM hne u (Sym2.mem_mk_left _ _) u (Sym2.mem_mk_left _ _) rfl

/-- Lemma `3-cycle`: if `G` contains a triangle, then `G` has a good coloring. -/
lemma hasPacking_of_triangle {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    (hcut3 : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cutEdges G A).card)
    (v a b : V) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b) : HasPacking G 1 17 := by
  obtain ⟨M, hMG, hMm, hMcov⟩ := exists_good_matching hconn hreg hcut3 v
  have hNv : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hN⟩ := extract_two_rest hNv
    ((G.mem_neighborFinset v a).mpr hva) ((G.mem_neighborFinset v b).mpr hvb) hab.ne
  have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp (by rw [hN]; simp)
  have hvd : G.Adj v d := (G.mem_neighborFinset v d).mp (by rw [hN]; simp)
  obtain ⟨col, hcol, hle_bad, _⟩ := color_T0_with_F hconn hreg hMG hMcov ∅
    (empty_subset _) (fun _ h => False.elim (notMem_empty _ h))
    (fun _ h => False.elim (notMem_empty _ h))
  let T₀ := (G.edgeFinset.filter (fun e => v ∉ e)) \ M
  by_cases hvM : ∀ y, s(v, y) ∉ M
  · have hb_va := T0_bad_bound hreg hMG hMm hMcov hva (hvM a) ∅ (fun _ h => False.elim (notMem_empty _ h))
    have hb_vb := T0_bad_bound hreg hMG hMm hMcov hvb (hvM b) ∅ (fun _ h => False.elim (notMem_empty _ h))
    have hb_vc := T0_bad_bound hreg hMG hMm hMcov hvc (hvM c) ∅ (fun _ h => False.elim (notMem_empty _ h))
    have hb_vd := T0_bad_bound hreg hMG hMm hMcov hvd (hvM d) ∅ (fun _ h => False.elim (notMem_empty _ h))
    have ht_a : ∃ y, y ≠ a ∧ G.Adj v y ∧ G.Adj a y := ⟨b, hab.ne.symm, hvb, hab⟩
    have ht_b : ∃ y, y ≠ b ∧ G.Adj v y ∧ G.Adj b y := ⟨a, hab.ne, hva, hab.symm⟩
    rw [if_pos hvM, if_pos ht_a, card_empty, add_zero] at hb_va
    rw [if_pos hvM, if_pos ht_b, card_empty, add_zero] at hb_vb
    rw [if_pos hvM, card_empty, add_zero] at hb_vc hb_vd
    have hN' : G.neighborFinset v = {c, d, a, b} := by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    refine finish_star_four hMm hvM hN' hcd hac.symm hbc.symm had.symm hbd.symm hab.ne hcol
      ((hle_bad c hvc).trans (by split_ifs at hb_vc <;> omega))
      ((hle_bad d hvd).trans (by split_ifs at hb_vd <;> omega))
      ((hle_bad a hva).trans (by omega))
      ((hle_bad b hvb).trans (by omega))
  · push Not at hvM
    obtain ⟨u, huM⟩ := hvM
    have hvu : G.Adj v u := SimpleGraph.mem_edgeFinset.mp (hMG _ huM)
    have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
    rw [hN] at huN
    have hvnotall : ¬ ∀ y, s(v, y) ∉ M := fun h => h u huM
    have do_matched_tri : ∀ (m p q r : V), G.Adj v m → G.Adj v p → G.Adj v q → G.Adj v r →
        G.Adj m p → s(v, m) ∈ M → G.neighborFinset v = {m, p, q, r} →
        m ≠ p → m ≠ q → m ≠ r → p ≠ q → p ≠ r → q ≠ r → HasPacking G 1 17 := by
      intro m p q r hvm hvp hvq hvr hmp hmM hNm _ hmq hmr hpq hpr hqr
      have hnotp := matching_not_other hMm hmp.ne hmM
      have hnotq := matching_not_other hMm hmq hmM
      have hnotr := matching_not_other hMm hmr hmM
      have hmp_notM : s(m, p) ∉ M := by
        have hm' : s(m, v) ∈ M := Sym2.eq_swap ▸ hmM
        exact matching_not_other hMm hvp.ne hm'
      have hmpT : s(m, p) ∈ T₀ := mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hmp, by simp [hvm.ne, hvp.ne]⟩, hmp_notM⟩
      have hb_p := T0_bad_bound hreg hMG hMm hMcov hvp hnotp ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq hnotq {s(m, p)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hmpT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzm | hzp
        · rw [hzm]; exact mem_union_left _ (mem_erase.mpr ⟨hmq, (G.mem_neighborFinset v m).mpr hvm⟩)
        · rw [hzp]; exact mem_union_left _ (mem_erase.mpr ⟨hpq, (G.mem_neighborFinset v p).mpr hvp⟩))
      have hb_r := T0_bad_bound hreg hMG hMm hMcov hvr hnotr {s(m, p)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hmpT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzm | hzp
        · rw [hzm]; exact mem_union_left _ (mem_erase.mpr ⟨hmr, (G.mem_neighborFinset v m).mpr hvm⟩)
        · rw [hzp]; exact mem_union_left _ (mem_erase.mpr ⟨hpr, (G.mem_neighborFinset v p).mpr hvp⟩))
      have ht_p : ∃ y, y ≠ p ∧ G.Adj v y ∧ G.Adj p y := ⟨m, hmp.ne, hvm, hmp.symm⟩
      rw [if_neg hvnotall, if_pos ht_p, card_empty, add_zero] at hb_p
      rw [if_neg hvnotall, card_singleton] at hb_q hb_r
      have hNm' : G.neighborFinset v = {m, q, r, p} := by rw [hNm]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      refine finish_star_three hMm hmM hNm' hqr hpq.symm hpr.symm hcol
        ((hle_bad q hvq).trans (by split_ifs at hb_q <;> omega))
        ((hle_bad r hvr).trans (by split_ifs at hb_r <;> omega))
        ((hle_bad p hvp).trans (by omega))
    have do_matched_other : ∀ (m r p q : V), G.Adj v m → G.Adj v r → G.Adj v p → G.Adj v q →
        G.Adj p q → s(v, m) ∈ M → G.neighborFinset v = {m, r, p, q} →
        m ≠ r → m ≠ p → m ≠ q → r ≠ p → r ≠ q → p ≠ q → HasPacking G 1 17 := by
      intro m r p q hvm hvr hvp hvq hpq hmM hNm hmr hmp hmq hrp hrq hpq_ne
      have hnotr := matching_not_other hMm hmr hmM
      have hnotp := matching_not_other hMm hmp hmM
      have hnotq := matching_not_other hMm hmq hmM
      have hb_r := T0_bad_bound hreg hMG hMm hMcov hvr hnotr ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_p := T0_bad_bound hreg hMG hMm hMcov hvp hnotp ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq hnotq ∅ (fun _ h => False.elim (notMem_empty _ h))
      have ht_p : ∃ y, y ≠ p ∧ G.Adj v y ∧ G.Adj p y := ⟨q, hpq_ne.symm, hvq, hpq⟩
      have ht_q : ∃ y, y ≠ q ∧ G.Adj v y ∧ G.Adj q y := ⟨p, hpq_ne, hvp, hpq.symm⟩
      rw [if_neg hvnotall, card_empty, add_zero] at hb_r
      rw [if_neg hvnotall, if_pos ht_p, card_empty, add_zero] at hb_p
      rw [if_neg hvnotall, if_pos ht_q, card_empty, add_zero] at hb_q
      refine finish_star_three hMm hmM hNm hrp hrq hpq_ne hcol
        ((hle_bad r hvr).trans (by split_ifs at hb_r <;> omega))
        ((hle_bad p hvp).trans (by omega))
        ((hle_bad q hvq).trans (by omega))
    simp only [mem_insert, mem_singleton] at huN
    rcases huN with hu | hu | hu | hu
    · exact do_matched_tri a b c d hva hvb hvc hvd hab (hu ▸ huM) hN hab.ne hac had hbc hbd hcd
    · exact do_matched_tri b a c d hvb hva hvc hvd hab.symm (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
        hab.ne.symm hbc hbd hac had hcd
    · exact do_matched_other c d a b hvc hvd hva hvb hab (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
        hcd hac.symm hbc.symm had.symm hbd.symm hab.ne
    · exact do_matched_other d c a b hvd hvc hva hvb hab (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
        hcd.symm had.symm hbd.symm hac.symm hbc.symm hab.ne

/-- Lemma `K2,3`: if `G` is triangle-free and contains a `K_{2,3}`, then `G` has a good coloring. -/
lemma hasPacking_of_K23 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    (hcut3 : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cutEdges G A).card)
    (v w a b c : V) (hvw : v ≠ w) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwc : G.Adj w c) : HasPacking G 1 17 := by
  obtain ⟨M, hMG, hMm, hMcov⟩ := exists_good_matching hconn hreg hcut3 v
  have hNv : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨d, had, hbd, hcd, hN⟩ := extract_one_rest hNv
    ((G.mem_neighborFinset v a).mpr hva) ((G.mem_neighborFinset v b).mpr hvb)
    ((G.mem_neighborFinset v c).mpr hvc) hab hac hbc
  have hvd : G.Adj v d := (G.mem_neighborFinset v d).mp (by rw [hN]; simp)
  obtain ⟨col, hcol, hle_bad, _⟩ := color_T0_with_F hconn hreg hMG hMcov ∅
    (empty_subset _) (fun _ h => False.elim (notMem_empty _ h))
    (fun _ h => False.elim (notMem_empty _ h))
  let T₀ := (G.edgeFinset.filter (fun e => v ∉ e)) \ M
  have memT0_w : ∀ x, G.Adj v x → G.Adj w x → s(w, x) ∉ M → s(w, x) ∈ T₀ := fun x hvx hwx hnM =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hwx,
      by simp [hvw, hvx.ne]⟩, hnM⟩
  have hwb_ne_wc : ∀ p q : V, p ≠ q → s(w, p) ≠ s(w, q) := fun p q hpq h => hpq (Sym2.congr_right.mp h)
  by_cases hvM : ∀ y, s(v, y) ∉ M
  · -- At least two of {wa, wb, wc} are not in M; WLOG wb, wc ∉ M
    have do_odd : ∀ (p q r : V), p ≠ q → p ≠ r → q ≠ r → p ≠ d → q ≠ d → r ≠ d →
        G.Adj v p → G.Adj v q → G.Adj v r → G.Adj w p → G.Adj w q → G.Adj w r →
        s(w, q) ∉ M → s(w, r) ∉ M → G.neighborFinset v = {d, r, q, p} → HasPacking G 1 17 := by
      intro p q r hpq hpr hqr hpd hqd hrd hvp hvq hvr hwp hwq hwr hnq hnr hN'
      have hqT := memT0_w q hvq hwq hnq
      have hrT := memT0_w r hvr hwr hnr
      have hb_d := T0_bad_bound hreg hMG hMm hMcov hvd (hvM d) ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_r := T0_bad_bound hreg hMG hMm hMcov hvr (hvM r) {s(w, q)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hqT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzw | hzq
        · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset r w).mpr hwr.symm⟩)
        · rw [hzq]; exact mem_union_left _ (mem_erase.mpr ⟨hqr, (G.mem_neighborFinset v q).mpr hvq⟩))
      have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq (hvM q) {s(w, r)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hrT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzw | hzr
        · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset q w).mpr hwq.symm⟩)
        · rw [hzr]; exact mem_union_left _ (mem_erase.mpr ⟨hqr.symm, (G.mem_neighborFinset v r).mpr hvr⟩))
      have hb_p := T0_bad_bound hreg hMG hMm hMcov hvp (hvM p) {s(w, q), s(w, r)} (by
        intro e he; rcases mem_insert.mp he with rfl | h2
        · refine ⟨hqT, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with hzw | hzq
          · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset p w).mpr hwp.symm⟩)
          · rw [hzq]; exact mem_union_left _ (mem_erase.mpr ⟨hpq.symm, (G.mem_neighborFinset v q).mpr hvq⟩)
        · rw [mem_singleton.mp h2]; refine ⟨hrT, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with hzw | hzr
          · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset p w).mpr hwp.symm⟩)
          · rw [hzr]; exact mem_union_left _ (mem_erase.mpr ⟨hpr.symm, (G.mem_neighborFinset v r).mpr hvr⟩))
      have hpair : ({s(w, q), s(w, r)} : Finset (Sym2 V)).card = 2 := card_pair (hwb_ne_wc q r hqr)
      rw [if_pos hvM, card_empty, add_zero] at hb_d
      rw [if_pos hvM, card_singleton] at hb_r hb_q
      rw [if_pos hvM, hpair] at hb_p
      refine finish_star_four hMm hvM hN' hrd.symm hqd.symm hpd.symm hqr.symm hpr.symm hpq.symm hcol
        ((hle_bad d hvd).trans (by split_ifs at hb_d <;> omega))
        ((hle_bad r hvr).trans (by split_ifs at hb_r <;> omega))
        ((hle_bad q hvq).trans (by split_ifs at hb_q <;> omega))
        ((hle_bad p hvp).trans (by split_ifs at hb_p <;> omega))
    by_cases h1 : s(w, a) ∈ M
    · exact do_odd a b c hab hac hbc had hbd hcd hva hvb hvc hwa hwb hwc
        (matching_not_other hMm hab h1) (matching_not_other hMm hac h1) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · by_cases h2 : s(w, b) ∈ M
      · exact do_odd b a c hab.symm hbc hac hbd had hcd hvb hva hvc hwb hwa hwc
          (matching_not_other hMm hab.symm h2) (matching_not_other hMm hbc h2) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · exact do_odd c a b hac.symm hbc.symm hab hcd had hbd hvc hva hvb hwc hwa hwb
          h1 h2 (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
  · push Not at hvM
    obtain ⟨u, huM⟩ := hvM
    have hvu : G.Adj v u := SimpleGraph.mem_edgeFinset.mp (hMG _ huM)
    have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
    rw [hN] at huN
    have hvnotall : ¬ ∀ y, s(v, y) ∉ M := fun h => h u huM
    have do_even_abc : ∀ (p q r : V), p ≠ q → p ≠ r → q ≠ r → p ≠ d → q ≠ d → r ≠ d →
        G.Adj v p → G.Adj v q → G.Adj v r → G.Adj w p → G.Adj w q → G.Adj w r →
        s(v, p) ∈ M → G.neighborFinset v = {p, d, r, q} → HasPacking G 1 17 := by
      intro p q r hpq hpr hqr hpd hqd hrd hvp hvq hvr hwp hwq hwr hpM hN'
      have hnp : s(w, p) ∉ M := by
        have hp' : s(p, v) ∈ M := Sym2.eq_swap ▸ hpM
        have h := matching_not_other hMm hvw hp'
        exact fun h' => h (Sym2.eq_swap ▸ h')
      have hpT := memT0_w p hvp hwp hnp
      have do_qr : ∀ (q' r' : V), p ≠ q' → p ≠ r' → q' ≠ r' → q' ≠ d → r' ≠ d →
          G.Adj v q' → G.Adj v r' → G.Adj w q' → G.Adj w r' →
          s(w, r') ∉ M → G.neighborFinset v = {p, d, r', q'} → HasPacking G 1 17 := by
        intro q' r' hpq' hpr' hqr' hqd' hrd' hvq' hvr' hwq' hwr' hnr' hN''
        have hrT := memT0_w r' hvr' hwr' hnr'
        have hnotd := matching_not_other hMm hpd hpM
        have hnotr := matching_not_other hMm hpr' hpM
        have hnotq := matching_not_other hMm hpq' hpM
        have hb_d := T0_bad_bound hreg hMG hMm hMcov hvd hnotd ∅ (fun _ h => False.elim (notMem_empty _ h))
        have hb_r := T0_bad_bound hreg hMG hMm hMcov hvr' hnotr {s(w, p)} (by
          intro e he; rw [mem_singleton.mp he]; refine ⟨hpT, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with hzw | hzp
          · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset r' w).mpr hwr'.symm⟩)
          · rw [hzp]; exact mem_union_left _ (mem_erase.mpr ⟨hpr', (G.mem_neighborFinset v p).mpr hvp⟩))
        have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq' hnotq {s(w, p), s(w, r')} (by
          intro e he; rcases mem_insert.mp he with rfl | h2
          · refine ⟨hpT, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with hzw | hzp
            · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset q' w).mpr hwq'.symm⟩)
            · rw [hzp]; exact mem_union_left _ (mem_erase.mpr ⟨hpq', (G.mem_neighborFinset v p).mpr hvp⟩)
          · rw [mem_singleton.mp h2]; refine ⟨hrT, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with hzw | hzr
            · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset q' w).mpr hwq'.symm⟩)
            · rw [hzr]; exact mem_union_left _ (mem_erase.mpr ⟨hqr'.symm, (G.mem_neighborFinset v r').mpr hvr'⟩))
        have hpair : ({s(w, p), s(w, r')} : Finset (Sym2 V)).card = 2 := card_pair (hwb_ne_wc p r' hpr')
        rw [if_neg hvnotall, card_empty, add_zero] at hb_d
        rw [if_neg hvnotall, card_singleton] at hb_r
        rw [if_neg hvnotall, hpair] at hb_q
        refine finish_star_three hMm hpM hN'' hrd'.symm hqd'.symm hqr'.symm hcol
          ((hle_bad d hvd).trans (by split_ifs at hb_d <;> omega))
          ((hle_bad r' hvr').trans (by split_ifs at hb_r <;> omega))
          ((hle_bad q' hvq').trans (by split_ifs at hb_q <;> omega))
      by_cases hrM : s(w, r) ∈ M
      · exact do_qr r q hpr hpq hqr.symm hrd hqd hvr hvq hwr hwq
          (matching_not_other hMm hqr.symm hrM) (by rw [hN']; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · exact do_qr q r hpq hpr hqr hqd hrd hvq hvr hwq hwr hrM hN'
    have do_even_d : ∀ (p q r : V), p ≠ q → p ≠ r → q ≠ r → p ≠ d → q ≠ d → r ≠ d →
        G.Adj v p → G.Adj v q → G.Adj v r → G.Adj w p → G.Adj w q → G.Adj w r →
        s(v, d) ∈ M → s(w, q) ∉ M → s(w, r) ∉ M → G.neighborFinset v = {d, r, q, p} →
        HasPacking G 1 17 := by
      intro p q r hpq hpr hqr hpd hqd hrd hvp hvq hvr hwp hwq hwr hdM hnq hnr hN'
      have hqT := memT0_w q hvq hwq hnq
      have hrT := memT0_w r hvr hwr hnr
      have hnotr := matching_not_other hMm hrd.symm hdM
      have hnotq := matching_not_other hMm hqd.symm hdM
      have hnotp := matching_not_other hMm hpd.symm hdM
      have hb_r := T0_bad_bound hreg hMG hMm hMcov hvr hnotr {s(w, q)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hqT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzw | hzq
        · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset r w).mpr hwr.symm⟩)
        · rw [hzq]; exact mem_union_left _ (mem_erase.mpr ⟨hqr, (G.mem_neighborFinset v q).mpr hvq⟩))
      have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq hnotq {s(w, r)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hrT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzw | hzr
        · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset q w).mpr hwq.symm⟩)
        · rw [hzr]; exact mem_union_left _ (mem_erase.mpr ⟨hqr.symm, (G.mem_neighborFinset v r).mpr hvr⟩))
      have hb_p := T0_bad_bound hreg hMG hMm hMcov hvp hnotp {s(w, q), s(w, r)} (by
        intro e he; rcases mem_insert.mp he with rfl | h2
        · refine ⟨hqT, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with hzw | hzq
          · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset p w).mpr hwp.symm⟩)
          · rw [hzq]; exact mem_union_left _ (mem_erase.mpr ⟨hpq.symm, (G.mem_neighborFinset v q).mpr hvq⟩)
        · rw [mem_singleton.mp h2]; refine ⟨hrT, fun z hz => ?_⟩; rcases Sym2.mem_iff.mp hz with hzw | hzr
          · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset p w).mpr hwp.symm⟩)
          · rw [hzr]; exact mem_union_left _ (mem_erase.mpr ⟨hpr.symm, (G.mem_neighborFinset v r).mpr hvr⟩))
      have hpair : ({s(w, q), s(w, r)} : Finset (Sym2 V)).card = 2 := card_pair (hwb_ne_wc q r hqr)
      rw [if_neg hvnotall, card_singleton] at hb_r hb_q
      rw [if_neg hvnotall, hpair] at hb_p
      refine finish_star_three hMm hdM hN' hqr.symm hpr.symm hpq.symm hcol
        ((hle_bad r hvr).trans (by split_ifs at hb_r <;> omega))
        ((hle_bad q hvq).trans (by split_ifs at hb_q <;> omega))
        ((hle_bad p hvp).trans (by split_ifs at hb_p <;> omega))
    simp only [mem_insert, mem_singleton] at huN
    rcases huN with hu | hu | hu | hu
    · exact do_even_abc a b c hab hac hbc had hbd hcd hva hvb hvc hwa hwb hwc (hu ▸ huM)
        (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · exact do_even_abc b a c hab.symm hbc hac hbd had hcd hvb hva hvc hwb hwa hwc (hu ▸ huM)
        (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · exact do_even_abc c a b hac.symm hbc.symm hab hcd had hbd hvc hva hvb hwc hwa hwb (hu ▸ huM)
        (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · by_cases h1 : s(w, a) ∈ M
      · exact do_even_d a b c hab hac hbc had hbd hcd hva hvb hvc hwa hwb hwc (hu ▸ huM)
          (matching_not_other hMm hab h1) (matching_not_other hMm hac h1) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · by_cases h2 : s(w, b) ∈ M
        · exact do_even_d b a c hab.symm hbc hac hbd had hcd hvb hva hvc hwb hwa hwc (hu ▸ huM)
            (matching_not_other hMm hab.symm h2) (matching_not_other hMm hbc h2) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
        · exact do_even_d c a b hac.symm hbc.symm hab hcd had hbd hvc hva hvb hwc hwa hwb (hu ▸ huM)
            h1 h2 (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))

/-- Lemma `C4K2K2`: given a 4-cycle `v-a-w₁-b-v` and a matching `M` covering `V \ {v}`, if
there exist two edges `e₁, e₂ ∈ S - M` that are `apart G`, then `G` has a good coloring. -/
lemma hasPacking_of_C4K2K2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    {v : V} {M : Finset (Sym2 V)}
    (hMG : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    (hMcov : ∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M)
    {a b w₁ : V} (hab : a ≠ b) (hvw : v ≠ w₁)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hwa : G.Adj w₁ a) (hwb : G.Adj w₁ b)
    {e₁ e₂ : Sym2 V}
    (he1T : e₁ ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M)
    (he2T : e₂ ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M)
    (he1nb : ∃ y ∈ G.neighborFinset v, y ∈ e₁)
    (he2nb : ∃ y ∈ G.neighborFinset v, y ∈ e₂)
    (hap : apart G e₁ e₂) : HasPacking G 1 17 := by
  have he12 : e₁ ≠ e₂ := by
    intro h; subst h
    obtain ⟨y, _, hye⟩ := he1nb
    exact (hap y hye y hye).1 rfl
  let F : Finset (Sym2 V) := {e₁, e₂}
  have hFcard : F.card = 2 := card_pair he12
  have hFne : F.Nonempty := ⟨e₁, by simp [F]⟩
  obtain ⟨col, hcol, _, hF_bound⟩ := color_T0_with_F hconn hreg hMG hMcov F
    (by intro e he; rcases mem_insert.mp he with rfl | h2; exact he1T; rw [mem_singleton.mp h2]; exact he2T)
    (by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx2 <;> rcases mem_insert.mp hy with rfl | hy2
      · exact False.elim (hxy rfl)
      · rw [mem_singleton.mp hy2]; exact hap
      · rw [mem_singleton.mp hx2]; exact flip_apart hap
      · rw [mem_singleton.mp hx2, mem_singleton.mp hy2] at hxy; exact False.elim (hxy rfl))
    (by intro e he; rcases mem_insert.mp he with rfl | h2; exact he1nb; rw [mem_singleton.mp h2]; exact he2nb)
  have hred : ∀ x, G.Adj v x →
      ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).image col).card + 1 ≤
      (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).card := by
    intro x hvx; have := hF_bound hFne x hvx; omega
  have hNv : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hN⟩ := extract_two_rest hNv
    ((G.mem_neighborFinset v a).mpr hva) ((G.mem_neighborFinset v b).mpr hvb) hab
  have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp (by rw [hN]; simp)
  have hvd : G.Adj v d := (G.mem_neighborFinset v d).mp (by rw [hN]; simp)
  let T₀ := (G.edgeFinset.filter (fun e => v ∉ e)) \ M
  have memT0_w : ∀ x, G.Adj v x → G.Adj w₁ x → s(w₁, x) ∉ M → s(w₁, x) ∈ T₀ := fun x hvx hwx hnM =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hwx,
      by simp [hvw, hvx.ne]⟩, hnM⟩
  by_cases hvM : ∀ y, s(v, y) ∉ M
  · have do_odd : ∀ (p q : V), p ≠ q → p ≠ c → p ≠ d → q ≠ c → q ≠ d →
        G.Adj v p → G.Adj v q → G.Adj w₁ p → G.Adj w₁ q →
        s(w₁, q) ∉ M → G.neighborFinset v = {q, c, d, p} → HasPacking G 1 17 := by
      intro p q hpq hpc hpd hqc hqd hvp hvq hwp hwq hnq hN'
      have hqT := memT0_w q hvq hwq hnq
      have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq (hvM q) ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_c := T0_bad_bound hreg hMG hMm hMcov hvc (hvM c) ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_d := T0_bad_bound hreg hMG hMm hMcov hvd (hvM d) ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_p := T0_bad_bound hreg hMG hMm hMcov hvp (hvM p) {s(w₁, q)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hqT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzw | hzq
        · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset p w₁).mpr hwp.symm⟩)
        · rw [hzq]; exact mem_union_left _ (mem_erase.mpr ⟨hpq.symm, (G.mem_neighborFinset v q).mpr hvq⟩))
      rw [if_pos hvM, card_empty, add_zero] at hb_q hb_c hb_d
      rw [if_pos hvM, card_singleton] at hb_p
      have hrq := hred q hvq; have hrc := hred c hvc; have hrd := hred d hvd; have hrp := hred p hvp
      refine finish_star_four hMm hvM hN' hqc hqd hpq.symm hcd hpc.symm hpd.symm hcol
        (by split_ifs at hb_q <;> omega) (by split_ifs at hb_c <;> omega)
        (by split_ifs at hb_d <;> omega) (by split_ifs at hb_p <;> omega)
    by_cases hbM : s(w₁, b) ∈ M
    · exact do_odd b a hab.symm hbc hbd hac had hvb hva hwb hwa
        (matching_not_other hMm hab.symm hbM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · exact do_odd a b hab hac had hbc hbd hva hvb hwa hwb hbM (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
  · push Not at hvM
    obtain ⟨u, huM⟩ := hvM
    have hvu : G.Adj v u := SimpleGraph.mem_edgeFinset.mp (hMG _ huM)
    have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
    rw [hN] at huN
    have hvnotall : ¬ ∀ y, s(v, y) ∉ M := fun h => h u huM
    have do_even_ab : ∀ (p q : V), p ≠ q → p ≠ c → p ≠ d → q ≠ c → q ≠ d →
        G.Adj v p → G.Adj v q → G.Adj w₁ p → G.Adj w₁ q →
        s(v, p) ∈ M → G.neighborFinset v = {p, c, d, q} → HasPacking G 1 17 := by
      intro p q hpq hpc hpd hqc hqd hvp hvq hwp hwq hpM hN'
      have hnp : s(w₁, p) ∉ M := by
        have hp' : s(p, v) ∈ M := Sym2.eq_swap ▸ hpM
        have h := matching_not_other hMm hvw hp'
        exact fun h' => h (Sym2.eq_swap ▸ h')
      have hpT := memT0_w p hvp hwp hnp
      have hnotc := matching_not_other hMm hpc hpM
      have hnotd := matching_not_other hMm hpd hpM
      have hnotq := matching_not_other hMm hpq hpM
      have hb_c := T0_bad_bound hreg hMG hMm hMcov hvc hnotc ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_d := T0_bad_bound hreg hMG hMm hMcov hvd hnotd ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq hnotq {s(w₁, p)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hpT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzw | hzp
        · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset q w₁).mpr hwq.symm⟩)
        · rw [hzp]; exact mem_union_left _ (mem_erase.mpr ⟨hpq, (G.mem_neighborFinset v p).mpr hvp⟩))
      rw [if_neg hvnotall, card_empty, add_zero] at hb_c hb_d
      rw [if_neg hvnotall, card_singleton] at hb_q
      have hrc := hred c hvc; have hrd := hred d hvd; have hrq := hred q hvq
      refine finish_star_three hMm hpM hN' hcd hqc.symm hqd.symm hcol
        (by split_ifs at hb_c <;> omega) (by split_ifs at hb_d <;> omega)
        (by split_ifs at hb_q <;> omega)
    have do_even_cd : ∀ (m r p q : V), m ≠ r → m ≠ p → m ≠ q → r ≠ p → r ≠ q → p ≠ q →
        G.Adj v m → G.Adj v r → G.Adj v p → G.Adj v q → G.Adj w₁ p → G.Adj w₁ q →
        s(v, m) ∈ M → s(w₁, q) ∉ M → G.neighborFinset v = {m, q, r, p} → HasPacking G 1 17 := by
      intro m r p q hmr hmp hmq hrp hrq hpq hvm hvr hvp hvq hwp hwq hmM hnq hN'
      have hqT := memT0_w q hvq hwq hnq
      have hnotq := matching_not_other hMm hmq hmM
      have hnotr := matching_not_other hMm hmr hmM
      have hnotp := matching_not_other hMm hmp hmM
      have hb_q := T0_bad_bound hreg hMG hMm hMcov hvq hnotq ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_r := T0_bad_bound hreg hMG hMm hMcov hvr hnotr ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hb_p := T0_bad_bound hreg hMG hMm hMcov hvp hnotp {s(w₁, q)} (by
        intro e he; rw [mem_singleton.mp he]; refine ⟨hqT, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with hzw | hzq
        · rw [hzw]; exact mem_union_right _ (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset p w₁).mpr hwp.symm⟩)
        · rw [hzq]; exact mem_union_left _ (mem_erase.mpr ⟨hpq.symm, (G.mem_neighborFinset v q).mpr hvq⟩))
      rw [if_neg hvnotall, card_empty, add_zero] at hb_q hb_r
      rw [if_neg hvnotall, card_singleton] at hb_p
      have hrq' := hred q hvq; have hrr := hred r hvr; have hrp' := hred p hvp
      refine finish_star_three hMm hmM hN' hrq.symm hpq.symm hrp hcol
        (by split_ifs at hb_q <;> omega) (by split_ifs at hb_r <;> omega)
        (by split_ifs at hb_p <;> omega)
    simp only [mem_insert, mem_singleton] at huN
    rcases huN with hu | hu | hu | hu
    · exact do_even_ab a b hab hac had hbc hbd hva hvb hwa hwb (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · exact do_even_ab b a hab.symm hbc hbd hac had hvb hva hwb hwa (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · by_cases hbM : s(w₁, b) ∈ M
      · exact do_even_cd c d b a hcd hbc.symm hac.symm hbd.symm had.symm hab.symm hvc hvd hvb hva
          hwb hwa (hu ▸ huM) (matching_not_other hMm hab.symm hbM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · exact do_even_cd c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab hvc hvd hva hvb
          hwa hwb (hu ▸ huM) hbM (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
    · by_cases hbM : s(w₁, b) ∈ M
      · exact do_even_cd d c b a hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm hvd hvc hvb hva
          hwb hwa (hu ▸ huM) (matching_not_other hMm hab.symm hbM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · exact do_even_cd d c a b hcd.symm had.symm hbd.symm hac.symm hbc.symm hab hvd hvc hva hvb
          hwa hwb (hu ▸ huM) hbM (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))

/-- Lemma `C4|C4`: short corollary of `hasPacking_of_C4K2K2` when `G` has no `C₃` and no `K₂,₃`. -/
lemma hasPacking_of_C4C4 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    (hnoC3 : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hnoK23 : ∀ v w a b c, v ≠ w → a ≠ b → a ≠ c → b ≠ c →
      G.Adj v a → G.Adj v b → G.Adj v c → G.Adj w a → G.Adj w b → ¬ G.Adj w c)
    {v : V} {M : Finset (Sym2 V)}
    (hMG : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    (hMcov : ∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M)
    {a b c w₁ w₂ : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hvw1 : v ≠ w₁) (hvw2 : v ≠ w₂)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hw1a : G.Adj w₁ a) (hw1b : G.Adj w₁ b) (hw2b : G.Adj w₂ b) (hw2c : G.Adj w₂ c)
    (hn1 : s(w₁, a) ∉ M) (hn2 : s(w₂, c) ∉ M) : HasPacking G 1 17 := by
  have hw12 : w₁ ≠ w₂ := fun h => hnoK23 v w₁ a b c hvw1 hab hac hbc hva hvb hvc hw1a hw1b (h ▸ hw2c)
  have hnw1w2 : ¬ G.Adj w₁ w₂ := fun h => hnoC3 b w₁ w₂ hw1b.symm h hw2b.symm
  have hnw1c : ¬ G.Adj w₁ c := hnoK23 v w₁ a b c hvw1 hab hac hbc hva hvb hvc hw1a hw1b
  have hna_w2 : ¬ G.Adj a w₂ := fun h => hnoK23 v w₂ a b c hvw2 hab hac hbc hva hvb hvc h.symm hw2b hw2c
  have hnac : ¬ G.Adj a c := hnoC3 a v c hva.symm hvc
  have hw1c_ne : w₁ ≠ c := fun h => hnac (h ▸ hw1a.symm)
  have haw2_ne : a ≠ w₂ := fun h => hnac (h ▸ hw2c)
  have hap : apart G s(w₁, a) s(w₂, c) := by
    intro x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact ⟨hw12, hnw1w2⟩
    · exact ⟨hw1c_ne, hnw1c⟩
    · exact ⟨haw2_ne, hna_w2⟩
    · exact ⟨hac, hnac⟩
  have he1T : s(w₁, a) ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hw1a, by simp [hvw1, hva.ne]⟩, hn1⟩
  have he2T : s(w₂, c) ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hw2c, by simp [hvw2, hvc.ne]⟩, hn2⟩
  exact hasPacking_of_C4K2K2 hconn hreg hMG hMm hMcov hab hvw1 hva hvb hw1a hw1b he1T he2T
    ⟨a, (G.mem_neighborFinset v a).mpr hva, Sym2.mem_mk_right _ _⟩
    ⟨c, (G.mem_neighborFinset v c).mpr hvc, Sym2.mem_mk_right _ _⟩ hap

private lemma extract_two_nonM {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : ∀ x : V, G.degree x = 4)
    {v : V} {M : Finset (Sym2 V)}
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    {x : V} (hvx : G.Adj v x) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ x₁ ≠ v ∧ x₂ ≠ v ∧ G.Adj x x₁ ∧ G.Adj x x₂ ∧
      s(x, x₁) ∉ M ∧ s(x, x₂) ∉ M := by
  let S := ((G.neighborFinset x).erase v).filter (fun y => s(x, y) ∉ M)
  have hcard : 2 ≤ S.card := by
    have hNx : ((G.neighborFinset x).erase v).card = 3 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset x v).mpr hvx.symm),
        G.card_neighborFinset_eq_degree, hreg x]
    have hMcard : (((G.neighborFinset x).erase v).filter (fun y => s(x, y) ∈ M)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro y₁ hy₁ y₂ hy₂
      by_contra hne
      exact matching_not_other hMm hne (mem_filter.mp hy₁).2 (mem_filter.mp hy₂).2
    have hsum : (((G.neighborFinset x).erase v).filter (fun y => s(x, y) ∈ M)).card + S.card =
        ((G.neighborFinset x).erase v).card := by
      have hunion : ((G.neighborFinset x).erase v).filter (fun y => s(x, y) ∈ M) ∪ S =
          (G.neighborFinset x).erase v := by
        ext y; simp only [S, mem_union, mem_filter]; tauto
      have hdis : Disjoint (((G.neighborFinset x).erase v).filter (fun y => s(x, y) ∈ M)) S := by
        rw [Finset.disjoint_left]; intro y hy1 hy2; exact (mem_filter.mp hy2).2 (mem_filter.mp hy1).2
      rw [← card_union_of_disjoint hdis, hunion]
    omega
  obtain ⟨x₁, x₂, hne, h1, h2⟩ := extract_two hcard
  obtain ⟨h1a, h1n⟩ := mem_filter.mp h1
  obtain ⟨h2a, h2n⟩ := mem_filter.mp h2
  obtain ⟨h1v, h1N⟩ := mem_erase.mp h1a
  obtain ⟨h2v, h2N⟩ := mem_erase.mp h2a
  exact ⟨x₁, x₂, hne, h1v, h2v, (G.mem_neighborFinset x x₁).mp h1N,
    (G.mem_neighborFinset x x₂).mp h2N, h1n, h2n⟩

/-- Lemma `4-cycle`: if `G` is triangle-free and `K_{2,3}`-free and contains a 4-cycle, then
`G` has a good coloring. -/
lemma hasPacking_of_four_cycle {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    (hcut3 : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cutEdges G A).card)
    (hnoC3 : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hnoK23 : ∀ v w a b c, v ≠ w → a ≠ b → a ≠ c → b ≠ c →
      G.Adj v a → G.Adj v b → G.Adj v c → G.Adj w a → G.Adj w b → ¬ G.Adj w c)
    (v a0 b0 w0 : V) (hab0 : a0 ≠ b0) (hvw0 : v ≠ w0)
    (hva0 : G.Adj v a0) (hvb0 : G.Adj v b0) (hwa0 : G.Adj w0 a0) (hwb0 : G.Adj w0 b0) :
    HasPacking G 1 17 := by
  obtain ⟨M, hMG, hMm, hMcov⟩ := exists_good_matching hconn hreg hcut3 v
  have hNv : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨c0, d0, hac0, had0, hbc0, hbd0, hcd0, hN0⟩ := extract_two_rest hNv
    ((G.mem_neighborFinset v a0).mpr hva0) ((G.mem_neighborFinset v b0).mpr hvb0) hab0
  -- Convenience wrapper around C4K2K2 using our fixed 4-cycle v-a0-w0-b0-v
  have win_pair : ∀ x x' y y', G.Adj v x → G.Adj v y → x' ≠ v → y' ≠ v →
      G.Adj x x' → G.Adj y y' → s(x, x') ∉ M → s(y, y') ∉ M → apart G s(x, x') s(y, y') →
      HasPacking G 1 17 := fun x x' y y' hvx hvy hxv hyv hxx' hyy' hnx hny hap =>
    hasPacking_of_C4K2K2 hconn hreg hMG hMm hMcov hab0 hvw0 hva0 hvb0 hwa0 hwb0
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxx', by simp [hvx.ne, hxv.symm]⟩, hnx⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hyy', by simp [hvy.ne, hyv.symm]⟩, hny⟩)
      ⟨x, (G.mem_neighborFinset v x).mpr hvx, Sym2.mem_mk_left _ _⟩
      ⟨y, (G.mem_neighborFinset v y).mpr hvy, Sym2.mem_mk_left _ _⟩ hap
  have win_C4C4 : ∀ x y z u₁ u₂, x ≠ y → x ≠ z → y ≠ z → v ≠ u₁ → v ≠ u₂ →
      G.Adj v x → G.Adj v y → G.Adj v z → G.Adj u₁ x → G.Adj u₁ y → G.Adj u₂ y → G.Adj u₂ z →
      s(x, u₁) ∉ M → s(z, u₂) ∉ M → HasPacking G 1 17 :=
    fun x y z u₁ u₂ hxy hxz hyz hvu1 hvu2 hvx hvy hvz hu1x hu1y hu2y hu2z h1 h2 =>
      hasPacking_of_C4C4 hconn hreg hnoC3 hnoK23 hMG hMm hMcov hxy hxz hyz hvu1 hvu2
        hvx hvy hvz hu1x hu1y hu2y hu2z (Sym2.eq_swap ▸ h1) (Sym2.eq_swap ▸ h2)
  -- Helper: given any permutation of N(v) = {a, b, c, d} and their 2 non-M neighbors each:
  have pick : ∀ x ∈ G.neighborFinset v, ∃ x₁ x₂, x₁ ≠ x₂ ∧ x₁ ≠ v ∧ x₂ ≠ v ∧
      G.Adj x x₁ ∧ G.Adj x x₂ ∧ s(x, x₁) ∉ M ∧ s(x, x₂) ∉ M :=
    fun x hx => extract_two_nonM hreg hMm ((G.mem_neighborFinset v x).mp hx)
  -- For any x ∈ N(v), its non-M neighbors cannot be in N(v) (triangle-free)
  have not_in_N : ∀ x y z, G.Adj v x → G.Adj v y → G.Adj x z → z ≠ y :=
    fun x y z hvx hvy hxz hzy => hnoC3 v x y hvx (hzy ▸ hxz) hvy
  -- Let's index N(v) cleanly by `nb : Fin 4 → V` and their two non-M neighbors by `ch : Fin 4 → Fin 2 → V`!
  let nb : Fin 4 → V := fun | 0 => a0 | 1 => b0 | 2 => c0 | 3 => d0
  have hnb_inj : Function.Injective nb := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [nb] at h ⊢
    · exact False.elim (hab0 h)
    · exact False.elim (hac0 h)
    · exact False.elim (had0 h)
    · exact False.elim (hab0 h.symm)
    · exact False.elim (hbc0 h)
    · exact False.elim (hbd0 h)
    · exact False.elim (hac0 h.symm)
    · exact False.elim (hbc0 h.symm)
    · exact False.elim (hcd0 h)
    · exact False.elim (had0 h.symm)
    · exact False.elim (hbd0 h.symm)
    · exact False.elim (hcd0 h.symm)
  have hnb_adj : ∀ i : Fin 4, G.Adj v (nb i) := by
    intro i; fin_cases i
    · exact hva0
    · exact hvb0
    · exact (G.mem_neighborFinset v c0).mp (by rw [hN0]; simp)
    · exact (G.mem_neighborFinset v d0).mp (by rw [hN0]; simp)
  have hpick_all : ∀ i : Fin 4, ∃ p : Fin 2 → V,
      p 0 ≠ p 1 ∧ (∀ t, p t ≠ v) ∧ (∀ t, G.Adj (nb i) (p t)) ∧ (∀ t, s(nb i, p t) ∉ M) := by
    intro i
    obtain ⟨x₁, x₂, hne, h1v, h2v, ha1, ha2, hm1, hm2⟩ := extract_two_nonM hreg hMm (hnb_adj i)
    refine ⟨fun | 0 => x₁ | 1 => x₂, hne, ?_, ?_, ?_⟩
    · intro t; fin_cases t <;> assumption
    · intro t; fin_cases t <;> assumption
    · intro t; fin_cases t <;> assumption
  choose ch hch_ne hch_v hch_adj hch_nM using hpick_all
  -- Useful general fact: ch i t ∉ {nb 0, nb 1, nb 2, nb 3}
  have hch_not_nb : ∀ i t j, ch i t ≠ nb j := fun i t j h =>
    not_in_N (nb i) (nb j) (ch i t) (hnb_adj i) (hnb_adj j) (hch_adj i t) h
  -- No two distinct nb's are adjacent
  have hnb_nadj : ∀ i j, ¬ G.Adj (nb i) (nb j) := by
    intro i j hadj
    exact hnoC3 v (nb i) (nb j) (hnb_adj i) hadj (hnb_adj j)
  -- Helper: if i ≠ j, nb i and nb j have at most 1 common neighbor outside {v} (else K_{2,3})
  have hno_two_common : ∀ i j u₁ u₂, i ≠ j → u₁ ≠ u₂ → u₁ ≠ v → u₂ ≠ v →
      G.Adj (nb i) u₁ → G.Adj (nb i) u₂ → G.Adj (nb j) u₁ → ¬ G.Adj (nb j) u₂ := by
    intro i j u₁ u₂ hij hu12 hu1v hu2v hi1 hi2 hj1 hj2
    exact hnoK23 (nb i) (nb j) v u₁ u₂ (fun h => hij (hnb_inj h)) hu1v.symm hu2v.symm hu12
      (hnb_adj i).symm hi1 hi2 (hnb_adj j).symm hj1 hj2
  -- Helper: no vertex outside {v} is adjacent to 3 distinct nb's
  have hno_three_nb : ∀ i j k u, i ≠ j → i ≠ k → j ≠ k → u ≠ v →
      G.Adj (nb i) u → G.Adj (nb j) u → ¬ G.Adj (nb k) u := by
    intro i j k u hij hik hjk huv hi hj hk
    exact hnoK23 v u (nb i) (nb j) (nb k) huv.symm
      (fun h => hij (hnb_inj h)) (fun h => hik (hnb_inj h)) (fun h => hjk (hnb_inj h))
      (hnb_adj i) (hnb_adj j) (hnb_adj k) hi.symm hj.symm hk.symm
  -- Helper: if i, j, k distinct, ch i t = ch j s, and G.Adj (nb j) (ch k r) (or nb i adj ch k r), we win by C4|C4!
  have win_shared_adj : ∀ i j k t s r, i ≠ j → i ≠ k → j ≠ k →
      ch i t = ch j s → G.Adj (nb j) (ch k r) → HasPacking G 1 17 := by
    intro i j k t s r hij hik hjk heq hadj
    exact win_C4C4 (nb i) (nb j) (nb k) (ch i t) (ch k r)
      (fun h => hij (hnb_inj h)) (fun h => hik (hnb_inj h)) (fun h => hjk (hnb_inj h))
      (hch_v i t).symm (hch_v k r).symm
      (hnb_adj i) (hnb_adj j) (hnb_adj k)
      (hch_adj i t).symm (heq ▸ (hch_adj j s).symm) hadj.symm (hch_adj k r).symm
      (hch_nM i t) (hch_nM k r)
  -- Helper: check if a specific edge s(nb i, ch i t) has an apart partner among a list of (j, s)
  -- More directly: given i, t and a Finset W of pairs (j, s) with j ≠ i, such that:
  --  (1) ch i t is not adjacent to nb j for any (j, s) ∈ W,
  --  (2) ch i t ≠ ch j s for any (j, s) ∈ W,
  --  (3) the vertices ch j s for (j, s) ∈ W are pairwise distinct,
  --  (4) (W.filter (fun p => G.Adj (nb i) (ch p.1 p.2))).card + 3 < W.card,
  -- then ∃ (j, s) ∈ W with apart G s(nb i, ch i t) s(nb j, ch j s), hence HasPacking G 1 17!
  have win_from_W : ∀ (i : Fin 4) (t : Fin 2) (W : Finset (Fin 4 × Fin 2)),
      (∀ p ∈ W, p.1 ≠ i) →
      (∀ p ∈ W, ¬ G.Adj (ch i t) (nb p.1)) →
      (∀ p ∈ W, ch i t ≠ ch p.1 p.2) →
      (∀ p ∈ W, ∀ q ∈ W, ch p.1 p.2 = ch q.1 q.2 → p = q) →
      (W.filter (fun p => G.Adj (nb i) (ch p.1 p.2))).card + 3 < W.card →
      HasPacking G 1 17 := by
    intro i t W hne_i hnadj_nb hne_ch hinj hcardW
    let B₁ := W.filter (fun p => G.Adj (nb i) (ch p.1 p.2))
    let B₂ := W.filter (fun p => G.Adj (ch i t) (ch p.1 p.2))
    have hB2_card : B₂.card ≤ 3 := by
      have hsub : B₂.image (fun p => ch p.1 p.2) ⊆ (G.neighborFinset (ch i t)).erase (nb i) := by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        exact mem_erase.mpr ⟨hch_not_nb p.1 p.2 i,
          (G.mem_neighborFinset _ _).mpr (mem_filter.mp hp).2⟩
      have h1 := card_le_card hsub
      rw [card_image_of_injOn (fun p hp q hq h => hinj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 h),
        card_erase_of_mem ((G.mem_neighborFinset (ch i t) (nb i)).mpr (hch_adj i t).symm),
        G.card_neighborFinset_eq_degree, hreg (ch i t)] at h1
      omega
    have hlt : (B₁ ∪ B₂).card < W.card := by
      have hB1 : B₁.card + 3 < W.card := hcardW
      have := card_union_le B₁ B₂; omega
    obtain ⟨p, hpW, hpnot⟩ := exists_mem_notMem_of_card_lt_card hlt
    have h1 : ¬ G.Adj (nb i) (ch p.1 p.2) := fun h => hpnot (mem_union_left _ (mem_filter.mpr ⟨hpW, h⟩))
    have h2 : ¬ G.Adj (ch i t) (ch p.1 p.2) := fun h => hpnot (mem_union_right _ (mem_filter.mpr ⟨hpW, h⟩))
    have hap : apart G s(nb i, ch i t) s(nb p.1, ch p.1 p.2) := by
      intro x hx y hy
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact ⟨fun h => (hne_i p hpW) (hnb_inj h.symm), hnb_nadj i p.1⟩
      · exact ⟨(hch_not_nb p.1 p.2 i).symm, h1⟩
      · exact ⟨hch_not_nb i t p.1, hnadj_nb p hpW⟩
      · exact ⟨hne_ch p hpW, h2⟩
    exact win_pair (nb i) (ch i t) (nb p.1) (ch p.1 p.2) (hnb_adj i) (hnb_adj p.1)
      (hch_v i t) (hch_v p.1 p.2) (hch_adj i t) (hch_adj p.1 p.2) (hch_nM i t) (hch_nM p.1 p.2) hap
  -- Check if ANY two groups i ≠ j share a vertex in ch
  by_cases hshare : ∃ i j : Fin 4, ∃ t s : Fin 2, i ≠ j ∧ ch i t = ch j s
  · obtain ⟨i₀, j₀, t₀, s₀, hij0, heq0⟩ := hshare
    -- Let k₀, l₀ be the other two indices of Fin 4
    have h4 : (univ : Finset (Fin 4)).card = 4 := by decide
    obtain ⟨k₀, l₀, hik0, hil0, hjk0, hjl0, hkl0, hU⟩ :=
      extract_two_rest h4 (mem_univ i₀) (mem_univ j₀) hij0
    -- If either i₀ or j₀ is adjacent to any of ch k₀ r or ch l₀ r -> win by C4|C4!
    by_cases hadj_cross : ∃ (r : Fin 2),
        G.Adj (nb i₀) (ch k₀ r) ∨ G.Adj (nb i₀) (ch l₀ r) ∨
        G.Adj (nb j₀) (ch k₀ r) ∨ G.Adj (nb j₀) (ch l₀ r)
    · obtain ⟨r, h1 | h2 | h3 | h4'⟩ := hadj_cross
      · exact win_shared_adj j₀ i₀ k₀ s₀ t₀ r hij0.symm hjk0 hik0 heq0.symm h1
      · exact win_shared_adj j₀ i₀ l₀ s₀ t₀ r hij0.symm hjl0 hil0 heq0.symm h2
      · exact win_shared_adj i₀ j₀ k₀ t₀ s₀ r hij0 hik0 hjk0 heq0 h3
      · exact win_shared_adj i₀ j₀ l₀ t₀ s₀ r hij0 hil0 hjl0 heq0 h4'
    · push Not at hadj_cross
      -- So neither nb i₀ nor nb j₀ is adjacent to any ch k₀ r or ch l₀ r!
      -- Consequently {ch i₀ 0, ch i₀ 1, ch j₀ 0, ch j₀ 1} is DISJOINT from {ch k₀ 0, ch k₀ 1, ch l₀ 0, ch l₀ 1}!
      have hdisj_kl : ∀ r : Fin 2,
          (∀ t, ch i₀ t ≠ ch k₀ r) ∧ (∀ t, ch i₀ t ≠ ch l₀ r) ∧
          (∀ s, ch j₀ s ≠ ch k₀ r) ∧ (∀ s, ch j₀ s ≠ ch l₀ r) := by
        intro r
        obtain ⟨h1, h2, h3, h4'⟩ := hadj_cross r
        refine ⟨fun t h => h1 (h ▸ hch_adj i₀ t), fun t h => h2 (h ▸ hch_adj i₀ t),
                fun s h => h3 (h ▸ hch_adj j₀ s), fun s h => h4' (h ▸ hch_adj j₀ s)⟩
      -- Also ch i₀ (1 - t₀) ≠ ch j₀ (1 - s₀), and nb i₀ not adj ch j₀ (1 - s₀), nb j₀ not adj ch i₀ (1 - t₀)
      let t₁ : Fin 2 := 1 - t₀
      let s₁ : Fin 2 := 1 - s₀
      have ht01 : t₀ ≠ t₁ := by fin_cases t₀ <;> decide
      have hs01 : s₀ ≠ s₁ := by fin_cases s₀ <;> decide
      have hci1_ne_ci0 : ch i₀ t₁ ≠ ch i₀ t₀ := by
        fin_cases t₀
        · exact (hch_ne i₀).symm
        · exact hch_ne i₀
      have hcj1_ne_cj0 : ch j₀ s₁ ≠ ch j₀ s₀ := by
        fin_cases s₀
        · exact (hch_ne j₀).symm
        · exact hch_ne j₀
      have hni_j1 : ¬ G.Adj (nb i₀) (ch j₀ s₁) :=
        fun hadj => hno_two_common i₀ j₀ (ch i₀ t₀) (ch j₀ s₁) hij0 (heq0 ▸ hcj1_ne_cj0.symm)
          (hch_v i₀ t₀) (hch_v j₀ s₁) (hch_adj i₀ t₀) hadj (heq0 ▸ hch_adj j₀ s₀) (hch_adj j₀ s₁)
      have hnj_i1 : ¬ G.Adj (nb j₀) (ch i₀ t₁) :=
        fun hadj => hno_two_common i₀ j₀ (ch i₀ t₀) (ch i₀ t₁) hij0 hci1_ne_ci0.symm
          (hch_v i₀ t₀) (hch_v i₀ t₁) (hch_adj i₀ t₀) (hch_adj i₀ t₁) (heq0 ▸ hch_adj j₀ s₀) hadj
      have hci1_ne_cj1 : ch i₀ t₁ ≠ ch j₀ s₁ := fun h => hni_j1 (h ▸ hch_adj i₀ t₁)
      -- Now split Case 2 vs Case 3: do k₀ and l₀ share a vertex in ch?
      by_cases hshare_kl : ∃ r₁ r₂ : Fin 2, ch k₀ r₁ = ch l₀ r₂
      · -- CASE 3: two disjoint P₅'s: ch i₀ t₀ = ch j₀ s₀ and ch k₀ r₁ = ch l₀ r₂
        obtain ⟨r₁, r₂, heq_kl⟩ := hshare_kl
        let r₁' : Fin 2 := 1 - r₁
        let r₂' : Fin 2 := 1 - r₂
        have hr1_ne : ch k₀ r₁' ≠ ch k₀ r₁ := by
          fin_cases r₁
          · exact (hch_ne k₀).symm
          · exact hch_ne k₀
        have hr2_ne : ch l₀ r₂' ≠ ch l₀ r₂ := by
          fin_cases r₂
          · exact (hch_ne l₀).symm
          · exact hch_ne l₀
        -- Neither nb k₀ nor nb l₀ is adjacent to ch i₀ t₁ (else win_shared_adj on k₀, l₀, i₀!)
        by_cases hkl_i1 : G.Adj (nb k₀) (ch i₀ t₁) ∨ G.Adj (nb l₀) (ch i₀ t₁)
        · rcases hkl_i1 with h1 | h2
          · exact win_shared_adj l₀ k₀ i₀ r₂ r₁ t₁ hkl0.symm hil0.symm hik0.symm heq_kl.symm h1
          · exact win_shared_adj k₀ l₀ i₀ r₁ r₂ t₁ hkl0 hik0.symm hil0.symm heq_kl h2
        · push Not at hkl_i1
          have hnk_l2 : ¬ G.Adj (nb k₀) (ch l₀ r₂') := fun hadj =>
            hno_two_common k₀ l₀ (ch k₀ r₁) (ch l₀ r₂') hkl0 (heq_kl ▸ hr2_ne.symm)
              (hch_v k₀ r₁) (hch_v l₀ r₂') (hch_adj k₀ r₁) hadj (heq_kl ▸ hch_adj l₀ r₂) (hch_adj l₀ r₂')
          have hck1_ne_cl2 : ch k₀ r₁' ≠ ch l₀ r₂' := fun h => hnk_l2 (h ▸ hch_adj k₀ r₁')
          -- Apply win_from_W to (i₀, t₁) with W = {(j₀, s₁), (k₀, r₁), (k₀, r₁'), (l₀, r₂')} (card 4, B₁ = ∅!)
          let W : Finset (Fin 4 × Fin 2) := {(j₀, s₁), (k₀, r₁), (k₀, r₁'), (l₀, r₂')}
          have hW_card : W.card = 4 := by
            have h12 : (j₀, s₁) ≠ (k₀, r₁) := fun h => hjk0 (congrArg Prod.fst h)
            have h13 : (j₀, s₁) ≠ (k₀, r₁') := fun h => hjk0 (congrArg Prod.fst h)
            have h14 : (j₀, s₁) ≠ (l₀, r₂') := fun h => hjl0 (congrArg Prod.fst h)
            have h23 : (k₀, r₁) ≠ (k₀, r₁') := fun h => hr1_ne (congrArg (ch k₀) (congrArg Prod.snd h).symm)
            have h24 : (k₀, r₁) ≠ (l₀, r₂') := fun h => hkl0 (congrArg Prod.fst h)
            have h34 : (k₀, r₁') ≠ (l₀, r₂') := fun h => hkl0 (congrArg Prod.fst h)
            simp [W, h12, h13, h14, h23, h24, h34]
          have hB1_empty : W.filter (fun p => G.Adj (nb i₀) (ch p.1 p.2)) = ∅ := by
            ext p; simp only [W, mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
            rintro ⟨rfl | rfl | rfl | rfl, hadj⟩
            · exact hni_j1 hadj
            · exact (hadj_cross r₁).1 hadj
            · exact (hadj_cross r₁').1 hadj
            · exact (hadj_cross r₂').2.1 hadj
          refine win_from_W i₀ t₁ W ?_ ?_ ?_ ?_ (by rw [hB1_empty, card_empty, hW_card]; omega)
          · intro p hp; simp only [W, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> simp [hij0.symm, hik0.symm, hil0.symm]
          · intro p hp; simp only [W, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact fun h => hnj_i1 h.symm
            · exact fun h => hkl_i1.1 h.symm
            · exact fun h => hkl_i1.1 h.symm
            · exact fun h => hkl_i1.2 h.symm
          · intro p hp; simp only [W, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hci1_ne_cj1
            · exact (hdisj_kl r₁).1 t₁
            · exact (hdisj_kl r₁').1 t₁
            · exact (hdisj_kl r₂').2.1 t₁
          · intro p hp q hq hch_eq
            simp only [W, mem_insert, mem_singleton] at hp hq
            rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
            · rfl
            · exact False.elim ((hdisj_kl r₁).2.2.1 s₁ hch_eq)
            · exact False.elim ((hdisj_kl r₁').2.2.1 s₁ hch_eq)
            · exact False.elim ((hdisj_kl r₂').2.2.2 s₁ hch_eq)
            · exact False.elim ((hdisj_kl r₁).2.2.1 s₁ hch_eq.symm)
            · rfl
            · exact False.elim (hr1_ne hch_eq.symm)
            · exact False.elim (hr2_ne (heq_kl ▸ hch_eq.symm))
            · exact False.elim ((hdisj_kl r₁').2.2.1 s₁ hch_eq.symm)
            · exact False.elim (hr1_ne hch_eq)
            · rfl
            · exact False.elim (hck1_ne_cl2 hch_eq)
            · exact False.elim ((hdisj_kl r₂').2.2.2 s₁ hch_eq.symm)
            · exact False.elim (hr2_ne (heq_kl ▸ hch_eq))
            · exact False.elim (hck1_ne_cl2 hch_eq.symm)
            · rfl
      · -- CASE 2: one P₅ (i₀, j₀) and two disjoint P₃'s (k₀ and l₀ don't share in ch)
        push Not at hshare_kl
        -- nb k₀ is adjacent to at most one of {ch l₀ 0, ch l₀ 1} (else K_{2,3})
        have hex_r : ∃ r : Fin 2, ¬ G.Adj (nb k₀) (ch l₀ r) := by
          by_contra hall; push Not at hall
          exact hno_two_common k₀ l₀ (ch l₀ 0) (ch l₀ 1) hkl0 (hch_ne l₀)
            (hch_v l₀ 0) (hch_v l₀ 1) (hall 0) (hall 1) (hch_adj l₀ 0) (hch_adj l₀ 1)
        obtain ⟨r₀, hnk_lr0⟩ := hex_r
        -- Apply win_from_W to (l₀, r₀) with W = {(i₀, t₀), (i₀, t₁), (j₀, s₁), (k₀, 0), (k₀, 1)} (card 5, |B₁| ≤ 1!)
        let W : Finset (Fin 4 × Fin 2) := {(i₀, t₀), (i₀, t₁), (j₀, s₁), (k₀, 0), (k₀, 1)}
        have hW_card : W.card = 5 := by
          have h12 : (i₀, t₀) ≠ (i₀, t₁) := fun h => ht01 (congrArg Prod.snd h)
          have h13 : (i₀, t₀) ≠ (j₀, s₁) := fun h => hij0 (congrArg Prod.fst h)
          have h14 : (i₀, t₀) ≠ (k₀, 0) := fun h => hik0 (congrArg Prod.fst h)
          have h15 : (i₀, t₀) ≠ (k₀, 1) := fun h => hik0 (congrArg Prod.fst h)
          have h23 : (i₀, t₁) ≠ (j₀, s₁) := fun h => hij0 (congrArg Prod.fst h)
          have h24 : (i₀, t₁) ≠ (k₀, 0) := fun h => hik0 (congrArg Prod.fst h)
          have h25 : (i₀, t₁) ≠ (k₀, 1) := fun h => hik0 (congrArg Prod.fst h)
          have h34 : (j₀, s₁) ≠ (k₀, 0) := fun h => hjk0 (congrArg Prod.fst h)
          have h35 : (j₀, s₁) ≠ (k₀, 1) := fun h => hjk0 (congrArg Prod.fst h)
          have h45 : (k₀, (0 : Fin 2)) ≠ (k₀, 1) := fun h =>
            (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h)
          simp [W, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
        have hW_inj : ∀ p ∈ W, ∀ q ∈ W, ch p.1 p.2 = ch q.1 q.2 → p = q := by
          intro p hp q hq heq
          simp only [W, mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl
          all_goals first
            | rfl
            | exact False.elim (hci1_ne_ci0 heq.symm)
            | exact False.elim (hci1_ne_ci0 heq)
            | exact False.elim (hcj1_ne_cj0 (heq0 ▸ heq.symm))
            | exact False.elim (hcj1_ne_cj0 (heq0 ▸ heq))
            | exact False.elim (hci1_ne_cj1 heq)
            | exact False.elim (hci1_ne_cj1 heq.symm)
            | exact False.elim ((hdisj_kl 0).1 _ heq)
            | exact False.elim ((hdisj_kl 1).1 _ heq)
            | exact False.elim ((hdisj_kl 0).1 _ heq.symm)
            | exact False.elim ((hdisj_kl 1).1 _ heq.symm)
            | exact False.elim ((hdisj_kl 0).2.2.1 _ heq)
            | exact False.elim ((hdisj_kl 1).2.2.1 _ heq)
            | exact False.elim ((hdisj_kl 0).2.2.1 _ heq.symm)
            | exact False.elim ((hdisj_kl 1).2.2.1 _ heq.symm)
            | exact False.elim (hch_ne k₀ heq)
            | exact False.elim (hch_ne k₀ heq.symm)
        have hB1_le1 : (W.filter (fun p => G.Adj (nb l₀) (ch p.1 p.2))).card ≤ 1 := by
          let S := (W.filter (fun p => G.Adj (nb l₀) (ch p.1 p.2))).image (fun p => ch p.1 p.2)
          have hsub : S ⊆ (((G.neighborFinset (nb l₀)).erase v).erase (ch l₀ 0)).erase (ch l₀ 1) := by
            intro z hz
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
            obtain ⟨hpW, hadj⟩ := mem_filter.mp hp
            have hne0 : ch p.1 p.2 ≠ ch l₀ 0 := by
              simp only [W, mem_insert, mem_singleton] at hpW
              rcases hpW with rfl | rfl | rfl | rfl | rfl
              · exact (hdisj_kl 0).2.1 t₀
              · exact (hdisj_kl 0).2.1 t₁
              · exact (hdisj_kl 0).2.2.2 s₁
              · exact hshare_kl 0 0
              · exact hshare_kl 1 0
            have hne1 : ch p.1 p.2 ≠ ch l₀ 1 := by
              simp only [W, mem_insert, mem_singleton] at hpW
              rcases hpW with rfl | rfl | rfl | rfl | rfl
              · exact (hdisj_kl 1).2.1 t₀
              · exact (hdisj_kl 1).2.1 t₁
              · exact (hdisj_kl 1).2.2.2 s₁
              · exact hshare_kl 0 1
              · exact hshare_kl 1 1
            exact mem_erase.mpr ⟨hne1, mem_erase.mpr ⟨hne0, mem_erase.mpr
              ⟨hch_v p.1 p.2, (G.mem_neighborFinset _ _).mpr hadj⟩⟩⟩
          have h1 := card_le_card hsub
          have hm0 : v ∈ G.neighborFinset (nb l₀) := (G.mem_neighborFinset _ _).mpr (hnb_adj l₀).symm
          have hm1 : ch l₀ 0 ∈ (G.neighborFinset (nb l₀)).erase v :=
            mem_erase.mpr ⟨hch_v l₀ 0, (G.mem_neighborFinset _ _).mpr (hch_adj l₀ 0)⟩
          have hm2 : ch l₀ 1 ∈ ((G.neighborFinset (nb l₀)).erase v).erase (ch l₀ 0) :=
            mem_erase.mpr ⟨(hch_ne l₀).symm, mem_erase.mpr ⟨hch_v l₀ 1,
              (G.mem_neighborFinset _ _).mpr (hch_adj l₀ 1)⟩⟩
          rw [card_erase_of_mem hm2, card_erase_of_mem hm1, card_erase_of_mem hm0,
            G.card_neighborFinset_eq_degree, hreg (nb l₀)] at h1
          have hinj' : S.card = (W.filter (fun p => G.Adj (nb l₀) (ch p.1 p.2))).card :=
            card_image_of_injOn (fun p hp q hq h => hW_inj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 h)
          omega
        refine win_from_W l₀ r₀ W ?_ ?_ ?_ hW_inj (by omega)
        · intro p hp; simp only [W, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [hil0, hjl0, hkl0]
        · intro p hp; simp only [W, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact fun h => (hadj_cross r₀).2.1 h.symm
          · exact fun h => (hadj_cross r₀).2.1 h.symm
          · exact fun h => (hadj_cross r₀).2.2.2 h.symm
          · exact fun h => hnk_lr0 h.symm
          · exact fun h => hnk_lr0 h.symm
        · intro p hp; simp only [W, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact ((hdisj_kl r₀).2.1 t₀).symm
          · exact ((hdisj_kl r₀).2.1 t₁).symm
          · exact ((hdisj_kl r₀).2.2.2 s₁).symm
          · exact (hshare_kl 0 r₀).symm
          · exact (hshare_kl 1 r₀).symm
  · -- CASE 1: all 8 vertices ch i t are pairwise distinct!
    push Not at hshare
    have hch_inj : Function.Injective (fun p : Fin 4 × Fin 2 => ch p.1 p.2) := by
      rintro ⟨i, t⟩ ⟨j, s⟩ h
      by_cases hij : i = j
      · subst hij
        have : t = s := by
          fin_cases t <;> fin_cases s
          · rfl
          · exact False.elim (hch_ne i h)
          · exact False.elim (hch_ne i h.symm)
          · rfl
        rw [this]
      · exact False.elim (hshare i j t s hij h)
    -- For each j : Fin 4, nb j has at most ONE neighbor outside {v, ch j 0, ch j 1}
    let badPair : Finset (Fin 4 × Fin 2) :=
      (univ : Finset (Fin 4 × Fin 2)).filter (fun p => ∃ j : Fin 4, j ≠ p.1 ∧ G.Adj (nb j) (ch p.1 p.2))
    have hbad_card : badPair.card ≤ 4 := by
      have hsub : badPair ⊆ (univ : Finset (Fin 4)).biUnion
          (fun j => (univ : Finset (Fin 4 × Fin 2)).filter (fun p => j ≠ p.1 ∧ G.Adj (nb j) (ch p.1 p.2))) := by
        intro p hp; obtain ⟨j, hjne, hadj⟩ := (mem_filter.mp hp).2
        exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ p, hjne, hadj⟩⟩
      have heach : ∀ j ∈ (univ : Finset (Fin 4)),
          ((univ : Finset (Fin 4 × Fin 2)).filter (fun p => j ≠ p.1 ∧ G.Adj (nb j) (ch p.1 p.2))).card ≤ 1 := by
        intro j _
        let S := ((univ : Finset (Fin 4 × Fin 2)).filter (fun p => j ≠ p.1 ∧ G.Adj (nb j) (ch p.1 p.2))).image
          (fun p => ch p.1 p.2)
        have hsubS : S ⊆ (((G.neighborFinset (nb j)).erase v).erase (ch j 0)).erase (ch j 1) := by
          intro z hz; obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
          obtain ⟨_, hjne, hadj⟩ := mem_filter.mp hp
          exact mem_erase.mpr ⟨fun h => hjne (congrArg Prod.fst (@hch_inj p (j, 1) h)).symm,
            mem_erase.mpr ⟨fun h => hjne (congrArg Prod.fst (@hch_inj p (j, 0) h)).symm,
              mem_erase.mpr ⟨hch_v p.1 p.2, (G.mem_neighborFinset _ _).mpr hadj⟩⟩⟩
        have h1 := card_le_card hsubS
        have hm0 : v ∈ G.neighborFinset (nb j) := (G.mem_neighborFinset _ _).mpr (hnb_adj j).symm
        have hm1 : ch j 0 ∈ (G.neighborFinset (nb j)).erase v :=
          mem_erase.mpr ⟨hch_v j 0, (G.mem_neighborFinset _ _).mpr (hch_adj j 0)⟩
        have hm2 : ch j 1 ∈ ((G.neighborFinset (nb j)).erase v).erase (ch j 0) :=
          mem_erase.mpr ⟨(hch_ne j).symm, mem_erase.mpr ⟨hch_v j 1,
            (G.mem_neighborFinset _ _).mpr (hch_adj j 1)⟩⟩
        rw [card_erase_of_mem hm2, card_erase_of_mem hm1, card_erase_of_mem hm0,
          G.card_neighborFinset_eq_degree, hreg (nb j)] at h1
        have h2 : S.card = ((univ : Finset (Fin 4 × Fin 2)).filter
            (fun p => j ≠ p.1 ∧ G.Adj (nb j) (ch p.1 p.2))).card :=
          card_image_of_injective _ hch_inj
        omega
      have hbi := card_biUnion_le_card_mul (univ : Finset (Fin 4)) _ 1 heach
      have := card_le_card hsub
      simp only [card_univ, Fintype.card_fin] at hbi
      omega
    have hlt : badPair.card < (univ : Finset (Fin 4 × Fin 2)).card := by
      have : (univ : Finset (Fin 4 × Fin 2)).card = 8 := by decide
      omega
    obtain ⟨⟨i₀, t₀⟩, _, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hnadj_other : ∀ j : Fin 4, j ≠ i₀ → ¬ G.Adj (nb j) (ch i₀ t₀) := fun j hj hadj =>
      hgood (mem_filter.mpr ⟨mem_univ _, ⟨j, hj, hadj⟩⟩)
    let W : Finset (Fin 4 × Fin 2) := (univ : Finset (Fin 4 × Fin 2)).filter (fun p => p.1 ≠ i₀)
    have hW_card : W.card = 6 := by
      fin_cases i₀ <;> decide
    have hB1_le1 : (W.filter (fun p => G.Adj (nb i₀) (ch p.1 p.2))).card ≤ 1 := by
      let S := (W.filter (fun p => G.Adj (nb i₀) (ch p.1 p.2))).image (fun p => ch p.1 p.2)
      have hsubS : S ⊆ (((G.neighborFinset (nb i₀)).erase v).erase (ch i₀ 0)).erase (ch i₀ 1) := by
        intro z hz; obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        obtain ⟨hpW, hadj⟩ := mem_filter.mp hp
        have hpi : p.1 ≠ i₀ := (mem_filter.mp hpW).2
        exact mem_erase.mpr ⟨fun h => hpi (congrArg Prod.fst (@hch_inj p (i₀, 1) h)),
          mem_erase.mpr ⟨fun h => hpi (congrArg Prod.fst (@hch_inj p (i₀, 0) h)),
            mem_erase.mpr ⟨hch_v p.1 p.2, (G.mem_neighborFinset _ _).mpr hadj⟩⟩⟩
      have h1 := card_le_card hsubS
      have hm0 : v ∈ G.neighborFinset (nb i₀) := (G.mem_neighborFinset _ _).mpr (hnb_adj i₀).symm
      have hm1 : ch i₀ 0 ∈ (G.neighborFinset (nb i₀)).erase v :=
        mem_erase.mpr ⟨hch_v i₀ 0, (G.mem_neighborFinset _ _).mpr (hch_adj i₀ 0)⟩
      have hm2 : ch i₀ 1 ∈ ((G.neighborFinset (nb i₀)).erase v).erase (ch i₀ 0) :=
        mem_erase.mpr ⟨(hch_ne i₀).symm, mem_erase.mpr ⟨hch_v i₀ 1,
          (G.mem_neighborFinset _ _).mpr (hch_adj i₀ 1)⟩⟩
      rw [card_erase_of_mem hm2, card_erase_of_mem hm1, card_erase_of_mem hm0,
        G.card_neighborFinset_eq_degree, hreg (nb i₀)] at h1
      have h2 : S.card = (W.filter (fun p => G.Adj (nb i₀) (ch p.1 p.2))).card :=
        card_image_of_injective _ hch_inj
      omega
    refine win_from_W i₀ t₀ W (fun p hp => (mem_filter.mp hp).2)
      (fun p hp h => hnadj_other p.1 (mem_filter.mp hp).2 h.symm)
      (fun p hp h => (mem_filter.mp hp).2 (congrArg Prod.fst (@hch_inj (i₀, t₀) p h)).symm)
      (fun p _ q _ h => hch_inj h) (by omega)

/-! ### Section 6: `3pairs`, girth ≥ 5 conclusion, and main theorem -/

lemma hasPacking_of_3pairs {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    {v : V} {M : Finset (Sym2 V)}
    (hMG : ∀ e ∈ M, e ∈ G.edgeFinset)
    (hMm : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y)
    (hMcov : ∀ x : V, x ≠ v → ∃ y : V, s(x, y) ∈ M)
    {e₁ e₂ e₃ : Sym2 V}
    (he1T : e₁ ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M)
    (he2T : e₂ ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M)
    (he3T : e₃ ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M)
    (he1nb : ∃ y ∈ G.neighborFinset v, y ∈ e₁)
    (he2nb : ∃ y ∈ G.neighborFinset v, y ∈ e₂)
    (he3nb : ∃ y ∈ G.neighborFinset v, y ∈ e₃)
    (h12 : apart G e₁ e₂) (h13 : apart G e₁ e₃) (h23 : apart G e₂ e₃) :
    HasPacking G 1 17 := by
  have hne12 : e₁ ≠ e₂ := fun h => by subst h; obtain ⟨y, _, hy⟩ := he1nb; exact (h12 y hy y hy).1 rfl
  have hne13 : e₁ ≠ e₃ := fun h => by subst h; obtain ⟨y, _, hy⟩ := he1nb; exact (h13 y hy y hy).1 rfl
  have hne23 : e₂ ≠ e₃ := fun h => by subst h; obtain ⟨y, _, hy⟩ := he2nb; exact (h23 y hy y hy).1 rfl
  let F : Finset (Sym2 V) := {e₁, e₂, e₃}
  have hFcard : F.card = 3 := by
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
  have hFne : F.Nonempty := ⟨e₁, by simp [F]⟩
  obtain ⟨col, hcol, _, hF_bound⟩ := color_T0_with_F hconn hreg hMG hMcov F
    (by intro e he; simp only [F, mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption)
    (by
      intro x hx y hy hxy
      simp only [F, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact h12
      · exact h13
      · exact flip_apart h12
      · exact False.elim (hxy rfl)
      · exact h23
      · exact flip_apart h13
      · exact flip_apart h23
      · exact False.elim (hxy rfl))
    (by intro e he; simp only [F, mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption)
  have hred : ∀ x, G.Adj v x →
      ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).image col).card + 2 ≤
      (((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).card := by
    intro x hvx; have := hF_bound hFne x hvx; omega
  have hNv : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hN⟩ := extract_four hNv
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (by rw [hN]; simp)
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (by rw [hN]; simp)
  have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp (by rw [hN]; simp)
  have hvd : G.Adj v d := (G.mem_neighborFinset v d).mp (by rw [hN]; simp)
  by_cases hvM : ∀ y, s(v, y) ∉ M
  · have hbound : ∀ x, G.Adj v x →
        ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).image col).card ≤ 13 := by
      intro x hvx
      have hb := T0_bad_bound hreg hMG hMm hMcov hvx (hvM x) ∅ (fun _ h => False.elim (notMem_empty _ h))
      have hr := hred x hvx
      rw [if_pos hvM, card_empty, add_zero] at hb
      split_ifs at hb <;> omega
    exact finish_star_four hMm hvM hN hab hac had hbc hbd hcd hcol
      ((hbound a hva).trans (by omega)) ((hbound b hvb).trans (by omega))
      ((hbound c hvc).trans (by omega)) (hbound d hvd)
  · push Not at hvM
    obtain ⟨u, huM⟩ := hvM
    have hvu : G.Adj v u := SimpleGraph.mem_edgeFinset.mp (hMG _ huM)
    have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
    rw [hN] at huN
    have hvnotall : ¬ ∀ y, s(v, y) ∉ M := fun h => h u huM
    have do_even : ∀ m x₁ x₂ x₃, s(v, m) ∈ M → G.neighborFinset v = {m, x₁, x₂, x₃} →
        m ≠ x₁ → m ≠ x₂ → m ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → HasPacking G 1 17 := by
      intro m x₁ x₂ x₃ hmM hNm hm1 hm2 hm3 h12' h13' h23'
      have hx1 : G.Adj v x₁ := (G.mem_neighborFinset v x₁).mp (by rw [hNm]; simp)
      have hx2 : G.Adj v x₂ := (G.mem_neighborFinset v x₂).mp (by rw [hNm]; simp)
      have hx3 : G.Adj v x₃ := (G.mem_neighborFinset v x₃).mp (by rw [hNm]; simp)
      have hbound : ∀ x, G.Adj v x → m ≠ x →
          ((((G.edgeFinset.filter (fun e => v ∉ e)) \ M).filter (fun f => ¬ apart G s(v, x) f)).image col).card ≤ 14 := by
        intro x hvx hmx
        have hb := T0_bad_bound hreg hMG hMm hMcov hvx (matching_not_other hMm hmx hmM) ∅
          (fun _ h => False.elim (notMem_empty _ h))
        have hr := hred x hvx
        rw [if_neg hvnotall, card_empty, add_zero] at hb
        split_ifs at hb <;> omega
      exact finish_star_three hMm hmM hNm h12' h13' h23' hcol
        ((hbound x₁ hx1 hm1).trans (by omega)) ((hbound x₂ hx2 hm2).trans (by omega))
        (hbound x₃ hx3 hm3)
    simp only [mem_insert, mem_singleton] at huN
    rcases huN with hu | hu | hu | hu
    · exact do_even a b c d (hu ▸ huM) hN hab hac had hbc hbd hcd
    · exact do_even b a c d (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hab.symm hbc hbd hac had hcd
    · exact do_even c a b d (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hac.symm hbc.symm hcd hab had hbd
    · exact do_even d a b c (hu ▸ huM) (by rw [hN]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) had.symm hbd.symm hcd.symm hab hac hbc

lemma hasPacking_of_girth5 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Preconnected) (hreg : ∀ x : V, G.degree x = 4)
    (hcut3 : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cutEdges G A).card)
    (hnoC3 : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hnoC4 : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (v : V) : HasPacking G 1 17 := by
  obtain ⟨M, hMG, hMm, hMcov⟩ := exists_good_matching hconn hreg hcut3 v
  have hNv : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨a0, b0, c0, d0, hab0, hac0, had0, hbc0, hbd0, hcd0, hN0⟩ := extract_four hNv
  let nb : Fin 4 → V := fun | 0 => a0 | 1 => b0 | 2 => c0 | 3 => d0
  have hnb_inj : Function.Injective nb := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [nb] at h ⊢
    · exact False.elim (hab0 h)
    · exact False.elim (hac0 h)
    · exact False.elim (had0 h)
    · exact False.elim (hab0 h.symm)
    · exact False.elim (hbc0 h)
    · exact False.elim (hbd0 h)
    · exact False.elim (hac0 h.symm)
    · exact False.elim (hbc0 h.symm)
    · exact False.elim (hcd0 h)
    · exact False.elim (had0 h.symm)
    · exact False.elim (hbd0 h.symm)
    · exact False.elim (hcd0 h.symm)
  have hnb_adj : ∀ i : Fin 4, G.Adj v (nb i) := by
    intro i; fin_cases i
    · exact (G.mem_neighborFinset v a0).mp (by rw [hN0]; simp)
    · exact (G.mem_neighborFinset v b0).mp (by rw [hN0]; simp)
    · exact (G.mem_neighborFinset v c0).mp (by rw [hN0]; simp)
    · exact (G.mem_neighborFinset v d0).mp (by rw [hN0]; simp)
  have hpick_all : ∀ i : Fin 4, ∃ p : Fin 2 → V,
      p 0 ≠ p 1 ∧ (∀ t, p t ≠ v) ∧ (∀ t, G.Adj (nb i) (p t)) ∧ (∀ t, s(nb i, p t) ∉ M) := by
    intro i
    obtain ⟨x₁, x₂, hne, h1v, h2v, ha1, ha2, hm1, hm2⟩ := extract_two_nonM hreg hMm (hnb_adj i)
    refine ⟨fun | 0 => x₁ | 1 => x₂, hne, ?_, ?_, ?_⟩
    · intro t; fin_cases t <;> assumption
    · intro t; fin_cases t <;> assumption
    · intro t; fin_cases t <;> assumption
  choose ch hch_ne hch_v hch_adj hch_nM using hpick_all
  have hnb_nadj : ∀ i j, ¬ G.Adj (nb i) (nb j) := fun i j h =>
    hnoC3 v (nb i) (nb j) (hnb_adj i) h (hnb_adj j)
  have hch_not_nb : ∀ i t j, ch i t ≠ nb j := fun i t j h =>
    hnoC3 v (nb i) (nb j) (hnb_adj i) (h ▸ hch_adj i t) (hnb_adj j)
  have hch_nadj_nb : ∀ i t j, j ≠ i → ¬ G.Adj (ch i t) (nb j) := fun i t j hji hadj =>
    hnoC4 v (nb i) (ch i t) (nb j) (hch_v i t).symm (fun h => hji (hnb_inj h.symm))
      (hnb_adj i) (hch_adj i t) hadj (hnb_adj j).symm
  have hch_inj : Function.Injective (fun p : Fin 4 × Fin 2 => ch p.1 p.2) := by
    rintro ⟨i, t⟩ ⟨j, s⟩ h
    by_cases hij : i = j
    · subst hij
      have : t = s := by
        fin_cases t <;> fin_cases s
        · rfl
        · exact False.elim (hch_ne i h)
        · exact False.elim (hch_ne i h.symm)
        · rfl
      rw [this]
    · exact False.elim (hch_nadj_nb i t j (Ne.symm hij) (by dsimp at h; rw [h]; exact (hch_adj j s).symm))
  have hch_same_nadj : ∀ i t s, ¬ G.Adj (ch i t) (ch i s) := fun i t s hadj =>
    hnoC3 (nb i) (ch i t) (ch i s) (hch_adj i t) hadj (hch_adj i s)
  -- For i ≠ j, apart G s(nb i, ch i t) s(nb j, ch j s) follows from ¬ G.Adj (ch i t) (ch j s)!
  have apart_of_nadj : ∀ i t j s, i ≠ j → ¬ G.Adj (ch i t) (ch j s) →
      apart G s(nb i, ch i t) s(nb j, ch j s) := by
    intro i t j s hij hnadj x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact ⟨fun h => hij (hnb_inj h), hnb_nadj i j⟩
    · exact ⟨(hch_not_nb j s i).symm, fun h => hch_nadj_nb j s i hij h.symm⟩
    · exact ⟨hch_not_nb i t j, hch_nadj_nb i t j hij.symm⟩
    · exact ⟨fun h => hij (congrArg Prod.fst (hch_inj (a₁ := (i, t)) (a₂ := (j, s)) h)), hnadj⟩
  have win3 : ∀ (i j k : Fin 4) (ti tj tk : Fin 2), i ≠ j → i ≠ k → j ≠ k →
      ¬ G.Adj (ch i ti) (ch j tj) → ¬ G.Adj (ch i ti) (ch k tk) → ¬ G.Adj (ch j tj) (ch k tk) →
      HasPacking G 1 17 := by
    intro i j k ti tj tk hij hik hjk h12 h13 h23
    have mT : ∀ (a : Fin 4) (ta : Fin 2),
        s(nb a, ch a ta) ∈ (G.edgeFinset.filter (fun e => v ∉ e)) \ M := fun a ta =>
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hch_adj a ta),
        by simp [(hnb_adj a).ne, (hch_v a ta).symm]⟩, hch_nM a ta⟩
    have mN : ∀ (a : Fin 4) (ta : Fin 2), ∃ y ∈ G.neighborFinset v, y ∈ s(nb a, ch a ta) :=
      fun a ta => ⟨nb a, (G.mem_neighborFinset v (nb a)).mpr (hnb_adj a), Sym2.mem_mk_left _ _⟩
    exact hasPacking_of_3pairs hconn hreg hMG hMm hMcov (mT i ti) (mT j tj) (mT k tk)
      (mN i ti) (mN j tj) (mN k tk)
      (apart_of_nadj i ti j tj hij h12) (apart_of_nadj i ti k tk hik h13)
      (apart_of_nadj j tj k tk hjk h23)
  -- Subcase A: some p = (i, t) has ≥ 2 neighbors in V₀
  let N0 : Fin 4 × Fin 2 → Finset (Fin 4 × Fin 2) := fun p =>
    (univ : Finset (Fin 4 × Fin 2)).filter (fun q => G.Adj (ch p.1 p.2) (ch q.1 q.2))
  by_cases hdeg2 : ∃ p : Fin 4 × Fin 2, 2 ≤ (N0 p).card
  · obtain ⟨⟨i, t⟩, h2⟩ := hdeg2
    obtain ⟨⟨j, tj⟩, ⟨k, tk⟩, hjk_pair, hj_mem, hk_mem⟩ := extract_two h2
    have hij_adj : G.Adj (ch i t) (ch j tj) := (mem_filter.mp hj_mem).2
    have hik_adj : G.Adj (ch i t) (ch k tk) := (mem_filter.mp hk_mem).2
    have hij : i ≠ j := fun h => hch_same_nadj i t tj (h ▸ hij_adj)
    have hik : i ≠ k := fun h => hch_same_nadj i t tk (h ▸ hik_adj)
    have hjk : j ≠ k := by
      intro h; subst h
      have htne : tj ≠ tk := fun h' => hjk_pair (by rw [h'])
      exact hnoC4 (nb j) (ch j tj) (ch i t) (ch j tk)
        (hch_not_nb i t j).symm (fun h' => htne (congrArg Prod.snd (hch_inj (a₁ := (j, tj)) (a₂ := (j, tk)) h')))
        (hch_adj j tj) hij_adj.symm hik_adj (hch_adj j tk).symm
    let t' : Fin 2 := 1 - t
    have htt' : ch i t ≠ ch i t' := by fin_cases t <;> simp [t', hch_ne i, Ne.symm]
    have h12 : ¬ G.Adj (ch i t') (ch j tj) := fun hadj =>
      hnoC4 (nb i) (ch i t) (ch j tj) (ch i t')
        (hch_not_nb j tj i).symm htt' (hch_adj i t) hij_adj hadj.symm (hch_adj i t').symm
    have h13 : ¬ G.Adj (ch i t') (ch k tk) := fun hadj =>
      hnoC4 (nb i) (ch i t) (ch k tk) (ch i t')
        (hch_not_nb k tk i).symm htt' (hch_adj i t) hik_adj hadj.symm (hch_adj i t').symm
    have h23 : ¬ G.Adj (ch j tj) (ch k tk) := fun hadj =>
      hnoC3 (ch i t) (ch j tj) (ch k tk) hij_adj hadj hik_adj
    exact win3 i j k t' tj tk hij hik hjk h12 h13 h23
  · -- Subcase B: every vertex in V₀ has ≤ 1 neighbor in V₀!
    push Not at hdeg2
    have hle1 : ∀ p, (N0 p).card ≤ 1 := fun p => Nat.lt_succ_iff.mp (hdeg2 p)
    -- Pick tb : Fin 2 such that ¬ G.Adj (ch 0 0) (ch 1 tb)
    have hex_b : ∃ tb : Fin 2, ¬ G.Adj (ch 0 0) (ch 1 tb) := by
      by_contra hall; push Not at hall
      have hsub : ({(1, 0), (1, 1)} : Finset (Fin 4 × Fin 2)) ⊆ N0 (0, 0) := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, hall _⟩
      have h2 : ({(1, 0), (1, 1)} : Finset (Fin 4 × Fin 2)).card = 2 := by decide
      have := card_le_card hsub; have := hle1 (0, 0); omega
    obtain ⟨tb, h01⟩ := hex_b
    -- Pick q ∈ {(2, 0), (2, 1), (3, 0), (3, 1)} not in N0 (0, 0) ∪ N0 (1, tb) (card ≤ 2 < 4)
    let Scd : Finset (Fin 4 × Fin 2) := {(2, 0), (2, 1), (3, 0), (3, 1)}
    have hScd_card : Scd.card = 4 := by decide
    have hlt : (N0 (0, 0) ∪ N0 (1, tb)).card < Scd.card := by
      have := card_union_le (N0 (0, 0)) (N0 (1, tb))
      have := hle1 (0, 0); have := hle1 (1, tb); omega
    obtain ⟨⟨k, tk⟩, hkS, hkNot⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hk0 : (0 : Fin 4) ≠ k := by
      simp only [Scd, mem_insert, mem_singleton] at hkS
      rcases hkS with h | h | h | h <;> cases h <;> decide
    have hk1 : (1 : Fin 4) ≠ k := by
      simp only [Scd, mem_insert, mem_singleton] at hkS
      rcases hkS with h | h | h | h <;> cases h <;> decide
    have h0k : ¬ G.Adj (ch 0 0) (ch k tk) := fun h =>
      hkNot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have h1k : ¬ G.Adj (ch 1 tb) (ch k tk) := fun h =>
      hkNot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact win3 0 1 k 0 tb tk (by decide) hk0 hk1 h01 h0k h1k

private lemma maxDegree_le_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) {k : ℕ} (h : G.maxDegree ≤ k) : H.maxDegree ≤ k := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro w
  have heq : H.degree w = G.degree (φ.symm w) := by
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => φ.symm y) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact φ.symm.map_rel_iff.mpr hy
    · intro y₁ _ y₂ _ h'; exact φ.symm.injective h'
    · intro x hx
      refine ⟨φ x, ?_, φ.symm_apply_apply x⟩
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      have := φ.map_rel_iff.mpr hx
      rwa [φ.apply_symm_apply] at this
  rw [heq]
  exact (G.degree_le_maxDegree _).trans h

theorem main_fin : ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.maxDegree ≤ 4 → HasPacking G 1 17 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    have ih_vert : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W < n → H.maxDegree ≤ 4 → HasPacking H 1 17 := by
      intro W _ H _ hcard hmax
      classical
      let e := Fintype.equivFin W
      let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
      let φ : H ≃g H' := { toEquiv := e, map_rel_iff' := by intro x y; simp [H'] }
      have hmax' : H'.maxDegree ≤ 4 := maxDegree_le_of_iso φ hmax
      exact hasPacking_of_iso φ (ih_n (Fintype.card W) hcard H' hmax')
    suffices h_inner : ∀ k : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        n * n - G.edgeFinset.card ≤ k → G.maxDegree ≤ 4 → HasPacking G 1 17 from
      fun G _ hd => h_inner (n * n - G.edgeFinset.card) G le_rfl hd
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih_k =>
      intro G _ hk hd
      by_contra hno
      have hn9 : 9 ≤ n := by
        by_contra hle; push Not at hle
        exact hno (hasPacking_of_card_le_eight (by rw [Fintype.card_fin]; omega) hd)
      have hih_edge : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          G.edgeFinset.card < H.edgeFinset.card → H.maxDegree ≤ 4 → HasPacking H 1 17 := by
        intro H _ hlt hmaxH
        have hleE : H.edgeFinset.card ≤ n * n := by
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hle4 : ∑ v : Fin n, H.degree v ≤ ∑ _v : Fin n, 4 :=
            Finset.sum_le_sum (fun v _ => (H.degree_le_maxDegree v).trans hmaxH)
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle4
          have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          omega
        exact ih_k (n * n - H.edgeFinset.card) (by omega) H le_rfl hmaxH
      have hmin3 : ∀ v : Fin n, 3 ≤ G.degree v := by
        intro v; by_contra hlt; push Not at hlt
        exact hno (hasPacking_of_deg_le_two hd
          (fun H _ hc hmax => ih_vert H (by rwa [Fintype.card_fin] at hc) hmax)
          v (Nat.le_of_lt_succ hlt))
      have hcut3 : ∀ A : Finset (Fin n), A.Nonempty → Aᶜ.Nonempty → 3 ≤ (cutEdges G A).card := by
        intro A hA hAc; by_contra hlt; push Not at hlt
        have hle2 : (cutEdges G A).card ≤ 2 := Nat.le_of_lt_succ hlt
        interval_cases hc : (cutEdges G A).card
        · exact hno (hasPacking_of_cut_zero hd
            (fun H _ hc' hmax => ih_vert H (by rwa [Fintype.card_fin] at hc') hmax)
            A hA hAc (card_eq_zero.mp hc))
        · exact hno (hasPacking_of_cut_one hd hmin3
            (fun H _ hc' hmax => ih_vert H (by rwa [Fintype.card_fin] at hc') hmax)
            A hc)
        · exact hno (hasPacking_of_cut_two hd hmin3
            (fun H _ hc' hmax => ih_vert H (by rwa [Fintype.card_fin] at hc') hmax)
            A hc)
      have hconn : G.Preconnected := preconnected_of_cut_nonempty
        (fun A hA hAc => card_pos.mp (by have := hcut3 A hA hAc; omega))
      have hno33 : ∀ u v : Fin n, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3 := by
        intro u v huv hdu hdv
        exact hno (hasPacking_of_adj_deg_three hd
          (fun H _ hc' hmax => ih_vert H (by rwa [Fintype.card_fin] at hc') hmax)
          u v huv hdu hdv)
      have hreg : ∀ v : Fin n, G.degree v = 4 := by
        intro v
        have h1 := hmin3 v
        have h2 := (G.degree_le_maxDegree v).trans hd
        by_contra hne4
        have h3 : G.degree v = 3 := by omega
        exact hno (hasPacking_of_exists_deg_three hd hmin3 hno33 hih_edge v h3)
      have hnoC3 : ∀ x y z : Fin n, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
        intro x y z hxy hyz hxz
        exact hno (hasPacking_of_triangle hconn hreg hcut3 x y z hxy hxz hyz)
      have hnoK23 : ∀ v w a b c : Fin n, v ≠ w → a ≠ b → a ≠ c → b ≠ c →
          G.Adj v a → G.Adj v b → G.Adj v c → G.Adj w a → G.Adj w b → ¬ G.Adj w c := by
        intro v w a b c hvw hab hac hbc hva hvb hvc hwa hwb hwc
        exact hno (hasPacking_of_K23 hconn hreg hcut3 v w a b c hvw hab hac hbc hva hvb hvc hwa hwb hwc)
      have hnoC4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
          G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a := by
        intro a b c d hac hbd hab hbc hcd hda
        exact hno (hasPacking_of_four_cycle hconn hreg hcut3 hnoC3 hnoK23
          a b d c hbd hac hab hda.symm hbc.symm hcd)
      exact hno (hasPacking_of_girth5 hconn hreg hcut3 hnoC3 hnoC4 ⟨0, by omega⟩)

theorem main_upper : 17 ∈ sufficient 1 := by
  intro V _ G _ hd
  classical
  let e := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let φ : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro x y; simp [G'] }
  have hd' : G'.maxDegree ≤ 4 := maxDegree_le_of_iso φ hd
  exact hasPacking_of_iso φ (main_fin (Fintype.card V) G' hd')

end PackingFour

theorem OMA.solution :
    type_of% @OMA.S_packing_edge_colourings_maximum_degree_four.main :=
  PackingFour.of_upper PackingFour.main_upper
