import OMAStatements.S_mo_413215
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_413215

open Topology

theorem isOpen_M_au : IsOpen ({M.a, M.u} : Set M) := .basic _ (by simp)
theorem isOpen_M_vb : IsOpen ({M.v, M.b} : Set M) := .basic _ (by simp)
theorem isOpen_M_uxv : IsOpen ({M.u, M.x, M.v} : Set M) := .basic _ (by simp)
theorem isOpen_L_c : IsOpen ({Lambda.center} : Set Lambda) := .basic _ (by simp)
theorem isClosed_L_a : IsClosed ({Lambda.a} : Set Lambda) :=
  ⟨.basic _ <| .inr <| .inr <| Set.ext fun t => by cases t <;> simp⟩
theorem isClosed_L_b : IsClosed ({Lambda.b} : Set Lambda) :=
  ⟨.basic _ <| .inr <| .inl <| Set.ext fun t => by cases t <;> simp⟩

open Classical in
noncomputable def liftf {B : Type} (f : B → Lambda) (U V : Set B) (z : B) : M :=
  if f z = .a then .a else if f z = .b then .b else if z ∈ U then .u else if z ∈ V then .v else .x

theorem liftf_coll {B : Type} (f : B → Lambda) (U V : Set B) : collapse ∘ liftf f U V = f := by
  funext z
  cases h : f z <;> simp [liftf, h, collapse] <;> split_ifs <;> rfl

theorem liftf_cont {B : Type} [TopologicalSpace B] (f : B → Lambda) (hf : Continuous f)
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hUb : ∀ z ∈ U, f z ≠ .b) (hVa : ∀ z ∈ V, f z ≠ .a)
    (haU : ∀ z, f z = .a → z ∈ U) (hbV : ∀ z, f z = .b → z ∈ V) :
    Continuous (liftf f U V) := by
  have hc := isOpen_L_c.preimage hf
  rw [continuous_generateFrom_iff]
  rintro s (rfl|rfl|rfl|rfl|rfl) <;>
    [convert hU.inter hc using 1; convert hV.inter hc using 1; convert hU using 1;
      convert hV using 1; convert hc using 1]
  all_goals
    ext z
    have := hUb z; have := hVa z; have := haU z; have := hbV z
    have := hUV.notMem_of_mem_left (a := z)
    by_cases z ∈ U <;> by_cases z ∈ V <;> cases h : f z <;> simp_all [liftf]

theorem lift_imp {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (i : A → B) (hi : Continuous i) (h : LiftProperty i collapse) :
    IsClosedEmbedding i := by
  have key : ∀ U V : Set A, IsOpen U → IsOpen V → Disjoint U V →
      ∃ l : B → M, Continuous l ∧ ∀ p, l (i p) = liftf (fun _ => .center) U V p := by
    intro U V hU hV hUV
    obtain ⟨l, hl, e, -⟩ := h _ _ (liftf_cont (fun _ => .center) continuous_const U V hU hV hUV
      (fun _ _ => nofun) (fun _ _ => nofun) nofun nofun) continuous_const (liftf_coll _ U V)
    exact ⟨l, hl, congrFun e⟩
  have hinj : Function.Injective i := by
    intro x y e
    by_contra hne
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hne
    obtain ⟨l, -, hl⟩ := key U V hU hV hUV
    have := congrArg l e
    simp [hl, liftf, hx, hy, Set.disjoint_right.1 hUV hy] at this
  have hind : IsInducing i := ⟨le_antisymm hi.le_induced fun s hs => by
    obtain ⟨l, hl, e⟩ := key s ∅ hs isOpen_empty (Set.disjoint_empty _)
    exact ⟨_, hl.isOpen_preimage {M.u} (.basic _ (by simp)), by ext; simp [e, liftf]⟩⟩
  refine ⟨⟨hind, hinj⟩, isClosed_of_closure_subset fun y hy => by_contra fun hn => ?_⟩
  classical
  let f : B → Lambda := fun z => if z = y then .a else .center
  have hf : Continuous f := by
    rw [continuous_generateFrom_iff]
    rintro s (rfl|rfl|rfl) <;>
      [convert isOpen_ne (x := y); convert isOpen_univ; convert isOpen_ne (x := y)] <;>
      ext z <;> by_cases e : z = y <;> simp [f, e]
  obtain ⟨l, hl, e1, e2⟩ := h (fun _ => .x) f continuous_const hf
    (funext fun p => (if_neg fun e => hn ⟨p, e⟩).symm)
  have ha : collapse (l y) = .a := (congrFun e2 y).trans (if_pos rfl)
  obtain ⟨_, hz, p, rfl⟩ := mem_closure_iff.1 hy _ (hl.isOpen_preimage _ isOpen_M_au)
    (show l y ∈ ({M.a, M.u} : Set M) by cases e : l y <;> simp_all [collapse])
  simp [show l (i p) = .x from congrFun e1 p] at hz

theorem imp_lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompletelyNormalSpace B] (i : A → B) (hi : IsClosedEmbedding i) :
    LiftProperty i collapse := by
  intro g f hg hf hcomm
  have hc : ∀ p, f (i p) = collapse (g p) := fun p => (congrFun hcomm p).symm
  let K := f ⁻¹' {.a} ∪ i '' (g ⁻¹' {M.v, M.b}ᶜ)
  let L := f ⁻¹' {.b} ∪ i '' (g ⁻¹' {M.a, M.u}ᶜ)
  have hK : IsClosed K := (isClosed_L_a.preimage hf).union
    (hi.isClosedMap _ (isOpen_M_vb.isClosed_compl.preimage hg))
  have hL : IsClosed L := (isClosed_L_b.preimage hf).union
    (hi.isClosedMap _ (isOpen_M_au.isClosed_compl.preimage hg))
  obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ := separatedNhds_iff_disjoint.2 (completely_normal
    (Disjoint.mono_left (closure_minimal Set.sdiff_subset hK) disjoint_sdiff_self_right)
    (Disjoint.mono_right (closure_minimal Set.sdiff_subset hL) disjoint_sdiff_self_left) :
      Disjoint (𝓝ˢ (K \ L)) (𝓝ˢ (L \ K)))
  have nL : ∀ z ∈ L, f z ≠ .a := by
    rintro _ (e|⟨p, hp, rfl⟩) e'
    · simp_all
    · cases h : g p <;> simp_all [collapse]
  have nK : ∀ z ∈ K, f z ≠ .b := by
    rintro _ (e|⟨p, hp, rfl⟩) e'
    · simp_all
    · cases h : g p <;> simp_all [collapse]
  refine ⟨liftf f (U \ L) (V \ K), liftf_cont f hf _ _ (hU.sdiff hL) (hV.sdiff hK)
    (hUV.mono Set.sdiff_subset Set.sdiff_subset) (fun z h e => h.2 (.inl e))
    (fun z h e => h.2 (.inl e)) (fun z e => ⟨hKU ⟨.inl e, (nL z · e)⟩, (nL z · e)⟩)
    (fun z e => ⟨hLV ⟨.inl e, (nK z · e)⟩, (nK z · e)⟩), ?_, liftf_coll f _ _⟩
  funext p
  have hu := @hKU (i p)
  have hv := @hLV (i p)
  cases e : g p <;> simp [K, L, liftf, hc, e, collapse, hi.injective.mem_set_image] at hu hv ⊢ <;>
    simp [*]

instance : DiscreteTopology TwoPoint := ⟨rfl⟩

theorem final_part : ¬ LiftProperty endInclusion projection := by
  intro h
  obtain ⟨l, hl, hli, -⟩ := h (fun z => if (z : ℝ) = 0 then .zero else .one) (fun _ => ())
    continuous_of_discreteTopology continuous_const rfl
  have e := (congrFun hli ⟨0, .inl rfl⟩).symm.trans
    ((PreconnectedSpace.constant inferInstance hl).trans (congrFun hli ⟨1, .inr rfl⟩))
  simp at e

theorem solution' : type_of% @OMA.S_mo_413215.main := by
  refine ⟨?_, fun A B _ _ _ _ _ i hi => ⟨lift_imp i hi, imp_lift i⟩,
    imp_lift _ (Set.toFinite _).isClosed.isClosedEmbedding_subtypeVal, final_part⟩
  rw [continuous_generateFrom_iff]
  rintro s (rfl|rfl|rfl) <;>
    [convert isOpen_M_uxv; convert isOpen_M_au.union isOpen_M_uxv;
      convert isOpen_M_vb.union isOpen_M_uxv] <;>
    ext t <;> cases t <;> simp [collapse]

end OMA.S_mo_413215

theorem OMA.solution : type_of% @OMA.S_mo_413215.main := OMA.S_mo_413215.solution'
