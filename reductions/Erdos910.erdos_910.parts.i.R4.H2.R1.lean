import OMAReductions.R_Erdos910_erdos_910_parts_i_R4
import Mathlib

/-!
# Compact separators in Cantor subspaces

Choose a continuum-sized subset of the binary sequence space containing no
uncountable closed set. In a putative counterexample, deleting its image
must disconnect the space. A closed separation then has a countable compact
overlap. This works inside any chosen embedded copy of the binary sequences.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R4_H2_R1

open Set Topology Function Cardinal

private abbrev SeqSpace := ℕ → Bool

private theorem seq_card : #SeqSpace = 𝔠 := by
  simp [SeqSpace, two_power_aleph0]

/-- Choose distinct representatives by well ordering the indices at their initial ordinal. -/
private theorem representatives {I : Type} (hI : #I ≤ 𝔠)
    (F : I → SeqSpace → SeqSpace) (hf : ∀ i, Injective (F i)) :
    ∃ g : I → SeqSpace, Injective g ∧ ∀ i, g i ∈ range (F i) := by
  classical
  obtain ⟨r, hr, ho⟩ := Cardinal.exists_ord_eq I
  have small (i : I) : #{j // r j i} < 𝔠 := by
    apply lt_of_lt_of_le _ hI
    rw [← Ordinal.card_typein (r := r), ← Cardinal.lt_ord, ho]
    exact Ordinal.typein_lt_type r i
  have fresh (i : I) (prev : ∀ j, r j i → SeqSpace) :
      ∃ z ∈ range (F i), ∀ j, ∀ h : r j i, z ≠ prev j h := by
    let p : {j // r j i} → SeqSpace := fun j => prev j.1 j.2
    by_contra! h
    have sub : range (F i) ⊆ range p := by
      intro z hz
      obtain ⟨j, hj, he⟩ := h z hz
      exact ⟨⟨j, hj⟩, he.symm⟩
    have bound := (Cardinal.mk_le_mk_of_subset sub).trans Cardinal.mk_range_le
    rw [← Cardinal.mk_congr (Equiv.ofInjective _ (hf i)), seq_card] at bound
    exact (small i).not_ge bound
  let step (i : I) (prev : ∀ j, r j i → SeqSpace) := (fresh i prev).choose
  have wf : WellFounded r := hr.wf
  let g : I → SeqSpace := wf.fix (C := fun _ => SeqSpace) step
  have spec (i : I) : g i ∈ range (F i) ∧ ∀ j, r j i → g i ≠ g j := by
    have eq : g i = step i (fun j _ => g j) := wf.fix_eq step i
    rw [eq]
    exact (fresh i (fun j _ => g j)).choose_spec
  refine ⟨g, ?_, fun i => (spec i).1⟩
  intro i j hij
  rcases trichotomous_of r i j with h | h | h
  · exact ((spec j).2 i h hij.symm).elim
  · exact h
  · exact ((spec i).2 j h hij).elim

private theorem thin_set :
    ∃ D : Set SeqSpace, 𝔠 ≤ #D ∧ ∀ K ⊆ D, IsClosed K → K.Countable := by
  classical
  let B := {f : C(SeqSpace, SeqSpace) // Injective f}
  let code (f : B) (i : ℕ) := f.val (TopologicalSpace.denseSeq SeqSpace i)
  have hinj : Injective code := by
    intro f g h
    apply Subtype.ext
    apply DFunLike.ext'
    exact (TopologicalSpace.denseRange_denseSeq SeqSpace).equalizer
      f.val.continuous g.val.continuous h
  have hb : #B ≤ 𝔠 := by
    calc
      _ ≤ #(ℕ → SeqSpace) := mk_le_of_injective hinj
      _ = 𝔠 := by rw [mk_arrow, lift_id, lift_id, seq_card, mk_nat, continuum_power_aleph0]
  have hi : #(SeqSpace × B) ≤ 𝔠 := by
    rw [mk_prod, lift_id, lift_id, seq_card]
    exact (mul_le_mul_right hb _).trans_eq (Cardinal.mul_eq_self aleph0_le_continuum)
  obtain ⟨g, hg, hm⟩ := representatives hi (fun p => p.2.val) (fun p => p.2.property)
  let one : B := ⟨ContinuousMap.id SeqSpace, injective_id⟩
  let mark (a : SeqSpace) : SeqSpace := fun i => Nat.casesOn i true a
  let f (a : SeqSpace) := g (mark a, one)
  have hf : Injective f := by
    intro a b he
    have e := congrArg Prod.fst (hg (show g (mark a, one) = g (mark b, one) from he))
    funext i
    exact congrFun e (i+1)
  refine ⟨range f, ?_, ?_⟩
  · rw [← mk_congr (Equiv.ofInjective _ hf), seq_card]
  intro K hk hc
  by_contra hunc
  let : MetricSpace SeqSpace := TopologicalSpace.metrizableSpaceMetric SeqSpace
  obtain ⟨u, hu, huc, hui⟩ := hc.exists_nat_bool_injection_of_not_countable hunc
  let b : B := ⟨⟨u, huc⟩, hui⟩
  obtain ⟨a, ha⟩ := hk (hu (hm (fun _ => false, b)))
  have he : mark a = fun _ => false := congrArg Prod.fst (hg ha)
  exact (by decide : true ≠ false) (congrFun he 0)

/-- An overlap of a closed separation of a dense complement is a closed
separator inside the deleted set. -/
private theorem shrink {X : Type} [TopologicalSpace X] {D : Set X}
    (hd : closure Dᶜ = Set.univ) (h : ¬ IsPreconnected Dᶜ) :
    ∃ K ⊆ D, IsClosed K ∧ ¬ IsPreconnected Kᶜ := by
  rw [isPreconnected_iff_subset_of_disjoint_closed] at h
  push Not at h
  obtain ⟨u, v, hu, hv, hcov, hdis, hnu, hnv⟩ := h
  refine ⟨u ∩ v, ?_, hu.inter hv, ?_⟩
  · intro x hx
    by_contra hxd
    exact (show x ∈ (∅ : Set X) from hdis ▸ (show x ∈ Dᶜ ∩ (u ∩ v) from ⟨hxd, hx⟩)).elim
  · have hfull := closure_minimal hcov (hu.union hv)
    rw [hd] at hfull
    have incl : Dᶜ ⊆ (u ∩ v)ᶜ := by
      intro x hx hmem
      have bad : x ∈ Dᶜ ∩ (u ∩ v) := ⟨hx, hmem⟩
      rw [hdis] at bad
      exact bad
    intro hc
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc u v hu hv
        (subset_univ _ |>.trans hfull) (compl_inter_self _) with hl | hr
    · exact hnu (incl.trans hl)
    · exact hnv (incl.trans hr)

/-- A large deletion with dense complement cannot preserve connectedness
if every nondegenerate connected subspace is a copy of the whole space. -/
private theorem disconnect {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hn : X.Nontrivial)
    (same : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    {D : Set X} (hc : 𝔠 ≤ #D) (hd : closure Dᶜ = Set.univ) :
    ¬ IsPreconnected Dᶜ := by
  classical
  intro h
  have : Nontrivial X := hn.coe_sort
  have hnt : (Dᶜ : Set X).Nontrivial := by
    by_contra! hs
    have ht := hs.closure
    rw [hd] at ht
    exact Set.nontrivial_univ.not_subsingleton ht
  let U (S : Set D) : Set X := Dᶜ ∪ Subtype.val '' S
  let Y (S : Set D) := (Subtype.val : X → EuclideanSpace ℝ (Fin n)) '' U S
  have copies (S : Set D) : Nonempty (X ≃ₜ Y S) := by
    have hU : (U S).Nontrivial := hnt.mono subset_union_left
    have hconn : IsConnected (U S) :=
      ⟨hU.nonempty, h.subset_closure subset_union_left (by rw [hd]; exact subset_univ _)⟩
    have hsub : Y S ⊆ X := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    obtain ⟨e⟩ := same _ hsub (hconn.image _ continuous_subtype_val.continuousOn)
      (hU.image Subtype.val_injective)
    exact ⟨e.symm⟩
  let e (S : Set D) := (copies S).some
  let f (S : Set D) : C(X, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => (e S x).val, continuous_subtype_val.comp (e S).continuous⟩
  have mem (S : Set D) (a : D) : a ∈ S ↔ a.val.val ∈ range (f S) := by
    constructor
    · intro ha
      let y : Y S := ⟨a.val.val, a.val, Or.inr ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨(e S).symm y, congrArg Subtype.val ((e S).apply_symm_apply y)⟩
    · rintro ⟨x, hx⟩
      have hy : a.val.val ∈ Y S := hx ▸ (show f S x ∈ Y S from (e S x).property)
      obtain ⟨b, hb, he⟩ := hy
      have he' : b = a.val := Subtype.ext he
      rw [he'] at hb
      rcases hb with hbad | ⟨c, hcs, hca⟩
      · exact (hbad a.property).elim
      · exact (show c = a from Subtype.ext hca) ▸ hcs
  let code (S : Set D) (p : ℕ × Fin n) :=
    f S (TopologicalSpace.denseSeq X p.1) p.2
  have hi : Injective code := by
    intro S T he
    have eq : f S = f T := by
      apply DFunLike.ext'
      apply (TopologicalSpace.denseRange_denseSeq X).equalizer (f S).continuous (f T).continuous
      funext k
      ext i
      exact congrFun he (k, i)
    ext a
    rw [mem S a, mem T a, eq]
  have bound : #(Set D) ≤ 𝔠 := by
    calc
      _ ≤ #((ℕ × Fin n) → ℝ) := mk_le_of_injective hi
      _ = 𝔠 ^ #(ℕ × Fin n) := by simp [mk_real]
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero mk_le_aleph0
      _ = _ := continuum_power_aleph0
  rw [mk_set] at bound
  exact (Cardinal.cantor #D).not_ge (bound.trans hc)

/-- Every embedded copy carries a large set on which all large deletions
contain countable compact separators. -/
private theorem separators {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hn : Y.Nontrivial)
    (same : ∀ Z ⊆ Y, IsConnected Z → Z.Nontrivial → Nonempty (Z ≃ₜ Y))
    (empty : ∀ S : Set Y, IsSigmaCompact S → interior S = ∅)
    (f : SeqSpace → Y) (hf : IsEmbedding f) :
    ∃ D ⊆ range f, 𝔠 ≤ #D ∧ (∀ K ⊆ D, IsCompact K → K.Countable) ∧
      ∀ A ⊆ D, 𝔠 ≤ #A → ∃ K ⊆ A, IsCompact K ∧ K.Countable ∧ ¬ IsPreconnected Kᶜ := by
  obtain ⟨B, hb, hthin⟩ := thin_set
  have small (K : Set Y) (hk : K ⊆ f '' B) (hc : IsCompact K) : K.Countable := by
    have hs : f ⁻¹' K ⊆ B := by
      intro x hx
      obtain ⟨y, hy, he⟩ := hk hx
      exact hf.injective he ▸ hy
    have count := hthin _ hs (hc.isClosed.preimage hf.continuous)
    refine (count.image f).mono ?_
    intro z hz
    obtain ⟨x, _, rfl⟩ := hk hz
    exact ⟨x, hz, rfl⟩
  have hc := isCompact_range hf.continuous
  refine ⟨f '' B, image_subset_range _ _, ?_, small, ?_⟩
  · let g : B → ↥(f '' B) := fun x => ⟨f x, x, x.property, rfl⟩
    have hg : Injective g := fun _ _ h => Subtype.ext (hf.injective (congrArg Subtype.val h))
    exact hb.trans (mk_le_of_injective hg)
  intro A ha hA
  have sub := ha.trans (image_subset_range f B)
  have hd : closure Aᶜ = Set.univ := by
    have hi : interior A = ∅ := eq_empty_of_subset_empty
      ((interior_mono sub).trans_eq (empty _ hc.isSigmaCompact))
    rw [closure_compl, hi, compl_empty]
  obtain ⟨K, hk, hcl, hsep⟩ := shrink hd (disconnect hn same hA hd)
  have comp := hc.of_isClosed_subset hcl (hk.trans sub)
  exact ⟨K, hk, comp, small K (hk.trans ha) comp, hsep⟩

/-- In every nondegenerate connected subspace, every embedded copy carries
a large set on which each large subset contains a finite separator. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      (∃ f : (ℕ → Bool) → Y, IsEmbedding f) ∧
      (∀ S : Set Y, IsSigmaCompact S → interior S = ∅) ∧
      ∀ f : (ℕ → Bool) → Y, IsEmbedding f →
        ∃ D ⊆ range f, 𝔠 ≤ #D ∧ (∀ K ⊆ D, IsCompact K → K.Countable) ∧
          ∀ A ⊆ D, 𝔠 ≤ #A → ∃ K ⊆ A, K.Finite ∧ ¬ IsPreconnected Kᶜ) →
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X)

/-- A large set without finite separators, every large subset of which
contains a countably infinite compact separator. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Y : Set (EuclideanSpace ℝ (Fin n))), IsConnected Y → Y.Nontrivial →
    (∀ Z ⊆ Y, IsConnected Z → Z.Nontrivial →
      (∃ f : (ℕ → Bool) → Z, IsEmbedding f) ∧
      ∀ S : Set Z, IsSigmaCompact S → interior S = ∅) →
    (∃ f : (ℕ → Bool) → Y, IsEmbedding f ∧
      ∃ D ⊆ range f, 𝔠 ≤ #D ∧ (∀ K ⊆ D, IsCompact K → K.Countable) ∧
        (∀ K ⊆ D, K.Finite → IsPreconnected Kᶜ) ∧
        ∀ A ⊆ D, 𝔠 ≤ #A →
          ∃ K ⊆ A, IsCompact K ∧ K.Countable ∧ K.Infinite ∧ ¬ IsPreconnected Kᶜ) →
    ∃ Z ⊆ Y, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ Y)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R4.H2 := by
  intro h₁ h₂ n X hx hn hspace
  by_contra! same
  have fail : ¬ (∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X)) := by
    rintro ⟨Z, hz, hc, ht, hne⟩
    exact hne (same Z hz hc ht)
  apply fail
  apply h₁ n X hx hn
  intro Y hy hc ht
  obtain ⟨hemb, hempty⟩ := hspace Y hy hc ht
  refine ⟨hemb, hempty, ?_⟩
  intro f hf
  have agree (Z) (hz : Z ⊆ Y) (hzc : IsConnected Z) (hzt : Z.Nontrivial) :
      Nonempty (Z ≃ₜ Y) := by
    obtain ⟨e⟩ := same Z (hz.trans hy) hzc hzt
    obtain ⟨g⟩ := same Y hy hc ht
    exact ⟨e.trans g.symm⟩
  obtain ⟨D, hd, hsize, hthin, hsep⟩ := separators ht agree hempty f hf
  refine ⟨D, hd, hsize, hthin, ?_⟩
  intro A ha hA
  by_contra! hfin
  have hsub := h₂ n Y hc ht (fun Z hz => hspace Z (hz.trans hy))
  have case₂ : ∃ Z ⊆ Y, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ Y) := by
    apply hsub
    refine ⟨f, hf, A, ha.trans hd, hA, fun K hk => hthin K (hk.trans ha), hfin, ?_⟩
    intro B hb hB
    obtain ⟨K, hk, hcomp, hcount, hdisc⟩ := hsep B (hb.trans ha) hB
    exact ⟨K, hk, hcomp, hcount, fun h => hdisc (hfin K (hk.trans hb) h), hdisc⟩
  obtain ⟨Z, hz, hzc, hzt, hne⟩ := case₂
  exact hne (agree Z hz hzc hzt)

end OMA.R_Erdos910_erdos_910_parts_i_R4_H2_R1
