import OMAStatements.S_mo_419641
import Mathlib

/-!
The closure of an orbit sampled at unit times is invariant under every map
that sends each point into its own sampled orbit closure. For periodic flows,
natural multiples of an irrational point are dense in the time circle.
On the two-torus a word only records how often each translation occurs.
-/

namespace OMA.S_mo_419641
open Set Function

theorem walk_append {I X : Type*} (f : I → X → X) (v w : List I) (x : X) :
    walk f (v++w) x = walk f w (walk f v x) := by
  induction v generalizing x <;> simp [walk, *]

theorem walk_mem {I X : Type*} {f : I → X → X} {S : Set X} (h : ∀ i, MapsTo (f i) S S) (w : List I) :
    MapsTo (walk f w) S S := by
  induction w with
  | nil => exact mapsTo_id S
  | cons i w ih => exact ih.comp (h i)

theorem closure_criterion {I X : Type*} [TopologicalSpace X] {F : I → ℝ → X → X}
    (hc : ∀ i, Continuous (F i 1)) (access : ∀ x, reach (free F) x=univ) :
    (∀ x, Dense (reach (fixed F) x)) ↔ ∀ i t x, F i t x∈closure (reach (fixed F) x) := by
  refine ⟨fun h i t x => h x _,fun h x z => ?_⟩
  obtain ⟨w,rfl⟩ : z∈reach (free F) x := access x ▸ trivial
  have s (i : I) : MapsTo (fixed F i) (reach (fixed F) x) (reach (fixed F) x) :=
    fun _ ⟨u,hu⟩ => hu ▸ ⟨u++[i],walk_append _ u _ x⟩
  exact walk_mem (fun j y hy => closure_minimal (range_subset_iff.2 fun v =>
    walk_mem (fun i => (s i).closure (hc i)) v hy) isClosed_closure (h j.1 j.2 y)) w (subset_closure ⟨[],rfl⟩)

theorem samples_iff {p a : ℝ} [Fact (0<p)] :
    DenseRange (fun n : ℕ => n • (a:AddCircle p)) ↔ Irrational (a/p) :=
  denseRange_zsmul_iff_nsmul.symm.trans AddCircle.denseRange_zsmul_coe_iff

theorem axis_steps (a b : ℝ) (x : Torus) :
    reach (fixed (axis a b)) x=range (fun k : ℕ×ℕ => (x.1+k.1 • (a:C),x.2+k.2 • (b:C))) := by
  have e (w : List Bool) : ∀ y, walk (fixed (axis a b)) w y=(y.1+w.count false • (a:C),y.2+w.count true • (b:C)) := by
    induction w with
    | nil => simp [walk]
    | cons i w ih => cases i <;> simp [walk,ih,fixed,axis,succ_nsmul,add_assoc,add_comm]
  have s : Surjective fun w : List Bool => (w.count false,w.count true) :=
    fun ⟨m,n⟩ => ⟨.replicate m false++.replicate n true,by simp [List.count_replicate]⟩
  simp only [reach,e]
  exact s.range_comp fun k : ℕ×ℕ => (x.1+k.1 • (a:C),x.2+k.2 • (b:C))

theorem axis_dense (a b : ℝ) (x : Torus) : Dense (reach (fixed (axis a b)) x) ↔
    Irrational a ∧ Irrational b := by
  have s (z : C) (c : ℝ) : Dense (range fun n : ℕ => z+n • (c:C)) ↔ Irrational c := by
    rw [range_comp' (z+·)]
    exact (Homeomorph.addLeft z).isDenseEmbedding.dense_image.trans ((samples_iff (p:=1)).trans (by rw [div_one]))
  rw [axis_steps,← s x.1,← s x.2]
  change Dense (range (Prod.map (fun n : ℕ => x.1+n • (a:C)) fun n : ℕ => x.2+n • (b:C))) ↔ _
  simp [range_prodMap,dense_iff_closure_eq,closure_prod_eq]

theorem grid_range {q : ℕ} (hq : 0<q) (x : Torus) :
    reach (fixed (axis (1/q) (1/q))) x=range (grid (q:=q) x) ∧
    (reach (fixed (axis (1/q) (1/q))) x).ncard=q^2 := by
  have o : addOrderOf ((1/q:ℝ):C)=q := AddCircle.addOrderOf_period_div hq
  have m (k : ℕ) : (k%q) • ((1/q:ℝ):C)=k • ((1/q:ℝ):C) := by
    simpa only [o] using mod_addOrderOf_nsmul ((1/q:ℝ):C) k
  have i : Injective fun k : Fin q => (k:ℕ) • ((1/q:ℝ):C) := fun k l h =>
    Fin.ext (nsmul_injOn_Iio_addOrderOf (k.2.trans_eq o.symm) (l.2.trans_eq o.symm) h)
  have e : reach (fixed (axis (1/q) (1/q))) x=range (grid (q:=q) x) := by
    rw [axis_steps]
    exact subset_antisymm (range_subset_iff.2 fun k => ⟨(⟨_,Nat.mod_lt k.1 hq⟩,⟨_,Nat.mod_lt k.2 hq⟩),
      by simp only [grid,m]⟩) (range_subset_iff.2 fun k => ⟨(k.1,k.2),rfl⟩)
  refine ⟨e,?_⟩
  rw [e,ncard_range_of_injective (show Injective (grid (q:=q) x) from
    ((add_right_injective x.1).comp i).prodMap ((add_right_injective x.2).comp i))]
  simp [sq]
end OMA.S_mo_419641

open OMA.S_mo_419641 Set in
theorem OMA.solution : type_of% @OMA.S_mo_419641.main := by
  refine ⟨?_,fun _ _ => countable_range _,fun _ => closure_criterion,?_,
    fun a b x => ⟨fun ha hb => eq_univ_of_forall fun z => ?_,axis_steps a b x,axis_dense a b x⟩,
    fun _ h x => grid_range h x,(grid_range (q:=5) (by simp) 0).2⟩
  · intro E H M _ _ _ I _ _ D hD x y
    have k (x y : M) : (∃ a : ℝ, segment I D a x y) ↔ segment I D 1 x y :=
      ⟨fun ⟨a,v,γ,hv,hγ,h0,ha⟩ => ⟨a • v,fun t => γ (t*a),hD a v hv,
        (hγ.comp_mul a).mono (image_subset_iff.1 ((image_mul_const_uIcc a 0 1).trans_subset (by simp))),by simp [h0],by simp [ha]⟩,fun h => ⟨1,h⟩⟩
    simp only [k]
  · intro I X _ F laws hc ht per all
    refine (closure_criterion hc all).2 fun i t x => ?_
    obtain ⟨p,hp,hir,hp'⟩ := per i
    have : Fact (0<p) := ⟨hp⟩
    refine map_mem_closure (f:=(hp' x).lift) ((ht i x).quotient_lift _) (samples_iff.2 hir t) ?_
    rintro _ ⟨n,rfl⟩
    refine ⟨.replicate n i,?_⟩
    simp only [← AddCircle.coe_nsmul,nsmul_one]
    show _=F i n x
    induction n generalizing x with
    | zero => simp [walk,laws.1]
    | succ n ih => simp [List.replicate_succ,walk,ih,fixed,← laws.2]
  · obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (z.1-x.1)
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (z.2-x.2)
    exact ⟨[(false,u/a),(true,v/b)],by simp [walk,free,axis,ha,hb,hu,hv]⟩
