import OMAStatements.S_mo_386058
import Mathlib

-- Source: MathOverflow 386058, David Hansen. Statement PR #398701 by @drdedge.
-- Separate the two vertex types for SL₂ by their fixed-vector dimensions.
-- Compact averaging makes each dimension additive, so their difference
-- gives a rational functional. Iwasawa decomposition handles inductions.
-- For square-integrable representations, a vector killed by the edge sum
-- would propagate at least its whole squared mass into disjoint descendants.
-- This excludes a kernel in either direction. The two-step shift is inner.
-- Finally use the unramified character d ↦ (-p)^val(d) on the lower diagonal
-- entry. Its spherical vector is killed by the edge sum. In a simple quotient
-- keeping this cyclic vector, the two fixed-space dimensions differ. The
-- opposite fixed space vanishes by the double-coset recurrence.

open OMA.S_mo_386058
open scoped TensorProduct
noncomputable section
namespace Obstruction
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

lemma finite_orbit (h : IsSmooth ρ) (K : Subgroup G) (hc : IsCompact (K : Set G)) (x : V) :
    (Set.range (fun k : K => ρ k.val x)).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro k
  have e : (fun k : K => ρ k.val x) ⁻¹' {ρ k.val x} =
      (fun j : K => k.val⁻¹ * j.val) ⁻¹' {g : G | ρ g x = x} := by
    ext j
    change ρ j.val x = ρ k.val x ↔ ρ (k.val⁻¹ * j.val) x = x
    constructor
    · intro hj
      rw [map_mul, Module.End.mul_apply, hj, ← Module.End.mul_apply, ← map_mul]
      simp
    · intro hj
      calc
        _ = ρ (k.val * (k.val⁻¹ * j.val)) x := by simp
        _ = _ := by rw [map_mul, Module.End.mul_apply, hj]
  rw [e]
  exact (h x).preimage (continuous_const.mul continuous_subtype_val)

lemma lift_fixed (h : IsSmooth ρ) (K : Subgroup G) (hc : IsCompact (K : Set G))
    (f : V →ₗ[ℂ] W) (hf : ∀ g v, f (ρ g v) = τ g (f v))
    {y : W} (hy : y ∈ fixedSubspace τ K) {x : V} (hx : f x = y) :
    ∃ z ∈ fixedSubspace ρ K, f z = y := by
  classical
  let S := (finite_orbit h K hc x).toFinset
  have mem (u : V) : u ∈ S ↔ ∃ k : K, ρ k.val x = u :=
    (Set.Finite.mem_toFinset _)
  have hS : S.Nonempty := ⟨_, (mem _).mpr ⟨1,rfl⟩⟩
  have hu (u : V) (h : u ∈ S) : f u = y := by
    obtain ⟨k,rfl⟩ := (mem _).mp h
    rw [hf,hx,hy k.val k.property]
  refine ⟨(S.card : ℂ)⁻¹ • ∑ u ∈ S, u, ?_, ?_⟩
  · intro k hk
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_bij' (fun u _ => ρ k u) (fun u _ => ρ k⁻¹ u) ?_ ?_ ?_ ?_ ?_
    · intro u h
      obtain ⟨j,rfl⟩ := (mem _).mp h
      exact (mem _).mpr ⟨⟨k,hk⟩ * j, by simp [map_mul]⟩
    · intro u h
      obtain ⟨j,rfl⟩ := (mem _).mp h
      exact (mem _).mpr ⟨⟨k⁻¹,K.inv_mem hk⟩ * j, by simp [map_mul]⟩
    · intro u _
      rw [← Module.End.mul_apply, ← map_mul]
      simp
    · intro u _
      rw [← Module.End.mul_apply, ← map_mul]
      simp
    · intros; rfl
  · have hn : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    rw [map_smul, map_sum, Finset.sum_congr rfl hu, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ hn]

def fixedMap (K : Subgroup G) (f : V →ₗ[ℂ] W) (hf : ∀ g v, f (ρ g v) = τ g (f v)) :
    fixedSubspace ρ K →ₗ[ℂ] fixedSubspace τ K :=
  f.restrict (fun x hx k hk => by rw [← hf, hx k hk])

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma iso_rank (K : Subgroup G) (e : ρ.Equiv τ) :
    Module.finrank ℂ (fixedSubspace ρ K) = Module.finrank ℂ (fixedSubspace τ K) := by
  let f := e.toLinearEquiv
  have hf : ∀ g v, f (ρ g v) = τ g (f v) := fun g v =>
    DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) v
  apply LinearEquiv.finrank_eq (LinearEquiv.ofBijective (fixedMap K f.toLinearMap hf) ?_)
  constructor
  · exact fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  · rintro ⟨v,hv⟩
    obtain ⟨x,rfl⟩ := f.surjective v
    exact ⟨⟨x,fun k hk => f.injective ((hf k x).trans (hv k hk))⟩,rfl⟩

def rank (K : Subgroup G) (A : SmoothRep G) : ℚ :=
  (Module.finrank ℂ (fixedSubspace A.ρ K) : ℚ)

lemma rank_exact (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    {A B C : SmoothRep G} (h : IsShortExact A B C) : rank K B = rank K A + rank K C := by
  obtain ⟨f,g,hf,hg,hi,hs,hex⟩ := h
  let F := fixedMap K f hf
  let H := fixedMap K g hg
  have inj : Function.Injective F := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  have sur : Function.Surjective H := by
    rintro ⟨c,hc'⟩
    obtain ⟨b,hb⟩ := hs c
    obtain ⟨z,hz,he⟩ := lift_fixed B.smooth K hc g hg hc' hb
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have ex : LinearMap.range F = LinearMap.ker H := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
      change f a.val ∈ LinearMap.ker g
      rw [← hex]
      exact ⟨a.val,rfl⟩
    · intro hx
      have hy : x.val ∈ LinearMap.ker g := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      rw [← hex] at hy
      obtain ⟨a,ha⟩ := hy
      refine ⟨⟨a,?_⟩,Subtype.ext ha⟩
      intro k hk
      apply hi
      rw [hf, ha, x.property k hk]
  have : FiniteDimensional ℂ (fixedSubspace B.ρ K) := B.admissible K ho hc
  have eq := H.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, ← ex, LinearMap.finrank_range_of_inj inj,
    add_comm] at eq
  unfold rank
  exact_mod_cast eq.symm

def character (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) :
    GrothendieckGroup G →+ ℚ := by
  refine QuotientAddGroup.lift (grothendieckRel G) (FreeAbelianGroup.lift (rank K)) ?_
  apply (AddSubgroup.closure_le _).mpr
  rintro x (⟨A,B,⟨e⟩,rfl⟩ | ⟨A,B,C,h,rfl⟩)
  · change (FreeAbelianGroup.lift (rank K)) (FreeAbelianGroup.of A - FreeAbelianGroup.of B) = 0
    simp [rank, iso_rank K e]
  · change (FreeAbelianGroup.lift (rank K)) (FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of C) = 0
    simp [rank_exact K ho hc h]

def chi (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) :
    TensorProduct ℤ ℚ (GrothendieckGroup G) →ₗ[ℚ] ℚ :=
  (character K ho hc).toIntLinearMap.liftBaseChange ℚ

lemma chi_class (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (A : SmoothRep G) : chi K ho hc ((1 : ℚ) ⊗ₜ[ℤ] classOf A) = rank K A := by
  rw [chi, LinearMap.liftBaseChange_tmul, one_smul]
  change FreeAbelianGroup.lift (rank K) (FreeAbelianGroup.of A) = _
  simp

variable {p : ℕ} [Fact p.Prime]
lemma criterion (K L : Subgroup (SL2 p))
    (ko : IsOpen (K : Set (SL2 p))) (kc : IsCompact (K : Set (SL2 p)))
    (lo : IsOpen (L : Set (SL2 p))) (lc : IsCompact (L : Set (SL2 p)))
    (ds : ∀ A : SmoothRep (SL2 p), IsSquareIntegrable A → rank K A = rank L A)
    (pr : ∀ σ : SmoothRep (Torus p),
      Module.finrank ℂ (fixedSubspace (parabolicInd σ) K) =
      Module.finrank ℂ (fixedSubspace (parabolicInd σ) L))
    (w : ∃ A : SmoothRep (SL2 p), rank K A ≠ rank L A) :
    Submodule.span ℚ (ParabolicIndDiscreteSeriesSet p) ≠ ⊤ := by
  intro h
  have sub : Submodule.span ℚ (ParabolicIndDiscreteSeriesSet p) ≤
      LinearMap.ker (chi K ko kc - chi L lo lc) := by
    rw [Submodule.span_le]
    rintro _ ⟨A,rfl,ha⟩
    change (chi K ko kc - chi L lo lc) ((1 : ℚ) ⊗ₜ[ℤ] classOf A) = 0
    rw [LinearMap.sub_apply, chi_class, chi_class, sub_eq_zero]
    rcases ha with ⟨_,hd⟩ | ⟨σ,_,⟨e⟩⟩
    · exact ds A hd
    · unfold rank
      rw [iso_rank K e, iso_rank L e, pr σ]
  obtain ⟨A,ha⟩ := w
  have hz := LinearMap.mem_ker.mp (sub (show (1 : ℚ) ⊗ₜ[ℤ] classOf A ∈
      Submodule.span ℚ (ParabolicIndDiscreteSeriesSet p) from by rw [h]; trivial))
  rw [LinearMap.sub_apply, chi_class, chi_class, sub_eq_zero] at hz
  exact ha hz
end Obstruction
end

open OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime]

def Decomp (K : Subgroup (SL2 p)) : Prop :=
  ∀ g : SL2 p, ∃ b : Borel p, ∃ k : K, g = b.val * k.val

def smaller (K : Subgroup (SL2 p)) :=
  (K.comap (Borel p).subtype).map projTorus

variable (K : Subgroup (SL2 p)) (σ : SmoothRep (Torus p))
def evaluate : fixedSubspace (parabolicInd σ) K →ₗ[ℂ] fixedSubspace σ.ρ (smaller K) where
  toFun f := ⟨f.val.val 1, by
    rintro _ ⟨b,hb,rfl⟩
    have hk : b.val ∈ K := hb
    have he : f.val.val (1 * b.val) = f.val.val 1 :=
      congrArg (fun u : ParabolicIndSpace σ => u.val 1) (f.property _ hk)
    rw [← f.val.property.2 b 1, mul_one, ← one_mul b.val]
    exact he⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma determined (h : Decomp K) : Function.Injective (evaluate K σ) := by
  intro f f' he
  have he' : f.val.val 1 = f'.val.val 1 := congrArg Subtype.val he
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨b,k,rfl⟩ := h g
  have eq (u : fixedSubspace (parabolicInd σ) K) : u.val.val k.val = u.val.val 1 := by
    simpa only [one_mul] using (show u.val.val (1 * k.val) = u.val.val 1 from
      congrArg (fun u : ParabolicIndSpace σ => u.val 1) (u.property k.val k.property))
  rw [f.val.property.2, f'.val.property.2, eq f, eq f', he']

set_option maxHeartbeats 850000 in
lemma induced_rank (h : Decomp K) (ho : IsOpen (K : Set (SL2 p))) :
    Module.finrank ℂ (fixedSubspace (parabolicInd σ) K) =
    Module.finrank ℂ (fixedSubspace σ.ρ (smaller K)) := by
  refine (LinearEquiv.ofBijective (evaluate K σ) ⟨determined K σ h, ?_⟩).finrank_eq
  rintro ⟨v,hv⟩
  choose a c hc using h
  let F := fun g => σ.ρ (projTorus (a g)) v
  have formula (b : Borel p) (k : K) : F (b.val * k.val) = σ.ρ (projTorus b) v := by
    let g := b.val * k.val
    have hk : (b⁻¹ * a g).val ∈ K := by
      change b.val⁻¹ * (a g).val ∈ K
      have eq : b.val⁻¹ * (a g).val = k.val * (c g).val⁻¹ := by
        calc
          _ = b.val⁻¹ * ((a g).val * (c g).val) * (c g).val⁻¹ := by group
          _ = _ := by rw [← hc]; dsimp [g]; group
      rw [eq]
      exact K.mul_mem k.property (K.inv_mem (c g).property)
    have he := hv (projTorus (b⁻¹ * a g)) ⟨b⁻¹ * a g,hk,rfl⟩
    change σ.ρ (projTorus (a g)) v = _
    calc
      _ = σ.ρ (projTorus (b * (b⁻¹ * a g))) v := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul, map_mul, Module.End.mul_apply, he]
  have right (g : SL2 p) (k : SL2 p) (hk : k ∈ K) : F (g * k) = F g := by
    rw [hc g, mul_assoc, formula]
    have hkr := formula (a g) (c g * ⟨k,hk⟩)
    simp only [Subgroup.coe_mul] at hkr
    exact hkr
  have left (b : Borel p) (g : SL2 p) : F (b.val * g) = σ.ρ (projTorus b) (F g) := by
    rw [hc g, ← mul_assoc, formula]
    have hbl := formula (b * a g) (c g)
    simp only [Subgroup.coe_mul] at hbl
    rw [hbl]
    rw [map_mul, map_mul,
      Module.End.mul_apply]
  refine ⟨⟨⟨F, ⟨K,ho,right⟩,left⟩,?_⟩,?_⟩
  · intro k hk
    exact Subtype.ext (funext fun g => right g k hk)
  · apply Subtype.ext
    change F 1 = v
    simpa using formula 1 1
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ)

def w (i : Fin 2) : ℝ := if i = 0 then 1 else ‖(a : ℚ_[p])‖

lemma wp (i : Fin 2) : 0 < w a i := by
  unfold w
  split
  · exact zero_lt_one
  · exact norm_pos_iff.mpr a.ne_zero

def vertex : Subgroup (SL2 p) where
  carrier := {g | ∀ i j, ‖g.val i j‖ ≤ w a i / w a j}
  one_mem' := by
    intro i j
    by_cases h : i = j
    · subst j
      simp [div_self (wp a i).ne']
    · simpa [h,one_apply] using (div_pos (wp a i) (wp a j)).le
  mul_mem' {x y} hx hy := by
    intro i j
    change ‖(x.val * y.val) i j‖ ≤ _
    rw [mul_apply, Fin.sum_univ_two]
    have h (t : Fin 2) : ‖x.val i t * y.val t j‖ ≤ w a i / w a j := by
      rw [norm_mul]
      refine (mul_le_mul (hx i t) (hy t j) (norm_nonneg _) (div_pos (wp a i) (wp a t)).le).trans ?_
      rw [div_mul_div_cancel₀ (wp a t).ne']
    exact (Padic.nonarchimedean _ _).trans (max_le (h 0) (h 1))
  inv_mem' {x} hx := by
    intro i j
    rw [SpecialLinearGroup.SL2_inv_expl]
    fin_cases i <;> fin_cases j
    · simpa [div_self (wp a 0).ne', div_self (wp a 1).ne'] using hx 1 1
    · simpa using hx 0 1
    · simpa using hx 1 0
    · simpa [div_self (wp a 0).ne', div_self (wp a 1).ne'] using hx 0 0

lemma mem_vertex (g : SL2 p) : g ∈ vertex a ↔
    ‖g.val 0 0‖ ≤ 1 ∧ ‖g.val 0 1‖ ≤ 1 / ‖(a : ℚ_[p])‖ ∧
    ‖g.val 1 0‖ ≤ ‖(a : ℚ_[p])‖ ∧ ‖g.val 1 1‖ ≤ 1 := by
  change (∀ i j, ‖g.val i j‖ ≤ w a i / w a j) ↔ _
  simp [Fin.forall_fin_two,w,and_assoc]

lemma vertex_open : IsOpen (vertex a : Set (SL2 p)) := by
  have eq : (vertex a : Set (SL2 p)) =
      ⋂ i, ⋂ j, (fun g : SL2 p => g.val i j) ⁻¹' Metric.closedBall 0 (w a i / w a j) := by
    ext g
    simp only [Set.mem_iInter,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
    rfl
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ (div_pos (wp a i) (wp a j)).ne').preimage
      (by fun_prop)

lemma vertex_compact : IsCompact (vertex a : Set (SL2 p)) := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    {m | ∀ i j, m i j ∈ Metric.closedBall 0 (w a i / w a j)}
  have compact : IsCompact S := by
    exact isCompact_pi_infinite (s := fun i => {f : Fin 2 → ℚ_[p] |
      ∀ j, f j ∈ Metric.closedBall 0 (w a i / w a j)}) (fun i =>
        isCompact_pi_infinite (s := fun j => Metric.closedBall (0 : ℚ_[p]) (w a i / w a j))
          (fun _ => isCompact_closedBall _ _))
  have eq : (vertex a : Set (SL2 p)) = (fun g : SL2 p => g.val) ⁻¹' S := by
    ext g
    simp only [Set.mem_preimage,S,Set.mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right]
    rfl
  rw [eq]
  exact SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage compact

lemma vertex_decomp : Decomp (vertex a) := by
  intro g
  have aux (k : SL2 p) (hk : k ∈ vertex a)
      (he : g.val 1 0 * k.val 1 1 - g.val 1 1 * k.val 1 0 = 0) :
      ∃ b : Borel p, ∃ j : vertex a, g = b.val * j.val := by
    have hb : g * k⁻¹ ∈ Borel p := by
      change (g.val * k⁻¹.val) 1 0 = 0
      rw [SpecialLinearGroup.SL2_inv_expl]
      rw [Matrix.mul_apply]
      simpa [Fin.sum_univ_two,sub_eq_add_neg] using he
    exact ⟨⟨_, hb⟩,⟨_,hk⟩, (inv_mul_cancel_right g k).symm⟩
  have ha := a.ne_zero
  have ha' := norm_pos_iff.mpr ha
  by_cases h : ‖g.val 1 0‖ ≤ ‖(a : ℚ_[p])‖ * ‖g.val 1 1‖
  · have hd : g.val 1 1 ≠ 0 := by
      intro hd
      have hc : g.val 1 0 = 0 := by simpa [hd] using h
      have hdg := g.property
      rw [det_fin_two,hc,hd] at hdg
      simp at hdg
    let k : SL2 p := ⟨!![1,0; g.val 1 0 / g.val 1 1,1], by simp [det_fin_two]⟩
    apply aux k
    · rw [mem_vertex]
      have hn := (div_le_iff₀ (norm_pos_iff.mpr hd)).mpr h
      simp [k,norm_div,hn]
    · simp [k, mul_div_cancel₀ _ hd]
  · have h' := lt_of_not_ge h
    have hc : g.val 1 0 ≠ 0 :=
      norm_pos_iff.mp ((mul_nonneg ha'.le (norm_nonneg _)).trans_lt h')
    let k : SL2 p :=
      ⟨!![0,-(a : ℚ_[p])⁻¹; (a : ℚ_[p]), (a : ℚ_[p]) * g.val 1 1 / g.val 1 0],
        by simp [det_fin_two,ha]⟩
    apply aux k
    · rw [mem_vertex]
      have hn := (div_le_iff₀ (norm_pos_iff.mpr hc)).mpr (show
        ‖(a : ℚ_[p])‖ * ‖g.val 1 1‖ ≤ 1 * ‖g.val 1 0‖ by simpa using h'.le)
      simp [k,norm_div,norm_mul,one_div,hn]
    · simp only [k, of_apply, cons_val_one, cons_val_zero, cons_val_fin_one]
      field_simp
      ring

lemma vertex_smaller (b : ℚ_[p]ˣ) : smaller (vertex a) ≤ smaller (vertex b) := by
  rintro _ ⟨x,hx,rfl⟩
  let y : Borel p := ⟨(projTorus x).val,(projTorus x).property.1⟩
  have hy : y.val ∈ vertex b := by
    have h := (mem_vertex a x.val).mp hx
    rw [mem_vertex]
    simpa [y,projTorus,(one_div_pos.mpr (norm_pos_iff.mpr b.ne_zero)).le]
      using And.intro h.1 h.2.2.2
  exact ⟨y,hy,rfl⟩

lemma principal_equal (b : ℚ_[p]ˣ) (σ : SmoothRep (Torus p)) :
    Module.finrank ℂ (fixedSubspace (parabolicInd σ) (vertex a)) =
    Module.finrank ℂ (fixedSubspace (parabolicInd σ) (vertex b)) := by
  rw [induced_rank _ σ (vertex_decomp a) (vertex_open a),
      induced_rank _ σ (vertex_decomp b) (vertex_open b),
      le_antisymm (vertex_smaller a b) (vertex_smaller b a)]
end Obstruction
end

open OMA.S_mo_386058 MeasureTheory
noncomputable section
namespace Obstruction
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
lemma separate (A : SmoothRep G) (K : Subgroup G) (hc : IsCompact (K : Set G))
    {v : A.V} (hv : v ∈ fixedSubspace A.ρ K) (h : v ≠ 0) :
    ∃ l : A.V →ₗ[ℂ] ℂ, l v ≠ 0 ∧ ∀ k ∈ K, ∀ w, l (A.ρ k w) = l w := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let μ : Measure K := Measure.haar
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule ℂ A.V) from h)
  let F := fun (x : A.V) (k : K) => f (A.ρ k.val⁻¹ x)
  have intF (x : A.V) : Integrable (F x) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    have op := (A.smooth x).preimage
      (show Continuous (fun j : K => k.val * j.val⁻¹) by fun_prop)
    filter_upwards [op.mem_nhds (show k ∈ (fun j : K => k.val * j.val⁻¹) ⁻¹'
      {g | A.ρ g x = x} by simp)]
    intro j hj
    change A.ρ (k.val * j.val⁻¹) x = x at hj
    simp only [F]
    rw [show j.val⁻¹ = k.val⁻¹ * (k.val * j.val⁻¹) by group, map_mul, Module.End.mul_apply, hj]
  refine ⟨{ toFun := fun x => ∫ k, F x k ∂μ
            map_add' := ?_
            map_smul' := ?_ },?_,?_⟩
  · intro x y
    rw [← integral_add (intF x) (intF y)]
    simp [F]
  · intro c x
    change (∫ k, F (c • x) k ∂μ) = c • ∫ k, F x k ∂μ
    rw [← integral_smul]
    simp [F]
  · change (∫ k, F v k ∂μ) ≠ 0
    have eq (k : K) : F v k = f v := by unfold F; rw [hv _ (K.inv_mem k.property)]
    simp only [eq,integral_const]
    exact smul_ne_zero (ENNReal.toReal_ne_zero.mpr
      ⟨NeZero.ne (μ Set.univ),measure_ne_top _ _⟩) hf
  · intro k hk w
    change (∫ j, F (A.ρ k w) j ∂μ) = ∫ j, F w j ∂μ
    let b : K := ⟨k,hk⟩
    rw [← integral_mul_left_eq_self (F w) b⁻¹]
    simp [F,b,map_mul]
end Obstruction
end

open OMA.S_mo_386058
noncomputable section
namespace Obstruction
lemma no_growth {X D : Type} [Fintype D] (root : X)
    (child : X × D → X) (hi : Function.Injective child) (hn : ∀ x, child x ≠ root)
    (f : X → ℝ) (h0 : ∀ x, 0 ≤ f x)
    (sum : Summable f) (bound : ∀ x : X, f x ≤ ∑ d, f (child (x,d))) :
    f root ≤ 0 := by
  classical
  let S : Set ℝ := Set.range (fun t : Finset X => ∑ x ∈ t, f x)
  have hb : BddAbove S := by
    refine ⟨∑' x, f x,?_⟩
    rintro _ ⟨t,rfl⟩
    exact sum.sum_le_tsum t (fun x _ => h0 x)
  have he : S.Nonempty := Set.range_nonempty _
  by_contra! hp
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup he (sub_lt_self (sSup S) hp)
  let s := (t ×ˢ (Finset.univ : Finset D)).image child
  have hr : root ∉ s := by
    intro h
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp h
    exact hn u eq
  have hd : ∑ x ∈ t, f x ≤ ∑ z ∈ s, f z := by
    unfold s
    rw [Finset.sum_image hi.injOn, Finset.sum_product]
    exact Finset.sum_le_sum fun x _ => bound x
  have hu := le_csSup hb (show ∑ x ∈ insert root s, f x ∈ S from ⟨_,rfl⟩)
  rw [Finset.sum_insert hr] at hu
  linarith

lemma energy {p : ℕ} [Fact p.Prime] (z : ℂ) (v : Fin p → Fin p → ℂ)
    (h : ∀ i, ∑ j, v i j = -z) : ‖z‖ ^ 2 ≤ ∑ d : Fin p × Fin p, ‖v d.1 d.2‖ ^ 2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux (i : Fin p) : ‖z‖^2 / p ≤ ∑ j, ‖v i j‖^2 := by
    have h1 : ‖z‖ ≤ ∑ j, ‖v i j‖ := by simpa [h] using norm_sum_le (Finset.univ) (v i)
    have h2 := Finset.sum_nonneg (s := Finset.univ)
      (fun j _ => sq_nonneg (‖v i j‖ - ‖z‖ / (p : ℝ)))
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (div_nonneg (norm_nonneg z) hp.le)
    field_simp at h2 h3 ⊢
    nlinarith
  rw [Fintype.sum_prod_type]
  simpa [hp.ne', mul_div_cancel₀] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)

variable {p : ℕ} [Fact p.Prime]
abbrev PermCode (p : ℕ) := Fin p × Fin p

structure Fan (K L : Subgroup (SL2 p)) where
  sector : Set (SL2 p)
  origin : 1 ∈ sector
  down : PermCode p → SL2 p
  inside : ∀ g ∈ sector, ∀ i, g * down i ∈ sector
  noroot : ∀ g ∈ sector, ∀ i, g * down i ∉ K
  parent : ∀ g ∈ sector, ∀ g' ∈ sector, ∀ i j,
    (g * down i)⁻¹ * (g' * down j) ∈ K → g⁻¹ * g' ∈ K
  fibers : ∀ i j, (down i)⁻¹ * down j ∈ K → i = j
  transfer : ∀ (A : SmoothRep (SL2 p)), ∃ F : fixedSubspace A.ρ K →ₗ[ℂ] fixedSubspace A.ρ L,
    ∀ v, F v = 0 → ∀ i, ∑ j : Fin p, A.ρ (down (i,j)) v.val = -v.val

lemma Fan.ineq {K L : Subgroup (SL2 p)} (T : Fan K L)
    (ko : IsOpen (K : Set (SL2 p))) (kc : IsCompact (K : Set (SL2 p)))
    (lo : IsOpen (L : Set (SL2 p))) (lc : IsCompact (L : Set (SL2 p)))
    (A : SmoothRep (SL2 p)) (ds : IsSquareIntegrable A) : rank K A ≤ rank L A := by
  classical
  have : FiniteDimensional ℂ (fixedSubspace A.ρ L) := A.admissible L lo lc
  obtain ⟨F,hF⟩ := T.transfer A
  unfold rank
  apply Nat.cast_le.mpr
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  by_contra h
  have hne : v.val ≠ 0 := fun he => h (Subtype.ext he)
  obtain ⟨l,hl,hi⟩ := separate A K kc v.property hne
  have sum := ds v.val l ⟨K,ko,hi⟩ K ko kc v.property
  let e : SL2 p → SL2 p ⧸ K := fun g => g
  let S := e '' T.sector
  have reps : ∀ x : S, ∃ g ∈ T.sector, e g = x.val := fun x => x.property
  choose b hb eb using reps
  let root : S := ⟨e 1,1,T.origin,rfl⟩
  let child : S × PermCode p → S := fun z =>
    ⟨e (b z.1 * T.down z.2),_,T.inside _ (hb z.1) z.2,rfl⟩
  have inj : Function.Injective child := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have eq : e (b x * T.down i) = e (b y * T.down j) := congrArg Subtype.val he
    have mem := QuotientGroup.eq.mp eq
    have hp : x = y := Subtype.ext ((eb x).symm.trans
      ((QuotientGroup.eq.mpr (T.parent _ (hb x) _ (hb y) i j mem)).trans (eb y)))
    subst y
    have hij := T.fibers i j (by simpa [mul_assoc] using mem)
    rw [hij]
  have nr : ∀ z, child z ≠ root := by
    rintro ⟨x,i⟩ he
    have eq : e 1 = e (b x * T.down i) := congrArg Subtype.val he.symm
    exact T.noroot _ (hb x) i (by simpa using QuotientGroup.eq.mp eq)
  let f := fun x : S => ‖l (A.ρ (b x) v.val)‖ ^ 2
  have hs : Summable f := by
    refine (sum.comp_injective (Subtype.val_injective (p := fun x => x ∈ S))).congr ?_
    intro x
    simp only [Function.comp_apply]
    rw [← eb x]
    rfl
  have coeff (x : S) (g : SL2 p) (he : e g = x.val) :
      f x = ‖l (A.ρ g v.val)‖ ^ 2 := by
    have hk := QuotientGroup.eq.mp (he.trans (eb x).symm)
    have hd : A.ρ (b x) v.val = A.ρ g v.val := by
      calc
        _ = A.ρ (g * (g⁻¹ * b x)) v.val := by simp
        _ = _ := by rw [map_mul, Module.End.mul_apply, v.property _ hk]
    unfold f
    rw [hd]
  have step (x : S) : f x ≤ ∑ d, f (child (x,d)) := by
    simp_rw [show ∀ d, f (child (x,d)) = ‖l (A.ρ (b x * T.down d) v.val)‖ ^ 2 from
      fun d => coeff _ _ rfl]
    refine energy _ (fun i j => l (A.ρ (b x * T.down (i,j)) v.val)) ?_
    intro i
    simp only [map_mul, Module.End.mul_apply, ← map_sum, hF v (LinearMap.mem_ker.mp hv) i, map_neg]
  have bad := no_growth root child inj nr f (fun _ => sq_nonneg _) hs step
  rw [coeff root 1 rfl, map_one, Module.End.one_apply] at bad
  exact (sq_pos_of_pos (norm_pos_iff.mpr hl)).not_ge bad
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime]

lemma pn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
def πu (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ := Units.mk0 p pn
lemma np : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr pn

lemma small {x : ℚ_[p]} (h : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : ℚ_[p])‖ := by
  rw [Padic.norm_p]
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa)

lemma residue (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ∃ i : Fin p, ‖x - (i.val : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ := by
  let z : ℤ_[p] := ⟨x,hx⟩
  refine ⟨⟨z.zmodRepr,z.zmodRepr_lt_p⟩,small ?_⟩
  have h := z.norm_sub_zmodRepr_lt_one
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at h
  exact h

lemma digit_unique {i j : Fin p} (h : ‖(j.val : ℚ_[p]) - i.val‖ ≤ ‖(p : ℚ_[p])‖) :
    i = j := by
  have hk : ((j.val : ℤ_[p]) - i.val) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast,PadicInt.coe_natCast]
    exact h.trans_lt Padic.norm_p_lt_one
  apply Fin.ext
  have he := (PadicInt.zmodRepr_unique (j.val : ℤ_[p]) _ i.isLt hk).symm
  exact he.trans (PadicInt.zmodRepr_unique _ _ j.isLt (by simp))

lemma digit_le (i : Fin p) : ‖(i.val : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) i.val

def U (x : ℚ_[p]) : SL2 p := ⟨!![1,x;0,1],by simp [det_fin_two]⟩
def D (a : ℚ_[p]ˣ) : SL2 p := ⟨!![(a : ℚ_[p]),0;0,(a : ℚ_[p])⁻¹],
  by simp [det_fin_two]⟩
def W (a : ℚ_[p]ˣ) : SL2 p := ⟨!![0,-(a : ℚ_[p])⁻¹;(a : ℚ_[p]),0],
  by simp [det_fin_two]⟩

lemma mulU (x y : ℚ_[p]) : U x * U y = U (x+y) := by
  apply Subtype.ext
  change (U x).val * (U y).val = (U (x+y)).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

lemma invU (x : ℚ_[p]) : (U x)⁻¹ = U (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mulU,add_neg_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U]

lemma memU (a : ℚ_[p]ˣ) (x : ℚ_[p]) : U x ∈ vertex a ↔ ‖x‖ ≤ 1 / ‖(a : ℚ_[p])‖ := by
  rw [mem_vertex]
  simp [U]

lemma memW (a : ℚ_[p]ˣ) : W a ∈ vertex a := by
  rw [mem_vertex]
  simp [W,one_div]
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ)

def u (a : ℚ_[p]ˣ) (i : Fin p) : SL2 p := U (i.val / (a : ℚ_[p]))

def neighbors (o : Option (Fin p)) : SL2 p :=
  match o with
  | none => W (πu p * a)
  | some i => u (πu p * a) i

lemma u_vertex (i : Fin p) : u a i ∈ vertex a := by
  rw [u,memU,norm_div]
  exact div_le_div_of_nonneg_right (digit_le i) (norm_nonneg _)

lemma neighbors_in (i : Option (Fin p)) : neighbors a i ∈ vertex (πu p * a) := by
  cases i
  · exact memW _
  · exact u_vertex _ _

lemma notinW : W (πu p * a) ∉ vertex a := by
  intro h
  have e := ((mem_vertex a _).mp h).2.1
  change ‖-((p : ℚ_[p]) * (a : ℚ_[p]))⁻¹‖ ≤ 1 / ‖(a : ℚ_[p])‖ at e
  rw [norm_neg,norm_inv,norm_mul,← one_div] at e
  exact (not_le.mpr (one_div_lt_one_div_of_lt
    (mul_pos np (norm_pos_iff.mpr a.ne_zero))
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr a.ne_zero) Padic.norm_p_lt_one))) e

lemma distinguish (i j : Fin p) (h : (u (πu p * a) i)⁻¹ * u (πu p * a) j ∈ vertex a) :
    i = j := by
  unfold u at h
  rw [invU,mulU,memU,neg_add_eq_sub, ← sub_div,norm_div,Units.val_mul,norm_mul] at h
  change _ / (‖(p : ℚ_[p])‖ * ‖(a : ℚ_[p])‖) ≤ _ at h
  have ha := norm_pos_iff.mpr a.ne_zero
  apply digit_unique
  rw [div_le_iff₀ (mul_pos np ha)] at h
  apply h.trans
  field_simp
  exact le_rfl

lemma different (i : Fin p) : (u (πu p * a) i)⁻¹ * W (πu p * a) ∉ vertex a := by
  intro h
  have e := ((mem_vertex a _).mp h).2.1
  apply notinW a
  have hm := (mem_vertex (πu p * a) _).mp (memW (πu p * a))
  rw [mem_vertex]
  have lt : ‖((πu p * a) : ℚ_[p])‖ ≤ ‖(a : ℚ_[p])‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) Padic.norm_p_lt_one.le
  refine ⟨hm.1,?_,hm.2.2.1.trans lt,hm.2.2.2⟩
  unfold u at e
  rw [invU] at e
  let t : ℚ_[p] := -(i.val / ((πu p * a : ℚ_[p]ˣ) : ℚ_[p]))
  change ‖((U t).val * (W (πu p * a)).val) 0 1‖ ≤ _ at e
  rw [Matrix.mul_apply,Fin.sum_univ_two] at e
  simpa [W,U] using e

lemma inject (i j : Option (Fin p)) (h : (neighbors a i)⁻¹ * neighbors a j ∈ vertex a) :
    i = j := by
  cases i <;> cases j
  · rfl
  · rename_i j
    exact False.elim (different a j (by simpa [neighbors] using (vertex a).inv_mem h))
  · exact False.elim (different a _ h)
  · exact congrArg some (distinguish a _ _ h)

lemma narrower (g : SL2 p) (h : g ∈ vertex (πu p * a))
    (h01 : ‖g.val 0 1‖ ≤ 1 / ‖(a : ℚ_[p])‖) : g ∈ vertex a := by
  obtain ⟨h00,_,h10,h11⟩ := (mem_vertex _ _).mp h
  rw [mem_vertex]
  refine ⟨h00,h01,h10.trans ?_,h11⟩
  rw [Units.val_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) Padic.norm_p_lt_one.le

lemma cover (g : SL2 p) (hg : g ∈ vertex (πu p * a)) :
    ∃ i, (neighbors a i)⁻¹ * g ∈ vertex a := by
  let c : ℚ_[p] := (p : ℚ_[p]) * (a : ℚ_[p])
  let b := g.val 0 1
  let d := g.val 1 1
  have hc : c ≠ 0 := mul_ne_zero pn a.ne_zero
  have ha := norm_pos_iff.mpr a.ne_zero
  have hp := np (p := p)
  have h := (mem_vertex _ _).mp hg
  have hd : ‖d‖ ≤ 1 := h.2.2.2
  rcases hd.eq_or_lt with he|hl
  · have hd0 : d ≠ 0 := norm_pos_iff.mp (by rw [he]; exact zero_lt_one)
    have hb : ‖b‖ ≤ 1 / ‖c‖ := h.2.1
    have ht : ‖b * c / d‖ ≤ 1 := by
      rw [norm_div,norm_mul,he,div_one]
      exact (le_div_iff₀ (norm_pos_iff.mpr hc)).mp hb
    obtain ⟨i,hi⟩ := residue _ ht
    refine ⟨some i,narrower a _ ((vertex _).mul_mem ((vertex _).inv_mem (neighbors_in a (some i))) hg) ?_⟩
    change ‖(((U ((i.val : ℚ_[p]) / c))⁻¹).val * g.val) 0 1‖ ≤ _
    rw [invU,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [U,of_apply,cons_val_zero,cons_val_one,cons_val_fin_one,one_mul]
    change ‖b + -((i.val : ℚ_[p]) / c) * d‖ ≤ _
    rw [show b + -((i.val : ℚ_[p]) / c) * d = (b * c / d - i.val) * d / c by field_simp;ring,
        norm_div,norm_mul,he,mul_one,div_le_iff₀ (norm_pos_iff.mpr hc)]
    refine hi.trans ?_
    unfold c
    rw [norm_mul]
    field_simp
    exact le_rfl
  · refine ⟨none,narrower a _ ((vertex _).mul_mem ((vertex _).inv_mem (neighbors_in a none)) hg) ?_⟩
    change ‖(((W (πu p * a))⁻¹).val * g.val) 0 1‖ ≤ _
    rw [SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [W,of_apply,cons_val_zero,cons_val_one,cons_val_fin_one,zero_mul,zero_add,neg_neg]
    change ‖c⁻¹ * d‖ ≤ _
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hc)]
    refine (small hl).trans ?_
    unfold c
    rw [norm_mul]
    field_simp
    exact le_rfl
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ)

lemma transport {K : Subgroup (SL2 p)} {A : SmoothRep (SL2 p)}
    (v : fixedSubspace A.ρ K) (x y : SL2 p) (h : y⁻¹ * x ∈ K) :
    A.ρ x v.val = A.ρ y v.val := by
  calc
    _ = A.ρ (y * (y⁻¹ * x)) v.val := by simp
    _ = _ := by rw [map_mul,Module.End.mul_apply,v.property _ h]

def tube (A : SmoothRep (SL2 p)) : fixedSubspace A.ρ (vertex a) →ₗ[ℂ]
    fixedSubspace A.ρ (vertex (πu p * a)) where
  toFun v := ⟨∑ i, A.ρ (neighbors a i) v.val,by
    intro k hk
    have h (i) := cover a _ ((vertex _).mul_mem hk (neighbors_in a i))
    choose f hf using h
    have inj : Function.Injective f := by
      intro i j e
      have hi := hf i
      rw [e] at hi
      apply inject a
      have aux := (vertex a).mul_mem ((vertex a).inv_mem hi) (hf j)
      convert aux using 1
      group
    let σ := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    rw [map_sum]
    refine Fintype.sum_equiv σ _ _ (fun i => ?_)
    rw [← Module.End.mul_apply, ← map_mul]
    exact transport v _ _ (hf i)⟩
  map_add' x y := by apply Subtype.ext; simp [Finset.sum_add_distrib]
  map_smul' c x := by apply Subtype.ext; simp [Finset.smul_sum]

def step (z : PermCode p) := u a z.1 * D (πu p) * u (πu p * a) z.2

lemma flip : D (πu p) * W (πu p * a) = W a := by
  apply Subtype.ext
  change (D (πu p)).val * (W (πu p * a)).val = (W a).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,W,Matrix.mul_apply,Fin.sum_univ_two]
  rw [mul_left_comm, mul_inv_cancel₀ (πu p).ne_zero, mul_one]

lemma recurrence (A : SmoothRep (SL2 p)) (v : fixedSubspace A.ρ (vertex a)) (h : tube a A v = 0)
    (i : Fin p) : ∑ j : Fin p, A.ρ (step a (i,j)) v.val = -v.val := by
  have eq : ∑ j, A.ρ (neighbors a j) v.val = 0 := congrArg Subtype.val h
  rw [Fintype.sum_option] at eq
  have h1 := congrArg (A.ρ (u a i * D (πu p))) eq
  rw [map_add,map_sum,map_zero] at h1
  simp only [← Module.End.mul_apply,← map_mul,neighbors] at h1
  rw [mul_assoc,flip,v.property _ ((vertex a).mul_mem (u_vertex a i) (memW a))] at h1
  exact eq_neg_of_add_eq_zero_right h1
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ)

lemma scale (x : ℚ_[p]) : D a * U x = U ((a : ℚ_[p]) ^ 2 * x) * D a := by
  apply Subtype.ext
  change (D a).val * (U x).val = (U _).val * (D a).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,U,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp

def digits (z : PermCode p) : ℚ_[p] := z.1.val + (p : ℚ_[p]) * z.2.val
lemma dsmall (z : PermCode p) : ‖digits z‖ ≤ 1 := by
  refine (Padic.nonarchimedean _ _).trans (max_le (digit_le z.1) ?_)
  rw [norm_mul]
  exact mul_le_one₀ Padic.norm_p_lt_one.le (norm_nonneg _) (digit_le z.2)

lemma step_eq (z : PermCode p) : step a z = U (digits z / (a : ℚ_[p])) * D (πu p) := by
  unfold step u
  rw [mul_assoc,scale,← mul_assoc,mulU]
  congr 2
  unfold digits
  rw [Units.val_mul]
  change (z.1.val : ℚ_[p]) / (a : ℚ_[p]) + (p : ℚ_[p]) ^ 2 *
    ((z.2.val : ℚ_[p]) / ((p : ℚ_[p]) * (a : ℚ_[p]))) = _
  have := pn (p := p)
  field_simp

lemma uniq2 (i j : PermCode p)
    (h : ‖digits j - digits i‖ ≤ ‖(p : ℚ_[p])‖ ^ 2) : i = j := by
  have hp := Padic.norm_p_lt_one (p := p)
  have aux : ‖(j.2.val : ℚ_[p]) - i.2.val‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (digit_le j.2) (by rw [norm_neg];exact digit_le i.2))
  have hu : (j.1.val : ℚ_[p]) - i.1.val =
      digits j - digits i - (p : ℚ_[p]) * ((j.2.val : ℚ_[p]) - i.2.val) := by
    unfold digits
    ring
  have hi : i.1 = j.1 := by
    apply digit_unique
    rw [hu,sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le (h.trans ?_) ?_)
    · rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) hp.le
    · rw [norm_neg,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) aux
  apply Prod.ext hi
  apply digit_unique
  unfold digits at h
  rw [hi, add_sub_add_left_eq_sub, ← mul_sub,norm_mul, sq] at h
  exact (le_of_mul_le_mul_left h np)

lemma distinct (i j : PermCode p) (h : (step a i)⁻¹ * step a j ∈ vertex a) : i = j := by
  let x := (digits j - digits i) / (a : ℚ_[p]) / (p : ℚ_[p])^2
  have hp := pn (p := p)
  have ha := norm_pos_iff.mpr a.ne_zero
  have e : step a i * U x = step a j := by
    rw [step_eq,step_eq,mul_assoc,scale,← mul_assoc,mulU]
    congr 2
    change digits i / (a : ℚ_[p]) + (p : ℚ_[p]) ^ 2 * x = _
    unfold x
    field_simp
    ring
  rw [← e,inv_mul_cancel_left,memU] at h
  unfold x at h
  rw [norm_div,norm_div,norm_pow,div_le_iff₀ (pow_pos np 2),div_le_iff₀ ha] at h
  apply uniq2
  apply h.trans
  field_simp
  exact le_rfl

def cone (p : ℕ) [Fact p.Prime] : Set (SL2 p) :=
  {g | g ∈ Borel p ∧ ‖g.val 0 0‖ ≤ 1}

lemma tri_step (i : PermCode p) : step a i ∈ Borel p ∧ (step a i).val 0 0 = (p : ℚ_[p]) := by
  rw [step_eq]
  generalize digits i / (a : ℚ_[p]) = x
  change ((U x).val * (D (πu p)).val) 1 0 = 0 ∧ ((U x).val * (D (πu p)).val) 0 0 = _
  simp [U,D,πu,Matrix.mul_apply,Fin.sum_univ_two]

lemma advance {g : SL2 p} (hg : g ∈ cone p) (i : PermCode p) :
    g * step a i ∈ Borel p ∧ ‖(g * step a i).val 0 0‖ < 1 := by
  obtain ⟨h0,h1⟩ := tri_step a i
  refine ⟨(Borel p).mul_mem hg.1 h0,?_⟩
  change (step a i).val 1 0 = 0 at h0
  change ‖(g.val * (step a i).val) 0 0‖ < 1
  rw [Matrix.mul_apply,Fin.sum_univ_two,h0,h1,mul_zero,add_zero,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hg.2).trans_lt Padic.norm_p_lt_one

lemma diagonal_shrink (x : SL2 p) (hx : x ∈ vertex a) (hb : x ∈ Borel p) :
    D (πu p) * x * (D (πu p))⁻¹ ∈ vertex a := by
  change x.val 1 0 = 0 at hb
  obtain ⟨u,v,w,z⟩ := (mem_vertex _ _).mp hx
  let d := D (πu p)
  have he : (d.val * x.val * d⁻¹.val) =
      !![x.val 0 0,(p : ℚ_[p])^2 * x.val 0 1; 0,x.val 1 1] := by
    have := pn (p := p)
    rw [SpecialLinearGroup.SL2_inv_expl]
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two, Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [d,D,πu,hb] <;> field_simp
  rw [mem_vertex]
  change ‖(d.val * x.val * d⁻¹.val) 0 0‖ ≤ 1 ∧ ‖(d.val * x.val * d⁻¹.val) 0 1‖ ≤ 1 / ‖(a : ℚ_[p])‖ ∧
    ‖(d.val * x.val * d⁻¹.val) 1 0‖ ≤ ‖(a : ℚ_[p])‖ ∧ ‖(d.val * x.val * d⁻¹.val) 1 1‖ ≤ 1
  rw [he]
  simp only [of_apply,cons_val_zero,cons_val_one,cons_val_fin_one,norm_mul,norm_pow]
  refine ⟨u,?_,by simp,z⟩
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)).trans v

lemma up (g : SL2 p) (hg : g ∈ cone p) (y : SL2 p) (hy : y ∈ cone p)
    (i j : PermCode p) (h : (g * step a i)⁻¹ * (y * step a j) ∈ vertex a) :
    g⁻¹ * y ∈ vertex a := by
  let k := (g * step a i)⁻¹ * (y * step a j)
  have hk : k ∈ Borel p := (Borel p).mul_mem ((Borel p).inv_mem (advance a hg i).1) (advance a hy j).1
  have v (z : PermCode p) : U (digits z / (a : ℚ_[p])) ∈ vertex a := by
    rw [memU,norm_div]
    exact div_le_div_of_nonneg_right (dsmall z) (norm_nonneg _)
  have eq : g⁻¹ * y = U (digits i / (a : ℚ_[p])) * (D (πu p) * k * (D (πu p))⁻¹) *
      (U (digits j / (a : ℚ_[p])))⁻¹ := by
    unfold k
    rw [step_eq,step_eq]
    group
  rw [eq]
  exact (vertex a).mul_mem ((vertex a).mul_mem (v i) (diagonal_shrink a k h hk)) ((vertex a).inv_mem (v j))

lemma avoid {g : SL2 p} (hg : g ∈ cone p) (i : PermCode p) : g * step a i ∉ vertex a := by
  have aux (k : SL2 p) (b : k ∈ Borel p) (hs : ‖k.val 0 0‖ < 1) (hk : k ∈ vertex a) : False := by
    have e := k.property
    change k.val 1 0 = 0 at b
    rw [det_fin_two,b,mul_zero,sub_zero] at e
    have hr := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hs ((mem_vertex a _).mp hk).2.2.2
    rw [← norm_mul,e,norm_one] at hr
    exact lt_irrefl _ hr
  exact aux _ (advance a hg i).1 (advance a hg i).2

def spread : Fan (vertex a) (vertex (πu p * a)) where
  sector := cone p
  origin := ⟨(Borel p).one_mem,by simp⟩
  down := step a
  inside g hg i := ⟨(advance a hg i).1,(advance a hg i).2.le⟩
  noroot _ hg i := avoid a hg i
  parent := up a
  fibers := distinct a
  transfer A := ⟨tube a A,recurrence a A⟩

lemma return_mem (g : SL2 p) (h : g ∈ vertex 1) :
    (D (πu p))⁻¹ * g * D (πu p) ∈ vertex (πu p * πu p) := by
  let d := D (πu p)
  have hp := pn (p := p)
  have he : d⁻¹.val * g.val * d.val =
      !![g.val 0 0, g.val 0 1 / (p : ℚ_[p])^2; (p : ℚ_[p])^2 * g.val 1 0, g.val 1 1] := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [d,D,πu] <;> field_simp
  rw [mem_vertex] at h ⊢
  simp only [Units.val_one,norm_one,div_one] at h
  have eq : ((D (πu p))⁻¹ * g * D (πu p)).val = _ := he
  rw [eq]
  simp only [πu,Units.val_mul,Units.val_mk0,of_apply,cons_val_one,cons_val_zero,cons_val_fin_one,
    norm_mul,norm_div,norm_pow]
  rw [← sq ‖(p : ℚ_[p])‖]
  exact ⟨h.1, div_le_div_of_nonneg_right h.2.1 (sq_nonneg _),
    mul_le_of_le_one_right (sq_nonneg _) h.2.2.1, h.2.2.2⟩

lemma ds_rank (A : SmoothRep (SL2 p)) (h : IsSquareIntegrable A) :
    rank (vertex 1) A = rank (vertex (πu p)) A := by
  have le (a : ℚ_[p]ˣ) := (spread a).ineq (vertex_open a) (vertex_compact a)
    (vertex_open _) (vertex_compact _) A h
  apply le_antisymm (by simpa using le 1)
  apply (le (πu p)).trans
  let d := D (πu p)
  have hf : ∀ x ∈ fixedSubspace A.ρ (vertex (πu p * πu p)), A.ρ d x ∈ fixedSubspace A.ρ (vertex 1) := by
    intro x hx g hg
    rw [← Module.End.mul_apply,← map_mul,show g * d = d * (d⁻¹ * g * d) by group,
      map_mul,Module.End.mul_apply,hx _ (return_mem g hg)]
  let F := (A.ρ d).restrict hf
  have ht : Function.Injective F := by
    intro x y he
    have eq : A.ρ d x.val = A.ρ d y.val := congrArg Subtype.val he
    have eq' := congrArg (A.ρ d⁻¹) eq
    simp only [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at eq'
    exact Subtype.ext eq'
  have : FiniteDimensional ℂ (fixedSubspace A.ρ (vertex (1 : ℚ_[p]ˣ))) :=
    A.admissible _ (vertex_open _) (vertex_compact _)
  exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective ht)

lemma sufficient
    (witness : ∃ A : SmoothRep (SL2 p), rank (vertex 1) A ≠ rank (vertex (πu p)) A) :
    Submodule.span ℚ (ParabolicIndDiscreteSeriesSet p) ≠ ⊤ :=
  criterion _ _ (vertex_open _) (vertex_compact _) (vertex_open _) (vertex_compact _)
    ds_rank (principal_equal _ _) witness
end Obstruction
end

open OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

lemma sm_image (h : IsSmooth ρ) (f : V →ₗ[ℂ] W)
    (hf : ∀ g v, f (ρ g v) = τ g (f v)) (hs : Function.Surjective f) : IsSmooth τ := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  let S := (fun j => g⁻¹ * j) ⁻¹' {k | ρ k x = x}
  refine ⟨S,?_,(h x).preimage (continuous_const.mul continuous_id),by simp [S]⟩
  intro k hk
  change ρ (g⁻¹ * k) x = x at hk
  change τ k (f x) = f x
  rw [← hf, show k = g * (g⁻¹ * k) by group,map_mul,Module.End.mul_apply,hk,hf]
  exact hg

lemma ad_image (h : IsSmooth ρ) (ha : IsAdmissible ρ) (f : V →ₗ[ℂ] W)
    (hf : ∀ g v, f (ρ g v) = τ g (f v)) (hs : Function.Surjective f) : IsAdmissible τ := by
  intro K ko kc
  have := ha _ ko kc
  apply FiniteDimensional.of_surjective (fixedMap K f hf)
  rintro ⟨w,hw⟩
  obtain ⟨x,hx⟩ := hs w
  obtain ⟨z,hz,he⟩ := lift_fixed h K kc f hf hw hx
  exact ⟨⟨z,hz⟩,Subtype.ext he⟩

abbrev R (G : Type) [Group G] := MonoidAlgebra ℂ G
local instance scGroupModule {M : Type} [AddCommGroup M] [Module (R G) M] :
    @Module ℂ (RestrictScalars ℂ (R G) M) _ (inferInstance : AddCommGroup (RestrictScalars ℂ (R G) M)).toAddCommMonoid :=
  RestrictScalars.module ℂ (R G) M
section
variable {M N : Type} [AddCommGroup M] [Module (R G) M] [AddCommGroup N] [Module (R G) N]

def push (f : M →ₗ[R G] N) : RestrictScalars ℂ (R G) M →ₗ[ℂ] RestrictScalars ℂ (R G) N where
  toFun := fun x => (RestrictScalars.addEquiv _ _ _).symm (f (RestrictScalars.addEquiv _ _ _ x))
  map_add' x y := by simp
  map_smul' c x := map_smul f (algebraMap ℂ (R G) c) _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma push_equiv (f : M →ₗ[R G] N) (g : G) (v : RestrictScalars ℂ (R G) M) :
    push f (Representation.ofModule M g v) = Representation.ofModule N g (push f v) :=
  map_smul f (MonoidAlgebra.of ℂ G g) _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma push_sur (f : M →ₗ[R G] N) (h : Function.Surjective f) : Function.Surjective (push f) := by
  intro y
  obtain ⟨x,hx⟩ := h (RestrictScalars.addEquiv _ _ _ y)
  exact ⟨(RestrictScalars.addEquiv _ _ _).symm x, congrArg (RestrictScalars.addEquiv _ _ _).symm hx⟩

local instance moduleAdd : AddCommGroup (Representation.ofModule (k := ℂ) (G := G) M).asModule := inferInstanceAs (AddCommGroup M)
omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma finite_simple [IsSimpleModule (R G) M] :
    IsSimpleModule (R G) (Representation.ofModule (k := ℂ) (G := G) M).asModule ∧
    IsFiniteLength (R G) (Representation.ofModule (k := ℂ) (G := G) M).asModule := by
  let π := Representation.ofModule (k := ℂ) (G := G) M
  let e : π.asModule ≃ₗ[R G] M :=
    { π.asModuleEquiv.toAddEquiv.trans (RestrictScalars.addEquiv _ _ _) with
      map_smul' := fun c x => Representation.smul_ofModule_asModule M c x }
  have : IsSimpleModule (R G) π.asModule := IsSimpleModule.congr e
  refine ⟨this,?_⟩
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance,inferInstance⟩
end

def inc (ρ : Representation ℂ G V) (S : Submodule (R G) ρ.asModule) :
    RestrictScalars ℂ (R G) S →ₗ[ℂ] V where
  toFun x := ρ.asModuleEquiv ((RestrictScalars.addEquiv ℂ (R G) S x).val)
  map_add' x y := by simp
  map_smul' c x := by
    change ρ.asModuleEquiv ((algebraMap ℂ (R G) c) •
      (RestrictScalars.addEquiv ℂ (R G) S x).val) = c • _
    rw [ρ.asModuleEquiv_map_smul,AlgHom.commutes]
    rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma inc_eq (S : Submodule (R G) ρ.asModule) (g : G) (v : RestrictScalars ℂ (R G) S) :
    inc ρ S (Representation.ofModule S g v) = ρ g (inc ρ S v) := by
  apply ρ.asModuleEquiv.symm.injective
  rw [ρ.asModuleEquiv_symm_map_rho]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma inc_inj (S : Submodule (R G) ρ.asModule) : Function.Injective (inc ρ S) := by
  intro x y h
  exact (RestrictScalars.addEquiv ℂ (R G) S).injective
    (Subtype.ext (ρ.asModuleEquiv.injective h))


lemma inherit_sub (h : IsSmooth ρ) (ha : IsAdmissible ρ) (f : W →ₗ[ℂ] V)
    (hf : ∀ g v, f (τ g v) = ρ g (f v)) (hi : Function.Injective f) :
    IsSmooth τ ∧ IsAdmissible τ := by
  constructor
  · intro v
    simpa only [← hf, hi.eq_iff] using h (f v)
  · intro K ko kc
    have := ha _ ko kc
    apply FiniteDimensional.of_injective (fixedMap K f hf)
    exact fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))

lemma inherits (S : Submodule (R G) ρ.asModule) (h : IsSmooth ρ) (ha : IsAdmissible ρ) :
    IsSmooth (Representation.ofModule (k := ℂ) (G := G) S) ∧
    IsAdmissible (Representation.ofModule (k := ℂ) (G := G) S) :=
  inherit_sub (τ := Representation.ofModule S) h ha (inc ρ S) (inc_eq S) (inc_inj S)

omit [IsTopologicalGroup G] in
lemma gen_simple {A : SmoothRep G} (h : IsSimpleModule (R G) A.ρ.asModule)
    {v : A.V} (hv : v ≠ 0) (l : A.V →ₗ[ℂ] ℂ) (hl : ∀ g, l (A.ρ g v) = 0) : l = 0 := by
  let y := A.ρ.asModuleEquiv.symm v
  let S := Submodule.span (R G) ({y} : Set A.ρ.asModule)
  have hS : S = ⊤ := by
    have hs : y ∈ S := Submodule.subset_span (Set.mem_singleton _)
    rcases eq_bot_or_eq_top S with he|he
    · rw [he,Submodule.mem_bot] at hs
      exact (hv (A.ρ.asModuleEquiv.symm.map_eq_zero_iff.mp hs)).elim
    · exact he
  ext x
  have hx : A.ρ.asModuleEquiv.symm x ∈ S := by rw [hS]; trivial
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hx
  have hh (r : R G) : l (A.ρ.asModuleEquiv (r • y)) = 0 := by
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      unfold y
      rw [← A.ρ.asModuleEquiv_symm_map_rho,LinearEquiv.apply_symm_apply,hl]
    | add a b ha hb => rw [add_smul,map_add,map_add,ha,hb,add_zero]
    | smul c r ih =>
      rw [A.ρ.asModuleEquiv_map_smul] at ih ⊢
      rw [map_smul,LinearMap.smul_apply,map_smul,ih,smul_zero]
  simpa [hr] using hh r

lemma simple_quot (sm : IsSmooth ρ) (ad : IsAdmissible ρ) (K : Subgroup G)
    (v : V) (h0 : v ≠ 0) (hk : v ∈ fixedSubspace ρ K)
    {I : Type} [Fintype I] (r : I → G) (hr : ∑ i, ρ (r i) v = 0) :
    ∃ A : SmoothRep G, IsSimpleModule (R G) A.ρ.asModule ∧
      ∃ w : A.V, w ≠ 0 ∧ w ∈ fixedSubspace A.ρ K ∧ ∑ i, A.ρ (r i) w = 0 := by
  let y := ρ.asModuleEquiv.symm v
  let S := Submodule.span (R G) ({y} : Set ρ.asModule)
  let z : S := ⟨y,Submodule.subset_span (Set.mem_singleton _)⟩
  have hz : z ≠ 0 := fun h => h0 (ρ.asModuleEquiv.symm.map_eq_zero_iff.mp (congrArg Subtype.val h))
  have : Nontrivial S := ⟨z,0,hz⟩
  have : Module.Finite (R G) S := Module.Finite.span_singleton _ y
  obtain hh|⟨m,hm,_⟩ := IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule (R G) S)
  · exact (bot_ne_top hh).elim
  have : IsSimpleModule (R G) (S ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm
  have hn : m.mkQ z ≠ 0 := by
    intro he
    have hzm : z ∈ m := (Submodule.Quotient.mk_eq_zero m).mp he
    apply hm.1
    apply eq_top_iff.mpr
    intro w _
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp w.property
    rw [show w = b • z from Subtype.ext hb.symm]
    exact m.smul_mem b hzm
  let π := Representation.ofModule (k := ℂ) (G := G) S
  let σ := Representation.ofModule (k := ℂ) (G := G) (S ⧸ m)
  let x := (RestrictScalars.addEquiv ℂ (R G) S).symm z
  have hx : inc ρ S x = v := rfl
  have hs : ∀ k ∈ K, π k x = x := by
    intro k h
    apply inc_inj S
    rw [inc_eq, hx,hk _ h]
  have hr' : ∑ i, π (r i) x = 0 := by
    apply inc_inj S
    rw [map_sum,map_zero]
    simp only [π,inc_eq,hx,hr]
  obtain ⟨sm',ad'⟩ := inherits S sm ad
  let f := push m.mkQ
  have hf : ∀ g u, f (π g u) = σ g (f u) := push_equiv _
  have sur : Function.Surjective f := push_sur _ (Submodule.mkQ_surjective m)
  have H := finite_simple (G := G) (M := S ⧸ m)
  let A : SmoothRep G := {
    V := RestrictScalars ℂ (R G) (S ⧸ m)
    ρ := σ
    smooth := sm_image sm' f hf sur
    admissible := ad_image sm' ad' f hf sur
    finiteLength := H.2 }
  refine ⟨A,H.1,f x,?_,?_,?_⟩
  · exact hn
  · intro k h
    change σ k (f x) = f x
    rw [← hf,hs _ h]
  · change ∑ i, σ (r i) (f x) = 0
    simp only [← hf,← map_sum,hr',map_zero]
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime]
def charB (b : Borel p) : ℂ := (-(p : ℂ)) ^ (b.val.val 1 1).valuation

def Model (p : ℕ) [Fact p.Prime] :
    Submodule ℂ (SL2 p → ℂ) where
  carrier := {f : SL2 p → ℂ |
    (∃ K : Subgroup (SL2 p), IsOpen (K : Set (SL2 p)) ∧ ∀ g, ∀ k ∈ K, f (g * k) = f g) ∧
    ∀ (b : Borel p) (g : SL2 p), f (b.1 * g) = charB b * f g}
  add_mem' {f₁ f₂} h₁ h₂ := by
    refine ⟨?_, fun b g => by simp [h₁.2 b g, h₂.2 b g,mul_add]⟩
    rcases h₁.1 with ⟨K₁, hK₁, hf₁⟩
    rcases h₂.1 with ⟨K₂, hK₂, hf₂⟩
    exact ⟨K₁ ⊓ K₂, hK₁.inter hK₂, fun g k hk => by simp [hf₁ g k hk.1, hf₂ g k hk.2]⟩
  zero_mem' := ⟨⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩
  smul_mem' c {f} hf := by
    refine ⟨?_, fun b g => by simp [hf.2 b g,mul_left_comm]⟩
    rcases hf.1 with ⟨K, hK, hfK⟩
    exact ⟨K, hK, fun g k hk => by simp [hfK g k hk]⟩
noncomputable def action (p : ℕ) [Fact p.Prime] :
    Representation ℂ (SL2 p) (Model p) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun x => f.1 (x * g), by
          refine ⟨?_, fun b x => by
            have := f.2.2 b (x * g)
            simpa [mul_assoc] using this⟩
          rcases f.2.1 with ⟨K, hK, hfK⟩
          refine ⟨{
            carrier := {y : SL2 p | g⁻¹ * y * g ∈ K}
            mul_mem' := fun {y₁ y₂} hy₁ hy₂ => by
              have : g⁻¹ * (y₁ * y₂) * g = (g⁻¹ * y₁ * g) * (g⁻¹ * y₂ * g) := by group
              change g⁻¹ * (y₁ * y₂) * g ∈ K
              rw [this]
              exact K.mul_mem hy₁ hy₂
            one_mem' := by simp
            inv_mem' := fun {y} hy => by
              have : g⁻¹ * y⁻¹ * g = (g⁻¹ * y * g)⁻¹ := by group
              change g⁻¹ * y⁻¹ * g ∈ K
              rw [this]
              exact K.inv_mem hy
          }, ?_, ?_⟩
          · exact hK.preimage ((continuous_const.mul continuous_id).mul continuous_const)
          · intro x k hk
            change f.1 (x * k * g) = f.1 (x * g)
            have hmul : x * k * g = (x * g) * (g⁻¹ * k * g) := by group
            rw [hmul, hfK (x * g) (g⁻¹ * k * g) hk]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

lemma act_smooth : IsSmooth (action p) := by
  intro v
  obtain ⟨K,ko,h⟩ := v.property.1
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun j => g⁻¹ * j) ⁻¹' (K : Set (SL2 p)),?_,
    ko.preimage (continuous_const.mul continuous_id),by simp⟩
  intro k hk
  change action p k v = v
  have aux : action p (g⁻¹ * k) v = v := Subtype.ext (funext fun i => h i _ hk)
  rw [show k = g * (g⁻¹ * k) by group,map_mul,Module.End.mul_apply,aux]
  exact hg

lemma act_adm : IsAdmissible (action p) := by
  intro H ho _
  let K := vertex (1 : ℚ_[p]ˣ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (vertex_compact _)
  have : DiscreteTopology (SL2 p ⧸ H) := QuotientGroup.discreteTopology_iff.mpr ho
  let q : K → SL2 p ⧸ H := fun k => k.val
  have hq : Continuous q := continuous_quotient_mk'.comp continuous_subtype_val
  let X := Set.range q
  have : Finite X := (isCompact_range hq).finite_of_discrete
  choose s hs using (show ∀ x : X, ∃ k, q k = x.val from fun x => x.property)
  let F : fixedSubspace (action p) H →ₗ[ℂ] X → ℂ := {
    toFun := fun v x => v.val.val (s x).val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  letI := Fintype.ofFinite X
  refine FiniteDimensional.of_injective F ?_
  intro v w eq
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨b,k,rfl⟩ := vertex_decomp (1 : ℚ_[p]ˣ) g
  let x : X := ⟨q k,k,rfl⟩
  have val (f : fixedSubspace (action p) H) : f.val.val k.val = F f x := by
    have he : q k = q (s x) := (hs x).symm
    have hm := f.property _ (QuotientGroup.eq.mp he.symm)
    have hh : f.val.val ((s x).val * ((s x).val⁻¹ * k.val)) = f.val.val (s x).val :=
      congrArg (fun a : Model p => a.val (s x).val) hm
    rw [mul_inv_cancel_left] at hh
    exact hh
  rw [v.val.property.2,w.val.property.2,val v,val w,eq]
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime]
abbrev K (p : ℕ) [Fact p.Prime] := vertex (1 : ℚ_[p]ˣ)
abbrev L (p : ℕ) [Fact p.Prime] := vertex (πu p)
def pick (g : SL2 p) (i : Fin 2) := if ‖g.val i 0‖ ≤ ‖g.val i 1‖ then g.val i 1 else g.val i 0
def size (g : SL2 p) (i : Fin 2) := max ‖g.val i 0‖ ‖g.val i 1‖
lemma pick_size (g : SL2 p) (i : Fin 2) : ‖pick g i‖ = size g i := by
  unfold pick size
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (le_of_not_ge ‹_›)).symm

lemma weak (g k : SL2 p) (i : Fin 2) (hk : k ∈ K p) : size (g * k) i ≤ size g i := by
  have aux (j : Fin 2) : ‖(g.val * k.val) i j‖ ≤ size g i := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    have hh (r : Fin 2) : ‖k.val r j‖ ≤ 1 := by
      simpa [w] using hk r j
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hh 0)).trans (le_max_left _ _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hh 1)).trans (le_max_right _ _)
  exact max_le (aux 0) (aux 1)

lemma isom (g k : SL2 p) (i : Fin 2) (hk : k ∈ K p) : size (g * k) i = size g i := by
  refine le_antisymm (weak g k i hk) ?_
  simpa using weak (g*k) k⁻¹ i ((K p).inv_mem hk)

lemma bottom (g : SL2 p) : pick g 1 ≠ 0 := by
  intro e
  have h := pick_size g 1
  rw [e,norm_zero,size] at h
  have h1 : g.val 1 0 = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans h.ge)
  have h2 : g.val 1 1 = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans h.ge)
  have hd := g.property
  rw [det_fin_two,h1,h2] at hd
  simp at hd

lemma veq (x y : ℚ_[p]) (hx : x ≠ 0) (hy : y ≠ 0) (he : ‖x‖ = ‖y‖) :
    x.valuation = y.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy] at he
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact neg_injective ((zpow_right_strictMono₀ hp).injective he)

def sph (p : ℕ) [Fact p.Prime] : Model p := by
  refine ⟨fun g => (-(p : ℂ)) ^ (pick g 1).valuation, ⟨K p,vertex_open _,?_⟩,?_⟩
  · intro g k hk
    dsimp only
    rw [veq _ _ (bottom (g*k)) (bottom g) (by rw [pick_size,pick_size,isom g k 1 hk])]
  · intro b g
    have hz : b.val.val 1 0 = 0 := b.property
    have hb : b.val.val 1 1 ≠ 0 := by
      intro he
      have hd := b.val.property
      rw [det_fin_two,hz,he] at hd
      simp at hd
    have hx : pick (b.val * g) 1 = b.val.val 1 1 * pick g 1 := by
      unfold pick
      change (if ‖(b.val.val * g.val) 1 0‖ ≤ ‖(b.val.val * g.val) 1 1‖ then
        (b.val.val * g.val) 1 1 else (b.val.val * g.val) 1 0) = _
      simp only [Matrix.mul_apply,Fin.sum_univ_two,hz,zero_mul,zero_add,norm_mul,
        mul_le_mul_iff_right₀ (norm_pos_iff.mpr hb)]
      split <;> rfl
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    dsimp only
    rw [hx,Padic.valuation_mul hb (bottom g),zpow_add₀ (neg_ne_zero.mpr hp)]
    rfl

lemma eval_one : (sph p).val 1 = 1 := by
  simp [sph,pick,Padic.valuation_one]

lemma sph_fixed : sph p ∈ fixedSubspace (action p) (K p) := by
  intro k hk
  apply Subtype.ext
  funext g
  change (-(p : ℂ)) ^ (pick (g*k) 1).valuation = (-(p : ℂ)) ^ (pick g 1).valuation
  rw [veq _ _ (bottom (g*k)) (bottom g) (by rw [pick_size,pick_size,isom g k 1 hk])]

lemma across : (sph p).val (W (πu p)) = -(p : ℂ) := by
  simp [sph,pick,W,πu,(Fact.out : p.Prime).ne_zero]

lemma unip (x : ℚ_[p]) : (sph p).val (U x) = 1 := by
  simp [sph,pick,U,Padic.valuation_one]

variable (a : ℚ_[p]ˣ)
lemma translat {K : Subgroup (SL2 p)} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (SL2 p) V}
    (v : fixedSubspace ρ K) (x y : SL2 p) (h : y⁻¹ * x ∈ K) :
    ρ x v.val = ρ y v.val := by
  calc
    _ = ρ (y * (y⁻¹ * x)) v.val := by simp
    _ = _ := by rw [map_mul,Module.End.mul_apply,v.property _ h]

def tubeAux {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (SL2 p) V) : fixedSubspace ρ (vertex a) →ₗ[ℂ]
    fixedSubspace ρ (vertex (πu p * a)) where
  toFun v := ⟨∑ i, ρ (neighbors a i) v.val,by
    intro k hk
    have h (i) := cover a _ ((vertex _).mul_mem hk (neighbors_in a i))
    choose f hf using h
    have inj : Function.Injective f := by
      intro i j e
      have hi := hf i
      rw [e] at hi
      apply inject a
      have aux := (vertex a).mul_mem ((vertex a).inv_mem hi) (hf j)
      convert aux using 1
      group
    let σ := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    rw [map_sum]
    refine Fintype.sum_equiv σ _ _ (fun i => ?_)
    rw [← Module.End.mul_apply, ← map_mul]
    exact translat v _ _ (hf i)⟩
  map_add' x y := by apply Subtype.ext; simp [Finset.sum_add_distrib]
  map_smul' c x := by apply Subtype.ext; simp [Finset.smul_sum]


lemma cancel_sph : ∑ i, action p (neighbors (1 : ℚ_[p]ˣ) i) (sph p) = 0 := by
  let v : fixedSubspace (action p) (K p) := ⟨sph p,sph_fixed⟩
  let w := tubeAux 1 (action p) v
  have h : w.val.val 1 = 0 := by
    let ev : Model p →ₗ[ℂ] ℂ := {
      toFun := fun f => f.val 1
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
    change ev (∑ i, action p (neighbors (1 : ℚ_[p]ˣ) i) (sph p)) = 0
    rw [map_sum]
    have E (i) : ev (action p (neighbors (1 : ℚ_[p]ˣ) i) (sph p)) =
        (sph p).val (neighbors 1 i) := by
      change (sph p).val (1 * _) = _
      rw [one_mul]
    simp_rw [E]
    rw [Fintype.sum_option]
    simp only [neighbors,across,u,unip,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,neg_add_cancel]
  change w.val = 0
  apply Subtype.ext
  funext g
  obtain ⟨b,k,rfl⟩ := vertex_decomp (πu p * 1) g
  have eq : w.val.val (1 * k.val) = w.val.val 1 :=
    congrArg (fun f : Model p => f.val 1) (w.property k.val k.property)
  rw [one_mul] at eq
  change w.val.val (b.val * k.val) = 0
  rw [w.val.property.2, eq,h,mul_zero]
end Obstruction
end

open Matrix OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime]

def aligned (g : SL2 p) : Prop := ‖(p : ℚ_[p])‖ * size g 0 ≤ size g 1

lemma rotate (g : SL2 p) (h : ¬aligned g) : aligned (W (πu p) * g) := by
  have hp := np (p := p)
  have eq1 (j : Fin 2) : ‖(W (πu p) * g).val 0 j‖ = ‖(p : ℚ_[p])‖⁻¹ * ‖g.val 1 j‖ := by
    change ‖((W (πu p)).val * g.val) 0 j‖ = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp [W,πu,norm_mul]
  have eq2 (j : Fin 2) : ‖(W (πu p) * g).val 1 j‖ = ‖(p : ℚ_[p])‖ * ‖g.val 0 j‖ := by
    change ‖((W (πu p)).val * g.val) 1 j‖ = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp [W,πu,norm_mul]
  unfold aligned size at *
  rw [eq1,eq1,eq2,eq2,← mul_max_of_nonneg _ _ (inv_nonneg.mpr hp.le),
    ← mul_max_of_nonneg _ _ hp.le,mul_inv_cancel_left₀ hp.ne']
  exact (lt_of_not_ge h).le

lemma cartan_b (b : Borel p) (h : aligned b.val) :
    ∃ n : ℕ, ∃ l ∈ L p, b.val = l * D (πu p ^ n) := by
  let x := b.val.val 0 0
  let y := b.val.val 0 1
  let z := b.val.val 1 1
  have hb : b.val.val 1 0 = 0 := b.property
  have hd : x * z = 1 := by
    have h' := b.val.property
    rw [det_fin_two,hb,mul_zero,sub_zero] at h'
    exact h'
  have hx := left_ne_zero_of_mul_eq_one hd
  have hz := right_ne_zero_of_mul_eq_one hd
  have hm : ‖x‖ * ‖z‖ = 1 := by rw [← norm_mul,hd,norm_one]
  have hp := np (p := p)
  have he : ‖(p : ℚ_[p])‖ * max ‖x‖ ‖y‖ ≤ ‖z‖ := by
    unfold aligned size at h
    rw [hb,norm_zero,max_eq_right (norm_nonneg _)] at h
    exact h
  have h0 : ‖x‖ ≤ 1 := by
    by_contra! hn
    have aux : ‖z‖ < 1 := by
      by_contra! e
      have vv := mul_le_mul_of_nonneg_left e (norm_nonneg x)
      rw [hm,mul_one] at vv
      exact hn.not_ge vv
    have := (mul_lt_mul_of_pos_left (hn.trans_le (le_max_left _ ‖y‖)) hp).trans_le he
    rw [mul_one] at this
    exact this.not_ge (small aux)
  have hv := (Padic.norm_le_one_iff_val_nonneg x).mp h0
  let n := x.valuation.toNat
  let t := πu p ^ n
  have ht : ‖(t : ℚ_[p])‖ = ‖x‖ := by
    change ‖((πu p ^ n : ℚ_[p]ˣ) : ℚ_[p])‖ = _
    rw [Units.val_pow_eq_pow_val]
    change ‖(p : ℚ_[p]) ^ n‖ = _
    rw [Padic.norm_p_pow,Padic.norm_eq_zpow_neg_valuation hx,Int.toNat_of_nonneg hv]
  refine ⟨n,b.val * (D t)⁻¹,?_,inv_mul_cancel_right _ _ |>.symm⟩
  rw [mem_vertex]
  have ha : (b.val * (D t)⁻¹).val =
      !![x * (t : ℚ_[p])⁻¹, y * (t : ℚ_[p]); 0,z * (t : ℚ_[p])] := by
    change b.val.val * (D t)⁻¹.val = _
    rw [SpecialLinearGroup.SL2_inv_expl]
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [x,y,z,hb,D]
  rw [ha]
  simp only [of_apply,cons_val_zero,cons_val_one,cons_val_fin_one,norm_mul,norm_inv,ht]
  refine ⟨by rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)],?_,by simp,by rw [mul_comm,hm]⟩
  change ‖y‖ * ‖x‖ ≤ 1 / ‖(p : ℚ_[p])‖
  rw [le_div_iff₀ hp]
  calc
    _ = ‖x‖ * (‖(p : ℚ_[p])‖ * ‖y‖) := by ring
    _ ≤ ‖x‖ * ‖z‖ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le).trans he) (norm_nonneg _)
    _ = 1 := hm

lemma cartan (g : SL2 p) : ∃ n : ℕ, ∃ l ∈ L p, ∃ k ∈ K p, g = l * D (πu p ^ n) * k := by
  obtain ⟨r,hr,ha⟩ : ∃ r ∈ L p, aligned (r*g) := by
    by_cases h : aligned g
    · exact ⟨1,(L p).one_mem,by rwa [one_mul]⟩
    exact ⟨W (πu p),memW _,rotate g h⟩
  obtain ⟨b,k,h⟩ := vertex_decomp 1 (r*g)
  rw [h,aligned,isom _ _ _ k.property,isom _ _ _ k.property] at ha
  obtain ⟨n,l,hl,e⟩ := cartan_b b ha
  refine ⟨n,r⁻¹*l,(L p).mul_mem ((L p).inv_mem hr) hl,k.val,k.property,?_⟩
  rw [e] at h
  rw [mul_assoc,mul_assoc,← mul_assoc l,← h,inv_mul_cancel_left]

lemma mulD (a b : ℚ_[p]ˣ) : D a * D b = D (a * b) := by
  apply Subtype.ext
  change (D a).val * (D b).val = _
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [D,mul_comm]

lemma firstD : D (1 : ℚ_[p]ˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

lemma scale_right (n : ℕ) (z : PermCode p) :
    ∃ l ∈ L p, D (πu p ^ n) * step 1 z = l * D (πu p ^ (n+1)) := by
  rw [step_eq,← mul_assoc,scale,mul_assoc,mulD,pow_succ (πu p) n]
  refine ⟨_,?_,rfl⟩
  unfold L
  rw [memU,norm_mul,norm_pow,norm_div,Units.val_one,norm_one,div_one]
  have hn : ‖((πu p ^ n : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
    rw [Units.val_pow_eq_pow_val,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  refine (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hn) (norm_nonneg _) (dsmall z)).trans ?_
  change (1:ℝ) ≤ 1 / ‖(p : ℚ_[p])‖
  rw [le_div_iff₀ np,one_mul]
  exact Padic.norm_p_lt_one.le
end Obstruction
end

open OMA.S_mo_386058
noncomputable section
namespace Obstruction
variable {p : ℕ} [Fact p.Prime]

lemma vanish (A : SmoothRep (SL2 p)) (simple : IsSimpleModule (R (SL2 p)) A.ρ.asModule)
    (v : fixedSubspace A.ρ (K p)) (hn : v.val ≠ 0) (hz : tube 1 A v = 0)
    (l : A.V →ₗ[ℂ] ℂ) (hl : ∀ k ∈ L p, ∀ x, l (A.ρ k x) = l x) : l = 0 := by
  have h1 : l v.val = 0 := by
    have hq : ∑ i, A.ρ (neighbors (1 : ℚ_[p]ˣ) i) v.val = 0 := congrArg Subtype.val hz
    have hh := congrArg l hq
    have hmem (i) : neighbors (1 : ℚ_[p]ˣ) i ∈ L p := by
      simpa [L] using neighbors_in (1 : ℚ_[p]ˣ) i
    rw [map_sum,map_zero] at hh
    simp_rw [fun i => hl _ (hmem i) v.val] at hh
    have hn1 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    simpa [Finset.sum_const,nsmul_eq_mul,hn1] using hh
  have diag (n : ℕ) : l (A.ρ (D (πu p ^ n)) v.val) = 0 := by
    induction n with
    | zero => simpa [firstD] using h1
    | succ n ih =>
      let i : Fin p := ⟨0,(Fact.out : p.Prime).pos⟩
      have hrec := congrArg (fun x => l (A.ρ (D (πu p ^ n)) x)) (recurrence 1 A v hz i)
      have step' (j : Fin p) :
          l (A.ρ (D (πu p ^ n)) (A.ρ (step 1 (i,j)) v.val)) =
          l (A.ρ (D (πu p ^ (n+1))) v.val) := by
        obtain ⟨a,ha,he⟩ := scale_right n (i,j)
        rw [← Module.End.mul_apply,← map_mul,he,map_mul,Module.End.mul_apply,hl _ ha]
      have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      simp only [map_sum,map_neg,step',ih,neg_zero,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul] at hrec
      exact (mul_eq_zero.mp hrec).resolve_left hp
  apply gen_simple simple hn l
  intro g
  obtain ⟨n,a,ha,k,hk,rfl⟩ := cartan g
  rw [map_mul,Module.End.mul_apply,v.property _ hk,map_mul,Module.End.mul_apply,hl a ha,diag]

lemma witness (p : ℕ) [Fact p.Prime] : ∃ A : SmoothRep (SL2 p), rank (K p) A ≠ rank (L p) A := by
  have hn : sph p ≠ 0 := fun h => by
    have he := eval_one (p := p)
    rw [h] at he
    exact zero_ne_one he
  obtain ⟨A,simple,w,hw,hk,hr⟩ :=
    simple_quot act_smooth act_adm (K p) (sph p) hn sph_fixed (neighbors 1) cancel_sph
  let v : fixedSubspace A.ρ (K p) := ⟨w,hk⟩
  have hz : tube 1 A v = 0 := Subtype.ext hr
  have : Subsingleton (fixedSubspace A.ρ (L p)) := by
    suffices h : ∀ x : fixedSubspace A.ρ (L p), x = 0 from
      ⟨fun x y => (h x).trans (h y).symm⟩
    intro x
    apply Subtype.ext
    change x.val = 0
    by_contra hx
    obtain ⟨l,hl,he⟩ := separate A _ (vertex_compact (πu p)) x.property hx
    exact hl (by rw [vanish A simple v hw hz l he];rfl)
  have : FiniteDimensional ℂ (fixedSubspace A.ρ (K p)) := A.admissible _ (vertex_open _) (vertex_compact _)
  have : Nontrivial (fixedSubspace A.ρ (K p)) := ⟨v,0,fun e => hw (congrArg Subtype.val e)⟩
  refine ⟨A,?_⟩
  unfold rank
  have zero : Module.finrank ℂ (fixedSubspace A.ρ (L p)) = 0 := Module.finrank_zero_of_subsingleton
  rw [zero,Nat.cast_zero]
  apply Nat.cast_ne_zero.mpr
  exact (Module.finrank_pos (R := ℂ) (M := fixedSubspace A.ρ (K p))).ne'

end Obstruction
end
theorem OMA.solution : type_of% @OMA.S_mo_386058.main := by
  intro p hp
  exact Obstruction.sufficient (Obstruction.witness p)
