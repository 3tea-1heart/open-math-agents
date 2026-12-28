import OMAReductions.R_arxiv_2511_03668_R3_H2_R1_H1_R2_H1_R1
import Mathlib

/- Positive semidefinite component in @Antimony67's Borsuk reduction.
Prepared by Codex for GearoidDC. The root diagram argument handles
ranks at least nine. For smaller ranks we choose a basis for which
the number of short edges is closest to the rank minus one.
All inverse matrices, relabelings and colorings are checked in Lean.
The quadratic evaluations for the coloring tables share one integer
whose base-2^24 digits are the shifted values of the quadratic form.
The digit bounds and extraction rule are proved below. -/

namespace BorsukAudit
open Matrix
open scoped Classical MatrixOrder
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem realize_gram {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (h : M.PosSemidef) :
    ∃ v : I → E M.rank, ∀ i j, inner ℝ (v i) (v j) = M i j := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose] at hB
  let e := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  let S := Submodule.span ℝ (Set.range B.col)
  let W : Submodule ℝ (EuclideanSpace ℝ I) := S.map e.toLinearMap
  have rankW : Module.finrank ℝ W = M.rank := by
    change Module.finrank ℝ (S.map e.toLinearMap) = _
    rw [e.finrank_map_eq, hB, Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols]
  let w : I → W := fun i =>
    ⟨e (B.col i), Submodule.mem_map.mpr
      ⟨B.col i, Submodule.subset_span (Set.mem_range_self i),rfl⟩⟩
  let A := (stdOrthonormalBasis ℝ W).reindex (finCongr rankW)
  refine ⟨fun i => A.repr (w i),?_⟩
  intro i j
  rw [A.repr.inner_map_map,W.coe_inner,EuclideanSpace.inner_eq_star_dotProduct]
  change B.col j ⬝ᵥ star (B.col i) = _
  rw [dotProduct_comm]
  exact (congrArg (fun N : Matrix I I ℝ => N i j) hB).symm

end BorsukAudit

namespace BorsukExceptional
open Matrix
def High : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (R : V → V → Prop)
    [DecidableRel R], (∀ i, R i i) → (∀ i j, R i j → R j i) →
    (∀ T : Finset V, T.Nonempty → (∀ i ∈ T, ∀ j, R i j → j ∈ T) → T = Finset.univ) →
    let A : Matrix V V ℝ := Matrix.of fun i j => if i = j then 2 else if R i j then 1 else 0
    A.PosSemidef → 9 ≤ A.rank →
      ∃ (s : ℕ) (N : Matrix V (Fin s) ℝ), A = N * Nᵀ ∧
          ∀ i, ∃ u v, ∀ j, j ≠ u → j ≠ v → N i j = 0

end BorsukExceptional

section
-- source RootBasis.lean

/- For GearoidDC. The positive-semidefinite branch of @Antimony67's reduction.
   Elementary construction of simple roots for a finite set of vectors of
   squared norm two and integral pairings. No root classification used. -/
namespace BorsukRoots
open Matrix Finset
open scoped RealInnerProductSpace Classical
noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype V] {v : V → E}

/-- Exactly the norm-two vectors of the integer span. -/
def roots (v : V → E) : Set E :=
  {x | x ∈ Submodule.span ℤ (Set.range v) ∧ ⟪x,x⟫ = 2}

omit [Fintype V] in
theorem integral (h : ∀ i j, ∃ z : ℤ, ⟪v i,v j⟫ = z)
    {x y : E} (hx : x ∈ Submodule.span ℤ (Set.range v))
    (hy : y ∈ Submodule.span ℤ (Set.range v)) : ∃ z : ℤ, ⟪x,y⟫ = z := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact h i j
  | zero_left => exact ⟨0,by simp⟩
  | zero_right => exact ⟨0,by simp⟩
  | add_left x y z _ _ _ a b =>
    obtain ⟨m,hm⟩ := a
    obtain ⟨n,hn⟩ := b
    exact ⟨m+n,by simp [inner_add_left,hm,hn]⟩
  | add_right x y z _ _ _ a b =>
    obtain ⟨m,hm⟩ := a
    obtain ⟨n,hn⟩ := b
    exact ⟨m+n,by simp [inner_add_right,hm,hn]⟩
  | smul_left r x y _ _ a =>
    obtain ⟨m,hm⟩ := a
    exact ⟨r*m,by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hm, Int.cast_mul]⟩
  | smul_right r x y _ _ a =>
    obtain ⟨m,hm⟩ := a
    exact ⟨r*m,by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm, Int.cast_mul]⟩

theorem finite_roots (d : ∀ i, ⟪v i,v i⟫ = 2)
    (h : ∀ i j, ∃ z : ℤ, ⟪v i,v j⟫ = z) : (roots v).Finite := by
  let f (x : E) (i : V) := ⟪x,v i⟫
  refine Set.Finite.of_injOn (f := f) ?_ ?_
    (Set.finite_range fun b : V → Fin 5 => fun i => ((b i).val : ℝ) - 2)
  · intro x hx
    have choice (i : V) : ∃ a : Fin 5, (a.val : ℝ) - 2 = f x i := by
      obtain ⟨z,hz⟩ := integral h hx.1 (Submodule.subset_span (Set.mem_range_self i))
      have l := real_inner_self_nonneg (x := x + v i)
      have u := real_inner_self_nonneg (x := x - v i)
      simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
        hx.2,d,real_inner_comm x (v i),hz] at l u
      have lo : -2 ≤ z := by exact_mod_cast (show (-2:ℝ) ≤ z by linarith)
      have hi : z ≤ 2 := by exact_mod_cast (show (z:ℝ) ≤ 2 by linarith)
      refine ⟨⟨(z+2).toNat,by omega⟩,?_⟩
      change ((z+2).toNat : ℝ) - 2 = ⟪x,v i⟫
      rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    choose b hb using choice
    exact ⟨b,funext hb⟩
  · intro x hx y hy e
    have mem := (Submodule.span ℤ (Set.range v)).sub_mem hx.1 hy.1
    have eq (z : E) (hz : z ∈ Submodule.span ℤ (Set.range v)) : ⟪x-y,z⟫ = 0 := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        exact (inner_sub_left ..).trans (sub_eq_zero.mpr (congrFun e i))
      | zero => simp
      | add _ _ _ _ a b => simp [inner_add_right,a,b]
      | smul r _ _ a => rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,a,mul_zero]
    by_contra ne
    exact (real_inner_self_pos.mpr (sub_ne_zero.mpr ne)).ne' (eq _ mem)

theorem independent {ι : Type} [Fintype ι] (b : ι → E) (f : Module.Dual ℝ E)
    (pos : ∀ i, 0 < f (b i)) (off : ∀ i j, i ≠ j → ⟪b i,b j⟫ ≤ 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let w := ∑ i, |c i| • b i
  have cmp : ⟪w,w⟫ ≤ ⟪∑ i, c i • b i,∑ i, c i • b i⟫ := by
    unfold w
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases ne : i = j
    · subst j
      simp only [abs_mul_abs_self, le_refl]
    · apply mul_le_mul_of_nonpos_right _ (off j i (Ne.symm ne))
      rw [← abs_mul]
      exact le_abs_self _
  rw [hc,inner_zero_left] at cmp
  have hw : w = 0 := by_contra fun ne => (not_lt.mpr cmp) (real_inner_self_pos.mpr ne)
  have he := congrArg f hw
  simp only [w,map_sum,map_smul,smul_eq_mul,map_zero] at he
  intro i
  have part := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (abs_nonneg (c j)) (pos j).le)).mp he i (mem_univ i)
  exact abs_eq_zero.mp ((mul_eq_zero.mp part).resolve_right (pos i).ne')

/-- A positive root is simple when it is indecomposable among positive roots. -/
def positive (v : V → E) (f : Module.Dual ℝ E) : Set E :=
  {x | x ∈ roots v ∧ 0 < f x}

def simple (v : V → E) (f : Module.Dual ℝ E) : Set E :=
  {x | x ∈ positive v f ∧ ¬∃ y ∈ positive v f, ∃ z ∈ positive v f, y + z = x}

variable {f : Module.Dual ℝ E}

omit [Fintype V] in
theorem generate (fin : (roots v).Finite) (gen : ∀ x ∈ roots v, f x ≠ 0)
    {x : E} (hx : x ∈ roots v) : x ∈ Submodule.span ℤ (simple v f) := by
  let S := Submodule.span ℤ (simple v f)
  have all : ∀ y ∈ positive v f, y ∈ S := by
    by_contra! fail
    let bad := {y ∈ positive v f | y ∉ S}
    have small : bad.Finite := fin.subset fun _ hy => hy.1.1
    have ne : bad.Nonempty := fail
    obtain ⟨z,hz,min⟩ := small.toFinset.exists_min_image f (by simpa using ne)
    simp only [Set.Finite.mem_toFinset] at hz min
    have inS (a : E) (ha : a ∈ positive v f) (lt : f a < f z) : a ∈ S := by
      by_contra contra
      exact lt.not_ge (min a ⟨ha,contra⟩)
    apply hz.2
    by_cases dec : ∃ a ∈ positive v f, ∃ b ∈ positive v f, a + b = z
    · obtain ⟨a,ha,b,hb,rfl⟩ := dec
      exact S.add_mem (inS a ha (by rw [map_add]; exact lt_add_of_pos_right _ hb.2))
        (inS b hb (by rw [map_add]; exact lt_add_of_pos_left _ ha.2))
    · exact Submodule.subset_span ⟨hz.1,dec⟩
  rcases (gen x hx).lt_or_gt with neg | pos
  · have m : -x ∈ positive v f :=
      ⟨⟨Submodule.neg_mem _ hx.1, by rw [inner_neg_left,inner_neg_right,neg_neg,hx.2]⟩,by rw [map_neg]; exact neg_pos.mpr neg⟩
    exact (S.neg_mem_iff).mp (all _ m)
  · exact all _ ⟨hx,pos⟩

omit [Fintype V] in
theorem simple_off (h : ∀ i j, ∃ z : ℤ, ⟪v i,v j⟫ = z)
    (gen : ∀ x ∈ roots v, f x ≠ 0) {x y : E}
    (hx : x ∈ simple v f) (hy : y ∈ simple v f) (ne : x ≠ y) :
    ⟪x,y⟫ = 0 ∨ ⟪x,y⟫ = -1 := by
  have n : x+y ≠ 0 := by
    intro e
    have c := congrArg f e
    rw [map_add,map_zero] at c
    exact (add_pos hx.1.2 hy.1.2).ne c.symm
  have l := real_inner_self_pos.mpr n
  have u := real_inner_self_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨z,hz⟩ := integral h hx.1.1.1 hy.1.1.1
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
        hx.1.1.2,hy.1.1.2,real_inner_comm x y,hz] at l u
  have lo : -2 < z := by exact_mod_cast (show (-2:ℝ) < z by linarith)
  have hi : z < 2 := by exact_mod_cast (show (z:ℝ) < 2 by linarith)
  have opt : z = 0 ∨ z = -1 ∨ z = 1 := by omega
  rcases opt with rfl | rfl | rfl
  · left; simpa using hz
  · right; simpa using hz
  · have one : ⟪x,y⟫ = 1 := by simpa using hz
    have dif : x-y ∈ roots v := by
      refine ⟨Submodule.sub_mem _ hx.1.1.1 hy.1.1.1,?_⟩
      simp only [inner_sub_left,inner_sub_right,hx.1.1.2,hy.1.1.2,real_inner_comm x y,one]
      norm_num
    exfalso
    rcases (gen _ dif).lt_or_gt with neg | pos
    · exact hy.2 ⟨x,hx.1,-(x-y),⟨⟨Submodule.neg_mem _ dif.1, by rw [inner_neg_left,inner_neg_right,neg_neg,dif.2]⟩,by rw [map_neg]; exact neg_pos.mpr neg⟩,
        by abel⟩
    · exact hx.2 ⟨x-y,⟨dif,pos⟩,y,hy.1,sub_add_cancel _ _⟩

theorem simple_basis (d : ∀ i, ⟪v i,v i⟫ = 2)
    (h : ∀ i j, ∃ z : ℤ, ⟪v i,v j⟫ = z) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → E), LinearIndependent ℝ b ∧
      (∀ i, ⟪b i,b i⟫ = 2) ∧ (∀ i j, i ≠ j → ⟪b i,b j⟫ = 0 ∨ ⟪b i,b j⟫ = -1) ∧
      Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range v) := by
  have fin := finite_roots d h
  let := fin.fintype
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x : roots v => x.val) (by
      intro x
      exact real_inner_self_pos.mp (by rw [x.property.2]; norm_num))
  have gen : ∀ x ∈ roots v, f x ≠ 0 := fun x hx => hf ⟨x,hx⟩
  have sf : (simple v f).Finite := fin.subset fun _ hx => hx.1.1
  let := sf.fintype
  let b := fun x : simple v f => x.val
  have off : ∀ i j, i ≠ j → ⟪b i,b j⟫ = 0 ∨ ⟪b i,b j⟫ = -1 := fun i j ne =>
    simple_off h gen i.property j.property (fun e => ne (Subtype.ext e))
  refine ⟨simple v f,inferInstance,b,independent b f (fun i => i.property.1.2) ?_,
    (fun i => i.property.1.1.2),off,?_⟩
  · intro i j ne
    rcases off i j ne with hz|ho <;> linarith
  · have rg : Set.range b = simple v f := Subtype.range_val
    rw [rg]
    apply le_antisymm
    · exact Submodule.span_le.mpr fun _ hx => hx.1.1.1
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact generate fin gen ⟨Submodule.subset_span (Set.mem_range_self i),d i⟩

end
end BorsukRoots

end

section
-- source RootConnected.lean

/- For GearoidDC. Connectivity of a norm-two generating family transfers to
   any other norm-two generating family of the same integral lattice. -/
namespace BorsukRoots
open Matrix Finset
open scoped RealInnerProductSpace Classical
noncomputable section

variable {E V ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : V → E} {b : ι → E}

def Connected (v : V → E) : Prop :=
  ∀ s : Set V, s.Nonempty → (∀ i ∈ s, ∀ j, ⟪v i,v j⟫ ≠ 0 → j ∈ s) → s = Set.univ

theorem even_norm (d : ∀ i, ⟪v i,v i⟫ = 2)
    (h : ∀ i j, ∃ z : ℤ, ⟪v i,v j⟫ = z)
    {x : E} (hx : x ∈ Submodule.span ℤ (Set.range v)) :
    ∃ n : ℤ, ⟪x,x⟫ = 2 * n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨1,by rw [d]; norm_num⟩
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy a b =>
    obtain ⟨m,hm⟩ := a
    obtain ⟨n,hn⟩ := b
    obtain ⟨t,ht⟩ := integral h hx hy
    refine ⟨m+n+t,?_⟩
    simp only [inner_add_left,inner_add_right,real_inner_comm x y,hm,hn,ht,Int.cast_add]
    ring
  | smul k x _ a =>
    obtain ⟨m,hm⟩ := a
    refine ⟨k*k*m,?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,real_inner_smul_right,hm,
      Int.cast_mul,Int.cast_mul]
    ring

theorem span_orthogonal {s t : Set E} (h : ∀ x ∈ s, ∀ y ∈ t, ⟪x,y⟫ = 0)
    {x y : E} (hx : x ∈ Submodule.span ℤ s)
    (hy : y ∈ Submodule.span ℤ t) : ⟪x,y⟫ = 0 := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy => exact h x hx y hy
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ a b => simp [inner_add_left,a,b]
  | add_right x y z _ _ _ a b => simp [inner_add_right,a,b]
  | smul_left r x y _ _ a => rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,a,mul_zero]
  | smul_right r x y _ _ a => rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,a,mul_zero]

theorem transfer_connected (d : ∀ i, ⟪v i,v i⟫ = 2)
    (h : ∀ i j, ∃ z : ℤ, ⟪v i,v j⟫ = z) (connected : Connected v)
    (diag : ∀ i, ⟪b i,b i⟫ = 2)
    (span : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range v)) :
    Connected b := by
  intro s ne closed
  let P := Submodule.span ℤ (b '' s)
  let Q := Submodule.span ℤ (b '' sᶜ)
  have incl (i : ι) (hi : i ∈ s) : b i ∈ P := Submodule.subset_span ⟨i,hi,rfl⟩
  have excl (i : ι) (hi : i ∉ s) : b i ∈ Q := Submodule.subset_span ⟨i,hi,rfl⟩
  have orth : ∀ x ∈ P, ∀ y ∈ Q, ⟪x,y⟫ = 0 := by
    intro x hx y hy
    refine span_orthogonal ?_ hx hy
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact by_contra fun e => hj (closed i hi j e)
  have total : P ⊔ Q = Submodule.span ℤ (Set.range v) := by
    rw [← span]
    unfold P Q
    rw [← Submodule.span_union,← Set.image_union,Set.union_compl_self,Set.image_univ]
  have lower {x : E} (hx : x ∈ P ⊔ Q) (nz : x ≠ 0) : 2 ≤ ⟪x,x⟫ := by
    rw [total] at hx
    obtain ⟨m,hm⟩ := even_norm d h hx
    have pos := real_inner_self_pos.mpr nz
    rw [hm] at pos ⊢
    have p : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
    have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have split (i : V) : v i ∈ P ∨ v i ∈ Q := by
    have mem : v i ∈ P ⊔ Q := by rw [total]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp mem
    by_cases zero : x = 0
    · right; rwa [← e,zero,zero_add]
    by_cases zero' : y = 0
    · left; rwa [← e,zero',add_zero]
    have big := lower (show x ∈ P ⊔ Q from Submodule.mem_sup_left hx) zero
    have big' := lower (show y ∈ P ⊔ Q from Submodule.mem_sup_right hy) zero'
    have sm := d i
    rw [← e] at sm
    simp only [inner_add_left,inner_add_right,real_inner_comm x y,orth x hx y hy] at sm
    linarith
  have someP : {i | v i ∈ P}.Nonempty := by
    by_contra none
    have sub : Submodule.span ℤ (Set.range v) ≤ Q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (split i).resolve_left fun h => none ⟨i,h⟩
    obtain ⟨i,hi⟩ := ne
    have mem : b i ∈ Submodule.span ℤ (Set.range v) := by
      rw [← span]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hz := orth _ (incl i hi) _ (sub mem)
    rw [diag] at hz
    norm_num at hz
  have allP := connected _ someP fun i hi j e =>
    (split j).resolve_right (fun hj => e (orth _ hi _ hj))
  have sub : Submodule.span ℤ (Set.range v) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact show i ∈ {k | v k ∈ P} by rw [allP]; exact Set.mem_univ _
  apply Set.eq_univ_of_forall
  intro i
  by_contra bad
  have mem : b i ∈ Submodule.span ℤ (Set.range v) := by
    rw [← span]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hz := orth _ (sub mem) _ (excl i bad)
  rw [diag] at hz
  norm_num at hz

end
end BorsukRoots

end

section
-- source RootHigh.lean

/- For GearoidDC. The high-rank positive-semidefinite component from
   @Antimony67's reduction needs only an integral realization of connected
   positive-definite simply laced Cartan matrices of order at least nine. -/
namespace BorsukRoots
open Matrix Finset
open scoped RealInnerProductSpace Classical
noncomputable section

variable {V ι : Type} [Fintype V] [Fintype ι]

def IntegralGram (M : Matrix ι ι ℝ) : Prop :=
  ∃ (s : ℕ) (D : Matrix ι (Fin s) ℝ), M = D * Dᵀ ∧ ∀ i j, ∃ z : ℤ, D i j = z

def Classification : Prop :=
  ∀ (I : Type) [Fintype I] (M : Matrix I I ℝ), M.PosDef → 9 ≤ Fintype.card I →
    (∀ i, M i i = 2) → (∀ i j, i ≠ j → M i j = 0 ∨ M i j = -1) →
    (∀ s : Set I, s.Nonempty → (∀ i ∈ s, ∀ j, M i j ≠ 0 → j ∈ s) → s = Set.univ) →
    IntegralGram M

theorem two_sparse {s : ℕ} (a : Fin s → ℝ)
    (h : ∀ i, ∃ z : ℤ, a i = z) (norm : ∑ i, a i * a i = 2) :
    ∃ u v, ∀ j, j ≠ u → j ≠ v → a j = 0 := by
  have some : ∃ i, a i ≠ 0 := by
    by_contra! none
    simp [none] at norm
  obtain ⟨i,hi⟩ := some
  by_cases pair : ∃ j, j ≠ i ∧ a j ≠ 0
  · obtain ⟨j,ji,hj⟩ := pair
    refine ⟨i,j,?_⟩
    intro k ki kj
    by_contra hk
    have big (t : Fin s) (ht : a t ≠ 0) : 1 ≤ a t * a t := by
      obtain ⟨z,hz⟩ := h t
      rw [hz] at ht ⊢
      have nz : z ≠ 0 := by exact_mod_cast ht
      exact_mod_cast Int.add_one_le_of_lt (mul_self_pos.mpr nz)
    have le : ∑ t ∈ ({k,j,i} : Finset (Fin s)), a t * a t ≤ ∑ t, a t * a t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_self_nonneg _)
    rw [norm,sum_insert (by simp [ki,kj]),sum_insert (by simp [ji]),sum_singleton] at le
    linarith [big i hi,big j hj,big k hk]
  · exact ⟨i,i,fun j ne _ => by_contra fun nz => pair ⟨j,ne,nz⟩⟩

omit [Fintype V] in
theorem IntegralGram.pull {M : Matrix ι ι ℝ} (h : IntegralGram M)
    (C : Matrix V ι ℝ) (hc : ∀ i j, ∃ z : ℤ, C i j = z) :
    IntegralGram (C * M * Cᵀ) := by
  obtain ⟨s,D,rfl,hd⟩ := h
  refine ⟨s,C*D,?_,?_⟩
  · rw [transpose_mul]; simp only [Matrix.mul_assoc]
  · intro i j
    choose z hz using fun k => hc i k
    choose w hw using fun k => hd k j
    refine ⟨∑ k,z k * w k,?_⟩
    simp only [Matrix.mul_apply,hz,hw,Int.cast_sum,Int.cast_mul]

omit [Fintype V] in
theorem gram_expansion {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : V → E) (b : ι → E) (c : V → ι → ℤ)
    (hc : ∀ i, ∑ j, c i j • b j = v i) :
    let C : Matrix V ι ℝ := Matrix.of fun i j => (c i j : ℝ)
    Matrix.gram ℝ v = C * Matrix.gram ℝ b * Cᵀ := by
  intro C
  ext i j
  rw [Matrix.gram_apply,← hc i,← hc j]
  simp only [inner_sum,sum_inner,← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
    real_inner_smul_right,Matrix.mul_apply,Matrix.transpose_apply,C,Matrix.of_apply,
    Matrix.gram_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem high (classify : Classification) : BorsukExceptional.High := by
  intro I _ _ _ R _ _ _ conn A ps rank
  obtain ⟨v,hv⟩ := BorsukAudit.realize_gram ps
  have d : ∀ i, ⟪v i,v i⟫ = 2 := by intro i; rw [hv]; simp [A]
  have h : ∀ i j, ∃ z : ℤ, ⟪v i,v j⟫ = z := by
    intro i j
    rw [hv]
    by_cases e : i = j
    · exact ⟨2,by simp [A,e]⟩
    by_cases r : R i j
    · exact ⟨1,by simp [A,e,r]⟩
    · exact ⟨0,by simp [A,e,r]⟩
  have connected : Connected v := by
    intro s ne closed
    have eq := conn s.toFinset (by simpa using ne) (by
      intro i hi j r
      exact Set.mem_toFinset.mpr (closed i (Set.mem_toFinset.mp hi) j (by
        rw [hv]
        by_cases e : i = j <;> simp [A,e,r])))
    apply Set.eq_univ_of_forall
    intro i
    exact Set.mem_toFinset.mp (by rw [eq]; exact mem_univ i)
  obtain ⟨J,f,b,li,diag,off,span⟩ := simple_basis d h
  have graph := transfer_connected d h connected diag span
  have each (i : I) : ∃ c : J → ℤ, ∑ j, c j • b j = v i := by
    rw [← Submodule.mem_span_range_iff_exists_fun,span]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c hc using each
  let C : Matrix I J ℝ := Matrix.of fun i j => (c i j : ℝ)
  let M := Matrix.gram ℝ b
  have eq : A = C * M * Cᵀ :=
    (show A = Matrix.gram ℝ v from Matrix.ext fun i j => (hv i j).symm).trans
      (gram_expansion v b c hc)
  have size : 9 ≤ Fintype.card J := by
    rw [eq] at rank
    exact rank.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
  have dm := classify J M (Matrix.posDef_gram_iff_linearIndependent.mpr li)
    size diag off graph
  obtain ⟨s,N,hn,integralN⟩ := dm.pull C fun i j => ⟨c i j,rfl⟩
  have nn := eq.trans hn
  refine ⟨s,N,nn,?_⟩
  intro i
  apply two_sparse (N i) (integralN i)
  exact (congrArg (fun B : Matrix I I ℝ => B i i) nn.symm).trans ((hv i i).symm.trans (d i))

end
end BorsukRoots

end

section
-- source RootFactor.lean

/- For GearoidDC. Integer factors for simply laced diagrams.
   Peel off a pair of pendant edges at every vertex of negative row sum.
   The remaining matrix is diagonally dominant. No need for a global
   choice of orientation, or even to prove that the diagram is a tree. -/
namespace BorsukRoots
open Matrix Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def realMat (M : Matrix V V ℤ) := M.map (fun x => (x : ℝ))

def Factors (M : Matrix V V ℤ) := IntegralGram (realMat M)

def outer (u : V → ℤ) : Matrix V V ℤ := Matrix.of fun i j => u i * u j

omit [Fintype V] in
theorem factors_zero : Factors (0 : Matrix V V ℤ) := by
  refine ⟨0,0,?_,fun i j => Fin.elim0 j⟩
  ext i j
  simp [realMat]

omit [Fintype V] in
theorem Factors.add_outer {M : Matrix V V ℤ} (h : Factors M) (u : V → ℤ) :
    Factors (M + outer u) := by
  obtain ⟨s,D,eq,hd⟩ := h
  let N : Matrix V (Fin (s+1)) ℝ := Matrix.of fun i => Fin.cons (u i : ℝ) (D i)
  refine ⟨s+1,N,?_,?_⟩
  · ext i j
    have e := congrArg (fun A : Matrix V V ℝ => A i j) eq
    simp only [realMat,Matrix.map_apply,Matrix.mul_apply,Matrix.transpose_apply] at e
    simp only [realMat,Matrix.map_apply,Matrix.add_apply,outer,Matrix.of_apply,
      Int.cast_add,Int.cast_mul,Matrix.mul_apply,Matrix.transpose_apply]
    rw [Fin.sum_univ_succ,e]
    simp [N,add_comm]
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨u i,by simp [N]⟩
    · simpa [N] using hd i k

def mass (M : Matrix V V ℤ) (i : V) := ∑ j,M i j
def weight (M : Matrix V V ℤ) := ∑ i,M i i
def ZMatrix (M : Matrix V V ℤ) :=
  (∀ i j, M i j = M j i) ∧ (∀ i j, i ≠ j → M i j ≤ 0)

theorem mass_sub (M : Matrix V V ℤ) (u : V → ℤ) (i : V) :
    mass (M - outer u) i = mass M i - u i * ∑ j,u j := by
  simp [mass,outer,Finset.sum_sub_distrib,Finset.mul_sum]

theorem weight_lt (M : Matrix V V ℤ) (u : V → ℤ) (i : V) (ne : u i ≠ 0) :
    weight (M - outer u) < weight M := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · simp [outer,mul_self_nonneg]
  · simp [outer,mul_self_pos.mpr ne]

theorem mass_le_diag {M : Matrix V V ℤ} (h : ZMatrix M) (i : V) : mass M i ≤ M i i := by
  rw [mass,← Finset.sum_erase_add _ _ (mem_univ i)]
  exact add_le_of_nonpos_left (Finset.sum_nonpos fun j hj => h.2 i j (mem_erase.mp hj).1.symm)

def leaf (M : Matrix V V ℤ) (i j : V) :=
  j ≠ i ∧ M i j < 0 ∧ 1 ≤ mass M j ∧ ∀ k, k ≠ j → k ≠ i → M k j = 0

def localCondition (M : Matrix V V ℤ) :=
  ∀ i, 0 ≤ mass M i ∨ (mass M i = -1 ∧ ∃ j k, j ≠ k ∧ leaf M i j ∧ leaf M i k)

theorem weight_nonneg {M : Matrix V V ℤ} (h : ZMatrix M) (c : localCondition M) :
    0 ≤ weight M := by
  apply Finset.sum_nonneg
  intro i _
  rcases c i with good|⟨bad,j,k,_,a,_⟩
  · exact good.trans (mass_le_diag h i)
  · have := mass_le_diag h i
    have b : mass M i ≤ M i j + M i i := by
      rw [mass,← Finset.sum_erase_add _ _ (mem_univ i),
        ← Finset.sum_erase_add _ _ (mem_erase.mpr ⟨a.1,mem_univ _⟩)]
      have le : ∑ l ∈ (univ.erase i).erase j,M i l ≤ 0 :=
        Finset.sum_nonpos fun l hl => h.2 i l (mem_erase.mp (mem_erase.mp hl).2).1.symm
      omega
    have := a.2.1
    omega

def delta (i j : V) : ℤ := if j = i then 1 else 0
@[simp] theorem sum_delta (i : V) : (∑ j, delta i j) = 1 := by simp [delta]

omit [Fintype V] in
theorem ZMatrix.sub_outer {M : Matrix V V ℤ} (h : ZMatrix M) (u : V → ℤ)
    (bound : ∀ i j, i ≠ j → M i j ≤ u i * u j) : ZMatrix (M - outer u) := by
  constructor
  · intro i j
    simp only [Matrix.sub_apply,outer,Matrix.of_apply]
    rw [h.1 i j,mul_comm]
  · intro i j ne
    exact sub_nonpos.mpr (bound i j ne)

private theorem smallerNat {x y : ℤ} (le : 0 ≤ x) (lt : x < y) : x.toNat < y.toNat := by omega

theorem dominant {M : Matrix V V ℤ} (h : ZMatrix M) (c : ∀ i, 0 ≤ mass M i) :
    Factors M := by
  by_cases edge : ∃ i j, i ≠ j ∧ M i j < 0
  · obtain ⟨i,j,ne,lt⟩ := edge
    let u : V → ℤ := fun t => delta i t - delta j t
    have z := h.sub_outer u (by
      intro a b ab
      have l := h.2 a b ab
      have rev := h.1 i j
      by_cases ai : a = i
      · subst a
        by_cases bj : b = j
        · subst b; simp [u,delta,ne,ne.symm]; omega
        · simpa [u,delta,ab.symm,bj] using l
      by_cases aj : a = j
      · subst a
        by_cases bi : b = i
        · subst b; simp [u,delta,ne,ne.symm]; omega
        · simpa [u,delta,ab.symm,bi] using l
      simpa [u,delta,ai,aj] using l)
    have nc : ∀ t, 0 ≤ mass (M - outer u) t := by
      intro t
      rw [mass_sub]
      have su : (∑ a,u a) = 0 := by simp [u,Finset.sum_sub_distrib]
      simpa [su] using c t
    have smaller := weight_lt M u i (by simp [u,delta,ne])
    have nz := weight_nonneg z (fun t => Or.inl (nc t))
    simpa using (dominant z nc).add_outer u
  push Not at edge
  by_cases diag : ∃ i, 0 < M i i
  · obtain ⟨i,lt⟩ := diag
    have z := h.sub_outer (delta i) (by
      intro a b ab
      exact (h.2 a b ab).trans (mul_nonneg (by unfold delta; split <;> omega) (by unfold delta; split <;> omega)))
    have nc : ∀ t, 0 ≤ mass (M - outer (delta i)) t := by
      intro t
      rw [mass_sub,sum_delta,mul_one]
      by_cases ti : t = i
      · subst t
        have eq : mass M i = M i i := by
          exact Finset.sum_eq_single_of_mem i (mem_univ _) fun j _ ne =>
            le_antisymm (h.2 _ _ ne.symm) (edge _ _ ne.symm)
        rw [eq]; simp [delta]; omega
      · simpa [delta,ti] using c t
    have smaller := weight_lt M (delta i) i (by simp [delta])
    have nz := weight_nonneg z (fun t => Or.inl (nc t))
    simpa using (dominant z nc).add_outer (delta i)
  push Not at diag
  have eq : M = 0 := by
    ext i j
    by_cases ne : i = j
    · subst j; exact le_antisymm (diag i) ((c i).trans (mass_le_diag h i))
    · exact le_antisymm (h.2 _ _ ne) (edge _ _ ne)
  rw [eq]
  exact factors_zero
termination_by (weight M).toNat
decreasing_by all_goals exact smallerNat nz smaller

end
end BorsukRoots

end

section
-- source RootPeel.lean

/- For GearoidDC. The local degree property suffices to realize the
   simple-root diagram over the integers. -/
namespace BorsukRoots
open Matrix Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

private theorem smallerNat' {x y : ℤ} (le : 0 ≤ x) (lt : x < y) : x.toNat < y.toNat := by omega

theorem peel {M : Matrix V V ℤ} (h : ZMatrix M) (c : localCondition M) :
    Factors M := by
  by_cases good : ∀ i, 0 ≤ mass M i
  · exact dominant h good
  push Not at good
  obtain ⟨i,neg⟩ := good
  obtain ⟨mi,j,k,jk,hj,hk⟩ := (c i).resolve_left neg.not_ge
  have ji := hj.1
  have ki := hk.1
  let u : V → ℤ := fun t => delta i t - delta j t - delta k t
  let w : V → ℤ := fun t => delta j t - delta k t
  have ui : u i = 1 := by simp [u,delta,ji.symm,ki.symm]
  have uj : u j = -1 := by simp [u,delta,ji,jk]
  have uk : u k = -1 := by simp [u,delta,ki,jk.symm]
  have uo (a : V) (ai : a ≠ i) (aj : a ≠ j) (ak : a ≠ k) : u a = 0 := by
    simp [u,delta,ai,aj,ak]
  have wj : w j = 1 := by simp [w,delta,jk]
  have wk : w k = -1 := by simp [w,delta,jk.symm]
  have wo (a : V) (aj : a ≠ j) (ak : a ≠ k) : w a = 0 := by
    simp [w,delta,aj,ak]
  have z := h.sub_outer u (by
    intro a b ab
    have l := h.2 a b ab
    have ij := hj.2.1
    have ik := hk.2.1
    have rj := h.1 i j
    have rk := h.1 i k
    by_cases bi : b = i
    · subst b
      by_cases aj : a = j
      · subst a; rw [uj,ui]; omega
      by_cases ak : a = k
      · subst a; rw [uk,ui]; omega
      simpa [uo a ab aj ak] using l
    by_cases ai : a = i
    · subst a
      by_cases bj : b = j
      · subst b; rw [ui,uj]; omega
      by_cases bk : b = k
      · subst b; rw [ui,uk]; omega
      simpa [uo b bi bj bk] using l
    have un (a : V) (ai : a ≠ i) : u a ≤ 0 := by
      by_cases aj : a = j
      · rw [aj,uj]; omega
      by_cases ak : a = k
      · rw [ak,uk]; omega
      rw [uo a ai aj ak]
    exact l.trans (mul_nonneg_of_nonpos_of_nonpos (un a ai) (un b bi)))
  have zw := z.sub_outer w (by
    intro a b ab
    have l := h.2 a b ab
    have r := z.2 a b ab
    by_cases aj : a = j
    · subst a
      by_cases bk : b = k
      · subst b
        simp only [Matrix.sub_apply,outer,Matrix.of_apply,uj,uk,wj,wk]; omega
      simpa [wo b ab.symm bk] using r
    by_cases ak : a = k
    · subst a
      by_cases bj : b = j
      · subst b
        simp only [Matrix.sub_apply,outer,Matrix.of_apply,uj,uk,wj,wk]; omega
      simpa [wo b bj ab.symm] using r
    simpa [wo a aj ak] using r)
  let N := M - outer u - outer w
  have change_mass (a : V) : mass N a = mass M a + u a := by
    have su : (∑ a,u a) = -1 := by simp [u,Finset.sum_sub_distrib]
    have sw : (∑ a,w a) = 0 := by simp [w,Finset.sum_sub_distrib]
    unfold N
    rw [mass_sub,mass_sub,su,sw]
    ring
  have nc : localCondition N := by
    intro a
    rw [change_mass]
    by_cases ai : a = i
    · left; rw [ai,mi,ui]; omega
    by_cases aj : a = j
    · left; rw [aj,uj]; have := hj.2.2.1; omega
    by_cases ak : a = k
    · left; rw [ak,uk]; have := hk.2.2.1; omega
    rw [uo a ai aj ak,add_zero]
    have keep (b : V) (hb : leaf M a b) : leaf N a b := by
      have bi : b ≠ i := by
        intro e
        have := hb.2.2.1
        rw [e] at this
        omega
      have bj : b ≠ j := by
        intro e
        have := hb.2.1
        rw [e,hj.2.2.2 a aj ai] at this
        omega
      have bk : b ≠ k := by
        intro e
        have := hb.2.1
        rw [e,hk.2.2.2 a ak ai] at this
        omega
      have col (t : V) : N t b = M t b := by simp [N,outer,uo b bi bj bk,wo b bj bk]
      unfold leaf
      simp only [col,change_mass,uo b bi bj bk,add_zero]
      exact hb
    rcases c a with nonneg|⟨bad,b,d,bd,hb,hd⟩
    · exact Or.inl nonneg
    · exact Or.inr ⟨bad,b,d,bd,keep b hb,keep d hd⟩
  have smaller := lt_trans (weight_lt (M - outer u) w j (by rw [wj]; omega))
    (weight_lt M u i (by rw [ui]; omega))
  have nz := weight_nonneg zw nc
  simpa using ((peel zw nc).add_outer w).add_outer u
termination_by (weight M).toNat
decreasing_by exact smallerNat' nz smaller

end
end BorsukRoots

end

section
-- source RootTest.lean

namespace BorsukRoots
open Matrix Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {M : Matrix V V ℤ}

structure Diagram (M : Matrix V V ℤ) : Prop where
  z : ZMatrix M
  pd : (realMat M).PosDef
  size : 9 ≤ Fintype.card V
  diag : ∀ i, M i i = 2
  off : ∀ i j, i ≠ j → M i j = 0 ∨ M i j = -1
  conn : ∀ s : Set V, s.Nonempty → (∀ i ∈ s, ∀ j, M i j ≠ 0 → j ∈ s) → s = Set.univ

def wt : List (V × ℤ) → V → ℝ
  | [] => 0
  | (i,c)::l => (c:ℝ) • Pi.single i (1:ℝ) + wt l

def row (M : Matrix V V ℤ) (i : V) : List (V × ℤ) → ℤ
  | [] => 0
  | (j,c)::l => c * M i j + row M i l

def q (M : Matrix V V ℤ) : List (V × ℤ) → ℤ
  | [] => 0
  | (i,c)::l => c*c*M i i + 2*c*row M i l + q M l

theorem Diagram.test (d : Diagram M) (l : List (V × ℤ)) (hn : (l.map Prod.snd).sum ≠ 0) :
    0 < q M l := by
  have sm : ∀ t : List (V × ℤ), ∑ i, wt t i = ((t.map Prod.snd).sum : ℝ) := by
    intro t
    induction t with
    | nil => simp [wt]
    | cons hd t ih =>
      obtain ⟨i,c⟩ := hd
      simp [wt,Finset.sum_add_distrib,ih,Pi.single_apply]
  have nz : wt l ≠ 0 := by
    intro e
    have := sm l
    rw [e] at this
    have cast : ((l.map Prod.snd).sum : ℝ) ≠ 0 := by exact_mod_cast hn
    exact cast (this.symm.trans (by simp))
  have act (i : V) (t : List (V × ℤ)) :
      ((realMat M) *ᵥ wt t) i = (row M i t : ℝ) := by
    induction t with
    | nil => simp [wt,row]
    | cons hd t ih =>
      obtain ⟨j,c⟩ := hd
      rw [wt,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one,Pi.add_apply,ih]
      simp [row,realMat,Matrix.col]
  have sym : (realMat M)ᵀ = realMat M := by
    ext i j
    simp [realMat,d.z.1 i j]
  have eq (t : List (V × ℤ)) : wt t ⬝ᵥ realMat M *ᵥ wt t = (q M t : ℝ) := by
    induction t with
    | nil => simp [wt,q]
    | cons hd t ih =>
      obtain ⟨i,c⟩ := hd
      have pair : wt t ⬝ᵥ (realMat M).col i = ((realMat M) *ᵥ wt t) i := by
        rw [← Matrix.mulVec_single_one,Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose,sym,dotProduct_single_one]
      rw [wt,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one]
      simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,single_dotProduct,pair,ih,act,q,Int.cast_add,Int.cast_mul,
        Int.cast_ofNat,one_mul]
      rw [show (realMat M).col i i = (M i i : ℝ) from rfl]
      ring
  have pos := d.pd.dotProduct_mulVec_pos nz
  rw [show star (wt l) = wt l by ext; simp,eq] at pos
  exact_mod_cast pos

theorem Diagram.extend (d : Diagram M) (s : Finset V) (ne : s.Nonempty) (sm : s.card ≤ 8) :
    ∃ z, z ∉ s ∧ ∃ x ∈ s, M x z = -1 := by
  by_contra! h
  have full := d.conn s ne (by
    intro i hi j nz
    by_contra bad
    exact h j bad i hi ((d.off i j (fun e => bad (e ▸ hi))).resolve_left nz))
  have eq : s = univ := by exact_mod_cast full
  rw [eq,card_univ] at sm
  have := d.size
  omega

end
end BorsukRoots

end

section
-- source RootPatterns.lean

/- For GearoidDC. The E₆, E₇ and E₈ highest roots have norm two.
   Adjacent outside vertices can attach only at a coefficient one.
   In particular the E₈ diagram cannot grow. -/
namespace BorsukRoots
open Matrix Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {M : Matrix V V ℤ}

set_option maxHeartbeats 2000000 in
theorem Diagram.triangle (D : Diagram M) (a b c : V)
    (nd : [a,b,c].Nodup) (ab : M a b = -1) (ac : M a c = -1) (bc : M b c = -1) :
    False := by
  simp at nd
  obtain ⟨⟨nab,nac⟩,nbc⟩ := nd
  have T := D.test [(a,1),(b,1),(c,1)] (by norm_num)
  simp only [q,row,D.diag] at T
  omega

set_option maxHeartbeats 2000000 in
theorem Diagram.square (D : Diagram M) (a b c d : V)
    (nd : [a,b,c,d].Nodup) (ab : M a b = -1) (ac : M a c = -1) (bd : M b d = -1) (cd : M c d = -1) :
    False := by
  simp at nd
  obtain ⟨⟨nab,nac,nad⟩,⟨nbc,nbd⟩,ncd⟩ := nd
  have T := D.test [(a,1),(b,1),(c,1),(d,1)] (by norm_num)
  simp only [q,row,D.diag] at T
  have had := D.z.2 a d nad
  have hbc := D.z.2 b c nbc
  omega

set_option maxHeartbeats 2000000 in
theorem Diagram.claw (D : Diagram M) (a b c d e : V)
    (nd : [a,b,c,d,e].Nodup) (ab : M a b = -1) (ac : M a c = -1) (ad : M a d = -1) (ae : M a e = -1) :
    False := by
  simp at nd
  obtain ⟨⟨nab,nac,nad,nae⟩,⟨nbc,nbd,nbe⟩,⟨ncd,nce⟩,nde⟩ := nd
  have T := D.test [(a,2),(b,1),(c,1),(d,1),(e,1)] (by norm_num)
  simp only [q,row,D.diag] at T
  have hbc := D.z.2 b c nbc
  have hbd := D.z.2 b d nbd
  have hbe := D.z.2 b e nbe
  have hcd := D.z.2 c d ncd
  have hce := D.z.2 c e nce
  have hde := D.z.2 d e nde
  omega

set_option maxHeartbeats 2000000 in
theorem Diagram.eSix (D : Diagram M) (a b c d e f : V)
    (nd : [a,b,c,d,e,f].Nodup) (ab : M a b = -1) (ac : M a c = -1) (ae : M a e = -1) (cd : M c d = -1) (ef : M e f = -1) :
    ∃ z, z ∉ ({a,b,c,d,e,f} : Finset V) ∧ (M d z = -1 ∨ M f z = -1) := by
  simp at nd
  obtain ⟨⟨nab,nac,nad,nae,naf⟩,⟨nbc,nbd,nbe,nbf⟩,⟨ncd,nce,ncf⟩,⟨nde,ndf⟩,nef⟩ := nd
  obtain ⟨z,out,adj⟩ := D.extend ({a,b,c,d,e,f} : Finset V) (by simp) (by
    have := Finset.card_insert_le a ({b,c,d,e,f} : Finset V)
    have := Finset.card_insert_le b ({c,d,e,f} : Finset V)
    have := Finset.card_insert_le c ({d,e,f} : Finset V)
    have := Finset.card_insert_le d ({e,f} : Finset V)
    have := Finset.card_insert_le e ({f} : Finset V)
    simp only [Finset.card_singleton] at *
    omega)
  have no := out
  simp at no
  obtain ⟨nza,nzb,nzc,nzd,nze,nzf⟩ := no
  have edges : M a z = -1 ∨ M b z = -1 ∨ M c z = -1 ∨ M d z = -1 ∨ M e z = -1 ∨ M f z = -1 := by
    obtain ⟨x,hx,h⟩ := adj
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [h]
  refine ⟨z,out,?_⟩
  have T := D.test [(a,3),(b,2),(c,2),(d,1),(e,2),(f,1),(z,1)] (by norm_num)
  simp only [q,row,D.diag] at T
  have had := D.z.2 a d nad
  have haf := D.z.2 a f naf
  have haz := D.z.2 a z (Ne.symm nza)
  have hbc := D.z.2 b c nbc
  have hbd := D.z.2 b d nbd
  have hbe := D.z.2 b e nbe
  have hbf := D.z.2 b f nbf
  have hbz := D.z.2 b z (Ne.symm nzb)
  have hce := D.z.2 c e nce
  have hcf := D.z.2 c f ncf
  have hcz := D.z.2 c z (Ne.symm nzc)
  have hde := D.z.2 d e nde
  have hdf := D.z.2 d f ndf
  have hdz := D.z.2 d z (Ne.symm nzd)
  have hez := D.z.2 e z (Ne.symm nze)
  have hfz := D.z.2 f z (Ne.symm nzf)
  omega

set_option maxHeartbeats 2000000 in
theorem Diagram.eSeven (D : Diagram M) (a b c d e f g : V)
    (nd : [a,b,c,d,e,f,g].Nodup) (ab : M a b = -1) (ac : M a c = -1) (ae : M a e = -1) (cd : M c d = -1) (ef : M e f = -1) (fg : M f g = -1) :
    ∃ z, z ∉ ({a,b,c,d,e,f,g} : Finset V) ∧ (M g z = -1) := by
  simp at nd
  obtain ⟨⟨nab,nac,nad,nae,naf,nag⟩,⟨nbc,nbd,nbe,nbf,nbg⟩,⟨ncd,nce,ncf,ncg⟩,⟨nde,ndf,ndg⟩,⟨nef,neg⟩,nfg⟩ := nd
  obtain ⟨z,out,adj⟩ := D.extend ({a,b,c,d,e,f,g} : Finset V) (by simp) (by
    have := Finset.card_insert_le a ({b,c,d,e,f,g} : Finset V)
    have := Finset.card_insert_le b ({c,d,e,f,g} : Finset V)
    have := Finset.card_insert_le c ({d,e,f,g} : Finset V)
    have := Finset.card_insert_le d ({e,f,g} : Finset V)
    have := Finset.card_insert_le e ({f,g} : Finset V)
    have := Finset.card_insert_le f ({g} : Finset V)
    simp only [Finset.card_singleton] at *
    omega)
  have no := out
  simp at no
  obtain ⟨nza,nzb,nzc,nzd,nze,nzf,nzg⟩ := no
  have edges : M a z = -1 ∨ M b z = -1 ∨ M c z = -1 ∨ M d z = -1 ∨ M e z = -1 ∨ M f z = -1 ∨ M g z = -1 := by
    obtain ⟨x,hx,h⟩ := adj
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [h]
  refine ⟨z,out,?_⟩
  have T := D.test [(a,4),(b,2),(c,3),(d,2),(e,3),(f,2),(g,1),(z,1)] (by norm_num)
  simp only [q,row,D.diag] at T
  have had := D.z.2 a d nad
  have haf := D.z.2 a f naf
  have hag := D.z.2 a g nag
  have haz := D.z.2 a z (Ne.symm nza)
  have hbc := D.z.2 b c nbc
  have hbd := D.z.2 b d nbd
  have hbe := D.z.2 b e nbe
  have hbf := D.z.2 b f nbf
  have hbg := D.z.2 b g nbg
  have hbz := D.z.2 b z (Ne.symm nzb)
  have hce := D.z.2 c e nce
  have hcf := D.z.2 c f ncf
  have hcg := D.z.2 c g ncg
  have hcz := D.z.2 c z (Ne.symm nzc)
  have hde := D.z.2 d e nde
  have hdf := D.z.2 d f ndf
  have hdg := D.z.2 d g ndg
  have hdz := D.z.2 d z (Ne.symm nzd)
  have heg := D.z.2 e g neg
  have hez := D.z.2 e z (Ne.symm nze)
  have hfz := D.z.2 f z (Ne.symm nzf)
  have hgz := D.z.2 g z (Ne.symm nzg)
  omega

set_option maxHeartbeats 2000000 in
theorem Diagram.eEight (D : Diagram M) (a b c d e f g h : V)
    (nd : [a,b,c,d,e,f,g,h].Nodup) (ab : M a b = -1) (ac : M a c = -1) (ae : M a e = -1) (cd : M c d = -1) (ef : M e f = -1) (fg : M f g = -1) (gh : M g h = -1) :
    False := by
  simp at nd
  obtain ⟨⟨nab,nac,nad,nae,naf,nag,nah⟩,⟨nbc,nbd,nbe,nbf,nbg,nbh⟩,⟨ncd,nce,ncf,ncg,nch⟩,⟨nde,ndf,ndg,ndh⟩,⟨nef,neg,neh⟩,⟨nfg,nfh⟩,ngh⟩ := nd
  obtain ⟨z,out,adj⟩ := D.extend ({a,b,c,d,e,f,g,h} : Finset V) (by simp) (by
    have := Finset.card_insert_le a ({b,c,d,e,f,g,h} : Finset V)
    have := Finset.card_insert_le b ({c,d,e,f,g,h} : Finset V)
    have := Finset.card_insert_le c ({d,e,f,g,h} : Finset V)
    have := Finset.card_insert_le d ({e,f,g,h} : Finset V)
    have := Finset.card_insert_le e ({f,g,h} : Finset V)
    have := Finset.card_insert_le f ({g,h} : Finset V)
    have := Finset.card_insert_le g ({h} : Finset V)
    simp only [Finset.card_singleton] at *
    omega)
  have no := out
  simp at no
  obtain ⟨nza,nzb,nzc,nzd,nze,nzf,nzg,nzh⟩ := no
  have edges : M a z = -1 ∨ M b z = -1 ∨ M c z = -1 ∨ M d z = -1 ∨ M e z = -1 ∨ M f z = -1 ∨ M g z = -1 ∨ M h z = -1 := by
    obtain ⟨x,hx,h⟩ := adj
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [h]
  have T := D.test [(a,6),(b,3),(c,4),(d,2),(e,5),(f,4),(g,3),(h,2),(z,1)] (by norm_num)
  simp only [q,row,D.diag] at T
  have had := D.z.2 a d nad
  have haf := D.z.2 a f naf
  have hag := D.z.2 a g nag
  have hah := D.z.2 a h nah
  have haz := D.z.2 a z (Ne.symm nza)
  have hbc := D.z.2 b c nbc
  have hbd := D.z.2 b d nbd
  have hbe := D.z.2 b e nbe
  have hbf := D.z.2 b f nbf
  have hbg := D.z.2 b g nbg
  have hbh := D.z.2 b h nbh
  have hbz := D.z.2 b z (Ne.symm nzb)
  have hce := D.z.2 c e nce
  have hcf := D.z.2 c f ncf
  have hcg := D.z.2 c g ncg
  have hch := D.z.2 c h nch
  have hcz := D.z.2 c z (Ne.symm nzc)
  have hde := D.z.2 d e nde
  have hdf := D.z.2 d f ndf
  have hdg := D.z.2 d g ndg
  have hdh := D.z.2 d h ndh
  have hdz := D.z.2 d z (Ne.symm nzd)
  have heg := D.z.2 e g neg
  have heh := D.z.2 e h neh
  have hez := D.z.2 e z (Ne.symm nze)
  have hfh := D.z.2 f h nfh
  have hfz := D.z.2 f z (Ne.symm nzf)
  have hgz := D.z.2 g z (Ne.symm nzg)
  have hhz := D.z.2 h z (Ne.symm nzh)
  omega

end
end BorsukRoots

end

section
-- source RootLocal.lean

/- For GearoidDC. The local obstruction in a connected diagram of
   rank at least nine is the six-vertex subtree of arm lengths 1,2,2. -/
namespace BorsukRoots
open Matrix Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {M : Matrix V V ℤ}

set_option maxHeartbeats 1500000 in
theorem Diagram.forbid7 (D : Diagram M) (a b c d e f g : V)
    (nd : [a,b,c,d,e,f,g].Nodup) (ab : M a b = -1) (ac : M a c = -1)
    (ae : M a e = -1) (cd : M c d = -1) (ef : M e f = -1) (fg : M f g = -1) :
    False := by
  obtain ⟨h,out,gh⟩ := D.eSeven a b c d e f g nd ab ac ae cd ef fg
  apply D.eEight a b c d e f g h _ ab ac ae cd ef fg gh
  simp at out nd ⊢
  grind

set_option maxHeartbeats 1500000 in
theorem Diagram.forbid6 (D : Diagram M) (a b c d e f : V)
    (nd : [a,b,c,d,e,f].Nodup) (ab : M a b = -1) (ac : M a c = -1)
    (ae : M a e = -1) (cd : M c d = -1) (ef : M e f = -1) :
    False := by
  obtain ⟨g,out,dg|fg⟩ := D.eSix a b c d e f nd ab ac ae cd ef
  · apply D.forbid7 a b e f c d g _ ab ae ac ef cd dg
    simp at out nd ⊢
    grind
  · apply D.forbid7 a b c d e f g _ ab ac ae cd ef fg
    simp at out nd ⊢
    grind

theorem Diagram.distinct (D : Diagram M) {a b : V} (ab : M a b = -1) : a ≠ b := by
  rintro rfl
  rw [D.diag] at ab
  omega

theorem Diagram.step (D : Diagram M) {a b : V} (ab : M a b = -1) (non : ¬leaf M a b) :
    ∃ c, c ≠ a ∧ M b c = -1 := by
  by_contra! h
  have ne := D.distinct ab
  have rev : M b a = -1 := (D.z.1 b a).trans ab
  have zero (k : V) (kb : k ≠ b) (ka : k ≠ a) : M b k = 0 :=
    (D.off b k kb.symm).resolve_right (h k ka)
  apply non
  refine ⟨ne.symm,by omega,?_,fun k kb ka => (D.z.1 k b).trans (zero k kb ka)⟩
  rw [mass,← sum_erase_add _ _ (mem_univ b),D.diag]
  rw [sum_eq_single_of_mem a (mem_erase.mpr ⟨ne,mem_univ _⟩)
    (fun k hk ka => zero k (mem_erase.mp hk).1 ka),rev]
  norm_num

set_option maxHeartbeats 1500000 in
theorem Diagram.one_leaf (D : Diagram M) {a b c e : V}
    (bc : b ≠ c) (be : b ≠ e) (ce : c ≠ e)
    (ab : M a b = -1) (ac : M a c = -1) (ae : M a e = -1) :
    leaf M a c ∨ leaf M a e := by
  by_contra! fail
  obtain ⟨d,da,cd⟩ := D.step ac fail.1
  obtain ⟨f,fa,ef⟩ := D.step ae fail.2
  have nab := D.distinct ab
  have nac := D.distinct ac
  have nae := D.distinct ae
  have ncd := D.distinct cd
  have nef := D.distinct ef
  have db : d ≠ b := by
    intro eq
    subst b
    exact D.triangle a c d (by simp; grind) ac ab cd
  have de : d ≠ e := by
    intro eq
    subst e
    exact D.triangle a c d (by simp; grind) ac ae cd
  have fb : f ≠ b := by
    intro eq
    subst b
    exact D.triangle a e f (by simp; grind) ae ab ef
  have fc : f ≠ c := by
    intro eq
    subst c
    exact D.triangle a e f (by simp; grind) ae ac ef
  have df : d ≠ f := by
    intro eq
    subst f
    exact D.square a c e d (by simp; grind) ac ae cd ef
  exact D.forbid6 a b c d e f (by simp; grind) ab ac ae cd ef

theorem Diagram.local_condition (D : Diagram M) : localCondition M := by
  intro i
  let s := univ.filter (fun j => M i j = -1)
  have mem (j : V) : j ∈ s ↔ M i j = -1 := by simp [s]
  have size : mass M i = 2 - (s.card : ℤ) := by
    have eq (j : V) : M i j = 2 * delta i j + (if M i j = -1 then -1 else 0) := by
      by_cases ji : j = i
      · subst j; simp [delta,D.diag]
      rcases D.off i j (Ne.symm ji) with r|r <;> simp [r,delta,ji]
    rw [mass]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ (univ : Finset V)) => eq j)]
    rw [sum_add_distrib,← mul_sum,sum_delta,← sum_filter]
    change 2 * 1 + ∑ _ ∈ s, (-1:ℤ) = _
    simp [sub_eq_add_neg]
  by_cases small : s.card ≤ 2
  · left; omega
  obtain ⟨b,hb,c,hc,e,he,bc,be,ce⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
  have ab := (mem b).mp hb
  have ac := (mem c).mp hc
  have ae := (mem e).mp he
  have cover : s ⊆ {b,c,e} := by
    intro x hx
    by_contra bad
    have ax := (mem x).mp hx
    have nb := D.distinct ab
    have nc := D.distinct ac
    have ne := D.distinct ae
    have nx := D.distinct ax
    simp at bad
    exact D.claw i b c e x (by simp; grind) ab ac ae ax
  have le := Finset.card_le_card cover
  rw [show ({b,c,e} : Finset V).card = 3 by simp [bc,be,ce]] at le
  right
  refine ⟨by omega,?_⟩
  rcases D.one_leaf bc be ce ab ac ae with h|h
  · rcases D.one_leaf bc.symm ce be ac ab ae with h'|h'
    · exact ⟨b,c,bc,h',h⟩
    · exact ⟨c,e,ce,h,h'⟩
  · rcases D.one_leaf be.symm ce.symm bc ae ab ac with h'|h'
    · exact ⟨b,e,be,h',h⟩
    · exact ⟨c,e,ce,h',h⟩

end
end BorsukRoots

end

section
-- source RootFinish.lean

/- For GearoidDC. Discharge the high-rank premise in the conditional
   assembly for @Antimony67's positive-semidefinite hypothesis. -/
namespace BorsukRoots
open Matrix
open scoped Classical

theorem classify : Classification := by
  intro V _ A pos big diag off conn
  have int (i j : V) : ∃ z : ℤ, A i j = z := by
    by_cases ne : i = j
    · exact ⟨2,by rw [ne,diag]; norm_num⟩
    rcases off i j ne with hz|ho
    · exact ⟨0,by rw [hz]; norm_num⟩
    · exact ⟨-1,by rw [ho]; norm_num⟩
  choose z hz using int
  let M : Matrix V V ℤ := Matrix.of z
  have eq (i j : V) : A i j = (M i j : ℝ) := hz i j
  have equal : A = realMat M := Matrix.ext eq
  have dg (i : V) : M i i = 2 := by
    have e := diag i
    rw [eq] at e
    exact_mod_cast e
  have od (i j : V) (ne : i ≠ j) : M i j = 0 ∨ M i j = -1 := by
    have e := off i j ne
    rw [eq] at e
    exact_mod_cast e
  have sym (i j : V) : M i j = M j i := by
    have e : A i j = A j i := by simpa using pos.isHermitian.apply j i
    rw [eq,eq] at e
    exact_mod_cast e
  have zm : ZMatrix M := ⟨sym,fun i j ne => by rcases od i j ne with r|r <;> omega⟩
  have D : Diagram M := by
    refine ⟨zm,equal ▸ pos,big,dg,od,?_⟩
    intro s ne closed
    apply conn s ne
    intro i hi j ij
    apply closed i hi j
    intro mn
    apply ij
    rw [eq,mn,Int.cast_zero]
  rw [equal]
  exact peel zm D.local_condition

theorem high_unconditional : BorsukExceptional.High := high classify
end BorsukRoots
end

/- Closed arithmetic checker for the low-rank extension certificates.
   Kept separate from linear algebra to bound memory when compiling.
   LowClassIndex proves the correspondence to LowClassCheck. -/
namespace BorsukLow.Pure

def extEntry (r w u i j : Nat) : Int :=
  if i == j then 2 else
  if i == r then if u.testBit j then 1 else 0
  else if j == r then if u.testBit i then 1 else 0
  else if w.testBit (max i j * (max i j - 1) / 2 + min i j) then 1 else 0

def mat (r w : Nat) (i j : Fin r) : Int :=
  if i.val == j.val then 2 else
    let k := max i.val j.val
    if w.testBit (k*(k-1)/2+min i.val j.val) then 1 else 0

def tot : (n : Nat) → (Fin n → Int) → Int
  | 0,_ => 0
  | n+1,f => f 0 + tot n (fun i => f i.succ)
def allF : (n : Nat) → (Fin n → Bool) → Bool
  | 0,_ => true
  | n+1,f => f 0 && allF n (fun i => f i.succ)

def fastAdj (r : Nat) (H : Fin r → Fin r → Int) (u v : Nat) : Int :=
  tot r fun i => if u.testBit i.val then tot r (fun j => if v.testBit j.val then H i j else 0) else 0

def invCheck (r w : Nat) (d : Int) (H : Fin r → Fin r → Int) : Bool :=
  decide (0 < d) && allF r fun i => allF r fun j =>
    tot r (fun k => H i k * mat r w k j) == if i == j then d else 0

def wordAt (packed i : Nat) : Nat := (packed >>> (i*28)) % 268435456

def allBefore : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,f => f n && allBefore n f

def dst (r t i : Nat) : Nat := Nat.mod (Nat.mod (Nat.shiftRight t (Nat.mul i 4)) 16) (Nat.succ r)

def pairIdx (i j : Nat) : Nat := Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j

def pairOK (r w u a b z k : Nat) : Bool :=
  (!Nat.beq a b) && Nat.beq
    (if Nat.beq a r then Nat.mod (Nat.shiftRight u b) 2 else
    if Nat.beq b r then Nat.mod (Nat.shiftRight u a) 2 else
    Nat.mod (Nat.shiftRight w (if Nat.ble b a then pairIdx a b else pairIdx b a)) 2)
    (Nat.mod (Nat.shiftRight z k) 2)

private theorem readBit (x i : Nat) :
    Int.ofNat (Nat.mod (Nat.shiftRight x i) 2) = if x.testBit i then 1 else 0 := by
  change Int.ofNat ((x >>> i) % 2) = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp only [decide_eq_true_eq]
  split
  · next h => rw [h]; rfl
  · next h =>
    have h' : x / 2 ^ i % 2 = 0 := by omega
    rw [h']; rfl

theorem pairOK_eq (r w u a b z k : Nat) : pairOK r w u a b z k =
    ((a != b) && (extEntry r w u a b == if z.testBit k then 1 else 0)) := by
  have cmp (x y : Nat) : Nat.beq x y = (Int.ofNat x == Int.ofNat y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.beq_eq,beq_iff_eq]
    exact ⟨congrArg Int.ofNat, Int.ofNat.inj⟩
  have idx : (if Nat.ble b a then pairIdx a b else pairIdx b a) =
      max a b * (max a b - 1) / 2 + min a b := by
    simp only [Nat.ble_eq]
    split
    · next h => rw [Nat.max_eq_left h,Nat.min_eq_right h]; rfl
    · next h =>
      have p := Nat.le_of_not_le h
      rw [Nat.max_eq_right p,Nat.min_eq_left p]
      rfl
  unfold pairOK
  rw [idx,cmp _ (Nat.mod _ 2),readBit z k]
  have eq (x y : Nat) : Nat.beq x y = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.beq_eq,beq_iff_eq]
  rw [eq a b,eq a r,eq b r]
  unfold extEntry
  by_cases h : a = b
  · simp [h]
  simp only [beq_iff_eq,if_neg h]
  have nq : (!(a == b)) = (a != b) := rfl
  rw [nq]
  split <;> first | rw [readBit] | split <;> rw [readBit]

def permOK (r w u z t : Nat) : Bool :=
  allBefore (r+1) fun i => allBefore i fun j =>
    pairOK r w u (dst r t i) (dst r t j) z (pairIdx i j)

def certificate (r w : Nat) (d : Int) (H : Fin r → Fin r → Int)
    (packed size evidence : Nat) : Bool :=
  allBefore (2^r) fun u =>
    let recd := (evidence >>> (u*42)) % 4398046511104
    if recd == 0 then decide (2*d ≤ fastAdj r H u u)
    else
      let i := (recd-1) % 1024
      decide (i < size) && permOK r w u (wordAt packed i) ((recd-1) / 1024)

def decode (r code : Nat) (i j : Fin r) : Int :=
  Int.ofNat ((code >>> ((r*i.val+j.val)*10)) % 1024) - 512

def check (r w : Nat) (d : Int) (code packed size evidence : Nat) : Bool :=
  let H := decode r code
  invCheck r w d H && certificate r w d H packed size evidence

end BorsukLow.Pure

namespace BorsukLow
namespace Pure
def prof (r u : Nat) (i : Fin r) : Int := if u.testBit i.val then 1 else 0
def column (r w u : Nat) (i : Fin r) : Int :=
  if h : u < r then mat r w i ⟨u,h⟩ else prof r (u-r) i

def dot (r w : Nat) (d : Int) (H : Fin r → Fin r → Int) (u v : Nat) : Int :=
  if hu : u < r then d * column r w v ⟨u,hu⟩
  else if hv : v < r then d * column r w u ⟨v,hv⟩
  else fastAdj r H (u-r) (v-r)

def dmask (i : Nat) := match i with
  | 0 => 0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000
  | 1 => 0x1000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000000001000001000000000000
  | 2 => 0x1000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000000001000001000001000001000000000000000000000000
  | 3 => 0x1000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000
  | 4 => 0x1000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x1000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x1000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x1000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def doffset : Int := 0x800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000
def dvals (r : Nat) (H : Fin r → Fin r → Int) : Int :=
  doffset + tot r (fun i => tot r (fun j => H i j * Int.ofNat (dmask i.val &&& dmask j.val)))
def dtest (r : Nat) (d : Int) (H : Fin r → Fin r → Int) (u : Nat) : Bool :=
  (dvals r H / 16777216^u) % 16777216 == 8388608 + 2*d

def active (r : Nat) (d : Int) (H : Fin r → Fin r → Int) : List Nat :=
  (List.range r) ++ (((List.range (2^r)).filter fun u => dtest r d H u).map (r+·))

end Pure
end BorsukLow

/- Generated by lowclass.py for GearoidDC.
   Arithmetic, exclusions, permutations and table indices checked by Lean. -/
namespace BorsukLow

def index2 : Nat := 0x10000000
def index3 : Nat := 0x7000000600000020000000
def index4 : Nat := 0x3f000003e000003a000002a000001a00000120000038000001800000080000000
def index5 : Nat := 0x3ff00003fe00003fa00003ea000036a00003da00002da000019a00003d200001d2000015200003d8000035800002d8000015800003c800002c8000024800001c8000018800000c8000008800001c000000c000000400000000
def index6 : Nat := 0x7fff0007ffe0007ffa0007fea0007f6a000776a0007fda0007eda0006eda0007d9a0007fd20007dd20006dd20005dd200035d20007d520005d5200055520003d520002d5200029520007f580007b580007ed800076d80006ed80007d580006d5800039580002d580007ec800076c80006ec800036c80007e480006e4800066480006dc80007d880006d8800065880005d8800059880002d8800025880007cc80006cc80005cc800054c80004cc800038c800034c800028c800018c80007c880006c880003c8800034880002c8800024880001c88000148800010880006dc000074c00005cc000054c00004cc000034c000030c000014c00005c400004c40000444000038400001c4000018400000c4000008400001c000000c0000004000000000
def index7 : Nat := 0x1fffff01ffffe01ffffa01fffea01fff6a01ff76a01ef76a01fffda01ffeda01feeda01deeda01ffd9a01ffdd201fedd201fddd201fb5d201ffd5201fdd5201bdd5200edd5201fd55201bd55201ad55201fbd5201bbd5201abd5201fad52017ad52015ad5200f2d5201fa95200fa95200ba95200aa95201ffb5801ff6d801f76d801feed801eeed801deed801fed5801eed5801ded5801fb95801eb95800db95801fad5801dad580172d58015ad5800ead5800b2d5801ff6c801feec801eeec801deec801db6c801fee4801eee4801dee4801fe64801de64801ce64801eedc801dedc801fed8801eed8801ded8801de58801ddd8801fd98801dd98801bd98801b598801fad8801dad8801bad8801b2d88016ad88015ad8800ead8800b2d8801fa58801da58801ca588015a588014a58800ba58800b258801fecc801decc801ddcc801fd4c801bd4c801fccc801dccc801bccc801accc8019ccc801db8c800ab8c8009b8c801fb4c801eb4c801db4c801cb4c801bb4c801ab4c8019b4c801734c8016b4c800db4c800b34c8009b4c801fa8c801da8c800ba8c801f98c801b98c801998c801698c800e98c800d98c800c98c800a98c800618c801dec8801dbc8801fb48801db48801bb48801b3488017b488016b48800db48800b348801fac8801dac8801b2c88019ac88016ac88015ac8800cac8800b2c88006ac8801fa48801da488017a488016a488015a488014a48800da48800ba48800b2488009a48800924880169c880159c8800c9c8801f948801b94880199488017948801694880139488012948800f148800d948800b14880099488009148800714880061488005948800d90880059088004908801eedc001edcc001ddcc001f54c001dd4c001cd4c001bd4c001b54c001bccc001accc0019ccc001bb4c001ab4c000b34c001bb0c001ab0c000bb0c0009b0c001d94c001b94c001994c000f14c000d94c000d14c000c94c000b14c000994c000514c001ddc4001ecc4001bcc4001acc40019cc4000acc4001bc440019c440018c44001bb840019b840009b840008b84001d9c400199c400171c400159c4000d1c4000c9c4001d984001b9840019984001898400171840015984001518400139840013184000d984000c9840009984000898400059840005184001b8c400198c400168c400138c400128c400118c4000e8c4000b0c4000a8c400090c400070c400060c400030c4001b8840019884000e884000b884000a884000988400088840006884000608400038840002884000208400159c000168c000138c000128c000118c0000e0c000068c000060c000028c00013840001184000108400007040000384000030400001840000104000038000001800000080000000000
def index8 : Nat := 0xfffffffffffffeffffffafffff6affff76affef76afbef76afffffdaffffedafffeedaffdeedaf7deedaffffd9afffedd2fffddd2fffb5d2fffdd52ffbdd52feedd52fffd552ffbd552efbd5527bbd552ffad552efad552ebad552ffbbd52efabd52fffad52ff7ad52ff5ad52fef2d52fefa952defa952feba952deba952beba9527aba952feaa952beaa952aeaa952aaaa9527eaa9525eaa95256aa95254aa952fff76d8ffeeed8ffdeed8f7deed8ffeed58ffded58ffeb958fedb958ffdad58ff72d58ff5ad58feead58feb2d58ffeeec8ffdeec8fbdeec8f7deec8fbdb6c8f7db6c8ffeee48fbdee48f7dee48ffde648fbde648f7de648ffce648f7ce648f3ce648fbdedc8f7dedc8ffeed88fbded88fbde588fbddd88ffdd988fbdd988f7bd988ffb5988f7b5988efb5988edb5988ffdad88f7dad88f7bad88ffb2d88f7b2d88efb2d88edb2d88ff6ad88ef6ad88ed6ad88f75ad88db5ad88f6ead88daead886cead88feb2d88eeb2d88ecb2d88bab2d88acb2d8876b2d885ab2d88ffda588fbda588f7ca588ff5a588f75a588db5a588ff4a588f74a588f34a588d74a588d34a588f6ba588d6ba588feb2588f6b2588aeb2588acb258876b258872b258856b258852b2588ffdecc8f7decc8f7ddcc8ffdccc8f7dccc8f7bccc8ffaccc8efaccc8ff9ccc8f79ccc8ef9ccc8eb9ccc8e79ccc8f7db8c8f69b8c8aa9b8c8a69b8c8ffdb4c8fbdb4c8f7db4c8f7cb4c8f7bb4c8ffab4c8fbab4c8efab4c8ebab4c8f79b4c8eb9b4c8f7734c86b734c8ff6b4c8fb6b4c8ef6b4c8eb6b4c8dd6b4c8db6b4c8f6db4c8dadb4c8feb34c8eeb34c8eab34c8dcb34c876b34c85ab34c8fe9b4c8f69b4c8ee9b4c8e69b4c8b69b4c8ac9b4c8a69b4c87a9b4c85c9b4c8ffda8c8f7da8c8f6ba8c8ff998c8ef998c8e7998c8ff698c8ef698c8e7698c8db698c8dae98c866e98c8fed98c8f6d98c8eed98c8e6d98c8dcd98c8bad98c8b6d98c86cd98c85ad98c8fec98c8f6c98c8dac98c8bac98c8b6c98c8b2c98c86ec98c85cc98c8fea98c8eea98c8eca98c8b6a98c876a98c85ca98c8fe618c86e618c8f7dbc88f7db488f7bb488ffb3488f7b3488f77b488ff6b488f76b488ef6b488ed6b488df6b488db6b488f6db488dadb488deb3488dab348876b34885ab3488f7dac88ff9ac88f79ac88ff6ac88f76ac88ed6ac88e76ac88db6ac88ff5ac88f75ac88db5ac88fecac88f6cac88dacac88feb2c88f6b2c88ecb2c88e6b2c88d6b2c88b2b2c88acb2c885ab2c8856b2c8832b2c88da6ac88d66ac88b26ac88ac6ac88666ac88f7da488f77a488f76a488db6a488ff5a488f75a488db5a488d75a488735a488ff4a488f74a488df4a488db4a488d74a488d34a488f6da488d6da488d2da488f6ba488feb2488f6b2488deb2488dab2488d6b2488d2b2488b6b2488aeb2488acb248876b24885ab248856b248852b2488fe9a488f69a488b69a488a69a488749a4885a9a488f69248876924885a9248856924885292488ed69c88db69c88e759c88db59c88d759c886d59c88e6c9c88dac9c88b4c9c88b2c9c886cc9c8856c9c88ff99488e799488ff69488ef69488e769488df69488db694886769488e739488db39488ff29488ef29488e729488df29488db29488cf29488cb29488daf14884af1488f6d9488eed9488e6d9488ded9488dad9488d2d9488cad9488bcd9488b6d94886cd94885ad94884ad9488feb1488ecb1488dab1488ceb1488cab1488b6b1488acb148866b14885ab148856b148852b14884ab148834b1488e699488ca99488ac994885a99488fe91488ee91488e691488bc91488b691488ac91488a691488a4914885e914885a914884e914884a91488da71488ac7148866714884a71488fe61488de61488da614886e61488366148826614882461488fe59488d659488ce59488b659488a659488965948872594886c594886a594885a594884c594884a5948838594883259488dad9088b6d9088da59088cc59088b659088a6590889a5908896590886c59088685908832590882c59088b649088964908892490886c4908836490882c4908826490882449088fdeedc0fbddcc0fdcd4c0fdbd4c0f7bd4c0f3bd4c0efb54c0f7bccc0f3accc0efaccc0edaccc0ef9ccc0eb9ccc0e79ccc0f7bb4c0f3ab4c0efab4c0eeb34c0b4b34c0fbbb0c0f7ab0c0efab0c0edab0c0fabb0c0eabb0c0dabb0c072bb0c0ee9b0c0ea9b0c0ae9b0c0a69b0c0589b0c0f7b94c0ef994c0eb994c0e7994c0eef14c0eed94c0fad14c0f6d14c0eed14c0e6d14c0dcd14c0d8d14c0bcd14c0b6d14c0b4d14c06ed14c06ad14c05ad14c0f6c94c0eec94c0eac94c0bcc94c0b6c94c0b4c94c06ec94c066c94c05cc94c0eeb14c0eab14c0b4b14c066b14c052b14c0ee994c0e6994c0b2994c0ac994c0a6994c06a994c058994c052994c04c994c0ee514c0da514c0cc514c07a514c06e514c06a514c066514c058514c04a514c02c514c0fbbcc40f7bcc40f7acc40f3acc40efacc40ef9cc40eb9cc40e79cc40f6acc40e6acc4072acc40fb9c440ef9c440eb9c440e79c440ef8c440e78c440e38c440f7bb840ef9b840eb9b840ee9b840aa9b8406a9b840ee8b840e68b840a68b840a28b840fb99c40f799c40eb99c40e799c40f771c40e771c406771c40e759c40dd59c40e6d1c40dcd1c40f6c9c40e6c9c40d6c9c40b4c9c4066c9c40fb99840ef99840eb99840e799840e789840f771840ef71840e77184067718406371840e759840dd59840e751840dd51840d951840e739840dd39840ef31840e731840dd31840d531840cf31840cd31840e6d9840dcd9840f6c9840eec9840e6c9840e2c9840dcc9840d6c9840d4c9840b6c9840b2c984066c98405cc98404ec98404cc9840f699840ee99840e699840dc99840ce99840cc99840ba99840b299840aa99840a6998406a998405c998405a99840589984054998404c998403299840ee89840e689840e289840b289840a689840a2898405c8984054898404e898404c89840dc59840b259840a6598406a59840dc51840cc518406a51840665184058518404c518402a518402251840f7b8c40ef98c40e798c40ef68c40f738c40e738c40db38c40d738c407338c40ef28c40d728c40d328c40cf28c40ef18c40e718c40cf18c40cb18c40c718c40eee8c40eae8c40cee8c40cae8c40f6b0c40e6b0c40bab0c40b4b0c405ab0c4056b0c404ab0c4046b0c40f6a8c40eea8c40eaa8c40e6a8c40e2a8c40daa8c40cea8c40caa8c40c6a8c40baa8c40b2a8c40aca8c40aaa8c4072a8c4066a8c405ca8c4056a8c4054a8c404ca8c4046a8c4034a8c40ee90c40e690c404e90c40ee70c40ce70c40cc70c40ac70c40aa70c406a70c404a70c40ee60c40da60c40ce60c40ca60c40ba60c40ac60c40aa60c409c60c409860c406e60c406660c404e60c404660c402c60c402a60c402460c40ee30c40d630c40ce30c40c630c40ba30c40aa30c407630c407230c406a30c406630c406230c405a30c405430c405230c404a30c403830c403230c402830c401830c40e798840eee8840e6e8840dce8840f6b8840e6b8840dcb8840bab8840f6a8840eea8840e6a8840dca8840cea8840cca8840baa8840b6a8840b2a8840aea8840aaa884066a88405ca884056a884054a88404ca884032a8840ee98840e698840cc98840c698840ba98840aa98840a69884062988405c988404c988402a98840ee88840e688840ba88840ae88840aa88840a688840a28884066888405c888404e888404c8884046888404488840ee68840dc68840ce68840cc68840c668840ae68840aa688409c688406c68840666884064688404c6884044688402668840ba60840aa60840a2608409a60840986084066608402a6084026608402260840ba38840b638840aa38840a6388409a388407238840623884038388403238840ee28840d628840ce28840c628840ba28840ae28840aa288409a28840962884092288408e288408a2884076288406c2884066288405c2884054288404c28840462884044288403828840362884032288402c28840282884026288401c2884018288401428840762084066208403620840322084026208402220840162084012208401020840e759c00db59c00db38c00d738c00f328c00dd28c00d728c00d328c00cf28c00cd28c00cf18c00cb18c00c718c00dae0c00cae0c0046e0c00ce68c00ca68c00b868c006468c006268c004c68c00ce60c00ca60c006660c006260c004e60c004660c00d628c00ce28c00c628c007428c007228c005c28c005628c005428c005228c004c28c004628c003428c003028c001428c00d738400db18400cf18400cb18400c7184004b18400cf08400c708400c308400ce70400c670400ac70400627040046704004270400d638400c6384009c38400963840054384005238400d630400ce30400c630400c230400b4304009c30400963040094304008e304008c304007230400563040052304004630400423040034304003230400303040016304001430400ce18400c6184009a184008e184008a1840086184005a184004c184004a18400441840038184001c1840018184000c18400ce10400c6104005a104004e104004a104004610400421040038104001a1040018104000e104000a104000810400963800070380009a180008e180008a18000861800038180001a1800018180000a180008e08000860800082080001c080000e080000c08000060800004080000e00000060000002000000000000
end BorsukLow

section
-- source LowDefs.lean

/- For GearoidDC. The finite Gram-table interface for the low-rank
   part of @Antimony67's positive-semidefinite component hypothesis. -/
namespace BorsukLow
open Matrix

def GramTables (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ), A.PosSemidef →
    (∀ i, A i i = 2) → (∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) →
    ∀ p : Fin r → V, (A.submatrix p p).PosDef → A.rank = r →
    ∃ c : V → Fin r, ∀ i j, A i j = 0 → c i ≠ c j

end BorsukLow

end

section
-- source LowCommon.lean

/- Exact integer profiles of unit Gram columns. Prepared for GearoidDC. -/
namespace BorsukLow
open Matrix
def mat (r w : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    if i.val == j.val then 2 else
      let k := max i.val j.val
      if w.testBit (k*(k-1)/2+min i.val j.val) then 1 else 0
def prof (r u : ℕ) (i : Fin r) : ℤ := if u.testBit i.val then 1 else 0
def adj (r : ℕ) (H : Fin r → Fin r → ℤ) (u v : ℕ) : ℤ :=
  ∑ i, prof r u i * ∑ j, H i j * prof r v j
def Inverse (r w : ℕ) (d : ℤ) (H : Fin r → Fin r → ℤ) : Prop :=
  0 < d ∧ ∀ i j, (∑ k, H i k * mat r w k j) = if i = j then d else 0

def tot : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => f 0 + tot n (fun i => f i.succ)
def allF : (n : ℕ) → (Fin n → Bool) → Bool
  | 0,_ => true
  | n+1,f => f 0 && allF n (fun i => f i.succ)
theorem tot_eq (n : ℕ) (f : Fin n → ℤ) : tot n f = ∑ i, f i := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot,ih,Fin.sum_univ_succ]
theorem allF_iff (n : ℕ) (f : Fin n → Bool) : allF n f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [allF]
  | succ n ih => rw [allF,Bool.and_eq_true,ih,Fin.forall_fin_succ]

def fastAdj (r : ℕ) (H : Fin r → Fin r → ℤ) (u v : ℕ) : ℤ :=
  tot r fun i => if u.testBit i.val then tot r (fun j => if v.testBit j.val then H i j else 0) else 0

theorem fastAdj_eq (r : ℕ) (H : Fin r → Fin r → ℤ) (u v : ℕ) :
    fastAdj r H u v = adj r H u v := by
  simp only [fastAdj,adj,tot_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : u.testBit i.val = true
  · simp only [e,↓reduceIte,prof,one_mul]
    exact Finset.sum_congr rfl fun j _ => by cases v.testBit j.val <;> simp
  · simp [e,prof]
def invCheck (r w : ℕ) (d : ℤ) (H : Fin r → Fin r → ℤ) : Bool :=
  decide (0 < d) && allF r fun i => allF r fun j =>
    tot r (fun k => H i k * mat r w k j) == if i == j then d else 0
theorem inverse_of {r w : ℕ} {d : ℤ} {H : Fin r → Fin r → ℤ}
    (h : invCheck r w d H = true) : Inverse r w d H := by
  simpa only [Inverse,invCheck,Bool.and_eq_true,decide_eq_true_eq,
    allF_iff,tot_eq,beq_iff_eq] using h
theorem bits (n : ℕ) (f : ℕ → Bool) :
    ∃ b < 2^n, ∀ i < n, b.testBit i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := ih (fun i => f (i+1))
    refine ⟨2*b + (f 0).toNat,?_,?_⟩
    · rw [pow_succ]; cases f 0 <;> simp <;> omega
    · rintro (_|i) hi
      · cases f 0 <;> simp [Nat.testBit_zero]
      rw [← Nat.testBit_div_two]
      have eq : (2*b+(f 0).toNat)/2 = b := by cases f 0 <;> simp <;> omega
      rw [eq]; exact h i (by omega)

end BorsukLow

end

section
-- source LowProfiles.lean

/- From a positive definite basis to integer distance profiles.
   Based on the column argument in exceptional/Exceptional.lean.
   Parent reduction by @Antimony67. -/
namespace BorsukLow
open Matrix
open scoped Classical
variable {r w : ℕ} {V : Type} [Fintype V] {A : Matrix V V ℝ} {p : Fin r → V}

def Case (r w : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ), A.PosSemidef →
    (∀ i, A i i = 2) → (∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) →
    ∀ p : Fin r → V, (A.submatrix p p).PosDef → A.rank = r →
    (∀ i j, A (p i) (p j) = (mat r w i j : ℝ)) →
    ∃ c : V → Fin r, ∀ i j, A i j = 0 → c i ≠ c j

def column (r w u : ℕ) (i : Fin r) : ℤ :=
  if h : u < r then mat r w i ⟨u,h⟩ else prof r (u-r) i

def dot (r w : ℕ) (d : ℤ) (H : Fin r → Fin r → ℤ) (u v : ℕ) : ℤ :=
  if hu : u < r then d * column r w v ⟨u,hu⟩
  else if hv : v < r then d * column r w u ⟨v,hv⟩
  else fastAdj r H (u-r) (v-r)

def active (r : ℕ) (d : ℤ) (H : Fin r → Fin r → ℤ) : List ℕ :=
  (List.range r) ++ (((List.range (2^r)).filter fun u => fastAdj r H u u == 2*d).map (r+·))

theorem coordinates (good : (A.submatrix p p).PosDef) (hr : A.rank = r) :
    ∀ y, ∃ c : Fin r → ℝ, (A.submatrix id p) *ᵥ c = A.col y := by
  let C := A.submatrix id p
  have ci : Function.Injective C.mulVec := by
    intro x y he
    apply Matrix.mulVec_injective_iff_isUnit.mpr good.isUnit
    funext i
    exact congrFun he (p i)
  have li := Matrix.mulVec_injective_iff.mp ci
  have eq : Submodule.span ℝ (Set.range C.col) = Submodule.span ℝ (Set.range A.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
    · rw [finrank_span_eq_card li,← Matrix.rank_eq_finrank_span_cols,hr,Fintype.card_fin]
  intro y
  have mem : A.col y ∈ LinearMap.range C.mulVecLin := by
    rw [Matrix.range_mulVecLin,eq]
    exact Submodule.subset_span (Set.mem_range_self y)
  exact LinearMap.mem_range.mp mem

theorem profile (off : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1)
    (table : ∀ i j, A (p i) (p j) = (mat r w i j : ℝ)) (x : V) :
    ∃ u < r+2^r, (u < r → ∃ j : Fin r, u = j.val ∧ x = p j) ∧
      ∀ i, A (p i) x = (column r w u i : ℝ) := by
  by_cases occurs : ∃ j, x = p j
  · obtain ⟨j,rfl⟩ := occurs
    exact ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_add_right _ _),fun _ => ⟨j,rfl,rfl⟩,fun i => by simp [column,j.isLt,table]⟩
  let f (i : ℕ) := if h : i < r then decide (A (p ⟨i,h⟩) x = 1) else false
  obtain ⟨b,hb,hf⟩ := bits r f
  refine ⟨r+b,by omega,by omega,?_⟩
  intro i
  have ne : p i ≠ x := fun e => occurs ⟨i,e.symm⟩
  rcases off _ _ ne with e|e <;> simp [column,prof,hf _ i.isLt,f,e]

theorem scale (good : (A.submatrix p p).PosDef) (hr : A.rank = r)
    (ps : A.PosSemidef) (table : ∀ i j, A (p i) (p j) = (mat r w i j : ℝ))
    {d : ℤ} {H : Fin r → Fin r → ℤ} (inv : Inverse r w d H)
    {x y : V} {u v : ℕ}
    (bx : u < r → ∃ j : Fin r, u = j.val ∧ x = p j)
    (by' : v < r → ∃ j : Fin r, v = j.val ∧ y = p j)
    (vx : ∀ i, A (p i) x = (column r w u i : ℝ))
    (vy : ∀ i, A (p i) y = (column r w v i : ℝ)) :
    (dot r w d H u v : ℝ) = (d : ℝ) * A x y := by
  have sym (x y : V) : A x y = A y x := by simpa using ps.isHermitian.apply y x
  by_cases hu : u < r
  · obtain ⟨i,rfl,rfl⟩ := bx hu
    simp [dot,i.isLt,vy]
  by_cases hv : v < r
  · obtain ⟨j,rfl,rfl⟩ := by' hv
    rw [sym]
    simp [dot,hu,j.isLt,vx]
  simp only [column,dif_neg hu,dif_neg hv] at vx vy
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => H i j
  let M := A.submatrix p p
  have bm : B * M = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, B, M, submatrix_apply,table,Matrix.of_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    have eq := congrArg (Int.cast : ℤ → ℝ) (inv.2 i j)
    push_cast at eq
    simpa [mul_ite] using eq
  obtain ⟨c,hc⟩ := coordinates good hr y
  have mult : M *ᵥ c = fun i => (prof r (v-r) i : ℝ) :=
    funext fun i => (congrFun hc (p i)).trans (vy i)
  have bvec : B *ᵥ (fun i => (prof r (v-r) i : ℝ)) = (d : ℝ) • c := by
    rw [← mult, Matrix.mulVec_mulVec,bm,Matrix.smul_mulVec,Matrix.one_mulVec]

  have mixed : (fun i => (prof r (u-r) i : ℝ)) ⬝ᵥ B *ᵥ (fun i => (prof r (v-r) i : ℝ)) =
      (d : ℝ) * A x y := by
    have e : A x y = (A.submatrix id p) x ⬝ᵥ c := (congrFun hc x).symm
    rw [bvec,e]
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,submatrix_apply,id,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sym x (p i),vx]
    ring
  simp only [B,Matrix.mulVec,dotProduct,Matrix.of_apply] at mixed
  simp only [dot,dif_neg hu,dif_neg hv,fastAdj_eq,adj]
  push_cast
  exact mixed

theorem sufficient {d : ℤ} {H : Fin r → Fin r → ℤ} (inv : Inverse r w d H)
    (colors : ∀ {V : Type} (f : V → ℕ), (∀ i, f i ∈ active r d H) →
      (∀ i j, i ≠ j → dot r w d H (f i) (f j) = 0 ∨ dot r w d H (f i) (f j) = d) →
      ∃ c : V → Fin r, ∀ i j, dot r w d H (f i) (f j) = 0 → c i ≠ c j) : Case r w := by
  intro V _ A ps diag off p good hr table
  choose f limit basis entry using profile off table
  have eq (i j : V) := scale good hr ps table inv (basis i) (basis j) (entry i) (entry j)
  have covers (i : V) : f i ∈ active r d H := by
    rw [active, List.mem_append]
    by_cases h : f i < r
    · exact Or.inl (List.mem_range.mpr h)
    right
    have e := eq i i
    simp only [dot,dif_neg h,diag] at e
    refine List.mem_map.mpr ⟨f i-r,List.mem_filter.mpr ⟨List.mem_range.mpr (by have := limit i; omega),?_⟩,by omega⟩
    rw [beq_iff_eq]
    apply Int.cast_injective (α := ℝ)
    push_cast; rw [e,mul_comm]
  have allowed (i j : V) (ne : i ≠ j) :
      dot r w d H (f i) (f j) = 0 ∨ dot r w d H (f i) (f j) = d := by
    have e := eq i j
    rcases off i j ne with h|h
    · left; apply Int.cast_injective (α := ℝ); simp [e,h]
    · right; apply Int.cast_injective (α := ℝ); simp [e,h]
  obtain ⟨c,hc⟩ := colors f covers allowed
  refine ⟨c,fun i j h => hc i j ?_⟩
  apply Int.cast_injective (α := ℝ)
  simp [eq,h]

end BorsukLow

end

section
-- source LowClassLists.lean

/- For GearoidDC. Gram words ordered as in exceptional/trees.txt.
   Generated by lowclass.py. Completeness is proved in LowClass*.lean. -/
namespace BorsukLow

def words1 : List ℕ := [
  0]

def words2 : List ℕ := [
  0,1]

def words3 : List ℕ := [
  0,2,6,7]

def words4 : List ℕ := [
  0,8,24,56,18,26,42,58,62,63]

def words5 : List ℕ := [
  0,64,192,448,136,200,392,456,584,712,968,344,
  728,856,984,338,466,978,410,730,986,874,1002,1018,
  1022,1023]

def words6 : List ℕ := [
  0,1024,3072,7168,2112,3136,6208,7232,14400,17472,19520,23616,
  5312,12480,13504,19648,21696,23744,29888,28096,4232,5256,7304,9352,
  11400,13448,15496,27784,31880,6344,10440,13512,14536,19656,21704,23752,
  27848,31944,9608,11656,22920,23944,25992,28040,32136,28104,26184,28232,
  32328,14024,28360,30408,32456,11608,14680,27992,32088,28376,30424,32472,
  31576,32600,10578,11602,15698,21842,23890,32082,13778,24018,28114,32210,
  32722,32154,28378,32474,32730,30570,32618,32746,32762,32766,32767]

def words7 : List ℕ := [
  0,32768,98304,229376,66560,99328,197632,230400,459776,1082368,1147904,1278976,
  166912,396288,429056,920576,1149952,1215488,1281024,1477632,1416192,133184,165952,231488,
  395328,428096,559168,624704,690240,755776,952384,1673280,1804352,199744,396352,461888,
  592960,691264,724032,953408,1150016,1215552,1281088,1477696,1674304,1805376,333888,366656,
  563264,628800,825408,890944,1251392,1284160,1382464,1415232,1513536,1611840,1677376,1808448,
  1939520,826432,859200,1416256,1514560,1678400,1940544,571456,636992,1685568,1816640,1623104,
  1688640,1819712,707648,1690688,1756224,1821760,2018368,1956928,332992,627904,726208,824512,
  857280,890048,988352,1676480,1807552,1938624,635072,766144,1749184,1814720,734400,1750208,
  1815744,1690816,1756352,1821888,1791168,1823936,1889472,1955008,2053312,1957056,2022592,2026944,
  299144,364680,888968,365704,398472,464008,595080,627848,726152,889992,988296,1217672,
  1283208,1479816,1545352,1676424,1807496,2069640,826504,1416328,1481864,599176,631944,730248,
  763016,894088,1352840,1418376,1483912,1549448,1942664,2073736,437384,732296,830600,1420424,
  1485960,1682568,1780872,1944712,2075784,734344,898184,1488008,1553544,1782920,1815688,1946760,
  2077832,1948808,1961096,399560,694472,825544,891080,956616,1480904,1677512,1808584,2070728,
  764104,1943752,2074824,636104,734408,898248,1488072,1520840,1684680,1750216,1815752,1881288,
  1946824,2012360,2077896,637128,702664,1947848,1690824,1756360,1821896,1952968,2084040,1823944,
  2086088,1957064,1961160,2092232,730504,763272,1353096,1418632,1877384,1942920,2073992,732552,
  961928,1420680,1486216,1781128,1813896,1944968,2076040,1792392,1825160,1956232,2087304,1957256,
  1959304,1961352,2026888,2092424,1961416,2026952,1893960,1959496,2090568,1961544,2027080,2092616,
  1947336,1961672,2027208,2092744,2094792,732504,961880,1420632,1518936,1944920,2075992,899416,
  2013528,2079064,1961304,2026840,2092376,1961688,2027224,2092760,2062040,2094808,2095960,698706,
  764242,1026386,2074962,994642,1420626,1551698,2075986,1752402,1817938,2080082,1758546,1824082,
  2086226,974162,1826130,2088274,2096466,2078162,2088402,2092498,2096594,2096538,1961690,2092762,
  2096858,2097114,2029418,2094954,2097002,2097130,2097146,2097150,2097151]

def words8 : List ℕ := [
  0,2097152,6291456,14680064,4227072,6324224,12615680,14712832,29392896,136347648,140541952,148930560,
  10584064,25264128,27361280,58818560,140607488,144801792,148996096,161579008,117669888,157515776,8455168,10552320,
  14746624,25232384,27329536,58786816,69272576,73466880,77661184,81855488,94438400,207684608,216073216,12682240,
  25265152,29459456,58819584,71402496,77693952,79791104,94471168,140608512,144802816,148997120,161580032,207717376,
  216105984,21169152,23266304,50529280,52626432,54723584,69403648,73597952,86180864,90375168,119735296,146998272,
  149095424,155386880,157484032,163775488,188941312,203621376,207815680,216204288,224592896,86213632,88310784,157516800,
  163808256,207848448,224625664,69665792,73860096,103220224,180814848,208077824,216466432,204506112,208700416,217089024,
  78742528,208765952,212960256,217154560,229737472,225674240,21138432,50498560,54692864,73567232,79858688,86150144,
  88247296,90344448,96635904,119704576,121801728,207784960,216173568,224562176,73796608,82185216,103156736,107351040,
  212208640,216402944,80120832,103189504,105286656,193367040,212241408,216435712,74320896,212732928,229510144,208768000,
  212962304,217156608,215124992,217222144,221416448,225610752,231902208,254970880,225676288,229870592,230005760,242588672,
  16910400,19007552,23201856,35784768,39979072,52561984,56756288,107087936,123865152,21137472,25331776,29526080,
  40011840,42108992,46303296,52594752,56789056,58886208,71469120,73566272,79857728,88246336,96634944,107120704,
  113412160,123897920,144869440,149063744,153258048,157452352,161646656,178423872,182618176,195201088,207784000,216172608,
  224561216,249727040,52660288,58951744,102991936,119769152,161712192,174295104,178489408,191072320,195266624,36046912,
  40241216,44435520,107350080,159778880,161876032,170264640,178653248,195430464,40273984,71731264,80119872,105285696,
  107382848,113674304,164005952,178686016,182880320,208046144,214337600,216434752,231114816,249989184,71862336,73959488,
  80250944,82348096,97028160,107513920,170428480,174622784,178817088,183011392,195594304,241731648,250120256,44664896,
  80316480,97093696,103385152,174688320,178882624,195659840,208242752,214534208,241797184,250185792,53119040,80382016,
  88770624,90867776,97159232,107644992,178948160,183142464,187336768,191531072,195725376,214599744,216696896,231376960,
  241862720,250251328,258639936,195790912,231442496,241928256,258705472,231639104,242124864,250513472,242845760,25365568,
  42142784,52628544,58920000,77794368,86182976,88280128,94571584,102960192,107154496,111348800,119737408,123931712,
  178457664,195234880,207817792,216206400,224595008,249760832,38145088,44436544,46533696,73796672,82185280,107351104,
  115739712,159779904,163974208,178654272,180751424,195431488,212208704,216403008,228985920,249957440,78056512,111610944,
  178719808,180816960,214371392,216468544,250022976,82381888,241765440,250154048,55217216,74091584,80383040,88771648,
  90868800,97160256,107646016,120228928,178949184,181046336,187337792,195726400,208309312,212503616,216697920,229280832,
  237669440,241863744,246058048,250252352,258640960,74124352,78318656,90901568,95095872,189467712,195759168,241896512,
  258673728,212765760,216960064,246320192,250514496,208768064,212962368,217156672,242322496,250711104,217222208,221416512,
  225610816,250776640,120818752,225676352,229870656,242453568,259230784,251038784,242846784,251235392,259755072,35985472,
  44374080,80025664,92608576,107288640,111482944,214243392,231020608,111515712,174430272,187013184,231053376,80255040,
  82352192,88643648,97032256,170432576,174626880,187209792,237541440,241735744,250124352,53057600,80320576,88709184,
  92903488,95000640,97097792,111777856,174692416,178886720,187275328,195663936,214538304,216635456,231315520,241801280,
  250189888,258578496,80517184,82614336,97294400,107780160,187471936,191666240,223123520,225220672,231512128,237803584,
  241997888,250386496,258775104,231577664,242063424,215160896,217258048,223549504,231938112,242423872,250812480,231970880,
  242456640,227874880,232069184,242554944,232101952,242587712,104273984,108468288,242686016,251074624,259463232,242784320,
  242849856,247044160,251238464,263821376,107781184,189570112,225221696,241998912,258776128,231545920,242031680,232102976,
  242588736,108469312,242687040,259464256,242850880,247045184,259628096,263822400,170440768,174635072,241743936,250132544,
  111786048,178894912,250198080,247052352,251246656,259766336,238601280,242795584,251184192,242861120,247055424,251249728,
  263832640,120245312,241880128,258657344,242863168,247057472,251251776,251317312,255511616,259705920,259771456,263965760,
  46470336,77927616,92607680,107287744,111482048,115676352,128259264,214242496,228922560,249894080,80319680,86611136,
  92902592,111776960,174691520,180982976,187274432,241800384,250188992,86709440,107680960,189469888,246092992,250287296,
  97293504,107779264,116167872,189568192,191665344,197956800,246191296,250385600,258774208,95229120,112006336,116200640,
  189600960,191698112,197989568,227349696,231544000,242029760,250418368,258806976,263001280,250451136,250549440,242848960,
  247043264,251237568,259757248,92909760,174698688,183087296,246001856,250196160,120303808,229355712,246132928,262910144,
  249213120,251310272,259698880,263958720,189478080,250295488,251311296,255505600,259765440,242863296,247057600,251251904,
  249220288,251317440,255511744,259771584,251352256,255579328,259773632,266065088,266130624,264101056,266268096,38047880,
  40145032,46436488,56922248,113545352,153391240,157585544,191139976,46502024,52793480,109416584,113610888,157651080,
  161845384,174428296,191205512,214274184,228954248,191729800,229478536,52794504,59085960,77960328,80057480,94737544,
  111514760,113611912,119903368,157652104,174429320,191206536,216372360,224760968,266704008,38147208,40244360,57021576,
  115741832,228988040,233182344,266736776,78058632,107418760,180819080,229053576,78189704,82384008,94966920,99161224,
  172561544,174658696,180950152,191435912,197727368,241767560,250156168,266933384,94999688,180982920,212440200,241800328,
  55252104,78320776,86709384,90903688,95097992,107680904,181081224,191566984,212538504,216732808,229315720,248190088,
  267064456,78484616,95261832,114136200,191730824,198022280,212702344,221090952,229479560,233673864,242062472,250451080,
  258839688,78582920,229577864,213030024,217224328,229807240,234001544,242390152,250778760,267555976,229872776,242455688,
  108434568,230069384,234263688,242652296,251040904,267818120,242848904,268014728,91004040,114072712,187473032,189570184,
  229416072,241998984,114662536,225811592,230005896,242588808,230071432,248945800,86582408,90776712,94971016,124331144,
  258548872,95003784,122266760,174695560,191472776,258581640,266970248,86713480,90907784,95102088,124462216,181085320,
  183182472,191571080,220931208,225125512,229319816,233514120,258679944,267068552,258712712,221095048,225289352,258843784,
  221553800,225748104,229942408,234136712,259302536,267691144,120956040,225813640,230007944,259368072,267756680,230073480,
  259433608,259499144,259892360,107392136,180792456,187083912,224832648,229026952,53161096,90909832,95104136,181087368,
  187378824,225127560,241904776,248196232,258681992,267070600,229420168,258780296,267168904,230009992,259370120,267758728,
  230075528,242658440,248949896,259435656,267824264,259632264,268020872,259894408,95106184,124466312,229323912,233518216,
  229487752,258847880,230077576,234271880,248951944,251049096,259437704,267826312,259503240,259732616,268121224,259765384,
  259896456,259898504,115742920,266737864,97163464,124426440,191535304,248158408,250255560,267032776,97294536,116168904,
  187472072,191666376,195860680,229415112,258775240,267163848,95262920,114137288,191731912,195926216,231577800,242063560,
  250452168,258840776,267229384,107911368,229546184,230070472,242653384,251041992,267819208,242849992,251238600,268015816,
  258713800,259893448,268282056,97105096,128562376,174699720,180991176,191476936,241808584,250197192,258585800,266974408,
  95106248,124466376,231421128,246101192,250295496,267072712,229487816,258847944,230077640,232174792,246854856,251049160,
  263632072,267826376,112669896,259470536,247051464,259634376,247117000,251311304,263894216,268088520,259765448,259830984,
  259896520,264090824,268285128,174700744,178895048,258586824,259897544,242863304,247057608,251251912,259640520,268029128,
  251317448,268094664,259771592,259902664,268291272,259906760,259910856,268299464,86713736,90908040,120268168,124462472,
  181085576,183182728,258680200,267068808,225158536,258712968,221554056,225748360,255108488,259302792,267691400,230008200,
  259368328,267756936,259827080,264086920,268281224,95104392,124464520,181087624,195767688,248196488,250293640,267070856,
  114208136,229551496,258911624,230010248,259370376,248950152,251047304,267824520,249245064,251342216,259730824,268119432,
  259763592,259894664,268283272,249256328,251353480,259742088,268130696,259774856,264100232,268294536,264101256,264103304,
  264105352,268365192,259911112,264105416,255649352,259843656,268232264,259909192,264103496,268297800,259911240,264105544,
  268365384,259897032,264091336,259911368,264105672,268299976,268365512,267070808,267300184,267758936,267857240,268283224,
  267237720,268351832,268299608,268365144,259911384,268299992,268365528,268400344,88779090,90876242,99264850,132819282,
  178956626,183150930,199928146,267037010,128690514,199993682,233548114,267102546,233810258,267364690,267332946,267758930,
  267890002,268414290,251313490,268156242,247125330,251319634,268096850,129750354,251385170,268162386,268424530,267312466,
  268164434,268426578,268416466,268426706,268430802,268434842,259911386,268299994,268431066,268435162,268435418,264173418,
  268367722,268433258,268435306,268435450,268435454,268435455]

end BorsukLow

end

section
-- source LowClass.lean

/- Prepared for GearoidDC. Exhaust the positive definite basis matrices
   in the PSD component of @Antimony67's reduction. Every extension is
   checked by an explicit permutation or excluded by a Schur inequality. -/
namespace BorsukLow
open Matrix
open scoped Classical

def Classified (r : ℕ) (L : List ℕ) : Prop :=
  ∀ M : Matrix (Fin r) (Fin r) ℝ, M.PosDef → (∀ i, M i i = 2) →
    (∀ i j, i ≠ j → M i j = 0 ∨ M i j = 1) →
    ∃ w ∈ L, ∃ p : Fin r ≃ Fin r, ∀ i j, M (p i) (p j) = (mat r w i j : ℝ)

/-- Principal extension of the word w by the binary column u. -/
def extEntry (r w u i j : ℕ) : ℤ :=
  if i == j then 2 else
  if i == r then if u.testBit j then 1 else 0
  else if j == r then if u.testBit i then 1 else 0
  else if w.testBit (max i j * (max i j - 1) / 2 + min i j) then 1 else 0

def extended (r w u : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Matrix.of fun i j => (extEntry r w u i.val j.val : ℝ)

def ClassStep (r w : ℕ) (L : List ℕ) : Prop :=
  ∀ u < 2 ^ r, (extended r w u).PosDef →
    ∃ z ∈ L, ∃ p : Fin (r+1) ≃ Fin (r+1),
      ∀ i j, extended r w u (p i) (p j) = (mat (r+1) z i j : ℝ)

variable {r w u : ℕ}

theorem ext_prefix (i j : Fin r) :
    extended r w u i.castSucc j.castSucc = (mat r w i j : ℝ) := by
  simp [extended,extEntry,mat,i.isLt.ne,j.isLt.ne]

theorem ext_last (i : Fin r) :
    extended r w u i.castSucc (Fin.last r) = (prof r u i : ℝ) := by
  simp [extended,extEntry,prof,i.isLt.ne]

theorem ext_rev (i : Fin r) :
    extended r w u (Fin.last r) i.castSucc = (prof r u i : ℝ) := by
  simp [extended,extEntry,prof,i.isLt.ne']

theorem ext_diag (i : Fin (r+1)) : extended r w u i i = 2 := by
  simp [extended,extEntry]

theorem classified1 : Classified 1 words1 := by
  intro M _ diag _
  refine ⟨0,by simp [words1],Equiv.refl _,?_⟩
  intro i j
  have e := Subsingleton.elim i j
  subst j
  simp [diag,mat]

theorem classify_succ {L T : List ℕ} (prev : Classified r L)
    (step : ∀ w ∈ L, ClassStep r w T) : Classified (r+1) T := by
  intro M pd diag off
  have inj : Function.Injective (@Fin.castSucc r) := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val (r+1)) e)
  obtain ⟨a,ha,p,hp⟩ := prev _ (pd.submatrix inj) (fun i => diag _)
    (fun i j ne => off _ _ (inj.ne ne))
  let s (i : Fin r) := (p i).castSucc
  let t : Fin (r+1) → Fin (r+1) := Fin.snoc s (Fin.last r)
  have last_ne (i : Fin r) : s i ≠ Fin.last r := by
    intro e
    exact (p i).isLt.ne (congrArg Fin.val e)
  have ti : Function.Injective t := by
    intro i j e
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · simp only [t,Fin.snoc_last,Fin.snoc_castSucc] at e
      exact False.elim (last_ne _ e.symm)
    · simp only [t,Fin.snoc_last,Fin.snoc_castSucc] at e
      exact False.elim (last_ne _ e)
    · simp only [t,Fin.snoc_castSucc] at e
      exact congrArg Fin.castSucc (p.injective (inj e))
  let B (n : ℕ) := if h : n < r then decide (M (s ⟨n,h⟩) (Fin.last r) = 1) else false
  obtain ⟨b,hb,bit⟩ := bits r B
  have col (i : Fin r) : M (s i) (Fin.last r) = (prof r b i : ℝ) := by
    unfold prof
    rw [bit i.val i.isLt]
    rcases off _ _ (last_ne i) with e|e <;> simp [B,i.isLt,e]
  have equal : M.submatrix t t = extended r a b := by
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [t,diag,ext_diag]
    · rename_i j
      simp only [Matrix.submatrix_apply,t,Fin.snoc_last,Fin.snoc_castSucc,ext_rev]
      have sym : M (Fin.last r) (s j) = M (s j) (Fin.last r) := by
        simpa using pd.isHermitian.apply (s j) (Fin.last r)
      exact sym.trans (col j)
    · simp only [Matrix.submatrix_apply,t,Fin.snoc_last,Fin.snoc_castSucc,ext_last,col]
    · rename_i i j
      simp only [Matrix.submatrix_apply,t,Fin.snoc_castSucc,ext_prefix]
      exact hp i j
  have good := pd.submatrix ti
  rw [equal] at good
  obtain ⟨z,hz,q,hq⟩ := step a ha b hb good
  let e := Equiv.ofBijective t (Finite.injective_iff_bijective.mp ti)
  refine ⟨z,hz,q.trans e,?_⟩
  intro i j
  rw [← hq,← equal]
  rfl

theorem admissible {d : ℤ} {H : Fin r → Fin r → ℤ}
    (inv : Inverse r w d H) (pd : (extended r w u).PosDef) :
    fastAdj r H u u < 2*d := by
  let x (i : Fin r) := ∑ k, prof r u k * H k i
  have prod (j : Fin r) : ∑ i,x i * mat r w i j = d * prof r u j := by
    simp only [x,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,inv.2]
    simp [mul_comm]
  have pair : ∑ i, x i * prof r u i = adj r H u u := by
    simp only [x,adj,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  let y : Fin (r+1) → ℝ := Fin.snoc (fun i => (x i : ℝ)) (-(d:ℝ))
  have yn : y ≠ 0 := by
    intro e
    have := congrFun e (Fin.last r)
    simp [y,inv.1.ne'] at this
  have pos := pd.dotProduct_mulVec_pos yn
  rw [show star y = y by ext; simp,Matrix.dotProduct_mulVec] at pos
  have a (i : Fin r) : y i.castSucc = (x i : ℝ) := Fin.snoc_castSucc ..
  have b : y (Fin.last r) = -(d:ℝ) := Fin.snoc_last ..
  have van (j : Fin r) : (y ᵥ* extended r w u) j.castSucc = 0 := by
    rw [Matrix.vecMul_apply,dotProduct,Fin.sum_univ_castSucc]
    have h := congrArg (fun z : ℤ => (z:ℝ)) (prod j)
    simp only [Int.cast_sum,Int.cast_mul] at h
    simp only [Matrix.col,Matrix.transpose_apply,a,b,ext_prefix,ext_rev,h]
    ring
  have endp : (y ᵥ* extended r w u) (Fin.last r) = (adj r H u u : ℝ) - 2*d := by
    rw [Matrix.vecMul_apply,dotProduct,Fin.sum_univ_castSucc]
    have h := congrArg (fun z : ℤ => (z:ℝ)) pair
    simp only [Int.cast_sum,Int.cast_mul] at h
    simp only [Matrix.col,Matrix.transpose_apply,a,b,ext_last,ext_diag,h]
    ring
  rw [dotProduct,Fin.sum_univ_castSucc] at pos
  simp only [van,zero_mul,Finset.sum_const_zero,zero_add,endp,b] at pos
  have dp : (0:ℝ) < d := by exact_mod_cast inv.1
  have lt : (adj r H u u : ℝ) < 2*d := by
    by_contra! h
    exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (by linarith))
  rw [fastAdj_eq]
  exact_mod_cast lt

end BorsukLow

end

section
-- source LowClassCheck.lean

/- The per-prefix certificate packs one 42-bit entry for each possible
   binary column. Zero denotes rejection by the Schur test. A nonzero
   entry minus one packs a 10-bit word index and eight 4-bit images.
   All packed arrays are verified against mathematical definitions. -/
namespace BorsukLow
open Matrix
open scoped Classical

def wordAt (packed i : ℕ) : ℕ := (packed >>> (i*28)) % 268435456

def entries (packed : ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | i,x::xs => (wordAt packed i == x) && entries packed (i+1) xs

theorem memberOfEntries (packed : ℕ) (L : List ℕ) (k : ℕ)
    (test : entries packed k L = true) (j : ℕ) (hj : j < L.length) :
    wordAt packed (k+j) ∈ L := by
  induction L generalizing k j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [entries,Bool.and_eq_true,beq_iff_eq] at test
    cases j with
    | zero => simp [test.1]
    | succ j =>
      have mem := ih (k+1) test.2 j (by simpa using hj)
      rw [show k+j.succ=k+1+j by omega]
      exact List.mem_cons.mpr (Or.inr mem)

def allBefore : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | n+1,f => f n && allBefore n f

theorem allBefore_true {n : ℕ} {f : ℕ → Bool} (h : allBefore n f = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBefore,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.1
    · exact ih h.2 lt

def dst (r t i : ℕ) : ℕ := ((t >>> (i*4)) % 16) % (r+1)

def permOK (r w u z t : ℕ) : Bool :=
  allBefore (r+1) fun i => allBefore i fun j =>
    (dst r t i != dst r t j) &&
      (extEntry r w u (dst r t i) (dst r t j) ==
        if z.testBit (i*(i-1)/2+j) then 1 else 0)

theorem permOK_sound {r w u z t : ℕ} (ok : permOK r w u z t = true)
    (pd : (extended r w u).PosDef) :
    ∃ p : Fin (r+1) ≃ Fin (r+1),
      ∀ i j, extended r w u (p i) (p j) = (mat (r+1) z i j : ℝ) := by
  let f (i : Fin (r+1)) : Fin (r+1) :=
    ⟨dst r t i.val, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have lower (i j : Fin (r+1)) (h : j.val < i.val) :
      f i ≠ f j ∧ extended r w u (f i) (f j) = (mat (r+1) z i j : ℝ) := by
    have test := allBefore_true (allBefore_true ok i.val i.isLt) j.val h
    rw [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at test
    refine ⟨fun e => test.1 (congrArg Fin.val e),?_⟩
    simp only [extended,Matrix.of_apply,f,test.2,mat,beq_iff_eq,h.ne',
      ↓reduceIte,max_eq_left h.le,min_eq_right h.le]
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact False.elim ((lower j i l).1 e.symm)
    · exact Fin.ext m
    · exact False.elim ((lower i j g).1 e)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j
  change extended r w u (f i) (f j) = _
  rcases lt_trichotomy i.val j.val with l|m|g
  · have sym : extended r w u (f i) (f j) = extended r w u (f j) (f i) := by
      simpa using pd.isHermitian.apply (f j) (f i)
    rw [sym,(lower j i l).2]
    simp [mat,l.ne,l.ne',max_comm,min_comm]
  · have e := Fin.ext m
    subst j
    simp [mat,ext_diag]
  · exact (lower i j g).2

def certificate (r w : ℕ) (d : ℤ) (H : Fin r → Fin r → ℤ)
    (packed size evidence : ℕ) : Bool :=
  allBefore (2^r) fun u =>
    let recd := (evidence >>> (u*42)) % 4398046511104
    if recd == 0 then decide (2*d ≤ fastAdj r H u u)
    else
      let i := (recd-1) % 1024
      decide (i < size) && permOK r w u (wordAt packed i) ((recd-1) / 1024)

theorem certificate_sound {r w : ℕ} {d : ℤ} {H : Fin r → Fin r → ℤ}
    {L : List ℕ} {packed size : ℕ} (inv : Inverse r w d H)
    (tab : entries packed 0 L = true) (sz : L.length = size) (evidence : ℕ)
    (ok : certificate r w d H packed size evidence = true) : ClassStep r w L := by
  intro u hu pd
  have test := allBefore_true ok u hu
  dsimp only at test
  split at test
  · exact False.elim ((admissible inv pd).not_ge (of_decide_eq_true test))
  · rw [Bool.and_eq_true,decide_eq_true_eq] at test
    rw [← sz] at test
    have mem := memberOfEntries packed L 0 tab _ test.1
    rw [zero_add] at mem
    exact ⟨_,mem,permOK_sound test.2 pd⟩

inductive AllSteps (r : ℕ) (T : List ℕ) : List ℕ → Prop where
  | nil : AllSteps r T []
  | cons {x xs} : ClassStep r x T → AllSteps r T xs → AllSteps r T (x::xs)

theorem AllSteps.get {r : ℕ} {L T : List ℕ} (a : AllSteps r T L) :
    ∀ w ∈ L, ClassStep r w T := by
  induction a with
  | nil => simp
  | cons h _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with e|m
    · exact e.symm ▸ h
    · exact ih _ m

end BorsukLow

end

section
-- source LowClassTranslate.lean

/- Every arithmetic check made in the small Init-only modules is
   translated to the exact Schur and permutation checks over matrices. -/
namespace BorsukLow

private theorem eq_tot (r : ℕ) (f : Fin r → ℤ) : Pure.tot r f = tot r f := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Pure.tot,tot,ih]

private theorem eq_all (r : ℕ) (f : Fin r → Bool) : Pure.allF r f = allF r f := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Pure.allF,allF,ih]

private theorem eq_before (n : ℕ) (f : ℕ → Bool) :
    Pure.allBefore n f = allBefore n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Pure.allBefore,allBefore,ih]

theorem pure_sound {r w : ℕ} {d : ℤ} {code packed size evidence : ℕ} {L : List ℕ}
    (tab : entries packed 0 L = true) (sz : L.length = size)
    (test : Pure.check r w d code packed size evidence = true) : ClassStep r w L := by
  unfold Pure.check at test
  dsimp only at test
  rw [Bool.and_eq_true] at test
  obtain ⟨inv,ok⟩ := test
  have inv' : Inverse r w d (Pure.decode r code) := by
    apply inverse_of
    simp only [Pure.invCheck,eq_all,eq_tot] at inv
    exact inv
  refine certificate_sound inv' tab sz evidence ?_
  simp only [Pure.certificate,Pure.permOK,Pure.pairOK_eq,Pure.fastAdj,eq_before,eq_tot] at ok
  exact ok

end BorsukLow

end

section
-- source LowClassIndex.lean

/- Generated by lowclass.py for GearoidDC.
   Arithmetic, exclusions, permutations and table indices checked by Lean. -/
namespace BorsukLow

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem index2_ok : entries index2 0 words2 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem size2 : words2.length = 2 := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem index3_ok : entries index3 0 words3 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem size3 : words3.length = 4 := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem index4_ok : entries index4 0 words4 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem size4 : words4.length = 10 := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem index5_ok : entries index5 0 words5 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem size5 : words5.length = 26 := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem index6_ok : entries index6 0 words6 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem size6 : words6.length = 83 := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem index7_ok : entries index7 0 words7 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem size7 : words7.length = 285 := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem index8_ok : entries index8 0 words8 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem size8 : words8.length = 978 := by decide +kernel
end BorsukLow

end

/- For GearoidDC. The decoder only produces arguments to Pure.check.
   Even a malformed permutation must pass the original all-pairs test. -/
namespace BorsukLow.Thin

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

/-- Lexicographic permutation number to packed images.
    The unused images are kept in increasing order, one nibble each. -/
def perm : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,k,p =>
    let f := fac n
    let m := k / f * 4
    let q := p >>> m
    q % 16 + 16 * perm n (k % f) (p % (1 <<< m) + ((q >>> 4) <<< m))

/-- Each column begins with a bit. Zero rejects it by the Schur test.
    One supplies a 2-bit width selector, 10-bit index and permutation. -/
def columns (r : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,z =>
    if z % 2 == 0 then columns r n (z >>> 1) <<< 42
    else
      let tag := (z >>> 1) % 4
      let w := if tag == 0 then 1 else if tag == 1 then 7 else if tag == 2 then 13 else 16
      let k := (z >>> 13) % (1 <<< w)
      let t := perm (r+1) k 0x76543210
      1 + (z >>> 3) % 1024 + 1024*t + (columns r n (z >>> (13+w)) <<< 42)

/-- Six bits per entry, exploiting symmetry of the scaled inverse. -/
def expand (r z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := n/r
    let j := n%r
    let a := max i j
    let b := min i j
    let e := (z >>> (6*(a*(a+1)/2+b))) % 64
    expand r z n + ((e+488) <<< (10*n))

def key (z : Nat) : Nat := z % 2097152

def test (r p size z : Nat) : Bool :=
  Pure.check r (key z) (Int.ofNat ((z >>> 21) % 32))
    (expand r (z >>> 26) (r*r)) p size
    (columns r (2^r) (z >>> (26+3*r*(r+1))))

end BorsukLow.Thin

namespace BorsukLow.Thin
def d1_0 : List Nat := [0x2400164400000]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t1_0 : d1_0.all (test 1 index2 2) = true := by decide +kernel
def d2_0 : List Nat := [0x110400b002400165864400000,0x1980441804e00969768600001]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t2_0 : d2_0.all (test 2 index3 4) = true := by decide +kernel
def d3_0 : List Nat := [0x1910013040131800b00443002c0090005961865864400000,0xe4900ac0310801300a4021220138025c6166d870c00002,0x208701dc07300c8380ae0298045c5966d96c800006,0x1242010c5010c200ec8010c280ec580ec200cdb5d76d76c800007]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t3_0 : d3_0.all (test 3 index4 10) = true := by decide +kernel
def d4_0 : List Nat := [0x10006c4006de004c1006d2004c6004e4002c0193c0130c0136000b0044c002c0090005961861961865864400000,0x51a003b0c04bc002b0127100ac0412401300e40310c02b0c02300a4021ba0138025c61859b6186d870c00008,0x713006b01a7000ec0613204b81242006c600b602cb10198c80ae0298045c61659a6186d96c800018,0x1f03987039b1029c0e2640a702883101d8c80ee0398065c59659a65969968400038,0x2250020c7020f0016cd020cd01ef4816c200cc081ca05b01e4e80cf8016c880cd180cc2008da61761a61769868600012,0x285581360264e020f481ac200ec048c10418502dac016ec80ec200ade69551c5d571a78a0001a,0x2c70026c0a924063dc09b28083880632404be809b2c083b80632604b8e08381e62812c2010db5d85db6176986c80002a,0x1738014705892039c143044c403984029970136140d68205d81ac2012de59559c65771970a0003a,0x304e02ec202ec380a3080a3080731d05185051850398e026c2026c2018da6175da5d76996840003e,0x3249030d5030c902ee1030ca02ed602ec902ced030cb02ed702ec982ce302eca82cd682cc902adc5d75dc5d771770a0003f]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t4_0 : d4_0.all (test 4 index5 26) = true := by decide +kernel
def d5_0 : List Nat := [0x12c00e816801d7801b0d8005409c00ea400d84e002a300360c000ac8009878001a04b0074f006c2400150c01b05400558004c2d000d0064120015300130780034011f000b002400165861861961861961865864400000,0x780b621e01e8602d881807ac00a625801680b220001e98029896805a028898005a024e000980413c03b3c0330c03b0c0336002b6002300e40313002b3002300a4021124805600971861859b61861b6186d870c00040,0x1e012604883022ff020c3020c4b003d0227c020c08112d00f4079f205381449006de00e603880d2fc0630c0630b480d5e00c603083c406af202b80a601171861659a61861a6186d96c8000c0,0x24013a6013612104a81320a904ab104980910469904583c40bb044f902dc0b2012103a8152075620730b4811403c407af203b80e601971859659961861a659699684001c0,0x3841600d5a00d30de02d40d905803168030c4b0065f40d3f40cb0f302d44b00adf40c3f40bb13f8194900cc0d10c302d40c913882b40c113681940b904580d40b1f40ab02a40a115b0196e80cc17a0350802371861661c61859b61871870c00088,0x12908d823a0484236086811911b03f411112c02d4109f80c313f8214900ec08081f225807680f10e083149818c074895416a6415611f019447e03d0802b91c61242061649d61881c914000c8,0x58430c14d3015b12c03f415912f03f415112c01d414905045500fd07a033455c0fdf80cb15401d42010c3013b12003b413912103b4131c006b0c83ac1e80ad83a7e02ac3a006d080339184926206185216d885881800188,0x602d605a421493211b07a0356119f80d3154025404b0105097820a18b0aae00398320b341620803b91c49241c59651d6dc75c808001c8,0x3023017b12c043417912f0434171c007b42a22a8086e20618ab821ba01861d003ee002981854c58010dc80c316304375030c49007dc20530c485561310e98314c82ec3b20c582e43a20550804b6d76185db6185da6186986c800248,0x68430e16d06644b011d06444bc12585e70022e169856455011dc40d384860d90e802349016c062433e0fd049c10d260834272641f664196830432a0850805391461252061a59d61881a814002c8,0x64346258096c34225e096c30242c264256641c7094c1c200c00930641a683443a00950805b91449251c69a61d6da75a708003c8,0x7046837606e4103161a0d99a0d583d027af8103080fb08073036207a84141a9fa13b3a0fb3a07300f5076be03ac38a0b50806381c5164a059449d65b75b84c00158,0x767c074c1d10393f032610326790ddc3722580a6be048c2048c9022dec3760c3762590a6be848c2848c9822de43570d483d028af810b0810b0807b6986175da6175d9618699684002d8,0x3d20f09b0e989602db0e8897c2da10337801361c0dd83d02ba075823a10126014377f42b624808e9d049bc86cc24607e83a80fd081130808381451a5a069459d5d975974c00358,0xf21eb87a50ecfc0d1840d19e43870e083d02caf812b0812b03e85ac285ac2826c03d029af811b0811b0808b81851451c61659c69a75b748003d8,0x21908b0815b084c4b01ad1c2030fd07f451c1adc013b08444cc1ad082411814514a06b7704ec148145240cb08042101fd15f86b7284ec1f907c42b613d2413316506b7804ec1ac1452e0cb0b084f6204cc23e0cd240bb85855856061462161581885800152]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t5_0 : d5_0.all (test 5 index6 83) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d5_1 : List Nat := [0x23908408d408c4114205022913306f621104605345281bddc15b05205349034c088411e1b57f0fd829c36a48276094835a23a07ea2054c47e0fd240c385b55255d5d45dd69781a74c001d2,0x48209711eb711d896038bfc477fc4362780e2920b1c4722660e2c43208c0b28a5038b102c60a40b29207183f880c482b6440208c0aea2056c14815d240db85555555d65765d65775974c003d2,0x492008a11280fb889423a225c01b3058036a241030b888c1ae112f70d9838436a1f208281da0da823c20a09b041414a105240f375955565d65555d6557597480019a,0x12c8094411422d13c8754074446a075837a1d60b69208d824911a824e0de89382da4c2360d40894352205281ab06b831a2410b75969551d69551c59475c808002da,0x261067c4ba896411423d13c07b4892426823d281c306a838a2412b005119829c3ca482d6068c46a503760d506f435816d241237575965dd69655c61671a748003da,0x27112c0954269c01cb1470957308ac2ac1cdc01931530957608ac39c1cdc41930af08b73084c2b0195c017b15f0957908ac48c1cdc81930b208b73884c2b4195c217b0ee08b76884c3a4195c617b0af88542082c2b217d241738165985a05985a06167588140036a,0x13c89604bb138e00ed8a384bb984761560eee00d18a984bbb04761ce0eee20d1857847a104361580d2920c1824612ae00e981560ea930cd81ce0ea950cd82084c23a19d2417b81659459d5d95dd65775974c003ea,0x5022581328413d82098c2090c039c25d281eb0411d84703da4834609184ba583d60a23b08f07b49868c150e98208ac23a1d52419375959559d59559c69875a708003fa,0x144822850a4850602284ca484c602304ca504c602284ba484b6483b60470994b098c04589749896c9876c08d12e9512d950ed811425524253241cb71861659c61659c59675b748003fe,0xa4700a2c1b028dc02830a80a3730a0c1bc285c027b0e40a3760a0c1c8285c427b0ae0a17409ec1c027dc02731200a3790a0c1d4285c827b0b10a17509ec1c427dc22730ed0a17809ec1d027dc62730b009f7489cc1c2275c026b7575d75dd5d75dd5d775774c003ff]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t5_1 : d5_1.all (test 5 index6 83) = true := by decide +kernel
def d6_0 : List Nat := [0x288003a0ea001d120003a1b000eb48002a0db001d102003a13800ea94002a1c8007418001d3c000564006c9600150f00055c2000d06c000e87e001d09000753b00150de003a0a800e9c2002ac003643800a85a002ab4000686c001d0480074d200153001b1e000541e001543800340191a40057c004cb4000d00445a000d002400165861861865861861961861961865864400000,0x900175f9003d015005d7a800f58016ddb003d0b401561c002d012005d79c00f4c016dd8003d07801561c402d0165d5003df005387400b405188000b404912c0054025808a3c04309000f42400350602182a007a0a801ab001db001985a005a168012804104800f41200353003b3003307800b41e002500e4031f002bf002300a402184480560097186186166d861861b61861b6186d870c00400,0x2ee04e9e04d82d604e8604d98024c60008d6008b87000f42d004e8132300931740234c022e1c403d02445a008d02261d003d02045a205581470006c00f217701d4f01ccf01ac2d603a86039860358600065600635a080d42d003a80e203485d00653006343880d42d003280c25a101a85a202d80a601171861859669861861a61861a6186d96c800c00,0x69c0a5fc0a338482743028c87209d0b482741a40297c028cd2209d028478209d07882741a48257c824cb4205d82445a205d8164013b207d070903a88720750b481d5682045069103a878207507881d50e204505a101e85a203d80e601971861659665861861961861a65969968401c00,0x1808191c01da218076b5d017a08091601da200076b57017a07c91601ba20006ec3800ca16903d4e2e0668ba81da2ea072b91817b0e005a8b481da2d2072b8b817b0e605a8b481ba2d206ac6a40cb8006601e2bd606698075afb817a601c715905a81d2bd605e81c315f05a81b314903281a233101a85a40cd03240c1300bb17502d4c02ccc02ac0b916902d40b102a666006512480d49420350802371861859871861859b61861b61871870c00840,0xc05ad0460aa816940b82aa058502e0a2902e09e82b23015382304b4c052e1c00bd054605c12d05261cc0bd05045a80dd8d48237000ec04e605c11d1809998095c38021a04c41298730434090b5841bb840c604640888c042e1ae0bd07882d4084c37417be416683001960c203d0802b91c61849081861649d61861d61881c91400c40,0x3c078d89c1bd07857ac1bd01d95eb06b7c074e1cc12d07461fc12d07261c00750383e0377e03660dc836287003341a906865cc12d2d203965fc12d16a03965c0075240433c066d89c17d06657ac17d06461c01153c062e0e810d06260ec10d06044b006d3c05efc05cc17905c41e21150788314f210b2d202d610916a02d5b7006d0803391861249881861851e6186216d885881801840,0x3c084c10883c082c10480403e03f60910de83f2643760f10ae90d4f90a996901db0a88b501db2e004e8780f981f107a61c011d10e609aa1fc1355ed87344b007500910be8c85ec0f10668f20bb41720803b91c61249071859651a61861d6dc75c80801c40,0x4808d58ce205302335f788141e022d87004f42315eb8817c08ae1cc13d08a61fc13d004888141221c532203321c397004f50e80f588061c197304f4b480f597f04f45a80f500078089598e11d3c088d89e11d08857ae11d08644b007d001e211d43a0334f211b2d2033611916a0335b7007d0804391849249871861859e6db61e6d879870c03840,0x12024d1812581e0245870051424978121c39828a120c3f828a11c896010a01221cd190e5cb8028a25a06ea1c997305144c00dd97f05144f00dd6dc02144b005500930e68d872e6b014512e03740c39735e0a289881bb3760a289e81bb08804289640aa88658d21cd04886157e21cd321836dd83741e20d55ec87361816e08377c834dbb20dd8345b720550804b6d76186176d86185da61861a6186986c804440,0x1388c09ad7de20d3026387005542695eb8834261873055425987f059624112c0255114864416643a72e00aa89681db104c3a32e60aa89801db0b0c1f2db804ae002d863387b43025366384b4094589e12d214c145c208b44420910f6824432a3218b07884b41e20e54313e4257e41c6836584208d0805391461849481861a59d61861d61881a81404c40,0x3c09ed8ce21509e57de21507889d479135c3982db134c3f82db1249118824442a0910f299109990f188767c85afc840e169840400cc709e8012c0274024433a3219b07884f41e20f51e41d683a5b7009d0805b91461249471869a61a61861d6da75a70805c40,0x1e85960b240582f42bb0572082533d0acfd0aafd0a8cf429b87005f5e8527e85165a40c685a81350812b240730562055215085330f90be8291169426a1448b5431bf425608b03a8f4283050243a05d4169421a16a0435b2a0bd0806381c61459281859449b61861d65b75b84c014c0,0x3550bb4d242ed181758ba05ca605c70e00f685d22d017285c30e60f6a4021ed90387b43550b74d242dd3490b543c415283d054a8740ca86982a5f82a32d20654dd408eb75823a100f60605b6905152a23454b06808e85b263515296f454b06a08e85a23650ca825432a69503e8078828507a0a152ca1150d3050bf050669508a85a8115081130806b71859661871861659b65861b6186d96c8030c0,0xc0c0c605f60c0417c801a505ba1e20ad41e82ad43a067434c15afc155969033a0409d80605e687007d4178a1cc1f50b5444a0950f68021d02fa0b4817d0b5023a0807381c51459271659651b6996db65b69a784034c0,0x1818d8ba062a606260c645a03150c441848b504ba104b600ba457a645770e00d685a22bd8ae61cc1ad0b502ca102c78012601758af4d8aee1c21ad0b4c57a0c5770e70d685aa1650a163c2093116885d228d3228b43a06942d1146c5125a40d285a814508143080836986185d76986175d961861961869968404cc0]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t6_0 : d6_0.all (test 6 index7 285) = true := by decide +kernel
def d6_1 : List Nat := [0x341f433b06720cc61c01fd0ca4321f6313873083631187f88342098c4b00a522f98b84438037a7c15d96903aa37582aa481361ec5f7ec5c687c86f4028aec5aa1d5847055411609d0b445ea2dd8a942e91529914da1d036a1688a5508c0969ba812d0814b0808b81461469681869459b61861d5d975974c054c0,0xb406aa1a883491748cf4c8cec1688cb632946322d41368413582d1182c60317485d22cd322cb05a22c58b04b481dd0b502da102d600f145fa0f517ec38040a016a88342882c9828c45b21748ab4c8aad0e81c505a40d685a8155081530809381861451471861659a61861c69a75b74805cc0,0xc8d4c5d234507a0cf61c02158d445a2345f833b873085408273034a0bb407a0b350e81e53e0b2cb481e500000b5445a005d22b521d037a1688ad45a40de9ba813d0815b0809b81451469671a69661b69765b5d9698684074c0,0xb406ba1ac83c51aa83d46aa0d306abf06a60834b16a09f4209ec01e20c141e830543a08d402d410a8410980034d182fd181969446a1768854e884c010ea20505a410285a81fd081fb080a371859859671859659a61965a6596da6c406dc0,0x6a03751c506da25e0db42580ba9e86e66b41b681e61b694a82ea3130db4b5836d2d60d9427f0ba95242ea4818601b88f786da1861b69ff02ea1a80db426d0ba8b586da2d61b2a06c2ea08b0629e86d653f0ba86d28090ba86c235d062856c1752b705d6e830d07017505e83146ea0c5240ab69861761869861761a6185da61869868601088,0xfa41861ea9d803e5411878a0f85d803ad0c30f161c037d0f65d8039d8f98a744b017d0f441e49d803c53b0077a0f05d8037d0ee4b6436d9148a7455017d2a486d49032c1d8830c38d0ea5d803a59af8df61c028507429af8a143990e4611e17d04584541c483810de44fe28553e8db45ca175431850a27b05d61be17d05e8455d9a0cd240b3a9878f60c8986136245583e461e898a9e01488,0x16b101416b0ff4020083f9016b8f163c105501bd2b006f4016b0fd43f108700e350481ceb005ec456871a3f4473a3320be80240bba9e78f30c71a55351c5544de79e8a088601c88,0x22c830c44d08a290e216861887b0e01469d44425438073a38856ea220ac99851a2580c6889211062b43bd10e626028d10c46641a544c073b1901de89786db29c1468aa031a4280d2e00719200425439473a214a40082b357146897431a210883326b1cec38072a2088812aeb0c6e00c1a26439d8e10ef44d636d9d20a3455418d28d06972838e54239d16b8e555ea36d8d8564218d0e806152a60e5240d385855861581861462161855e61881885802488,0x2508126520048d024882448b8885a12023fd12062b43c511e62602bd90e46641ad8fe45ae3dd8c80f1529c15e8aa03aa4280d6e007585048fd411c466a29508d21871fac38074a16b9054856295c018b04614808df486a0a360b812d0b5c73b1bcc6d20e807360c212d240db85b5584957576145dd61a5db61881a74c02c88,0x4e1480135430c4c550490144d91ef925430e4858700ab44d1132430e4058700eb45ae49587c10964cc2ad12c06744c148090144b98ad0f364818980ab644119907164018980eb63c9f837394e0ab455019d2140714903cc04b11ef91b430e4658700a9425496b23a516b91b45ae41d9330a970064c24618980a95de43bd17286d42d71d2be0dae5382a50e806547da1b5240e3a9848f6128986136246d856461b89891e03488,0x4e9016b9354024c18ad0f55130166c8920b5c7cb1e8a5382cd1540794010e015a88700ed42d7212c99856b80336006641bd008501bd240eba9e48f31271655359c6dc65e79b89c70603c88,0xf7c9da18727684f11ef927430e49d8700b145ae4ed16b93750e01f28b5c93a2d722ac64058b803b7274a4d98ad0f964998980b1645119907751301f2c6407ca94e0b143a01dd21407770040c002d725a96b23ad0b5c85ac01d324b14808eb490a46641d50b5c75b1d4c6e20e807548501d5240fb85555855575961765d6195db61875974c06c88,0x1ef929430e4a505ae4e543807da2d72528b5c8ba1270c5687db250a45905ae3ed8fa4000030078c00cc83ca00e807948501e524103a9248f49271a6d969c6da65e6db71a70607c88,0x29c882314d40a6304628a82948b888ca208c51d14847e814162f23f5208c50d98b0fd7e0e8cdee15295243ea482360a32144428481404b6638d6bf91945c637d2a48a94985ec09f25570e35fa23a51728a1435f050a82705f609e11d2410b89e69341491c54f41e5d54de71a91e88e018c8,0x55102a483540a8a05c447509022a2b8a0a8b0e02829c7e47548a91d44b02954a80a0a12f0e34b2014ab004cc66f15141723985418a594163225058340e359dc4751618a54ac229573b04d49961414a7638d1c0829519a84d4b261c6959c71bf070652404d48521352412375955855975961555d61955a618759748028c8,0x2d885a90b4216642c885890b028c88bf415e457187014550f82a2a87090a258156a52198b1017e0eacd1415ab45840a4827602b4a11252d056109787ea2ac8b888db191172e00f5820b850582f8f1411e29d1f06f668a0a959da1bd2412b89c59359289a59341e65755e65b79c90e034c8]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t6_1 : d6_1.all (test 6 index7 285) = true := by decide +kernel
def d6_2 : List Nat := [0x2e48337cafa012bcc380a3a482151425815aa62c51d7c1d99bdc2b50066f16f40b8216e47d63f52b08bd52261f50122a3f50f838b07da1f52413389a49349a7185d559e6db55c6d7798706038c8,0x17c40bd205e166f96745d90ba22e223ec64462a25810dd12469294b7a07fa25e1e29bdc2bd6f708370054c0658310a124680ca570b81fe897c78a85f0af617c20dc21534b732acb37ca1a67411d59d242dc428b37dc8caf83bb34604aa2414375969855475a61551c61651a61875c80804cc8,0x1804c682fe9d805fd3e5cbba17e5f2e58df65db8700ff65d987c8ff62f233512c07f496244bfc7fa262c3fdf83db1bae1fd2415b0f658b4d7c7fa09c40ff428f6e11e1fd04585752e098d25053b04a0af9b1eee214da5013be453a6508a75d9a15d2414b89469369489a69351e5d74de5da79a88e054c8,0x3048337cb5b2fca5e1464067a2591025317c1f19bdc2cd6f708540338cb0a00b8c7fa261fb0cdf28ea54150e125710aac7c1e182415389a71349071a5d551c5954dc6dc79e88605cc8,0x1864cdf3068611337cbda98259be5a58c817f52f48b8893b19019692e4cb430e029aa54950e127710b0d31629a84bc3d5345058ac016b00337cadbf4b1625e20282922c856325c020b256966f9454671923710aed288b7a080bf079668a0af5a2c20d2416375759859775a61655c61859a61871a74806cc8,0x130c99be5f519be5b598052f88b8894a12d8c380a7a95454384a525397c1f5800011901a2e010980c42cb1f07a668a0b35a2c2152416b89651351671a65759c6995dc69971a70607cc8,0x1945e0c970e02ae8c930f82ae8c823a88c5b2662ae897c8db27e2ae89dc8da12c0894f063b4be1434639482143463112c0b54f850b5d10e942142d7503a55730b549064c900316cd5caba26a236cdbcaba28223684ba22518a462157a11b7e906d61846d0a41b57588949086c04494357483a52250b5d50e9610e2d52e1931a263a52d90e55a323a51710e5522e195241836d85d861771859661b6185db6586d86c802588,0x1a45200685068987c15b41a0467924fc56d17112d406714be1474669482145663912c0b74f851b2d90ed42144c5c43ad5730b749066c19861c0565213e5bd19a8bd432cfd2b196c895a0a46b2158bd49088c02e50b1738a9416c874a1710e747de2a52418b91e5153d48964d059e65b5de71991b78e02d88,0x1ac52006a5f06ab87015d46a987c15d41a8469993315d4b644bd93f15d45c44bd0f267b6cc14566796cf14562e462d1d50b746f41454b643cd6f714545c43cd1d80b749070cf667b8341454199ee0dc5158ba18b47582dd21705152d98f3617c5151718f347642dd261c33c996db3050d9965b3c50d98846b82d51bd050d2d90ef5bdc50d1710ef46e82d5241a379861555879855561c61859e6d879870c05988,0xf06bb0d721350c998b5a5b2262c9f8b5a2e2262879341a68107c29996c87aa10a662e21ea8ec05da10e02bea1f057d016cc80a17190144c4061b3051d3678a3b3148d705ba0b643c50b8878a241ab7986955546985d761a5d759b69a6da70405d88,0x3c1b0e1c05851b061f0585093316144be49593f16144ee495096045a04c8200003a90c5a78e1094ea421284d5cb7af1d1facdbcb7aea51fa9d661ed1e463f55d10e75d563f55d40e75d6a1ed241cb79259b6d681a51469a5d761b6976d768406588,0x36ca404d7a368c380b2a364c3e0b4b360c38060b35ccd532662cac3809ab27e2d28b889bb266182e011984d12d9e29acc92258176837b8a6aba81f2ab985da483c6000a67b16c899a0a493121159e4cc6d98292909f2ae8d705ca7c291ae8875a1710f746e82e5241d391251b55489a4d669e5d95de65779978e06d88,0xf26db87016d66d987c16d44d632662da96c89cb27e2da8b889ca1e4d26d9829ecd22d9e29ecca23e14ecb643ed0853b1710fb40005b226a85c44d512119801ae0bb416c87ca1710f946e82ed241db7985955566985d761a65961b6996d968407d88,0x1ba437080435d810c162e2276c99c6aa043e0b9a914362896060a009084c0014d07f4b27f49a6254868a097d2be90a12c289605fa3e100c107f62420b7165995d889c4d449c59755c69b71b78606dc8,0x7017837dc380baa37cc3e0baa378896061a4998baa25e23ec9f8baa27623eab9861a25812e92de2ea89908fb2f62ea89f08fadb618689684ba0864357711f44bc43d58311f44ec43d57409744b024526ac5d513511f66dc5d514111f610c30d12e097414c86af423e897c87ab0c23e89dc87aaea12e896448a166436e211f44ca43d6ee11f44fa43d6dd09744b62454859914218cd5de43df843358390f4210cd5d22452423b8165986168166185a061859d61875881406648,0xe321c461c05e51c261f05ed9be44b031d04361c998bca93f17b44ec49d5730c744b026d0a361cb78bca97b17b44f849d6db0c744b426d4851b142192c25e226ac1893a108a6ae8136e012584be967484f17544b03153e966c4bc48515cc315c2263010659d13212146db0c571898c10c76aee242fc2218210ed2a2265242438165985167576195dd6195db61875974c06e48]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t6_2 : d6_2.all (test 6 index7 285) = true := by decide +kernel
def d6_3 : List Nat := [0xf271b87017d671987c17d670112662fa897894b27e2fa89d894a12de2fa899094b2f62fa89f094a02194d5dc4a5f845b58312942116c000025813a8012d09d47c22582112d5d02752424b81659451669865961a65961b6996d968407e48,0x1e8e461c840004be15b42a59bc62fb04331fc2b5fc259895117e809052b6823cb3a0dd17ebe998c0a56b0a4b34e58bf4003e918c108c6242538a049351289251349e6db6dc69b71b786036c8,0x7394821b947310e530f830a84385821b8c21b2c08613084f309c852f85ad1b9c5edc432b04345fc2d5897898a0849b4a80cb7009ac067234be96b484f17b720cac14d17f4b5625f26282926d2a432dc226b097c2ba8c631304335fc2b9fc25d8211ed2a23152425b75959855675661559c61a61a61875a70806ec8,0xe82904376fb399c380c1b398c3e4c1a10e262581a68437584369c998c1a25e276c9fcc1a277276ab9869a25813e9f0e4697c2d28dce2f2896067a7c2d1fc26d8ae619e92139805391a414b4b0862f289c467a014b46149b6aff19e822c4ea04218bba54666086737d24182120d22a3352426389459369689669359e6595de5d979978e076c8,0x27414e730f830e8438d810db60430d8097c2da8dce2fa810d27f0b67f09c6084a30009606aa00a4eb5730d54989ec06219d8f84c312a033d2426b89a5134947165d559c69b65c6da79b70607ec8,0xee2076900e3a982456b0761075917219b4118575051f14742e228aa90080a485560ea20b95ac1d245b232e85c45bd2455b082b14742e728ac16080a5c556147c50d29388ca2428b6da65759571a59651b5d655a65a6db78402d58,0x1e243c08035a3be8b646650189ceca2da95f676117219d411857d02da14942e228e890acc0779023ccca3f9d2cc5e5650b88b8a48ac6485e601af947411a5253178ad441587ea17114154803f5242936d95d65d86d959759b61759b6596996c403958,0x7a10f321e4448e467f3c1a1c06850b88b9a48b478060613b48b90d1a08c2d680d1429a890b2c00207532d919f424583277936c4afa84c95b411858d0460bf428f8a2a17114b54803fd242bb6d65d95d871a59859b5d759a6196996c406d58,0x1fcf469e843f9e2ff9dccb646950916cc9e249dc45c869504616d40b6853d0b88a7a0002d91a14245932430300b90d0a08c2ca823060a0b685350b88a6a242c379861555571a59755c5d655c69b71b78607d58,0x1ee45a07b51ec43d48b88e5a48e560b50f2a10f260b88c2a48c260b68f2a28f260b90c2a50c260b50eda10ed70e035285c45ed245ebc031b0b80f2a40f260b98c2a58c260b54eda14ed70e135285c65ed265ebc231b0b6ceda2ced70e335285ca5ed2a5ebc631b0b50eba10eb65b234e85c45d5245d32430b71861859671861659c61659a61875b74806ed8,0xf923e093d8c3f0dca48e66021e6e1c06bd15fe60dc0353051e6e1c46bd1b9e60dc435305b235680163c98b98d9a015f25a577817f498cec0dc92d2bbc8bfa5467616a1d950802ba95f259d245db243137165966986d96565db6565da5d86d9684076d8,0x2d13e6cf929ee45c473d2473b05a87a5087a305c461d2461b05b47a5147a305c861d2861b05a8775087732d91ad42e22fa922f9802e637296371802e330693305931a5805ca60d2a60b2a34b05b235285c45e5245e32431b7186165966986175da6175da6596da6c407ed8,0x3e88d60f8a0823e2c380dda10f870fa376c5d0ddb0e01ae82d91b54002e436a816a1e14db02ca95f0595121a18058da6029e0e0d059515fe5951718d1401067858379655b6e5952da8d1441a0b1a8379635b6e58d243236d75d75d96d75d95db6575da61869868407b58,0x4fa20823e6821f2c48e8601147a52d91b7400a1e8c5c86dd02d43c69b605b52be0b6a48c0600b1bacb0d6c16ccd7a098d4c02e535e811a3550db02d695f05ad245fb2432b7986155557165995dc6565dc65a71a70607f58,0xfe23683f68458fda1781fb48d47e50960cba38fd60fd1f94a5e65d0a38cba54732ee02558ba8fda3623f284cc65d1751f945d47dd40f19770188c29432e95f4cbbb895683632e8558c4a686256e020d8fd20841f94a7465d0afccba55232e8d0895a3f0ab70cba3ec8cdcc4ab0a32ea39095a3af3128cdc83a1651974b0665de04ab436197448e62534412b72906d64465d47312b494a62519c9074e004ad0ad907476241dc040b6d85d85d86d85d85db61761b6176d86c802952,0x2044f3e4069b202d1873aa9e4c80d3c9900a9001d5454933e880946d4eaa20045d87e540f19f7018ae54e75515fccfa41b19f42ac62d34313370108c3fc84ba74d4278e9aca5630a4ce9a7d33f28cdccba7b61595ed662d19b91b50cf3a6b8158c7f432e8fe846d0584acb0593168ce48da3fb11b5ed6425c041391b51b50f7975d751e5d76de5d479b90e02d52]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t6_3 : d6_3.all (test 6 index7 285) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d6_4 : List Nat := [0x20a41084128082110320186501a1331a168091761fb503c68505286852be1ab77134d06c6851a189aa02efcffa12c199480f201467267d0a38cca3b133ee02598082b95740ce492a8311574762495c042b79b5955956d759759a65865b6596996c403d52,0x2104c9e81d08420f61c075d6e81b87020163d075d12c19b483988b1d7483119b1a7640075d14719b475c69dc04bba0661dc80596d1d744cc66d8fb20144e47e540f19b44b063d9841d7452866d2521a77712ed06c66d14718f4d0c4bdc04430681b87a20166a475d13619b63f880513a1f9504866d12c98f670075d14d19b4a3869de84bb41e19b451e63d34612f70910e5dc8051529f95b8c66d13398f50967e59f6503e63dc06336fa19b452a63d61712f77910d06e63d0ab18d4d0e445c043391561561591855856261362461589891e05552,0x2164c9e8251ba08e1c080d085188b1db683919b1a9640076d1471a3475c6a5c04c3a0861dc80d23ec80d287eb261076d14a1a349486a5dc4c341b1a3451c64d34313170112c21261c076523d0765c2673216075d7ec15d47f315d70920c96d1d97799cd3f09a1cceb80c763fb0aebbc9060ab1914d0e485c043b9157154157975da5de5d35de69789a78e05d52,0x10c264f41684250bb0e03bab7415aefd02b1e83ba8960d2b42cc458eeb4208cd8d6b2003ba8a38d2a3ae35ae0271d05261940acb68eea26634ad0233f8a078d2b80ca73083ba8a50d2a4a435aee271a0d8d2a15632a9a189cb808b6000540d8cd8d5a0eb8d5b809b609fa580c961290d5bb89b60ab1934d0c4ddc04539155155157995d95de65765e65779978e07d52,0x21a400110960026f3be85d87fd4139df70198c6f01d95a1057d1a2c57d010ea7fd02983bec208ecaeea2bea0e4efa157332bbc0afa03600e9a6c396f4361ca8a83116f5b12545c047379b55561579855555c65665c659719706035d2,0x21c40222c795088534800f2a28e3668019820341bc076d68416b428e362b458b5a00cc501a10b03b6bf60b5a1479b15fcc5ad019f9d942ec4028edcecb80cd61a1059d1a2c59dc047b79b6d549579b55255c59359c71989c70605dd2,0x8790198209433a08d2003ce8a3cd7a54635e80cbc4068ed8f0b80d0603458b2a000590f0af2c4068cdcd0a7b616541c8ef67bb1d54f662b68d1f3aab420ada7b61615a2c585c048b79555b61579b55561c59665c65671970606dd2,0x110261943e943c8cc105a50e31163d28442da4007a51471b74286919f1e342ec40a8ed8f1b80d263780eead082da8d162dae02518001504633635e82ae6d51d71af7013ac02ec406b01a2c3420b4a0ab1b15a2c5a5c049b6d85d75d76d95d65da61761a6586d968407dd2,0x6c888508622142ec4428bb10ca0444182218c0017620b580db6044158cd8dba0ab1b7475c6dd005da82d6136d81505633736e82ae6dd1d79b740301b2c0cd8d9a0ab1b3475c6cdc04f379b55555579555555c69969c69971a70607fd2,0x1112033043685d721b4d0086d12c1e348343c686e435939886d1571e34a9078d0b103c68602a980012c1e148343c2b0172c02ae3c29520f0aba02e68b103c28cf8b9a37e17347605cdc054b7175d75d771959665c65659c65671970607d9a,0x226411228bc9ed4057f1e555fc6e501b9c7956e71b942c7904a2c18e4ac05e304278f2b09e372859b20945861c9584bc6381904a3770e4ac65e3269909a9a440ee63ad8c05d371965a55471969551c69551c55379e88606eda,0x1142289919821d62f07cd0ae843e8afe3d2836e10fa3738f4a134486d4d220b731dcc602f9805493e2809c13cea71cddb80c1606489e7592e6edc460b1348825cc76b2730e4ac05eb7175d65d871969655c69655c5d571b78607eda,0x8a925f114a088a31982214044459bd910a001443d8ed8faa131887dcc7a32700f4ac061b01643d8ef0faa131c87dce7a32704f4ac261b007727c5c06e3198f264e01e5538c6e5c06137195d65977175965dc69759c65771a70607fda,0x8b987022548b112c1eb63d08952040f5a258396c98112a5701eb44bc72d09c10aa8163968960e1b2d844a9b607ad1321cb427242aa070e5a25a38685148555761cb44c070d41821544e083d40c1c344b06fd9a822550803d689a8e5a13a215504472d12e1c3428c42aabc8e5a262386a0c90aa27141ea068e1a25937e85488556e11cb44d070d42521544e683d4101c344b66fd58d215451683d5781c344c26fd418a0f4920cd0326fdc06f37575d76177575d85dd5d85dd6176d874c0776a,0x11830e044ed1722583dec7a113a27043aa040f7a25839ec98113a28843aab80f7a25e39ea0b90ea27042ea058e7a25838ecb6113a2a043ab6c0f7a26439ea1190ea27242ea070e7a25a38eac590ea28a42eabb0e7a26038ea0c10ba4908681838ee0381908044a8960f6a2040f6a25839a8ae03da8978e6a2058e6b84e2636c0f6a26439a881c39ae33898aec39ae93898920ecd02715c06fb8965964d67975d95de5d95de65779978e07f6a,0x23261c08a5088c347a114a27044292604528a2110a20b910a490c60db044e8960f9a2040f9b88e862b80f9ba0e862485b3401d1701c6c84022744b27cd10227cdc874315c27cdd47431342d9a08e8b84e360319ccc6939989214cd02735c070b6d95d75976d75d65da61961a6586d968407fea]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t6_4 : d6_4.all (test 6 index7 285) = true := by decide +kernel
def d6_5 : List Nat := [0x468c38115a49196248ab02b8114a12441836c114a144418341f2c490e66803e6e039d90804528591060d47cb134399a08f9b84e76381f2c550e66883e6e339d8d27b30d027b5c072b71965655671959559c59559c6d979b70607ffa,0x23646608d5c08d306608adc08ab066c8adcc8ab06608a5c08a306788add88ab06648a5c48a306708a5d08a3066089dc089bc07bb0d0915bc91560cd114b911460ce914ba91460cc513b8513784f761a022978228c199a2771a26f19eec33944ee944de93dd8660895c0893c07ab6986185d76986175da6175da5d76da6c407ffe,0x23844b08dd29423744b08d53fc23744e08d52a023544b08cd56423745108d52ac23544bc8cd41423544ec8cd2a323344b08c56cc23745408d52b823544c88cd42023544f88cd2a623344b48c558823545288cd2b223344c08c541a23344f08c52a423144b08bd83423745708d52c423544d48cd42c23545048cd2a923344b88c559423545348cd2b523344c48c541d23344f48c52a523144b28bd6fc23545648cd2c123344d08c542923345008c52a823144b68bd59123345308c52b423144c28bd41c23144f28bd2a4a2f44b08b57975d75d77975d75de5d75de5d779778e07fff]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t6_5 : d6_5.all (test 6 index7 285) = true := by decide +kernel
def d7_0 : List Nat := [0x16f8003e0120c003e0d20003e20d000fb48003ae100017008ac001f0636001f780003aa5000eae68005c1770007db3000e9e0003a9240017618003a4b000e9ab8005c3c001d21c000bb84002aec4000f0089d001f0627001f762003a9d800ead00005c1734007dab800e9c2003a8ca00175fa003a43800e9950005c2d001df780055680015627000782df000fb48001d34800750e0002ebb8007478001d2fd000b83c003bc2000aa1c002a9d8000f5be003a34800e9680005fc006f2a00152d00054ec4001e00cda0002a2d000a93b0003c0119d800340090005961861861865861861865861861961861961865864400000,0x4ec01760d8007e01c200bb012003f087005d7dc001f85a00baf5e003f5a00156274005e01a400bb003003f078005d7d4801f83c00baf4f003f4380156274805e0d200baf9a003ff005b7a0001f96800ab13b002f0165e62007e2d002ac4f800bc0518a6801780930e000a8036001140fc008a09001153b003d4ec00d40de008a0540114e1003d38400d4c008643801e90e006a16801e85a006ab40016ad0004a06c0045024008a69001e9a4006a300431e000f478003507800f41e003543800b50e0025008234801e8d2006be0077e00665a0016968004a01c80622d00168b4004a01480430f320178025c6186186166d86186186d861861b61861b6186d870c08000,0xa68027424009d028b009d05402749f002758026c16804ad46011a168046c4e800fc144004e824013a4f2013a60136078025694008d0780236274807e9d8027409978049d0a011be011713b003f024676008d022627c007e040cec40ab028896003a0012c07d0780f6a6801d424007509001b40603da8b007505401d415006d4f800eac00e6c00d6a8c01942d0065627101b801e544003a82400ea090036a790075300733006b52800ca0f0032a76080dd3b003a80e2034a850065f00633b1101ba76006501849d8406e9d880b60298045c61861859669861861869861861a61861a6186d96c818000,0x5ac015a3000569950827d802afde209d5a0827400b4c02b45d00ad2fd104f98055f08413a87104e96800568b4015a5a0209f02a72a209d2d08274b4082545a2095276102fc1233b102ec0b200050805a0103f80465103f832a103bbde20755a081d589c408e010e040fe0bf440eee1081d50e20754ec102382d0103bb2a20752d081d4ec4408e09d8407e9d880f60398065c61861659665861861865861861961861a65969968438000,0x78045481e01fef9807eb94e031c3c044c80001fef2007eb912031c111fc403f5d500fd71ac0638213f88076baa01db13a00670510820a774606ba7941053b67035e9440fda5103d5de9818f13a00bf4ec820a76b606bd0a81fb42a07abb97031e275817f3b207ecec81eaed6c0c789ee05fcec81db3b2072c750819c4b003500120105666606b860206cbdc0d707803f59b1818e0f007ac65082fc040597581afe01f6cc9c0c7f00f38ca705f81f2cbac0c703c632fc17e074c624819c0e1b0480d401b2a2103541200d504803353ca06a980699806583c018b4a205e83c017a0f005aa7640d503440c9f00c3a1502f7c02efc02cc0c19d902f40b902c669e00cf08901a90b480dc2008dc6186185987186186166d861861b61861b61871870c10400,0xf00c2a19382de0f018342eb05bc0c0a15782de05e50abc15f0217b82ae0900ba90aec1573017303c02db0c9c1470780596274018e855e0ab82e2f016b85d60a3f80b1c4eb031c169855e0a382c313dc0c705667680ed8ea1047896007a002402ab0bdc12f0c054e15d825e07805341e014589d008f80a8c2af04bde0297e028713ac11f02920a0c4f7047c09cb8d883bc4b20650098812012d024024a3012b1809181e011d8997063a1c417a04a4090bc046e267418e5a105e811989b50638b4417a86c8033c36480fc200ae471861849081861859275861861d61861d61881c91418400,0xba044ad17c1f73022365ee0fb80b4044ad14c1f7088597583ee0432cbac1e7168085627b828e108c533051c20989d003b816808141008301fb17407d45d01ed301f3301eb44e8035c0fc8b403ea2d00f683e20f4a27581ae0f083b3312c147276407bcc87051e7680f5987803be0021800e8b2eb069c1740735a2f832e60396cbdc197301c389d009382d00e6b453065c1c965d60cb838313ac12705a01bd873c08f83730e7c11f06c61c006d02d00d681a9068419905d01951740634c064cc062d0e2125438833416806545a018d06441892d08494b420cd05a211d276405fc2333b405eb9f401bc200ce461861249881861861479861861e6186216d885881830400,0xba04aa3025300b404aa094402d012682490003024317408f47821f53023b07887d50e2175024116808f46921f508e7c87ccb4217521e116885b49d901ff0b4ced01fb30f009f00017408d4604666045713a012f02d011a823108a6275825e227b829e8a660a7b2ed883e1c0075006910d281e086540f10ca90e20d503490cabc864c5a106a816883150608200ee471861249071861659469861861a61861d6dc75c80838400,0x348142b48f891fc0a0d993c48e5a013ec4eb055c28165d71238b404fb13dc15709e629982ae01a409d5e04e63488814138878220503c440a03491228d243fbe4487e43f730fc1573b14083c4830fccc4b055c9d9020f321c1579da0414000026989d009b805a0132b5bb84bc1680995a29c25e130b2eb84bc25987001f401a4435a07821ad03c435a87109aa1c41ba0168425a76280d705a212d276406bc2533b406ab9f401fc2010e46184924987186186166d861861e6db61e6d879870c70400,0x1a4053a078029d03c053a4380a5627402be0d2053af029b168052b13ac15f0a642d014ac4f7057c2918a660af85130e00428034888340f0441a078883661e02bf0e207681a48835e441730fc15f87403b5104cc4b057e2000ed990e0afc5e01dae7d0087870015401a4c41a078620d03cc41b369015f87203b40d2c41af620b9b4e0afc3a81da0620b9b660afc4081db37bc15f8bd03b61e6010f0e102a81b0897409112eb634883cd221b51912db4cc883c7821b566c910783c436ae7d60ef438839512cb490883c6921b56651107f90d9b9f883bcb420e565d9107c362e8120ef1688395d2041df070b9f4815c2012db5d86186176d861861769861861a61861a6186986c908400]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_0 : d7_0.all (test 7 index8 978) = true := by decide +kernel
def d7_1 : List Nat := [0x480b141816181e02bd66c712783c056b13a016f02c17815db327893fc0ace27582de15cb2eb893c2b189ee0b7855314cc17f8a461c0095002444fa0c89ec07889341e221598780b7c3881fa89e4f224bf2213987e0b7c3a01fb124c423312c16f88003f61798425cfa012e25802e806c671178699711780f0152b723851c348f88bcf02a36b770a38150b453851c882e0af896411a06c226d02444ca6911169a4438a322631e088b47821c503c437a8710a2a1c41ea898469222d1a48715e43765a10a296841ea86e45a214516883d5074b3dc823c2014e451861849481861869675861861d61861d61881a81518400,0x2e8166b4cb895cc0b2d9b1c4ae87116281680b35a47c4ae164b327895cb422c502d115ec4f7061e2b98a660c3c53200191418f044aa3c111283c44aa0f111288a046922551a48897c894fc888c44322d10c28b4422b0c0c22200006e470ab806b770ab80870027401a443aa07821cd03c439a8710aaa1c420a06921cd790e596842aa5a1082816883f507cb9f4027c2016e451861249471861a69869861861a61861d6da75a70938400,0xba867a3033b00b4867a0ce406621690cb4194820a8c05a432505a431d05d43151750c345d430505d42fd89d00cb85a43151690c345a430505a42fd89d60cb85a42f51690bb49d9037e9da05342050f001cc019086321818986061660606605f714921970622061218085f3149e19705e227650a785d33b50de8b5428a33103a81690b9417082d902ea16a8c0b4c9d8818f02d216a82d11d8a063c13b2847d3b408eb99a831c2018e07186145928186165126d861861b61861d65b75b84c28c00,0x5af436f2d021b7bc0dae850365f036389d611786d33b01b286c313dc22f483388be41fc45e05a0435f0816435705a04357113a01a716bd0d3cb40869e5a04347655060a5a41829d8a071d6841828b5060a4ec81c73a3e04bdd1f825e480f60001accec06aa1a8c830869c3c0d2cf97460e771a307870c0978692555a30727dd183c38704bc341b7e871469a1c52d1303f8041a316f82df316fa9422dd0788b753b1033e0caa0b54b482d540b5093ad082d516a0b54b41424e9da04942048c201adc61859661871861859669861861b65861b6186d96c860c00,0xf039b781c983990722001c480087418e816820d3d95418a969061a76281cf5a1062a2d418693b2073c0815300003810de40f037344eb08dc1b8a27b846e9da899469a22d00029422e5276206bc01d8a065c13b2065d3b40968201ce071851459271859659465861861b6996db65b69a78468c00,0xa200ed41203b527903b5303b329403ad0780eb49d80ed43b128503adf03ab27603ad0ea400a208e3412238d43841afa79238d3238b2fd41afb84832543a0c953b103ae9d88e363892d041afb2a83252d20c94ec503aeb420c945a832527640eb80001489470e9eaa38700f9d470e774a3870ab1470e4fea38707437151368d944da25805280038482e543a0b953b1034e0caa0b94b482e53b140d3ad082e516a0b949d9034e9da04d4204cc201ee061451461871861859671a69861c69861c6186d96c8e0c00,0xf01e6d28078a0f01e283c0f2e8503c5f03c307933b01e287820ee67682ad082ab000294232d0788cb627403ce0a148cb7c8cae27583ce9d88cb632989ee0f3a76817d0817b12c02540014a319683cc65b13a21e7050ac65bec65713ae1e74ecc65a0c65713de1e74ed42fa142f625904a88e84024468a0c8d0d4a117683c45da9d881df11a0a8522edf22eb3b140efa7622ed8ba49d903be9da05742056c2020da6186185d76986185d765861861961861961869968518c00,0xfe4303f31750fb4607d6303e389d011f83f11690fb41f483e189d611f87b21e88b4c78b13dc24f8f06299c49e105670e005688ea403239332363113a01f723918d8444eb07dc16a0cb49d9042e3a3f05bf0026c02d31d6802eb1ca8bac6ca8a490fb80b4c72a2d31b2a293c3ee0146573b510ac3db05bc66209d04fe6387510470a0911be82446aa9e48dd450a6307528460a0f117ea76207bd3b11ba89f6c60ea148c17c8becec503de9d88bd50f681473a3e051c2058c2022e051861469681861a5166d861861b61861d5d975974d28c00,0x4f2081a6081630403a508fb41e23ed276040d1024200d0a47dbe47d64ec47bb1eca3c99da0af420aec009e48e74c8e6cc8dad4a119e83c467a4ec473b1ccc6d2a148cf7c8cec9d88cd6331276410fa76818508183000384a39543a8e56274048e0caa8e54b4a39589d61238276a24d0a24bc20ab000911ae83234b528461a0f1186a76207fc4692a148c37c8c2cec503fe09d903ce9da05b4205ac2024e061861451471861859669861861a61861c69a75b74938c00,0x3c47fa0f240ba148fd4b483ed89d612bc8133b11fa8b507db13dc257020b0c23b100005a0836f0b4833d3b1411382d419e93b2089c0001c251d680009da89f4000528464a0f118ea762081c142918a8ec503ee9d88c544ec81f73a3e055c205cc2026e051851469671869a59865861861b69765b5d969868568c00]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_1 : d7_1.all (test 7 index8 978) = true := by decide +kernel
def d7_2 : List Nat := [0x83213b020a8822655481a5a520696842068b5081a084039da0b3420b2c010e1076e000caa0e74b4839d3b1414382768255082530002fd51db8002d0a39d16a8e749d9450ea168957e894c010e1471e0bf5071e13b104ee00ec5448e09d9048e9da08f4208ec202adc61859859671861659665861861a61965a6596da6c559c00,0x2d104651962115c43c8457385810dd68822e8cb1088e21e4223a1c018d05a4465306c22b8e2e22aaebc10dc1691174c1b088e38b888a492418f151f115c9db08ae4ed844f3c8510ddd8e086f13a042f151f111c9db088e4ed843f46a431a4a8218fc00cb0118796c4555eb11556c8086e022cf2d888abd62229c22063d68822a9a0a886f3b622aced889ac6004378a49217ad10445452431b3b6222ced887a71e618f1988334169115553c886e228a91010dc4498d1b21782d2222927d863c44138930c788736e3066ad1043516910d49db085e218ced885a2148842998063499a031e2490669d00063c9420cdbec8334902cdc61861661871861859871861859b61861c61871870c20840,0x1524bd62929ea40a7e866627f8f5204ef4333129c5412f58a1a14e5ea409bebd627ec4f4121c5317a9025fc8118bfe1c019505290f5205170a421464f5204ff3d4813dc7a902538a22f52049f1424280c4e810dc4f97a9024389e24ee444791a917fcb8032a4a821efc00d3013a5ea409aebd6252c33311fc27097ac4951365ea4098f36ce48789d016b84d12f588fa132513a046f09829b7f16b8972258c3e7865c66212502548942f52047f126632888ee124424489031a916aaec6911e82618d08f211c4234c3e490dfc90ad12ac2d711cc063e273c32e4a1092bd63835c902efc624606600b18618398c184981a7618630624b18f3c28840,0x276c595276c58d09db16149db15f402c8858900b0215e4276c57515c4a179437c942c9db93f64f925c01f526180fb813b62b68ad204ed8aca2b084ed8aba9db155513a047f113d0497433412fc2580ca81564154632888fe232e892e41cc92fec1419501e4866009030fc92460600081c61239081849039b618624924b28b0c38840,0x13b62ee98c00b8ea17175513a049f4ed8baa89e824fa76c5cd438035a0bb2a4405c73c174e328893e0ba3197449f05c924920d7a76c5c517045b945e8127e38a093e764444f45f4127e390093e4ee444f4b8035a4c301af240db00016c796c5a55eb169627405be0a1716b4f0f44774ed8b5a788023bced8b4b3b62cec7140b7c4b019d03c16aded308ee0b52f6a447716862f405be2ccd82833a0a1791d7c91ccec8885e9db91d64712772217cb960b7db7019df4c06749032e46184926188186185188186185216d862161881881860840,0x1e0c96627189432497ac625006413180985fc18efc18cd89e57589d02538c72318af5caeb13d04a718a52b4c31f078311bc186c3108619006114b83e4ae717a04a7f25133b2222bcae317d04a794449dc88af2e5831f130c081c0f060b2dcc957c30496c84abe3008bf2bd62f2c4e80b9c1e0be6637923f85f1318091fc2f484b01a50294c957d19444af2910957d19744af17862f405cea46a5cfb0506b4142f23e8b484354edc8fa16a10d4db80d289034fc624186600818618518912498327858927624818c1868840,0x1e0d666271a7435897ac69d0d52a45c67f5eb1a3627405de079fa337a274097e7982337a27a097e38cf6f30465f95a6177c38037a0d42f069b78349c65113dc6990d2319744f71a262f405de340d8283ba25c945e812fe38a09ef0e6222a2fa097f1c804f787f11165cb05df2e00defa603ba25807a814a60cde89d525f94880cde89ed25f8cf2a44065f9b47177c39437a19c4c6025eff066bf066395ab25fc4e812dc6691986570c97f13d04b71964651603b0df896036a07972d17a44bf8f1a27bc3cc88a8bea25fc79913de2164459d44177cb8837a48741df12e83d53b72f6a917973e599973125fd0bc96ac08a447f243b974925fcedc96ac0ba44790e5870437edb80daaa0583dc9038e161561861581861851885861855e61861e61881885888840,0x7838581c240e02a4406f701e0df606f906f19e119f406e914a64affe0dc719444ff291095fc6e18cba27f8db317a032f9a26c141e54edcc5a792bdd0bca6b1c504ff4af33b729ac72013fd2e5832f9700857d301e512c03f402dcc959c2d90959c1b46c1a2f50d9263012ffbc1b0d89e56589d026386c15eb959627a098e9db9977d362f512c06f42910979cf06bb5299243835ca910921c8994177c362051c97865a150bc97be4907e48869db92f64819104db8106c364851c903ae16d561849575761851775861a5db61861b61881a74c98840,0x1e44bd63ae878952203bbaf58e9ab6425871e0796e6fd5eb9b96274061e1de4c60263701dc47695eb961627a09bf3b737ec53019be569861f0e00e683b0a910987c7590ea319445171d254884b0e3a0c65d147e6e18bd0187cd2360a0fea76e63598665d1238a0a2f0e622acb0317d04df94645a845d972c187cb8039be980fee0081814880e5e5b992ab80e73cb7362af5cd7b13a03070e6263012fb8e52390b13caab13a04cf0e326301263cedcd8b3b7332cad30c1c4b01c50294c955c711529924f84d7317a03077b8227bd04c3da9db97d52d4f92a9d0bc99be4937e48969db93142d4222cb960c1db701c5e8087b4903cfc60c60660cb18618398c187984a761863061eb18c3ca8840,0x1ec400f5203d0809db9dd400799522131394a64b1fe4eb627498cba293a2f4067f34c93b731ecc42f258ba1795144edca7b290a5cb067f2e01128016e64ade02274062e18c04c1ea179cb589e56d89d026b889e8273a76e66d95a618b896039a014a6494e02c141f503c928fc914c0f4c07d4903efc90c60600c8146123948187a069b61862491eb2080cb8840]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_2 : d7_2.all (test 7 index8 978) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d7_3 : List Nat := [0x1e0f97d2f3d2b13cf3ab7325971f2796e7a55eb9e756c84b2e3e097ae6ed07b93180991e85e7a5a179df589e59589d0277cedcf4b3b73beaf5cb2b13d04ef00f279b52992cbf93b1c65114be79952212cbcec3197452f9ba535093b7322a5d9f25938bd0277f929596908cb2c8c5f413be52916a11940001cb7366a274064e0a179cd4c6f24d74edce6a630126bcedcd9b3b733acad30c9c4b01d500045e80c9d60a1028285e4d516908aa9db93542d422acb960c9db701d5f4c08149040fc60c18660c81861851891e7986278587a761e818918e8840,0x74bcf5ac4f3d69cb73d6af5cf5a1f4796e7055eb9c16274066e9db9f14a179eb685e78544e814fe76e7ad9db9e1513d053f9db9c1676e6ad8e2819b896043a4f82f27ab793c1c65114fe7a94f03197453f9c062f4066f354d82843a08bd029fc71414fc8be829fc72014fd2e583376dc0877d3021d12c045400003180981d42f39e98de49be9db9cf4c6024df4edccfa12c08542910981cf273b529926f939ca910937c99e6c142154edcc0b300cb62a179377c936fc916d3b726ec9b322c9b70215f4c08549042e15556185557596185d97586195db61861b61875974d98840,0x74bcf6ac4f3da81cb7386af5ce1a4edcf9a6301327d0bcf6b42f3ca89db9e3513d054f9db9c3676e6b509f254884c9fe4f66f279313c4c65d153e7094d624edcc9b324813b72a6ca920000000c6f24ef0025811280529927780b050894142f276f9275f923181b70225f4c08949044fc30c60630c81c61e69c81879c69b61862479e81c80db8840,0x21a44333217c2199907e10c2085986664138428cf08d7a042490ccc81710ccc82f210483983ffc69c959c866641ba1998fde99fe403a1cc47d4333207e6858ace2d42629d5b860e4a82237c012b020e4418820a4410881904088404900207f9277324bb95f9afe7864852541183e10c981fc41fa62740fbe07e12f87125e0e6498f41316a81f6489c923f96908ea1cb505ae86860cbc34384bc9046ec91c60e210c2061218891859239f61862481cc24b1c30c40,0x1e11d66f4e46f88e9376b237c06ed646791c2f08db6f4e45ff8469c4e8155c8d96ed645f91a313d05574530979e34e46fe08c96ed645bbc230fc22ee2740fde23048b989e83f79321e5e78700b9445888a94cff1fbe67f8aae5a4266a6858fdf342c55716a1334eadc2e7120998784519bd3912e2284ddac89711326ed644783c224dbd390fe61d402bc3d11fc8916ed643f8d3500af10047f22267865a58d391ab8d6c34a0f0883f087b87003ef888121e61c18fbe21c56cd4b4e25a16e83c9f6e1bdc8fe5a4236a7d986fd23f8b508da704416fb4a2869c9048ec61838e618c20618308a18614327758627618a20c2860c40,0x1e12460921001e1237e12261232488800f090bf090309092404028b14cff20de67f8ade5a426aa685906f342c56f16a1354eadc32700f08fb047c800f08f389d02af8478c4f4157d3c32f292948e1c022740fee227a0fee72ecbfa25a172802d211f40b508fa0904aec91c38e21091c49231071659451f76071f81ca2080870c40,0xf093b049c824c401c86125e1c68125e27846d500a53492f7728497c4e81ffca44492f76b0497c4f41ffced8e6d7523536bc3805ea097303ffa1cc4954ba41ffd0fe24a987005ee12c053406f4e49786ed649782e6d3078495c6259ffe38a4fff0e3049724a6318cfff1c827ff873024bb7731b5e6b62f5261917bbc4b053c09a743ff9251925c9a8c3ff925d925c75e417bd83429a287130e3125c987c92e5a42469877892e4c6e49716a1234b93014ff4c8534904edd65561855975961855575861955a61861a61875974890c40,0x9e104ec89d1139227041372026c44d489a147148e5c1332ddae91709910989260627a104e8a60497ad9a1b9e1c030d5202a2e499fe2bbc39894aa1066858b0e2d426e9c11062ee08c247c015300979012e287b142b84b484b092b31c528d787315544a8a1fc56525267846c58e291b3896045a0250513a080f0436e1ffe1b7c9fe33517e8a1e5e4fd62d212740b5090a7044183b78787dc9050ec81460e50cb1c61438891869649f61862469e920c1ca8c40,0x144200a1906ed650b806ed74c7801422ddae90f141289d040b94c4c4f420bca44892f438062aa425460a67f902e2685905e16a1394eadc317006ed64ff806ed64f7828044fcb7a7a51e38a51ef0e62ae84f889e9e61959498646eea4de23703ca50c0291a959c28811d5a0abe5a4256816a1254e8088d49052ec70c60e31c81861649491879e49b61862079691880cb0c40,0x3c290de1476290451c803c28cde145628c4514801e5427e533713a083f54234ccc4f420fc5b3437785192f284b99fe2cb96909daa1266858b2e2d42768000001bd3d2de87315b4ddae96f43f8ada9e11b3638a475e00010e018e802d212940b5094a704419389054ec81438e50c81851451071a69861f75a79f69e71c908e8c40]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_3 : d7_3.all (test 7 index8 978) = true := by decide +kernel
def d7_4 : List Nat := [0x3c29ac14d20a6101e14b6de9e9c7f0a5314b2ddae9c72944524cf08dbb1c523c701e534629a10e8f26f703ca14dd5a0aff0e627ea85175802bfc3f89fa756e197bab7093c4b016d03da68c034d18882937b81ed0a7123057f87393f40d0a7126057f87f93f5123c32f891e12789642da0f29ebf294b6f4f40fa9e9a525bb5d03e6ee036bb77099fc4b42ed14449d5dcd7e2d213d4eb1e6bf0b509ea704815389056dd65a61855475a61855471861651a61861a61875c80918c40,0x820e5438a8934d829dcf520a774107a95c820f5178b4950a2a0453c8a71820f4d78b4d4ab13d057fa9462984aff1aa23e787008f4a8a4053522643cafe1468887314349a162bf8b50a6a3a4b88ff005cc05a6a2d002d34d6a6d9cafe00b4d1aa8af943427380afe14a670f9e23f19885d434d8a3dcf5228f77a9146bc173a01d4f89a6c4ffe7a913ffc10994dc4b42fd51e21a5a015e50070f9250f2d214153fc9ee845fe6ac117fbd6385dc9058ec41c60e710b1c61c39091859639f61862459c91cb1d28c40,0x2ac4015520ddaea3f2a8454cbcaa0c6ed74ebd4e2a9651c503ef151880a6c40a46546cbca18dd5a0b1e50b216a14f4eadc33f756e12b802a440376da69c06f4f4bfa1cc57504f0cafac223b0ddae8ff794fdf94b1b7a7a0dc376ba0bd494ad9a1bfc4b430d144882d214540b509fa0905aec72060e30881c61649081851239b6186207a0924b0d38c40,0xf0abb37a7aa9c55c9bb5d54e00f2aa36f4f4df969150b13a058faa85bb5d37e2d4542c4f4163c8e281ff80f29bb14dc8051c24cff163cb4854526858b1e2d42a2800000000298ac0795019bd3d02ea804ddae8171bb6cc5e25a18e83ca04c5a4286a8110b50a1a704418f8905cec41c38e71081871c51871659851f75671f59c71880968c40,0x3c2b2cde9eaaf15926ed75578ac1376ba99c1e5556de9e9cf8e2853baaa96ed74e7c72029dd530cf08e0b1c503df03ca86fca72e27410bea8669c989e842fa9315b34383896866a099fe42fa1cc5254d0b217d0fe2929c11066e12c061400000de9e9772d2a6b61cc585376ba5dc5aa9ad87f161414de7e9b1ea896049a0794b9b7a7a09ca5c5bb5d04e376d9bdc4b432d144cbca08dd5a0b0e5a428ea82175802c38b50a3a7044197b823093c905edd5d661859775a61859571861859a61861a61871a74998c40,0x5689bd3d56e0ab24ddaea6f1bb5d48f55cbcaacdbd3d3ce1bb5d3bf544aa699e11c342a416ed7493bca88fca78c53b313d086f5272b66870f292151d20a1a42d42a680000005a5516c398b2a047140fdc4b025500de9e83f0025a19e8a285e5076ead05972d214b40b50a4a704419fb823095c9060ec51060e41481c61a59481871a59b61862071a81c80db8c40,0x16223d2c2c1612278471500f4b0389d043f87a57db9c3203c1e95e6f4aeb95a643f9d9116bc13b912bc2202e78449d120d5800580c4f4a1fcaf9871e40780af1076464af15d32b7e87f27732d7fd405d0ec93a04586b40f4ae372de3ef8570c34a1f7c2b66e1a2dd00b4a7dd3b2323b82d43ee93b911dce1d2437b928b749062e071851649881859449871861859d65b61d6d885870c51840,0x5988012c6c97f00165202c84005a444a816a20549e11294000b192298128e003b232af816a97d543b2aa802274110e1ce00fee00009dc88fe09064f092031218881c49439071459249f6e181b75c9e490459840,0x2e042d05bec4f4253cb798a604a796e2003cc12d1e56f929f0ff362cb1b253e2ee6c543804ca016d313a088f05a0b6554f440f96c2a44881f2d661c034502569911f0e62d282d440eb27d131c2206d940098ec06c347c01c30029102d1e6d7d29f10a362cdeba53e3046c543944ca2d442d05a68b4944e817bcb412ce58170d8e2d5332b06a1b1c2998d80ec4cf804b604da3a23e1e65a505c281d64fc2639140db281131e1e5c68f9438605a2add55b2c08a5a72d21674705b26393b912ddc18498f3c225aa939871c906cdb6176186177186165986d86185da61861b6586d86c889840,0x18120c0152205f785fcc53025dc17e2017d25f092c6c9779e11cf40bd91488564e5e8c4e8225c2f2553d105e5e0a912209eb618700d342b21f8afb95a644b816a20b49dc89ce110473c226eb01b0d3f0072c29102ebc02ee627a12ae4413a7bec1a37517625d497422e6513a05f717222d54aa93b91c7c14d87e9b1bae0131805c4abe221fc02e81ba0a8c140b455ca16910fa5a42d682772263a7844bde818c14906ef0910612190b1460e21491869e59f61862481ac1e91c99840]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_4 : d7_4.all (test 7 index8 978) = true := by decide +kernel
def d7_5 : List Nat := [0x16831d553c189e638a910313c31a42d0632c4f4259cc618a604b398b218a22d06268b4188a624988289d030392b7c96789e8397cb1b259e2980e5e02d061eaa78acbcc395221597986313a089f05a2bd554f441bd7a2a448837ada61c035d05a2b2d1a62c16b29f8b032d22274b485b505a883564fa26b84419b280135d80d86be483a600522060f8b4185b13d095f30a629812be89d01c38c21187574a2d2ae9513a05ff3064c1195be4af93b91c9e58d92bf3c2392cad30e1f009ac00168ae3553d0fdf5c4a9121fbe1e5d11e5b71aa81a62b95f15c62d2169416a1fb49dc899e10fd73c2266abeb8d5c9070f0610318610b1860e398a1c6185286187277589d8a28c9840,0x1902063c80000587313a08a705a2bdd1489107e005a445280220ee7844ed00044f425bc0044e8183c95be4b793b91cdd3c2396800000009dc89ae09072f091031219081449439471c69e69f6e171b75a9de704d9840,0x658a910325c5a0cad89e84c3995314c0987065085a0c9d19321922644cadf261c9dc8e8f2c6c9879e11d140005a2be57380413d7c2e70c8278d325a3e36869a05a2b0d561289d02e38eb00827277228fbac3209e78451dc880d37007ec00169af961cc104e0d7c70e6c8278d345a3e37069a05a6b0d03585a2744b8e4498209c9dcca3f126c8279e1947722434dc21fb02c1189d045782d15cab9c0207eb91738640fd6736e21a28168abb5574969115a5a42de8eb0081f277227bbac3207e7844f5bec0d149076de61861555879861555871861859b61861e6d879870d31840,0x5a0cc51982065c80b24656f93ae4ee474f96364ebcf08e9a0002d15f6abe90016911ca05a885d27722938442dcf08a4b9101b680044f4263d14c098f0044e8185c13b9961d3c32c2b0890c0b066274116e1ce0105e7386417d6836e21a6802d2171413b913fd3c227e89078de61a6155546986175d86985d759961861b69a6da70539840,0x3366298132e0cd11992f6c9b44e8187d64ca27a4c3f2c6c9979e11d5425813a81620c4e822fc001f16172b4c8bf3b222eb819400a2e24203003db10e27a517e0000ab0b95bf45f93b9975cf130517022c40a0168d74b0e307ef05a2ba573803f7d7330e3c807ad26dc435502d157a912307ef789224f8eb007ef64fa24fc48f201e784505bec0d54907ae051851a59881869459871861859d5d961d65875870d51840,0x33a40ce1044e8189c95be4df93c23ae8058920000b488dd004431800113d290700002d531a80089d046382d15d68e70c817000327d129d3c22868907cf032031e4888147946a071469649f55b81b5d46dc90559840,0x168345553c59ce688a910b39c3425488597e2d0682c4f4267cd018a604cf80b459ca2d166ad9c3668965cd9432b7c99f27723b3cb1b267e7847650168b1f553c566f63ca910acdec5189d046782d15fab9c020febf1738641f80b4566a2d158ad663588cad3233cec88bbe3ac020fc9dc8a5eeb0c83f9e114b40005a0cfd54f548b99f2a44a91733c6274071e000b5522a4ee661f0a9139e19876569871e4c4e605842af888b705a2bb5738041bd762e70c837ad46dc435d00b488b53b222e38eb00837277228bbac320de784515bec0d74907ef061830c31891861249881861852479e6278589d881971840,0x168347627a134e68cc530269c0113a062f256f934f0ff37ecb1b269e2ee6fd43804fa058b202b71000000002cf100f308b473e2a19bcf30866f0043c8979c9b5f4f7be2a959e6f5d3def30a5673ce788bc0879f2f39690b9a3e2d959d93e897ef316567650025fbce888bc9082de49661b6d681a61451a6985d761961861b6976d768589840,0x69c8a442cef0d3152216639a5313d09b73486298139f68cc4e80e7d6809674d9b289d031fd983654cadf26de27a0eef2c6c9cf9e11e16569873e25814285902b18627411be15fcb9c3217eb798700db4095a646f81d6190beca0053f60361b7e011180002cf90d3588a22740c6e0abe313b91dbc14df6c027b0a9e2b1f2c2957c445f82d15deb9c0211c88274a7db886ca0b4563a2d1582aaf92d222f4b485d505a884564fa26fa784535bec0d949084f031061e490b1c60e51c91859a59f61862469691a91d99840,0x5a2d3589e84efda6314c09df168480b2c656f93be4ee478f96364efcf08f1a016348168b015ce010df600b9c321beb810002d443693b9153c221ae78454d00000044e8191c13b91ddd3c23bab00a0c02be2233c05b886da0169119a5a42ee8277229fa78453dbec0db49086de6166155566986175d869865961961861b6996d9685b9840]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_5 : d7_5.all (test 7 index8 978) = true := by decide +kernel
def d7_6 : List Nat := [0xb45a7a4530279c5a22089d032784b1b279e78479500b1c627411de1604800b488ed00000000027723bf8000738042780002d4426b27d13bd3c22a289088f031031e49081c79469c71c59a69f55b71b5d66da705d9840,0x2d06b28d6100b41aba356402d06aa8d5100b5152a08a93005a0d4d1a92089e84ffa29813fea46ac5f01a62c75f16362d218140b50ada0856b00016835146a08061d5d68b4abad01583634d4b28d34e5bf52c7f4e56b3563af000556d4a394a7528e2db8df401690bca05a8555042a98908ae0818514510b1c50e38871859651c69a71f7607e0a08c9c40,0x35c40d6900000b52627411fe227a140e52244ff800b4860d04f08ada000a536d4f0005a5502895bf47faa7a983fea7efa7656d0000002be2957c0b50aba0908ce071451649881859449471a61a59b65b61b6da7da704d1c40,0xd81035e40b4aaa502d4552822a6c016a880001690c7a09e11634003db54c00005aa63d50ecb1a0089d0487889e94879489141e002d295d40b50aea0908ee071c51649081c59449071659449b65b71b6dc7e090559c40,0xb41b3a366402d06ca8d9100b45afa34c672daf3f19c60232ee56fd47e4ee479f963751fcf08f3a0168b5b56b48227a142e8a6050b80698b357c5998b4864504ee45974f08b2a0002d06c68d890000b5523a4ee66270a91b9e19896569c76e000a9ea90f2912a43d48d59ef0e01c6802d2185413b915dd3c22ba89090e061851451891c61249071859651c69a61f75c7dc80971c40,0xdb91b62036a46d085b225b03f19d72b4eaa702330c08aab9e11eb6569c81e05ae36acc4e8247c114c0a1f523468fc38073a021cc62501804a60000b62469ad551a6b1342d2a6f40abeb16aa6d45aa775150287ee0aadad4f2d4189d048b854f54c7910529a78700e540d3165af8b231690c3a05a8585042bd89092e051461a598b2060e40c81851649b61862071e81e90d99c40,0xb45b7ab6c42d9902d22af40115673c23da805ac313a092704530289c005a43268000000002d551a93b91e9c0002a7a285c001690c4a05a8595042c589094e051451a59881c69459471a59859b5d961b65a6da705d9c40,0x1a43775e1bb62d037546ec85a0dd51ba200d319eaf8cf3439cd9a08cf343fcd9a8bb9b3400b40dcd02d06e68dc91b830e01d2803b222ff827722ffa7845fd60361d39213581acb3d408967aa1e46cd11679a2146cd4608d9a0aaf2cf71a6ad554aa59eff56a6c0886cf2d299d548c59ee156a6c0b86cf16a99d58350d9e14ce6003b272ff827772ffa78e5fd87971d39713580884e5ff3b222f7860ee5ff27722f7f31cbfb3c22f6a91b89bc9096db6176186178185145186d86185dc69a61c6987186c88b840,0x1e1be6a538d8f0df152246c7801f1b17f19f6046c58467d800786f5abe223fc37a553d11fe5b9200b488fd3b2230782d447e93b9183d3c230280786f1abe2a5bc378553d52de0069ac257d5d996952da5a539a82aecc5aa96d16a9cd414d9600009e38e1401d9117dc13b917dce638e149098e4914492314b1438e21471a69c61f76069f81aa1c7089b840,0xf0e03529c6cbf86fdc4e828dce0152246cb9bf313d0a3700f8d93f8d0395a651bc39cf4a11b2611a072b7ca3787f9e953c23e280005ba200000000034d62abeafcc5a53be82afcc2d53be8005a16f2abe2241c168b79553d120e21c03ad00b489053b2231b82d448293b918dd3c2316b01b0ebc909ee431479e614b1c38e51c71659861f75a59f6967187099b840]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_6 : d7_6.all (test 7 index8 978) = true := by decide +kernel
def d7_7 : List Nat := [0x2d0706aab6367ce09529c6cf80b45c0b13d0a47b806298148e034c6ce8d31a2bf1b37f1a2602342e56f948e4ee47cf9636523cf08f9a0002d16faaa7a249edf15224493dbb20005a8925277232784491cf08c9a000001a6b1f5f58f63b223df816a9e9414f4600008700ed401d91191c13b918fd3c231eb01b0edc90a0e461461249481851451871869a61c69a61f75a7da709bb840,0xd21c4af0e231681c3b13a0a4f38842d070ec4f4293ce198a605279c230e01de812b4ca4f8731b7495be527c3f8dbb2c6ca4f8bb1b7580d877f0e01568130eca4f8761b74988e527c410dbb320ca4f8be1b75cf9877f0e215681a62dd5f16e6c07c6df8731a34116e6c0ac6df87f1a358338dbf176346b01c0abe1c0295026d1949f0f236e936bca4f8851b766f5949f18236ec3cb0efe1c82ad034d5babeadcd8110dbf0e734682adcd8170dbf0ff346b06a1b7e2ee68d603a157c38452a06a6b75020d6eae7e86df8769a342d6e6e8186df8829a35d210dbf17d346b9f50abe1c6295046e1aab9addc698b5d52a35bbfc5adb01f9a3cb48685522b5bb845adb02b9a3c5a868560cf34784341b01c8a5c90a2e059661861681661861681861859d61861d6187588158c440,0x3905e1c76f0e3389d052f9c7238c627a14be714c530299ee198700f341f1a372b4ca5f02346e56f94be9636533c5d8e0ac06c3cf8700af4008268ecc3b297c14d1b988e52fa64194cf17c382b9f30f3e1c42bd046e98a544d1ff8b7b4398d3aa454d1f08b7b43f8d3ac19c707086ab603815f896053a015f1538e153d538e4413293e1c03c5034d62e85a54e2c398dca0b5538b0fe3728c06c3c712c8ad40d4d8ba16ad38b0ec37282db4e2c410dca39f30f1c4b62b5046e5aab9b17c698b6d7c5b1b01f1b9cb48695045b1b02b1b9c5a869504345aa048adc90a4e05966185167576186577586195db61861b61875974d9c440,0xb42e4502d171ec4f429bee398a60537dc4200256f94df0fe386cb1b29be2ec70d000988e537c410e1b320ca6f8be1c34046ed8008b8360563878b50d6ac19c70f086b30000004398dda021c02c5010ec376808710b140603e3779690d4a05a869d0434db01c0b1c90a6e059661451669861965869865961961861b6996d9685bc440,0x5a4e5d1cb201693954728800000aad8d4705a4e4d57c44bf854f44bb85538625b1ca82378c698d451a630b42d225f408bbb16a25d45a873d1502472e0294eb51ce49583d4bf8148952ee2e74e294b472a16ab794fad43fac2b30ea5f416aaef40a9730a73b56db1cb800000d3571af8b8b1690e2a05aa6bd0435d890a8eca0c60e40cb0c61038c91879e79b61862071e81e90cacc40,0x3c39cd4a71b4fe1cd639c54891b4e7348e618a605638471583e368fe348c08da308d23022b0c21f4c03cb94d5f113ae5ca2a9e89d71d1d94ce25a1ee83e2fecb489d58731d34117f62d44eac3f8e9a0870354081ef896057a07b729abe2a75c06e5354f54eb9104ca6712e0f741f57f65a54eac39ce9a0abfb16aa7561fe74d05381aa050f7c4b22bd00af889870a9e8987025b1e281a630d5f17865a44c29690e8a08bc316a26145a87450436daa048f1c90aadd65661855675661855671861a61a61861a61875a7099cc40,0xb49d1a3a24740c4e82a7ce7952246d78b4dcdb13d0aafb9a6298555e11c670e02028237ec2569953e08dab08d2b95be557c3f8f5b2c6eaaf8bb9eb580d880f0e01668556c6af802d472aaa7a273c747652fc3807da0d31aba34c63288731d7416a27345a8785180d87df805860529d6af8015ca6a44a9cf87ae52fc5647da1f5ab7f58c68af9d7402a72c29e0d82bc7de33116281e5c96af88997021eb94af8c7c608deb0d357aaf8bd32d22654b48755045e585aa6e504371a9388f9c90acec41460e714b1461c39491869a59f61862459a91a91dacc40,0x74c8e91529c6dbf97458b9e5738c5302b3c238ec08e033e36cc0234cc08acb0155b1ace7972d82a7a277c7476537811be634c6b28d318eaf8c0b0118062d44ee8b50f1a0870b002be2a8fc0438081a0fac832d2a8f61cc79d0053d5b01b103f08b2c02be2267c009687da0698c3d0b4899d2d21d940b50e9a2a040fbc90aeec71060e31081461649481871e69b61862079c91e80dbcc40,0x3cba6d4a71b7e5a4746c4e82adee9952246df8b51d1b13d0ab702390c1f1b77f1a772b4cab78731ed4236ec234ee56f956f0fe3da8005a472eabe2279c16a397553d13ce00698c6d0b489e52d21e5416a27945a879500000000053e1800004b43fd07c5ed8b4875d045ed85a875d04375aa040ffc90b0ec41438e71481871c51871a69861f75669f59a718709ecc40,0xb4ae9d02d474e823a4e29815ae02382c0008ad30015f1148e000169148a5a43e68021ecc000a9eaa4700005aaa4516a9f35f4f660000002d29e740b50f3a090b2e071451649481459449471a69c69b65b69b6da7dc705ddc40]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_7 : d7_7.all (test 7 index8 978) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d7_8 : List Nat := [0x50a9dda0ee900a153b94ee1142a76e876c8a1da5149250ca153b54a153b36854ec502854ebd9e22e34142a75aa854ead1d912b9c13ba1fdd3c23f6ae54157c90b8c3b4407648ec11d720472e340eb107bec7f70ea92a4357397d68abe08b3f6d0ec5ca050a9d4a7bee8871d422775443b2ce87d172a1f400f7d8fbe09dd0fbe72d023fc34391fc90b4e472049639292059248ea1450c31f65d6df6dd9e19d0514c0,0x3cc41e520001cf0b0492e600f210f190f119e22f145c898502858ebd02e5320bd3c2412ae54161f00c2c003c24174b981e021df21de227725cba7849ed2494b02872ebd0436b20bd3c7412c36c161f28c2c0b5dd5a0ec895de1729903e5cb635f890badb69961759571a6165946d85d655961861a65a6db784994c0,0x3d647a880016927a289dc977e003d24151fbc7c4eea98fbc66788bcd172263405aeedd004ee88474f0905ac03130003d042e75de8151f3cfc3ce40b5ddea548e9574f093ea492a7806e6013b4bb7c0b4ba0b45ca8452a9518b82ea11d912bdc436b159d3c23feae54159c90bcdb6576165d86d96165d66d861759961861b6596996c4b14c0,0xc4cf9d1f420f991f2209392c1899eea0b64f6d00492f61f121f027bc989de4b1494b2704ee8a0fbc86298d64e2e44ca813f13b7c1d912bfc2e53205c5ca82bb9218d801ee20f6918bd2fa1ec21a8bcf443c8251c2d779e8b5ddfa4ee4b9f309ca51deda51af806f600276b76fa1ab102ea1fabf61ab8aee62f18e82858ea51dcfa03c4356201d3c2406c28b943c90bee471449669291c59258e91a59249f6576df65d7db9d0c94c0,0x40047fc83fc41fd28dad6a387f08fd9113a0b1f113d0baf306027fc1fa21f927e0def31494b2f5e9273f9487a788bd573ff48b8cc871a0a163b147644b0704f0906a24323003ee47d88047b0b41f523ebcecb493cf45aef0527725d39e2651ee492b7807060009dd518f43f75ec38fa25c5ca8bd016bbad4438ca1fc2e531fbd3c2402ae54155c90c0e451049a59e92069258ea1c51431f5d955f65d7db9d0d14c0,0x40240005b27ba80017e4df02005c899d016bbb9542c766809e120f572a0b2e000011ed45016bbeb4013b92edd3c24fe924b180013baa43d3c55928001729906e090c2e481c49440c81c51448e71659449c69c79b6dd7e19c4d94c0,0x2022000b5dfca0000bf46f890277450ba788bdd013f13b9d42c76a809dd109e00000b9dbca005aef65027725d7a784a052496b00002e548280013c240aae5415bc90c4e471449051871859459671a69859c71a61f6d96d96c4f14c0,0x2052408480c89394c00b5df2a0b5deaa89e85f7a784a1d249cb12c0e7417f481794cf117fa2e44ea8000e0b885f6019d8000016bbed4020f0b27725f384934602f692f4139fca63d104297717226b466439502d7762aeb91d912c3c2e53209d3c242aae5415fc90cadb5976195d871a6166166d85d759961861a6196996c5994c0,0xb5a06a40c402d7816b029016bc0545af00d16bbfd416bbe7416bbd745aef3527726038493b6602260137f8df325eb25e633c46028b913ba02d7776aee9013ba21bd3c24368000005aefbd05aef7589d059b827725f7849367807360bee6f718a4a59b82788bed17226d466439d02d7766aec91d912c5c13ba217d3c242e890cce461861249281c61459281859449b61862071e81e90db94c0,0x303101272d80b5e00a16c9f3a04f0944a493c605ff37d0813c460680a163bb40000000004ee4bf70000e7f0a1705c89bd016bbb5402e5320fd3c2432ae54163c90cee441449c51881c71469671a59859c59a61b5d96d96c5d94c0]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_8 : d7_8.all (test 7 index8 978) = true := by decide +kernel
def d7_9 : List Nat := [0xf105ba144157c414c82ccec20aa8288019627da96c9f6b13a0c1f5a49f6a2e27dac4f4307c03c412cf9b1f8e7738fc720925578fc727ec7e39041b8630d46b8c35032c4ec52d93b15cd4116eb493b145c4ec5735645ba78489d2489b2435b0659df6a5b77dac4eab07d6977da8b9df6b13dac1f0081ca85af05faf033b2260ba76af050af03277260b8243a30659dd8a5b7762b9a8a2dd6977628b9dd8ae6ae8b74f1d13a5d1365c6b60cb13ab4b64ead40c4457ad24ead1713ab4b45115e9e122349222c90d0dc61861859671859661871861659b65861b61871a7089b0c0,0x13b083ea0f204ec20ea838813b0836a0d205a49f7a2e27de8007cd8fd73b9c7eb85578fcf27ec7e7b049b8630f46b8c3d032c4ed52d93b54b493b345c4ecd2d14467a7848a5248a3027610654184090626a7c83d353c0cb13eb4b64fad3b226138277260f983011fec18c8ff0002e1ab2d1aeacb4b45471e01031116e09e122549224c90d2e881850c41081851051471861659c71a6a479e7dd7c8bb0c0,0x1683425cb41a11e42445a0d08789d06aba112840a27a1abe90626abc83d357c1683c1dcb41e0ae2274189e0b89fda4ee4c671831923f807660183889fb1fdee6ac91fc146418989e35c63296b10edc0039ab237c60c646f800005aff06713f43edd42d7ee8ec8988e21ea12ce60c0483890eac3cc18cf9b1fbe735048380b85f6b70c622c443a59cb45075e01dce3b7dcd4117eb493b745a288d7306022fc9234c90d8e841071471491c49659a91669259f6595df5d97d97d1ab0c0,0x13b084ea13250a612be61264ec611b844920c4d67907a6b385aff07f2d0783f996280296ca00a5a49fea2e27fa93b931bcc18092760c64938005578fff27ec7ffb059b8631d46b8c75002d24eed1713bb49e123b4923ac000000ec898ae0003e6c7f39dce3f9c0b8631346b8c4d2d141db832c4ee52d93b95cd4119e0b4511ce9e123749236c90dae841871441081851871c71861659c61659c69a7dd7c9bb0c0,0x10a9000b44a0ce0000428404fdad4f4f11bda35c6a680013b92c7d3c247e8018be0ca0005570faf50b5ecbf5f5610e6096f1831d2de0005a5d1fa2e758e80013c247a890dcdc71859459691c49051071659651c71a71f6dd6db7c4b34c0,0x85c90b1000b44a0ee009dc990e1251d80044f435dd14cad8f1ae35740000000009fa1f7ea16bf946b0f75004945600d660ca0278ecfd87ae54b80043d425fd3c248a890e4dc51469869a92049451081459449c69a71b65b6db7c5ab4c0,0x860830b1002d1283f82d2501517140341252180185489e237d46b8d650002784925000000583583b2263f80494660113a0d6f04f1db1a35c6aa801d912cdc13c248e890e6dc61861659681c51459271659651b6996dc69c6db7c5bb4c0,0xf10dba144357c434c86ccec21aa86890c99e139949398c0a164077e406c9da40742406c9e12b1492b0c0a19407410501d277501d1501b2788ac528ac302858f2df8f2b89d064ba768f2d08f2b89e864ba784a6524a6312c0f34143880e822203a4f0203a420364f1958a59586050b5e5bf5e5713a2c974ed5e5a15e5713d2c974f0d4ca4d4c62591e682866f2d041bcb6274d92e9ddbcb45bcae27ad92e9e2a994aa98c4b63cd012086a163c57e3c4cec8991e9da3c5423c4c9dc991e9e129349292c90eedc61861859671861859671861659a61861a61875b7499ccc0,0x43c4874a1c261a314c8da724e6b0001204713d0cc71831d55e2582068002a04713d4cc71d1dd55e25a206809053004ee4caf00002d01b9e33494050b5fda01830539ef700a77c23eb050cdfda01d1c539ef704a77c63eb04fd0fc73e3c8cec8993e9da3c750f509873060a71c9294c90f0dc5966166986d96195976d86565d961861a5d86d9685accc0,0x87c84ec61db874b0d99e139d4939cc009da40b4240ac9e12b3492b2c009dd40b4540ac9e22b34a2b2c02416c13b479a8479993b932dd3c25369253580013c66d2966d18044e832fc13c355693555e12018089d265f8278aaad2aaabc64030120960ec8994e09dc992e9e129749296c90f2dc6186165966986185d76986175d961861a6596da6c5bccc0]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_9 : d7_9.all (test 7 index8 978) = true := by decide +kernel
def d7_10 : List Nat := [0x880da421ca2da872c4f436bc2438e2989b5f1a68daf89d020b809083004ee4d2f000b6a10a02788d2d0013b47aa9cfe136e60c04dbb00fcc0b4842140166958000af5387304db8c18e9b7a088fd40005b6f5587374dbb9ffa6dc9f0c7ee09f8defea16bdf7e3decec8999e21cc135e87374d7b9ffa6bc90f4db5d76175d96d76176576d86575d961861a618698685b54c0,0x88c8b5a22a444488498808b6a1da090eb1273d8090b30908b005c502d277269b800b6a16a2da84680520573c469a89da42b44fc4fff50b1ffbf1f464ed1eba73f84ef983013be4951600b6d0bd89d06bf8059b579082602c1cc44e8339c13b9b31c61205805b70754525339c13c5662866640d04fc4fcf50b1f9bf1f067644cd70e7f09d73060275c929cc90f6e461861249281461469681869459b61862069c81c80dbd4c0,0x8908d4621af710b16c21eb13a0d87c4242da87ac4f4b61c243ce298db0e49d070e020e8121765a25087113a0cef113d2cef1831953e016d42f72c9085452533bc114c6cef73fe54f80f8f933b2266f80e7fca87243fb002d842f6d2d085456233bd15bacef879654f8000af93277366f90f2ca870458ff40005b6f959e2b376203d50e35d1fea7690a513f1bd3d42d7a6a1e4132e9da3d34e7f09973060265c929ec90f8e451449a69691469269691a69259f5d765f5d97d97d1cd4c0,0x3ec42d8888453136dc93a2c02424c0060c655b819648468000a163fd7e3e6c060c04f3800227a5b2e00009dcda0e00009e2b3b5cff954e04fc4fd700e7f099f092a0c90fae441c49c41481471479a71669459c59c69b5577db6c5dd4c0,0x3121623244f436fd14c4dbf01689425c013b934fc0196484a809e234f404fc500750b200a00000059bf60001831d46e0001cffd46e03e3e2c1cfe137e60c04dfb9ffa8bc90fce451449451c71869869671a69859c69a59b6576d76c5f54c0,0x9d844b5129285b115fb1132769115091130487dcf09d2a49d264ed218a1218650b606bf60664ed206a120664f095aa495a60659216a5b485a813c46da946d98142c806fc8059d91343c13c255a9255980169685a8b9a16a50f9b6a08e6da8013b58068580593b9b43d43b55a822d56a0004f15b0a55b065483600ec8d97e09dc997e9e12a7492a6c9100e061851851481861451471861659c61a69c69a7dd7c9ddcc0,0x312909da44745c5115049d3601213600b8a06a00113a0d9f00a36ec0241ec1d91345c000013c67028009dac0543060a91c9aaec0009e2b654007646ce703060a8fc92a8c9102e061451469671861659671a69661b69765c61a6d96c5edcc0,0x226205b58968171c4b44a256002d94314ec89c1e00000b9218a4ee8e0f0007648d9f04ee4d9f00002d0c39e3383400773cd9f04f0db3a00027ef6cfa87ad9d001d92b5fc13b9b5fd3c26be89104dc61859661671859859671859659b65969b65a6da705eedc0,0x16b45d505fa2ae2d622da492caef064d1557c468a384b3caef12c16b411713ea88aba4022da7098aef0a115379708a39caa2bbca545ad05ad16d24e6577a2d270fcaef4586dd05bd097515de2a82d69cb62bbcac05adbb016f70112c008ac87bd14d061a29a8702b7416b455504ba28e1386abbc4da5ad0b5a29a2d68a28b5a27a8c82b750194b5f80b3608a89f2c451ceb0d5de53f2d6914944c15ba8a0a272866e5af1991674275a5778ad8b5a75e4aef2b716b71a05bdea44b4a715ba812e5af0e816750d3cb5e4282ce9f66913f010ee161855861581861461881861462161856061881885849088,0x11c10b598d288dc89332bf4046c4f96235e023534128aa823424664e1f961f8b4dba0b8a94e2bf4396c5879580bab7602e2e022980119123120c345f50e057282da98bf883e943f84f2317f27918a7907ee87fc05a3011812aa157b917944c15ca9e4c514ac655ee3322d68841843f87044aef7d8c24f9085a87f0e816944282e6becc927f0110e161b5584957186166187576145dd61a5dc61881a74c59088]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_10 : d7_10.all (test 7 index8 978) = true := by decide +kernel
def d7_11 : List Nat := [0x27911d51f218e2823a216b31c500023939e18daa40636a7098b175a7e38a4f2636b3c98ba9c6f2c5c6645dd05af1c5636270fcb17c5c6dd05dd0396c58b90a0bbb7602eee023180030018cb88702c1416d4c65c124b2c1c54cf19727918cb93c8c57d26658292cf2c1f016cc0044c160a9e4c5543322ea824e658398a8dba0baa94e2c14975160e1d02da88505d5bb017570116e161555855571861661875961765d6195dc61875974cd9088,0x920800866691b82199a45e48e50ccd21f24628666913a4dddede0122986668ff886669038910c33347bc4333485cfacf1df48662d59d7e8e611a71d431dbe0ac08bd669830be0251809088904a402100cc7dc968ddbe11f9137f2ebf11f147a49f022fe41fba2ff0178c23c223b361d752825d975b97c9e2fe19921f4399d3a9c506d01a20ed50fe86872f3c343929f0120e779d55538f91a69250e7d75d255f5da55f69d91e9d059488,0x93c9201275019cb24ce89d08ef824e249a408b568ef89f0230e03e5a933a291e3bef1ed2673f9c92fc807c77e2b4ea53c7b497c9bf6ea73c7b495c52a442a2eae3be76978c3c88bc77e320ea541978c3d8395ea4e2a753b800af5158110ac04ab0664e933a3ff63be4985993a4bf262d1df9a6ba959cb24bece592573959753bc3c221c243ae3be1a2c61528091df9cb3a95af3a30f67957a9cb8ba9de32110f8f957abca912bc12593e5a92bbae0ba9ca73d10e2ae092b9234d10e928a4925f0288719921d41d829d4e53fc88721ba57b955292bc92048871fdf12bcbe6510e42843a958b92bf0122e76d83cf61b9d86cf60f8186146276d83e761b8189d861488,0x94c8116ad217000cc9d2970948801dfee3bf342d217002b0231400113a11e74a2400cc9d287094081f5c957c098908f381031b2570cc910a000158b957f0124e76dd3cf39b6d95d55976d555465f75e55f7978166c471488,0x25f21993a5ee12f1664e96fa27423de974b3274b3e34e5dfe1d452bd0e43d2af22d5a3deea29569260c5fe58e5dfe25295cf8960bea4b844b65993a5af31211ef89d075792d14c483abd2c94b0433245688ca692bcd0b47be2d59d5e4d8f17fb072b95342ceaf10c32b9c428456b3e817df0132c4804af437a74abc8c478f7a40255a49e117f9bdb77f894dd73e25d2faa5724ac4cc9d2af33274a9c954b00445fd2a1b55c535835d73eaeb2fa9294ad3f017ac4659c95e6a3a3df188eeaf26df8bfd86d5ca9a8e757886315ce28d22b59f48bef94996953d92bb24961f78bfa8a2ab9f5fb14da0c2b74b96cae710262b7dc180bee953266b34c17bf012ce76136184d8c1880c6089d86136285183286209d8c2891488,0x1319000262200120322513091964819108019f40c6e00113a11f7013010e4472af279b1f5001351d287004300155c64a200860e2abb012ee79138524c69148125086d569979f51531c6a06dec0499488,0x2702009bca4026db13a11ff01371026d316ad1ff4d84012032954d65312120713514c483b1f309cb4433245ab2914653497e685a40e1342cec710c32c1c42845ab3e8183f0134c04804cf409a4bc4bca1e34e5e7e134126724cc426536ab8becb1cbcfd8f95d2e02f98132113e83adc10dbceaf43001fbc1571495c5182eb747308c7d0615ca0860e3f7b34c17ff0130e78536cc4d29d574c54e7d771769f5174a87207da910b1488,0x12013cd27c213d909e8a4b41eee4f249e084ee4276293d87bb827522742cc9f37f480c8b62741d9ecd653120ee765b2e800b3719923344653499f2298b56767a398471c9a167738eb0cb3721423359a60c8f809d6004e6513a120f10e058e89c8866539b38cc9f20f4e249f0232e9332c7494a588f80c0600086de8f786648bd192c8b072bf410262c1c42845eb34c18df0136e77935554cf91669258e7d96576df5d955f65d7db9d0d9488,0xcc9f3af004fc400019d4913a0ed713120ed765c203e5c933a2d59dae26859dae00001201cf6700cc9d3ef09f4a4459ece6030580001992314000428462b34c183f0138e76d33cf4db6d75d55d76db6d95df75b55f6d76d76c4f1488,0x285248050540a10b327cefd20140589d090fa832900f79394112812050062d5a43e9fc93e0467e445de4e252964f833b14c48489ccd84e9acebfcc462e52ad740059394a912a1342d22739f4c6bc750c75f8861961eeb0cb272b022559f40c3f80a2600e7669b6091380e6c6888675f83989c5d255b0f60b2729622542739a44e87998d791178ebf122b2c3e24d964e56244abdc0187f0944d9f49203285ce25993e66e9018f6c569d5acca4e81eb8f654219922359409aeda30f8f4c641d5ad76f157a0c2bb4eb1ab8f33531c5c428446b013ce76d878f60c9d878f60c818614624498327624818c1929488]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_11 : d7_11.all (test 7 index8 978) = true := by decide +kernel
def d7_12 : List Nat := [0xa1c8143101993e47fa0080019b48019188015811bacfa06270006f4f90b801123f22700c257303327ccfd203205032a90cc912a201523be003013ee76dd78f38c6d96955946da55451c51449f7a082090539488,0x51a4900a2a9993a8ce6f4fa1b9461664f9e3a40686b13a122f5165201cf8728a25124cc9f4373327d03da18c5ab48bf40927c08dbc88b3e1c4a50cd733f1240653b9e0b327cdde624245f15a766b3713a6b3b3d17295e8a548a56532c9a6685a45f190766a39846de830b153a863b3c4098b17158114ac052b003327ce5cde9f1ff5105993e60f201cf7f8702cb400cc9f1ff0b8e35b222cf7f9332cb6ec6ccdc061b0ce45993e68e9018fec569d8acd04e9acec7cc072b174005978cc913a18fcc641d8ad70b1afa0c2c34ea18ec710262c3dd61965e42844eb34c187f0146e75584926159d879260f8186146246184a461e8189d969488,0x664f9e78068a21993e82e3411488b3e9c0679200064e28c83bb43a863bbc15811da0001201cf8f0000c06230115a76a874d676bb2b90cc914a000334c189f0148e755d4923956d76986976d65945dc69c61c71a81a6c579488,0xa3c81bd3e87e3327cf5d20343d89d091ba8e2cc9f31f900e7cb8d164cc9f43f3327d07da1cc5ab48df419488b3e5c4a50cdf12c18f433d14c4848dc198ce5d219923942685a46e00428472b3e818ff0150c0000d1043329cc5c0598993e046fc603158480ca34cc9f34f44e83b7d9a4a6241dbe882b77f86648d5651267a492fa2d59dbe8e611bfa0c2bf5342cedf10262bfc42846ab34c18bf014ce74936db4d291a6926947d75d769f5d749f5da7da91199488,0x664f9f3848073e7c68c203421488b3e7c067b204c483bbd9788009a16777833e8193c000003329cedc03018ec04569dca006648dd1930a320ee50042846eb014ee76d378f4cc6d76955d46d66d971c51649f6e06dc905b9488,0x2274248fa3c834690cc9f42f1993e48fa14800cc9f387989092399c08cbe4193ce482000000000060325800019923b4000428476b34c193f0152e75534924d56d96986576da69965c69a61c69a6d96c5f9488,0xa54814a10000149952442274251e04b0b1d01b23261e0180ad600522400520422d5e67e9059028ae75d6bdb4a41c0005bd98fb821dea3ce1ed8928e030158db6165d865791c71241071a59459b59555c71c7dd7c4c9c88,0x53240a6094b909e650f449999da027934ad00006c8c98f80602c58014b100000b233107ec9bf01a40844e84a5cdeb5317096164a2239a42e20fa12fe03015edb6195d859791c7124106d959455b59655c71c81e7c559c88,0x5364014d1698200943304b3cce701a5080046534a7c583966a030164c0027934b50009e6cdb4499d89a0279348d0279e4a5cdeb5307096165a03646c89c030160db5575986999dd79238f6da59455c59451c71c81e7c569c88,0x1501cf453f521d4fd04f429fbf9aa76a1c0b9501d4fb3a8a9da492eb970499972a4b3eb9712c1c7427954fdcf153b50ee5caa7954f544e84a9e7954ed9e55395323972e25859e824d8b9526955cb8998e3a8b5695384ed14d4d965cbab9967a80bc71f12c199414f924029da4944b9704d5d72a4b54b97b0d1c7453c6329e54ea74afe62e5d4e1b07acf48daf953d8fe29ac294b97514438fef1d67b60f332826c4b95269b5cb89a0e3a8c47953850714d4e8c5cbc21d67a80c071f12e99948ea5953d91629ac384b97514638f90b6acfec226652c3629bbe78a68489da30c1c7d5d6665de499970194db6176185d86d85d86176d861761b6185da6186d86c892488]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_12 : d7_12.all (test 7 index8 978) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d7_13 : List Nat := [0x15310a949fefaa4e06d52346dfbc3c0ff4d5273fd3547c46d8cc5d27b0f0f12d0af9c0a90a3ab5e1e3fd3543e4b7a62f13a12af54667994ed4c8e5f3896168a4753cc5d2e6ef0f134baf9d27cd3178b56957a65c46fc9b2cbe75732d150178ede258336815114395dea21fb1f5444f3bdc25d4aa8a84c653ccbd26b77aa531d3bec1eb95445e47de714e55f63f8bea04912af0246b47b079b1444b23ea898f77b84d09554a6e4cbc97c117f25de2e5c97786c74a6e3eb3a832afb22c5f4af14aac360ad1ec226c525f745fc122864bbe363c09199bf0196f07907984069165985909166167a461641f61891ec1c9a488,0x15992402b1a5644fa3aade900abe8cb7d56744e84c1db55ae2922a1e8702ed55892b03194f38f55e4ab8916ad3078daf9c7c3e232a9332ed425839a8f962ace89de983aad314ad50f43b976aab0aab325bd30789d095bc9ab543e7994f54c8e5db89616aa8b5c983c752ce3e25519549b176a1331cd64f9a60f3cc95aa65c465c2456d365976eae65aaa02f1cdf019cc15512402a8b13a0f0703c4bccbe4b41e0f0e05d28aa49f2eccdd5418b56783aa7360f60a8166670f88c6c9ec3c1e4ccba5de3b05682e72503c514cbe61c9e0f0ee5d2840964cbde25e54e991cba7cab4b1dccce25518d99f0783c9b174a42dac17a0c9c944cb88c7848a5a6cb2e9d2a6b4dd189c970198f061060c4189d84d8613a187146276184e8718a189e8b2488,0x15a10000046d8cedc000d58513a12bf132397ee23a9e76e04f3257a26cb2fdc80bc77f00008702eb44653cfbc3e93abb812665d684b072d010ee5d680024d8bad0998e5a03019af079078c4066d665559371671a79b5564df72171e9c4ba488,0xadc92015b50002b6256a40003e59a93a1dcbed6ad26a433cca7ea6472fbc4752507c9362fb49a5195e2663ba826cb2fbc80bc777000196fea2e8702ef44654cd9c854ea8fd8457ca46d8cd9c9332ef7792be512c1cf40044bbc7bc435fa53c05844dfa89c48f782454d0d9494fde49bf7019ede6d65585956d75985d669961865b6196596186996c4da488,0x57a4900aee95e13e8fad7a402b9b13a0f1706f5ab8a48a8fc9683c5e1c0bc55764ae8c6534ffd5c98b5678bab8360e64691b5d3ff87c46764f61e2f2665e2ef1991a2583a286b5314ad51f987278bc3b978ad5c513a12cf9356a8fc5ca9da991cbc78702d948ea49ffc4aa33b33e0f179362f1485b191e2663a2a2d5a59e997119f87c45b5365978f2665b2a02f1d1c4b06950075ab8a5ca8fcda13c5e1e8bc503ab9a274659f26b951f8ba53b5325178f0e15b291e393ff8a146767301e2f2725e2921e323c4d874545abcb3d334233f0f98b6a6ce2f1e4ceb6540643a38964d2a7357344efcb3e63faa3f1a5a76b9fb2f1e1deb653e91abbea7325bf2cf89d0963a699d3bf4e14c8f5b389616ba8b5d967ba19467e25716d75745e3c9b56cacf8c7471339a564f9e59f3cc962a65cc5bc2458d365d6ceae65aea02f9a5f01a0f0498498612c18498612b1860e6306184a7618b18c3d4a488,0x16110b049f47d6dc06f5b38a48a9382c03194d40757e62d59e5fae4d83992a8b5698fc6d7501d27b0f2f9332ff778cc9512c1d3435b18a56a938d5e49356a9394a7d88b5c98fc752501d33e0f2f9362ff485b192e2663a6c9f34c7e7992ed136597ff2665bea02f1d3c4b069d015f189d078f889d0987925a0f1f12caf344473487c891078bc1f4261c893690fc3e234a41fb261c4b26e5113bd30f261c9e3e2675e6b54192de987c4e84b5da74a02faf3c4b0b652253a43f12a8d2907f89871339b953cc966a65c469c245acae65baa02f9b9f01a2f04a049821291659871691660e5a461c59f618b1c91d5a488,0x5884901b028005866329a81fb00b5d1b0732948daea07c3e236a6f1994a2583b280358144e84b7c08ea4a07c4aa36a10b6329c4cc76545ab4b7d32e236e2e28ba880bc767c06a300032dfd43d0e05ea80f6d93ffb07327412665eaef1993b84ea603e59a87a1dcbd56a924f3c96bea13a78a6472f5c4b0b6d049b17aa42d8c9fde7534f325aa17145b536597aeae65b69f639d5f01a4e05985946167585d961771861661d6585dd61971874d6a488,0x2c520004653505cd76446d7505c9333034006b12011d4941724d8c0d13cc97a89b2cc0f000021c0bdd00002583ae808772f7444e84b9c4c8e5ef800998eba0202f1d7f01a6f04a048c2126d665b71971651259b6dc65f81b91c6c57a488,0x480d8b4b189f47d6fd20360d89d079b996feb4e37addb2dfd4be4b41e6f0e0602ec52d886329a84fb04c5ab3cdf5e1b0732d48daea13a4f61e6f266602ef1996a2583c68f966b4e6b727cb352f987279bc3b980bad0eb2289d097bea53a80a647301c4b0b8523a9284e99f079bc9b180a42d8cb71331e3516ad2f71365980eae65c2a02f1e3c4b06b5000007cbb3bf02d6aec1ccad02ceee1f11c5378ccad12c1e1401aa893cf25bed3e42585be8ee77712a8e2842d8caf1331e153cc96ea65c471c245ccae65bea02f1e1f01aaf049049841291a59869691a6166a461a59f61891a91dda488,0x2406c2a032dfd4dc1194d42fd845af488daea178007cb35371acca27425ffa98823a9285e04f325fa00000000012c1e54000000998f2a0202f1e5f01acf049048c4126da65b69971a71a69b6da65f71b71a6c5fa488]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_13 : d7_13.all (test 7 index8 978) = true := by decide +kernel
def d7_14 : List Nat := [0x5964b28800016491641001f2e47fc584522a048fd8de4a45403e58b1f80b1c801cb3a43e4f3669a24cec2d00044e84c9d070532f096171a000301aee491c4124109dd3d238f6d559455f71e75c71c81e7c46ac88,0xb5485a84f962d2e1699169103e5ca5b8b448094b39e6d114499d9fa04474a478b408b3ca41291b13a13474f32a1a12c2ed4d904f97241e1c0e12de9e64c142482c2464cae767ab82325bf01b2c19e5b1e813cdb1ebc4ccd9c16713e5d99facd32a52fb70b543b07b0740b33b4b57bedd2a6c45de3b07682e72d01661b0b3cf410d7b2afde73cf72ae6c07560783d0652ba0245ecd18a57701b0e47965924169db4d53137d76545df65c5df719a1c7d0b2c88,0x2d8216b90002d620257cc00111d290e21eef456d02904a42c4e84d3d3cca8aa64bbd1c4b0bbd36493e5c90b8eac0f1f70384c78124261c11931e00240ed0a13cf6a2e0f97690e903b26a23ac85d2707a2c3c93c7ded8931e1690716af34f482c8549b32f47573aef5eda131e006cc275c79439cc21dee730f4f783e5c8ef8730f497a271250e123b61230686ca4f7b988a4bf01b4e479249861291849849281a6146a061a69b61881a80ccac88,0x5b642da20007cb94bf5b248b5680f84afd8252ee79947524f6203f266692800da245042a4a1b289f2e48fc7560797b81c275d3cc98e8491d926668eb823275c000768b1411a92803b299f2ec8fc8910797c1f4275d3cd98e8591d926768ec1fb275c111d292e2c2ef1d6cd2904a4ac4e84d5d3cca8eef3de3a2585e283e5c90f870384e3812436123363823271f01b6e479e49831291e49831281460e52062069b618b2080d5ac88,0x2e0216f93e58b7785bc45ba40f97298eb70c65350df6c904b01d83997a1298716af3d78daea1b9267642ef1997a2583ce84474a539b588482529627426be04b0bdd36597536917870384cf8eb0d22f091c31c11933f80dd60cf2da5409e6da5682356d002d94e2d5dfdef6d9407049ecbfbe4cec65613ad80905b26d859e9ad9c4375a543f79cf4d12c2f5407560793b780a65d3cc98682468cae762eb787a65f01b8e44965927169dd55b3957d76525df65a5df59991a7d16ac88,0x2e22170909e5dbb45042b6a1b748cf5b304a65c5abd0fe36ba87e93d8813c99d98a4b3ccc700369148252b627426de6eb4a93ef39eaa2585f6800eb0d2370e08c9b7000033cb4ad9e5da56329e6de57a3d55feb2a4f60f5f6a22f246e2049136e04474a4f81353d153cbb1ea221a3fe812e787a04792ee6c72ea6d1ff1c13de1ee0709774f3644a124461235681244d3b823269f01bce449279861291e4984988146146a061a51b61881a80d9ac88,0x6796dda04f36dda0dbc409e6d174499da0a12c1e9401b4ca27426ee04b0bf50000000000b68b05abd8000482da140789998b81d4da40e1c0e12ce3ac3481c3823259f01bee431071271c9e14de4937d571455b59a65c59671a6c5b2c88,0x17193e59b8781b84d042b7a1b7cb6d18b5681784b05824f6205f26669a806d736167aeb6a113cca96ef39eba25860280eac0f3770384ef80e08c9df12c1c34000000b5b3b0733153cd9ea8573b4b778ccc512c1eb40044e84dfd3cca9284b0bfd07cb922f0e0709cf0248ac246ccae668eb823273f01c0db6175d85d76d95d859769861761a6196196186d9685dac88,0x3e59b8b81b88837016db209613279947d000db04daa513a13874f32a6a03e5c9238012486000000004999a7a12c1ed4000096181a01c0e13ce03823279f01c2e46145125146d95d85976d969865b69a65c69a71a6c5fac88,0x33c573d4805cf413cab9ecf2ae6a89d09cb82e725cc6329e72e08b569cbc6d7ce5c013cab96e792cea89d07d7a795725279e4d1e7996759e655364b41f5e258612822d59f5ecf7b3ef27993450b8a32b27b0faf573309580e660b94920b6758ca77d781e25e7df1b5efaf0b909f2ecd1c2d9ce54a5f5e16a9760f6128166876ab8cacb57bebdbc7612d05ce6a000a0accd43355d281a66676e95d280856ba5bb0ae9701c6e785354c4d59d54cc5537d971765f7195e871c7d97d0b3488]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_14 : d7_14.all (test 7 index8 978) = true := by decide +kernel
def d7_15 : List Nat := [0x5d24000ba08000044e83efd3ccb9689e655564b41f7e045ab3eff4ceec127b0fbf0002274273e00f97672e2c1ccfd4f3673a16726378ccfd000012c30b4000ae6616b01cee79133d24cf9144125106db6996df71b75c69c6db7c4db488,0x2ef27cb176f4805d7511d29aebb892096e52ed2bb0a4129ab13a13a705d64f9729aeba8c653513c25b8c12c36094d38b569d384a258b8a39a01ba0e792d3a904b2ec4e83f3db9893cf26ff3ccb4ec524559e4b41f9f0e061e804b2dc5ab3f3d9ef281f41866aa79937d0b8a36b27b0fcf93330f7460cd5c0763007743cf2da7520b65d89d17e781dccc9e7b37f9e6da762926acf25a2fcf870b0f402d96e2d5df9ef6d940fa0d33553cd9be85c71b593d97e7c99d87ba3266ae13b1833c967d44e83f1db9093cf26af3ccb3ecf32abb25a0fc712c30d4116acfc7506593a9e64d542e28cec9ec3f1d5ccc35d18b27701d0e76d848f6129d848f61281861462479862761e8189196b488,0x2f02000dd66329a8ae08b569f384a298001b9c8008b567ffb3de505c127b0fff93331d400113a13af00160f67281bc7672e13cd8089d07eb8279956592d07eb896187a000301d2e76dd48f3926d95955966d655459c71c69f79c81c7057b488,0x1791111d29bebc4e796dea904b7a93cbbb2a79ed37e274278f3cdb7a90e063e8f9729bfbb0c653cf1c25bcc249763f84a6dc5ab4f1e36be78e4f811d749998fa4b3ec7fc07bb004f32e6a4f3c9bba79958509618aa009e64dd42b998aac077b000002dcccf9766ee05ac1d83d8aa059b98de3b15682e77d06796c8a904b22c4e83f7c279b64578979c7c6d7bf7c4b0c450096438b567efb3dece3ec1ec4502e28dec9ec3f7d5ccc45de3b11701dae73d36d54db9db4d56d37d76575df6575df6597d77d1b3488,0x5e64089d09e781bb48116ad3cf0946304b3cd1700279973d13ccac6c968401c00127b1007000002329e7ee2c1ec7d014173d28089d07f38012c3134116acfe767bf9db80ae6626b01dce75537924cf6d95986596d66996dc59651c69c6db7c5bb488,0x7cb379f480de14bd092096fd89d0807ef33bc4a27427be8a48ad3c968403dbc0b7718ca6a3384b7dc5ab403c2588ec1cd0d45ab4f7e36ba8ce93d8807b78cd0d12c1f343749cf25a9513a0ff709e65a9679959592d07fb89618da08b567fbb3de509c127b0ff757331b580f26000005ba19f2ecf1c5839a0a059e18b8a3aa6f19a0b80f8600dca49e7935f4f32ada12c3194067bca0fd0619ba9e64d742e28e295ccc65d18337701e0e749355b4d591a5926967d95d765f6595df5d97d97d1db488,0x2412e0a6f2201bbcc65351bc25c0c0128d6006792d5a04f3c9c3cf32d5b3ccace8033de50bc9e64e14000000160e68a81bc668ae03e5800012c31d4000ae663ab01e2e76d348f4d26d75955d66da6d969c71a69f6dc6da705fb488,0xbd484f32f3a0012f0645abc0dc258ac127b3037002274202e09e656964b4202e000180f6600000f97679e09e6cf742cf2c573b4f40009e7b3af025864280b0733b40de333b701eadb6175d85d791c5124146d75955db69b65c71a7db6c5dbc88,0x6792f5a904bd699e4b8ea412e3a9e65eb67997a5279971d9e658d4097ab04bd1825c6c12c6600004f32e9a4f3c9f3a7995bd0961a6a04ba59f2e4f9c095bbb0734d53cc9f2849f18ae669aef19a6a004f36e9a4f3d9f3a79b5bd0965a6a05ba59f2ecf9c0b5bbb07b4d53cd9f2859f18ae769aef1da6a0009e793a7025869283e5c9d38b0734953cc9d2849d1848e595ccd25de3349701f4e479249849291249849281c61a72061c69b61881c80ddec88,0x5ee4016f82f6e0104daf6ee1017b7001714c940583abdb9d882f6e04249479d4128f280887e64e420d8f3e7d664a25e75a8462475b8c07f306f4ebdb85ec41e40a64e02deb1e5739479448129939589c79ecf2eb517cf3adced007f7009efe64e164323ce3106993c365d6b8ff75ab8701fdc05cbe75b95539fdc22ad1fdc5cc07f7bb09fd701f8df6d74d35db7db5d34d77db5d34df6d74df6d77db7c8618c8]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_15 : d7_15.all (test 7 index8 978) = true := by decide +kernel
def d7_16 : List Nat := [0xbf4805f857d90016f5f3404b57521c5c534d005bd7d52fa208600b27c2ff485d6f5ac9eb7a921725297a780756f94b8382c3b7c705e487e040982f920270de90e5e69617c1087999478df1966743d8bcfcc196f3f7b81503e047980eb9f29701ccb9dbee65090f19aa0542c7a479d019d1e758f592fd061d4a16f7128e860e4a3b01fedf6d76935d47db6934d47da5d351c59651f6dc7dc808a98c8,0xc14860841e622ffe22922c7e0c0c88d38a4b843e267a04b08fd1811301260041933a52e5bd48ff92943f1f12cac06c8c9ab8979d8a03020cc017f91378363f05fc45db31843d8ccfc5c53352cdcbc1deda51fe001cbfe52e5bd98ffadea47bde74d65e04faf32724124a1dedbdd8fdd71616f39d5e3ce8a0df0206df5104da79b820714414a2050c41f5924dc71a91e7c8c98c8,0xc38861a430c218590614436455f7c4b575ffc309f3efc18493082e0246fa25bd6b2fd04a45a4a50fcf089d0bdb9209253ed91937f12f3b342de73b5cdf08b376041d8018391410b1e83062234e293e25aba91e2e29a2984f9f6e4a52d4f00027c294ba825225d1fbdf712c8c086f98ff8979d7a16f39d8e37c3245f0208df71959649581c6144147da5924dc61859c71a91e7c8d98c8,0x1bd3f0ae00c4080003849702205c97d504a50fd70583cbdb812f3b542de73b9c0001879006c8abe386f4fbfb85c533d309f3ebd811f60005bd4903803646ca5c037c3243f020adf6535146996d96165977dc69455c69659c61871a6c4e98c8,0x628437a7627c3132189106f4fc43b11236455f3e34e294e37a7e07e5aba94e2e29ae984f9fce4a50d6f1c408e0640b92f9a094a1fce0e6a17b71b2326be25e772870587738c084b0037a7e0dc5042c8a0008408903966e5fbec09030e0c4027c2947adeb591e82520dc7fbf7712c6c0904928f7b6f903d061dba16f39dbe6f8458fb7c3241f0210df5595966557db6964d77da5934dc61659c69a7db7c9698c8,0x62e437a762dc3162de9f85f18a9a085954389111a714af12d5d4af87c4db4c27cfef25286bb896123a1c2c805bd6b2bd04a47a4a50fef00eadd36f00e0bc91fc0863000037a7e1fc4424521c445f58fc2e29b2a20c1a8e1c3c88811b1f88887a43be6dc85d1060f6f889f6a3bff3a5fc0ff8d2176c8c9b3d061d7a16f39d7e7d204bfb0214df51769a5d481c6145187da59351c61651c6987dc809998c8,0x6f4fc379c588389901bd3f04e184f9ffe070c20df8412943fdc001c161dde382f249c000006f4fbe7805c536d18123606ff20504a46a0dec46c8c9bbd061d9a030216df65a6d44d26da65655671a59451b59551c71c7de805b98c8,0x6f4fc3b9c5c838a11b22afde1bd3f05e1714e1403871705237e9282524506f7236464e1c000000000613e803b0248c0002528803805061dda16f39dde37c3249f021adf5d65555976da65759771a61659b6585db69971a6c5f98c8,0x3182000012d5d7cf000117ad7d78db0beb96232d6e09720be7800b8a4ca6df2857790a15000282b485044e85f1cc6af6873ec1b438009613fa070a41801f5da83c058593fa2051a3be3024ae069a6944926d95d75576d95d555b5d755b6db7dd7c4ba8c8,0x31a218c905af1c638a085af41f2fe31d8ba718f13a17e731ab5afcfb02d7f0e07aea4f92fce13651ebe0b0738c71bad76e3062f5afcf1b617e72c465afe5ccf5d25a07af89720bf3861b07af843e24ea04b093d0000113a17df10e07aaa4f92fbe87c4a749b28f57096143a008bd6befc6d85f7dcd4253e9733d549681eaec9c0a1f25c82fbe49b529f186c1eaf61650e936b253e4b7129f17149b48c28a1fde42877024ce059659859681a51851a81a61452061a51b61881a80dda8c8]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_16 : d7_16.all (test 7 index8 978) = true := by decide +kernel
def d7_17 : List Nat := [0x71a201410b62822742fde6356b639f605b1c93e4bf78006eb61917ad7ef8db0bf796232d8e09720bf7800b8a4fa0000000004b0a250000c9c0a2701616512817149d48c28a27de42897024ee05965945966d95d95d96d96575db6595db6596d96c5fa8c8,0x323219110c848640403b1c6182ced2e1849e96e184f9b1e063e418f118e9a0859b636c60ae01c1066de02e2902966e1f6eb112c4fc096318e1110236971110d4b71113ed8f18d90c1ff687587dab78c2ed6470b8a71a614f6f3803988cdbc05cf205408cbeddffad89f952c60704f9a7b4bbec0b8a3da5897617b0252df71b6964d081c6145107da59341c61651c69c7e0a089b4c8,0x19492c1d651c0ca099390193144e860dc12d5f8370b8a73a00b07592f2c26e1fc583ac93a1f148de3c68216758d3983380e0717c70cf9eca05c520d2cdc3ebd812d60c94960ef1ee02f87b49a6c19c32423c4f5f1d135ecee25f7d68c24f48f557b90795709ece58874b7800282b33d2b1f7ef8cd575a0226cccff4bcec0b8a3ea588579faadcaebf0254df6d55935997d95935957da6564dc69859f69971a7c8b34c8,0x195900032a20000161370be2c1e64bce3e51b6307701c0e2fbe8703dd40b370fbf0008db1c9f8044e860fc584fb4b8170661714e5459be6c780005ec7612c3514000b8a3fa3025cdf79951551381a5145126d85d655c69a69b69b71c7c4db4c8,0x6624cc08197932e2032d2cb0c4e8611c44d6b738131172d5d4d71714e940395139f4e17c0531c6432f83b80eadd7d77040a1b8cf9f0a05c522d2cdc3f5d62219cf8133600f2a68799c2f80b638c866b07702247afaf07e14371a23e140b8e45a59b97ebac45339f0a66c01c90a1f14955042cfa865f0570019fbc940b8a43a59b87e3b0260df6dc5935927dc59359281851441c69861f69e71c9096b4c8,0x199900072d313a184f04b57e21c2e29d68003931000eadd7cf0cf9f1a059b87f38003322000fb0a94e03464d6dc2a1301cfa70fe0e36745948d41978338961a9a001c16242e30262df5d951551a6d96176166d85d659c69a59b698718705734c8,0x66a40cd08009636b778131260c27cd9712c28d4003901a085a340000000008638dfe72ffe005c53b5001febe95e11c3d83ff5b55dff9d52e07fc7a4381c16244e7ff16a3b0268df49771b55681a5146986d85d759c69659b5d86da7059b4c8,0x6724ce09e80337e7a00cdb99b93362e6851a730bf1cb88963aa63896afa638b8a7aa306535fc00e4e50f8a56a293296e5eff087870355400382c48dc604dd800039912abc5f7cfe497cf7f359eb94e9eea1705f350200f772b7e3e3d814560f40393f43ccd2bc1386d4b72f44387b16ab80704191b8cf9eda1fdfdede56fc7bfbd24a6ff026adf5546966977dc59659581861451c61859c61a71a7c9ab4c8,0xce8839b901cbc80131361714f74613e6cf801ca09c84a36c212e0002cdc401c0000113a18571135adee0181466039f4e25c0a0a52d42586aa81c0e2f9e19f3dd40b8a46a3026cdf5d96d55136d95d76176d95d655b5d655b69b71c7c5bb4c8,0x676411b619b70089d0c2f889af6cf0012c28f4073e8c578114916974381aba000000004da4e17c00b81b0b8a77a3db4a8fc00583dc7b9378369743ccb57c0bb64b0d1dc9a1c16243e30270df49055b71d82069451291c51241b5d655b69b71c7c5cb4c8]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_17 : d7_17.all (test 7 index8 978) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d7_18 : List Nat := [0x33e267a4cf0b9d973a28db0cdfb9a946d842dce66513a18674524631d135adff0e0806a5abb13e87c4f34b371017096148a1cac9cfa316e0e4468216a58db084780e0717e74381f3a059b87fbb0278c00000b953089ad6ef0c24f4df1714f1459be6cb801c94a1f14a55042d2a4b4308712c357407040a1f8cf9f2a1c16245e59b87f7ac4433bf0272df51559a59981c6146147da5964dc61859c61a71a7c9db4c8,0xe7a41ce080e60627430de005c53e5001613316e2c1e651c10cba11f0e06b28019f3e94000000044daa638171060b114d7fc0a3b000e38682169d00e0717d700b8a47a59b87e7b0274df5d25156da6da6175d681c69451c69659b5d86da705eb4c8,0x1cf8839c901cc4c4e861dc44d6b83813146000e7d18bf39493919a085ab40381c5fbc02e2922800000001714f3459be6cfe05218000865d09712c359400cf9f3a059b87ffb0276df6575545566d95d65d66d961759b69961c69a6da705fb4c8,0x6824000025abb0fe0000d0099f9d155254033eb49d01a316a6e04fd802713f0fe00171b6b07b7f72c3dda1c02e29f696739bce01a27a4e80d1fb5372a7ec000b8a50a3027adb69961755681a5144986d85d559c69a59b6d87da7049b8c8,0x1fc9732e001332600001fc8f40e05bfa05740225298538000b8a51a30280c05c3995000155e2f8e7a02be384bef6505be19ee19ece56fc7b380002f28b0cd540a03f9aca3c03d24a81f027cdb6576166177d95145196d86165dc69a59c6987186c4ab8c8,0x1a110583cccf8004ccd87cd58c7438202a0613e80b802c1ce83c1d048968215e0001814460000160f70ae00b8530b8a7ea0000b9f32a68aa95a3eba6bb807d814af01714a74d1835d70286db59761961781a51451a6d85d65dc69a59b6977186c5db8c8,0x1a390d18868a4d109a1946d8c35c00098ab6126a5f8c27d01f613e6d38002b156e9ad4bf1d3ba03ee9dcda70132061839ab6e30af595d0f8a0298519cae12c29740043157110d4bf2227a03f113cda7017206183fab6e30bb595d0f9a0298531cae12ca974179030e95d5b71d49acae87dd014e9f8e57096d4ba099fb098eb583cc039619abeeb0c95af12f3c540b8a7fa30292e069a71849081a71849081c61242061239b618924b0d9ccc8,0xd2487a00d2386905fc9336e744314994bf8d3987b8099a30c1674cf0c24d4cf87c50f460ca6c3896154a0acd187463a67874d6a67c3ea87a3a3d361c4b4aa50002e2a0e800b8336a0270da97e5a8e6010f3343f015bf1f2ef702aa7c2a83021e6e87e035563e5dee0d54f8d50609a030c1cf64f7f35a0f8979e4a615eb279ee1de4e56f9727b0294e05146147187db69a4d47da69351c61651c5987dc809accc8,0x1a5107482e8a4000262cc184f9b6e000ac5983a7736dc04c85800b8a84a614672f8000a0a52f40182c6dde018553603a30dbbc031aa6c2c1e605cb0c56b700b8a80a30296e069a7144906d96975546da5d551c59449b6dc7e0905bccc8,0xd308696474a2b0799df8db0d23ba31a085b5636c21de0266ac30585c3c96aec5b8613e81780acd587460b87932fd8b70e9dd02f01341613226b0798272c315afd6192b7e25e79a887c505409614da000b9b36a096861ce0005c2db093531e1f14352cdcc09d66fdb5e2585568005e16dd35a98f0faa1a9b5a604edadedaf12d2ab4098fb583cc078b0c95b712f3cb4c2bd65f0b8a81a59c472bb0298e059651859881a71851281c6144a061649b61881e90ddccc8]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_18 : d7_18.all (test 7 index8 978) = true := by decide +kernel
def d7_19 : List Nat := [0x3a6107492e8e68216dd0060b0b8b813176000e8c17170562ec002646d60f305e5862b63805c542d00000000184f9b7e25855a8000e9dcdbf12d2ad4000b8a82a59c472fb029ae05965145986d96995d66da65759c69859b6586da705fccc8,0x6b74ce38b6b48a09a43469cc43c04cdd800005b59bd00000097e333eb3e7cadecf9f67d055f806b86cd3800000b8e87a30aa8c00056876199aa942ab95f5ccca57d76b85a2f8979f0a03029cdf6596d45126d76566166d961659b59651c69c71c805bd4c8,0x35ba693c6b74ce78b6b49a09a4b004ce5800b8a8fa002dace68014a3d8155cafde6652bf7b5c251fc097eb000008d3889380006055d80001992af400979f4a19f59f4e56f67d3b34c2aff02a2df5d75555576d76576576d96575db6595db6596d96c5fd4c8,0x34d20b07b9ef02694d1b5f1170133a600309fc0dc01613335e00004c6184bd00d0181566000b9b37a00005c3185c7465166fdb7e00015a65b1360c2c1ee13c584fb7780b8a86a302aadb59759961981a7145126da5d655c59651b69b71c7c5ddcc8,0x69e4b079a6f34e2583cd2f8269ad60f33ce04d2dd042e3a02684c2678c098cb44d6b8f80000b07995f17267142970bde7441404cadac1e61bc584cb87897a05a0986b43e28aa59b881784b0acd002c1ee57c5cd9c50b5c2f7a91050172b6b07b86f1613ae1e25f81682e1ad0f9a2a966e605e12cab3400172e5d61f14d537a30e512c36942c1e611c097a03a098436126a6b8b8a89a59b880facdf369f02b0e069651851681651851681c61652061a59b61881c80ddecc8,0x1d3c960f34ce2c1e67dc09a63004cf98131a6000002e4ce6852e260583cc3b8b0997170261cc2e2a36800011b5d11f0012f40d40b37103761569800012c36d4000b8a8aa2cdf36df02b2e06965145166d75975976da6585dc69a61b69971a6c5fecc8,0xd5c85a1ab535620cb7daaf43eacfa8b959f405bda9d0ed4d876a4c1447a68e51369a3b0308c7cb1aaf44a2cfa8d059f46aa5aa14cb6b3f8b92aba9a5d67f2955b028924d1ca2793476e6118b35d34727c095bace34d1e8212b53ec6613e05a982d0d4e9a9935220f0ff3473c4bcd1d958460b4351a6a24d40c38207a1447a66e513699bdd7e07b818261e22a68e78a29a3b8308c81149a393e2cade04b268f41595a9f64309f2ad4c28924cdca279337c2ac0f77304c59ae99b93e04a9d671a66f4109529f63305f02cedc6186165986d85d861771859661b6185dc6987186c8b2588,0x1686b34d64824b431ce9348c73805a1ac5358201715ff44aff609872c73a63ab1ce1d54a65b5a7c5c95654d2eb4f94ab180c52ffa897fb02cd74ddc9f0257eb38d377a084af4fb198ae113a18df4524637c02e7a468bd22c082757f71f355fdcfa6752e0a23d33f289b4cfd81836062d48d46a4582045260e812c9838fb259ee1449267e513c99fb7306c13e04abd410956b02d0e871871040c71861659471859661c59651f75e7de908ba588,0x6bc42d0d76c4e863bdae98a48c77b5c224b431df0fab36c9a463be2e566d01686b7504eb00ed6c9f35601dad187041141716015447a6ae4b006a26d3574c80823e0619930e58ef89459b663ab1df1a0b36829a934cb6b37c3eaa8a9a5d66f8b955150e06e68314c02a8924d5e2600d44f26aee7c5047dcc33166ba6aea23d2d759c69aba89b4b5cfb1986f816d64da163be28166d9bbac77c6e2cda0b6a4d333acdf0fcaa2a6a359be2e95454385b9a0cb300aa255357b980351429abc3c9411fa30cc59b49aba88fcb5d67326aea26f2d73ecc61be15b5a3ea4dd0becdf12daa2ba53d9be34b54543bdb9a7d3fa97ea0532eea8e2e4a9ea699d51ca54ed323db9f81b862e424d5d44965aeb939357513d96bb31730df7adac59af96b93e04b1d671e5af4109629f63adbf02d6e8518518614a18518614b1838e6286185277589d8a294a588,0xd8486c0629231fe196ff58e49a463fc0d7ca09d605c7cd580feb661c104d05c581512c05a89b4dfd320209f818763e59d63931d58ff1d6094d4d829553018a605513016a27937f73e2827ee61d827c0973ace34dfe8212dd3ec661f844e863dc880acff892d0c7bc3eacea04b2ded03a600e848fc503478fc5c2bd3261cb1ef128b3a8133b7b5d44a65b59dc5c954d14aa1a02fb7bf0372c0fef3f177af4c13e04b5d4109669f63af5f02d8e85205143147d65d96d791648e59f65b5df7599db7d15a588]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_19 : d7_19.all (test 7 index8 978) = true := by decide +kernel
def d7_20 : List Nat := [0x1686c56274320ed88c524641c24b4320f0fab46c9a4641e2e568d00eb84004c39641e25168d98eac83c682d1a0996d68f87d55f534bad1f172abea1c0dd50000000026d0b3fef8994979bbacffbcbe525c1f19292ea23f30f7994a4ba89bcc3d818b600ea442e4aba8a55cc1f25a92ea24b30f79c6a4ba89ecc3db98b62cd7cc3d447a59eb38f30f51369679f63317f02dce850852081471c616598b1c38e71c59661f7567d6709ca588,0x6c84d8cc4e8643d1491917ec4465bfd67c968643d26919178b95a950e06fa876027cd5827eba61c105d0258232640417f031cc7cb3acf9872c87a63ab22f1a0b52a1dcdf5eb27ab143eab1a9a5d6a7295934c8e6fb8961bba11304673e282fee6398144da5ee7d8cc7700000413ac0f910158ef87041541716075447a6be2640415f0318c01d4c85c958514abdb0374c18a607544926be39f1415f7318c59ae9afa88f4b7d4109769f63319f02dee851051c5147da5d765791a49669f5d95df6577d97d1da588,0x168ec96274323fd90c524647c24b4323f0fab56c9a4647e2e56ad0168ec3504eb05fd849f3560bfaf102e2c16a88f4e1c960ad44da70e130e591f8945ab663ab23f1a0b568eae532dad5e2e4acea6975abca566c062982d51249c3c4c15a89e4e1c166ba70e4f812ff59c69c3d0425fa00000000c0c6b0002e4ac68a562d81bb603731ac13e04bdd41097a9f6331bf02e0e851851041471861a69871859661c69a61f75a7da709fa588,0x1b593e58dab80da8b692000ed99afdce0fc02583ba084e541b4189d0c9381b3992d0c9393e05c9c52cf601bafe741e7d6827c09a3a821305d1b3eb702ecc1b318718c1f805f0774159ca83652bf437f702ea2c3093dfdc9f027dea084e340385fce840fad04f8b347505660ba387d6e55d980b74bc1413e04cbcbb0bc1702e4df79b59341691e5123147d64d059c69c61f81aa1c708b2d88,0xdb88001b69000089d0c9783b4192d0c9793e05cbc00dd81ba0f3f940d1b3f94006d84001f3560de1e4b1ef0e0832812c19d04273a99010670000ad90d81bc60009f0269e302eedf7575155947d95155146d85d661c69a69b69a71a704ead88,0x6e04000dbc87cd5847009610e8213a500053666001bb01741e7e681a367e68005b666001d30174247e681a3c7e68209e649c017264945c972514b3580009f026ae302f0df75e5153d47de5153d481450e51c69e69b75a9de7055ad88,0x6e64f96372e03722dc4800b4f6fa827784fede4f9ab09e135f605c784d27c19d792c25d04275a1db4a09e64bc017264b45c972d0037604e83cfd504f8135f346cfd5c0bdb0169edb4f9bb25e016c9596b95800d1302a4fa8fd7050466ba5bd8fd7198af7408792d03d07e14aeca42e6b3a8a59cf46f0a5c0deb0141f7a6827c1987a82130dd1bbd3702f2df5db5935d67db5974d67d64d359c69a61f6da7da7096ad88,0x6ee4f96375e376314919571ba96e849348cabd042e8a1dc4afd0e15c8d1fd63c4e841bc6127c2b93e04fdd4109e2e3de0db818f600ed244f8173714b4d80009f026ee302fcc0000086cce1c62ffe435360889ebffd04276a1db0c38060dc745cc6fe3aa0ca444360dde1fe72ea0a5117205065c8cfb0141e7da827c09b3a821315d1b3ed702f8df49569665a91e5184947d659359c61a61c6987da709b2d88,0xde08775201dc88009618e8213cd92d083f801da88b9328a4f8173f0000346d005000000f9ab0ae175876e783680089d0c9b800bd2cd91b1606ebfdd079f7a09f026de302fadf5976d559471a5985986d75d661b5d859b69a71a705bad88,0xde89f2cef1c6f2629232be7783dd89269195fa085d340ee04f9ab0de1360602586ba084f943b7189d0ca38e8b5a0fb0b42b492d0ca3c3eae7a296a3de742b44b0df5037608e83cffd0346cffdc0c0b000005abb6d413ac43910158ff87041d41716215447e75ea084f5532020ef8190600ecc42e4b9a8a5a2c0141e7f6827c09bfa82131dd1b3fb702fedf5d459a5d67dc5964d681851461c61a61c6987da709dad88]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_20 : d7_20.all (test 7 index8 978) = true := by decide +kernel
def d7_21 : List Nat := [0x3bd10eee403b990f9ab0ee1361602587302274329e0ed645c994d0a5aac03760ac09f0270e00000021c107d050427ba990107f0001725cf4606f980a0f3fd40d1b3fd70300df6995544d571a5965166d75955db69b65c71a7db6c5fad88,0x1bf13e58df38b437db13a19676fa629232ce37c2decc968659c9f02eaf2691967a085d5405a9ba55fa0c2384dd1afdc611c1849b08e4f8144f613ec23d04289a02dadd2b9a8611c56e8dcda308e0e9ad84727c2a27ba77611e82544d016a6d357e8301e13696bf7180f8d1ed57e37a09a3093603c9f0281ec27d80fa0850371ed04dc0ca305c1ba58700c2390dd1c38c611c2221b08e4f8944f889ec23d05289a02d5da6afd0e03c2ed2d7ee701f1a3faafc6fc1346127c0793e0d03d84ff01f411a06e3de09b859460b6f69ae6a380f17b4b7369c07c692eabf1cb04d1d35f01e4f8740f74efc07d04e81b8fd826e365182d4d9eafd0601c26ced7ee300e135476e68228c24d80727c09ffb09f601e8213fdbaf41170322e46186124989186124989184926206185278589d8819b5988,0x2d0dfe9bf90ef864b4330e4f8175f9348cc3d042eba02d4dd6826eac0c24d86f27c0a2bb09f61be821455016d6eb42b756074d6c3793e1515dd3bb0df412a2a80b536aa09b5303093609c9f0282ec27d827a0850571ed05d089d0cb7a29232de027c4a6ba8294d502fd0613cbf7184f013e0d0dd411a1ab0b2ec39a8613ce6d184f013e1d0dd413a1ab1b2ec2fd0605cbf7181709aabb73413413e0501d410a02b0324e461871249071861659871859661c59651f75c7dc809bd988,0x7024f9677fee00c4e865fc3bf9efa64b432ff13a176f5042eea004dd9afdc619e347b59f8de83e8309f619d44da8cf8f683ee068980add9b9b4619e349359f8e483e83a77619d939a8cf8fc83ee26898013566000016dd189f02ece0001447e78ea08517581a06001933e78ea09517589a060b5368abf4181f16e682a8c24d81f511f9dfa82141dbaf4157032ae449251e6147db69359a7da4d669c59861f696718709dd988,0x2d1e06c4e8663fc098a48cc78efc64b4331e4f8177f9348cc7d042efa02d4ddeafd061dc26eed7ee30ee0c24d87727c0a37b09f61de82146d016d6ef5cd430ee2b776e6d1877074d6c3b93e151bdd3bb0ef412a3680b536babf4182f09b5b5fb8c1784d5d86126c1793e050bd84fb05f410a1680009f02edea085db40004f8146750428cac0d0b0004f85467504a8cac4d0b016e682e827c0a13a821425baf4177032ce461851249471861659871859661c69a61f75a7da709fd988,0x1c110026fec9349cf7d042f0a004de18031ed09d02292333e00c4d9b0026b2edcd07d000016dd580000b8f13aa23f3cf2ebf095000172d374626c985fa0c43910158e7b7341d41410a1eb0330dc59659a6187d96d45546d959761b59759c69a6da705ddd88,0x1c192292335e049a466bc8703814009b1300001972b59e1972ab4e04c75683c661a6b380cc40d6700087ddbd40965bfa04405641c000065cad63801a27294e19869abe345a529c513698fb310357f0346dc69459a6167d055c6d591c49471b59765c6966d76c5de588,0xe10914919e7024d233cf410bd280137960000053766012c38140745ac8bc38211a02640423c002dbb300965c0a04405645e1c308d01320611e0002e5bb280413ac47802e2c46a88f4e9d410a3ab0348df75251b5547d251b55481c51a71c59a69b5d66da705ded88,0x70a4f97382e2d3e12c4e8675fc218a49ceb84e0dc4e8431c2704c2700e4b433af13a179f9349cebc524de7e4b4218f0e07068013636000004f8178f005a9b755fa0c4f8e8b590f87042546126c4fa88f4f7c4c8084be069d800282378d002edcd7ee713f0f2590f8acc254184ff13ea26f3df4cf984b8cc5a7a002bb8b0b9edea2b6f3606fd80b734214288f4f5ca26f3d7baf4217034adf5d55966967d559a5967da59669c61861c618718709eed88,0x1e14914919f701381649a467dc004de9826c8c000029bbb13e05e5c02fd0629c745ac8f81716294a0851f40005046f3ac2e0b016e784e8175f84e80006070180b734234288f4f9cbaf4237034cdf6975555157165985966d95d865b65a65b69971a6c5fed88]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_21 : d7_21.all (test 7 index8 978) = true := by decide +kernel
def d7_22 : List Nat := [0xe1c9c31004b4d7410bd6808a48d0b8000029bc30405d88f807460cd7c38216a03036cc005b786080c711f0110219af870c2d40616d98002e5cbe8b96eda0104f72de005c54d512a5db0368db6565995d86d65995d881c51651c59859b65a6da705dedc8,0x2d3e1ebc39025c13092d3897803ebee0fc38218a00000b933aa2e4bce80413cccf800c0dbb0002d9d32d79b007cdd99f000cc5b7a002bb9303ec8893808798cd3c38217a05c74c512a61b036adb5d75d76586d75d95d87db55551b5d759b65a6da705eedc8,0x38a21687136274343ee24c524687dc41870433492d0d0fa4d2343e4c80867c381cca4ad0687d2c31a1f3018433e1cce6510f8afea2e15fd4c86733c381c5a4c38687d31d1a1f39f0433e1d8e6510faafea2e55fd4c8c733c389c5a22255fd462abfac078e6787438b44b5c699415ff87c57353462bff170ae6a64438be1c0e1d26d0343e9bb8d0fa1e4219f0f2732887e57f5174afea649399e1c8e2d1114afea3195fd6042733c3a9c5a27ae34ca2affc3e6b9a9a355ff8b8d7353229c5f0e170e889657f51a4afeb9f9399e1e0e2d15d71a65d57fe1f75cd4d32affc5ceb9a9920e2f871b874b75c6c0d55ff889d735838abff18bae6b02038be1d2e1d3e85d7392d69a650d73c5c55c54d19ae792ae1a644b87f0384dd5d75d86177575d86177576185dd6185db6186d874dce648,0x38d27186274345ee2cc52468dfc49870437492d0d17a4d2346f170b6aa640437e1c0e752568345e9618d1bc622daac0610df87339d44b626268b5b5e2e160d4c8673bc381c7a4c3868bd31d1a378d05b55cf821bf0ec73a8a6c4c4d2eb6bc5cac1a9918e7787138f4b3626306f5b5e31560d603c73bc3a1c7a7d09b1725aeb43e2bba9a3160f255e34c8871f8961c4a04404687e1c10d510f8b66899010d787039b44442d9a3018435e1cce6d1327ad9f0f8b028990ce6f12cb8d444a2d9a39f0435e1d8e6d132dad9f0fab0289918e6f12db8d46066b67c44ac0a301e39bc4c2e3512d6da650581c5c55d512ae5a02cb8df0386ec51451839491659869691661a5a461a59f61891a91dde648,0x168f1b6274347fe34c52468ffc51125a1a3f87c5b764d2347f170b6e84ad068fe2216dd9618d1fc622dba0993d6df87c5855345adbf170b0a84c3868fe2516dd98e8d1fc682dba0996d6df87d585534badbf172b0a830335b7e22561560deb6fc62ac2a096bcd3282c2e2e2af6a68c585c957ac000000010e072280008713914043a1c8a05c55dd12aeda644391f0388ec51450e39471861a69871869a61c69a61f75a7da709fe648,0xe3c9c718a48d2f84e2d824d234bf170b8e812c31a5f8c45c7404d16b8f92b19803a2c68de1c10ed0132021de25a73e80c0610ef13039f44b60609582d0161cfe25871e811011a37870c3b404c818778971cfa03018c3bc4c4e7d13d8182760b405a73f8965c7a0021f16e5025b73688885b940985cda264f5b9c5c561d12afda02cb9bf038adb6575d85976d75d859769861961a6196196186d9685dee48,0x3902169f1f627434afe3cc524e95c2718e1c10fd12e0dc968695d2693a57264043fe1c0e952ae0dcad0695d2c33a57301843fe1cce953e82e0f92d8da1f162d45c6c5a990ce970413ccef8e8b1a2f02e4ceec3e2dfa21c0e8d05f99dd8885bf44399d1a264f5bfc5c562513219d1f81c8603e6ecefc3c868bc05b3b7171b7ea2b2e8d05d9db8c4dbf515f7468268bdbfc9d88d33fdd1e331722810f21a2787043d404c8087be374180c0610f7d2e8312d7d85c760512b019f60ba1f038ce451659269691659a4967d76595df6595df5d97d97d1eee48,0x1e4091491a6709c6b049a4699c04b0c699c096c8c001d16347e10f8b82808885c1404b616993d70709584c00010e074e808733a7404ec56990ce9f000012d3a3400981d1a0202c3a3f038ee47145124147165965166d969b65b69b65c71a7db6c5fee48,0xe489c89000068ced898216a25b730405885b807cd995f00a656ca5d2c000181cb60000104eb2ae00b8b2aa2e2ba2800fc8d9b719fc2f42e4db6820cbc2fc0005c965d12b29b0394db5976195d881e5145947d455551c69a69b65a6da705db6c8,0xe549f3570ddca139331491a7725c7312e19825a73004e45860a8d2f84b796095c6c05722c3a2c697c29bcb052e360413acc3813043b44b7062e2cc2c3e2eba256d340588778961cea10e4588808d2f85b7960b5c6c08277987026287689ee0c5c798587cdd744eda680b50ef12cb9d4209ee61c09a21da2bb83172e6161f775d15b69a03043bc4b6e7508275967026186a82e2cb28b8aeaa202cc35f0398e069a51849481a51849481461252061e69b61891e80ddeec8]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_22 : d7_22.all (test 7 index8 978) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d7_23 : List Nat := [0xe589f3570fcf28629334de4b8f625c3b25c2324d334df174bd6804e49a09de7bc60a9d2bc38222a0b8f3db0f8bc28990111712c3a7415c93413dcf78e8b3a578714454172e7b61f57851320a22e25a74e8001715dd400b722cf9bb3ce016cf196bd18043c8691c4bd10d013b7da02b443f0ba2c08791d23899221a02b6fb405c887e374580d30f312dbd85cd6e512b659f60c3df039ae05146147187db59a4d67d669359c61a61c5987da709eeec8,0x7962f2a629234fe012d3d80182a34ce12de98003a2c699c29bd300209d663c017166345c577d12b6d80002d7ab00097a22a0202b445f0ba4c0099222a0202e445f1ba4c000b8aeba3039ce069a5144946d95975566d65d559c69c69b6da7dc705feec8,0x16d72d41396625c830970ac0082759f7005c59f5000f9b33ee014cf9801cf8349e12dcd85c970512b818021c112d01320225e0002e3bc28c2e9b00015bc18666e9d01a621601f60c43f039edf6595545156d75d66176d76165db69a65c69a71a6c5ff6c8,0x72e4000000282183500013e06cbd415c6ee0c6d8141ec1a8117c2fee462cb23800065c19816f2c928cdf24a04f8f7c7408c523d66fe91e03860cc12de6fee25f3591c09f26f8e86b9a47ae47d23c118cecce303bcdc69869651671a69651471a59651c59451b6db7dd7c4b2d58,0xe608000006739550001bb2a604f81b3730638c09f270aea0f6155c09a9be08be17ff00001eda727e0509f66a347c72822f861fd410c1eacdfd2dc0009f5f07e86b9c3fb97b52dc086b9bff821bbac7e462cb1fb03c2dc69859661671a61659471a59651c61659b65b6db7c4ead58,0x39920000019b65940a08611517da9ae0003063ec0a0f6115c09a9ae08be18172316597c00030e3ec0a1261160f5a9ae08be38172322597c037e3ec09f0367ea0867f7063ac1c08702e7074b2f8117c300e303c4dc69c69651271c69651281c51239c59449b6dd7e19c55ad58,0xe6880000505b6fa336cb6822f8621d410c2680009f0368e01c08310ea0f613408be181f0000133f325e0067588d028237d545f7a5380745dc9784380649d410d02e0c798141fbeab813d29c20f4292e462cb27b03c6dc59859661a71a69859471a59651c61651b6596db7c572d58,0x1cd900060cad81416dc28cdb30a050430da01bb2b6113a1b57504341b832260507b0da00000000336cba822f8e13d410c2ea2fbd31c0009f0369e60c8183810e13d41ec2eb813d31c117c301e462cb2bb03cadc59459a61a71c69659481c51649c59651b65b6db7c5dad58,0x79b206fcc303cd13cc90cdb31a050430ea1e6081e5c89f036be60c8d8141ec3a8117c305e0000000cdb2fa050430cac100b0004f81b5730642c0a0f6195ba016117c304e303ccdc6186165966da65759571a59651b5d655b69b71c7c5fad58,0x738400002dd3b6d000019f6db40aa7b26eb78e657064ac0b776214673885028217cd00013e06d9c013e4e4dd427c968cdb32a08be383750430fa0008688c1b9df0f603bdf2c1716693e868fa43a2fb521f03d0dc69659859871859659871a59859c61859b6596d96c4db958]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_23 : d7_23.all (test 7 index8 978) = true := by decide +kernel
def d7_24 : List Nat := [0x1ce90009f036ee009f2333e8a4edcb8cdb33a08be189f00067db7507350ca3899f594700e04d89f0000000282db8d013e3625cb373857000154f64fce6db997c193b01717f0ae338c4a8381052bd410beea2fb52bf03d4dc59659869871a61659871a59659c61659b6596d96c5eb958,0xf3a40b70739401535735c09cd3a0b6e7404f8d8a700f38402ece5e954f653cc194b00338c5281410bf6800000a0b6e5404f8d89f182026000aa7b28e60ca1e085580338c4e954f405c1410bf2b03d6dc6186165966d95d65d86d959759b61759c69a6da705fb958,0x73c41839160504342b833c60505b79a0000089d0dd798335603a21657c66d9c50166e316e00089d1dd7987356043f9657c66f9c50166e716e00027c0dd380601bcb78336cda822f8611d410c56a2fb52ff0406dc69459a59871459a59881c51a59c59859b5d96d96c5ded58,0x1cf9060e49844e86f1cc19eb02293f78e337cf68000013e06edc0300d667c6a8ecdf822f8619c000099c999f7b68cdf81417dda8059b9c3380021de32ae60cd180e88595719be694117c30be59b9c2fa2fb533f0408dc59859669871661a59871a59859c61659b5d96d96c5eed58,0x3cf979e202ece76860cf9802736e82dbd50000085cc327c0ddf802738c066d9cd045f0c3ba8218bd0000c39d3c30c30505f78a00c30330004f81baf00066d9bd19b42d422f861bd410c5ab040adc6186165966d65d95d871a59859b5d759b65a6da705fed58,0x3a121d01a0872770726c0a0869d7069cc0a0b69d7369cc0a0869770696c0a0e69d7669cc0a0969771696c0a0c69774696c227437cea0868d7068cc4b10dd0508b4ebcb4e6050534bb934b60506b4bbab4b6113a3be7504746b8746625986e82841a5de1a5b089d3df3a827a35c7a3312dc37444ecef9d419d1ae9d1989861ba09f037bea0868770686f0432da6186185d76986185d76986175da6175d96186da6c5deed8,0x74442296b86f839460133f34de0182b34de113a1bff001d1734de113a5bff0113b1bff004f81bef00002672679c0304a679c02672677deda348e03a22679c02672e77dedab48e0304ae77dedc348e10ef196730688f0434e051451479a71a69a51671a69459c69459b5577db6c5eeed8,0x9d8f457d117a13410e56e0e5593c2e7a92e799410d3ee0d3d93dae7aaae799416d3ee6d3d93c2e6e92e6d9410d32e0d3193f2e7ac2e79941cd3eecd3d93c4e6e94e6d9412d32e2d3193dce6eace6d9418d32e8d3193c2e6692e6593e06fdd410d1ee0d1d81422e1af2e1981414d36e4d358141ad36ead3581411d2ae1d29e187d82841a6de1a6b02827a55c7a53c70fb050674aba74a7a61f609f037cea0868b7068af0436e061861451471861859671861659c61659c69a7dd7c9feed8,0x1d1908a54e1fc69570fc2274382e02275b82e009f0380e00a0e709402671e75c03049e75c0e79197f0039708c0267ee75c03056e75c21c032fe0000871ccdfb9f266fc0871dcdfb9f2e6fc21c032ee871ccdbb9f266df0438dc61659661a71659669871a69659c69659b5d76d96c5f76d8,0x3d1902744d839660973ec02ae7d8013e0703c03673cc01338b3ee01824b3ee2785cd539e4663cc1a4b01cb876019225603544ac13e0effc000099c59ef6388981824b3ded31130e79198730690f043adc6186165967165966986d96565db6565db61971a6c5ff6d8]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_24 : d7_24.all (test 7 index8 978) = true := by decide +kernel
def d7_25 : List Nat := [0x16c2e8e8beba3a25d1b009f0385e00a0b70b44f0b9da001b38560a73ac002fce7680e6a19cf39b5673d80cb39e01ca26609f1382e00a0d70540186236070e0980504e23a009f2623e1cd4338e736ace3b019671f0440dc6186165966d75d75d96d75d95db6575db6596d96c5ffb58,0x7564ad1ba7e64eeaa822dd3d53a2e9b8dbaa65df753492ab67e12916cfc4b17251dd3b2c2ae9b81fae9abc8574bd0e0d4684c55b3f1475c951e8d46965f5c9c4b154d7544618ea6926c6cfc2550d9f899ae4aea4a61f6cfdd41b116a9534a367e81eb92e3cb54b622aae84c85b3f14a5c952dad4696625c9c4cd54d4da0d9fa0dae4beaad52d8a2aba5f2972740f55371f155d12c53d5d392b38e9b8108e9aa8d474bd0e5d4684e39b3f15fdc951edd469677dc9c4bb54d74c4a8c3a5e88dea35d297484e3cf51e258d42a40ba8d5455b938a4ea9a72d7a8f4086a14b30ea9e258a9e84e95b3f1655c952dcd46967d5c9c4d154d4ea8d9fa1b2e4a4899aa7b1b5574bf2ae4e820aa6e41aaba25da7aa61ba8d545bb938a66a9a74e7a8f6d96a14b326a9e266a9eacfd5c9d07154df5f55745274f52f99aa7a07aa7a59874f712c539686146146149d84d84d8a185185276136286149d8a28aa952,0xebc959c75dc08475d436eb5847a366a3ae21608e9a89006cd43966d9bc7a353a3ad212dad9a84c3eda7fa93622d56a6946d3d03d735c796ab6c455654c2366a1d376cde5b5a9d1368369e836b9afaab55b628ab297ca5cdd03d585c7c55943ac2025dd96880e9c939023f92712ed9d40a4f65aa17f4b4b30f65e258d469026f927149d9d4810d4a9661d9dc4b154510d1192721afb24e268b3a897b1b3f4bd8b3f897cd67f80fca8790ddf92714cd9d4db2d4a9664d9dc4cd54512fb2cff01fd50f207aaeb025f50f12c53b687147143147d75d74d77d75db5df5d35df6d79db7d0ba952,0x7624ace3b0e0423b0bd17eba800ec0dbffaea50bfaeb43ae9e8001867ada49b1b57095436ae266b9efad2987db57f5449a51b5740f5cf40990b6ae294b9ea5b5ab52cc4b9f899ab1a9b41b5741b5cf42f94b9fa07ab1a000bbfeb292556d1c2522da38962e5a0a17f4d4258d4e84c55b471475cb4810d4e965f5cbc4b15550001622ab68013355f458a2ada40f55f71f156d12c53f688144144147d64d64d671a61a61f69b69c6987da708fa952,0x2e2fd8d327f635447ec6f45fafa8706d75bf62cbbfebe92556d7d1e8dae92916d7d42fec6dbffafa88b6d7685fd7da17f574e3bb6be258d5ea401b5d262adaf8e59b6be810d5e84b159df624619ebe926c6d7d2dadae92a86d7debca61f6d7fd59b116af534a36bec796af6c4559d4c236ba4c85b5f1d376d7db65abd099ab3a9b41b5f7aab57b628ace903d59dc7c567400000a17f4f4258d5a81021ab50962b2a007a73622d5a98f2d5ad88ab2a06d96ad4266aca9eaad5ad8a2b2a40f56571f159512c541685145145147d95d95d97d95d95df65765f6577d97d1fa952,0xec88000050ebaca000013364d43434eb3d88b68a6a98c9b805299351aa36d1c20db26a000018f5db2802cc8db3bc3c637cf56ed945f31b6778aec6f80004361e37ec45685006a8d68721bc71bf628b428d532d0e12c5455f69555555a7185985966d965959b65961b6566d8704f2d52,0x3b320000038eedd380e59b74ec7cdd940003a336b1c03546da78d51ad3e3aa86b1c354cb4f8000440b6b1c03816da78e05ad3e44806b1c381cb4f8004cf8f51a90fa6e207f1eab1159b40a571ea041be3d5628b36812c5475f75b51b50f7db51b50f6d66564dc59a79b59371e9c55ad52,0x3b420000143aeb69c776ebc13186edc72cdbaf0001a8f75dc005299451aa36d5c20db28aeaa1acf000018fbdc68041e9639c108018e7c7ddbd401aa0325e2c45b35354c64bdaa3b58e006a8d6971628b468d532d2e12c5495f69c55555371a59859471659651b6596db6596db7c57ad52,0x76a4d26fda70427b4a8d6ee639a2ffb4e68bfecfa418398e2528ddfbda1472c731deccd0ebafa71ddbbf49ff731c4c61bbf1cb36efc597d7973d9143bb97a7458e5f84cd94d47db97a6869d7fb116d74d53194f588ad5a754ae5f852994d1aa36d7c6a8d6af20db29ab145ab46a996af0962a6a00000a1d75d4258d6681021acd2cbebc78962b4a001a1a75dc35476b3ec456a5006a8d6a71c0a359f628b528d532d4ed51d5a712c54b5f5d65965977da59a59371861859c61869c61671a7c9fad52,0xc31db503b6200115feba81314efbc51f76d0b2feede001628dd298f8dd28962e8a000000009a375d43abeebb90e9d83dce5dbc008b575940916374e2c1ba2859e3747007022c7781c1431de12c56b5c49469a69a9e14d24d27d551551b69969c69a6da705abd52]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_25 : d7_25.all (test 7 index8 978) = true := by decide +kernel
def d7_26 : List Nat := [0x76e401ed8801608ec289006f1498a77fe3966de38001628dd6a3d1b75c7c6eb40007050c87800000525b9505eb996616e5c409b65fc0021c1b6d101d7957204872ae00e0458ff0292b769c14320e59856ef12c56d5c5966985987dc5555d571659859b65765b6596d96c5bbd52,0x619ede83db9002a34ed3813b4743aec681314703c0051acecb8374a767ec51bbd31f1bbd007022c8f81c14323e0000002f60c3d53c051475e742cbebcf80058a376a63e376a258ba6807022c8b81c14322e12c56f5c6985965967db5545546d759759b69969c69a6da705fbd52,0xee88c31dcd03b927706c41bdd31e1bdd12c5d5400f546f7451d7550b2faeae258b0e80042f1bdf1535d542cd6bab896ac3a08af75350e0d6e8a87975714858751e8d6e9660587c4b15d500091237be2bebaa859dd75712e5874115fea6a1c3add15152eae292b0ea3d3add2cc2b0f8966baa08b2f5350e3d6e8d00975715558751ebd6e966d587c4b75d5495fa9a88ceb74e73fa9e13a8671e3adf12c6b55203d6eaa20587c5235d53969d6fa0435aa59835d712c5715d5d76176177576176177585d85dc61661d61771874dad552,0x3bd25679db70219db50ef0bdc9b106f951e8dc2e3c37ca258bae84ed98457bada2401b85f546f9451d75d3966dc3c7a360a597d75f0aed984593ada2431b852178df38a9aeba72fdb878f56c14b35aebe495bada1ce775bf3754c6156dc3c80b60aa87975f1cb46c1e3d1aed0962bba3bb210e0dbe880e8cb39023d96712e5b94445b6fa1c776dfc4b3afd204db2ce292b72859856e712cd81444bb6fa1c836dfc4b7afd2053b2ce2aab72859b56e712dd814606cdbf8a475fa09d4b2cc1d7f89635ba2a205b9c52360520435ca598360712c573675557553957d75d76977d75da5df5d25df69791a7d1bd552,0x1df11867bdb13a1ccf44e8767e3fa399ef7a62b6399fee8d8837eb20c1ccf63c37ea258bbea281bb3f2b1dccf480f767e2bdd7d438361b2cf1ccf7aa37ea28ebbea3d1b0d2cbebbf9143dd9f985ee67a40dbb3f164ebea1c5b0d9948e67885e37ee2a6bbea3d5b0d2cd6bbfa5773b3f256ebea231b0d39ceebf84ead9c786c3c4b1af5480b61aa87977f1cb46c3d021af50962bda002c41bed31e1bed12c5dd400f546fb451d7750b2faeee258b1280042f1bef1535dd42cd6bbb896ac4a009d5309635da2a1e5ddc52162520435da598162712c579675554d54d57d76576577d95d95df65765f6577d97d1fd552,0xefc8002776c00000004b7b6d0da7196f1b5bb2de0291db682758cb3076de1b61b2de0000f69d96f20576daf6cd96f00c3bd65082ddb6bdce65bc5f27b6f000004b76b500e5e59ff0291b5aa1b433fe59836b712c57d5f7555555d57d55d55556d965965b65765b6596d96c4edd52,0xf008002778c8f46f3400480379a1cb36f3c0006d38cc38dadd98703375ac1b61b30e47a362a00080e8cc39023d987033f5ac204db30e47a762a0012dedf40096ed9a0523b7d0b3076fe0291b66859836cf12c57f5f7557154157d57154156d665c65c59259b71991c6c5bdd52,0xf04959e76fc08676f62743b4e7c0315b1cdf09deb4830737e3d1bd50276ee281bb4e480f769f3762c9678e6fc8037aa1cb36f5e3d1b250f7e627439ae47f4735c4b5b9d1d2e399eda7198f1b5bb31e25ab8292b1dcd71486e7413af65981b9f12c6c346d86cc78a42e0a16605c1c4b1615000b76cec41bfd31e1bfd12c5e1400f546ff451d785204763a597d78712c58b4000096adfa009d6b096360a05216fd204362a59816ff12c5835f6565965567d66964d671861a61c61661c6987da709fdd52,0x61cf068a359daf02782c13be60151a76bc09dab000002c41c0d31e1c0d002762c258d929ea8e068810d928002c43c0d31e3c0d002f62c259d929ea9e068811d92800004b17a500028ebd28597d7a712c58d5f7555155157d55155156da65a65c69a69b69971a6c5ffd52,0xf08800977ec0226dce550ebb2a721dce70c211cd7000ec93b2e2419ce573cee6b8e5bb9ce00b8b1cbf000962d8a0000004b1b750b31199f166fb33e000cf3d99f204b6eacf6d99f005c72d0785c72c639c14341eb8f18c712c5af5b6185d75d771a59661671859659b65765b6596d96c5fb5d2]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_26 : d7_26.all (test 7 index8 978) = true := by decide +kernel
def d7_27 : List Nat := [0xf0c80456c73dc9780d20c1cf700b047694184239be00582bb4a0e971cdf00b20735543aecee4439aa00258b6e80023d1c250002cc4e7bc811e0eacdfe7bc001b4e73de409f075b5bf3de00258dc285988cef8b37d9df12c5b55b6185d75d771a69651671a59459b5d55db6d97db6c5fddd2,0x1e210b0476f404e5dbd483073fc015e5bb4f90ee7680000846e76b477769c00541ce5355e731c1677b98e0258b8a8001027c15c78f054004b1bc50166fb3ae001622de29aa633ae006a80caf85988caf9aa6335eb37d9af12c5c35b6185d75d771659a61671a59661b5d765b6576d96c5fedd2,0xa8d3c4e04f11809e1b12f058009e132875dad0000029dbb1025c2d0143aed284b1bd50b3119f7166fb3ee000b76ec40a70b4050efb4a12cef542cc4e7dc59bfcfb8000813e1284b17ad00258de685988cf38b37d9e712c5c75c6985965967185965966d95d65db65865b69971a6c5ffdd2,0x3c521608f0a8514ef0b9653785c00a3bc2a4338f0b8000010e0e768e5839de024fdced2526e7784d58e77809631aa0021c3ced1cb0f3bc049ff9da4a4fcef09ab3cef012ce354000096342a01446342e2c7da1517c4685f1eda1512c6335b6575d75d76d75d75d76d95d765b6575db6576d96c5ffd9a,0xf1c878c40099f1c3700c151c3701345b91e00e8b1c370134bb91e01837b91e09b1ddb7012c68b408808e1b809a8dc8f00c1edc8f04d8fedb8096745a074a6e4782703f6dc04b7a2d186dfb6e0261d1690843bbe012c6875b65965a5546d965a5546d969551b69551c5127e0905deeda,0x1e411f1ca34e3a2e0267c73dc0305473dc1363bb7e003a2c73dc1381bb7e0186dbb7e0210677fc270e66812c68f40004cf8e1f8060a8e1f808673c9709634aa03a2c70fc04351e4b84b5a5502b80f25c260d2a8840ddb7012c68d5b5d75d66196d965a5956d969655b69655c59471c7c5feeda,0x1e49013c87608f0e82643789c0301b789c04200f0b8001294747c0430ae7f8056bae7f8210376fc4e1cdd0258d32804a55d1f010c339fe015af39fe0840fdbf138f37409674ca0002191f0fc4b1a6d015b4f87e25ed36810ce391e12c6975b6575d65d86d75d65d86d969759b69759c6166da705ffeda,0xf28904ebc9e25e4b025e2b0019bc460831de270036788c10653c4e00322dd1d013873d48611cf709634fa0e5e230419af13800c8e747404e3cf52184f3dc259d3e81934e8e809cf9ea430be7b84b7a7d00258e1a808641c3712c69d5b6595d65976d95d65976d75965db6985dc69871a6c5fffda,0x1e6189d0f1bbcb30e0e82c7f478dc7171d0787072764ae3c6e4c68e83c3e393a1c68727e1c1c759588f1b98063a0f110e4e871d1c9f87371d44c98e4fc3fb8ea8ac7794e35b8ef0e0e2ecc2c78dce791d0789472743900e4fc3b38ea2658727e209c75456bbca71b9c7787171746060e4fc4738ea8b07794e3d38ef0e8e2ea3b1de54ca4e3bc4038ba72a1de78ac7734e3638bf0e0e26cd9478dd0ef1d078a072743918e4fc3cb8ea2664727e215c754573bca71c5c7787271746078e4fc48b8ea8b17794e3eb8ef0eae2ea3b5de54caae3bc40b8ba72a5de78acf734e36b8bf0e1e268e851c9f89d71d5168ef29c8971de1e1c5d4783bca9985c778847174e563bcf15bee69c70717e1c7c4d4963bcac0e5c778907174e743bcf161ee69c7c717e1d3c4d4d80ef3c767b9a9951c5f880f134e547b9f83b8671b3c4f12c711645965966169165966169165985a45985a46167d891def76a,0xf34c4e878ffe6187074363fa3c7e38b8e87c38395b2571e3f2634743e1f1cad4563c0a71a1caf4ac478fcc031d0f88872b515ef029c7472bc8eb7815326395e394ef03c563bda87071b66163c7e73c8e87c4a395a8b27814e40395e4773c0a9961caf1caa781e2b5ded438b8da92a7815818395e39ccf03c583bda87471b535f3c0f1d8ef6a201c6d3950ef7e0ee99c6c71bc4b1c5521de3c6e10e0e52887c729438d0e53c3838fa2221ca50e3a394f0e6e3e89931ca787f71f438d6e3f89678ca2251ca50e40394f0ece3e89961ca788271f438dce3f896f8ca3030729e239c7d0e3d38fe261e3289949c7f13cf19583b965953c6712c713645965964967d75d76577d75d95df5d95df6577d97d1ff76a]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_27 : d7_27.all (test 7 index8 978) = true := by decide +kernel
end BorsukLow.Thin

namespace BorsukLow.Thin
def d7_28 : List Nat := [0x79c62743c8e13cd68fe8f23c563c3a495c791e3a1e1d0e523c3f158f0692b11e47924787439c0f0fc57bc1a26b8787e3ade0d0e53bc1f83be60e791e3f870745438b8e8bc38396a2634745e1f1cb50e34396e25ae428c031d1788872d438e8e5b898390a264c72dc4f1c8560ef59654721c4b1c6d21de3c7f0e1e8a87173d17870f2d44c69e8bc3e796a1c68f2dc4b9c8518067a2f111e5a871d3cb713172144c99e5b89eb90ac3deb2caae4389678da00004b7c7d00261e3e813cf1f583bc65953c7f12c7175f6d65964d67d65964d671861a61c61a61c6987da709fff6a,0x44e8793c979cd1fd1e4f12571e4f00300c791c00c1e0b073c8f238018bc160013072d409e396ac1e032ca8e5b88778f2380193c160013172d409eb96ac3e032caae5b8009a396a0501cb563f01965872dc004c3ca50279e5285953ca712c71d5c69a59651671a59651671659459b65b65b6d97db6c5fffea,0xf3cc4e8795cc1e5302634793c0300c793c00c1e1b073c8f278018bc36034786c0278e8a85951d1712c72b48778f2780193c36035786c027ae8a85955d1712cf2b41c3c36014074542cb0e8b896f95a0531d150b323a2e261e568012c7275b6596565566d96565566d959559b59559c71a7dc705ffffa,0xf40d823cfa258f3e9608f2a8963caa5883caa270f2a9608f268963c9a58e3caa288f2a960ef26897bc9a589bc9a276f269608f228963c8a5943caa2a0f2a9614f268993c9a58b3c9a27cf26960af22896bc8a5913c9a294f269610f228983c8a58a3c8a278f229608f1e8963c7a258e86acd1e5515c7954b0d79344d5e4d2c65e4d1417934b0679144b9e452c95e4d14d7934b0979144c5e452c55e4513d7914b04f8f44b3e3d12cf435662f268acbc9a5863c8a268f229630f228a03c8a582fc7a25bf1e896fa1ab247914531e452c23e3d130f8f44c3d0d58a7c7a279f1e89e7a1ab0478d44b1e3512c7415c61861859671861859671861659c61659c5967dd7c9ffffe,0x7a261c1e852490f43c383cfa7081e878ac79f49423cfe4bf0f43c743cfa4b01e7f1c9879fc87079d57e83d0f248f3e92fc79fc7351e7f21cde754d58f3f90fef3aa2ede752526f3bc383cdae6a1e8796079f499c3cfe3a20f3f90ecf3aa6e879fc88279d517cf3a929679de1c5e6d6180f3f911cf3aa329e752544f3bc3a3cda90679d496f3cef100f369cb679de2f1e6d2528f37c383ccb0e01e8799c79f49ba3cfe3a98f3f90f2f3aa72479fc88579d5182f3a929979de1c9e6d61f8f3f9122f3aa335e75254af3bc3abcda90979d4970bcef102f369cb979de2f5e6d252af37c387ccaeb51e7f2275e7546cbcea4ac5e7787879b522af3a92ed79de211e6d398af3bc603cda4a61e6f871f9952a2f3a932979de241e6d3a02f3bc663cda4a91e6f874f99536cbcef210f3692e079be203e653970f37c5e7cca4a53e678707975f5d75d75d77d75d75d77d75d75df5d75df5d77d77d1fffff]
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem t7_28 : d7_28.all (test 7 index8 978) = true := by decide +kernel
end BorsukLow.Thin

/- For GearoidDC. The certificate for each row calls the same uncompressed
   arithmetic verifier as the full classification. No encoding properties
   are assumed. A successful check alone yields the mathematical step. -/
namespace BorsukLow
namespace Thin

theorem block {r p n : ℕ} {L xs : List ℕ}
    (tab : entries p 0 L = true) (len : L.length = n)
    (t : xs.all (test r p n) = true) : AllSteps r L (xs.map key) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at t
    obtain ⟨head,tail⟩ := t
    unfold test at head
    exact .cons (pure_sound tab len head) (ih tail)

theorem join {r : ℕ} {L A B : List ℕ}
    (a : AllSteps r L A) (b : AllSteps r L B) : AllSteps r L (A ++ B) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

end Thin
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem steps1 : AllSteps 1 words2 words1 := by
  exact Thin.block index2_ok size2 Thin.t1_0
theorem classified2 : Classified 2 words2 :=
  classify_succ classified1 steps1.get

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem steps2 : AllSteps 2 words3 words2 := by
  exact Thin.block index3_ok size3 Thin.t2_0
theorem classified3 : Classified 3 words3 :=
  classify_succ classified2 steps2.get

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem steps3 : AllSteps 3 words4 words3 := by
  exact Thin.block index4_ok size4 Thin.t3_0
theorem classified4 : Classified 4 words4 :=
  classify_succ classified3 steps3.get

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem steps4 : AllSteps 4 words5 words4 := by
  exact Thin.block index5_ok size5 Thin.t4_0
theorem classified5 : Classified 5 words5 :=
  classify_succ classified4 steps4.get

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem steps5 : AllSteps 5 words6 words5 := by
  exact Thin.join (Thin.block index6_ok size6 Thin.t5_0) (
    Thin.block index6_ok size6 Thin.t5_1)
theorem classified6 : Classified 6 words6 :=
  classify_succ classified5 steps5.get

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem steps6 : AllSteps 6 words7 words6 := by
  exact Thin.join (Thin.block index7_ok size7 Thin.t6_0) (
    Thin.join (Thin.block index7_ok size7 Thin.t6_1) (
    Thin.join (Thin.block index7_ok size7 Thin.t6_2) (
    Thin.join (Thin.block index7_ok size7 Thin.t6_3) (
    Thin.join (Thin.block index7_ok size7 Thin.t6_4) (
    Thin.block index7_ok size7 Thin.t6_5)))))
theorem classified7 : Classified 7 words7 :=
  classify_succ classified6 steps6.get

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem steps7 : AllSteps 7 words8 words7 := by
  exact Thin.join (Thin.block index8_ok size8 Thin.t7_0) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_1) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_2) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_3) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_4) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_5) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_6) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_7) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_8) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_9) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_10) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_11) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_12) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_13) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_14) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_15) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_16) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_17) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_18) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_19) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_20) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_21) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_22) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_23) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_24) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_25) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_26) (
    Thin.join (Thin.block index8_ok size8 Thin.t7_27) (
    Thin.block index8_ok size8 Thin.t7_28))))))))))))))))))))))))))))
theorem classified8 : Classified 8 words8 :=
  classify_succ classified7 steps7.get
end BorsukLow

/- Single coloring per extremal basis. Prepared for GearoidDC. -/
namespace BorsukLow.Pure

def gap (r w : Nat) : Int :=
  tot r (fun i => tot r (mat r w i)) - (4*(r:Int)-2)

def alt (r w m : Nat) (i : Fin r) : Int :=
  gap r w + 2*(2 + tot r (fun j => if i = j then 0 else prof r m j) - tot r (mat r w i))

def stable (r w : Nat) (H : Fin r → Fin r → Int) (u : Nat) : Bool :=
  if u < r then true else
    allF r fun i =>
      (tot r (fun j => if (u-r).testBit j.val then H i j else 0) == 0) ||
        decide ((gap r w).natAbs ≤ (alt r w (u-r) i).natAbs)

def label : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | a, u :: us => (u,a%8) :: label (a >>> 3) us

def valid (r : Nat) (f : Nat → Nat → Int) (l : List (Nat × Nat)) : Bool :=
  l.all fun x => decide (x.2 < r) &&
    l.all fun y => (x.2 != y.2) || (f x.1 y.1 != 0)

def tri (i : Nat) := i*(i+1)/2

def unpack (r z : Nat) (i j : Fin r) : Int :=
  let b := (z >>> 8) % 16
  let k := tri (max i.val j.val) + min i.val j.val
  Int.ofNat ((z >>> (12+b*k)) % (2^b)) - Int.ofNat (2^(b-1))

def thin (r w z : Nat) : Bool :=
  let H := unpack r z
  let d := Int.ofNat (z%256)
  let a := z >>> (12+((z >>> 8) % 16)*tri r)
  (decide (r ≤ 8) && invCheck r w d H) &&
    valid r (dot r w d H) (label a ((active r d H).filter (stable r w H)))

def thinBatch (r : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | w :: ws, z :: zs => thin r w z && thinBatch r ws zs
  | _,_ => false

end BorsukLow.Pure

namespace BorsukLow
open Matrix
open scoped Classical
variable {r w : ℕ} {V : Type} [Fintype V] {A : Matrix V V ℝ} {p : Fin r → V}

theorem ptot (r : ℕ) (f : Fin r → ℤ) : Pure.tot r f = tot r f := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Pure.tot,tot,ih]

theorem pall (r : ℕ) (f : Fin r → Bool) : Pure.allF r f = allF r f := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Pure.allF,allF,ih]

noncomputable def excess (A : Matrix V V ℝ) (p : Fin r → V) : ℝ :=
  (∑ i, ∑ j, A (p i) (p j)) - (4*(r:ℝ)-2)

def Best (A : Matrix V V ℝ) (p : Fin r → V) : Prop :=
  ∀ q : Fin r → V, (A.submatrix q q).PosDef → |excess A p| ≤ |excess A q|

omit [Fintype V] in
theorem gap_val (table : ∀ i j, A (p i) (p j) = (mat r w i j : ℝ)) :
    (Pure.gap r w : ℝ) = excess A p := by
  simp only [Pure.gap,ptot,tot_eq,excess,table]
  push_cast
  rfl

theorem updated_sum {α : Type} (p : Fin r → α) (i : Fin r) (x : α) (f : α → ℝ) :
    (∑ j, f (Function.update p i x j)) =
      (∑ j, f (p j)) + (f x - f (p i)) := by
  have E (j : Fin r) : f (Function.update p i x j) =
      f (p j) + (if i = j then f x - f (p i) else 0) := by
    by_cases h : i = j
    · subst j; simp
    · simp [h,Function.update_of_ne (Ne.symm h)]
  simp [E,Finset.sum_add_distrib]

theorem alt_val (ps : A.PosSemidef) (diag : ∀ i, A i i = 2)
    (table : ∀ i j, A (p i) (p j) = (mat r w i j : ℝ))
    {x : V} {u : ℕ} (hu : r ≤ u)
    (vx : ∀ i, A (p i) x = (column r w u i : ℝ)) (i : Fin r) :
    (Pure.alt r w (u-r) i : ℝ) = excess A (Function.update p i x) := by
  let q := Function.update p i x
  have sym (x y : V) : A x y = A y x := by simpa using ps.isHermitian.apply y x
  have a : (∑ j, A (p i) (p j)) = (Pure.tot r (Pure.mat r w i) : ℝ) := by
    simp only [table,ptot,tot_eq]
    push_cast
    rfl
  have b : (∑ j, A (p j) x) = (Pure.tot r (fun j => if i = j then 0 else Pure.prof r (u-r) j) : ℝ)
      + A (p i) x := by
    have eq (j : Fin r) : A (p j) x =
        ((if i = j then 0 else Pure.prof r (u-r) j : ℤ) : ℝ) +
          (if i = j then A (p i) x else 0) := by
      by_cases h : i = j
      · subst j; simp
      simp only [if_neg h,add_zero,vx,column,dif_neg (not_lt.mpr hu)]
      rfl
    conv_lhs => arg 2; ext j; rw [eq j]
    rw [Finset.sum_add_distrib,ptot,tot_eq,Int.cast_sum]
    simp
  have t := updated_sum p i x (fun y => ∑ j, A y (q j))
  have g (y : V) : (∑ j, A y (q j)) = (∑ j, A y (p j)) + (A y x - A y (p i)) :=
    updated_sum p i x (fun z => A y z)
  have f : (∑ j, A x (p j)) = (∑ j, A (p j) x) :=
    Finset.sum_congr rfl fun j _ => sym _ _
  have f' : (∑ j, A (p j) (p i)) = (∑ j, A (p i) (p j)) :=
    Finset.sum_congr rfl fun j _ => sym _ _
  conv_rhs at t => simp only [g,Finset.sum_add_distrib,Finset.sum_sub_distrib,f,f',diag,sym x (p i)]
  change _ = excess A q
  rw [Pure.alt]
  push_cast
  rw [gap_val table]
  unfold excess
  change (∑ j, ∑ k, A (q j) (q k)) = _ at t
  rw [t,b,a]
  ring

theorem label_covers {n a : ℕ} {l : List ℕ} (h : n ∈ l) :
    ∃ b, (n,b) ∈ Pure.label a l := by
  induction l generalizing a with
  | nil => simp at h
  | cons u us ih =>
    rw [Pure.label]
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨_,List.mem_cons_self⟩
    obtain ⟨b,hb⟩ := ih (a := a >>> 3) e
    exact ⟨b,List.mem_cons_of_mem _ hb⟩

omit [Fintype V] in
theorem valid_color {l : List ℕ} {a : ℕ} {g : ℕ → ℕ → ℤ}
    (ok : Pure.valid r g (Pure.label a l) = true)
    (f : V → ℕ) (mem : ∀ i, f i ∈ l) :
    ∃ c : V → Fin r, ∀ i j, g (f i) (f j) = 0 → c i ≠ c j := by
  choose b hb using fun i => label_covers (a := a) (mem i)
  simp only [Pure.valid,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne] at ok
  refine ⟨fun i => ⟨b i,(ok _ (hb i)).1⟩,fun i j e h => ?_⟩
  exact ((ok _ (hb i)).2 _ (hb j)).elim (fun ne => ne (congrArg Fin.val h)) (fun ne => ne e)

end BorsukLow

/- Basis exchange for the positive case of @Antimony67's reduction.
  The integer coordinate computation follows BorsukLow.scale.  In each
  nonzero coordinate the change of basis is injective, so the new Gram
  matrix is positive definite by congruence. Prepared by Codex for GearoidDC. -/
namespace BorsukLow
open Matrix
open scoped Classical
variable {r w : ℕ} {V : Type} [Fintype V] {A : Matrix V V ℝ} {p : Fin r → V}

omit [Fintype V] in
private theorem exchange_pos (good : (A.submatrix p p).PosDef) (ps : A.PosSemidef)
    (x : V) (c : Fin r → ℝ) (hc : (A.submatrix id p) *ᵥ c = A.col x)
    (i : Fin r) (ne : c i ≠ 0) :
    (A.submatrix (Function.update p i x) (Function.update p i x)).PosDef := by
  let q := Function.update p i x
  let P : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun l j => if j = i then c l else if l = j then 1 else 0
  have act (z : Fin r → ℝ) (l : Fin r) :
      (P *ᵥ z) l = z l + (c l - (if l = i then 1 else 0)) * z i := by
    have entry (j) : P l j = (if l = j then 1 else 0) +
        (if j = i then c l - (if l = i then 1 else 0) else 0) := by
      by_cases ji : j = i <;> simp [P,ji]
    simp [Matrix.mulVec,dotProduct,entry,add_mul,Finset.sum_add_distrib,ite_mul]
  have hinj : Function.Injective P.mulVec := by
    intro z y he
    have row := congrFun he i
    rw [act,act,if_pos rfl] at row
    have eq : z i = y i := by
      apply mul_left_cancel₀ ne
      linear_combination row
    funext j
    have hh := congrFun he j
    rw [act,act,eq] at hh
    exact add_right_cancel hh
  have right (a : Fin r → V) : A.submatrix a p * P = A.submatrix a q := by
    ext l j
    by_cases h : j = i
    · subst j
      simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,P,q] using congrFun hc (a l)
    simp [Matrix.mul_apply,P,q,h,Function.update_of_ne,mul_ite]
  have sym (x y : V) : A x y = A y x := by simpa using ps.isHermitian.apply y x
  have left : Pᵀ * A.submatrix p p = A.submatrix q p := by
    have eq := congrArg Matrix.transpose (right p)
    have tr (a b : Fin r → V) : (A.submatrix a b)ᵀ = A.submatrix b a :=
      Matrix.ext fun i j => sym _ _
    rwa [Matrix.transpose_mul,tr,tr] at eq
  have fact : A.submatrix q q = Pᵀ * A.submatrix p p * P := by rw [left,right]
  change (A.submatrix q q).PosDef
  rw [fact]
  simpa using good.conjTranspose_mul_mul_same hinj

theorem swap_good (good : (A.submatrix p p).PosDef) (hr : A.rank = r)
    (ps : A.PosSemidef) (table : ∀ i j, A (p i) (p j) = (mat r w i j : ℝ))
    {d : ℤ} {H : Fin r → Fin r → ℤ} (inv : Inverse r w d H)
    {x : V} {u : ℕ} (hu : r ≤ u) (vx : ∀ i, A (p i) x = (column r w u i : ℝ))
    (i : Fin r) (nz : tot r (fun j => if (u-r).testBit j.val then H i j else 0) ≠ 0) :
    (A.submatrix (Function.update p i x) (Function.update p i x)).PosDef := by
  simp only [column,dif_neg (not_lt.mpr hu)] at vx
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => H i j
  let M := A.submatrix p p
  have bm : B * M = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, B, M, submatrix_apply,table,Matrix.of_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    have eq := congrArg (Int.cast : ℤ → ℝ) (inv.2 i j)
    push_cast at eq
    simpa [mul_ite] using eq
  obtain ⟨c,hc⟩ := coordinates good hr x
  have mult : M *ᵥ c = fun i => (prof r (u-r) i : ℝ) :=
    funext fun i => (congrFun hc (p i)).trans (vx i)
  have bvec : B *ᵥ (fun i => (prof r (u-r) i : ℝ)) = (d : ℝ) • c := by
    rw [← mult, Matrix.mulVec_mulVec,bm,Matrix.smul_mulVec,Matrix.one_mulVec]
  apply exchange_pos good ps x c hc i
  intro zero
  apply nz
  apply Int.cast_injective (α := ℝ)
  rw [tot_eq]
  have eq := congrFun bvec i
  simp only [B,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,zero,smul_eq_mul,mul_zero] at eq
  push_cast
  refine Eq.trans ?_ eq
  refine Finset.sum_congr rfl fun j _ => ?_
  cases e : (u-r).testBit j.val <;> simp [prof,e]

end BorsukLow

namespace BorsukLow
open Matrix
open scoped Classical
variable {r w : ℕ} {V : Type} [Fintype V] {A : Matrix V V ℝ} {p : Fin r → V}

theorem stable_of_best (good : (A.submatrix p p).PosDef) (hr : A.rank = r)
    (ps : A.PosSemidef) (diag : ∀ i, A i i = 2)
    (table : ∀ i j, A (p i) (p j) = (mat r w i j : ℝ))
    {d : ℤ} {H : Fin r → Fin r → ℤ} (inv : Inverse r w d H)
    (best : Best A p) {x : V} {u : ℕ}
    (vx : ∀ i, A (p i) x = (column r w u i : ℝ)) : Pure.stable r w H u = true := by
  unfold Pure.stable
  split
  · rfl
  next hn =>
    simp only [pall,allF_iff,Bool.or_eq_true,beq_iff_eq,ptot,decide_eq_true_eq]
    intro i
    by_cases h : tot r (fun j => if (u-r).testBit j.val then H i j else 0) = 0
    · exact Or.inl h
    right
    have comp := best _ (swap_good good hr ps table inv (not_lt.mp hn) vx i h)
    rw [← gap_val table,← alt_val ps diag table (not_lt.mp hn) vx i] at comp
    have e : |Pure.gap r w| ≤ |Pure.alt r w (u-r) i| := by exact_mod_cast comp
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,Int.natCast_natAbs]
    exact e

def Fine (r w : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ), A.PosSemidef →
    (∀ i, A i i = 2) → (∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) →
    ∀ p : Fin r → V, (A.submatrix p p).PosDef → A.rank = r →
    (∀ i j, A (p i) (p j) = (mat r w i j : ℝ)) → Best A p →
    ∃ c : V → Fin r, ∀ i j, A i j = 0 → c i ≠ c j

set_option maxRecDepth 32000 in
def dpack (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,a => f a + 16777216 * dpack f n (a+1)

def dunit (i j u : ℕ) : ℤ := if u.testBit i && u.testBit j then 1 else 0
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem dmask_ok (i j : Fin 8) :
    Int.ofNat (Pure.dmask i.val &&& Pure.dmask j.val) = dpack (dunit i.val j.val) 256 0 := by
  revert i j
  decide +kernel
set_option maxRecDepth 32000 in
theorem doffset_ok : Pure.doffset = dpack (fun _ => 8388608) 256 0 := by decide +kernel

theorem dpack_nth (f : ℕ → ℤ) (hf : ∀ u, 0 ≤ f u ∧ f u < 16777216)
    (n a u : ℕ) (hu : u < n) :
    (dpack f n a / 16777216^u) % 16777216 = f (a+u) := by
  induction n generalizing a u with
  | zero => omega
  | succ n ih =>
    cases u with
    | zero =>
      rw [pow_zero,Int.ediv_one,dpack,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (hf a).1 (hf a).2,Nat.add_zero]
    | succ u =>
      rw [pow_succ',← Int.ediv_ediv_of_nonneg (by decide : (0:ℤ) ≤ 16777216),
        dpack,Int.add_mul_ediv_left _ _ (by decide),Int.ediv_eq_zero_of_lt (hf a).1 (hf a).2,
        zero_add,ih (a+1) u (by omega),show a+1+u = a+u.succ by omega]

theorem dpack_linear (r : ℕ) (H : Fin r → Fin r → ℤ) (n a : ℕ) :
    dpack (fun _ => 8388608) n a +
      (∑ i, ∑ j, H i j * dpack (dunit i.val j.val) n a) =
      dpack (fun u => 8388608 + fastAdj r H u u) n a := by
  induction n generalizing a with
  | zero => simp [dpack]
  | succ n ih =>
    have e : fastAdj r H a a = ∑ i, ∑ j, H i j * dunit i.val j.val a := by
      simp only [fastAdj,tot_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : a.testBit i.val
      · simp [dunit,h]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases q : a.testBit j.val <;> simp [dunit,h,q]
    simp only [dpack,← ih,e,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm _ (16777216:ℤ)]
    ring

theorem doffset_bound (r z u : ℕ) (hr : r ≤ 8) :
    0 ≤ 8388608 + fastAdj r (Pure.unpack r z) u u ∧
    8388608 + fastAdj r (Pure.unpack r z) u u < 16777216 := by
  have sm (f : Fin r → ℤ) (b : ℤ) (hb : 0 ≤ b) (h : ∀ i, |f i| ≤ b) :
      |tot r f| ≤ 8*b := by
    rw [tot_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hr' : (r:ℤ) ≤ 8 := by exact_mod_cast hr
    refine le_trans (Finset.sum_le_sum (g := fun _ => b) (fun i _ => h i)) ?_
    simpa using mul_le_mul_of_nonneg_right hr' hb
  have e : |fastAdj r (Pure.unpack r z) u u| ≤ 8*(8*32768) := by
    apply sm _ _ (by decide)
    intro i
    split
    · apply sm _ _ (by decide)
      intro j
      split
      · unfold Pure.unpack
        dsimp only
        rw [abs_le]
        have e₁ : 2^((z >>> 8)%16) ≤ 32768 :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (show (z >>> 8)%16 ≤ 15 by omega)
        have e₂ : 2^((z >>> 8)%16-1) ≤ 32768 :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (show (z >>> 8)%16-1 ≤ 15 by omega)
        have mm (a : ℕ) : a%2^((z >>> 8)%16) < 32768 :=
          lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) e₁
        have aux (a b : ℕ) (ha : a < 32768) (hb : b ≤ 32768) :
            -(32768:ℤ) ≤ (a:ℤ)-b ∧ (a:ℤ)-b ≤ 32768 := by omega
        exact aux _ _ (mm _) e₂
      · decide
    · decide
  rw [abs_le] at e
  omega

theorem dactive_ok (r z : ℕ) (d : ℤ) (hr : r ≤ 8) :
    Pure.active r d (Pure.unpack r z) = active r d (Pure.unpack r z) := by
  let H := Pure.unpack r z
  have v : Pure.dvals r H = dpack (fun u => 8388608 + fastAdj r H u u) 256 0 := by
    rw [← dpack_linear]
    simp only [Pure.dvals,ptot,tot_eq,doffset_ok]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (H i j * ·) (dmask_ok ⟨i.val,lt_of_lt_of_le i.isLt hr⟩ ⟨j.val,lt_of_lt_of_le j.isLt hr⟩)
  have f : (List.range (2^r)).filter (fun u => Pure.dtest r d H u) =
      (List.range (2^r)).filter (fun u => fastAdj r H u u == 2*d) := by
    apply List.filter_congr
    intro u hu
    have hu' : u < 256 := lt_of_lt_of_le (List.mem_range.mp hu)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    rw [Pure.dtest,v,dpack_nth _ (fun t => doffset_bound r z t hr) _ _ _ hu',Nat.zero_add]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,add_right_inj]
  exact congrArg (fun l : List ℕ => List.range r ++ l.map (r+·)) f

theorem thin_fine {z : ℕ} (h : Pure.thin r w z = true) : Fine r w := by
  intro V _ A ps diag off p good hr table best
  let d : ℤ := Int.ofNat (z%256)
  let H := Pure.unpack r z
  unfold Pure.thin at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨inv,ok⟩ := h
  rw [Bool.and_eq_true,decide_eq_true_eq] at inv
  obtain ⟨hr8,inv⟩ := inv
  have inv' : Inverse r w d H := by
    apply inverse_of
    simp only [Pure.invCheck,pall,ptot] at inv
    exact inv
  have ad : Pure.fastAdj = fastAdj := by
    funext a b c e
    simp only [Pure.fastAdj,fastAdj,ptot]
  have agree : Pure.dot = dot := by
    funext a b c e f g
    simp only [Pure.dot,dot,ad]
    rfl
  have ac : Pure.active r d H = active r d H := dactive_ok r z d hr8
  rw [agree,ac] at ok
  choose f limit basis entry using profile off table
  have eq (i j : V) := scale good hr ps table inv' (basis i) (basis j) (entry i) (entry j)
  have covers (i : V) : f i ∈ (active r d H).filter (Pure.stable r w H) := by
    refine List.mem_filter.mpr ⟨?_,stable_of_best good hr ps diag table inv' best (entry i)⟩
    rw [active, List.mem_append]
    by_cases h : f i < r
    · exact Or.inl (List.mem_range.mpr h)
    right
    have e := eq i i
    simp only [dot,dif_neg h,diag] at e
    refine List.mem_map.mpr ⟨f i-r,List.mem_filter.mpr ⟨List.mem_range.mpr (by have := limit i; omega),?_⟩,by omega⟩
    rw [beq_iff_eq]
    apply Int.cast_injective (α := ℝ)
    push_cast; rw [e,mul_comm]
  obtain ⟨c,hc⟩ := valid_color ok f covers
  refine ⟨c,fun i j h => hc i j ?_⟩
  apply Int.cast_injective (α := ℝ)
  change (dot r w d H (f i) (f j) : ℝ) = ((0:ℤ):ℝ)
  rw [eq,h,mul_zero,Int.cast_zero]

def Every (r : ℕ) (L : List ℕ) : Prop := ∀ w ∈ L, Fine r w

theorem batch_ok {L Z : List ℕ} (h : Pure.thinBatch r L Z = true) : Every r L := by
  intro w mem
  induction L generalizing Z with
  | nil => simp at mem
  | cons u us ih =>
    cases Z with
    | nil => simp [Pure.thinBatch] at h
    | cons z zs =>
      rw [Pure.thinBatch,Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with rfl|e
      · exact thin_fine h.1
      exact ih h.2 e

theorem joint_ok {L Z : List ℕ} (h : Every r L) (g : Every r Z) : Every r (L ++ Z) :=
  fun w mem => (List.mem_append.mp mem).elim (h w) (g w)

theorem extremal {L : List ℕ} (prev : Classified r L) (h : Every r L) : GramTables r := by
  intro V _ A ps diag off b gb hr
  let S := Finset.univ.filter fun q : Fin r → V => (A.submatrix q q).PosDef
  obtain ⟨p,hp,mi⟩ := S.exists_min_image (fun q => |excess A q|)
    (show S.Nonempty from ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,gb⟩⟩)
  have good := (Finset.mem_filter.mp hp).2
  have inj : Function.Injective p := by
    intro i j e
    have hh : Function.Injective (A.submatrix p p).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr good.isUnit
    apply (Matrix.mulVec_injective_iff.mp hh).injective
    funext a
    simp [Matrix.col, e]
  obtain ⟨w,mem,σ,t⟩ := prev (A.submatrix p p) good (fun i => diag _) (fun i j ne =>
    off _ _ (inj.ne ne))
  apply h w mem V A ps diag off (p ∘ σ) (good.submatrix σ.injective) hr t
  have e : excess A (p ∘ σ) = excess A p := by
    unfold excess
    simp only [Function.comp_apply]
    have t' (i : Fin r) : (∑ j, A (p i) (p (σ j))) = ∑ j, A (p i) (p j) :=
      Equiv.sum_comp σ (fun j => A (p i) (p j))
    simp only [t']
    rw [Equiv.sum_comp σ (fun i => ∑ j, A (p i) (p j))]
  intro q hq
  rw [e]
  exact mi q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)

end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData0_0 : Pure.thinBatch 1 [0] [0x3202] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData1_0 : Pure.thinBatch 2 [0,1] [0x23b202,0x19e303] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData2_0 : Pure.thinBatch 3 [0,2,6,7] [0x88ebb202,0x41c86b8c406,0x208c66b9b404,0x3b7df304] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData3_0 : Pure.thinBatch 4 [0,8,24,56,18] [0x688eaebb202,0x442c886b88b8c406,0x2211c866a88b9b404,0x3088c666a99a9a402,0x82347347a6303] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData3_1 : Pure.thinBatch 4 [26,42,58,62,63] [0x8208ea54c75cae405,0x907b8fc7a7304,0x8e656c97c9c405,0x2402346f37ae302,0xc777c77c7c405] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData4_0 : Pure.thinBatch 5 [0,64,192,448,136] [0x11a23aaeaebb202,0x3443c8886b888b88b8c406,0x1a21ac8866a888a88b9b404,0x610d1c86669888a99a9a402,0x2211c8868c886b88c8c406] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData4_1 : Pure.thinBatch 5 [200,392,456,584,712] [0x1108f2905231072ab08629c50a,0x8844720a54310833338661850c,0x4c221728a5228e732b3a5698504,0x4885dc8fc8f49a7304,0x48908f1905331093ab08625850a] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData4_2 : Pure.thinBatch 5 [968,344,728,856,984] [0x6c221718a53292942b395654504,0x1105044628c72b0e62ab19d679506,0xd22423a46f46ec9ae302,0x44618c93b1263aaf8d635506,0x4044620c6329073a9295675504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData4_3 : Pure.thinBatch 5 [338,466,978,410,730] [0x820e60d83710643306e21950c,0x24104666d536af63eb27e255506,0x20465ad6b6b17c6b17d635506,0x12202208d9559d955d95d9d404,0x224020d6326b2b26b28e65698504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData4_4 : Pure.thinBatch 5 [986,874,1002,1018,1022] [0xd2041d7667da65c86cad404,0x920e1ce83b0e83b107561850a,0x461ce63aaf8beb17d635506,0x1241d9656d656ca8dac404,0x248008c8866c866c66dbd404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData4_5 : Pure.thinBatch 5 [1023] [0xd7777d777d77d7d406] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_0 : Pure.thinBatch 6 [0,1024,3072,7168,2112] [0xb1a23aabaaeaebb202,0x4688c88886b8888b888b88b8c406,0x11a223c88866a8888a888a88b9b404,0xc5888c88666988889888a99a9a402,0x1a21ac88868c8886b888b88c8c406] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_1 : Pure.thinBatch 6 [3136,6208,7232,14400,17472] [0x34435ca420a4621072ab0842b08629c50a,0x1a21a3c8414a86210832d0843338661850c,0x616117ca414a4520e73250842b3a5698504,0x610d11c8294a8521083ad39c2d385a14506,0xda21f7247e48f49349a7304] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_2 : Pure.thinBatch 6 [19520,23616,5312,12480,13504] [0xda4435c6420a6621093ab0842b08625850a,0xc3196117c6414a6521294250842b395654504,0x1321178a418e5620e62a70842b19d679506,0x650688c86688c8866b988b88b9b404,0x106e044358a318e551ce732728ce719ca56502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_3 : Pure.thinBatch 6 [19648,21696,23744,29888,28096] [0x41368b6894046469237a46ec92c9ae302,0x400b48c61178641927621263a70842af8d635506,0x29921a388418c6521073a508429295675504,0x160443586319275252742727c66f8ca12502,0x688c86866c8666a899a99bab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_4 : Pure.thinBatch 6 [4232,5256,7304,9352,11400] [0xc844691c9a47348f49a6303,0x40a0728265e052a8206e0b1d817b209aa83260f,0x313a5a8426329a65d452489d6dc91d71b9a69aaa2a603,0x228159836106e21064330836d08621950c,0x218691442399b60a6d5f063eb093e7086255506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_5 : Pure.thinBatch 6 [13448,15496,27784,31880,6344] [0x1220a07281a5e06aa8206e0b2381db208ea82c60f,0x6d068847299a5d46a479d6de9239219a68ea924603,0x41642396b60d6d6307c6b08be7085635506,0x20c223269a5da6a48a38629238a19a38e48a4603,0x902422111ab49686728d3a2cf6aed4972da507] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_6 : Pure.thinBatch 6 [10440,13512,14536,19656,21704] [0xda25a211d95859d9855d895a88d9d404,0x2082111aa396e56a4e5a2d17b6d19da9c507,0x340c4423a9296a9520f6bad39b6937da14503,0x691281558ca0d656506b2907325085698504,0x22111a6497266a525b2cf7aecf95a5a507] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_7 : Pure.thinBatch 6 [23752,27848,31944,9608,11656] [0x606429a9516a4524f6b28e6ae93a5ada503,0x8d940ad76867da865c886a88cad404,0x502815a7316c752517ba928be928d254503,0x618650442b87887c8668b887b98b8b404,0x4482111cb31a7669cb43ad19bed48f276507] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_8 : Pure.thinBatch 6 [22920,23944,25992,28040,32136] [0x3489088e88558e8558c886eb8e8c406,0x40442e8a554a8778a776baabac402,0x30885653a737624c64a4f7c2727cdf2502,0x4111c5326d66a4b74acf8bed17da36507,0x40442e86556a8778a998ba9b9a402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_9 : Pure.thinBatch 6 [28104,26184,28232,32328,14024] [0xc48815473a2f86a8b62a8e7b6929d276503,0x24885873a10761d083b1083ab08561850a,0x124a4885873a0c755f08beb08be7085635506,0x688587398c74a118c2518c2728ce32502,0x38a44885ac296c5694c5aad39ce929d276503] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_10 : Pure.thinBatch 6 [28360,30408,32456,11608,14680] [0x1240ad96856d6856c8a8a88dac404,0x111a63972769d25bad18becf8da36507,0x26815a9316a651cf6ba929c69395a74503,0x221a2c2088ba9765ca664b765a9abbe402,0x25241b641447ad39ea6bc6bdbaf302] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_11 : Pure.thinBatch 6 [27992,32088,28376,30424,32472] [0x320a088b67978ca686b776a89a9b402,0x3242042e88555ca675c765cabcbe403,0x2489211c88866c8866c866a88dbd404,0xd9088c666a8b9967b967a78b9a402,0x240088c88666a8877a877a99bab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_12 : Pure.thinBatch 6 [31576,32600,10578,11602,15698] [0x804476dbbdbafd6f49a6302,0x3642e88555c6697c967c9acac403,0x4d10110d30478e39e38fc73c7e7304,0x12010411c9b26c3d9ef7b2cf7cecf65a7c507,0x6d8408eb6565b7676a989b99a9b402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_13 : Pure.thinBatch 6 [21842,23890,32082,13778,24018] [0x12083c6c1b06f20d837505c3906ea1c50f,0x411c6d1a86d9ef93ecf5bed27ea56507,0x811c6b1ac6da2f8bed17c6d17da36507,0x91161c40a651eb5585e8555c969c99c9c403,0x90369328a369cdaa6da6d5368e5ba948ea94503] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_14 : Pure.thinBatch 6 [28114,32210,32722,32154,28378] [0x21a4c8208e55b85eb558c669c96c9c403,0x215186178db7eb4f47359ee302,0x408eb5555e5555ca9aca9cac403,0x148c268bc77777c9669c966c96c9c403,0x1241148c64d652326b2926b28d5dada503] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_15 : Pure.thinBatch 6 [32474,32730,30570,32618,32746] [0x424b40dc77678c9a65ca65c75cbe403,0x699041c97667c7667ca76c97cac403,0x8d77787d7787d787d87b8d406,0x11a739cb759ef8becf8bed17da36507,0x8240fada7db4f4b359ee302] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData5_16 : Pure.thinBatch 6 [32762,32766,32767] [0x12681c99656c9656c656cb9ebc403,0x492000469237a46f46f37f7302,0xe77777e7777e777e77e7e407] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_0 : Pure.thinBatch 7 [0,32768,98304,229376,66560] [0x1ac688eaabaabaaeaebb202,0x2c688c888886b88888b8888b888b88b8c406,0xb1a22cc888866a88888a8888a888a88b9b404,0xc2c688c888666988888988889888a99a9a402,0x11a223c888868c88886b8888b888b88c8c406] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_1 : Pure.thinBatch 7 [99328,197632,230400,459776,1082368] [0x11a223e5210829188420e55610842b0842b08629c50a,0x8c2318e421052a188421065a10842d0843338661850c,0xa23444e521052914841ce64a1084250842b3a5698504,0xa888d1e420a52a148421074e10842d39c2d385a14506,0x123444ee491f9247a49349349a7304] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_2 : Pure.thinBatch 7 [1147904,1278976,166912,396288,429056] [0x48da223e3210829988421275610842b0842b08625850a,0x82423444e3210529948425284a1084250842b395654504,0x7110d4c521063958841cc54e1084270842b19d679506,0x42c5688c886688c88866a8888b988b88b9b404,0x4da84688c520c63954839ce64610842728ce719ca56502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_3 : Pure.thinBatch 7 [920576,1149952,1215488,1281024,1477632] [0x22821589a223c418c642148420e75252842928429084e33504,0x29044688d248de92376492c92c9ae302,0x4d02da435210d4c3210649d88424c74e1084270842af8d635506,0xa074409111ac4210631948420e74a10842508429295675504,0x1b6228867242ad2ca204688c320c649d484a4e84610842727c66f8ca12502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_4 : Pure.thinBatch 7 [1416192,133184,165952,231488,395328] [0x971071c09421ac886866c8866698888a899a99bab402,0x1110d1c888688c88868c8886b888c88c8c406,0xca0cac9026405d014548102036816203a80ba7c08102c40995206471e,0x2ac7510e1c9326405ca14488901d36712203a70da1c0810264c9952854706,0x688688e420a542188420c8621083333843308621850c] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_5 : Pure.thinBatch 7 [428096,559168,624704,690240,755776] [0x1843443c90262e5d01448810203c8131d3a80d27c981327c0992205870c,0xc3443cc1b0841b88420c86610836d0842d08621950c,0x1369a21accdb0829b57c20c7d61093e708427086255506,0x368a0cac901a405d01a548102036816204680ea7c08102c408d5205871e,0x92368a31a05ac931a405ca1a487901d367922046910a1c0810264c8d52448706] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_6 : Pure.thinBatch 7 [952384,1673280,1804352,199744,396352] [0x30c643443c901a2e5d01a48810203c813234681027c9811a7c08d2204c70c,0xaab690481236a221acb5b0835b58c20f8d6108be708427085635506,0xd34aab4610d1c8d1a405cd1a4889023428922046890a1c081026468d22248706,0xd10d1d2c920590638a2068e42c81e6969e0820b28938b3460e,0x21a21ad208165a0838a20814430820714be5820be0830a38614] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_7 : Pure.thinBatch 7 [461888,592960,691264,724032,953408] [0x4038e4813213d2c91659062c91a69462479e71c9e5a249e8930a28604,0x11a21ad958859d98855d8895a888a88d9d404,0x229b6510d1d2872059c53492071642c82279a9e0820b229aca3860e,0xd65a56199a05ad2452059492882079a72c82699a8e0820a267ac828606,0x2816c813213d2871659c52881c71c6248a28209e58a69e29a492c604] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_8 : Pure.thinBatch 7 [1150016,1215552,1281088,1477696,1674304] [0x20703800893213ac650835959420d65210732508425085698504,0x36912d10d1d189205a463492091662c81e7969e0820b1e92c93460e,0x156466205dd24a2059442892079a62881c6968e0820a26a2cb34606,0x2d813213d189165a462882491c82479e81c9e57a49de924828604,0xa04113213d768867da8865c8886a888a88cad404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_9 : Pure.thinBatch 7 [1805376,333888,366656,563264,628800] [0x2653053d1c62059872892089e72882489e8e0820a248a8928606,0x2251298883443c520c72a188398a8521083ab19c2b386614506,0x813253516a6943443e2ca1468e42891a71662471e69a9e3a688e592fb2c602,0x4128168a842b878887c88668b8887a888b98b8b404,0x16936510d1e2c62068e63472059072c82299e9e0820b288b89ac60e] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_10 : Pure.thinBatch 7 [825408,890944,1251392,1284160,1382464] [0x1b282642e2061482063482059683092081cc20824be582f830614,0x35020ca2c3443e2c61468e62871a7167249229a29e3a648e58af9a4602,0x236910d1e888558e88558c8886b888eb8e8c406,0x2740028ad648a88e8a8554a88778a87769888baabac402,0x949e90ad0296aa0384476808b443c320c93a188498e8521083aaf8c2b185614506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_11 : Pure.thinBatch 7 [1415232,1513536,1611840,1677376,1808448] [0xd3090883443e14a1499a428726722a2472279a9dd8e88df72392c602,0xa648688e2081451482c82069a82882081cb269a0be982f82860c,0x122b84d71b0402554658c2a42b29d09cdd89418c94a0f7c230842727cdf2502,0x590d1e1462099a63492059c92c81e89e9e0820b227ac8ac60e,0x23808a88e868556a88778a89989888ba9b9a402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_12 : Pure.thinBatch 7 [1939520,826432,859200,1416256,1514560] [0x6cb443e1461499a62892672292491e8a29dd8e48df7a38a4602,0x560103443a2881c71c63491c59642481e79c9228a49e5a27a30604,0x8d8401283443c518c72a188398a6525093a719c27395e54502,0x40283443c528c72918a398a451ce62a719d273a5f1c502,0x3443c420c6321ca414a4520e73292942f5a5e98504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData6_13 : Pure.thinBatch 7 [1678400,1940544,571456] [0x436b053a1c72089e834a2059852881c79a8e0820a249a89ac606,0x882b443c318c93a18a498e6524e83a6f8c27194e54502,0x2209088244422088241110e34439c1f0841f88318c84e1083e929429285213504] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_0 : Pure.thinBatch 7 [636992,1685568,1816640,1623104,1688640] [0x30108c3213b2c71a6947347165907248a29209e5a229e88b0924604,0xc4214b147269a073491659c92479e8209e589e9e27a4824604,0x3443e4190529988318c8521294292942f595e54504,0xdb443c39d0841d8742107621083ab0842b08561850a,0x82082124db213c39d0831d57c2117d6108be708427085635506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_1 : Pure.thinBatch 7 [1819712,707648,1690688,1756224,1821760] [0x486594a2642c39d0631d28423184a118c230842728ce32502,0x4aec95b08bd3052059853452061652c8269a68e0820a249a89ac606,0xdb213d968856d68856c88a8a888a88dac404,0x490d1d187205a473472091672c82289e9e0820b1e8ac8ac60e,0xe3053d2462059462872079a7288249a28e0820a2692c9a8606] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_2 : Pure.thinBatch 7 [2018368,1956928,332992,627904,726208] [0x1c214d187165a472882491c8248a28209e57a29de8a4824604,0x2db443c518c729986398a65252a4a719ca7395e94502,0x1e69aaa60452a42c521ab24a1a7966aca1e69a5b071c5149e19639e396fa6f608,0x1af444901e89c05160aba98765ca8664b87659888a9abbe402,0x7574ab94a000e5881688f5c4e7b135e46ac93dbaf302] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_3 : Pure.thinBatch 7 [824512,857280,890048,988352,1676480] [0x2bb4ac954d443e518a7495ca394e3724e52af17cef1ade7f508,0x427214c344221ab1c61a89e9aca2269e5b091c7149df85d9e19678ef608,0x90c4da30a0d1e628a62098a318a351ce62a92a5a73adf3f502,0x18853a544190d1e518a432148398e7525283a94942f38ce33502,0x4a5d4c005160ab678978ca8686b87769888a89a9b402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_4 : Pure.thinBatch 7 [1807552,1938624,635072,766144,1749184] [0x26245908be421052958a418e5620e62a7084314b62dc506,0x44190d1e218aa3218a51927524e83a8e9426f8ce33502,0x13a0090000230221ac888866c86688c8866b988b88cac404,0x4218688c2881c51862881c61c72482079e9248a2b269a7967604,0x76034a2c2c1862472472c91a79e8ac7a269e9e185f9df867867608] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_5 : Pure.thinBatch 7 [1814720,734400,1750208,1815744,1690816] [0x220688c1882471862881c82492482079e92079e9228a7967604,0x6b5193524e90d1a520e639dca290c451ce73294952f3ace77502,0x30094610d1a319284a5cc298c4618e62a92952719ce77502,0x10109010688a4210739d8a318e551ce732728ce92a4e77502,0x1b69221ac888866c88866c8866a888a88dbd404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_6 : Pure.thinBatch 7 [1756352,1821888,1791168,1823936,1889472] [0x1981351160ac6686a8b98967b89679888a78b9a402,0x51a012689611c888666a88877a88779888a99bab402,0x1709761688edc6ef71d7e56ec9349a6302,0x26408be421052958641927621263a7084312a6298506,0xa2db443e318a949dc649527725253aef7c6ef8de37508] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_7 : Pure.thinBatch 7 [1955008,2053312,1957056,2022592,2026944] [0x990d1e228aa219865196951d263a8ea4a6d7de73502,0xdc0d1e318a6329484a127525283a9293a717cdf3502,0x200688c420c831988418c6521073a9094a9295eb7504,0x24c8688c418c649d4841ce75252742727c69094e33502,0xb254443c886686c86866c8666b99ab9abac402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_8 : Pure.thinBatch 7 [299144,364680,888968,365704,398472] [0x88442cc20d841b8841908621064330837108621950c,0x2db6c5a407379daa289b183850281cc26d829b4841d0855f063eb093e9086255506,0x515db049220b0591a23088cc1ad835b4841d0856307c6b08be9085635506,0x5252a00c128140afdaad698fc9494c35def536ef936f2af2df508,0x6d12d0281fce073c27f84cf03e210643f381ff09e21f50c] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_9 : Pure.thinBatch 7 [464008,595080,627848,726152,889992] [0x1192c59610c8681fcea739a738bdae7cdad646f5b36f67e1d3502,0x2210281be06e081b83882852042f8206e0c1c814c20a2f838614,0x15d6108c4859088bec6e969b3ac72869c4237628669dc754922a239b8602,0xa65318490051088be96e351b6af76551d5a77e47e29dc7dac24a278ac608,0x2db21418444fd96d6acfc7494e35e317ceef8b6f1ade7f508] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_10 : Pure.thinBatch 7 [988296,1217672,1283208,1479816,1545352] [0xd84a608442fcd673ae737bdaf7ce738bef59b6f37cdf3502,0x1a448442be38265e052f8265e0528820720b1a814be0b2883860c,0xb2a958283fceb6398938c9ae64e4d6328c62af6c631c502,0x46c8442fb60a541bf859503e2106439082b90b621f50c,0x319448442fb6aa519b37ca127cdce63e92a429496253502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_11 : Pure.thinBatch 7 [1676424,1807496,2069640,826504,1416328] [0x1184c2211fa9739ad5c9495265def7caef7aaef95e5c508,0x59408442fcd763ac937c9af64dd38d28c72af3c4e9c502,0x2218443fb56a52db38ca117ce528c6929429294e33502,0xb2b4090884439c1cf845fca51484524e63a6e6b694a5eb7502,0x838a04429c22f839fca514844e2e6366e73694a62d7502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData7_12 : Pure.thinBatch 7 [1481864] [0xc12984429b5ee84a3fad9463ce4e6368e63294a62d7502] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_0 : Pure.thinBatch 7 [599176,631944,730248,763016,894088] [0xd31344d6981a42a6a4c1088f1c8e78e47e473c8f49e7304,0x9128a211e266268183ac79e81e62c7a07a6b207989e082c9b860e,0x41088e2062051882f81b8206f0824720be081bc2483082f614,0x2b06b74c211e266265183a37a175e6e47a48a68dd79b9e4a649af602,0x2d93242cb281eb65865b76876a9889b899988a9b402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_1 : Pure.thinBatch 7 [1352840,1418376,1483912,1549448,1942664] [0x9140ae1a81a8206b881a8206b48205a0e2081abe083483861e,0x24a211e1aa1a8106ac79e8247ac7a059eb2091e9e083492c60e,0x5904b1b64b211c3a0e641d583e307d210742b183eb08d215506,0xb211e1aa1a5106a37a18e486479c69e8e39219e88ec923602,0x4b211e1a61a8186ac89e8227ac8a07a2b2089e9e082c8ac60e] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_2 : Pure.thinBatch 7 [2073736,437384,732296,830600,1420424] [0xb211e1a61a5186a38a18e28648a48a28e38a19e48e48a3602,0xe1042850442e72885211fa9d463cdae636f4b5694a62d7502,0x3924a9128a211b2679e6987af8db7546e77e171f9e191f9e4870927608,0x5ad432b29c41ae594a8415c82a0a5625064b1094a7086258506,0x2d32371341ab2699a8146ac99a8146a872059ca20a228e0834a28606] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_3 : Pure.thinBatch 7 [1485960,1682568,1780872,1944712,2075784] [0x350029140ae29ce551dfab6666ddf153ef193eee8f257508,0x231b88a211e29568415cb2a0a8619064b109327086258506,0x88a19422e11145529fcaeca5ddb46366e9468e75253502,0x41ab320541f1b8dfae27a4734b2c9ee302,0x2125960ae418c531938be0e7ce32846729469295253502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_4 : Pure.thinBatch 7 [734344,898184,1488008,1553544,1782920] [0x42aa1091d2ab088be96dd51b76f75b51d6e78647e19e485fc24927867608,0xd86c35160aff16752cfc6214c44e728cef49d692a4e77502,0x90442fce0a3c15f828f05621064396843f0b621c50c,0x411160afceaa399538b9ae74dcd63a94a4af6a6294502,0x7112a3211f9d736ae7f9adb35ddf17bef17bef18ddf7508] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_5 : Pure.thinBatch 7 [1815688,1946760,2077832,1948808,1961096] [0xc85160afb57652cf38ba118cdd28ce8e73292a4e77502,0x4160afa96d9adbc9395275e2f7c6f18beef8de37508,0x8642fcd6a3ad537b9af74e538ca9494af3a4e54502,0x208c32119c1ef83dfca314864dee6be729c69495e73502,0x24b211e594a8295c52a0a5629095310a4a7086298506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_6 : Pure.thinBatch 7 [399560,694472,825544,891080,956616] [0x46cc2814c0119088fb7337bfb7337fb733fb73fb7fbf404,0x12141869a108443bcdf25bd979c96b65e4f5b28e732f3a5e98504,0xe38517112190889dc61b8a68e8a24718730a1c5189de69b9248ac9a7604,0x254688288442bd22e729b8a418865e4e52e9083a94972d7504,0x3b58111345211f9344a9b98667fca45ca66c88cab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_7 : Pure.thinBatch 7 [1480904,1677512,1808584,2070728,764104] [0x24a483848442f596695fba637fa633c866caafbf404,0x289408442bb1f293d98a418c85e4e5b2907329285e98504,0x271a08a050bc65362d53945cd7524e6326e6b294a5ed8502,0x5a243211f765567ba9767ca866b987ba9cab402,0xac9216d0e214c4a52629538bded7ce2f6b66f7b6739deb7502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_8 : Pure.thinBatch 7 [1943752,2074824,636104,734408,898248] [0x2ed85c614c39ce839d89320c96250633109327086258506,0x64a419611c39ce639d38be2f8ce317be718be718ce33502,0x69a6104429e48e279b62892071c62789e6d892079c922927a30604,0x40b85a810442fb56369f96365fa963ca86fa9caf404,0x3b0a65140abda2c6b1789318c54e0f7369294a729d297502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_9 : Pure.thinBatch 7 [1488072,1520840,1684680,1750216,1815752] [0x490442bce8e5b957a396e5620c62292842f2b529c504,0x30536d140af79454ab98786b8766caa6ba8c8c402,0x64c44140aba9f49b5d89319284e0f7ba9273a6f84e54502,0x4658442bb592749f7a39ce6e2106329083a9095257504,0x14d940af79b543b97787b9765b765babccf402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_10 : Pure.thinBatch 7 [1881288,1946824,2012360,2077896,637128] [0x8cd2d140bba90d9d2b8c498c5728c5226f736729d297502,0x1cb18442bb1ae93a38a419065e4e72e9083a9095257504,0x64050443bbd4c6ce53941ef762926329273a6f84e54502,0x1a2d140af975456b97676b9876ba98caabac402,0x40c84baa22119ca307b5d89318a84e0f6ba9293a7385e54502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_11 : Pure.thinBatch 7 [702664,1947848,1690824,1756360,1821896] [0x4801322443442b978687f94449b8867caa6ca8c8b402,0x1184a940a9b9f08c1f89318c94e0f73e9293a727d213502,0x9292211a228a481a6288a481a628920698a206968e082cb34606,0x3840442c3190652179ca4b65e525b2907328e85e98504,0x3522213c4a54629138c9ed64e4f6b28e62a73a5f1c502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_12 : Pure.thinBatch 7 [1952968,2084040,1823944,2086088,1957064] [0x2a4a3216c39cc83a189520c5629062b1072a70862dc506,0x19212211c39cc63a138ca2f74e517ba9283a7184e54502,0xe408bbc633631537c5d074e3073a6e73292a5298502,0x98442f775557b79797b9977b997b99b9b402,0x4942139b9ee8c2389518c54e4f7368e732729d297502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_13 : Pure.thinBatch 7 [1961160,2092232,730504,763272,1353096] [0x471140ac49cc831d87320c762907331093a7086298506,0x345140ac49cc631d37b9ee7ce5183e92942728d253502,0x502a4901524208a28205099643c888668b87887c8668b887ca8c8b404,0x1410442c2482461852482079e72481e7a091e79c9e59a79ac604,0x290442c1c81c82073081c8207348165a0c2081cbe582f830614] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData8_14 : Pure.thinBatch 7 [1418632,1877384,1942920,2073992] [0x2baa1413442c1ca1c71472779f8637ec79a59e9e18df9e586f8e7608,0xd8443c1c41ca2872492079e8349165a491e7a09e57a77a4604,0x2a75c6d3442c1c61c91c72789f7e17ec89a7a29df85f9e17e7867608,0x210442c1c81c6187248208a282481e7a09228a09e58a78a4604] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_0 : Pure.thinBatch 7 [732552,961928,1420680,1486216,1781128] [0x26038492104429e68de6d87ac99c69472779b61e9229209e88b0924604,0x1c52680a84642fd74564f94544b8768caaabaacac402,0x10448ba8c211bd6cc69d97b31a76618c33292b4a7597ed4502,0x182d8642f7b6376fb6736f6336caa8fbafac404,0xa659643ba9b27465cb320a65dce5ba909429285e54504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_1 : Pure.thinBatch 7 [1813896,1944968,2076040,1792392,1825160] [0x4a574a211f67b564ca6868b7768b786baacac402,0x8691442bbd8e93dd7a39cb7620c642909429285e54504,0xc288a211fa95435ca6646b7657bab9ccafbb402,0x12449088e421052a1c8414a8720a54310833f987e1850c,0x1200442e421452914841ce8520e7428e732f5a5e98504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_2 : Pure.thinBatch 7 [1956232,2087304,1957256,1959304,1961352] [0x442e294cb41979c96e95e4b74a8e842f275214504,0x1200442e420c52994841ce8520e74292942f595e54504,0x710211c666a88f9b454b9678b676caabac402,0x1b19442a498e941d7436936f28a6526e7c69274df3502,0x30c8211bd54c9b5975326d6628c9528e94a6f74e54502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_3 : Pure.thinBatch 7 [2026888,2092424,1961416,2026952,1893960] [0xd2844f7566a6f56a66fa66ac888c88c8c404,0x18211fa75545c66866b9789b9a9ba9cab402,0x14cd40c9c5ce8be1373a2f8628c7328e83a7194e54502,0x113442b777798b77978fb554b776b9abac402,0x92442d777887d77887d7887d887b88b8d406] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_4 : Pure.thinBatch 7 [1959496,2090568,1961544,2027080,2092616] [0x49211d1c71c81672c79e8227ac7a089eb2089e9e082c8ac60e,0x1b642d1c71c5967248208a28248228a09228a09e58a78a4604,0xc12e1281f5b89f6e27a4b34b2c9ee302,0x2ca09a442e31ce549dc73a4a75df18bef18beef8de37508,0x1b442e518c52194739cc74e329c6729c69495e73502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_5 : Pure.thinBatch 7 [1947336,1961672,2027208,2092744,2094792] [0xd409140a9b9f08be18b318e65d8d6b29294a7194e54502,0xdc60ac4a4c829989320a6619053310b4a70872d8506,0x29b643c3190652179ba4b75dd25ba909428e85e54504,0x9360ac4a4c629938b9ed74dcf6ba92a4a7395e94502,0x63642f995445b77687b7867baa9caacab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_6 : Pure.thinBatch 7 [732504,961880,1420632,1518936,1944920] [0x2cb957198c12512d451aca8a646caa644ca664c644bbbfdf402,0x6346a11474b2d1ca86686ca8664ca664c866b9bbbf402,0x9622168ac44b2d1a4a9273154a49cc5628c51a8e62a73adf3f502,0x183ae068acc172088c68668acaa864ca664c864b99bbf402,0x39618c2088a398e94254a49ce6628c72a8e732719ce77502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_7 : Pure.thinBatch 7 [2075992,899416,2013528,2079064,1961304] [0x3220e9125211c888666ba9765ca664b765babccf402,0x46c982741b2a50a88ca66868c86668ca686c886b99b9b402,0x3642408288c6668a8ca8668ca666c866b99b9b402,0x2812509690888c888666b97678b9676b876caabac402,0x573595a088a498e93a1463a4e8628c93a8e83a6f8ce33502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_8 : Pure.thinBatch 7 [2026840,2092376,1961688,2027224,2092760] [0x818a22088c6866a8c68a68ca686c866b79b9b402,0x1a609611c888666b67978ca686b776b9abac402,0x2648208108d248de9237a46f46ec9f7302,0x260c088c318c65a5494a4c7525263a9263a6d7de73502,0x9200088c4210631948420e7521073a9073a9295eb7504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_9 : Pure.thinBatch 7 [2062040,2094808,2095960,698706,764242] [0x201211c86668ac666a8caa66ca66b77b9b402,0x208042c888666c666a8b9967b967b89cab402,0x8088c888666b77779b7797b977b99b9b402,0x41041c2072072072f81b81b83081c81cbe06e0c2072f830614,0x12196d4504c3018059451c247247147277df7db7e77df8df9df6df9e37ef8e7608] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_10 : Pure.thinBatch 7 [1026386,2074962,994642,1420626,1551698] [0x10c3283c2871871872779b79b7a48a08a09e28e29228278a4604,0x4d101101a608c1c71c71c72785f85f86785f85f9e17e19e17e7867608,0x52111541294cc28afa5555ac86866b9996b998b96b8c402,0x3614254ad9469bd66c9b0f79b26c3cdd172e8e95a6e5d2df502,0x328544c28cfac5553ca6864c6664b99bb99bbf402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_11 : Pure.thinBatch 7 [2075986,1752402,1817938,2080082,1758546] [0x2402042f766667fa6a63c8886c88ac86caf404,0x80882c8a299294a5fcad4b55dac6b2728ca9294e54502,0x90691081c66a868fc5575c6686b979b99b9b402,0x1208208ca86666fb5454b7676ba9acaabac402,0x2dd64018040376408d778787d78787d8787c868d87c8d406] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_12 : Pure.thinBatch 7 [1824082,2086226,974162,1826130,2088274] [0x2c68afb5b5699b77bdf27ddef93eef53ef27f257508,0x9041fb5ab6adb77c5f17de2f8bef17c6f17de37508,0xe44c9084fd55575f57555b9999b979b99b9b402,0x44d9084bd5b46a1b76d1a86cdd1a468e53a748f293502,0x21b083f966656f6a636c88a8c868ca8fac404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_13 : Pure.thinBatch 7 [2096466,2078162,2088402,2092498,2096594] [0x1041fd54545f54545ba9a9caaaba9cab402,0x521d82a45a142b887777ca6686c8666b979b99b9b402,0x2854d09c141b887777caa646ca646b757bb9fbb402,0x212bb15228b887777c66a86ca668b779b97b9b402,0x1200208ca86666c86666b9767b989ba9cab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_14 : Pure.thinBatch 7 [2096538,1961690,2092762,2096858,2097114] [0x488002208f5b6df6db7eb77d6fd7ef302,0xd92d48189c631935938c64d64e326b2726b28c55f1c502,0x9208b777689b99a65b9a65ba65c64ccf402,0xa400041b977678b77678b9a76ba76c86bac402,0x1000208b997667b97667b7667ba87ca8cab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_15 : Pure.thinBatch 7 [2029418,2094954,2097002,2097130,2097146] [0x49241e39ce741dc739d0771ce83b8e83b9075e1c50e,0x536c2e39ce729d77bdf17ddef8beef8bef17de37508,0xdb4c1fb66636f66636c88a8c8a8ca8fac404,0x241caa6646ca6646c6646b9b9bb9fbb402,0x41b999656b99656b9656b656ccafcc402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData9_16 : Pure.thinBatch 7 [2097150,2097151] [0x249200008c888866c88866c8866c866c66fdf404,0xf777777f77777f7777f777f77f7f408] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_0 : Pure.thinBatch 8 [0,2097152,6291456,14680064,4227072] [0xfac688eaaaeaabaabaaeaebb202,0x1ac688c8888886b888888b88888b8888b888b88b8c406,0x11ac688c8888866a888888a88888a8888a888a88b9b404,0x71ac688c88886669888888988888988889888a99a9a402,0x22c688c8888868c888886b88888b8888b888b88c8c406] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_1 : Pure.thinBatch 8 [6324224,12615680,14712832,29392896,136347648] [0xb1a22ce521084148c4210839558421085610842b0842b08629c50a,0x581a360e421082950c4210841968421085a10842d0843338661850c,0x6163445e521082948a4210739928421084a1084250842b3a5698504,0x4235688e421052950a4210841d38421084e10842d39c2d385a14506,0xb63445ee4923f2491e9249a49349349a7304] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_2 : Pure.thinBatch 8 [140541952,148930560,10584064,25264128,27361280] [0x2d91a22ce32108414cc4210849d58421085610842b0842b08625850a,0xd2163445e32108294ca421094a128421084a1084250842b395654504,0x4ad111dc5210831cac4210731538421084e1084270842b19d679506,0x23a88b1ac8886688c888866a88888a8888b988b88b9b404,0x642c688c5210631caa420e739918421084610842728ce719ca56502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_3 : Pure.thinBatch 8 [58818560,140607488,144801792,148996096,161579008] [0x227570346cc420c63210a4210839d28421085252842928429084e33504,0x18e02c688d2491bd248dd92496492c92c9ae302,0x23b5111dc32108324ec4210931d38421084e1084270842af8d635506,0x1a475023548c42108318ca4210839d28421084a10842508429295675504,0x83d168f82e551a1e2c688c32106324ea421293a118421084610842727c66f8ca12502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_4 : Pure.thinBatch 8 [117669888,157515776,8455168,10552320,14746624] [0x8040469011c8b9c662c688c8666888c888666a99888a9888a888a99a9a402,0x2009fff0099dc287dbed241ed4d34d1d43d30eac21ac8886866c88866698888898888a899a99bab402,0xad111ac8888688c888868c88886b8888b888c88c8c406,0x899113c90264080ba028a90204080da0588101d405d3e04081027c08102c40995206471e,0x4cd112ac93264080b9428911204074d9c488101d386d0e04081021c0810264c9952854706] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_5 : Pure.thinBatch 8 [25232384,27329536,58786816,69272576,73466880] [0x46888d1e421052a10c4210832188421065a1084333843308621850c,0x546068cc9026405cba028910204080f204c80e9d40691a04081027c981327c0992205870c,0x5444688e420a52a10a421083a148421075a73842d3842d085214506,0x823444cc1b08420dc421083219842106da10842d0842d08621950c,0x2471a223ccdb08414dabe10831f5842127ce10842708427086255506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_6 : Pure.thinBatch 8 [77661184,81855488,94438400,207684608,216073216] [0x24699113c901a4080ba034a90204080da0588102340753e04081027c08102c408d5205871e,0xb62b190a3c931a4080b943490f204074d9e488102348850e04081021c0810264c8d52448706,0x46068cc901a405cba034910204080f204c811a340811a04081027c9811a7c08d2204c70c,0xb6475a223cb5b0841adac61083e35842117ce10842708427085635506,0x1d5f73d1c55111ac8d1a4080b9a3491120408d0a2488102344850e04081021c081026468d22248706] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_7 : Pure.thinBatch 8 [12682240,25265152,29459456,58819584,71402496] [0x8d111ad2c920816418e2882068e42c82079a5a78208209e0820b28938b3460e,0x2318463d20820596820e2882081443082081c52a820820be5820be0830a38614,0xd2e045cd2c920596418b2481a69462481e79c7228208209e5a249e8930a28604,0x316222cd20816596820b2482081a62882081e6aa965820aa5820aa082892c60a,0xb1a223d9588859d988855d88895a8888a888a88d9d404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_8 : Pure.thinBatch 8 [77693952,79791104,94471168,140608512,144802816] [0x4e44d111ad28720816714d2482071642c82089e6a78208209e0820b229aca3860e,0x2d55f190a3d24520816524a2082079a72c8209a66a38208208e0820a267ac828606,0xc49c758ed2e045cd28720596714a2081c71c6248228a08228208209e58a69e29a492c604,0x2d6e221cac650841acaca10835948420e64a10842508425085698504,0x8d111ad18920816918d2482091662c82079e5a78208209e0820b1e92c93460e] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_9 : Pure.thinBatch 8 [148997120,161580032,207717376,216105984,21169152] [0x9c7b276c5590a6d24a20816510a2482079a62882071a5a38208208e0820a26a2cb34606,0x859276d6d2e045cd18920596918a2082491c82481e7a07228208209e57a49de924828604,0x3103102d840640c40ae221cd7688867da88865c88886a8888a888a88cad404,0x7744e109cd1c62081661ca2482089e7288209227a38208208e0820a248a8928606,0x567045cc521063950c420e62a148421074e10842b19c2b386614506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_10 : Pure.thinBatch 8 [23266304,50529280,52626432,54723584,69403648] [0x10a65ca10d4e2ca2051a390a2481a71662481c79a6a18208209e3a688e592fb2c602,0x62644688e420a54210e421052a18842106667084330843338661850c,0x9127101832a318e428a54208a421073a1473a1065670852b08527184e18504,0xd2c2318e2c81451a3a0b2069a6948248208207a99a3a60a63a609a6832824606,0x29610d4b8788887c888668b88887a8888a888b98b8b404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData10_11 : Pure.thinBatch 8 [73597952,86180864,90375168,119735296,146998272] [0x6e44d111ae2c62081a398d1c82059072c8208a67a78208209e0820b288b89ac60e,0x12265888be20620520818d2082059683082482072a820820c20824be582f830614,0xceb815027f8511827ad670b9e5610d4e2c62051a398a1c81a7167248248a68a18208209e3a648e58af9a4602,0x20871c029648e3bced9e5e333c71dbd8ad97471b142318e418a5420ca421073a1494a108567084ab084a7184e14504,0x2d2245888e8888558e888558c88886b8888b888eb8e8c406] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData11_0 : Pure.thinBatch 8 [149095424,155386880,157484032,163775488,188941312] [0x3872cb166800039358e37bfedbde78ffde7de902318e8a88554a888778a88776988889888baabac402,0x548280d5c6045cc3210649d0c421263a148421074e10842af8c2b185614506,0xc0b0af0be847f19aa49426672f610d4e14a20526690a1c826722a2481c89e6a18208209dd8e88df72392c602,0x28ec4888d1e20820514520b2082069a828820820726820820b269a0be982f82860c,0x3312ec2c2318e148145266a0b209a66a08248208207a999d8e0a5d8e09a0826824606] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData11_1 : Pure.thinBatch 8 [203621376,207815680,216204288,224592896,86213632] [0x59432b68c129a3444b29d084e6ec4a1063252841ef8461084230842727cdf2502,0x148db51111ae14620826698d2482059c92c8207a27a78208209e0820b227ac8ac60e,0xe5b77de99e38e7b9142318e8688556a888778a88998988889888ba9b9a402,0x22d45a351e04391610d4e14620526698a248267229248247a28a18208209dd8e48df7a38a4602,0x25eba985ea6068ca2882071c718d2481c59642482079e7228208209228a49e5a27a30604] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData11_2 : Pure.thinBatch 8 [88310784,157516800,163808256,207848448,224625664] [0xa4028097e6e56e39dcd9274afd423444c519063950c420e6299484a1274610842719c27395e54502,0x19107d8ac6c5e3444c529063948c520e62914839cc54610842719d273a5f1c502,0x126526068cc421063190e521052914841ce64a1084292942f5a5e98504,0x152da109ca1c7208227a0d2882059852882071e6a38208208e0820a249a89ac606,0x40480d3023444c3190649d0c521263994849d0746108426f8c27194e54502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData11_3 : Pure.thinBatch 8 [69665792,73860096,103220224,180814848,208077824] [0x8944a24d96068c9c1f08420fc420c63213842107ca10842929429285213504,0x30bb7166d86045cb2c72069a51cd1c8165907248228a48228208209e5a229e88b0924604,0xed825444b2071a82081cd208165968288a08207a8820822aa5960aa582a82860a,0x4b244688e420a82950e420a52a148421075a139c2d39c33686614506,0x33686845db147209a681cd2481659c92481e7a08228208209e589e9e27a4824604] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData11_4 : Pure.thinBatch 8 [216466432,204506112,208700416,217089024,78742528] [0x6d26068ce41908294cc420c632148425284a1084292942f595e54504,0x923444c39d08420ec3a10841d88421075610842b0842b08561850a,0x442a68aa9a2db510db92221cc39d08418eabe10845f5842117ce10842708427085635506,0x10b6cf5f1cf1c05c7be781e838038036e123444c39d08318e942108c612842318461084230842728ce32502,0xba64936edd210d4d30520816614d1482061652c8209a69a38208208e0820a249a89ac606] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData11_5 : Pure.thinBatch 8 [208765952,212960256,217154560,229737472,225674240] [0x817592221cd9688856d688856c888a8a8888a888a88dac404,0x8e349111ad1872081691cd1c82091672c8208a27a78208209e0820b1e8ac8ac60e,0x96109cd24620816518a1c82079a7288209268a38208208e0820a2692c9a8606,0x432845dd1872059691ca2082491c8248228a08228208209e57a29de8a4824604,0x2208823444c51906394cc320e6299484a5494610842719ca7395e94502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData11_6 : Pure.thinBatch 8 [21138432,50498560,54692864,73567232] [0xc0031ad858463b24a2069e59ab2881e69a5b081c7145248208209e19639e396fa6f608,0xb11111ab2081a6a0820c2882061c5308207185298e0820a60820aa29aa9b260c,0x14ddfdd7b07180c3e3bd3bdcda40c6d294d66ac6df03444e530a538caa51ce73198631c855271ace91ace5296ad6502,0x81df9f6749b2c7fff38247594aa68a92d8e03171a21cba988765ca88664b88765988889888a9abbe402] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData12_0 : Pure.thinBatch 8 [79858688,86150144,88247296,90344448,96635904] [0x903a24041cd9cda584815f7ff149a0559f7ddbae89911af5c89cf644d792356492c93dbaf302,0xd2340c6d2805fc9054b3efedd8b868ce519053a4ae520e538dc849ca55210842f17cef1ade7f508,0x6e227370033e3e8a1ba359e495e58463b1c6206a27a6b2882269e5b082471c5248208209df85d9e19678ef608,0x205ea2134e8b6088f10d4e629053104c520c628d4839cc5461084292a5a73adf3f502,0x3a26740186e958c1910d4e519052190a420e639d484a507461084294942f38ce33502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData12_1 : Pure.thinBatch 8 [119704576,121801728,207784960,216173568,224562176] [0x38a10a727003c14491fe5b5783444e518a53a4aa41ce7419494a0e852717ce917ce5094a16502,0xe30430f57b95cc1e0add1721143444e310a549d6a525274198a51d05526f8b68f8b65094a16502,0x13009192aee45301165182222cb6788978ca88686b88776988889888a89a9b402,0x255b5110d4e42108294ac521063958841cc54e108427084314b62dc506,0xd1b45110d4e219055190c5214649d4849d0746108428e9426f8ce33502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData12_2 : Pure.thinBatch 8 [73796608,82185216,103156736,107351040,212208640] [0x92e624cdad24c78999aa58463c8888866c886688c88866a8888b988b88cac404,0x93553088d1c28820714618a2081c61c72482081e7a28208209248a2b269a7967604,0x390b41421ac2061882091cb2081a6a083092081872a8207a2a63820a6082a8aa60c,0x2104e389c821a0600802aaa74d22b5888d1c420c8418ca420e742148420e7521094a718427085675504,0x199bc21b4041179850bc1862091c91cb2481a79e8ac81e89a7a48208209e185f9df867867608] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData12_3 : Pure.thinBatch 8 [216402944,80120832,103189504,105286656,193367040] [0x723488d1c1882091c618a2081c82492482081e7a282082092079e9228a7967604,0x80b9ba8e7bb42699ad6eb90e2a5210731cee520a43114839ce6461084294952f3ace77502,0x81e10bd1d2364876c6e848905194c683446a520e73a0ce51ca538d4839ce64a3184a938d691aca5a502,0x2408f00d6c02b49022b4920122b4e2223a318e94a14e624a538d89318e449ef83a938d691aca5a502,0x82906110c10592002a1684a420e73a10c520c63954839ce64a31842938ce919ca56502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData12_4 : Pure.thinBatch 8 [212241408,216435712,74320896] [0x80b52e0ba10d4a319094252e620a63118831cc5461084292952719ce77502,0x4050910b4190a3a4210839cec520c63954839ce64610842728ce92a4e77502,0x4912c00490000124dbc0a4860dd4a9364ff96f024e04391c304a2b475a8888877c866688a88877a9988a988a88a9a402] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData13_0 : Pure.thinBatch 8 [212732928,229510144,208768000,212962304,217156608] [0x2492480000116086d10d4c2194a424ee514a73a5473a0e852718be918be5084a12502,0x10c1088080084688c41906324ea41ce7421484a4e84a31842937c68f8ca12502,0x81246da223c8888866c888866c88866a8888a888a88dbd404,0x492000882084d909cc66886a8b988967b88967988889888a78b9a402,0x4808901920324049111ac8888666a888877a88877988889888a99bab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData13_1 : Pure.thinBatch 8 [215124992,217222144,221416448,225610752,231902208] [0x124924000000069111aedc8ddee475f92b76492c9349a6302,0x25690d4e42108294ac3210649d88424c74e108427084312a6298506,0x1805340592868ce319054a4ee3212549dc84a4a75210842ef7c6ef8de37508,0x201552850be22905510cc321465a5483a4c746108428ea4a6d7de73502,0x12400d10d4e319053194a4212849d484a50746108429293a717cdf3502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData13_2 : Pure.thinBatch 8 [254970880,225676288,229870592,230005760,242588672] [0x24924000009111ae318a54a4ea42527421494a0e8526f7c68f7c65084a12502,0x4a2488d1c42106418cc4210631948420e74a108429094a9295eb7504,0x24209111ac41906324ea4210739d484a4e84610842727c69094e33502,0x2208088203444c8886686c886866c8866698888b99ab9abac402,0x48080209000442223c8868866c886866c88666a8899a899a99cbc402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData13_3 : Pure.thinBatch 8 [16910400,19007552,23201856,35784768,39979072] [0x688688d24724d247269239a48f49349a6303,0x642642ca08265e0814aa08206e082a82081b82c760817b20826aa082a83260f,0x150694819cebd10e1ca09a65e05148a08207e082489d81b72476071b9a09a68a082aa2a603,0x68b08bcc20d8420dc4210642188420c86610836d0843108621950c,0xa04a612653053cc26d8414da4210742157c20c7d61093e708429086255506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData13_4 : Pure.thinBatch 8 [52561984,56756288,107087936,123865152,21137472] [0x1b442642ca081a5e081aaa08206e082a82081b82c8e081db20823aa082a82c60f,0x2521c5d7d1857b504a410ddcce6de81db96c9233e39c3d510d1ca099a5e051a8a08207e082479d81b7a48e09219a09a38a082a924603,0x11c40f7500d57cdcd4409025409db6fe9d7d9b6e74a5399111cc1ad841ada4210742158c20f8d6108be708429085635506,0x8a202a8438ea11805566c66ba56db0d10d1ca069a5e069a8a08207e08248a38218a48e08a19a08e38a08248a4603,0x10c108020944808021a21ae8a85848e8a8584c87858c8785c8a8c8ae8e405] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData13_5 : Pure.thinBatch 8 [25331776,29526080,40011840,42108992,46303296] [0x681681bd4a04662a2034c9026374b0144e81020398149eb780c694c811b240a53a05e715,0x10a82bc17f9acd5305ae34ddcd16a5a05afb2aa6448314b2691745462489b61972275b71da2caa6d30aaea26601,0x441b32f84fbdd481938440bf8dea53055fdaad834c7e4a50530d77c1ea6de0f93690842f2af2df508,0x8ca0cafce0781e13fc2703c0f88420c87e1381ed0843f09e21f50c,0xf0e44392f27455f8f1e165ce8a6e50b08efcea781cd39c5f06b9f36c1ac8de15b3630842f67e1d3502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData13_6 : Pure.thinBatch 8 [52594752,56789056] [0x114db281681bd3203a62ea02ebd0233a630144e8102039814a1bd80de9438126940993a064715,0x10230b0fb6a17e7bd0b08cfaca9a45a30e9a479a75862479b7996a28e1923a23aa98a492eb2c601] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData14_0 : Pure.thinBatch 8 [58886208,71469120,73566272,79857728,88246336] [0x1409e88f405b6b461e401aa808f7ece3efadc67d79e91c76c07205ad4a0a5aa12a420f6c1d28420f85a738369383ed084a14503,0x2ca0cabe06e08206e0e20a2052042f82081b83081c814aa0820c20a2f838614,0x23dcaf21e1b4c7aa29120f3e502759099bec6e981a6ceb1ca2069c4237608a19a781c754860820922a239b8602,0xc9df287769a4fe10a8a82b88e45699099be96e38146dabdd96051d5a77e091f8a781c7da920820c24a278ac608,0x1428a6ba673ef930191c8938efa4871297b281d703f59090723475a05ee8685868e8a8584c89878c8785c898c8ac8e405] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData14_1 : Pure.thinBatch 8 [96634944,107120704,113412160,123897920,144869440] [0x78e869b822e585efe10b08cfb25a6448594b1a91745a6247a5a2392275b79da2c966d28aa4926601,0x2c2c2d188a688e9d13054fd96d83567e3a50538d78c22f9de0f8b690842f1ade7f508,0x1504aa1676035a05cfcd6781d739bdf06bdf39c2717de159b630842f37cdf3502,0x50529111a05dfac59a45a58e99c79a75c6248a58a39a28e18a3a239698a29249ac601,0x238e448b08bbe3826817814be09a05e052882081c82c81a8149a0820be0b2883860c] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData14_2 : Pure.thinBatch 8 [149063744,153258048,157452352,161646656,178423872] [0x2331fd40be26c70f510d5fceb681cc49c6506b993941ac6520c62a30842f6c631c502,0x1b489681681f94826466814fa09a646052e82081983275d811c9d826ca09ae83e615,0x500b354a3454cf5a05cf94aa646631499c7a676892489b89972276171da1daa689c7aea26601,0x9512619262052155149060740519559d4a145aa08a424f6c1928420f851cd82e93852d0b4a1a503,0x2c88b08bfb60a82a0dfc2d0540f88420c8721082ad084390b621f50c] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData14_3 : Pure.thinBatch 8 [182618176,195201088,207784000,216172608,224561216] [0x54134255a05cfb6aa828cd9be50849f3741cc7d212a42308429496253502,0xa20148308b08bd3a0c5b20ea42517c1d28420f8525183e928469094a14503,0x6083ecc4de20b1a21afa97384d6ae4a50549977c1ef95e0f7aa90842ef95e5c508,0x50445b1a05dfcd7681d649be506bd9374271a520c72a30842f3c4e9c502,0x810b08cf945a64665949a47a67649247a57a392276179da1d96689e7a4926601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData14_4 : Pure.thinBatch 8 [249727040,52660288,58951744,102991936,119769152] [0x1d30b08cfb56a8296d9c650845f3942518d212942308429294e33502,0xa5df3c6774dd1426029532149ac92275a616faa99a44c22489e6d96227dd71b8a3925a2ab2ec34601,0x25a24029d8004dd713062063b5a4e6a98ee520d3a15283dad74a3183e5394716a5a94501,0x925c6cbff8404e8ebe530549c1cf8422fe529052114941cc74e0e6b63084294a5eb7502,0x280ac0b0125411a05ae84658a6eaa8544caa758a9767a879aaacac401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData14_5 : Pure.thinBatch 8 [161712192,174295104,178489408] [0x2c3a252e0b1a062b5a546a988e52cd3a09293dad651cb6265395316d5b1e501,0x2ad125013b130539c22f841cfe5290521138c1cc6ce0e7363084294a62d7502,0x162560d0b62530739b5ee84251fd6d0518f3941cc6d20e6323084294a62d7502] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_0 : Pure.thinBatch 8 [191072320,195266624,36046912,40241216,44435520] [0xa001053053e8a65846eaa8544a87756a9787a8a9aaaecc401,0x28080911a05ab29cc6c292e52d36a152945ed7524f6365073e5295a94501,0x24a643443cc20d8420de420a542188420c8661083733843308621950c,0x4d941a21aca099a82051ab2081a6a082a7a08187aa82091ea63820a6083092a60c,0xb49b281681c94a0346e96034bd01d315101d4e8102039814a1c980f694c810f240933a052715] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_1 : Pure.thinBatch 8 [107350080,159778880,161876032,170264640,178653248] [0x142221aca069a82069ab2081a6a082a8a081e8aa82089ea63820a6082a8aa60c,0x11b488688e8885588e885588c88868c8886eb88e88c8c406,0x12d4243443ca08265d78149a081d76082482081e82675d81aa66826a609a482c606,0x36c84b843443c8e81aa6981ae209945209a482081e82675d820a6681da60764826606,0x2c1681c8ba03492de034bd02331750234e81020398149ec380f694380f6940873a052715] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_2 : Pure.thinBatch 8 [195430464,40273984,71731264,80119872,105285696] [0x114243443ca081a5d781a9a081d76082482081e8268e3820a66823a608e4826606,0x8a7020534db50457684254d07190066c443b5a506b58ae4a4a530d283dee749ef83a9395692ad29a502,0x2012042392042326c8aad23ebacc8f5fffb65b7f6d71a21c9c1f0841f0e428a541138420f851ce832b3852b0a4e18504,0xc8b175280c1c6e6bf45582b0b327265d1714f9aa9121a3227a39619246d8799a2c8ead25c2292e601,0x242648ac921222615d1a616102892465a21ab29ca9cdd6e4b0a548d293df07618c922937d68fac9da502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_3 : Pure.thinBatch 8 [107382848,113674304,164005952,178686016,182880320] [0x12487fff0925f912dbb35e221ab59d06b5cae3a4a538d284630949ef83a938d691aca5a502,0x434c325a0806110d1e598a69d90b39cd539d2946718523493e538c7138ca12501,0x10e160184804165201a21ae8a85548e8a5584a87768a7786cbaacaac8c402,0x2404930010990c1499099a3a0e8be10d428b641528420f851cf8369284e909ca16503,0x20094422c2e2a8a9b510b3a8d851d2745ed851d1a3e50746528da12501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_4 : Pure.thinBatch 8 [208046144,214337600,216434752,231114816,249989184] [0x12002c800900844871a21ab29d09cdd0e4a4a5499283df0849ef83a937ca8f94a14502,0x19a0bd26067e221ab0e71aa6372cfa6a916a632289d7e17246de899a2376a89f92272e601,0x40220a0cae599669d84b3a8d5391274671a51cb726538d313d4a9e501,0x2040251043443e8685568e8a5584a89988a7786cb9ac9aa8c402,0x90422c2e298a9b590b4a8d849d293e31851d193e507c6518ca12501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_5 : Pure.thinBatch 8 [71862336,73959488,80250944,82348096,97028160] [0x8c08a0820889a21af1c91cf1c91f9239e48f49349e7304,0x6d269a21ae2662682060eb1e7a081e62c7a081e9ac8207989e08209e082c9b860e,0x1b4510d1e20620814620be06e08206f082091c82f82081baa0820c2483082f614,0x46c1e084081ae3213e2662681460e8de86075e6e47a09229a381d79b8608209e4a649af602,0x90150a92056c84432db6c8514214e4190529909c1f0841f484a5084e1083eb3942b285213504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_6 : Pure.thinBatch 8 [107513920,170428480,174622784,178817088,183011392] [0x9034304227e089360df8eb213eb658865b768876a98889b88999888988a9b402,0x6d3213e1a81a82081ae206a08206b482081683882081abe0820be083483861e,0x249a21ae1aa1a82041ab1e7a08247ac7a08167ac82091e9e08209e083492c60e,0x98e00438db11c05c0c949a05ac3a0e8320eac1f08c1f48420e8561183e70842b08d215506,0x11400e3213e1aa1a81441a8de8608e48647a071a7a38239218608209e88ec923602] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData15_7 : Pure.thinBatch 8 [195594304,241731648,250120256,44664896,80316480] [0x303443e1a81a51481a9a08238e082482081e8268e3820a66823a608e4826606,0x4a221ae1a61a82061ab227a08227ac8a081e8ac82089e9e08209e082c8ac60e,0x4d2e3053e1a61a81461a8e28608e28648a09228a38238a18608209e48e48a3602,0xa0317502bb101827796053e728882908fd4f0518f36c1cc6de14b563084294a62d7502,0x1d6c72c08558a7463898d3213b2679e81a61ebe36e07546e77e085c7e782191f9208209e4870927608] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_0 : Pure.thinBatch 8 [97093696,103385152,174688320,178882624,195659840] [0x2404480090210424d82d3213e59ce5290eb41cd6a9d28463084a3194293a46948e252502,0x368eaba272b223e594a8420ae4150829589420c9621094a708427086258506,0x1b2b64ae3223b2699a82051ab266a08146a8720816728820a228e08208e0834a28606,0x8606361d15213e29ce82a8efd5b0999b77c22a7de1193e90842ee8f257508,0x2404c82080d3213e29ce52a8eb4a139b2128462e84a31842937468e8d212502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_1 : Pure.thinBatch 8 [208242752,214534208,241797184,250185792,53119040] [0x1ab2569a21ae29568420ae595082a186420c96210932708427086258506,0xc5c42921a91306be111482a94fe570b29776c28c6ce0e946308428e75253502,0x90190082124d3213f1b91bf5c89e9239a4b2c92c9ee302,0x206d2355053e418c8298c9c5f0839f38c2508ce12946308429295253502,0x34694e46d6e1a4976122b70003310049221c21cd620a5b20ad414c5c1528420f85a7384e9284e909ca16503] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_2 : Pure.thinBatch 8 [80382016,88770624,90867776,97159232,107644992] [0xb299ab162111d6a8080959111be96dd8146ddbdd6e051d6e786091f86782485f920820c24927867608,0xc0e201c8c9354048754acd24ca8542002272221a21ae8685868e868586c89878c8987c898c89c8c405,0xa110120281853053fac5a645a58899c89a75c5a47a58a3a2275f79ba2396c8a2964a34601,0x3074b41de02e0d4213fb259a44859ab1a71745a7248a5a238a28e58a1a2c963d289648a2601,0x235638753bdd4053ff16782967e3110531139c2519de149d63084292a4e77502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_3 : Pure.thinBatch 8 [178948160,183142464,187336768,191531072,195725376] [0x6cb08bfce0a81e0afc1503c1588420c87216842d0843f0b621c50c,0x1415194213fceaa81cca9c5d06b9d3741ac75214a4a30842f6a6294502,0x241681f9481a46681afa06a64606ae8208198328e381dc9d823ca08ee832615,0x1080213213f94a9a46631a99c8a67688a479b8997a28df921a1daa389c7ee922601,0x24a041053053d4a0c5aa0ca41cf6c1d28420f852538469384ad09ca14503] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_4 : Pure.thinBatch 8 [214599744,216696896,231376960,241862720,250251328] [0x204c03c056a221af9d7383573fcd706cd777c22f7de117be90842f18ddf7508,0x1428714213fb576829679c5d084633742519d20e7323084292a4e77502,0x1081013213f8e5a645a5a6b267298e67247a58a37a275f7a1a2395d8a27e47a2601,0x340763053fa96d84d6de49d0549d78c1ef8de118be90842ef8de37508,0x28b08bfcd6a81d6a9bdd06bdd3942719521494a30842f3a4e54502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_5 : Pure.thinBatch 8 [258639936,195790912,231442496,241928256,258705472] [0x314213f9459a46659a9a48a67648a48a57a38a28df8a1a1d96389e7e48a2601,0x128105a05ab5a4c6a98ce514d3a15273dad75255a4e5394b16ada94501,0x128805a05ab29926c252e59936a994749ed749f1946507be528d252501,0x120845a05a9c1ef841efe5190521937c1cd7ce129c6308429495e73502,0x4905a05ae8665866ea68546a89778a99a9a899aa9caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_6 : Pure.thinBatch 8 [231639104,242124864,250513472,242845760,25365568] [0x4900220801a21ae8685568e865586a89988a9988cb99c99a8a402,0x4900020841a21ab29d09cdd0e49ca549d283df084a31842937c68f8ca12502,0x20b08be598a69d8ab398d53992946719525594e538cb13aca54501,0x24a221ae594a8414ae295082958a4212a6210a4a708427086298506,0x983430784a1a45e7bdaede6525bec0d10d7baa9a265461cd2c91b45063299d5d15287dd6d9a26922cac9b4aae609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_7 : Pure.thinBatch 8 [42142784,52628544,58920000,77794368,86182976] [0x2c8aa653849b110d1fb73837bfb78337fb8733f8b73a888fb7fbf404,0x21770c0e1231cddbe2927d323dba4a1e65e696baa89e65463491c6d142885f75ba218e5a26932b34609,0x203bf708b30ec955f71863d306af59c6499d6a418d5ba529462f762b78ae958b71264a14501,0xb5330c719a8b08cbcdf282decbce505ad97941eb6520e73250842f3a5e98504,0x824801c76095b9e899099b9c62266299cbaa8a26547349246d16287df759a1f762a268b29ae609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData16_8 : Pure.thinBatch 8 [88280128,94571584,102960192] [0x11343cc0cf8f122c7aa7ca029fba469e65e6a4ba689e6547329a375752885f759a218dea268b29ae609,0x101314028c91c0d10d1f59d4499c8a424d5b9928462f849cd7b6958d312b4a56501,0x9654d4ad23110d19dc61b8229a3a28920718730a2071462781e69b8a08209248ac9a7604] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_0 : Pure.thinBatch 8 [107154496,111348800,119737408,123931712,178457664] [0x24ec68a68b08bbd22e8394dc521062197941ca5d21083a5084294972d7504,0x2224858671d9ad45a05cf93484a9b988667fc8a45c8a669888c88cab402,0x1401008ae4aa305a05ab98416664b269aa9a4758734b286d162895d5db91e69d8a48ac9a4601,0x30081368905a05af624c4b08ab49cc6a19283ded74a519c692b4e54972d4501,0x249b66548b08bf5968695fba8637fa8633c8866a888caafbf404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_1 : Pure.thinBatch 8 [195234880,207817792,216206400,224595008,249760832] [0x30084a09b05a05af2a4c4b24aa42538ba5283def74a517c6927ce5094a14501,0x269328b08bbb1f2849ecc521063217941cb65210732508429285e98504,0xc010219499099bc6538316a9ca30735d4941cc64e0e6b23084294a5ed8502,0x28121005a05af21d44d1c8b49d46c292845ef849d17b68e8d25074a56501,0x1b2912d10d1f7658567ba98767ca8866b89879888ba9cab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_2 : Pure.thinBatch 8 [38145088,44436544,46533696,73796672,82185280] [0x224a50535bc876dc68aad906d3470108e1bf7bee47386b1a21ad8958859c886688d98855d8895b988b88d9d404,0x8e9a86c61e96844a7f7fc83283d2aa1c6d1714ba479951e6ae89e6995288637dda26863ca3a689b2609,0x81fd385b0c642066992701ba20cad2a9146d15249a269d61a8a279f75d8288e99dd8a48dfb297687a2601,0x25b4eb3436094aa361a1b02490d8204d1151ac232841aca420e742159420d65210732718427085698504,0x100b00328482230a0cad2a9286d15109a291d61a62289f75d72479a6d98a48e4b29b28aae601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_3 : Pure.thinBatch 8 [107351104,115739712,159779904,163974208,178654272] [0x2cb0db62500020212c4a02ca94ad8768867c886688da8865c8886b988b88cad404,0x16030502ca0cad2a7186d161c99e71d61c7a28a18e18248a68e18a48a1b268e48a2601,0x46c8488688d42105ae10d420b5c21ca420a4621072b55843508629c50a,0x24071d122a800106db0098ca94ad42d25ad0c9420f7c216935aa649ef73a93a4a9496294502,0xc8909854ecd890b08ed16a1c95b714b9c8997a29ae8a27995287e17dda217dda218e89b2609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_4 : Pure.thinBatch 8 [180751424,195431488,212208704,216403008,228985920] [0x82209224b00048b08bd1691495b52499e99d8a67a27a17dd8287639dd89f7618a37e87a2601,0x18581182810ca0cad428e5adca9420f7c214839ce64a31842938ce919ca56502,0x8020a01b6d8242642d1662495b918ba479979e92e89e89972885f7d9a2185ea1f8a88ae609,0x1800a20a0cad1692895b51099e71d8a6a228a17dd72489e6d989f75c8a3928aae601,0x514090400ca60ad41925ae4c9420f7c21484a4e849ef83a937ca8f94a14502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_5 : Pure.thinBatch 8 [249957440,78056512,111610944,178719808,180816960] [0x1a21a05ad1671895b61c9a291d8a48a289f8618247a28e189f79f8a28648a2601,0x401436c5a024a43097110d1a5a526ad8cf5a89319149358b649cd6b695ad317b62d6501,0x22d42800c6c944a623214ca667588ea85446ca7856a8977aaa9ca9caa401,0x108a04145d0e3223054a29ce9c690f5a89619d4935cb749cf6be92ac6538e252501,0x442082a264085a05aa4a4e7b590b520d629d4839ab74a118be529c6958e252501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_6 : Pure.thinBatch 8 [214371392,216468544,250022976,82381888,241765440] [0x1003649290ad422205ca294e9c694f72896191ca29a7449cf6b692ad253962d6501,0x100161201a21aa4a527b58cb524d62994939ab649ee6b6529ca95a62d6501,0x810049b023214c6669788eca5646ca6756a7877a9a9aa9caa401,0x1020520629ad1a4911a21ac4a528314a9c5f07b5f38c1ed6ce0f7b630842739deb7502,0x29b552c21dc39ce841cec4990832589420c66210932708427086258506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData17_7 : Pure.thinBatch 8 [250154048] [0x6461040011a21ac39ce831ce9c5f08be338c22f7ce118be30842718ce33502] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_0 : Pure.thinBatch 8 [55217216,74091584,80383040,88771648,90868800] [0x13419086c8052a6c09a05af62c64b0ceb514c6a9d4635cb762b3bc692ac6538e252501,0x471c2cb08b9e48e281e6d8a2482071c6278a079b62482079c8a0820922927a30604,0x4b2a551d2cb08bfb568369f968365fa8963c8a86a888fa9caf404,0x112b94ca5b24001221a21ab9c59e6627a8ba87a265e5b492571b4288617dba1f85ca21968934609,0x4240381c249053053ba89a465c5909a489c75a5a489d79b62279f75b9229688a3968b34601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_1 : Pure.thinBatch 8 [97160256,107646016,120228928,178949184,181046336] [0x305203a19a9294330b08cf594c49992a39cd5ba1494e9174a538be9593f137ca12501,0x49053613040463054bda2c8358bc499063153841ee6d21294a30842729d297502,0x2e0043642289113054f61064b28eb314c6c9d6b524d862b36c6927464f8ca12501,0xb6cb08bbce8e82dcabd1d05b9588418c4521284250842f2b529c504,0xc841652000253053f794854ab988786b88766c8aa69888ba8c8c402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_2 : Pure.thinBatch 8 [187337792,195726400,208309312,212503616,216697920] [0x8412d4042643443b9c91e66279aba47a265e6ae89e7995288617dda1f863a218e89b2609,0x140b08b08bf5b0c49984a51cd5b9567314d44a538ce9595b13cca9c501,0xc0486840822cb08bba9f484daec499064a13841ef7521273a308426f84e54502,0x2c50b08bbb59283a4fbd1d0739b88420c6521083a508429095257504,0xa04328b08bf79b8543b978787b98765b87659888babccf402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_3 : Pure.thinBatch 8 [229280832,237669440,241863744,246058048,250252352] [0x144808a0caf29144b28ea51d38ba167524d849cf8be927464f8ca12501,0x40963c5ad90913214ba90d84e95c62506315ca418a44e0f73630842729d297502,0x12eb0b08bbb1ae849d1c521064197941ce5d21083a508429095257504,0x844148b08bbbd4c836729ca107bdd8a424c6521273a308426f84e54502,0x5325a05af9758456b978676b98876b8a989888caabac402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_4 : Pure.thinBatch 8 [258640960,74124352,78318656,90901568,95095872] [0x25305a05af214c4d192b52546c9d494dd174a4f8be8e93e4f8ca12501,0x101852ca490a510961a21a9ca3083daec499062a13841ed7521293a308427385e54502,0x368a1200004c8dc50b08bb9788687f948449b88867c8aa69888ca8c8b402,0x5080220c64911a05ab52506b94cb49ce6a9d283ded74a118be519ca538e294501,0x608412404c231a05aea685486c867568a89978a8997aa89c99a8a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_5 : Pure.thinBatch 8 [189467712,195759168,241896512,258673728,212765760] [0x84c028c80421a21ab524a6b952b494e6aa5273ded86273bb6519be537e1d2501,0x4a05305a05ae6a85684c86976aa87776a8997a98aa99a8c401,0x4b04245a05a9b9f08460fc499063253841ee7d21293a30842727d213502,0x12ca05a05ae4685a86ea6a56aa89778a8997a789a97a8a401,0x28800840b08ba29929c652f618963156731cd64a518c69294e5194a54501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_6 : Pure.thinBatch 8 [216960064,246320192,250514496,208768064,212962368] [0x4a00221a05ac68a9766ea65686a87776a9877a989a9aaac401,0xa00a213053c64697aaec85664ea6854a8977a99aa89aac401,0xa01a013213ca867566ea65464a87776a9a99aa9acabaac401,0x926da21aa228a4820698a2292081a62892081a6288206968e08208e082cb34606,0x2544b08bc319083290bce5092d979424b65210732508428e85e98504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_7 : Pure.thinBatch 8 [217156672,242322496,250711104,217222208,221416512] [0x100a0800da21ac4a54831489c6507b593941ed6520e62a3084273a5f1c502,0x19b76221fc39cc841d0c4a9083158a420c5621072a7084270862dc506,0x1620800093213c39cc831d09c6508bdd39422f7521283a308427184e54502,0x144000028b08bbc6338318a9be30741d38c20e74e0e7323084292a5298502,0x23910040863443f31924ca4cf32524c99e94a49661ef7a70f7cb0f9625e509] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_8 : Pure.thinBatch 8 [225610816,250776640,120818752,225676352,229870656] [0x24020208b08bf22d44d0c8b31d46da949364b649d16b68ead24d762d6501,0x28b08bf7758557b798797b98977b89979888b99b9b402,0x201089403443ec465686e686564caa978a9877a989a9aaac401,0x4200221a21ab52546b948b4a8e6a91293ded651ce5a6519d253a635e501,0x900205a05aea6a5484c8a7564a89978a7675aa8ac9caae401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_9 : Pure.thinBatch 8 [242453568,259230784,251038784,242846784,251235392] [0x4801045a05a9b9ee84611c4a9063153941ee6d20e73230842729d297502,0x4b053053e4645a8aeaca564aa9776ca675a787a9aaac401,0x202013213c6869768e6a56a6a89978a7897a979a89a8a401,0x2cad3213c49cc8418ec3990831d8a420e6621093a708427086298506,0xa018093213c49cc8318e9bdd07b9f3942307d21294230842728d253502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_10 : Pure.thinBatch 8 [259755072,35985472,44374080,80025664,92608576] [0x1a21a21aec645646e646546aa9998caab9a9a9aa9caa401,0x68a0c8688a6081d82081dc2881871483081c61482982081daa29a0aa683282960c,0x8a15650b534c619284e903a740ccca6b1a7515dabaa7996147b471b4117288658dfa249a1d2c9728e8609,0x2d18d42c8688a668e075a5e0b2681a69482981d69782482081e9a39a0a69832824606,0x126e3324450688ccdb053610cce0a6aa19841aa8521083b339c2d386614506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData18_11 : Pure.thinBatch 8 [107288640,111482944,214243392] [0x20128012c0924281611ca669a7635daba47997947ae89e65a8a885f8dfa219a1a237f28e8609,0x30996542806182d1099c9a51a8dda5abaa8997948b491b7119287e175fa2199fa23872768609,0x1114c8688ca9b09b610e5a0a82a19835aa8521083ad09c2d386614506] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_0 : Pure.thinBatch 8 [231020608,111515712,174430272,187013184,231053376] [0x8a59818ae40824522c8688e8885558ca86758c87658a8887cab8cb8e8a403,0x20161406a01b8a1b1a05a94a107bdeef5a89618d4935cb649cf6b692ad6539e2f8501,0x20b1042510c291a05a94a507bdaef6289610d6931a8549cf6b692b56549f338501,0x13022020d924b0a305389c79e8618e2d2aa186d152691c7586a475e69b9229a58a48eca68601,0xb2814d32582d0942107bdf0e5a8a69d14935cb649cf6b692ad253962d6501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_1 : Pure.thinBatch 8 [80255040,82352192,88643648,97032256,170432576] [0xa653b6d29bb6a28e38a27171408cc8888668b878887c88668b8887a888ca8c8b404,0x12532cb08bc2482481861492082079e72482079e82481e79c8a08209e59a79ac604,0x208688c20620624720a6076082077082461c82982081da9e8a0aa282a82960c,0x6180809a1011020828530cb08bc4210631909c1f0841f4841ce84e1083e92942b385613504,0x26cb08bc1c81c82081cc2072082073482059683082081caa0820be582f830614] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_2 : Pure.thinBatch 8 [174626880,187209792,237541440,241735744,250124352] [0xcaa25824d1ad33308bc1ca1c81c51c9de7e08637ec7a06967a78218df9208209e586f8e7608,0x1482642c1c81c62081caa07a28207ac82069a82a8a081eaa0822a6382982a60c,0x24990b08cc1c41c828a1c92482079e83492059692481e7a08a08209e57a77a4604,0x15c0a0ca096308bc1c61c82471c9e27e07e17ec8a069e8a781f85f9208209e17e7867608,0x22cb08bc1c81c81861c9208208a282482079e8248228a08a08209e58a78a4604] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_3 : Pure.thinBatch 8 [53057600,80320576,88709184,92903488,95000640] [0x84128e6ef3870795eb4053bb0a1665c516d2a5186d152669c7586a8963a679229a58a48eca68601,0x5c2654922cb08b9e68de81b61eb267206947277a06d87a48229208a08209e88b0924604,0x112c24d71d64001029a21aba671e66261eca669d7516ae7a26587a886195fa1f921a24874968609,0x97b457fc1a04e23e4689a308bb9a5a265ea22cac6a37516b47256d07287e195fa2171fa24874968609,0xd0580c52ca10a714053f49544b2469420f7bdd474e2ea49cf8b6927d6509c9f8501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_4 : Pure.thinBatch 8 [97097792,111777856,174692416,178886720,187275328] [0x30501d21aa89928313053bac99c65641cb2671a5d172479d6d87a28a3961925a22a2c8f4962601,0x9a446cd4c2001b13054fd748564f948544b88768c8aaa9888baacac402,0x124046c09b082ae3062bd6cc834ecbd99069d986418665212b4a308427597ed4502,0x10a90c08bf7b68376fb68736f68336c8aa8a888fbafac404,0x530c480125111a05ab9871e66299ed2a7246d172e7a26547a88618dfa1f761a268728e8609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_5 : Pure.thinBatch 8 [195663936,214538304,216635456,231315520,241801280] [0xa2130510d1f3acc499cc942118be147356e74a538c6958cb129ca32501,0x9c51408cba9b283a32e599082997741cb75210942508429285e54504,0x5a01928a0caf67b8564ca68868b78768b87869888baacac402,0xa2830510d1f11544b254e59969b59474e2e749cf8c6927ba507ca32501,0x8c6d308bbbd8e849eebd1d072dd88418c85210942508429285e54504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_6 : Pure.thinBatch 8 [250189888,258578496,80517184,82614336,97294400] [0x45b29a05afa958435ca68646b78657b8ab99888ccafbb402,0x25b08a05af390c4d1cc94a117be16951b094a4f8c68e8ca507ca32501,0x1b4102d0d421082d70e418a8419a8416b8625083b1084b5586a1850a,0x4848171822181220b8d426111a21ad521272d68a420e73992841ef84a0f7ba518ca93a5298502,0x18680dd620a409282426aa6c029a32ad5a0e42d6eb41ca6b5d2841ef84a518c314a4a938d232502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_7 : Pure.thinBatch 8 [107780160,187471936,191666240,223123520,225220672] [0xc0dc840091451043283d305946256d4b9859991c5a69a47629a895d8e791e8a589f7628e8601,0x16602d25204912090004994c1d9865886d865886c88668ca888d88ab98b8c404,0x4840825a21ad24a9851b4588a279d7dd7a671a7587249629a3a23a658a48ac9a4601,0x4213511243200443213d145a47256e4ca669d7636ae7a265e7a88617dfa1f861a218687e8609,0x108124221ad1c5a86256d48a27a17e18a67247629a476279b91e8a589f7628e8601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData19_8 : Pure.thinBatch 8 [231512128,237803584,241997888] [0x24909124005a2c2d2a1272d72b41d09cdd2841ef84a0f7c2518c2937d1f2502,0x3000e011010260a41244968b443d30ce956aea520e73a1c9394a94a0f7c2518c2937d1f2502,0x100944221ad1859c9256dcba47997a27ae89e65e8a885f85fa217e1a217e8868609] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_0 : Pure.thinBatch 8 [250386496,258775104,231577664,242063424,215160896] [0x121a0cad320e92d6ea420e94a12841ef84a118c24f7c2938d232502,0x243213d245985256d889e79d85f7a692676292495e8a3a1d8e589f7a28a4601,0x51012019099942107bdf0e598a69d94735cb74a519c692aca538e272501,0x940140a05a939d08c630f618961996731aa74a519c692aca538e272501,0xdb4910d1e421082950e421052a1c8414a86210832d0843f987e1850c] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_1 : Pure.thinBatch 8 [217258048,223549504,231938112,242423872,250812480] [0x25224b08be421482948a421073a14841ce8520e73250842f5a5e98504,0x4888688e295055a10cce135361984d4d8521083acd8433385a14506,0x52248688e421052950b42106b616841ad8521083ad39c33686614506,0x24b08be294c85a0cbce505ba579416e9520e84250842f275214504,0x1224b08be420c8294ca421073a14841ce8521294250842f595e54504] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_2 : Pure.thinBatch 8 [231970880,242456640,227874880,232069184,242554944] [0x901204900901a2c2c8886668e8a8554a88778a8776a998cbacac402,0x4a00044a05ac6668a88f9b8454b98678b86769888caabac402,0x648688cb5b06b670cb60d9b61984dad8521083ad0842d085a14506,0x41820a6436090902c8458e8885558c686978c89678a8887c9a8ca8c8a403,0x108104044221ac9a69a8e375ab9c89989e8ae8a265e8a87df85fa1f85fa217e8868609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_3 : Pure.thinBatch 8 [232101952,242587712,104273984,108468288,242686016] [0x9082011099942107bdf0e2a8a9b51474dd1a49d17b68f9525074a56501,0xa04140a05a949d07c5eef2289a30d6751b2b49d17b68e9564f6ca78501,0x8029182190b48c85a04012060b08bb414e84e6ea420e73a189418c94a0f7c2518c2937d1f2502,0x101024140221ae714c534ecf29896199494e3494a519c692aca538e272501,0x120840a05ae114cb666cf5a89332949356e949cd7c69593b136c9f2501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_4 : Pure.thinBatch 8 [251074624,259463232,242784320,242849856,247044160] [0xa0582d0e8868556c886668a88778a8998a998cb9c9a402,0x1050298e414c54dac9420f7be1494dd194a4f8c68f94a507ca32501,0xa04848a05aa498e84a0eba1b0a4dbca414ca4e0e7c6308429274df3502,0x120848a05abd54c84dacba9909b598a4192a520e94a308426f74e54502,0x8dd08df75686a6f568a66fa866ac8888a888c88c8c404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_5 : Pure.thinBatch 8 [251238464,263821376,107781184,189570112,225221696] [0x24b08bfa758545c668866b98789b89a99888ba9cab402,0x104b08bf394c4b28c942118be1494e2e94a517c69274a4f8c9f2501,0x80d2408209683443a524e73dacb51cd73156839ac54a308c65194e529d2b8501,0x80c2283049483443c8a66758aa87776e86544a9897a9a9aaacac401,0x8101681082642a425273dac94a0f7bdd6939ac549ef7365194e529d2b8501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_6 : Pure.thinBatch 8 [241998912,258776128,231545920,242031680,232102976] [0x1008481083443a314e94e34b624d6395ea312c349ee7b6528ce92aca78501,0x404c0083443c8666978aa87776ea8564a9787a899a9aaac401,0x3052648298458a8887778ca66758c87656a9897a9a8aa9c9a401,0x101024044221aa6689998ec65648e86546a9897a9a8aa9c9a401,0x9288458a8887778caa6754ca7654a7765a9aaaaacce401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_7 : Pure.thinBatch 8 [242588736,108469312,242687040,259464256,242850880] [0x21044221a939ce8c632b528d73156a39ac551ce6ae5194e529d2b8501,0x111024340221acc666758e665648ca9786a9897a9a8aa9c9a401,0x24840b053c466ab98eaa5468ca7566a7677aa98ca9a9a401,0x500110d1c8666978a887778ca9676a9787a898a99a9a401,0x4848b0539c5ce845f09b9d08be18a418e6520e83a308427194e54502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_8 : Pure.thinBatch 8 [247045184,259628096,263822400,170440768,174635072] [0x4844b08bb7778798b778978fb8554b87769888b9abac402,0x908b053ea445a68a667978eca586ca697a798a89a9a401,0x908b053e66656a8a889978ca9766a9877a978a89a9a401,0x6c3443a1e81e82081ea207a08207b481659682882081eaa5960aa582a82860a,0x22822821572ca084058e12a150a0cb443c3b0e6310e93a118ca1c7294674a3194293ac6958ea52502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_9 : Pure.thinBatch 8 [241743936,250132544,111786048,178894912,250198080] [0x10120090810810c3443c390ea520e94a0f7c21c9294e949ef842938be917ca12502,0x480488a2048112c308bc3a0e8318e942108c614839ce84a118c2518c2938d232502,0x4041c2a23090c3213ca669786ca67656e85648a8999a9a8aa9c9a401,0x805168a003213443a4ace6ad8ea59cd62dde624c664a539c695acb179e272501,0x500c308221aa4a4e7b58ea51ce6add67358a74a329c6529c69596272501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_10 : Pure.thinBatch 8 [247052352,251246656,259766336,238601280,242795584] [0x4944308ba494e9c64ea29d3945dea258ca49cf7c69293a517c9f2501,0x1083213ca669766c46a976ea568aa7899a987a98a9a401,0x1008688ca866756c867656a87778a99a9a9a9aa9caa401,0x6db443d7778887d778887d78887d8887b888b88b8d406,0x49221ad1c71c82059cb1e7a08227ac7a08227ac82089e9e08209e082c8ac60e] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_11 : Pure.thinBatch 8 [251184192,242861120,247055424,251249728,263832640] [0x32408bd1c71c81659c9208208a28248208a28248228a08a08209e58a78a4604,0x24020820849b213f5b913edc89e9259a4b2c92c9ee302,0x125145b08be31ce82a4ee39d0929d77c2317de118be90842ef8de37508,0x24a05b40be518c8290ca39d0731d38c2538ce129c6308429495e73502,0x900820809b213e31ce52a4ea421293a128463084a31842937c68f8ca12502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData20_12 : Pure.thinBatch 8 [120245312,241880128,258657344,242863168,247057472] [0x80ca28a0014c3443b628a6b1caf60cc4b0d65398d562759de528ce92aca78501,0x12ca28b08b9b9f0845f0c599063997641ad6521294a308427194e54502,0x25908b08be4685a68ec6a586c69676a8999a798a89a9a401,0x92c213c4a4c8414cc4990829986420a66210b4a7084270872d8506,0x272408cc319083290bcdd092dd77424b75210942508428e85e54504] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData21_0 : Pure.thinBatch 8 [251251776,251317312,255511616,259705920,259771456] [0x1093213c4a4c8314c9c5d07b5d3741ed75212a4a308427395e94502,0x28b08bf9958445b778687b78867b8aa99888caacab402,0x200443443f318e4ca4ef31d24c9de74a49762318bf0f7c70f8e238509,0x108b08bf22cc4d0ccb32546da547364b74a4f9c68eaca4d7e272501,0x213213b524c6b94cb498e6a99273ded75252ace519ca53962b4501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData21_1 : Pure.thinBatch 8 [263965760,46470336,77927616,92607680,107287744] [0x1013213ea665486c867566a89978a9a99aa89c9aa9a401,0x146407b04276d9ce8a8a0a780edfef87a659c1a0d1caa87557caa6646ca7555c7755a9a9cbaebc402,0x44ff3053c812447024d03fca06bb316c8055a1099a4a547b5aba4a8e73194a3dad5e1cc5225194a93adada502,0x574b16dc09335e7cbb20096a5b365520144bf43458ca685779c8a5757ca9775c7755c9a8a99cac402,0x2182c52d1204a4151e12672c4c222aca687957c8a6846ca8686c7755a8a9a89ebc402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData21_2 : Pure.thinBatch 8 [111482048,115676352,128259264,214242496,228922560] [0x28c8c810d00e38119340569831505aa39cc8be71a4a8e831d4a3ded6e1d053250946508da74502,0x80c30109b0d0850688c5a546ace9b4a8d6215293dcd6d1cd52e52a4e96af338501,0x80c50089b0c9050688c49cc5b62f9420e7bdf29460f7d25173e92846508ca32501,0x1606c15461a8c2d012d01960955c053c6689779caa6866ca7775c7755a899a99cac402,0x80a3002230d3850688c3a546ade9942108be3293dcf6d1cd72e528ce91aca58501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData21_3 : Pure.thinBatch 8 [249894080,80319680,86611136,92902592,111776960] [0x205921305ac29cc9b62fb4a8d93a1293e0f7d1d173e4f8c2508ca32501,0x3b55416ec498cd582062998bb053ca8a8646caa8644ca8664c86449888bbbfdf402,0x21021baccb5824409092428221aa4a12741cca4a4f7b574941ce651ef6ae508ca51952ba502,0x2d09230297201abc32c296d504d2d1f15072a398e74254a52517b578a49cc4522f6ae507ba51952ba502,0x1962d81288945c08bca868686ca88664ca8664c88669888b9bbbf402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData21_4 : Pure.thinBatch 8 [174691520,180982976,187274432,241800384,250188992] [0x2197b4ccd666ce065a4a928398aa525073158a418a3520e62a3084273adf3f502,0x1a481258aa6da8ca053c686868acaa8864ca8664c88649888b99bbf402,0x4a0080046c02520cb053c68668a8caa9755ca8664c9755a878a9acbe402,0x221921948221aa398e84a12a525073998a418e5520e73230842719ce77502,0xc1080908422cb099c8888666ba98765ca8664b87659888babccf402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData21_5 : Pure.thinBatch 8 [86709440] [0x29806b1ed76811c80428e67619329996218ac66a6a86ca69579c89577c7975a789c98a9c402] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData22_0 : Pure.thinBatch 8 [107680960,189469888,246092992,250287296,97293504] [0x1ae02816cb54481272a05aca668868c868668ca8686c88869888b99b9b402,0xc2c080001301c25108b099c6666a8aca89577ca9575c9775a787c9aa9c402,0x20592ca4102c2c66688a8ca88668ca8666c88669888b99b9b402,0x520c03011212990d1c8888666b978678b98676b88769888caabac402,0x890d830891140574155c40dc49d25b56f9420e7bdf2846117c9ef73e929c6528d232501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData22_1 : Pure.thinBatch 8 [107779264,116167872,189568192,191665344,197956800] [0x9013264483648212702213ca667977c866886ca8686c9777a889a89a9c402,0x80886c1050283c5a4e6ada9b49cd6395283dcf6ca31846528ce92aca78501,0x5005c40188186400029940bc666797bca87795ca8684c9775a888a8aa8e402,0x2010c2050283c4ad25b56794a0e7bdb6931ac449ef736929da52a52dc501,0x80896c0050283c3a4e6adb1942108c5f283dcf7ca3183e528c29284a12501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData22_2 : Pure.thinBatch 8 [246191296,250385600,258774208,95229120,112006336] [0x104204b043013450283c6669799ca86886ca7775c8866a889a89a9c402,0x1050058283c29d29b56fb49cd9521283e117ca2f73e4f742528d232501,0x208050283c394e6cdb194a107c5f6949b274a2f83e4f8c24f8ca12501,0x511191488822046f155d443c4a545ada99420e7bdf293dcf6d1cd72e9395292aca78501,0x41010649b2a4c940110441d283a49cc7be31a398e84254a45ef6e2507325083e508ca34502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData22_3 : Pure.thinBatch 8 [116200640,189600960,191698112,197989568,227349696] [0xb40408a2d305ac59cc6b56fb398d73212946117d25193e51942528d232501,0x9125c4820408808902584c8a49cc6c5f3a398d8be74a49d06628e82a8f8b65094a16502,0x140128b01305ac3ad46b567939d08c676a39ac451ee6aa5194e52a52dc501,0x28120a0990d1c4a4c5adb1941ce7be3283dcf7d2728ba9393e9284a12501,0x284059a5d013802250048b2c40bc6687799c867979ca9775c9775a887a89a9c402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData22_4 : Pure.thinBatch 8 [231544000,242029760,250418368,258806976,263001280] [0xb4842110d305ac39d46b56f941d08c632846117d1ee6ba51942528d232501,0x24008120a0d344321ac6689977c86688aca8686c9775a887a89a9c402,0x41921a053c2a549ada9b398da4ad2945cf6d24d72e4e7b692aca78501,0x2042243213c494c5cdb1939ce8be36a51b27526e8ba8e93e4f8ca12501,0xca218283c39cc6b66f942108be329460f7d25173e517c24f8ca12501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData22_5 : Pure.thinBatch 8 [250451136,250549440,242848960,247043264,251237568] [0xc00845a21a0ca9421083defb524d73154939cd5c9ef7365194e529d2b8501,0xb40046121a0caa8888777ea65468a87677a9987aa98ca9a9a401,0x4a08948b053a498e849d0a31d093a18a41927520e83a308426f8ce33502,0x145145108bc68686a8c688a68ca8686c88669888b79b9b402,0x24204028b053c8888666b678978ca8686b87769888b9abac402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData22_6 : Pure.thinBatch 8 [259757248,92909760,174698688,183087296] [0x4a04b053e8465a68a888777caa697a9787a798a89a9a401,0x24441afbfd37e221d08adfcb9246d8c3076b741209116c71a8940e2486b2ac2d246e4d248de8dc9a46f59349ae302,0x24919127003224644886d3819c8888866c888866c86688c8866b988b88dbd404,0x25c0090002120d3419c42907298c9421083df48398e74a107be528c6d39d274502] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_0 : Pure.thinBatch 8 [246001856,250196160,120303808,229355712,246132928] [0x42408648251008458c318c93a90a4a4f8b5f493a0e851f16be508c24f85232502,0x630100020c3213c41909398c9421083df483a1294a107be507be518d274502,0x4044b6c1051710283a520e739edc49cd5b57283dcf7ca31846528ca929ca54501,0x120200821a2c2c88a6675ca87566a87677a7776aa9acabaac401,0x484410caa318e94a71c5a4d5adb69358c749ef73e529469395252501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_1 : Pure.thinBatch 8 [262910144,249213120,251310272,259698880,263958720] [0x1003010688c8866697ca87566a87677a9978aa89c9aa9a401,0x512404410d1c8669779c669797ca6888c7977a888a88a8a402,0x201010688c514e9b5aba31d273db693652a49f18464f7ba5194a54501,0x201010688c31d26cd6da41d274e32841f18c9f173e4f9464e7d252501,0x8010688c8866697c689766a87899a9978a978a89a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_2 : Pure.thinBatch 8 [189478080,250295488,251311296,255505600,259765440] [0x100129b4184434589425073def94a0f73df892d6d5c9ef7ba9394e929ca54501,0x3032884d1304099a8888777aa87677ea5464a7776aa9acabaac401,0x28828108ba8888777a669899ec5664c6765a99aa9aaac401,0x210200448443941ce84631939d184638b35ad5d9ce6b2518ca5194a54501,0x861a20221aa8887877a888777ca6675a7776a99aa9aaac401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_3 : Pure.thinBatch 8 [242863296,247057600,251251904,249220288,251317440] [0x2404926db21ad2491bd248de9237a46ec92c9f7302,0x24209221ac318c832d2a4a50931d49424c7521263a308426d7de73502,0x2922490d1c42108318ca4210839d48420e7521073a508429295eb7504,0x4a25205ac866868ac6686a8ca8a66c8a669888b77b9b402,0x140028908bc8888666c6686a8b98967b89679888b89cab402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_4 : Pure.thinBatch 8 [255511744,259771584,251352256,255579328,259773632] [0x49002008212213c86668a8c6686a8ca9957c9957a878a78c9a402,0x80180c021221ac8886866c888666a88877a8877a899a99cbc402,0x12890d1c8888666b778779b78797b89779888b99b9b402,0x8408443b29ce6d292c4a535adb2845cf7ca2f73e4e73e9395252501,0x105108be84a5a46a888777c6a6b9a7967a7a9a78caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_5 : Pure.thinBatch 8 [266065088,266130624,264101056,266268096,38047880] [0x105108be866566aa888777a89897a9987a997a98a8a401,0x40088443c39ce6b5b3942108c5f2846117ca3183e518be517c9f2501,0x804221ac8866697a887877a88777a9978a989a89a9a401,0x200200688d246dcd2371e8e37a36f5b75bae301,0x38d12d18c4211cc20d841b0cc20d841b884190866106c330837108661950c] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_6 : Pure.thinBatch 8 [40145032,46436488,56922248,113545352,153391240] [0x489442211c9260349301a25a501ebd80f5a4e8101cc08149ec07b269407ad2740814a4e4715,0x52211088ca099a8146a0a6081d82076a7a061e82a8247a0a6081dc2482a82960c,0x24843211ca981a5e0697a6075a81d6a48207a08268e0823a608e39208268e9606,0x219088ca069a81a6a0a6081d82076a8a07a282a8227a0a6081daa282a82960c,0x488442e36106c20de420d841ba8417086a105c3908375086a1c50f] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_7 : Pure.thinBatch 8 [157585544,191139976,46502024,52793480,109416584] [0x1242211c8de04c6f01437a501ebd8119ece8101cc08149ec062f69408cf6740817a352715,0x243211c8de0346f01a37a5021bd810dece8101cc0814a1c07b0e94086f6740814a1d2715,0xa7305bf6b7ccc9abcc928087b979ba111e0ca999d75451dca38da6916a87df65c7e87e271fa2295fba88b4968609,0x2720269f8da6ac729aba7f32b9dceb8aed5814088eb855885e885855a88788c9869c899a88c9c403,0xb2dbc621eefadfe8e1860e5c69778aa2e088c976918dab23ca3b1a8d16a895f7dc7f472541ca1f95fa1c7f4968609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_8 : Pure.thinBatch 8 [113610888,157651080,161845384,174428296,191205512] [0x2c085c2140906e1442211ca969d75a51dc9d8da7516a88617e48687e171fa2195fa24874968609,0xe390c0c3aac90b149458449888442b4e136c14db426d829b2841f0851d05ba90a465086a94503,0x2934401349b44a7088c4c9799d75499dc9d99d9947687df6627e87e265fa2289fb9c8ae8a8609,0x6b6120218600892137026843516a8e585b885e8b5858a88788c6869c896a88c9c403,0x153b0180bcc20d6c1adcc26d829b4841d085a106c2d09c29086676506] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData23_9 : Pure.thinBatch 8 [214274184,228954248] [0x6db8a542a2a16284582a1c976a38da6a3ca38da8da6a87df7e27e87df65fa1f89fa227ee8a8609,0x658292250281c9769d75a99dca399d8d47688617de8687e165fa2189fa1e86e8a8609] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData24_0 : Pure.thinBatch 8 [191729800,229478536,52794504,59085960,77960328] [0x360301a251000242211eb855855e855855a88788ca89ac8a9a88cac403,0x305a088208442c976a375a8ddca369d8da7687e17df86885f7e1a2185fa1f868868609,0x2db54114981091068140bc5ecd6b5c7c59cd6b4f6739ae44a3184e518ce51a4a7c501,0x15419aa30ee948c8b009901ab44c8c464b5ae519460f7bdf27bdd07d27373e937be8f84a32501,0x849305082962d0508012287190a3a4e518b5cbb4e506b1548c5ae5ca0f73a4f83a92ad29a502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData24_1 : Pure.thinBatch 8 [80057480,94737544,111514760,113611912,119903368] [0x138cd530d52748e9de41e01d18463c5dd56b4cfc3ead699d27c6127d1ce4be51a42548fa52501,0x481a1981c60a848aa141ac66535ad49e4e8a520f28bdce6c9ce6b693a5294adad8501,0x311a75c202889062742213c464b9ae49946107bdd27c5d06d1d37524e8b68fac9f8501,0x25434aa05c01894804b7117220a960ac9677769c997756c99785a8877a897a99c9c402,0x43499901285821742650c454b5ce519420f83df6a51ae7526e73e8e7be518ca32501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData24_2 : Pure.thinBatch 8 [157652104,174429320,191206536,216372360,224760968] [0x4118da0620606c160ac5ed56b4c7c5aad698f6a39a8451ce4aa51a4e54a7b9c501,0x65b12405220140a053c3ecdab5c79422f83e16751ae449d184e8e7aa51a4a7c501,0x6180c329024828140ac9a77765ca97755c88664a8878a898a9acbe402,0x659080288442c46539ad49946307b9d28c5ce6ca2e6b64e73694adad8501,0x61824148140ac45535cd519422f839f6751b4749d16c28ea3e4e8da12501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData24_3 : Pure.thinBatch 8 [266704008,38147208,40244360,57021576,115741832] [0x402289011088c3dcd6b5cf9463083df28c6107ca31842518c2518ca32501,0x2390dfdc18779b2fa18131bf4eb240b55d4d8d4088b8878878d985589d89585b8878d985d89b8d404,0x2bedea6e8eabb62e4eb07c9810d10bd0284b1da5ca5d71189e85d82192876775d522761865a1e7548a1922974601,0x24cb051242504094996da0d0281ebb65565ca75577c77575a9989ca98c9aa9c402,0x2096030910d0281e4e6c99d87945f06bdd27c5af6c9f38ce4e7b713bca78501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData24_4 : Pure.thinBatch 8 [228988040,233182344,266736776,78058632,107418760] [0x20a6c02012d0281c7787787c986689c89686a8878c986c89a8c403,0xb6892d0281e35b46b50d945f084a327c612849ef6be51942528da52501,0x36890d0281e35ac6b58d94630846328c61184a318c6518c2518ca32501,0x1a5b5cbc90980b6daa282c1898a8194e317b5cfe4e8a3a2128bdae7c9cd6c294a3f168da12501,0x3acca654da018889a1a21193def8c60fc4a6b5ae528bdcf849ce746939ba937d1f2501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData24_5 : Pure.thinBatch 8 [180819080,229053576,78189704] [0x4e261d92805145891028193e2f8be0fc466b62e52841cf7c9cf746929ba93851f2501,0x17130622d0281935ef8c64fe4e8a522728bdce849ce6c693a3a947d9d2501,0xa66dc0edb17fc13be70a95a582607e4304caa053ac2309360c9c1f083e15849b064e107c28e832b0a4e18504] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData25_0 : Pure.thinBatch 8 [82384008,94966920,99161224,172561544,174658696] [0x281856060d11b32909a211d25925a144508a186275c72286275d72289d71c91b699a29aacb2e601,0x8881a0181034024216b69311c213d8786687b878878d8a685b8878c886c8ab8d404,0x8051210281d2572561845c89f85e79c7e27e286382279e71f9239a19268ac8e2601,0x117315d12d88d03ac5a692e90d99203860876ec122455e213c7878878c878878e8a584c8878c785c8ac8e405,0x261d14314466430149a211d1bc1bb186c889c85d8a19ae72a65c322762866a1b751922aa29be601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData25_1 : Pure.thinBatch 8 [180950152,191435912,197727368,241767560,250156168] [0x2151a431498e46c4482211d1bb1b9106d8a1d7df91f8b276645d5287e47e2a1b7d9d24aa88ae609,0x824a010281d1ba1b71c6d4a1e7e185f8ee7a265e5288617e3a1f85da219a88f2609,0x8251010281d1b91b5146e489f8638e17e27de75f8228e385fa278dda237a27e2601,0x482211d1b61b9246d8a227df7df8ae8a26627287df7e2a1f7d9a1f8a88ae609,0x11082211d1b91ba146d089f85e8e19227e275f7227a386491b799a23aa292e601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData25_2 : Pure.thinBatch 8 [266933384,94999688,180982920,212440200,241800328] [0x11010281d1b71b6186dc8a18628a18628628618228a28619238a19228a2862601,0x28900408dc6e10510888a389f85e7dcb2972669c4687656dd5227a286591d798922a22974601,0x805c8886ab4ea30140d9464f8b9eec5db5634d86d56d349d28d28d72692b4a9e501,0xa65b04008169a050935d17c232e65966b0986d5ad349d18d28e72651a4a9e501,0x26192194822119460f8c1eec59b56b4d6751ae449d18d28e72651a4a9e501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData25_3 : Pure.thinBatch 8 [55252104,78320776,86709384,90903688,95097992] [0xad159844121ab6c462908743814c5e2b5b172c496c5ae327c1cf7d2739be929ba93851f2501,0x231a90ba83a2e5b10112286720cca299dd954756b2972645c52876551d5a27a5864918799d25c2292e601,0x106841dfad56820a42018b7b6b999064e14c4a35716d232b59d3539ba7550e5c9f28468c7b712a4a34502,0x28380005d8d928a6a90a111dc3d335d172949f1741f86d5746c9d27468d9ba8e951f2501,0x9541244ac5113082a1c24891845309da4e2f7b1eeb4dd0539b47c58f6ca128465083f12a4a34502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData25_4 : Pure.thinBatch 8 [107680904,181081224,191566984,212538504,216732808] [0x51c0a5482a0926ba204cb05cc5e2b9b16ac49735ad527c5cf751d39d24e73693a5296501,0x59c18ca4302b4d1106d308ca27a5b8d46daa296e351b6ac6a445a6247a88e489b79dd28aa4926601,0x61b01a28b240282211c7977876ca79577c79575a8989a787c9aa9c402,0x25a20449b6e02d80404d1088c5799896eb68568c79576a8988a786c9aa8c402,0x2cb010451088c3e339b16a945f07c212845cf74a2f73a4e73693a5296501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData25_5 : Pure.thinBatch 8 [229315720,248190088,267064456,78484616,95261832] [0x2cb042051088c1d335d272e6596531b86d56d6c9d28c68d73a9294a32501,0x65b01a09924028a050c757787acb79576e8a584a8988a786c9aa8c402,0x242480051088c45ed6b1ae945f073df2845f07ca328c6518c29294a32501,0x2c81136db8504012034d1088a4e4f8b5ebb4dd06b9547c5af5ca1184a4f83a91aca5a502,0x4025b6d8202288442c664d5ada9e4d8a530f27bdcf6ca528ce9395292aca78501] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_0 : Pure.thinBatch 8 [114136200,191730824,198022280,212702344,221090952] [0x2510864602611843211c5dcb6b56fc3d6d6add28c6117d2529c651942528d232501,0x860a24140ac5ecb6b567c596d6acf6639ac452529da5194e52a52dc501,0x8049088608442c464d5adb1945ef7bdf27bdcf7ca528c29393e9284a12501,0x10012d0208442c1dd3ab66fe4d8a9b2127be0f7ca4f8c28e93e4f8ca12501,0x8009282608443c1cd36d677e7193530fe6512c349f28ce4e7b692aca78501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_1 : Pure.thinBatch 8 [229479560,233673864,242062472,250451080,258839688] [0x840304a619208442c5697799eb68865c79775a8889a887a89a9c402,0x8011208442c3dd36b56f945f0841f27c6117c9ef74251942528d232501,0x24008020b442211c7679977ca77776c88686a8889a887a89a9c402,0x100a008442c464d9ada9945f07bdd27c5cf6c9f28ce4e7b692aca78501,0x1009008442c454d5cdb1941ef83df6951b274a4f8c28e93e4f8ca12501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_2 : Pure.thinBatch 8 [78582920,229577864,213030024,217224328,229807240] [0x4426045b29c08861828394e2f7b5efe4d8a3b2127bdaf7ca538c29493f138ca12501,0x1001281210281935f18c62fe4d8a532727bdcf84a528be9393a927c9f2501,0x25b05b41a0d209224a050a46309360ca46126c194849b064a107c28d82ed0b4a1a503,0x2049490281e4e74b1d04946326b9928c9ae64a4d6b28b62716d5b1e501,0x10102504102d8281c7786788c98a685c8a685a8878c785c8ba8e403] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_3 : Pure.thinBatch 8 [234001544,242390152,250778760,267555976,229872776] [0x105b290281e35b453510945f2849f27ca127c9cf6c291a3e528da12501,0x40449401090281e5568b68ca99596c99596a8788a786c7aa8c402,0x249090281e4e6cb1d84945f26bd927c9af649d38d28b72713d4a9e501,0x9b048442e35ac5359094632845f28ca117ca518c29193e518ca12501,0x41613248442935ef74652e4e96520f28c9ce6ca4e6b68d62e94adad8501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_4 : Pure.thinBatch 8 [242455688,108434568,230069384,234263688,242652296] [0x204940221193def84610c4a735ad528c5cf74a2e73a4e73693a5296501,0x4841300b0d9442602211eb568865c677776c99798a8889a887a89a9c402,0x108064a603248442c9786687c786687c8a786a8878c987c8aa8c403,0x100a248442e4db45290d93e2e739f27ca32849ce6be93a469495a52501,0x8041402211e1dacb598dc4a6b5ce528bdd1849ce8c69373a8e7ca32501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_5 : Pure.thinBatch 8 [251040904,267818120,242848904,268014728,91004040] [0x20a048442e366cb298793e2e8c6527c9cf6c9d28ce8d72e92aca78501,0x11050281e4dac5298d93dee73df28ca3184a528c6939469294a32501,0x8041482211c5d4b9cd6ac29739ad56a39b4a51ce9d2517364e75296501,0x82211c45cd6b5ae93df083df28c61184a318c6518c2518ca32501,0xd08b9044454018d160aa9887877a877887eaa544a9767a777aaacbc401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_6 : Pure.thinBatch 8 [114072712,187473032,189570184,229416072,241998984] [0x5090521d0da111662211945ce7c23193dcf84618a4dab5d24f6ba4f73a5295274501,0x458216c369088426a211a9867897a867897eaa544ca758a767aaacac401,0x320a294920c16c345c211a7887879a878897eaa544a9767a776aaacac401,0x10594902c844393dd07c231945f0841f894dab5ca2f73e4f73a5295274501,0x808168045a211a7889877a877898eaa544a9767a766aaacbc401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_7 : Pure.thinBatch 8 [114662536,225811592,230005896,242588808,230071432] [0x21005a042211945cf7c21193e0f83e189cdac5ca2f73a4f7ba5295274501,0x4808948140aa9897867a897867eaa544a8756a787aaaecc401,0x4a28844293dcf7c25194630839f89cdaa5ca2f6ba4f73a5295a94501,0x42051442211a7879887a897878eaa544a8767a776aaacbc401,0x348b250281945af74251935ee84a3ca59a854a4f6ba8f6365295a94501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_8 : Pure.thinBatch 8 [248945800,86582408,90776712,94971016,124331144] [0x5940221908893def8421193e0f846189cdab5ca2f73a4f73a5295274501,0x45140ac2072072081cbe06e081b83081c82072f8206e0c2081caa082f830614,0x62a97cb6bbf24c8de46983bc2472472051c9df7df81b7e77df8237e77e06df9e08df92082f8e7608,0x208281c2072071881ca6076081d82a81e8a07a9820760aa281eaa08a982a60c,0x1186260cc2871872061c9de6de81b7a48a08228278a08e29208a08a08278a4604] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_9 : Pure.thinBatch 8 [258548872,95003784,122266760,174695560,191472776] [0x2c40d020868131c211c1c71c72071c9e17e181f86785f8217e78607e19e085f920827867608,0x1b61800348905140aba679e799798ca36a375a4687df85f7287e17e5a217dca21928974609,0xacda4411a0d06102e140afa55585ac868866b99896b9898b896988b8c402,0x46a30832c948b214bd66c9c187bcd93830f37460e5d1d095a7072e30852df502,0x1b65225140afac55853ca68864c66864b989bb899988bbf402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData26_10 : Pure.thinBatch 8 [258581640,266970248,86713480] [0x25b25940bf7666867fa6a863c88886c888ac886a88caf404,0x48908a211f398c6258e946118c1f28c65184a328c6528c2928ca32501,0xd731d2797363d3136e38dc18508922814928a610442c8787887e868568c87887c8978c887c98c8c405] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_0 : Pure.thinBatch 8 [90907784,95102088,124462216,181085320,183182472] [0xb439448584d841320a211d286e46dc41bb9e79e6567a87df8647e87e16dfa2191fa25874928609,0x120b6032024d028a211d2c6dc6d071bc9d69d45a76885f9217e88657e1a2485fd25928868609,0x28201020a211d306d46d851bb9c59c6567228e18a38688e59e38a28e19258a88e2601,0x20d00034180592c900a211d9868568d868568b87887c8a88b887da8c8b404,0x21008a00a211d249589546118a17a175e7627a175e7247a58e689d79ca25a649ac601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_1 : Pure.thinBatch 8 [191571080,220931208,225125512,229319816,233514120] [0x5140100840a211d32ae5c9cba3a12742547b62f6ca308468f8ca507ca34502,0x16c00432484d140ad086e86eca1bfa65a64569a27a175e8647a58de89d7a1a257647a2601,0x144141140ad106ec6e861bba45a46669227617a28687656dd89e8a191d7a48a2601,0x145101140ad146e46dc91bca36a375a8e87df85f7e87e17dfa217dfa218687e8609,0x101140ad1c6e86d851b8a17a18628627a18a386479d6de8a28e19258a88e2601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_2 : Pure.thinBatch 8 [258679944,267068552,258712712,221095048,225289352] [0x21140ad186dc6e471bba27a265e8a885f7e17e88617e1a1f85fa217e8868609,0xa211d246d86d461b89f79f75e7e28a18e28648a58e28a38a1a258e48a2601,0x21001220a211939f07c611f51944b0d27c5cf6c9f28ce4e7b692aca78501,0x124145140aa299294252fe56a82d576b20d64e508ca9094a3084e54502,0x164245140ac66a8868fc55875c66886b9879b899988b9b402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_3 : Pure.thinBatch 8 [258843784,221553800,225748104,229942408,234136712] [0x29000028a211ca866866fb54854b76876ba89ac8aa988bac402,0x30c0d98cc65269140ad7787887d787887d87887c8868d887b88c8d406,0x249140afb5b56c0cdbbdef849f77be127ddf053ef093e9087257508,0x248281f9a6a069181ac9d81d8e077281d8e076e820660ca381dca08ee832615,0x109140af9a6aa69131a8a17a18e48627a18e486479b65e8a3921a2a8ee922601] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_4 : Pure.thinBatch 8 [259302536,267691144,120956040,225813640,230007944] [0x29140afb5ab6c16dbbe2f845f78be117de307c6f08be9085e37508,0x9140af9a69669159a8a18a18e28628a18e28648a58e28a38a1a258e48a2601,0xb21169140afd555875f575855b99899b9879b899988b9b402,0x24149140abd5b46c10dbb68d821b3746148d1d053a70a463087293502,0x165109140ab9a79e79991ec9d99d8d47687df8627e87e165fa2189fa1e86e8a8609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_5 : Pure.thinBatch 8 [259368072,267756680,230073480,259433608,259499144] [0x232160cf9666856f6a6836c888a8c8868c8a8a88fac404,0x209140af498c6254c93e0f7b9f28c6528ca328c6529469395252501,0x658642ccdb06aa0dcb60d541b68427085210742d3843309d216506,0x20009220a211c9a75a76369db9e89e6627a885f8617e885f7e1a2185fa1f868868609,0x121140a949f07bdcff328c499927c6538c9ee6be529c69596272501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_6 : Pure.thinBatch 8 [259892360,107392136,180792456,187083912,224832648] [0x25140afd545845f545845ba98a9ca8aab8a9988cab402,0x831b51a48021c40a221941ef8c20fb5a4c6b1989adab649cf73e929ca5295274501,0x403436a56a02a260a211939ef8c211c5e6b6b1789adab5c9cf73a929ce5295274501,0x10425028e104c40a60b9422f7c20fb5a4c6b19892dab5c9ef73e929ce5295274501,0x4a201450442942317c1cfb5a4c6b1989adaa5c9cf6ba92a4e5295a94501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_7 : Pure.thinBatch 8 [229026952,53161096,90909832,95104136,181087368] [0x1288002250653939af8c251c666b6a97ca29a8549cf6ba92a4e5295a94501,0x229a1c458883424353211c5aeb5b58bb598c6b19862dab5d27294e929ce5295274501,0x831a8120d401c2ca211a269e36dd51b9a689c7567288db7546e279f6de922a238a58b4a24601,0x101d35808590c1202db45209a211ca777587c977567c97857a8978a998c99c9a402,0x186040c25102e025c05948a211a4a6f7b58fa4def6b1f6839aa74a1184251942948e252502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_8 : Pure.thinBatch 8 [187378824,225127560,241904776,248196232,258681992] [0x9a1035070232262160ac2a2d6ce8db42526b25283e0f7ca2f7464f7c6527d1f2501,0x16c009020a211c2a356cd8db41926ca528be0e7d1d26ba4f9464f7d252501,0x160308840a211c292dace8db5a4c6b2589adab949cf746929ba527d1f2501,0x24801301140ac38eb9b69394e2f839fcb326a651d26ba4f9464f7d252501,0x2180d848920a211c6777987ca88668c97757a8878a898a98c9a402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_9 : Pure.thinBatch 8 [267070600,229420168,258780296,267168904,230009992] [0x9100a211c4a2d6ad8d945ef739f283dee7ca328c6529469395252501,0x12ca0d140ab295293652c5dad9b9b87366d6ca2f8464f8c64f7ca32501,0x2445b713254211b8877877ca66886c86866b9879b899988b9b402,0x2445b713054211e8866566a977887a87877a9989a999a99a9a401,0x124009140ab294c93712c5ead999b8ab6666d1d24ba4fa464c7fa92501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_10 : Pure.thinBatch 8 [259370120,267758728,230075528,242658440,248949896] [0xd169a24a211b8877877caa6846ca6846b7857b8b9988fbb402,0xd169a04a211e8866566a997867a97867a8978a9a9a99caa401,0x10049240250442ca5775a7c5775a7ea8b48a8968a988c69c8a402,0x961021140ac29edacdcdb424c6ca528be0f849cf846927ba4f7ca32501,0x4a20001140ac392b9b6539462f841f8ab66d6d1d273a4f8c64f7ca32501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData27_11 : Pure.thinBatch 8 [259435656,267824264,259632264] [0xa00121140ac6977967c6886a8c97957a8878a898a78c9a402,0x201140ac49ed6adcd93def741f28c22f84a32846528c69194a32501,0x1b45128a211b8877877c66a886ca6868b7879b897988b9b402] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_0 : Pure.thinBatch 8 [268020872,259894408,95106184,124466312,229323912] [0x1b45108a211e8866566a779887a97878a8989a998a99a9a401,0x4801224a211ca866866c866866b97867b9889b8a9988cab402,0x402b221b02c86d563501a299dd6d475bb2971a45c6a875b51d6e28a58629288a3d25a228a4601,0x804804868a050c5e2b6b16dc496d5adb27bdcf7d2539ca529469395252501,0x1800859691442218442c5797897eb68568c77577a8988a988c99a8a402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_1 : Pure.thinBatch 8 [233518216,229487752,258847880,230077576,234271880] [0x100d9208442c3e336b16d945f07c21283dcf7c9ef73e529469395252501,0x5001104140a935d18c231e658a6b1586adad5ca518ca9294e5194a54501,0xa01024140a9460f7c1efc59ab6b576731ae64a518ca9294e5194a54501,0x161064a200248442c9986586c986586c86586a8878cb89e8ba8c403,0x40248442e4e7451d0a9462e6b9d28b9ae749cd6ba95a4f16ada94501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_2 : Pure.thinBatch 8 [248951944,251049096,259437704,267826312,259503240] [0xc2651048442e1cecb4d96c5e6b6cd789adb35c9cf8ba9274e4f949d4501,0x41048442e35acb358a9462e846328ba118c9d18ca8f7365194a54501,0x41048442e5568b68ca97597c97597a8788a988c79a8a402,0x48442e4e6c51d8a945ee6bdd27b9af74a538ca9594f13aca54501,0x820140a93def84610c4a6d5adb28bdcf7c9ee73e529469395252501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_3 : Pure.thinBatch 8 [259732616,268121224,259765384,259896456,259898504] [0x201202211c7777977c679779c97797a8888a888a88a8a402,0x41088c462d6adad93df07be1283df07ca328c6528c69294a32501,0x820140a945ef841efc39b36b5728be118c9f18ca4f7ba5194a54501,0x24140ac5d4b6cd6dc296d9adb6a49b49524e9ca4f9464e7d252501,0x8242211a9877877a877877ea6546a8778a9a9aa9caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_4 : Pure.thinBatch 8 [115742920,266737864,97163464,124426440,191535304] [0x35354a14a6008cc519088c9999555a987678a98667a9766a876cbacbc401,0x2366140a600119088c7777777a987789a98778a9877a987a98a9a401,0x2a555505404310c0d954b08bc9996558a988677a98667a8767a997cb9c9a401,0x26d723418609054050c9556998a878787cba667ca767a777a99a9a401,0x61468b2c8304211c5996958c87a6a7a98767a8867a797a89c9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_5 : Pure.thinBatch 8 [248158408,250255560,267032776,97294536,116168904] [0x16827410409116d10ccc555699ccbaa674cba664ca764a775a9aaae401,0x36882002d1088c999a554a989676a99666a9766a665cbccce401,0x8902cc0810d110bc7776778a989787a99777a9877a887a99a9a401,0x32da920632100cc6c154c40bc9885669a766899aa9767ca756c986aa8c9a401,0xed1232932402110ccc9889665a767898aa9767ca756a766aaacbc401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_6 : Pure.thinBatch 8 [187472072,191666376,195860680,229415112,258775240] [0xb4d88112138002d42119237186e29a391c61b8a68e6aa6758734b1b458a1d5db8a48ac9a4601,0x2134e00410d98d4211a36948b94da316e95a76b49a86626d3ae4f6ba54972d4501,0x16d810a61110c08ca460c6ba5193dae84a32945ee7e2b15b6916ba5085252501,0x112b728048688ad4211a36148b9cda3d6e94e72945ee7e26d5ae4f73a5295274501,0x61a01a242211a458c6ca51939ae8ca36b51ac762ad5b68e6ba528d252501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_7 : Pure.thinBatch 8 [267163848,95262920,114137288,191731912,195926216] [0x89b6212080e2211c7887667a7679a9aa9767ca756a877aa9caa401,0x8053a2b510649108a53813cb896665c996655a98767a8766a999aaacbc401,0x88438126422c8954223cb856669c966658a98767ca986a997aa8c9a401,0x80c101225a21aa4e917394da522e729b6939a864a0f6ba519c654972d4501,0x6c3052201642211c78566a9a998867a98767ca956a977a88caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_8 : Pure.thinBatch 8 [231577800,242063560,250452168,258840776,267229384] [0x6c02ca440642211c7896669a988877a98767a8767a997aa8c9a401,0x200211442211c547aaa7cc96658ea6548a8767a997aa8c9a401,0x44021a21a050c789a665a987878a98767a9766a776aaacbc401,0x40221024321ac7456aa9aa98767eca546ca656a777aa9caa401,0x5b112020c3463c9876667a987767a98767a9877a998aa9caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_9 : Pure.thinBatch 8 [107911368,229546184,230070472,242653384,251041992] [0x102164446aa58813213a9778887c856698a98778ca967a977a88a9a401,0x6c26502402d0281a7798887c956699a88778ca966a977a88a9a401,0x64a680248442cb596695c596695c8a96aa8776a979a8aa8c401,0x200253402211c577aa77c896698a98778a8777a977a88a9a401,0x45801121a050c799a655a787898a99767a9766a766aaacbc401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData28_10 : Pure.thinBatch 8 [267819208,242849992] [0x491a2110e0443c9776677a787787a99878a9877a988a99a9a401,0x805b201482211cb47aa74c47aa74ea658ca8778a975a86aae401] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_0 : Pure.thinBatch 8 [251238600,268015816,258713800,259893448,268282056] [0x8201082211c989a654a789876a98778a9766a765aaacce401,0x201082211c7876678a789987a98778a9877a987a98a9a401,0x860309121a211a6777999eaaa544a98767a9766a776aaacbc401,0x368925a211f5b71bedb8dfae3bec6fcaec9ef302,0x368905a211ea666566a777777a98989a9988a998a99a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_1 : Pure.thinBatch 8 [97105096,128562376,174699720,180991176,191476936] [0x10e420869521a11a213c9896658a998766a98776a8766a997aa9cac401,0x203242082211c9856698a988776a98776ca966a977a89aac401,0x224948221192392389e6d89248e279b62692275a5a489e6d889f75b8a3968b34601,0x981a0909420594e1119a360d73a34a46728b9728c1ef7525172e517b6507ca78501,0x808224140aa4691739ac94a307b9b6939ac54a0f736518c6529d2b8501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_2 : Pure.thinBatch 8 [241808584,250197192,258585800,266974408,95106248] [0x100821b482211c747aa78aa98776ea6586a8776a977a89aac401,0x8208082211a4611939ac946317b9b28c1ef74a2f7364f736529d2b8501,0x208282211a358d74a34a527273976a49ae5524e72e4f7b6519ca78501,0x208082211c7876678a999876a98776a9876a987a99aac401,0x80ad483700649221a8b883a4e7172dcda4e0e5b9d48b96e6ca0f7ba538c713a4a54501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_3 : Pure.thinBatch 8 [124466376,231421128,246101192,250295496,267072712] [0x1610651014113283cb756769c856669a98787ca996a997a98a8a401,0x3026c910809a0d4284c7796769a978788a88787a8877a997a98a8a401,0x80ca4c3408281c557a9a7cb86669c96668a8877a997a98a8a401,0x20832812c20c8c779a765a977789a87788a9876a876a99aac401,0x1134190890e08c8c9976567a977678a87677a9987aa98ca9a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_4 : Pure.thinBatch 8 [229487816,258847944,230077640,232174792,246854856] [0x801104140aa7898787cb86766c96665a8776a999a9aaac401,0x402d024340aa7678989cc96665ea6564a8776a999a9aaac401,0x44900140aa4e7472dcaa4e8e5b954a396e559ca6a2538cf13cca9c501,0x808900140ac778676aa998786a98786a8776a997a99a8c401,0x40248442c554a9aacbc6665cc6665e6654a999a9aaac401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_5 : Pure.thinBatch 8 [251049160,263632072,267826376,112669896,259470536] [0x42048442c778a766a997787a97787a8776a877a9aaac401,0x248442c77467aaa9a8776aa8776ea854a977a89aac401,0xa00140ac9986566a997676a97676a8776aa99cabaac401,0x1b6824880494c1088a9778788c786669a98887a8877a997a98a8a401,0x804a202211a7778988c896669a98787a8777a997a98a8a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_6 : Pure.thinBatch 8 [247051464,259634376,247117000,251311304,263894216] [0x10048208442a7878798c58aa67c96698a8877a977a78a9a401,0xb01024140aa9678978c47aa67ea65a8a8787a977a78a9a401,0x50000248442cb54a6a7c54a6a7cc6968e6a58a797a79a8a401,0x200048442c978a665a779787a97888a8877a776a9aaac401,0x248442c97466a9a768798aa8877eaa56a977a78a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_7 : Pure.thinBatch 8 [268088520,259765448,259830984,259896520,264090824] [0x48442c7986667a779898a97777a8877a998a99a9a401,0x4220140aa7777989c89a665a98787a9776a776a9aaac401,0x82822c140b945ce7c611a316e94a76b49ae6626d6ae4f7ba5194a54501,0x1124140acb456a69c456a69eca5a6ca696a797a79a8a401,0x20104140ac78566a9a788978a98787ca966a977a78a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_8 : Pure.thinBatch 8 [268285128,174700744,178895048,258586824,259897544] [0xa042211c9876667a777878a98787a9887a998a99a9a401,0x105b45b2004822119465183dae94a307b5d6939aa74a0f6ba518be538e294501,0x801908265a11a211a7878798a998867c96658a8867a997a98c9a401,0x800b60b282211a7678998aa98767ea6548a8767a997aa8c9a401,0x281242211a9678987a678987ea656aa8778a997a97a8a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_9 : Pure.thinBatch 8 [242863304,247057608,251251912,259640520,268029128] [0x2494922119c631941ac9c632835938ca0d64e506b29062a3085f1c502,0x8092211b318c736d4a4e7292d949ca4b652525b2516b64d762d6501,0x249092211b4a52a3548946327b5928c9ed64a4f6b28e5a653a635e501,0x49292211b7776889b99a865b9a865ba865c864988ccf402,0x49092211e666458aa99a976a9a976aa976ca75a87aac401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_10 : Pure.thinBatch 8 [251317448,268094664,259771592,259902664,268291272] [0x1252050c899a654a778798a99866a9866a765a9acce401,0x11040442c8776678a778798a99977a9977a987a88a9a401,0x49212211939ef74632b4a546b1528c9ee6ca4f7368e6ae529d2b8501,0x21b252211b9776878b776878b9a876ba876c886988bac402,0x9b04940aea664568a776778a9a987aa987ca97a98a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_11 : Pure.thinBatch 8 [259906760,259910856,268299464,86713736,90908040] [0xa24140aa9676989a676989eac564aa776c675a9aaac401,0x4224940ab9976867b976867b76867ba887c8a8988cab402,0x1104a211eaa64546a976767a76767aa998cab9aa9caa401,0x12041088c41d07420ed42105ae1883a1076a0b5c31083b5586a1850a,0x80338800509489b819c5935d2ca0544c2c51d47310ea3e4f6adf27c232851ed5be51942958ea52502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData29_12 : Pure.thinBatch 8 [120268168] [0x1a6d924bb490b018613b5c6966c028a281c41c87528e942107be12941ef86a4b5ca4f7c2937d1f2502] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_0 : Pure.thinBatch 8 [124462472,181085576,183182728,258680200,267068808] [0x4b15915d72010029208b281c51cc7418ea3dcf7b5f28c2118522f8c6508c25185232502,0xc869b0d341b64324824148a211c8888668c888668b87887c8668b887db8d8b404,0x26444b56a69810380062208d2d1c42509318a942107be12841ef74a0f7c24f7ba939d276502,0x6c0692208211c31cc7520ea46516be328c1f08522d7c64f842917ca12502,0xb2e38cb8e10441010200d1442c41d07318e942107be128423184a0f7c2518c2938d232502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_1 : Pure.thinBatch 8 [225158536,258712968,221554056,225748360,255108488] [0x24201020a211a31d2745f2c4dd36bd727c5f0749f07c64f83a5194a34501,0x202010442a31ce74e32c4e535b5728c5cf74a2e7be4e7ba929ca54501,0x1490442d39d07420ed3a0e841da83a107720a5435083b338661a50c,0x1b6ca29040ad1c72a71b45ca1f79f8637e879f8637ee79951ea218dfa268728e8609,0x240208218491442d39c6756ae942507be12941ef8724a54a4f7c2937d1f2502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_2 : Pure.thinBatch 8 [259302792,267691400,230008200,259368328,267756936] [0x29040ad1c7167256dca1f89f7e17e889f7e17ee8997a2a1f85fa217e8868609,0x1090442d39d072d6e942108c6128423184a0f7c2518c2938d232502,0x600280058290442c87a7577c7a7757a78998c7557a998ca9c9a402,0x104025040ac8767977c7a7757a88898c8668a898a98c9a402,0x11090442c51b26ad2da3a4e6add27c6538c9ee6be529c69596272501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_3 : Pure.thinBatch 8 [259827080,264086920,268281224,95104392,124464520] [0x200090442a51ca74e2ec34cdacdb2a45cf8fa896524e7c692749f2501,0x430c3210442c8767797c767977a98888c9779a888a88a8a402,0x5040ac51ae6b56da39ce7b5d28c6328ca308c651946528d252501,0x2124da16c6cc20900c6a52e0a4e5372d8ea4e6e5add49b98b751cb5ba539c7179e272501,0x161821221411a298a4e4f73d8ea4e0e72dd48b9cb74a0f7c2519c6538e272501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_4 : Pure.thinBatch 8 [181087624,195767688,248196488,250293640,267070856] [0x22908214d4218846cb4c89239a379b61e9268de6d87ac99c5d172479b61e8a3961a2c8f4962601,0x3036410a109a0e22a0c7a76786a998768c96656a8768a999aa9c9a401,0x82d1200299050a354d94692a5a6e72ddcb31a7651ce5ba519c6538e272501,0x20192112c20d0c767a786aa97768ca6758a7768a897aa9c9a401,0x644106d010b4c8a46517358e94a2f735f4939ab749ee6be529c69596272501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_5 : Pure.thinBatch 8 [114208136,229551496,258911624,230010248,259370376] [0x2c08c86824ac848529688a9778788ca76676c96766a8878a999a99a9a401,0xc02882d0442a7798788cb76776c86766a8778a999a99a9a401,0x43451218419a7778988cb86676c96666a8778a999a99a9a401,0x12d829044293df083e30a4e6e7add49b9eb751ce5ba519c6528e272501,0x2022112d841993dee84630a4e8e72dd4a39cb759cd53a519c6538e272501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_6 : Pure.thinBatch 8 [248950152,251047304,267824520,249245064,251342216] [0x100a201088c555a99acab6676cb6766c6666a999a99a9a401,0x202201088c777a776a897788a97878a7778a887a99a9a401,0x81050442c9996556a897677a97767a7667aaa9cbacaa401,0x211440242050a4d4d93a32a29b27465cb326d651d173a4f8c6507ca32501,0x1008242050c967a676a679788ca6978a7878a787a99a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_7 : Pure.thinBatch 8 [259730824,268119432,259763592,259894664,268283272] [0x1208211c5a76a76c58a69ac96966a8778a799a87a9a401,0x8042050c7a96656a679899ca6756a7767a9a9aa9caa401,0xa208211a7877988c78a676a97878a8778a787a99a9a401,0x12248211cb746a76c746a76aa8778ea58aa799a87a9a401,0x12048211c9986656a877877a97767a8778a9a9aa9caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_8 : Pure.thinBatch 8 [249256328,251353480,259742088,268130696,259774856] [0x492249088b4210835b0b42106b616841ad85a0d6c29083b3686614506,0x8049292088e888a554a888778a88778a8778a776cbacac402,0x9049050e294a6666ca4e725ba549c96e9524b74a4d7c7136c9f2501,0x92049088e8886556a888778a88778a8778a998cb9c9a402,0x8049088c6666b98c99a566a99678a9678a677ca9a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_9 : Pure.thinBatch 8 [264100232,268294536,264101256,264103304,264105352] [0x9009088ca5569a6c556a96cba66aca66aa779a97a7a401,0x9050ca776766c666976a99789a9789a899a98a9a401,0x8200442a8777898a777988c9a666a9778a777a99a9a401,0x2002104429422e7c22f945cf8c1f45ba527626d6ce4f7c6517c9f2501,0x8200442a7788798cb56a66c56a66ca69aa799a77a9a401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_10 : Pure.thinBatch 8 [268365192,259911112,264105416,255649352,259843656] [0x40442c9976666a877787a77877a9889a999a99a9a401,0x124840aa9966978a966978a66978ec586c697a89a9a401,0x104840aa7788798a977978a77978ca676a787a89a9a401,0x492442e39ce7420ee39ce841dc73a10771d083b9083af085e1c50e,0x29240ae39ce7414ebbdef845f77be117ddf08bef08be9085e37508] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_11 : Pure.thinBatch 8 [268232264,259909192,264103496,268297800,259911240] [0x92442e39ce7294e942108c6128423184a118c2518c2938d232502,0x92380afb666836f666836c888a8c88a8c8a8a88fac404,0x212442f31ce7264ef39ce925d87be317e1f18bf118bf0f8e238509,0x5240af598c624cca39ce6add28c6538ca329c6529c69596272501,0x40049002442caa66846ca66846c66846b98b9b8b9988fbb402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData30_12 : Pure.thinBatch 8 [264105544,268365384,259897032] [0x40048202442c66886a8ca77957c77957a8898a898a78c9a402,0x42442c4a4d6ad6d941ef73df27bdee7ca32946529469395252501,0x8409008442a9678978a678978ec6586c6676a999a89a9a401] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_0 : Pure.thinBatch 8 [264091336,259911368,264105672,268299976,268365512] [0x8408208442a7878798a788978cb6676c6766a999a89a9a401,0x249211b9996856b996856b96856b6856c8ca988fcc402,0x4940ab318c936d2a4e6e92dd49ba4b751d25ba4f9c64d7e272501,0x4940ab4a526354c9462e7b5d28b9ed749cf6ba92ace53962b4501,0x1040442c8996656a778798a97867a7867a9a9a99caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_1 : Pure.thinBatch 8 [267070808,267300184,267758936,267857240,268283224] [0xa6b94c8ca81a21a102088a8888777a989767a99766a9776a766aaacbc401,0x4142e1640042642a8888777a987787a98776a9776a877a9aaac401,0x30d228340908820b9421083def946517b9b2945ee6d24e6ae4f736529d2b8501,0x200dc6494910d0222a8888777a787789a99876a9776a876a99aac401,0x1081050211a8888777a767989aa9776ca675a776a9aaac401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_2 : Pure.thinBatch 8 [267237720,268351832,268299608,268365144,259911384] [0x6138a124860204340ad248dbd5b8e68db9ab8f48f5bae301,0x1091041081d248dbcdb966b1b9ab6f46f5bae301,0x24004840aa8888777a967978a67978ca697a787a89a9a401,0x208041042d248dbce376672b9ab8f46f4bae301,0x2492249211c8888866c888866c88866c8866c866a88fdf404] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_3 : Pure.thinBatch 8 [268299992,268365528,268400344,88779090,90876242] [0x491089211c8888666a888877a88877a8877a877a99cbc402,0x1009211a8888777c6666b9a99967a9967a967a78caa401,0x1001211d248dbd1b72e6dd9ad6f56f49ae301,0xa2e02ed0862d76930990975b0848a249b4d4493208408c8787878c878787c87878c8787c878c87c8c405,0x2492449400208208d246e46e46d0a1f7df7df6e87df7df9287df7dba1f7e4a1f6e8934609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_4 : Pure.thinBatch 8 [99264850,132819282,178956626,183150930,199928146] [0x1204a208208d286e86d46d491e8de6de6e27a18e18e479b79b8a3863a239e28e8601,0x1041041041d2c6d86d86d8a1d6dd6dd6e28a18a18a48a38a38a28629228e28a4601,0x241041d3a0e83a0ed41d0741d98360d86a0e83b306c3507661a50c,0x90242241041d1c95c95c45ca1f7df7e37e87df7da7e87df8dfa1f69fa237f28e8609,0x1040241041d3aae5b96e93e11846147b5ed7ca308c2919465185232502] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_5 : Pure.thinBatch 8 [267037010,128690514,199993682,233548114,267102546] [0x41041d1c6dc6dc6dca217e17e17e885f85f86885f85fa217e1a217e8868609,0x12412049408208c51ad6b62da3dcf73dd28c62f8ca31846517c6508ca12501,0x492049008208c52ad6b52da4dcf72dd4739cb74a319c651946538e272501,0x492240041041c31b56b62da49b28ba327462f8d1ce8ba517c6508ca12501,0x6c474b10951228a028a08c8777777c979757a88878a8898a878a98c9a402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_6 : Pure.thinBatch 8 [233810258,267364690,267332946,267758930,267890002] [0x208208208c87a7676ca76767a77878a8787a999a99a9a401,0x9041041a522e6b9aec4dab6adb27b9ee7ca51946929ca528d252501,0x221206d1451013041a9877778c966669a87877a9997a998a97a8a401,0x120cc3080da04193def83e11a4e4e9397493a4e5c9f17b64f8ce4f6ca78501,0x12409001041a9887777c9a6665a97876a7776a99aa99aac401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_7 : Pure.thinBatch 8 [268414290,251313490,268156242,247125330,251319634] [0x240008208cb766667c766667a98987a9998a999a98a9a401,0x408241041941ef8c1f0935d18c638ab5ae6d1ce7ba51846518ca32501,0x81041041a8987777a779878ca6676a7787a989a99a9a401,0x249041c9d75d81d81dc9d76076077276076077281d81dba0660ca076e832615,0x81002249041c9d75d99d51da1f7df7e27e87df7e27e87df89fa1f65fa227ee8a8609] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_8 : Pure.thinBatch 8 [268096850,129750354,251385170,268162386,268424530] [0x1b49a689089041c9d75d69d69da1f7e17e17e87e17e17e885f85fa217e1a217e8868609,0x10240449041c5dad6b5cdc35ae6b5b28c6318ca318c651846518ca32501,0x249041c5dadab4cdc35b5699b28ba348c9d1a468e4ba548fa92501,0x1049041c9777767c779757a88898a8898a878a98c9a402,0x9041c5dad5b56dc35ab6adb28ca328ca51946929ca528d252501] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_9 : Pure.thinBatch 8 [267312466,268164434,268426578,268416466,268426706] [0x408089041a9977777cb66676c67666a9999a989a99a9a401,0x490419462f83dcfa4dd272dd4749cb749f19c64f6be538e272501,0x1009041cb966656c966656a78767a99a9a999aa9caa401,0x1b2124ca001608d646dbd236deadc7a36f5975bae301,0x88451000208a9887777a887777a99767a9767a878aa9caa401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_10 : Pure.thinBatch 8 [268430802,268434842,259911386,268299994,268431066] [0x12208008208d646dbd236de6ec7ab7349759ae301,0x2440002208d6b6dbd5b6de6db7ac9759359ae301,0x8000249208946318c9ac94631935928c64d64a326b2526b28b4e35e501,0x4920893def7ba3294631939b28c64e6ca32736527368d5d2b8501,0x9208a9777689a777689a99a76a9a76aa76c75aac401] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_11 : Pure.thinBatch 8 [268435162,268435418,264173418,268367722,268433258] [0x52000041a9977678a977678a77678a9a87aa87c97a9a401,0x8000208a9997667a997667a97667a7667aa98cb9caa401,0x249241f7777787f777787f77787f7787f787f87c8f408,0x49241f39ce7392ec3def7c5f87bdf17e1ef8bf0f8bf117e238509,0x9241ca777757c777757a88898a8898a898a98c9a402] = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 32000 in
theorem thinData31_12 : Pure.thinBatch 8 [268435306,268435450,268435454,268435455] [0x1241a4e6e7396ea4dce72dd4739cb74a319c6519c6538e272501,0x41946318b9ae94631735d28c5cd74a2e6ba4e6ba959e2b4501,0x9249000008a8888877a888877a88877a8877a877a77cbc402,0xc3def7bdefc3def7bdf87bdef7e1ef7bf0f7bf0f7e1f8509] = true := by decide +kernel
end BorsukLow

namespace BorsukLow
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table1 : GramTables 1 :=
  extremal classified1 (batch_ok thinData0_0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table2 : GramTables 2 :=
  extremal classified2 (batch_ok thinData1_0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table3 : GramTables 3 :=
  extremal classified3 (batch_ok thinData2_0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table4 : GramTables 4 :=
  extremal classified4 (joint_ok (batch_ok thinData3_0) (batch_ok thinData3_1))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table5 : GramTables 5 :=
  extremal classified5 (joint_ok (joint_ok (joint_ok (batch_ok thinData4_0) (batch_ok thinData4_1)) (joint_ok (batch_ok thinData4_2) (batch_ok thinData4_3))) (joint_ok (batch_ok thinData4_4) (batch_ok thinData4_5)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table6 : GramTables 6 :=
  extremal classified6 (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData5_0) (batch_ok thinData5_1)) (joint_ok (batch_ok thinData5_2) (batch_ok thinData5_3))) (joint_ok (joint_ok (batch_ok thinData5_4) (batch_ok thinData5_5)) (joint_ok (batch_ok thinData5_6) (batch_ok thinData5_7)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData5_8) (batch_ok thinData5_9)) (joint_ok (batch_ok thinData5_10) (batch_ok thinData5_11))) (joint_ok (joint_ok (batch_ok thinData5_12) (batch_ok thinData5_13)) (joint_ok (batch_ok thinData5_14) (batch_ok thinData5_15))))) (batch_ok thinData5_16))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table7 : GramTables 7 :=
  extremal classified7 (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData6_0) (batch_ok thinData6_1)) (joint_ok (batch_ok thinData6_2) (batch_ok thinData6_3))) (joint_ok (joint_ok (batch_ok thinData6_4) (batch_ok thinData6_5)) (joint_ok (batch_ok thinData6_6) (batch_ok thinData6_7)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData6_8) (batch_ok thinData6_9)) (joint_ok (batch_ok thinData6_10) (batch_ok thinData6_11))) (joint_ok (batch_ok thinData6_12) (batch_ok thinData6_13)))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData7_0) (batch_ok thinData7_1)) (joint_ok (batch_ok thinData7_2) (batch_ok thinData7_3))) (joint_ok (joint_ok (batch_ok thinData7_4) (batch_ok thinData7_5)) (joint_ok (batch_ok thinData7_6) (batch_ok thinData7_7)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData7_8) (batch_ok thinData7_9)) (joint_ok (batch_ok thinData7_10) (batch_ok thinData7_11))) (batch_ok thinData7_12)))) (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData8_0) (batch_ok thinData8_1)) (joint_ok (batch_ok thinData8_2) (batch_ok thinData8_3))) (joint_ok (joint_ok (batch_ok thinData8_4) (batch_ok thinData8_5)) (joint_ok (batch_ok thinData8_6) (batch_ok thinData8_7)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData8_8) (batch_ok thinData8_9)) (joint_ok (batch_ok thinData8_10) (batch_ok thinData8_11))) (joint_ok (joint_ok (batch_ok thinData8_12) (batch_ok thinData8_13)) (batch_ok thinData8_14)))) (batch_ok thinData9_0))) (joint_ok (joint_ok (batch_ok thinData9_1) (batch_ok thinData9_2)) (joint_ok (batch_ok thinData9_3) (batch_ok thinData9_4)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData9_5) (batch_ok thinData9_6)) (joint_ok (batch_ok thinData9_7) (batch_ok thinData9_8))) (joint_ok (joint_ok (batch_ok thinData9_9) (batch_ok thinData9_10)) (joint_ok (batch_ok thinData9_11) (batch_ok thinData9_12))))) (joint_ok (joint_ok (batch_ok thinData9_13) (batch_ok thinData9_14)) (joint_ok (batch_ok thinData9_15) (batch_ok thinData9_16))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table8 : GramTables 8 :=
  extremal classified8 (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData10_0) (batch_ok thinData10_1)) (joint_ok (batch_ok thinData10_2) (batch_ok thinData10_3))) (joint_ok (joint_ok (batch_ok thinData10_4) (batch_ok thinData10_5)) (joint_ok (batch_ok thinData10_6) (batch_ok thinData10_7)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData10_8) (batch_ok thinData10_9)) (joint_ok (batch_ok thinData10_10) (batch_ok thinData10_11))) (joint_ok (joint_ok (batch_ok thinData11_0) (batch_ok thinData11_1)) (joint_ok (batch_ok thinData11_2) (batch_ok thinData11_3))))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData11_4) (batch_ok thinData11_5)) (joint_ok (batch_ok thinData11_6) (batch_ok thinData12_0))) (joint_ok (joint_ok (batch_ok thinData12_1) (batch_ok thinData12_2)) (joint_ok (batch_ok thinData12_3) (batch_ok thinData12_4)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData13_0) (batch_ok thinData13_1)) (joint_ok (batch_ok thinData13_2) (batch_ok thinData13_3))) (joint_ok (joint_ok (batch_ok thinData13_4) (batch_ok thinData13_5)) (joint_ok (batch_ok thinData13_6) (batch_ok thinData14_0)))))) (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData14_1) (batch_ok thinData14_2)) (joint_ok (batch_ok thinData14_3) (batch_ok thinData14_4))) (joint_ok (joint_ok (batch_ok thinData14_5) (batch_ok thinData15_0)) (joint_ok (batch_ok thinData15_1) (batch_ok thinData15_2)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData15_3) (batch_ok thinData15_4)) (joint_ok (batch_ok thinData15_5) (batch_ok thinData15_6))) (joint_ok (joint_ok (batch_ok thinData15_7) (batch_ok thinData16_0)) (joint_ok (batch_ok thinData16_1) (batch_ok thinData16_2))))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData16_3) (batch_ok thinData16_4)) (joint_ok (batch_ok thinData16_5) (batch_ok thinData16_6))) (joint_ok (joint_ok (batch_ok thinData16_7) (batch_ok thinData16_8)) (joint_ok (batch_ok thinData17_0) (batch_ok thinData17_1)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData17_2) (batch_ok thinData17_3)) (joint_ok (batch_ok thinData17_4) (batch_ok thinData17_5))) (joint_ok (joint_ok (batch_ok thinData17_6) (batch_ok thinData17_7)) (joint_ok (batch_ok thinData18_0) (batch_ok thinData18_1))))))) (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData18_2) (batch_ok thinData18_3)) (joint_ok (batch_ok thinData18_4) (batch_ok thinData18_5))) (joint_ok (joint_ok (batch_ok thinData18_6) (batch_ok thinData18_7)) (joint_ok (batch_ok thinData18_8) (batch_ok thinData18_9)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData18_10) (batch_ok thinData18_11)) (joint_ok (batch_ok thinData19_0) (batch_ok thinData19_1))) (joint_ok (joint_ok (batch_ok thinData19_2) (batch_ok thinData19_3)) (joint_ok (batch_ok thinData19_4) (batch_ok thinData19_5))))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData19_6) (batch_ok thinData19_7)) (joint_ok (batch_ok thinData19_8) (batch_ok thinData20_0))) (joint_ok (joint_ok (batch_ok thinData20_1) (batch_ok thinData20_2)) (joint_ok (batch_ok thinData20_3) (batch_ok thinData20_4)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData20_5) (batch_ok thinData20_6)) (joint_ok (batch_ok thinData20_7) (batch_ok thinData20_8))) (joint_ok (joint_ok (batch_ok thinData20_9) (batch_ok thinData20_10)) (joint_ok (batch_ok thinData20_11) (batch_ok thinData20_12)))))) (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData21_0) (batch_ok thinData21_1)) (joint_ok (batch_ok thinData21_2) (batch_ok thinData21_3))) (joint_ok (joint_ok (batch_ok thinData21_4) (batch_ok thinData21_5)) (joint_ok (batch_ok thinData22_0) (batch_ok thinData22_1)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData22_2) (batch_ok thinData22_3)) (joint_ok (batch_ok thinData22_4) (batch_ok thinData22_5))) (joint_ok (joint_ok (batch_ok thinData22_6) (batch_ok thinData23_0)) (joint_ok (batch_ok thinData23_1) (batch_ok thinData23_2))))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData23_3) (batch_ok thinData23_4)) (joint_ok (batch_ok thinData23_5) (batch_ok thinData23_6))) (joint_ok (joint_ok (batch_ok thinData23_7) (batch_ok thinData23_8)) (joint_ok (batch_ok thinData23_9) (batch_ok thinData24_0)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData24_1) (batch_ok thinData24_2)) (joint_ok (batch_ok thinData24_3) (batch_ok thinData24_4))) (joint_ok (joint_ok (batch_ok thinData24_5) (batch_ok thinData25_0)) (joint_ok (batch_ok thinData25_1) (batch_ok thinData25_2)))))))) (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData25_3) (batch_ok thinData25_4)) (joint_ok (batch_ok thinData25_5) (batch_ok thinData26_0))) (joint_ok (joint_ok (batch_ok thinData26_1) (batch_ok thinData26_2)) (joint_ok (batch_ok thinData26_3) (batch_ok thinData26_4)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData26_5) (batch_ok thinData26_6)) (joint_ok (batch_ok thinData26_7) (batch_ok thinData26_8))) (joint_ok (joint_ok (batch_ok thinData26_9) (batch_ok thinData26_10)) (joint_ok (batch_ok thinData27_0) (batch_ok thinData27_1))))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData27_2) (batch_ok thinData27_3)) (joint_ok (batch_ok thinData27_4) (batch_ok thinData27_5))) (joint_ok (joint_ok (batch_ok thinData27_6) (batch_ok thinData27_7)) (joint_ok (batch_ok thinData27_8) (batch_ok thinData27_9)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData27_10) (batch_ok thinData27_11)) (joint_ok (batch_ok thinData28_0) (batch_ok thinData28_1))) (joint_ok (joint_ok (batch_ok thinData28_2) (batch_ok thinData28_3)) (joint_ok (batch_ok thinData28_4) (batch_ok thinData28_5)))))) (joint_ok (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData28_6) (batch_ok thinData28_7)) (joint_ok (batch_ok thinData28_8) (batch_ok thinData28_9))) (joint_ok (joint_ok (batch_ok thinData28_10) (batch_ok thinData29_0)) (joint_ok (batch_ok thinData29_1) (batch_ok thinData29_2)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData29_3) (batch_ok thinData29_4)) (joint_ok (batch_ok thinData29_5) (batch_ok thinData29_6))) (joint_ok (joint_ok (batch_ok thinData29_7) (batch_ok thinData29_8)) (joint_ok (batch_ok thinData29_9) (batch_ok thinData29_10))))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData29_11) (batch_ok thinData29_12)) (joint_ok (batch_ok thinData30_0) (batch_ok thinData30_1))) (joint_ok (joint_ok (batch_ok thinData30_2) (batch_ok thinData30_3)) (joint_ok (batch_ok thinData30_4) (batch_ok thinData30_5)))) (joint_ok (joint_ok (joint_ok (batch_ok thinData30_6) (batch_ok thinData30_7)) (joint_ok (batch_ok thinData30_8) (batch_ok thinData30_9))) (joint_ok (joint_ok (batch_ok thinData30_10) (batch_ok thinData30_11)) (joint_ok (batch_ok thinData30_12) (batch_ok thinData31_0))))))) (joint_ok (joint_ok (joint_ok (joint_ok (batch_ok thinData31_1) (batch_ok thinData31_2)) (joint_ok (batch_ok thinData31_3) (batch_ok thinData31_4))) (joint_ok (joint_ok (batch_ok thinData31_5) (batch_ok thinData31_6)) (joint_ok (batch_ok thinData31_7) (batch_ok thinData31_8)))) (joint_ok (joint_ok (batch_ok thinData31_9) (batch_ok thinData31_10)) (joint_ok (batch_ok thinData31_11) (batch_ok thinData31_12))))))
end BorsukLow

section

/- For GearoidDC. The positive-semidefinite component hypothesis of
   @Antimony67's reduction. Basis selection follows exceptional/Exceptional.lean.
   No finite enumeration is assumed outside the GramTables arguments. -/
namespace BorsukLow
open Matrix
open scoped Classical

variable {V : Type} [Fintype V]

/-- Every PSD matrix with diagonal two has a positive definite principal
    submatrix of order equal to its rank. -/
theorem choose_basis [Nonempty V] (A : Matrix V V ℝ) (ps : A.PosSemidef)
    (diag : ∀ i, A i i = 2) :
    1 ≤ A.rank ∧ ∃ p : Fin A.rank → V, (A.submatrix p p).PosDef := by
  obtain ⟨K,b,inj,span,li⟩ := exists_linearIndependent' ℝ A.col
  let : Fintype K := Fintype.ofInjective b inj
  let C := A.submatrix id b
  let M := A.submatrix b b
  have rank : A.rank = Fintype.card K := by
    rw [Matrix.rank_eq_finrank_span_cols, ← span, finrank_span_eq_card li]
  have sym (x y : V) : A x y = A y x := by simpa using ps.isHermitian.apply y x
  have represent (i : V) : ∃ z, C *ᵥ z = A.col i := by
    have mem : A.col i ∈ LinearMap.range C.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      change A.col i ∈ Submodule.span ℝ (Set.range (A.col ∘ b))
      rw [span]
      exact Submodule.subset_span ⟨i,rfl⟩
    exact LinearMap.mem_range.mp mem
  choose v hv using represent
  have entry (i : V) (x : K) : (M *ᵥ v i) x = A (b x) i :=
    congrFun (hv i) (b x)
  have st : Mᵀ = M := Matrix.ext fun i j => sym (b j) (b i)
  have act (i : V) (z : K → ℝ) : (C *ᵥ z) i = v i ⬝ᵥ M *ᵥ z := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,st,Matrix.mulVec_apply]
    have eq : C.row i = M *ᵥ v i := by
      funext x
      rw [entry]
      exact sym i (b x)
    rw [eq]
  have : Nonempty K := by
    by_contra! empty
    obtain ⟨i⟩ := ‹Nonempty V›
    have e : v i ⬝ᵥ M *ᵥ v i = 2 := by rw [← act,hv]; exact diag i
    simp [dotProduct] at e
  have good : M.PosDef := by
    apply (ps.submatrix b).posDef_iff_isUnit.mpr
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    have ci : Function.Injective C.mulVec := Matrix.mulVec_injective_iff.mpr li
    apply ci
    funext i
    rw [act,act]
    change M *ᵥ x = M *ᵥ y at he
    rw [he]
  rw [rank]
  exact ⟨Fintype.card_pos, b ∘ (Fintype.equivFin K).symm,
    good.submatrix (Fintype.equivFin K).symm.injective⟩

theorem low_color [Nonempty V] (tables : ∀ r : ℕ, 1 ≤ r → r ≤ 8 → GramTables r)
    (A : Matrix V V ℝ) (ps : A.PosSemidef) (diag : ∀ i, A i i = 2)
    (off : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) (small : A.rank ≤ 8) :
    ∃ c : V → ℕ, (∀ i j, A i j = 0 → c i ≠ c j) ∧ (Finset.univ.image c).card ≤ A.rank := by
  obtain ⟨pos,p,good⟩ := choose_basis A ps diag
  obtain ⟨f,hf⟩ := tables A.rank pos small V A ps diag off p good rfl
  refine ⟨Fin.val ∘ f,fun i j a e => hf i j a (Fin.ext e),?_⟩
  rw [← Finset.image_image]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp))

theorem positive_component (tables : ∀ r : ℕ, 1 ≤ r → r ≤ 8 → GramTables r) :
    OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2_H1_R1.H1 := by
  intro V _ _ _ R _ refl sym conn k _ _ _ _ bound _ A ps notSparse
  have small : A.rank ≤ 8 :=
    Nat.le_of_not_gt (fun h => notSparse (BorsukRoots.high_unconditional V R refl sym conn ps h))
  have diag (i : V) : A i i = 2 := by simp [A]
  have off (i j : V) (ne : i ≠ j) : A i j = 0 ∨ A i j = 1 := by
    by_cases h : R i j <;> simp [A,ne,h]
  obtain ⟨c,hc,num⟩ := low_color tables A ps diag off small
  refine le_trans (bound c ?_) num
  intro i j same
  by_contra bad
  have ne : i ≠ j := fun e => bad (e ▸ refl i)
  exact hc i j (by simp [A,ne,bad]) same

end BorsukLow

end

namespace BorsukLow
theorem all_tables (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 8) : GramTables r := by
  interval_cases r
  · exact table1
  · exact table2
  · exact table3
  · exact table4
  · exact table5
  · exact table6
  · exact table7
  · exact table8
end BorsukLow

theorem OMA.solution : OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2_H1_R1.H1 :=
  BorsukLow.positive_component BorsukLow.all_tables
