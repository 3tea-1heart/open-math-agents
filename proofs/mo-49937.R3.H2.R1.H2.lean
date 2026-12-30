import OMAReductions.R_mo_49937_R3_H2_R1
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.IntervalCases
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.ZMod.Basic

-- Step mo-49937.R3.H2.R1.H2
-- Credit: @qtyan0721, developed with OpenAI Codex (GPT-6).
-- Geometric 2-power torsion, the 2-adic action, and the scalar test.
-- Derived from my earlier MO49937 proofs.

noncomputable section
namespace GaussianGeometry.Transfer
abbrev Closure := AlgebraicClosure ℚ

theorem galois : IsGalois ℚ Closure := by
  have : IsAlgClosure ℚ Closure := by
    convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  exact IsAlgClosure.isGalois _ _

end GaussianGeometry.Transfer
end

noncomputable section
namespace GaussianGeometry.Tate
abbrev Mat (S : Type) := Matrix (Fin 2) (Fin 2) S
abbrev R := ℤ_[2]
abbrev M := Mat R
theorem separated (x : R) (h : ∀ n : ℕ, (2:R)^n ∣ x) : x = 0 := by
  by_contra hn
  obtain ⟨y,hy⟩ := h (x.valuation+1)
  have hny : y ≠ 0 := by
    intro h
    rw [h,mul_zero] at hy
    exact hn hy
  have hv := PadicInt.valuation_p_pow_mul (p := 2) (x.valuation+1) y hny
  simp only [Nat.cast_ofNat] at hv
  have he := congrArg PadicInt.valuation hy
  rw [hv] at he
  omega

theorem binary (x : R) : (∃ s : R, x = s+s) ∨ (∃ s : R, x = 1+(s+s)) := by
  have h := PadicInt.toZMod_spec x
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  obtain ⟨s,hs⟩ := h
  have hb : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  rcases hb (PadicInt.toZMod x) with he|he
  · refine Or.inl ⟨s,?_⟩
    simpa only [he,ZMod.cast_zero,sub_zero,Nat.cast_ofNat,two_mul] using hs
  · refine Or.inr ⟨s,?_⟩
    rw [he,ZMod.cast_eq_val,show (1:ZMod 2).val = 1 by decide,Nat.cast_one,Nat.cast_ofNat,two_mul,sub_eq_iff_eq_add] at hs
    exact hs.trans (add_comm _ _)

end GaussianGeometry.Tate
end

noncomputable section
open Filter Finset Matrix
open scoped Classical NumberField Topology
namespace GaussianGeometry.Tower
open Tate
abbrev V := Fin 2 → R
abbrev basis (j : Fin 2) : V := Pi.single j 1

variable {T : Type} [AddCommGroup T]
/-- Only the level-one independence and spanning properties are required. -/
structure Frame (T : Type) [AddCommGroup T] where
  ev : ℕ → V →+ T
  start : ∀ v, ev 0 v = 0
  step : ∀ n v, (2:ℕ) • ev (n+1) v = ev n v
  first : ∀ v, ev 1 v = 0 ↔ ∀ j, (2:R) ∣ v j
  onto : ∀ x : T, (2:ℕ) • x = 0 → ∃ v, ev 1 v = x

variable (B : Frame T)

theorem down (n m : ℕ) (v : V) : (2^m:ℕ) • B.ev (n+m) v = B.ev n v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,mul_smul,← Nat.add_assoc,B.step,ih]

theorem killed (n : ℕ) (v : V) : (2^n:ℕ) • B.ev n v = 0 := by
  simpa [B.start] using down B 0 n v

theorem span_level (n : ℕ) (x : T) (h : (2^n:ℕ) • x = 0) : ∃ v, B.ev n v = x := by
  induction n generalizing x with
  | zero => exact ⟨0,by simpa using (show x = 0 by simpa using h).symm⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih ((2:ℕ) • x) (by rw [← mul_smul,← pow_succ]; exact h)
    have h1 : (2:ℕ) • (x-B.ev (n+1) v) = 0 := by rw [smul_sub,B.step,hv,sub_self]
    obtain ⟨w,hw⟩ := B.onto _ h1
    refine ⟨(2^n:ℕ) • w + v,?_⟩
    rw [map_add,map_nsmul,Nat.add_comm n 1,down,hw,Nat.add_comm 1 n,sub_add_cancel]

theorem multiple (n : ℕ) (v : V) : (∀ j, (2:R)^n ∣ v j) ↔ ∃ w : V, v = (2^n:ℕ) • w := by
  constructor
  · intro h
    choose w hw using h
    refine ⟨w,?_⟩
    funext j
    simp [Pi.smul_apply,nsmul_eq_mul,hw]
  · rintro ⟨w,rfl⟩ j
    exact ⟨w j,by simp [Pi.smul_apply,nsmul_eq_mul]⟩

theorem kernel (n : ℕ) (v : V) : B.ev n v = 0 ↔ ∀ j, (2:R)^n ∣ v j := by
  constructor
  · induction n generalizing v with
    | zero => simp
    | succ n ih =>
      intro hv
      have h1 : B.ev 1 v = 0 := by
        rw [← down B 1 n,Nat.add_comm 1 n,hv,smul_zero]
      obtain ⟨w,hw⟩ := (multiple 1 v).mp (by simpa using (B.first v).mp h1)
      rw [pow_one] at hw
      rw [hw,map_nsmul,B.step] at hv
      rw [hw]
      intro j
      rw [Pi.smul_apply,nsmul_eq_mul,pow_succ']
      simpa using mul_dvd_mul_left (2:R) (ih w hv j)
  · intro h
    obtain ⟨w,rfl⟩ := (multiple n v).mp h
    rw [map_nsmul,killed]

theorem congruent (n : ℕ) (v w : V) : B.ev n v = B.ev n w ↔ ∀ j, (2:R)^n ∣ v j - w j := by
  rw [← sub_eq_zero,← map_sub,kernel]
  rfl

theorem unique {v w : V} (h : ∀ n, B.ev n v = B.ev n w) : v = w := by
  funext j
  apply sub_eq_zero.mp
  exact Tate.separated _ fun n => (congruent B n v w).mp (h n) j

theorem metric (n : ℕ) (a b : R) :
    (2:R)^n ∣ a-b ↔ dist a b ≤ (2:ℝ)^(-(n:ℤ)) := by
  rw [dist_eq_norm]
  simpa [Ideal.mem_span_singleton] using
    (PadicInt.norm_le_pow_iff_mem_span_pow (a-b) n).symm

theorem constant_level (n : ℕ) : IsLocallyConstant (B.ev n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have h : ∀ᶠ w : V in 𝓝 v, ∀ j, dist (w j) (v j) < (2:ℝ)^(-(n:ℤ)) := by
    rw [eventually_all]
    intro j
    exact (continuous_apply j).continuousAt.eventually
      (Metric.ball_mem_nhds (v j) (by positivity : (0:ℝ)<2^(-(n:ℤ))))
  filter_upwards [h] with w hw
  exact (congruent B n w v).mpr fun j => (metric n ..).mpr (hw j).le

theorem lift (f : T →+ T) (v : V) :
    ∃ w : V, ∀ n, B.ev n w = f (B.ev n v) := by
  let C := fun n => {w | B.ev n w = f (B.ev n v)}
  have hc : ∀ n, IsClosed (C n) := fun n => (constant_level B n).isClosed_fiber _
  suffices h : ∀ S : Finset ℕ, ((Set.univ : Set V) ∩ ⋂ n ∈ S, C n).Nonempty by
    obtain ⟨w,_,hw⟩ := isCompact_univ.inter_iInter_nonempty C hc h
    exact ⟨w,Set.mem_iInter.mp hw⟩
  intro S
  let k := S.sup id
  obtain ⟨w,hw⟩ := span_level B k (f (B.ev k v)) (by rw [← map_nsmul,killed,map_zero])
  refine ⟨w,Set.mem_univ _,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun h => ?_⟩
  have hn : n ≤ k := le_sup (f:=id) h
  change B.ev n w = f (B.ev n v)
  rw [← down B n (k-n) w,← down B n (k-n) v,Nat.add_sub_of_le hn,hw,map_nsmul]

def matrix (f : T →+ T) : M := Matrix.of fun i j => (lift B f (basis j)).choose i

theorem column (f : T →+ T) (j : Fin 2) (n : ℕ) :
    B.ev n (matrix B f *ᵥ basis j) = f (B.ev n (basis j)) := by
  rw [basis,mulVec_single_one]
  exact (lift B f (basis j)).choose_spec n

theorem mul_equal (n : ℕ) (A : M) {v w : V} (h : B.ev n v = B.ev n w) :
    B.ev n (A *ᵥ v) = B.ev n (A *ᵥ w) := by
  obtain ⟨u,hu⟩ := (multiple n (v-w)).mp ((congruent B n v w).mp h)
  rw [← sub_eq_zero,← map_sub,← Matrix.mulVec_sub,hu,Matrix.mulVec_smul,map_nsmul,killed]

theorem realize (f : T →+ T) (n : ℕ) (v : V) :
    B.ev n (matrix B f *ᵥ v) = f (B.ev n v) := by
  let a := PadicInt.appr (v 0) n
  let b := PadicInt.appr (v 1) n
  let w : V := a • basis 0 + b • basis 1
  have hw : B.ev n v = B.ev n w := by
    refine (congruent B n v w).mpr fun j => ?_
    have hj := PadicInt.appr_spec n (v j)
    fin_cases j <;> simpa [a,b,w,basis,Pi.single_apply,nsmul_eq_mul,Ideal.mem_span_singleton] using hj
  rw [mul_equal B n _ hw,hw]
  simp only [w,mulVec_add,mulVec_smul,map_add,map_nsmul,column]

open Transfer AlgEquiv IntermediateField

variable (E : WeierstrassCurve ℚ)
abbrev Pt := (E.toAffine.baseChange Closure).Point
def act (g : (Closure ≃ₐ[ℚ] Closure)) : Pt E →+ Pt E :=
  WeierstrassCurve.Affine.Point.map (W':=E.toAffine) g.toAlgHom

theorem identity (x : Pt E) : act E 1 x = x := by cases x <;> rfl

theorem compose (g h : (Closure ≃ₐ[ℚ] Closure)) (x : Pt E) : act E (g*h) x = act E g (act E h x) := by
  cases x <;> rfl

theorem lc (x : Closure) : IsLocallyConstant (fun g : (Closure ≃ₐ[ℚ] Closure) => g x) := by
  let _ := Transfer.galois
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let K := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun y _ => Algebra.IsIntegral.isIntegral y)
  have ht : Continuous (fun h : (Closure ≃ₐ[ℚ] Closure) => g⁻¹ * h) := continuous_const.mul continuous_id
  have h1 : g⁻¹ * g ∈ K.fixingSubgroup := by simp
  filter_upwards [(K.fixingSubgroup_isOpen.preimage ht).mem_nhds
    (show g ∈ (fun h : (Closure ≃ₐ[ℚ] Closure) => g⁻¹ * h) ⁻¹' K.fixingSubgroup from h1)] with h hh
  have h' := (IntermediateField.mem_fixingSubgroup_iff K (g⁻¹ * h)).mp hh x
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  have hv := congrArg (fun z => g z) h'
  simpa only [← AlgEquiv.mul_apply,mul_inv_cancel_left] using hv

theorem action_lc (x : Pt E) : IsLocallyConstant (fun g : (Closure ≃ₐ[ℚ] Closure) => act E g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  cases x with
  | zero => exact Eventually.of_forall fun _ => rfl
  | some x y h =>
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (lc x) g,
      (IsLocallyConstant.iff_eventually_eq _).mp (lc y) g] with u hx hy
    simp only [act,WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

variable (D : Frame (Pt E))

def rep : ((Closure ≃ₐ[ℚ] Closure)) →* M where
  toFun g := matrix D (act E g)
  map_one' := by
    apply Matrix.ext_of_mulVec_single
    intro j
    apply unique D
    intro n
    rw [realize,identity,one_mulVec]
  map_mul' g h := by
    apply Matrix.ext_of_mulVec_single
    intro j
    apply unique D
    intro n
    rw [← mulVec_mulVec,realize,realize,realize,compose]

theorem equivariance (g : (Closure ≃ₐ[ℚ] Closure)) (n : ℕ) (v : V) :
    D.ev n (rep E D g *ᵥ v) = act E g (D.ev n v) :=
  realize D (act E g) n v

theorem continuous_rep : Continuous (rep E D) := by
  apply continuous_matrix
  intro i j
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (action_lc E (D.ev n (basis j))) g] with h hh
  have he : D.ev n (rep E D h *ᵥ basis j) = D.ev n (rep E D g *ᵥ basis j) := by
    rw [equivariance,equivariance]
    exact hh
  rw [basis,mulVec_single_one,mulVec_single_one] at he
  exact ((metric n ..).mp ((congruent D n _ _).mp he i)).trans_lt hn
end GaussianGeometry.Tower
end

noncomputable section
open scoped Classical NumberField
namespace GaussianGeometry.Halves
open Tate Tower
variable {T : Type} [AddCommGroup T]

def Four (T : Type) [AddCommGroup T] : Prop :=
  ∃ X Y : T, (2:ℕ) • X = 0 ∧ (2:ℕ) • Y = 0 ∧ X ≠ 0 ∧ Y ≠ 0 ∧ X + Y ≠ 0 ∧
    ∀ z : T, (2:ℕ) • z = 0 → z = 0 ∨ z = X ∨ z = Y ∨ z = X+Y

theorem mod_smul {n : ℕ} {x : T} (h : n • x = 0) (a : ℕ) : (a % n) • x = a • x := by
  calc
    (a % n) • x = (a % n + n * (a / n)) • x := by
      rw [add_smul,Nat.mul_comm n _,mul_smul,h,smul_zero,add_zero]
    _ = a • x := by rw [Nat.mod_add_div]

theorem nsmul_from_dvd {n : ℕ} {x : T} (h : (2^n:ℕ) • x = 0) (r : R) (a : ℕ)
    (ha : (2:R)^n ∣ r - a) : PadicInt.appr r n • x = a • x := by
  have he := PadicInt.zmod_congr_of_sub_mem_span n r _ _ (PadicInt.appr_spec n r)
    (Ideal.mem_span_singleton.mpr ha)
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rw [← mod_smul h (PadicInt.appr r n),he,mod_smul h]

theorem approx (r : R) (n : ℕ) : (2:R)^n ∣ r - (PadicInt.appr r n : R) := by
  simpa [Ideal.mem_span_singleton] using PadicInt.appr_spec n r

def scalar (n : ℕ) (x : T) (h : (2^n:ℕ) • x = 0) : R →+ T where
  toFun r := PadicInt.appr r n • x
  map_zero' := by
    simpa using nsmul_from_dvd h 0 0 (by simp)
  map_add' a b := by
    rw [nsmul_from_dvd h _ (PadicInt.appr a n + PadicInt.appr b n) ?_,add_smul]
    rw [Nat.cast_add,add_sub_add_comm]
    exact dvd_add (approx a n) (approx b n)

theorem scalar_one {n : ℕ} {x : T} (h : (2^n:ℕ) • x = 0) : scalar n x h 1 = x := by
  simpa [scalar] using nsmul_from_dvd h 1 1 (by simp)

theorem coherent {n : ℕ} {x y : T} (hx : (2^(n+1):ℕ) • x = 0)
    (hy : (2^n:ℕ) • y = 0) (h : (2:ℕ) • x = y) (r : R) :
    (2:ℕ) • scalar (n+1) x hx r = scalar n y hy r := by
  change (2:ℕ) • PadicInt.appr r (n+1) • x = PadicInt.appr r n • y
  rw [smul_comm,h]
  exact (nsmul_from_dvd hy r (PadicInt.appr r (n+1))
    ((pow_dvd_pow (2:R) (Nat.le_succ n)).trans (approx r (n+1)))).symm

theorem halves (h : Function.Surjective (fun z : T => (2:ℕ) • z))
    (x : T) (hx : (2:ℕ) • x = 0) :
    ∃ P : ℕ → T, P 0 = 0 ∧ P 1 = x ∧ (∀ n, (2:ℕ) • P (n+1) = P n) ∧
        ∀ n, (2^n:ℕ) • P n = 0 := by
  choose d hd using h
  let p : ℕ → T := Nat.rec x (fun _ a => d a)
  let P : ℕ → T := fun n => match n with
    | 0 => 0
    | m+1 => p m
  have he (n : ℕ) : (2:ℕ) • P (n+1) = P n := by
    cases n with
    | zero => exact hx
    | succ m => exact hd (p m)
  refine ⟨P,rfl,rfl,he,?_⟩
  intro n
  induction n with
  | zero => simp [P]
  | succ n ih => rw [pow_succ,mul_smul,he,ih]

theorem parity (x : T) (h : (2^1:ℕ) • x = 0) (r : R) :
    (scalar 1 x h r = 0 ∧ (2:R) ∣ r) ∨ scalar 1 x h r = x := by
  have h2 : (2:ℕ) • x = 0 := by simpa using h
  rcases Tate.binary r with ⟨s,rfl⟩|⟨s,rfl⟩
  · left
    refine ⟨?_,s,(two_mul s).symm⟩
    rw [map_add]
    change PadicInt.appr s 1 • x + PadicInt.appr s 1 • x = 0
    rw [← two_nsmul,smul_comm,h2,smul_zero]
  · right
    rw [map_add,map_add,scalar_one]
    change x + (PadicInt.appr s 1 • x + PadicInt.appr s 1 • x) = x
    rw [← two_nsmul,smul_comm,h2,smul_zero,add_zero]

def coord (n : ℕ) (x y : T) (hx : (2^n:ℕ) • x = 0) (hy : (2^n:ℕ) • y = 0) : V →+ T where
  toFun v := scalar n x hx (v 0) + scalar n y hy (v 1)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply,map_add]; abel

theorem first_ker (x y : T) (hx : (2^1:ℕ) • x = 0) (hy : (2^1:ℕ) • y = 0)
    (h1 : x ≠ 0) (h2 : y ≠ 0) (h3 : x+y ≠ 0) (v : V) :
    coord 1 x y hx hy v = 0 ↔ ∀ i, (2:R) ∣ v i := by
  change scalar 1 x hx (v 0) + scalar 1 y hy (v 1) = 0 ↔ _
  constructor
  · intro e
    rcases parity x hx (v 0) with ⟨ha,hd⟩|ha <;>
      rcases parity y hy (v 1) with ⟨hb,he⟩|hb <;> rw [ha,hb] at e
    · intro i; fin_cases i
      · exact hd
      · exact he
    · exact (h2 (by simpa using e)).elim
    · exact (h1 (by simpa using e)).elim
    · exact (h3 e).elim
  · intro h
    have hf (z : T) (hz : (2^1:ℕ) • z = 0) (i : Fin 2) : scalar 1 z hz (v i) = 0 := by
      simpa [scalar] using nsmul_from_dvd hz (v i) 0 (by simpa using h i)
    rw [hf,hf,zero_add]

theorem build (h : Function.Surjective (fun z : T => (2:ℕ) • z)) (hf : Four T) :
    Nonempty (Frame T) := by
  obtain ⟨X,Y,hx,hy,hX,hY,hZ,hc⟩ := hf
  obtain ⟨P,hP,hP',hp,hp'⟩ := halves h X hx
  obtain ⟨Q,hQ,hQ',hq,hq'⟩ := halves h Y hy
  subst X Y
  refine ⟨⟨fun n => coord n (P n) (Q n) (hp' n) (hq' n),?_,?_,
    first_ker _ _ _ _ hX hY hZ,?_⟩⟩
  · intro v; simp [coord,scalar,hP,hQ]
  · intro n v
    simp only [coord,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smul_add,
      coherent (hp' (n+1)) (hp' n) (hp n),coherent (hq' (n+1)) (hq' n) (hq n)]
  · intro z hz
    rcases hc z hz with rfl|rfl|rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨![1,0],by simp [coord,scalar_one]⟩
    · exact ⟨![0,1],by simp [coord,scalar_one]⟩
    · exact ⟨![1,1],by simp [coord,scalar_one]⟩
end GaussianGeometry.Halves
end

noncomputable section
open scoped Classical
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace GaussianGeometry.Geometry

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
section Roots
omit [CharZero F] in
theorem root3 (a b c : F) : ∃ x : F, x^3 + a*x^2 + b*x + c = 0 := by
  let f := (X:F[X])^3 + C a * X^2 + C b * X + C c
  have he : f.degree ≠ 0 := by
    intro h
    have h' := congrArg (fun p : F[X] => p.coeff 3) (eq_C_of_degree_eq_zero h)
    simp [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X] at h'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f he
  exact ⟨x,by simpa [IsRoot.def,f] using hx⟩

omit [CharZero F] in
theorem root4 (a b c d : F) : ∃ x : F, x^4 + a*x^3 + b*x^2 + c*x + d = 0 := by
  let f := (X:F[X])^4 + C a * X^3 + C b * X^2 + C c * X + C d
  have he : f.degree ≠ 0 := by
    intro h
    have h' := congrArg (fun p : F[X] => p.coeff 4) (eq_C_of_degree_eq_zero h)
    simp [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X] at h'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f he
  exact ⟨x,by simpa [IsRoot.def,f] using hx⟩

theorem split3 (a b c : F) :
    ∃ r u v : F, (∀ x : F, x^3 + a*x^2 + b*x + c = (x-r)*(x-u)*(x-v)) ∧
      (∀ x : F, 3*x^2 + 2*a*x + b =
        (x-u)*(x-v) + (x-r)*(x-v) + (x-r)*(x-u)) := by
  obtain ⟨r,hr⟩ := root3 a b c
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((a+r)^2 - 4*(b+r*(a+r))) (show 0 < 2 by decide)
  refine ⟨r,(s-(a+r))/2,(-s-(a+r))/2,?_,?_⟩
  · intro x
    linear_combination hr + ((x-r)/4)*hs
  · intro x
    linear_combination (1/4)*hs
end Roots

variable (W : Affine F)
def a : F := W.a₂ + W.a₁^2 / 4
def b : F := W.a₄ + W.a₁*W.a₃ / 2
def c : F := W.a₆ + W.a₃^2 / 4
def f (x : F) := x^3 + a W*x^2 + b W*x + c W
def d (x : F) := 3*x^2 + 2*a W*x + b W
def y (x z : F) := z - (W.a₁*x+W.a₃)/2

omit [IsAlgClosed F] in
theorem equation (x z : F) : W.Equation x (y W x z) ↔ z^2 = f W x := by
  rw [equation_iff',← sub_eq_zero (a:=z^2)]
  unfold y f a b c
  constructor <;> intro h <;> linear_combination h

variable [W.IsElliptic]
omit [IsAlgClosed F] in
theorem simple {x : F} (h : f W x = 0) : d W x ≠ 0 := by
  have e := (equation W x 0).mpr (by rw [h]; norm_num)
  have h' := ((nonsingular_iff' _ _).mp (equation_iff_nonsingular.mp e)).2
  intro hd
  unfold d a b at hd
  unfold y at h'
  rcases h' with h'|h'
  · apply h'; linear_combination -hd
  · apply h'; ring

def pt (x : F) (h : f W x = 0) : W.Point :=
  Point.some x (y W x 0) (equation_iff_nonsingular.mp ((equation W x 0).mpr
    (by rw [h]; norm_num)))

omit [IsAlgClosed F] in
theorem double_pt (x : F) (h : f W x = 0) : (2:ℕ) • pt W x h = 0 := by
  rw [two_nsmul]
  apply Point.add_self_of_Y_eq
  unfold y negY
  ring

omit [IsAlgClosed F] in
theorem classify (u : W.Point) (h : (2:ℕ) • u = 0) :
    u = 0 ∨ ∃ x : F, ∃ hx : f W x = 0, u = pt W x hx := by
  cases u with
  | zero => exact Or.inl rfl
  | some x w hw =>
    right
    rw [two_nsmul,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq] at h
    have he : w = y W x 0 := by
      have h' := h.2
      unfold negY at h'
      unfold y
      linear_combination h'/2
    subst w
    have hf := (equation W x 0).mp hw.1
    exact ⟨x,by simpa using hf.symm,rfl⟩

theorem four : Halves.Four W.Point := by
  obtain ⟨r,u,v,hf,hd⟩ := split3 (a W) (b W) (c W)
  have hr : f W r = 0 := by rw [f,hf]; ring
  have hu : f W u = 0 := by rw [f,hf]; ring
  have hv : f W v = 0 := by rw [f,hf]; ring
  have hru : r ≠ u := by
    intro he
    apply simple W hr
    rw [d,hd,he]
    ring
  let P := pt W r hr
  let Q := pt W u hu
  let S := pt W v hv
  have hP : P ≠ 0 := Point.some_ne_zero _
  have hQ : Q ≠ 0 := Point.some_ne_zero _
  have h1 : (2:ℕ) • P = 0 := double_pt W r hr
  have h2 : (2:ℕ) • Q = 0 := double_pt W u hu
  have h3 : P + Q ≠ 0 := by
    intro e
    have hpq : P = Q := add_left_cancel ((show P + P = 0 by simpa [two_nsmul] using h1).trans e.symm)
    exact hru (Point.some.inj hpq).1
  have h4 (z : W.Point) (hz : (2:ℕ) • z = 0) : z = 0 ∨ z = P ∨ z = Q ∨ z = S := by
    rcases classify W z hz with h|⟨x,hx,rfl⟩
    · exact Or.inl h
    have hm := hx
    rw [f,hf,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero] at hm
    rcases hm with (rfl|rfl)|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have he : P+Q = S := by
    rcases h4 (P+Q) (by rw [smul_add,h1,h2,zero_add]) with h|h|h|h
    · contradiction
    · exact (hQ (add_left_cancel (h.trans (add_zero P).symm))).elim
    · exact (hP (add_right_cancel (h.trans (zero_add Q).symm))).elim
    exact h
  refine ⟨P,Q,h1,h2,hP,hQ,h3,?_⟩
  rw [he]
  exact h4

theorem quartic (t : F) : ∃ x : F, f W x ≠ 0 ∧
    d W x ^ 2 = 4 * f W x * (t + 2*x + a W) := by
  obtain ⟨x,hx⟩ := root4 (-4*t) (-2*b W - 4*a W*t) (-8*c W -4*b W*t)
    ((b W)^2 - 4*c W*(t+a W))
  have h : d W x ^ 2 = 4 * f W x * (t+2*x+a W) := by
    unfold f d
    linear_combination hx
  refine ⟨x,?_,h⟩
  intro h'
  rw [h',mul_zero,zero_mul] at h
  exact pow_ne_zero 2 (simple W h') h

omit [IsAlgClosed F] [W.IsElliptic] in
theorem denominator (x z : F) : y W x z - W.negY x (y W x z) = 2*z := by
  unfold y negY
  ring

omit [IsAlgClosed F] [W.IsElliptic] in
theorem doubling_x {x z t : F} (hz : z ≠ 0)
    (h : d W x ^ 2 = 4 * z^2 * (t + 2*x + a W)) :
    W.addX x x (W.slope x x (y W x z) (y W x z)) = t := by
  have hy : y W x z ≠ W.negY x (y W x z) := by
    rw [← sub_ne_zero,denominator]
    exact mul_ne_zero two_ne_zero hz
  have hs : W.slope x x (y W x z) (y W x z) + W.a₁/2 = d W x / (2*z) := by
    rw [slope_of_Y_ne rfl hy,denominator]
    unfold d a b y
    field_simp
    ring
  have hg : (d W x / (2*z))^2 = t + 2*x + a W := by
    rw [div_pow,h,mul_pow]
    field_simp
    ring
  rw [← hs] at hg
  unfold addX
  unfold a at hg
  linear_combination hg

theorem surjective : Function.Surjective (fun P : W.Point => (2:ℕ) • P) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,smul_zero _⟩
  | some t u hu =>
    obtain ⟨x,hf,h⟩ := quartic W t
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f W x) (show 0 < 2 by decide)
    have hz' : z ≠ 0 := by intro he; apply hf; rw [← hz,he]; norm_num
    have hx := equation_iff_nonsingular.mp ((equation W x z).mpr hz)
    let P := Point.some _ _ hx
    have hy : y W x z ≠ W.negY x (y W x z) := by
      rw [← sub_ne_zero,denominator]
      exact mul_ne_zero two_ne_zero hz'
    have he : ((2:ℕ) • P).xRep = (Point.some _ _ hu).xRep := by
      change ((2:ℕ) • Point.some _ _ hx).xRep = _
      rw [two_nsmul,Point.add_some (fun he => hy he.2),Point.xRep_some,Point.xRep_some,
        doubling_x W hz' (by rw [hz]; exact h)]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep he with e|e
    · exact ⟨P,e⟩
    · exact ⟨-P,by change (2:ℕ) • (-P) = _; rw [smul_neg,e,neg_neg]⟩

theorem frame : Nonempty (Tower.Frame W.Point) := Halves.build (surjective W) (four W)

theorem elliptic (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Nonempty (Tower.Frame (Tower.Pt E)) := frame (E.map (algebraMap ℚ Transfer.Closure))
end GaussianGeometry.Geometry
end

noncomputable section
open scoped Classical NumberField
open WeierstrassCurve WeierstrassCurve.Affine
namespace GaussianGeometry.Division
open Geometry Tower Transfer

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (W : Affine F) [W.IsElliptic]

theorem half_root (r : F) (hr : f W r = 0) :
    ∃ (x w : F) (hx : W.Nonsingular x w), (2:ℕ) • Point.some x w hx = pt W r hr ∧
      (x-r)^2 = d W r := by
  obtain ⟨x,hf,h⟩ := quartic W r
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f W x) (show 0 < 2 by decide)
  have hz' : z ≠ 0 := by intro he; apply hf; rw [← hz,he]; norm_num
  have hx := equation_iff_nonsingular.mp ((equation W x z).mpr hz)
  let P := Point.some x (y W x z) hx
  have hy : y W x z ≠ W.negY x (y W x z) := by
    rw [← sub_ne_zero,denominator]
    exact mul_ne_zero two_ne_zero hz'
  have he : ((2:ℕ) • P).xRep = (pt W r hr).xRep := by
    change ((2:ℕ) • Point.some _ _ hx).xRep = _
    rw [two_nsmul,Point.add_some (fun he => hy he.2),Point.xRep_some,
      pt,Point.xRep_some,doubling_x W hz' (by rw [hz]; exact h)]
  refine ⟨x,y W x z,hx,?_,?_⟩
  · rcases Point.eq_or_eq_neg_of_xRep_eq_xRep he with e|e
    · exact e
    exact e.trans (eq_neg_iff_add_eq_zero.mpr
      (by rw [← two_nsmul]; exact double_pt W r hr)).symm
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    unfold f at hr
    unfold d f at h
    unfold d
    linear_combination h + 4*(r+2*x+a W)*hr

/-- A square root of every derivative at a cubic root forces a fixed square root of -1. -/
theorem gaussian (g : F ≃+* F) (h : ∀ r : F, f W r = 0 →
    g r = r ∧ ∃ z : F, g z = z ∧ z^2 = d W r) (i : F) (hi : i^2 = -1) : g i = i := by
  obtain ⟨r,u,v,hf,hd⟩ := split3 (a W) (b W) (c W)
  have hr : f W r = 0 := by rw [f,hf]; ring
  have hu : f W u = 0 := by rw [f,hf]; ring
  have hv : f W v = 0 := by rw [f,hf]; ring
  obtain ⟨er,s,es,hs⟩ := h r hr
  obtain ⟨eu,t,et,ht⟩ := h u hu
  obtain ⟨ev,w,ew,hw⟩ := h v hv
  let A := s*t*w
  let B := (r-u)*(r-v)*(u-v)
  have h1 : A^2 = d W r*d W u*d W v := by rw [show A=s*t*w from rfl,mul_pow,mul_pow,hs,ht,hw]
  have h2 : A^2 = -(B^2) := by
    rw [h1]
    unfold B d
    rw [hd,hd,hd]
    ring
  have h3 : B ≠ 0 := by
    intro he
    have hh : d W r * d W u * d W v = 0 := by rw [← h1,h2,he]; ring
    exact mul_ne_zero (mul_ne_zero (simple W hr) (simple W hu)) (simple W hv) hh
  have h4 : (A/B)^2 = i^2 := by
    rw [hi,div_pow,h2,neg_div,div_self (pow_ne_zero 2 h3)]
  have h5 : g (A/B) = A/B := by simp [A,B,er,eu,ev,es,et,ew]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h4 with e|e
  · rwa [e] at h5
  · rwa [e,map_neg,neg_inj] at h5

variable (E : WeierstrassCurve ℚ) (D : Frame (Pt E)) (g : (Closure ≃ₐ[ℚ] Closure))
open Tate Matrix
theorem scalar_mod_four {z : R} (h : rep E D g = z • (1:M)) :
    ∃ m : ℕ, m < 4 ∧ ∀ P : Pt E, (4:ℕ) • P = 0 → act E g P = m • P := by
  let m := PadicInt.appr z 2
  refine ⟨m,PadicInt.appr_lt z 2,?_⟩
  intro P hP
  obtain ⟨v,rfl⟩ := span_level D 2 P hP
  rw [← equivariance,h,smul_mulVec,one_mulVec,← map_nsmul]
  apply (congruent D 2 _ _).mpr
  intro j
  simp only [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,← sub_mul]
  exact dvd_mul_of_dvd_left (Halves.approx z 2) _

theorem fixed_x {x y : Closure} {hx : (E.toAffine.baseChange Closure).Nonsingular x y}
    (h : act E g (Point.some x y hx) = Point.some x y hx ∨
      act E g (Point.some x y hx) = -Point.some x y hx) : g x = x := by
  rcases h with h|h <;> exact (Point.some.inj h).1

theorem sign {m : ℕ} (hm : m < 4) (ha : ∀ P : Pt E, (4:ℕ) • P = 0 → act E g P = m • P)
    (P : Pt E) (hp : (2:ℕ) • (2:ℕ) • P = 0) (hn : (2:ℕ) • P ≠ 0) :
    act E g P = P ∨ act E g P = -P := by
  have ht : (4:ℕ) • P = 0 := by rw [← mul_smul] at hp; exact hp
  have hne : (2:ℕ) • act E g P ≠ 0 := by
    intro h
    rw [← map_nsmul] at h
    have he := congrArg (act E g⁻¹) h
    rw [← compose,inv_mul_cancel,identity,map_zero] at he
    contradiction
  rw [ha P ht] at hne ⊢
  interval_cases m
  · simp at hne
  · simp
  · contradiction
  · right
    rw [eq_neg_iff_add_eq_zero,← succ_nsmul]
    exact ht

theorem scalar_fixes [E.IsElliptic] {z : R} (h : rep E D g = z • (1:M))
    {i : Closure} (hi : i^2 = -1) : g i = i := by
  obtain ⟨m,hm,ha⟩ := scalar_mod_four E D g h
  let U := E.toAffine.baseChange Closure
  have : (E.toAffine.baseChange Closure).IsElliptic := by
    change (E.map (algebraMap ℚ Closure)).IsElliptic; infer_instance
  apply gaussian U g.toRingEquiv _ i hi
  intro r hr
  obtain ⟨x,w,hx,hP,hx'⟩ := half_root U r hr
  let P : Pt E := Point.some x w hx
  have hp : (2:ℕ) • P = pt U r hr := hP
  have h1 : (2:ℕ) • (2:ℕ) • P = 0 := by rw [hp]; exact double_pt U r hr
  have h2 : (2:ℕ) • P ≠ 0 := by rw [hp]; exact Point.some_ne_zero _
  have hs := sign E g hm ha P h1 h2
  have hgx : g x = x := fixed_x E g (hx:=hx) hs
  have he : act E g ((2:ℕ) • P) = (2:ℕ) • P ∨ act E g ((2:ℕ) • P) = -((2:ℕ) • P) := by
    rw [map_nsmul]
    rcases hs with hs|hs
    · exact Or.inl (by rw [hs])
    · exact Or.inr (by rw [hs]; exact smul_neg (2:ℕ) P)
  rw [hp] at he
  have hgr : g r = r := fixed_x E g (x:=r) (y:=y U r 0) (hx:=
    equation_iff_nonsingular.mp ((equation U r 0).mpr (by rw [hr]; norm_num))) he
  exact ⟨hgr,x-r,show g (x-r) = x-r by rw [map_sub,hgx,hgr],hx'⟩

section MatrixTest
variable {S : Type} [CommRing S] [IsDomain S]

theorem square_scalar {A : Mat S} {b : S} (h : A * A = b • (1:Mat S))
    (ht : A.trace ≠ 0) : A = A 0 0 • (1:Mat S) := by
  have h01 := congrArg (fun T : Mat S => T 0 1) h
  have h10 := congrArg (fun T : Mat S => T 1 0) h
  have h00 := congrArg (fun T : Mat S => T 0 0) h
  have h11 := congrArg (fun T : Mat S => T 1 1) h
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h01 h10 h00 h11
  have h0 : A 0 0 + A 1 1 ≠ 0 := by simpa [Matrix.trace,Fin.sum_univ_two] using ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · apply (mul_eq_zero.mp (show (A 0 0 + A 1 1)*A 0 1 = 0 by linear_combination h01)).resolve_left h0
  · apply (mul_eq_zero.mp (show (A 0 0 + A 1 1)*A 1 0 = 0 by linear_combination h10)).resolve_left h0
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (A 0 0 + A 1 1)*(A 1 1 - A 0 0) = 0 by
      linear_combination h11 - h00)).resolve_left h0
end MatrixTest

/-- A scalar square and movement of i imply a zero trace. -/
theorem zero_of_square [E.IsElliptic] {p : ℕ}
    (h : ∀ n : ℕ, ∀ P : Pt E, (2^n:ℕ) • P = 0 → act E (g*g) P = -(p • P))
    {i : Closure} (hi : i^2 = -1) (hm : g i ≠ i) : (rep E D g).trace = 0 := by
  have he : rep E D g * rep E D g = (-(p:R)) • (1:M) := by
    rw [← map_mul]
    apply Matrix.ext_of_mulVec_single
    intro j
    apply Tower.unique D
    intro n
    rw [equivariance,h n _ (killed D n _),smul_mulVec,one_mulVec,neg_smul,
      Nat.cast_smul_eq_nsmul,map_neg,map_nsmul]
  by_contra ht
  exact hm (scalar_fixes E D g (square_scalar he ht) hi)
end GaussianGeometry.Division
end

noncomputable section
namespace GaussianGeometry.Points
open Transfer Tower Tate Matrix WeierstrassCurve.Affine
open scoped Classical NumberField Pointwise

variable (E : WeierstrassCurve ℚ) (D : Frame (Pt E))
theorem fixed {g : (Closure ≃ₐ[ℚ] Closure)} (h : ∀ n : ℕ, ∀ P : Pt E, (2^n:ℕ) • P = 0 → act E g P = P) :
    rep E D g = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply Tower.unique D
  intro n
  rw [equivariance,one_mulVec]
  exact h _ _ (killed D _ _)

end GaussianGeometry.Points
end

open GaussianGeometry GaussianGeometry.Transfer GaussianGeometry.Tower in
theorem OMA.solution : OMA.R_mo_49937_R3_H2_R1.H2 := by
  classical
  intro E hE
  obtain ⟨D⟩ := Geometry.elliptic E
  refine ⟨rep E D,continuous_rep E D,fun g h => Points.fixed E D h,?_,?_⟩
  · intro g h he n P hk
    obtain ⟨v,hv⟩ := span_level D n P hk
    change act E g P = act E h P
    rw [← hv,← equivariance,← equivariance,he]
  · intro i g hi hg m hm
    exact Division.zero_of_square E D g hm hi hg
