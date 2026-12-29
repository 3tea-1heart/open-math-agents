import OMAStatements.S_mo_478633
import Mathlib

namespace OMA.P_mo_478633
open OMA.S_mo_478633

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

@[simp] theorem dual_add (f g : AlgDual k A) (a : A) :
    (f + g).toLinearMap a = f.toLinearMap a + g.toLinearMap a := rfl
@[simp] theorem dual_sub (f g : AlgDual k A) (a : A) :
    (f - g).toLinearMap a = f.toLinearMap a - g.toLinearMap a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
@[simp] theorem dual_zero (a : A) : (0 : AlgDual k A).toLinearMap a = 0 := rfl
@[simp] theorem dual_act (a b : A) (f : AlgDual k A) :
    (a • f).toLinearMap b = f.toLinearMap (a*b) := rfl
@[simp] theorem dual_scale (c : k) (f : AlgDual k A) (b : A) :
    (c • f).toLinearMap b = c * f.toLinearMap b := rfl

theorem dual_ext {f g : AlgDual k A} (h : ∀ a, f.toLinearMap a = g.toLinearMap a) : f = g :=
  congrArg AlgDual.mk (LinearMap.ext h)

theorem dual_inj : IsInjectiveMod A (AlgDual k A) := by
  have : IsScalarTower k A (AlgDual k A) := .of_algebraMap_smul fun c f => dual_ext fun a => by
    rw [dual_act, ← Algebra.smul_def, map_smul]; rfl
  have : Module.Injective A (AlgDual k A) := Module.Baer.injective fun I g => by
    let v : AlgDual k A →ₗ[k] k := ⟨⟨fun f => f.toLinearMap 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    obtain ⟨l, hl⟩ := (v ∘ₗ g.restrictScalars k).exists_extend (p := I.restrictScalars k)
    refine ⟨.toSpanSingleton A _ ⟨l⟩, fun x hx => dual_ext fun a => ?_⟩
    refine (congrArg l (mul_comm x a)).trans ((DFunLike.congr_fun hl (a • ⟨x, hx⟩ : I)).trans ?_)
    change (g (a • ⟨x, hx⟩)).toLinearMap 1 = _
    rw [map_smul, dual_act, mul_one]
  intro _ _ _ _ _ _ i hi f
  exact (this.out i hi f).imp fun _ => LinearMap.ext

theorem ext_vanish (A X I : Type) [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup I] [Module A I] (P : ProjResolution A X) (hI : IsInjectiveMod A I)
    (n : ℕ) (c : ExtCohomology P I n) : c = extZero P I n := by
  let _ := P.instAdd
  let _ := P.instMod
  obtain ⟨f, rfl⟩ := Quot.exists_rep c
  obtain ⟨h, hh⟩ := hI _ _ ((P.d n).ker.liftQ (P.d n) le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ rfl))
    ((P.d n).ker.liftQ f.val fun x hx => by
      obtain ⟨y, rfl⟩ := (P.exact_succ n x).mp hx
      exact f.property y)
  exact Quot.sound ⟨h, fun x => (sub_zero _).trans
    (DFunLike.congr_fun hh (Submodule.Quotient.mk x)).symm⟩

def π : DualNumbers k →ₗ[k] k := ⟨⟨DualNumbers.c1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def π1 : TruncTwoVar k →ₗ[k] k := ⟨⟨TruncTwoVar.c1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def π2 : TruncTwoVar k →ₗ[k] k := ⟨⟨TruncTwoVar.c2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem D_mul1 (a b : DualNumbers k) : (a*b).c1 = a.c0*b.c1+a.c1*b.c0 := rfl
@[simp] theorem T_mul1 (a b : TruncTwoVar k) : (a*b).c1 = a.c0*b.c1+a.c1*b.c0 := rfl
@[simp] theorem T_mul2 (a b : TruncTwoVar k) : (a*b).c2 = a.c0*b.c2+a.c2*b.c0 := rfl

def coc2 : Harr2Cocycle k (DualNumbers k) (AlgDual k (DualNumbers k)) := by
  refine ⟨⟨π.smulRight (π.smulRight ⟨π⟩), ?_⟩, ?_⟩ <;> intros <;> apply dual_ext <;> intro <;>
    simp [harrD2, π] <;> ring

def coc3 : Harr3Cocycle k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) := by
  refine ⟨⟨(LinearMap.smulRightₗ ∘ₗ (π1.smulRight π2 - π2.smulRight π1)).compl₂
    (π1.smulRight ⟨π2⟩ - π2.smulRight ⟨π1⟩), ?_, ?_⟩, ?_⟩ <;> intros <;> apply dual_ext <;>
    intro <;> simp [harrD3, π1, π2] <;> ring

theorem nonzero2 (k : Type) [Field k] :
    ∃ c, c ≠ harr2Zero k (DualNumbers k) (AlgDual k (DualNumbers k)) := by
  let e : DualNumbers k := ⟨0,1⟩
  have he : e*e = 0 := by change DualNumbers.mk (0*0) (0*1+1*0) = ⟨0,0⟩; simp
  refine ⟨Quot.mk _ coc2, fun h => ?_⟩
  have H := congrArg (Quot.lift (fun f => (f.val.toFun e e).toLinearMap e) fun f g ⟨h, hh⟩ =>
    sub_eq_zero.mp <| by simpa [harrD1, he] using congrArg (·.toLinearMap e) (hh e e)) h
  simp [harr2Zero, coc2, π, e] at H

theorem nonzero3 (k : Type) [Field k] :
    ∃ c, c ≠ harr3Zero k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) := by
  let x : TruncTwoVar k := ⟨0,1,0⟩
  let y : TruncTwoVar k := ⟨0,0,1⟩
  have m (a b : TruncTwoVar k) (ha : a.c0 = 0) (hb : b.c0 = 0) : a*b = 0 := by
    change TruncTwoVar.mk (a.c0*b.c0) (a.c0*b.c1+a.c1*b.c0) (a.c0*b.c2+a.c2*b.c0) = ⟨0,0,0⟩
    simp [ha, hb]
  refine ⟨Quot.mk _ coc3, fun h => ?_⟩
  have H := congrArg (Quot.lift (fun f => (f.val.toFun x x y).toLinearMap y) fun f g ⟨h, hh⟩ =>
    sub_eq_zero.mp <| by simpa [harrD2, m, x, y] using congrArg (·.toLinearMap y) (hh x x y)) h
  simp [harr3Zero, coc3, π1, π2, x, y] at H

theorem harr1_result (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] [IsScalarTower k (DualNumbers k) M] :
      Function.Injective (harr1EvalEps k M) ∧
      ∀ m : M, (∃ f : Harr1 k (DualNumbers k) M, harr1EvalEps k M f = m) ↔
        DualNumbers.eps k • m + DualNumbers.eps k • m = 0 := by
  let e := DualNumbers.eps k
  have he : e*e = 0 := by change DualNumbers.mk (0*0) (0*1+1*0) = ⟨0,0⟩; simp
  have decomp (a : DualNumbers k) : a = a.c0 • (1 : DualNumbers k) + a.c1 • e := by
    change DualNumbers.mk a.c0 a.c1 = ⟨a.c0*1+a.c1*0, a.c0*0+a.c1*1⟩
    simp
  have act (a : DualNumbers k) (m : M) : a • m = a.c0 • m + a.c1 • e • m := by
    conv_lhs => rw [decomp a]
    rw [add_smul, smul_assoc, one_smul, smul_assoc]
  have hf (f : Harr1 k (DualNumbers k) M) (a : DualNumbers k) : f.val a = a.c1 • f.val e := by
    have h1 : f.val 1 = 0 := by simpa [harrD1] using f.property 1 1
    conv_lhs => rw [decomp a]
    simp [h1]
  refine ⟨fun f g h => Subtype.ext <| LinearMap.ext fun a => ?_, fun m => ⟨?_, fun hm => ?_⟩⟩
  · rw [hf f, hf g]; exact congrArg (a.c1 • ·) h
  · rintro ⟨f, rfl⟩
    have := f.property e e
    rw [harrD1, he, map_zero, sub_zero] at this
    exact this
  · refine ⟨⟨π.smulRight m, fun a b => ?_⟩, one_smul _ _⟩
    change a • b.c1 • m - (a*b).c1 • m + b • a.c1 • m = 0
    rw [act a, act b, D_mul1]
    linear_combination (norm := module) (a.c1*b.c1) • hm

theorem etale_result (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (k × k) M] [IsScalarTower k (k × k) M] :
      ∀ c : Harr2 k (k × k) M, c = harr2Zero k (k × k) M := by
  intro c
  obtain ⟨f, rfl⟩ := Quot.exists_rep c
  let F := f.val.toFun
  let e : k × k := (1,0)
  have key (a b z : k × k) (s : k) (hz : z*a = s • z) (hz2 : z*z = z) :
      z • F a b = a • z • F z b - z • F z (a*b) + b • z • F z a := by
    have H := congrArg (z • ·) (f.property z a b)
    simp only [harrD2, smul_sub, smul_add, smul_zero, smul_smul z z, hz2, hz, map_smul,
      LinearMap.smul_apply] at H
    rw [smul_smul a, mul_comm a, hz, smul_assoc]
    linear_combination (norm := module) H
  refine Quot.sound ⟨e • F e + (1-e) • F (1-e), fun a b => (sub_zero _).trans ?_⟩
  have H := congrArg₂ (· + ·) (key a b e a.1 (by ext <;> simp [e]) (by ext <;> simp [e]))
    (key a b (1-e) a.2 (by ext <;> simp [e]) (by ext <;> simp [e]))
  simp only [harrD1, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) H

end OMA.P_mo_478633

open OMA.P_mo_478633 in
theorem OMA.solution : type_of% @OMA.S_mo_478633.main := by
  refine ⟨ext_vanish, fun k _ => ?_, fun k _ => ?_, harr1_result, etale_result⟩
  · obtain ⟨c,hc⟩ := nonzero2 k
    exact ⟨dual_inj, ⟨c,hc⟩, fun X _ _ P ⟨e⟩ => hc <| e.injective <|
      (ext_vanish _ _ _ P dual_inj _ _).trans (ext_vanish _ _ _ P dual_inj _ _).symm⟩
  · obtain ⟨c,hc⟩ := nonzero3 k
    exact ⟨dual_inj, ⟨c,hc⟩, fun X _ _ P ⟨e⟩ => hc <| e.injective <|
      (ext_vanish _ _ _ P dual_inj _ _).trans (ext_vanish _ _ _ P dual_inj _ _).symm⟩
