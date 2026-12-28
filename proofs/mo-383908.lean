import OMAStatements.S_mo_383908
import Mathlib

section
open OMA.S_mo_383908 LieAlgebra.SpecialLinear
namespace Help
variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [LieRing L] [LieAlgebra K L]

lemma autExt {a b : LieAut K L} (h : ∀ x, a.toEquiv x = b.toEquiv x) : a = b :=
  congrArg LieAut.mk (LieEquiv.ext h)

lemma uniq {a b : LieAut K L} (ha : IsCartanInvolution K L a)
    (hb : IsCartanInvolution K L b) (hp : ∀ x, x ∈ cartanP K L a ↔ x ∈ cartanP K L b) :
    a = b := by
  refine autExt fun x => sub_eq_zero.mp ?_
  have i {c : LieAut K L} (hc : IsCartanInvolution K L c) y : c.toEquiv (c.toEquiv y) = y :=
    congrArg (fun t : LieAut K L => t.toEquiv y) hc.1
  have hh : a.toEquiv (x - b.toEquiv x) = -(x - b.toEquiv x) :=
    (hp _).mpr (show b.toEquiv _ = _ by rw [map_sub, i hb, neg_sub])
  set d := a.toEquiv x - b.toEquiv x with e
  have hd : a.toEquiv d = -d := by
    rw [map_sub] at hh
    rw [e, map_sub, i ha]
    linear_combination (norm := abel) hh
  have he : b.toEquiv d = -d := (hp d).mp hd
  by_contra hn
  have h := ha.2 d hn
  have u := LieAlgebra.killingForm_of_equiv_apply a.toEquiv x d
  have v := LieAlgebra.killingForm_of_equiv_apply b.toEquiv x d
  have w := (killingForm K L).map_sub₂ (a.toEquiv x) (b.toEquiv x) d
  rw [hd, map_neg] at u h
  rw [he, map_neg] at v
  rw [neg_neg] at h
  rw [← e] at w
  exact h.ne' (by linear_combination w + v - u)

lemma general (a f : LieAut K L) (ha : IsCartanInvolution K L a) :
    IsCartanInvolution K L (f * a * f⁻¹) ∧
    (∀ x y, cartanMetric K L (f * a * f⁻¹) (f.toEquiv x) (f.toEquiv y) =
      cartanMetric K L a x y) ∧
    ((∀ x, x ∈ cartanP K L a ↔ f.toEquiv x ∈ cartanP K L a) ↔ f * a * f⁻¹ = a) := by
  have act x : (f * a * f⁻¹).toEquiv (f.toEquiv x) = f.toEquiv (a.toEquiv x) :=
    congrArg (fun y => f.toEquiv (a.toEquiv y)) (f.toEquiv.symm_apply_apply x)
  have met x y : cartanMetric K L (f * a * f⁻¹) (f.toEquiv x) (f.toEquiv y) =
      cartanMetric K L a x y := by
    simp only [cartanMetric, act, LieAlgebra.killingForm_of_equiv_apply]
  have hb : IsCartanInvolution K L (f * a * f⁻¹) := by
    refine ⟨by simpa using congrArg (MulAut.conj f) ha.1, fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := f.toEquiv.surjective z
    exact (ha.2 x (by simpa using hz)).trans_eq (met x x).symm
  have p x : x ∈ cartanP K L a ↔ f.toEquiv x ∈ cartanP K L (f * a * f⁻¹) := by
    simp [cartanP, act, ← map_neg]
  exact ⟨hb, met, fun h => uniq hb ha (f.toEquiv.surjective.forall.2 fun x =>
    (p x).symm.trans (h x)), fun h => by rwa [h] at p⟩

abbrev M (k : Type) := Matrix (Fin 2) (Fin 2) k
abbrev S (k : Type) [Field k] := sl (Fin 2) k
abbrev A (k : Type) [Field k] := LieAut k (S k)

def X (a b c : K) : S K :=
  ⟨!![a,b;c,-a], (Matrix.trace_fin_two_of ..).trans (add_neg_cancel a)⟩

lemma diag (x : S K) : x.val 1 1 = -x.val 0 0 :=
  eq_neg_of_add_eq_zero_right ((Matrix.trace_fin_two _).symm.trans x.2)

def coord : S K ≃ₗ[K] (Fin 3 → K) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  invFun v := X (v 0) (v 1) (v 2)
  left_inv x := Subtype.ext <| by
    simpa [X, ← diag x] using x.val.eta_fin_two.symm
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

lemma kill (x y : S K) :
    killingForm K (S K) x y = 4 * (x.val * y.val).trace := by
  rw [killingForm_apply_apply, ← LinearMap.trace_conj' _ coord,
    LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin 3))]
  simp [Matrix.trace, Fin.sum_univ_succ, LinearEquiv.conj_apply,
    LieAlgebra.ad_apply, coord, X, Pi.single_apply, LieSubalgebra.coe_bracket,
    Ring.lie_def, Matrix.vecMul, dotProduct, Matrix.mul_apply, diag x, diag y]
  ring

def E (k : Type) [Field k] : S k := X 0 1 0
def F (k : Type) [Field k] : S k := X 0 0 1

lemma theta : IsCartanInvolution K (S K) (sl2CartanTheta K) := by
  refine ⟨autExt (sl2CartanTheta K).toEquiv.left_inv, fun x hx => ?_⟩
  rw [kill]
  change 0 < -(4 * (x.val * -x.val.transpose).trace)
  contrapose! hx
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag x] at hx
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [diag x] <;>
    nlinarith [sq_nonneg (x.val 0 0), sq_nonneg (x.val 0 1), sq_nonneg (x.val 1 0)]

lemma trinv (f : A K) (x y : S K) :
    ((f.toEquiv x).val * (f.toEquiv y).val).trace = (x.val * y.val).trace :=
  mul_left_cancel₀ four_ne_zero <| by
    simpa only [kill] using LieAlgebra.killingForm_of_equiv_apply f.toEquiv x y

lemma pair (x y : S K) : x.val * y.val + y.val * x.val = (x.val * y.val).trace • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag x, diag y] <;> ring

lemma square (x : S K) (h : (x.val * x.val).trace = 0) : x.val * x.val = 0 := by
  have := pair x x
  rw [h, zero_smul, ← two_smul K] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

lemma frame (x y : S K) (hx : x.val * x.val = 0) (hy : y.val * y.val = 0)
    (ht : x.val * y.val + y.val * x.val = 1) :
    ∃ g : M K, g.det ≠ 0 ∧ x.val * g = g * (E K).val ∧ y.val * g = g * (F K).val := by
  let g (j : Fin 2) : M K := .of fun i => ![x.val i j, (y.val * x.val) i j]
  obtain ⟨j, hj⟩ : ∃ j, (g j).det ≠ 0 := by
    by_contra! hn
    have h := congrFun₂ hx 0 0
    have t := congrFun₂ ht 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h t
    have u : (g 1).det = x.val 0 1 := by
      simp [g, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, diag x, diag y]
      linear_combination x.val 0 1 * t - y.val 0 1 * h
    have v : (g 0).det = -x.val 1 0 := by
      simp [g, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, diag y]
      linear_combination -x.val 1 0 * t + y.val 1 0 * h
    rw [hn] at u v
    have w : x.val 1 0 = 0 := by simpa using v.symm
    simp [← u, w] at h t
    simp [h] at t
  have hu : x.val * (y.val * x.val) = x.val := by
    rw [← mul_assoc, eq_sub_of_add_eq ht, sub_mul, one_mul, mul_assoc, hx, mul_zero, sub_zero]
  have hv : y.val * (y.val * x.val) = 0 := by rw [← mul_assoc, hy, zero_mul]
  have r (m : M K) : m * (E K).val = .of (fun i => ![0, m i 0]) ∧
      m * (F K).val = .of (fun i => ![m i 1, 0]) := by
    constructor <;> ext i k <;> fin_cases k <;> simp [E, F, X, Matrix.mul_apply]
  refine ⟨g j, hj, ?_, ?_⟩
  · rw [(r _).1]; ext i k; fin_cases k; exacts [congrFun₂ hx i j, congrFun₂ hu i j]
  · rw [(r _).2]; ext i k; fin_cases k; exacts [rfl, congrFun₂ hv i j]

lemma conj {a : A K} {g : M K} (hg : g.det ≠ 0) {z : S K}
    (u : (a.toEquiv z).val * g = g * z.val) : a.toEquiv z = (sl2Ad K g hg).toEquiv z :=
  Subtype.ext <| show _ = g * z.val * g⁻¹ by simp [← u, hg]

lemma classify (a : A K) : ∃ (g : M K) (hg : g.det ≠ 0), a = sl2Ad K g hg := by
  obtain ⟨g, hg, u, v⟩ := frame (a.toEquiv (E K)) (a.toEquiv (F K))
    (square _ (by rw [trinv]; simp [E, X, Matrix.trace_fin_two]))
    (square _ (by rw [trinv]; simp [F, X, Matrix.trace_fin_two]))
    (by rw [pair, trinv]; simp [E, F, X, Matrix.trace_fin_two])
  refine ⟨g, hg, autExt fun z => ?_⟩
  have h : z = z.val 0 0 • ⁅E K, F K⁆ + z.val 0 1 • E K + z.val 1 0 • F K := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, X, LieSubalgebra.coe_bracket, Ring.lie_def, diag z]
  rw [h]
  simp only [map_add, map_smul, LieEquiv.map_lie, conj hg u, conj hg v]

lemma adMul (g h : M K) (u : g.det ≠ 0) (v : h.det ≠ 0) :
    sl2Ad K g u * sl2Ad K h v = sl2Ad K (g * h) (by simp [u, v]) :=
  autExt fun x => Subtype.ext <| by
    change g * (h * x.val * h⁻¹) * g⁻¹ = (g * h) * x.val * (g * h)⁻¹
    simp only [Matrix.mul_inv_rev, mul_assoc]

lemma adScale (g : M K) (u : g.det ≠ 0) (s : K) (v : (s • g).det ≠ 0) :
    sl2Ad K g u = sl2Ad K (s • g) v :=
  autExt fun z => conj v <| by
    change g * z.val * g⁻¹ * (s • g) = (s • g) * z.val
    simp [u]

lemma central (m : M K) (h : m * (E K).val = (E K).val * m) : 0 ≤ m.det := by
  have a := congrFun₂ h 0 0
  have b := congrFun₂ h 0 1
  simp [E, X, Matrix.mul_apply] at a b
  rw [Matrix.det_fin_two, ← a, b, mul_zero, sub_zero]
  exact mul_self_nonneg _

lemma same {g h : M K} (u : g.det ≠ 0) {v : h.det ≠ 0} (w : h.det = 1)
    (e : sl2Ad K g u = sl2Ad K h v) : 0 < g.det := by
  have q : g * (E K).val * g⁻¹ = h * (E K).val * h⁻¹ :=
    congrArg (fun a : A K => (a.toEquiv (E K)).val) e
  have c := central (h⁻¹ * g) (by simpa [mul_assoc, u, w] using congrArg (h⁻¹ * · * g) q)
  simp [w] at c
  exact c.lt_of_ne' u

end Help

open Help

theorem OMA.solution : type_of% @OMA.S_mo_383908.main := by
  refine ⟨general, ?_, ?_, ?_⟩
  · intro K _ _ _
    let g : M K := !![1,1;0,1]
    have hg : g.det ≠ 0 := by simp [g, Matrix.det_fin_two]
    have t := general (sl2CartanTheta K) (sl2Ad K g hg) theta
    refine ⟨theta, _, ⟨X 1 0 0, ?_, fun h => ?_⟩, t.1, t.2.1⟩
    · exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    · let m := g * (X (1 : K) 0 0).val * g⁻¹
      have e := congrFun₂ (neg_injective (show -m.transpose = -m from congrArg Subtype.val h)) 0 1
      norm_num [m, g, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
        Matrix.mul_apply, X] at e
  · intro G _ N _ T h
    refine ⟨(QuotientGroup.quotientMulEquivOfEq ?_).trans
      (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' N).comp T.subtype) ?_)⟩
    · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']; rfl
    · intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨n, hn, k, hk, rfl⟩ := h g
      exact ⟨⟨k, hk⟩, by simp [(QuotientGroup.eq_one_iff n).mpr hn]⟩
  · intro K _ _ _ sq
    have key (g : M K) (u : g.det ≠ 0) : sl2Ad K g u ∈ sl2InnerAut K ↔ 0 < g.det := by
      refine ⟨fun ⟨h, w, e⟩ => same u w e, fun p => ?_⟩
      obtain ⟨s, hs⟩ := sq _ (inv_pos.mpr p)
      have v : (s • g).det = 1 := by
        rw [Matrix.det_smul, Fintype.card_fin, pow_two, hs, inv_mul_cancel₀ u]
      exact ⟨_, v, adScale g u s _⟩
    have i : (sl2InnerAut K).index = 2 := by
      have d : (!![1,0;0,-1] : M K).det = -1 := by simp [Matrix.det_fin_two]
      refine Subgroup.index_eq_two_iff.2 ⟨sl2Ad K !![1,0;0,-1] (by simp [d]), fun b => ?_⟩
      obtain ⟨g, u, rfl⟩ := classify b
      rw [adMul, key, key, Matrix.det_mul, d, mul_neg_one, neg_pos]
      exact u.lt_or_gt.imp (fun p => ⟨p, p.not_gt⟩) fun p => ⟨p, p.not_gt⟩
    have n := Subgroup.normal_of_index_eq_two i
    exact ⟨n, classify, ⟨mulEquivOfPrimeCardEq (p := 2) i (by simp)⟩⟩
end
