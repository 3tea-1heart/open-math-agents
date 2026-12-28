import OMAStatements.S_mo_347375
import Mathlib

-- Problem: mo-347375
-- Upstream: https://mathoverflow.net/questions/347375
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_347375
open OMA.S_mo_347375

instance ag (A : AbGrp) : AddCommGroup A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with add_comm := A.add_comm }

def bd (C : AbCochain) : (i : ℕ) → AddSubgroup (C.obj i).carrier
  | 0 => ⊥
  | i+1 => (AddMonoidHom.mk' (C.d i) (C.d_add i)).range

lemma mem (C : AbCochain) (i : ℕ) (x : (C.obj i).carrier) :
    x ∈ bd C i ↔ IsCoboundary C i x := by cases i <;> rfl

lemma exactRel {C : AbCochain} {i : ℕ} {x y : Cocycle C i}
    (h : cohomMk C i x = cohomMk C i y) : CohomRel C i x y :=
  (mem C i _).mp (QuotientAddGroup.eq_iff_sub_mem.mp (congrArg
    (Quot.lift (fun z : Cocycle C i => (z.val : (C.obj i).carrier ⧸ bd C i))
      fun _ _ e => QuotientAddGroup.eq_iff_sub_mem.mpr ((mem C i _).mpr e)) h))

lemma ns {A : Type} [AddCommGroup A] (n : ℕ) (x : A) :
    S_mo_347375.nsmul 0 (· + ·) n x = n • x := by
  induction n <;> simp [S_mo_347375.nsmul, succ_nsmul, *]

lemma fs (A : AbGrp) {n : ℕ} (f : Fin n → A.carrier) : finSum A f = ∑ j, f j := by
  induction n <;> simp [finSum, Fin.sum_univ_castSucc, *] <;> rfl

variable {m : ℕ} {G : FinGroup m}
def avg (G : FinGroup m) (V : QVec) (f : Fin m → V.carrier) :=
  V.divPos m G.pos (∑ j, f j)

lemma mulDiv (G : FinGroup m) (V : QVec) (x : V.carrier) : m • V.divPos m G.pos x = x := by
  rw [← ns]
  exact V.nsmul_divPos m G.pos _

lemma mulAvg (G : FinGroup m) (V : QVec) (f : Fin m → V.carrier) :
    m • avg G V f = ∑ j, f j := mulDiv G ..

lemma cancel (G : FinGroup m) (V : QVec) {x y : V.carrier} (h : m • x = m • y) : x = y := by
  rw [← ns, ← ns] at h
  exact Function.LeftInverse.injective (V.divPos_nsmul m G.pos) h

lemma re (G : FinGroup m) (V : QVec) (a : GroupAction G V.toAbGrp) (x : V.carrier) :
    reynolds G V a x = avg G V (a.act · x) := congrArg _ (fs _ _)

lemma avgMap (G : FinGroup m) (V W : QVec) (p : V.carrier →+ W.carrier)
    (f : Fin m → V.carrier) : p (avg G V f) = avg G W (p <| f ·) :=
  cancel G W (by rw [← map_nsmul, mulAvg, map_sum, mulAvg])

lemma fixed (G : FinGroup m) (V : QVec) (a : GroupAction G V.toAbGrp)
    (x : V.carrier) (h : IsInvariant G V.toAbGrp a x) : reynolds G V a x = x := by
  rw [re]
  exact cancel G V (by rw [mulAvg, Fintype.sum_congr _ _ h]; simp)

lemma inv (G : FinGroup m) (V : QVec) (a : GroupAction G V.toAbGrp)
    (x : V.carrier) : IsInvariant G V.toAbGrp a (reynolds G V a x) := by
  intro g
  let e : Equiv.Perm (Fin m) := ⟨G.mul g, G.mul (G.inv g),
    fun j => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul],
    fun j => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]⟩
  rw [re]
  refine (avgMap G V V (AddMonoidHom.mk' _ (a.act_add g)) _).trans
    (congrArg (V.divPos m G.pos) ?_)
  change ∑ j, a.act g (a.act j x) = _
  simp only [← a.act_mul]
  exact Equiv.sum_comp e (a.act · x)

variable (C : GQCochain G)
lemma chain (i : ℕ) (x : (C.obj i).carrier) :
    C.d i (reynolds G (C.obj i) (C.action i) x) =
    reynolds G (C.obj (i+1)) (C.action (i+1)) (C.d i x) := by
  rw [re, re]
  exact (avgMap G _ _ (AddMonoidHom.mk' _ (C.d_add i)) _).trans
    (congrArg (avg G _) (funext (C.d_equiv i · x)))

abbrev U (C : GQCochain G) := C.toGAbCochain.toAbCochain
abbrev I (C : GQCochain G) := invCochain C.toGAbCochain

def forget {i : ℕ} (x : Cocycle (I C) i) : Cocycle (U C) i :=
  ⟨x.val.val, congrArg Subtype.val x.property⟩

lemma liftRel {i : ℕ} (x y : Cocycle (I C) i)
    (h : CohomRel (U C) i (forget C x) (forget C y)) :
    cohomMk (I C) i x = cohomMk (I C) i y := by
  apply Quot.sound
  cases i with
  | zero => exact Subtype.ext h
  | succ k =>
    obtain ⟨b,hb⟩ := h
    exact ⟨⟨_, inv G _ _ b⟩, Subtype.ext ((chain C k b).trans
      ((congrArg _ hb).trans (fixed G _ _ _ (x.val - y.val).property)))⟩

lemma bdCancel (i : ℕ) (z : (C.obj i).carrier) (h : m • z ∈ bd (U C) i) : z ∈ bd (U C) i := by
  cases i with
  | zero => exact cancel G _ (h.trans (smul_zero m).symm)
  | succ k =>
    obtain ⟨b,hb⟩ := h
    refine ⟨(C.obj k).divPos m G.pos b, cancel G _ ?_⟩
    rw [← hb]
    exact (map_nsmul (AddMonoidHom.mk' _ (C.d_add k)) m _).symm.trans (congrArg _ (mulDiv G ..))

lemma incl (i : ℕ) : IsBijective (inclCohom C.toGAbCochain i) := by
  refine ⟨fun a b => Quot.induction_on₂ a b fun x y h =>
    liftRel C x y (exactRel (congrArg Subtype.val h)), ?_⟩
  rintro ⟨⟨x⟩,h⟩
  let V := C.obj i
  let a := C.action i
  let u : V.carrier := x.val
  let y : Cocycle (I C) i := ⟨⟨_, inv G V a u⟩, Subtype.ext ((chain C i u).trans
    ((congrArg _ x.property).trans (fixed G _ _ _ ((I C).obj (i+1)).zero.property)))⟩
  refine ⟨cohomMk (I C) i y,
    Subtype.ext (Quot.sound ((mem (U C) i _).mp (bdCancel C i _ ?_)))⟩
  have : ∑ g, (a.act g u - u) ∈ bd (U C) i :=
    sum_mem fun g _ => (mem _ _ _).mpr (exactRel (h g))
  change m • (reynolds G V a u - u) ∈ _
  simpa [smul_sub, re, mulAvg] using this

variable {X E : GQCochain G} {r : ℕ} (T : ThomData G r X E)

def tc (i : ℕ) (x : Cocycle (I X) i) : Cocycle (I E) (r+i) :=
  ⟨⟨T.thom i x.val.val, fun g => (T.thom_equiv i g _).symm.trans (congrArg _ (x.val.property g))⟩,
    Subtype.ext ((T.thom_d i _).symm.trans ((congrArg _ (congrArg Subtype.val x.property)).trans
      (map_zero (AddMonoidHom.mk' _ (T.thom_add (i+1))))))⟩

lemma tcRel (i : ℕ) (x y : Cocycle (I X) i) (h : CohomRel (I X) i x y) :
    cohomMk (I E) (r+i) (tc T i x) = cohomMk (I E) (r+i) (tc T i y) := by
  cases i with
  | zero => rw [show x = y from Subtype.ext (sub_eq_zero.mp h)]
  | succ k =>
    obtain ⟨b,hb⟩ := h
    exact liftRel E _ _ ⟨T.thom k b.val, (T.thom_d k _).symm.trans
      ((congrArg (T.thom (k+1)) (congrArg Subtype.val hb)).trans
        (map_sub (AddMonoidHom.mk' _ (T.thom_add (k+1))) _ _))⟩

lemma thomBij (i : ℕ) : IsBijective (pushInvCohom T i) :=
  ⟨Function.LeftInverse.injective
      (g := Quot.lift (fun x => cohomMk (I E) (r+i) (tc T i x)) (tcRel T i))
      (Quot.ind fun x => liftRel E _ x (T.thom_push_cohom i (forget E x))),
    Quot.ind fun y => ⟨cohomMk _ _ (tc T i y),
      liftRel X _ y (T.push_thom_cohom i (forget X y))⟩⟩

def ratV : QVec :=
  ⟨⟨ℚ, 0, (· + ·), (- ·), add_assoc, zero_add, add_comm, neg_add_cancel⟩, fun n _ x => x / n,
    fun n hn x => by simp [ns, hn.ne', mul_div_cancel₀], fun n hn x => by simp [ns, hn.ne']⟩

def pt (V : QVec) (x : V.carrier) : Cocycle (I (pointComplex V)) 0 :=
  ⟨⟨x, fun _ => rfl⟩, Subtype.ext rfl⟩

lemma lineZero (V : QVec) (x : Cocycle (I (unorientedLineComplex V)) 1) :
    x.val.val = V.zero := by
  have hn : -(x.val.val : V.carrier) = x.val.val := x.val.property (1 : Fin 2)
  exact cancel z2Group V ((two_nsmul _).trans ((add_eq_zero_iff_neg_eq.mpr hn).trans
    (smul_zero _).symm))

lemma lineEq (V : QVec) (a b : Cohom (I (unorientedLineComplex V)) 1) : a = b :=
  Quot.induction_on₂ a b fun x y => congrArg (cohomMk _ _)
    (Subtype.ext (Subtype.ext ((lineZero V x).trans (lineZero V y).symm)))

def ic (n : ℤ) : Cocycle (invCochain intSwapComplex) 1 :=
  ⟨⟨n, fun _ => rfl⟩, Subtype.ext rfl⟩

lemma intEq (a b : CohomInv intSwapComplex 1) : a = b :=
  Subtype.ext (Quot.induction_on₂ a.1 b.1 fun u v =>
    Quot.sound ⟨((u.val : ℤ) + -(v.val : ℤ), (0 : ℤ)), add_zero _⟩)

lemma bad : ¬ IsInjective (inclCohom intSwapComplex 1) := fun hi => by
  obtain ⟨b,hb⟩ := exactRel (hi (cohomMk _ _ (ic 1)) (cohomMk _ _ (ic 0)) (intEq _ _))
  have he : b.val.2 = b.val.1 := congrArg Prod.fst (b.property (1 : Fin 2))
  have hs : b.val.1 + b.val.2 = (1 : ℤ) + -0 := congrArg Subtype.val hb
  omega

end OMA.Aux_mo_347375

open OMA.S_mo_347375 OMA.Aux_mo_347375 in
theorem OMA.solution : type_of% @OMA.S_mo_347375.main := by
  refine ⟨fun G C => ⟨fun i => inv G _ _, fun i => fixed G _ _,
      fun i x => fixed G _ _ _ (inv G _ _ x), chain C, incl C⟩,
    fun G V => ⟨fun f g h => funext (Quot.ind fun x => congrFun (congrArg Subtype.val h) x),
      fun s => ⟨Quot.lift s.val fun _ _ h => h.elim s.property, Subtype.ext rfl⟩⟩,
    fun {H G} F V => ⟨fun f g h => Subtype.ext (funext fun x => ?_), fun s =>
      ⟨⟨fun x => s.val (F.essSurj x).1, fun a => s.property (F.full (G.comp (F.essSurj _).2
          (G.comp a (G.inv (F.essSurj _).2))))⟩,
        Subtype.ext (funext fun y => s.property (F.full (F.essSurj (F.onObj y)).2))⟩⟩,
    fun _ _ _ _ T => thomBij T, ⟨ratV, (1 : ℚ), one_ne_zero (α := ℚ)⟩, ?_, bad,
    fun ⟨_,hi,_⟩ => bad fun x y _ => hi x y (intEq _ _)⟩
  · obtain ⟨y,a⟩ := F.essSurj x
    exact (f.property a).symm.trans ((congrFun (congrArg Subtype.val h) y).trans (g.property a))
  · rintro V ⟨x,hx⟩ ⟨f,_,sur⟩
    obtain ⟨a,ha⟩ := sur (cohomMk _ _ (pt V x))
    obtain ⟨b,hb⟩ := sur (cohomMk _ _ (pt V V.zero))
    exact hx (sub_eq_zero.mp (congrArg Subtype.val
      (exactRel (ha.symm.trans ((congrArg f (lineEq V a b)).trans hb)))))
