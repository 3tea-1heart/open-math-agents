import OMAStatements.S_mo_219204
import Mathlib

-- Problem: mo-219204
-- Upstream: https://mathoverflow.net/questions/219204
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.S_mo_219204.Sol

instance grp {S : CommRing} (X : Mod S) : AddCommGroup X.carrier :=
  { @AddGroup.ofLeftAxioms _ ⟨X.add⟩ ⟨X.neg⟩ ⟨X.zero⟩ X.add_assoc X.zero_add X.add_left_neg with
    add_comm := X.add_comm }

instance {S : CommRing} (A B : Mod S) : AddCommGroup (tensorProdMod A B).carrier := grp _

instance {S : CommRing} (K : CochainComplex S) (q) : AddCommGroup (cocycleMod K q).carrier := grp _

instance {S : CommRing} (K : CochainComplex S) (q) : AddCommGroup (cohomologyMod K q).carrier := grp _

def hom {S : CommRing} {A B : Mod S} (f : ModHom A B) : A.carrier →+ B.carrier :=
  .mk' f.toFun f.map_add

theorem tind {S : CommRing} {A B : Mod S} (P : (tensorProdMod A B).carrier → Prop)
    (hp : ∀ a b, P (pureTensor a b)) (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hn : ∀ x, P x → P (-x)) : ∀ x, P x :=
  Quot.ind (PreTensor.rec hp hz (fun _ _ => ha _ _) (fun _ => hn _))

theorem text {S : CommRing} {A B C : Mod S} (f g : (tensorProdMod A B).carrier →+ C.carrier)
    (h : ∀ a b, f (pureTensor a b) = g (pureTensor a b)) : ∀ x, f x = g x :=
  tind _ h (by simp) (fun _ _ hx hy => by simp [hx, hy]) (fun _ hx => by simp [hx])

theorem pzl {S : CommRing} (A B : Mod S) (b : B.carrier) : pureTensor (M := A) 0 b = 0 :=
  map_zero (AddMonoidHom.mk' (pureTensor (M := A) · b)
    fun _ _ => Quot.sound (TensorRel.pure_add_left _ _ _))

theorem tcomp {S : CommRing} {A B C M : Mod S} (f : ModHom A B) (g : ModHom B C)
    (h : ModHom A C) (hyp : ∀ a, g.toFun (f.toFun a) = h.toFun a)
    (u : (tensorProdMod A M).carrier) :
    (tensorMap g (idHom M)).toFun ((tensorMap f (idHom M)).toFun u) =
      (tensorMap h (idHom M)).toFun u :=
  text (hom (compHom (tensorMap g (idHom M)) (tensorMap f (idHom M))))
    (hom (tensorMap h (idHom M))) (fun a m => congrArg (pureTensor · m) (hyp a)) u

theorem tid {S : CommRing} {A M : Mod S} (u : (tensorProdMod A M).carrier) :
    (tensorMap (idHom A) (idHom M)).toFun u = u :=
  text (hom (tensorMap (idHom A) (idHom M))) (hom (idHom _)) (fun _ _ => rfl) u

theorem tzero {S : CommRing} (A B M : Mod S) (u : (tensorProdMod A M).carrier) :
    (tensorMap (zeroHom A B) (idHom M)).toFun u = 0 :=
  text (hom (tensorMap (zeroHom A B) (idHom M))) (hom (zeroHom _ _)) (fun _ m => pzl B M m) u

theorem inj_of_retract {S : CommRing} {A B : Mod S} (M : Mod S) (f : ModHom A B)
    (g : ModHom B A) (h : ∀ a, g.toFun (f.toFun a) = a) :
    ∀ u v, (tensorMap f (idHom M)).toFun u = (tensorMap f (idHom M)).toFun v → u = v :=
  fun _ _ e => Function.LeftInverse.injective (g := (tensorMap g (idHom M)).toFun)
    (fun t => (tcomp f g (idHom A) h t).trans (tid t)) e

theorem cohom_exact {S : CommRing} (C : CochainComplex S) (q : Nat)
    (a b : (cocycleMod C q).carrier)
    (h : Quot.mk (CohomRel C q) a = Quot.mk (CohomRel C q) b) : CohomRel C q a b :=
  QuotientAddGroup.eq_iff_sub_mem.1 (congrArg (Quot.lift
    (QuotientAddGroup.mk (s := (hom (prevMap C q)).range.comap (hom (cocycleIncl C q))))
    fun _ _ => QuotientAddGroup.eq_iff_sub_mem.2) h)

def piHom {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (cocycleMod K q) (cohomologyMod K q) :=
  ⟨Quot.mk _, fun _ _ => rfl, fun _ _ => rfl⟩

def dCoc {S : CommRing} (K : CochainComplex S) (n : Nat) :
    ModHom (K.obj n) (cocycleMod K (n + 1)) :=
  ⟨fun a => ⟨(K.d n).toFun a, K.d_comp_d n a⟩, fun a b => Subtype.ext ((K.d n).map_add a b),
    fun r a => Subtype.ext ((K.d n).map_smul r a)⟩

def jHom {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat) :
    ModHom (tensorProdMod (cocycleMod K q) M) (cocycleMod (baseChangeComplex K M) q) :=
  ⟨fun u => ⟨(tensorMap (cocycleIncl K q) (idHom M)).toFun u,
      (tcomp (cocycleIncl K q) (K.d q) (zeroHom _ _) (·.property) u).trans (tzero _ _ M u)⟩,
    fun a b => Subtype.ext ((tensorMap (cocycleIncl K q) (idHom M)).map_add a b),
    fun r a => Subtype.ext ((tensorMap (cocycleIncl K q) (idHom M)).map_smul r a)⟩

theorem key {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (u : (tensorProdMod (cocycleMod K q) M).carrier) :
    (baseChangeMap K M q).toFun ((tensorMap (piHom K q) (idHom M)).toFun u) =
      Quot.mk (CohomRel (baseChangeComplex K M) q) ((jHom K M q).toFun u) :=
  text (hom (compHom (baseChangeMap K M q) (tensorMap (piHom K q) (idHom M))))
    (hom (compHom (piHom (baseChangeComplex K M) q) (jHom K M q))) (fun _ _ => rfl) u

theorem surjT {S : CommRing} {A B : Mod S} (M : Mod S) (f : ModHom A B)
    (hf : ∀ b, ∃ a, f.toFun a = b) : ∀ x, ∃ u, (tensorMap f (idHom M)).toFun u = x :=
  tind (· ∈ (hom (tensorMap f (idHom M))).range)
    (fun b m => let ⟨a, ha⟩ := hf b; ⟨pureTensor a m, congrArg (pureTensor · m) ha⟩)
    (zero_mem _) (fun _ _ => add_mem) (fun _ => neg_mem)

theorem inj3 {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hinj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v) :
    ∀ x y, (baseChangeMap K M q).toFun x = (baseChangeMap K M q).toFun y → x = y := by
  intro x y hxy
  obtain ⟨x', rfl⟩ := surjT M (piHom K q) Quot.exists_rep x
  obtain ⟨y', rfl⟩ := surjT M (piHom K q) Quot.exists_rep y
  obtain ⟨u, hu⟩ := cohom_exact _ _ _ _ ((key K M q x').symm.trans (hxy.trans (key K M q y')))
  cases q with
  | zero => rw [hinj x' y' (add_neg_eq_zero.1 hu.symm)]
  | succ n =>
    have h := hinj ((tensorProdMod _ _).add ((tensorMap (dCoc K n) (idHom M)).toFun u) y') x'
      ((ModHom.map_add _ _ _).trans (eq_sub_iff_add_eq.1
        ((tcomp (dCoc K n) (cocycleIncl K (n + 1)) (K.d n) (fun _ => rfl) u).trans hu)))
    let := grp (tensorProdMod (cohomologyMod K (n + 1)) M)
    rw [← h]
    exact (ModHom.map_add _ _ _).trans (add_eq_right.2
      ((tcomp (dCoc K n) (piHom K (n + 1)) (zeroHom _ _)
        (fun a => Quot.sound ⟨a, (sub_zero _).symm⟩) u).trans (tzero _ _ M u)))

theorem surj3 {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hlift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val) :
    ∀ y, ∃ x, (baseChangeMap K M q).toFun x = y :=
  Quot.ind fun w =>
    let ⟨u, hu⟩ := hlift w
    ⟨(tensorMap (piHom K q) (idHom M)).toFun u,
      (key K M q u).trans (congrArg (Quot.mk _) (Subtype.ext hu))⟩

theorem top3 {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (h0 : ∀ y : (K.obj (q + 1)).carrier, y = (K.obj (q + 1)).zero) :
    IsBijective (baseChangeMap K M q) :=
  let R : ModHom (K.obj q) (cocycleMod K q) := ⟨fun a => ⟨a, h0 _⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  ⟨inj3 K M q (inj_of_retract M (cocycleIncl K q) R (fun _ => rfl)),
    surj3 K M q fun w => ⟨(tensorMap R (idHom M)).toFun w.val,
      (tcomp R (cocycleIncl K q) (idHom (K.obj q)) (fun _ => rfl) w.val).trans (tid w.val)⟩⟩

theorem split2 {S : CommRing} (K : CochainComplex S) (q : Nat)
    (hs : Nonempty (SplitSES (cocycleIncl K q) (dToCoboundary K q)))
    (hr : Nonempty (Retraction (coboundaryIncl K (q + 1)))) (M : Mod S) :
    IsBijective (baseChangeMap K M q) := by
  obtain ⟨ss⟩ := hs
  obtain ⟨rt⟩ := hr
  refine ⟨inj3 K M q (inj_of_retract M (cocycleIncl K q) ss.retract ss.retract_incl),
    surj3 K M q (fun w => ⟨(tensorMap ss.retract (idHom M)).toFun w.val, ?_⟩)⟩
  have h := text (hom (idHom _)) (hom (compHom (tensorMap (cocycleIncl K q) (idHom M))
      (tensorMap ss.retract (idHom M))) +
    hom (compHom (tensorMap (compHom ss.sectionMap rt.retract) (idHom M))
      (tensorMap (K.d q) (idHom M))))
    (fun a m => (congrArg (pureTensor · m) ((congrArg (fun t =>
        (cocycleIncl K q).toFun (ss.retract.toFun a) + ss.sectionMap.toFun t)
        (rt.retract_incl ((dToCoboundary K q).toFun a))).trans (ss.decomp a)).symm).trans
      (Quot.sound (TensorRel.pure_add_left _ _ _))) w.val
  exact (h.trans ((AddMonoidHom.add_apply _ _ _).trans (add_eq_left.2
    ((congrArg (hom (tensorMap (compHom ss.sectionMap rt.retract) (idHom M))) w.property).trans
      (map_zero _))))).symm

theorem flat1 {S : CommRing} (K : CochainComplex S) (M : Mod S) (hf : IsFlat M) (q : Nat) :
    IsBijective (baseChangeMap K M q) := by
  refine ⟨inj3 K M q fun u v huv => ?_, surj3 K M q fun w => (hf _ _
    (⟨(·.property), fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩ :
      IsExactAt (cocycleIncl K q) (K.d q))).2 w.val w.property⟩
  let := grp (tensorProdMod (cocycleMod K q) M)
  obtain ⟨a, ha⟩ := (hf _ _ (⟨fun _ => rfl, fun b hb => ⟨(), Subtype.ext hb.symm⟩⟩ :
    IsExactAt (zeroHom (zeroMod S) (cocycleMod K q)) (cocycleIncl K q))).2 (u - v)
    ((map_sub (hom (tensorMap (cocycleIncl K q) (idHom M))) u v).trans (sub_eq_zero.2 huv))
  exact sub_eq_zero.1 (ha.symm.trans (tzero _ _ M a))

theorem notsurj :
    ¬ (∀ y, ∃ x, (baseChangeMap mulTwoComplex zMod2Mod 0).toFun x = y) := by
  intro hs
  obtain ⟨x, hx⟩ := hs (Quot.mk _ ⟨pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) true,
    (Quot.sound (TensorRel.pure_smul (M := intMod) (N := zMod2Mod) (2 : Int) (1 : Int) true)).trans
      (map_zero (AddMonoidHom.mk' (pureTensor (M := intMod) (N := zMod2Mod) (1 : Int))
        fun _ _ => Quot.sound (TensorRel.pure_add_right _ _ _)))⟩)
  obtain ⟨u, hu⟩ := cohom_exact _ _ _ _ ((text (hom (baseChangeMap mulTwoComplex zMod2Mod 0))
    (hom (zeroHom _ _)) (fun c m => by
      induction c using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (Subtype.ext ((congrArg (pureTensor (M := intMod) · m)
        ((Int.mul_eq_zero.1 z.property).resolve_left (by decide))).trans (pzl _ _ m)))) x).symm.trans hx)
  exact Bool.false_ne_true (congrArg (tensorLift (M := intMod) (N := zMod2Mod) zMod2Mod.smul
    zMod2Mod.add_smul zMod2Mod.smul_add zMod2Mod.mul_smul fun r m n =>
    (zMod2Mod.mul_smul m r n).symm.trans ((congrArg (zMod2Mod.smul · n) (Int.mul_comm m r)).trans
      (zMod2Mod.mul_smul r m n))).toFun hu)

end OMA.S_mo_219204.Sol

theorem OMA.solution : type_of% @OMA.S_mo_219204.main := by
  open OMA.S_mo_219204 Sol in
  exact ⟨fun K _ _ φ q => text (hom (compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K _ q)))
      (hom (compHom (baseChangeMap K _ q) (tensorMap (idHom _) φ)))
      (fun c _ => by induction c using Quot.ind; rfl), flat1, split2,
    fun K M q => ⟨inj3 K M q, surj3 K M q, top3 K M q⟩, top3 _ _ 1 fun _ => rfl, notsurj⟩
