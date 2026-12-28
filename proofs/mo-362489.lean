import OMAStatements.S_mo_362489
import Mathlib

-- Problem: mo-362489
-- Upstream: https://mathoverflow.net/questions/362489
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_362489
open OMA.S_mo_362489

instance (A : AbGroup) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add fun a => (A.add_comm _ _).trans (A.add_neg a) with
    add_comm := A.add_comm }

variable {A B I : AbGroup} {C D : ChainComplex} {n : ℕ}

def lin (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def pack (G : Type) [AddCommGroup G] : AbGroup :=
  ⟨G, 0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, add_neg_cancel⟩

lemma detect (hi : IsInjectiveCogenerator I) (S : AddSubgroup A.Carrier) (x : A.Carrier)
    (h : ∀ g : A.Carrier →+ I.Carrier, (∀ a ∈ S, g a = 0) → g x = 0) : x ∈ S :=
  (QuotientAddGroup.eq_zero_iff x).1 <| hi.2 (pack (_ ⧸ S)) (QuotientAddGroup.mk x) fun φ =>
    h ((lin φ).comp (QuotientAddGroup.mk' S)) fun a ha =>
      (congrArg (lin φ) ((QuotientAddGroup.eq_zero_iff a).2 ha)).trans (map_zero _)

lemma hext {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma cext {f g : ChainMap C D} (h : ∀ k x, (f.f k).toFun x = (g.f k).toFun x) : f = g := by
  cases f; cases g; congr; exact funext fun k => hext (h k)

def E : Cohomology C A n ≃ ChainHtpyClasses C (emComplex A n) where
  toFun := Quot.lift (fun p => Quot.mk _
    { f := fun k => ⟨fun x e => p.val.toFun (e ▸ x), fun x y => funext fun e => by
        subst e; exact p.val.map_add x y⟩
      comm := fun k x => funext fun e => by subst e; exact (p.property x).symm }) fun p q h => by
    cases n with
    | zero => cases h; rfl
    | succ k =>
      obtain ⟨b,hb⟩ := h
      refine Quot.sound ⟨⟨fun j => ⟨fun x e => b.toFun (Nat.succ.inj e ▸ x), fun x y => funext fun e => ?_⟩,
        fun x => funext fun e => ?_, fun j x => funext fun e => ?_⟩⟩
      · cases Nat.succ.inj e
        exact b.map_add x y
      · cases e
      · cases Nat.succ.inj e
        exact (A.zero_add _).trans (hb x)
  invFun := Quot.lift (fun f => Quot.mk _
    ⟨⟨fun x => (f.f n).toFun x rfl, fun x y => congrFun ((f.f n).map_add x y) rfl⟩,
      fun x => congrFun (f.comm n x).symm rfl⟩) fun f g ⟨s⟩ => Quot.sound <| by
    cases n with
    | zero => exact Subtype.ext (hext fun x => sub_eq_zero.1 (congrFun (s.htpy_zero x) rfl).symm)
    | succ k => exact ⟨⟨fun x => (s.s k).toFun x rfl, fun x y => congrFun ((s.s k).map_add x y) rfl⟩,
        fun x => (A.zero_add _).symm.trans (congrFun (s.htpy_succ k x) rfl)⟩
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv x := Quot.inductionOn x fun _ =>
    congrArg (Quot.mk _) (cext fun k x => funext fun e => by subst e; rfl)

lemma natural (f : ChainMap C D) (x : Cohomology D A n) :
    E (cohomologyMap f A n x) = precompHtpy f (E x) :=
  Quot.inductionOn x fun _ => congrArg (Quot.mk _) (cext fun k y => funext fun e => by subst e; rfl)

def cycles (C : ChainComplex) : (k : ℕ) → AddSubgroup (C.obj k).Carrier
  | 0 => ⊤
  | k+1 => (lin (C.d k)).ker

def cls (x : Cycle C n) : Homology C n := Quot.mk _ x

lemma same (x y : Cycle C n) : cls x = cls y ↔ x.val - y.val ∈ (lin (C.d n)).range :=
  ⟨fun h => QuotientAddGroup.eq_iff_sub_mem.1 <| congrArg
    (Quot.lift (fun a : Cycle C n => (a.val : _ ⧸ (lin (C.d n)).range))
      fun _ _ h => QuotientAddGroup.eq_iff_sub_mem.2 h) h, fun h => Quot.sound h⟩

def ev (a : Homology C n) (u : Cohomology C I n) : I.Carrier :=
  Quot.liftOn₂ a u (fun a p => p.val.toFun a.val) (fun a p q h => by
    cases n with
    | zero => cases h; rfl
    | succ k =>
      obtain ⟨b,hb⟩ := h
      exact sub_eq_zero.1 <| (hb a.val).symm.trans <| (congrArg (lin b) a.property).trans (map_zero _))
    fun a b p ⟨t,ht⟩ => sub_eq_zero.1 <| (map_sub (lin p.val) _ _).symm.trans <|
      (congrArg _ ht.symm).trans (p.property t)

end OMA.Aux_mo_362489

open OMA.S_mo_362489 OMA.Aux_mo_362489 in
theorem OMA.solution : type_of% @OMA.S_mo_362489.main := by
  refine ⟨fun C D f A n => ⟨E, E.symm, E, E.symm, E.left_inv, E.right_inv, E.left_inv, E.right_inv,
    natural f⟩, fun I hi C D f h n => ?_, fun C D f => ?_, fun A B ι h => ?_, ?_⟩
  · have H : Function.Bijective (cohomologyMap f I n) := (E.comp_bijective _).1 <| by
      rw [show E ∘ cohomologyMap f I n = precompHtpy f ∘ E from funext (natural f)]
      exact (E.bijective_comp _).2 (h n)
    constructor
    · intro a b
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      intro e
      refine (same x y).2 (detect hi _ _ fun g hg => ?_)
      obtain ⟨u,hu⟩ := H.2 (Quot.mk _ ⟨⟨g,map_add g⟩, fun t => hg _ ⟨t,rfl⟩⟩)
      induction u using Quot.ind with | _ q =>
      rw [map_sub, sub_eq_zero]
      exact (congrArg (ev (cls x)) hu).symm.trans <| (congrArg (ev · (Quot.mk _ q)) e).trans <|
        congrArg (ev (cls y)) hu
    · intro a
      induction a using Quot.ind with | _ y =>
      have m : y.val ∈ (lin (D.d n)).range ⊔ (cycles C n).map (lin (f.f n)) := by
        refine detect hi _ _ fun g hg => ?_
        have eq : Quot.mk (Cohomologous D I n) ⟨⟨g,map_add g⟩, fun t => hg _ (AddSubgroup.mem_sup_left ⟨t,rfl⟩)⟩
            = Quot.mk _ ⟨⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩, fun _ => rfl⟩ := H.1 <| Quot.sound <| by
          cases n with
          | zero => exact Subtype.ext (hext fun x => hg _ (AddSubgroup.mem_sup_right ⟨x,trivial,rfl⟩))
          | succ k =>
            obtain ⟨b,hb⟩ := hi.1 (pack (_ ⧸ (lin (C.d k)).ker)) (C.obj k)
              ⟨_, map_add (QuotientAddGroup.kerLift (lin (C.d k)))⟩ (QuotientAddGroup.kerLift_injective _)
              ⟨_, map_add (QuotientAddGroup.lift (lin (C.d k)).ker (g.comp (lin (f.f (k+1))))
                fun x hx => hg _ (AddSubgroup.mem_sup_right ⟨x,hx,rfl⟩))⟩
            exact ⟨b, fun x => (hb (QuotientAddGroup.mk x)).trans (sub_zero _).symm⟩
        exact congrArg (ev (cls y)) eq
      obtain ⟨_,⟨b,rfl⟩,_,⟨x,hx,rfl⟩,he⟩ := AddSubgroup.mem_sup.1 m
      have hz : IsCycle C n x := by cases n; exacts [trivial, hx]
      exact ⟨cls ⟨x,hz⟩, ((same y _).2 ⟨b, eq_sub_of_add_eq he⟩).symm⟩
  · have leftD : chainComp (cylInD f) (cylProjD f) = chainId D := cext fun k x => by
      cases k <;> exact (congrArg (· + x) (map_zero (lin _))).trans (zero_add x)
    have deform : ChainHtpyRel (chainComp (cylProjD f) (cylInD f)) (chainId (mapCyl f)) := by
      refine ⟨⟨fun k => by
        cases k <;> exact ⟨fun p => (0,p.1,0), fun _ _ => Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm)⟩,
        fun x => Prod.ext ?_ ?_, fun k x => ?_⟩⟩
      · exact congrArg (· + _) (map_zero (lin _))
      · exact (congrArg (· + _) (map_zero (lin _))).trans <| (zero_add _).trans (add_neg_cancel_right _ _).symm
      · cases k <;> exact Prod.ext ((add_zero _).trans (congrArg (· + _) (map_zero (lin _))))
          (Prod.ext ((neg_add_cancel_left _ _).trans (zero_add _).symm) ((add_zero _).trans <|
            (congrArg (· + _) (map_zero (lin _))).trans <| (zero_add _).trans (add_neg_cancel_right _ _).symm))
    refine ⟨cext fun k x => by cases k <;> exact add_zero _, leftD, deform, fun k => ?_⟩
    refine Function.bijective_iff_has_inverse.2 ⟨homologyMap (cylInD f) k, fun x => ?_,
      fun y => Quot.inductionOn y fun z => congrArg (fun g => homologyMap g k (cls z)) leftD⟩
    induction x using Quot.ind with | _ z =>
    obtain ⟨s⟩ := deform
    refine Quot.sound ⟨(s.s k).toFun z.val, ?_⟩
    cases k with
    | zero => exact s.htpy_zero _
    | succ j =>
      have e := s.htpy_succ j z.val
      rw [show ((mapCyl f).d j).toFun z.val = 0 from z.property] at e
      exact ((congrArg _ (map_zero (lin (s.s j)))).trans (add_zero _)).symm.trans e
  · have bd : ∀ j (b : (B.obj (j+1)).Carrier) a c, b - lin (ι.f (j+1)) a = lin (B.d (j+1)) c →
        lin (B.d j) b = lin (ι.f j) (lin (A.d j) a) := fun j b a c hc => by
      have t := congrArg (lin (B.d j)) hc
      rw [map_sub, show lin (B.d j) (lin (B.d (j+1)) c) = 0 from B.d_sq j c, sub_eq_zero] at t
      exact t.trans (ι.comm j a)
    refine fun k => ⟨?_, ?_⟩
    · intro a b
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      intro e
      obtain ⟨t,ht⟩ := (same _ _).1 e
      have ht := ht.trans (map_sub (lin (ι.f k)) _ _).symm
      obtain ⟨a,c,hc⟩ := h.2 (k+1) t ⟨_, ht.symm⟩
      exact (same x y).2 ⟨a, h.1 k _ _ ((bd k t a c hc).symm.trans ht)⟩
    · intro a
      induction a using Quot.ind with | _ y =>
      obtain ⟨x,c,hc⟩ := h.2 k y.val (by
        cases k
        exacts [trivial, ⟨0, (map_zero (lin _)).trans y.property.symm⟩])
      have hx : IsCycle A k x := by
        cases k with
        | zero => trivial
        | succ j => exact h.1 j _ _ ((bd j y.val x c hc).symm.trans (y.property.trans (map_zero (lin _)).symm))
      refine ⟨cls ⟨x,hx⟩, ((same y _).2 ?_).symm⟩
      exact ⟨c,hc.symm⟩
  · refine ⟨cls ⟨fun _ => false,rfl⟩, cls ⟨fun _ => true,rfl⟩, fun h => ?_⟩
    obtain ⟨b,hb⟩ := (same _ _).1 h
    exact Bool.false_ne_true (congrFun hb rfl)
