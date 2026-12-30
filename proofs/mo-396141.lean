import OMAStatements.S_mo_396141
import Mathlib
namespace OMA.S_mo_396141
variable {G : GrpData}

instance (M : GMod G) : AddCommGroup M.Carrier :=
  letI : Add M.Carrier := ⟨M.add⟩
  letI : Zero M.Carrier := ⟨M.zero⟩
  letI : Neg M.Carrier := ⟨M.neg⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with add_comm := M.add_comm }

theorem ex {α β γ : Type} [AddCommGroup β] [AddGroup γ] {R : α → α → Prop} (D : γ →+ β) (f : α → β)
    (hR : ∀ a b, R a b → f a - f b ∈ D.range) {a b} (h : Quot.mk R a = Quot.mk R b) :
    f a - f b ∈ D.range :=
  QuotientAddGroup.eq_iff_sub_mem.1 <| congrArg (Quot.lift (fun z => (f z : β ⧸ D.range))
    fun _ _ e => QuotientAddGroup.eq_iff_sub_mem.2 <| hR _ _ e) h

section
variable (M : GMod G)

def actH (g : G.Carrier) : M.Carrier →+ M.Carrier := .mk' (M.act g) (M.act_add g)

def D0 : M.Carrier →+ G.Carrier → M.Carrier := AddMonoidHom.pi fun g => actH M g - .id _

def D1 : (G.Carrier → M.Carrier) →+ G.Carrier → G.Carrier → M.Carrier :=
  let e := Pi.evalAddMonoidHom fun _ : G.Carrier => M.Carrier
  AddMonoidHom.pi fun g => AddMonoidHom.pi fun h => (actH M g).comp (e h) - e (G.mul g h) + e g

theorem ex2 {a b : Z2 G M} (h : Quot.mk (Z2Rel G M) a = Quot.mk _ b) : a.fn - b.fn ∈ (D1 M).range :=
  ex (D1 M) Z2.fn (fun _ _ ⟨f, e⟩ => ⟨f, funext₂ fun g h => (e g h).symm⟩) h
end

section
variable {A B : GMod G} (d : GModHom A B)

def dH : A.Carrier →+ B.Carrier := .mk' d.toFun d.map_add

theorem delta1_map (b : G.Carrier → B.Carrier) (a : G.Carrier → A.Carrier) (g h : G.Carrier) :
    delta1 B (b + fun x => d.toFun (a x)) g h = delta1 B b g h + d.toFun (delta1 A a g h) := by
  refine (congrFun₂ (map_add (D1 B) _ _) g h).trans (congrArg (delta1 B b g h + ·) ?_)
  show _ = dH d (A.act g (a h) - a (G.mul g h) + a g)
  rw [map_add, map_sub]
  exact congrArg (· - _ + _) (d.map_act _ _).symm

theorem hyper_ker (x : HyperH1 d) :
    hyperProj d x = H2.zero G A ↔ ∃ b : H1 G B, hyperInl d b = x := by
  constructor
  · obtain ⟨z⟩ := x
    intro h
    obtain ⟨a, ha⟩ := ex2 A h
    have ha' : ∀ g h, delta1 A a g h = z.α.fn g h := fun g h => (congrFun₂ ha g h).trans (sub_zero _)
    refine ⟨Quot.mk _ ⟨z.β + fun x => d.toFun (a x), fun g h => ?_⟩,
      Eq.symm (Quot.sound ⟨a, 0, fun g h => (sub_zero _).trans (ha' g h).symm, fun g => ?_⟩)⟩
    · rw [delta1_map, ha']; exact z.compat g h
    · show z.β g - (z.β g + d.toFun (a g)) = D0 B 0 g - d.toFun (a g)
      rw [map_zero, sub_add_cancel_left, Pi.zero_apply, zero_sub]
  · rintro ⟨⟨_⟩, rfl⟩
    rfl

theorem hyper_im (c : H2 G A) :
    H2.map d c = H2.zero G B ↔ ∃ x : HyperH1 d, hyperProj d x = c := by
  constructor
  · obtain ⟨α⟩ := c
    intro h
    obtain ⟨f, hf⟩ := ex2 B h.symm
    exact ⟨Quot.mk _ ⟨α, f, fun g h => (congrArg (· + d.toFun (α.fn g h)) (congrFun₂ hf g h)).trans
      (sub_add_cancel 0 (d.toFun (α.fn g h)))⟩, rfl⟩
  · rintro ⟨⟨z⟩, rfl⟩
    exact Eq.symm (Quot.sound ⟨z.β, fun g h =>
      (zero_sub _).trans (eq_neg_of_add_eq_zero_left (z.compat g h)).symm⟩)

theorem hyper_inj (hB : ∀ z : Z1 G B, IsB1 G B z) : ∀ x₁ x₂ : HyperH1 d,
    hyperProj d x₁ = hyperProj d x₂ → x₁ = x₂ := by
  rintro ⟨z1⟩ ⟨z2⟩ h
  obtain ⟨a, ha⟩ := ex2 A h
  obtain ⟨m, hm⟩ := hB ⟨z1.β - z2.β + fun x => d.toFun (a x), fun g h => by
    rw [delta1_map, show delta1 A a g h = z1.α.fn g h - z2.α.fn g h from congrFun₂ ha g h,
      show delta1 B (z1.β - z2.β) g h = delta1 B z1.β g h - delta1 B z2.β g h from
        congrFun₂ (map_sub (D1 B) _ _) g h]
    show _ + dH d (_ - _) = 0
    rw [map_sub]
    exact (sub_add_sub_comm _ _ _ _).trans (sub_eq_zero.2 ((z1.compat g h).trans (z2.compat g h).symm))⟩
  exact Quot.sound ⟨a, m, fun g h => (congrFun₂ ha g h).symm, fun g => eq_sub_of_add_eq (hm g)⟩
end

section
variable (H : Subgrp G) (N : GMod H.toGrp)

theorem coind_key (F : Z1 G (coindMod H N)) (g y : G.Carrier) :
    (F.fn (G.mul y g)).1 G.one = (F.fn g).1 y + (F.fn y).1 G.one := by
  have k1 : (F.fn g).1 (G.mul G.one y) - (F.fn (G.mul y g)).1 G.one + (F.fn y).1 G.one = 0 :=
    congrArg (·.1 G.one) (F.cocycle y g)
  rw [G.one_mul] at k1
  exact (sub_eq_zero.1 ((sub_add_eq_add_sub _ _ _).symm.trans k1)).symm

theorem coind_h (F : Z1 G (coindMod H N)) (x : G.Carrier) (h : H.toGrp.Carrier) :
    (F.fn x).1 (Subgrp.val h) = actH N h ((F.fn x).1 G.one) :=
  (congrArg (F.fn x).1 (G.mul_one _)).symm.trans ((F.fn x).2 h G.one)

theorem shapiro_inj (x₁ x₂ : H1 G (coindMod H N))
    (h : shapiroH1 H N x₁ = shapiroH1 H N x₂) : x₁ = x₂ := by
  obtain ⟨F1⟩ := x₁
  obtain ⟨F2⟩ := x₂
  obtain ⟨m, hm⟩ := ex (R := Z1Rel _ N) (D0 N) Z1.fn (fun _ _ ⟨m, e⟩ => ⟨m, funext fun g => (e g).symm⟩) h
  let ψ x := (F1.fn x).1 G.one - (F2.fn x).1 G.one
  have key : ∀ g y, ψ (G.mul y g) = (F1.fn g).1 y - (F2.fn g).1 y + ψ y := fun g y => by
    simp only [ψ, coind_key H N F1 g, coind_key H N F2 g]; abel
  refine Quot.sound ⟨⟨fun x => ψ x + m, fun k x => ?_⟩, fun g => Subtype.ext (funext fun y => ?_)⟩
  · have e : actH N k m - m = ψ (Subgrp.val k) := congrFun hm k
    show ψ _ + m = actH N k (_ - _ + m)
    rw [key, coind_h H N F1, coind_h H N F2, ← e, map_add, map_sub]
    abel
  · show (F1.fn g).1 y - (F2.fn g).1 y = ψ (G.mul y g) + m - (ψ y + m)
    rw [key]; abel

theorem hom_zero {K : GrpData} (hK : IsTorsion K) (f : K.Carrier → Int)
    (hf : ∀ g h, f (K.mul g h) = f h + f g) (g : K.Carrier) : f g = 0 := by
  have h0 := hf K.one K.one
  rw [K.mul_one] at h0
  have hp : ∀ n : Nat, f (K.pow g n) = n * f g := fun n => by
    induction n with
    | zero => simp [GrpData.pow]; omega
    | succ n ih => rw [GrpData.pow, hf, ih]; push_cast; ring
  obtain ⟨n, hn, hg⟩ := hK g
  have h1 := hp n
  rw [hg] at h1
  exact (mul_eq_zero.1 (h1.symm.trans (by omega : f K.one = 0))).resolve_left (by omega)

theorem h1_int_torsion {K : GrpData} (hK : IsTorsion K) (z : Z1 K (intTrivMod K)) :
    IsB1 K (intTrivMod K) z := by
  let f : K.Carrier → Int := z.fn
  refine ⟨0, hom_zero hK f fun g h => ?_⟩
  have h1 : f h - f (K.mul g h) + f g = 0 := z.cocycle g h
  omega

theorem coind_vanish (hH : IsTorsion H.toGrp) (z : Z1 G (coindMod H (intTrivMod H.toGrp))) :
    IsB1 G (coindMod H (intTrivMod H.toGrp)) z := by
  have hz : ∀ k : H.toGrp.Carrier, (z.fn (Subgrp.val k)).1 G.one = 0 :=
    hom_zero hH _ fun a b => (coind_key H _ z b.1 a.1).trans (congrArg (· + _) (coind_h H _ z _ a))
  refine ⟨⟨fun x => (z.fn x).1 G.one, fun k x => ?_⟩, fun g => Subtype.ext (funext fun y => ?_)⟩
  · show (z.fn (G.mul (Subgrp.val k) x)).1 G.one = (z.fn x).1 G.one
    rw [coind_key, coind_h, hz, add_zero]
    rfl
  · exact eq_sub_of_add_eq (coind_key H _ z g y).symm
end

def mkReg (φ : Bool → Int) : z2RegPerm.Carrier := ⟨φ, fun ⟨_, h⟩ g => by cases h; cases g <;> rfl⟩

def hz4 : HyperZ1 z2DiagMap where
  α := ⟨fun g h => if g && h then (1 : Int) else 0, fun g h k => by cases g <;> cases h <;> cases k <;> rfl⟩
  β g := mkReg fun x => if g && x then -1 else 0
  compat g h := Subtype.ext (funext fun x => by cases g <;> cases h <;> cases x <;> rfl)

def sgn4 : HyperZ1 (GModHom.zero (zeroMod z2Grp) z2SignMod) where
  α := Z2.zero _ _
  β g := cond g (1 : Int) 0
  compat g h := by cases g <;> cases h <;> rfl

theorem main_proof : type_of% @OMA.S_mo_396141.main := by
  refine ⟨fun G A B d => ?_, fun G A B d => ?_, ?_, ?_⟩
  · refine ⟨fun n => ?_, ⟨⟨⟨fun
      | -1 => ⟨(·.1), fun _ _ => rfl, fun _ _ => rfl⟩
      | 0 => ⟨(·.2), fun _ _ => rfl, fun _ _ => rfl⟩
      | _ => GModHom.zero _ _, ?_⟩, ⟨fun
      | -1 => ⟨(·, ()), fun _ _ => rfl, fun _ _ => rfl⟩
      | 0 => ⟨((), ·), fun _ _ => rfl, fun _ _ => rfl⟩
      | _ => GModHom.zero _ _, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
    · rcases n with (_|_)|(_|_) <;> first
        | exact ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩, fun _ => ⟨(), rfl⟩⟩
        | exact ⟨fun _ _ h => h, fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩, fun _ => ⟨0, rfl⟩⟩
        | exact ⟨fun _ _ _ => rfl, fun _ => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩, fun z => ⟨z, rfl⟩⟩
    all_goals
      intro n x
      rcases n with (_|_)|(_|_|_) <;> first
        | rfl
        | exact (add_zero (d.toFun x.1)).symm
        | exact neg_zero.symm
        | exact Prod.ext rfl (add_zero _)
        | exact Prod.ext neg_zero rfl
  · refine ⟨?_, hyper_ker d, hyper_im d, fun hB => ⟨hyper_inj d hB, fun c => (hyper_im d c).1⟩⟩
    rintro ⟨_⟩ ⟨_⟩
    rfl
  · refine ⟨fun _ => shapiro_inj, fun _ H hH => ⟨h1_int_torsion hH, coind_vanish H hH⟩,
      fun G I H hH A d => ⟨hyper_inj d fun z => ?_, fun c => (hyper_im d c).1⟩⟩
    choose m hm using fun i => coind_vanish (H i) (hH i) ⟨fun g => z.fn g i, fun g h => congrFun (z.cocycle g h) i⟩
    exact ⟨m, fun g => funext fun i => hm i g⟩
  · refine ⟨⟨mkReg (cond · 1 0), fun _ hx =>
      nomatch (congrArg (·.1 false) hx).symm.trans (congrArg (·.1 true) hx)⟩, ?_,
      Quot.mk _ sgn4, fun hx => ?_, rfl⟩
    · suffices h : hyperProj z2DiagMap (Quot.mk _ hz4) ≠ H2.zero _ _ from
        ⟨_, fun hx => h (congrArg _ hx), h, (hyper_im z2DiagMap _).2 ⟨_, rfl⟩⟩
      intro h
      obtain ⟨f, hf⟩ := ex2 _ h
      have h1 : (1 : Int) - 0 = f true - f false + f true := (congrFun₂ hf true true).symm
      have h2 : (0 : Int) - 0 = f false - f false + f false := (congrFun₂ hf false false).symm
      omega
    · have := congrArg (Quot.lift
        (fun z : HyperZ1 (GModHom.zero (zeroMod z2Grp) z2SignMod) => Int.emod (z.β true) 2)
        fun a b ⟨_, c, _, hβ⟩ => (show ∀ x y c : Int, x + -y = -c + -c + -0 → x % 2 = y % 2 by
          intros; omega) _ _ c (hβ true)) hx
      nomatch this

end OMA.S_mo_396141

theorem OMA.solution : type_of% @OMA.S_mo_396141.main := OMA.S_mo_396141.main_proof
