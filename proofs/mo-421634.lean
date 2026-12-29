import OMAStatements.S_mo_421634
import Mathlib

namespace FW
open OMA.S_mo_421634

local instance group (A : AbGrp) : AddCommGroup A.carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.add_left_neg
  nsmul := nsmul A
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (nsmul A)

lemma fin {X : Type} : IsFiniteType X ↔ Finite X :=
  ⟨fun ⟨_,f,h⟩ => .of_surjective f h, fun _ =>
    let ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin X
    ⟨n,e.symm,e.symm.surjective⟩⟩

def hom {A B : AbGrp} (f : AbHom A B) : A.carrier →+ B.carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

variable {p : ℕ}

def pt (p : ℕ) (a : ℤ) (k : ℕ) : (pruferGrp p).carrier :=
  Quot.mk (PruferRel p) (a,k)

lemma sound {a b : ℤ} {k m : ℕ} (q : ℤ) (h : a * p^m - b * p^k = q * p^(k+m)) :
    pt p a k = pt p b m :=
  Quot.sound ⟨q, by simpa using h⟩

lemma scale (n : ℕ) (a : ℤ) (k : ℕ) : n • pt p a k = pt p (n*a) k := by
  induction n with
  | zero => rw [zero_smul]; exact sound 0 (by simp)
  | succ n ih =>
    rw [succ_nsmul, ih]
    refine Quot.sound ⟨0, ?_⟩
    simp [pruferAddRaw, pow_add]
    ring

lemma divNat (hp : Nat.Prime p) (n : ℕ) (hn : n ≠ 0) (x : (pruferGrp p).carrier) :
    ∃ y : (pruferGrp p).carrier, n • y = x := by
  obtain ⟨e,m,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  induction x using Quot.ind with | _ z =>
  have b := Nat.gcd_eq_gcd_ab m (p^z.2)
  rw [((hp.coprime_iff_not_dvd.mpr h).symm.pow_right z.2).gcd_eq_one] at b
  refine ⟨pt p (Nat.gcdA m (p^z.2) * z.1) (z.2+e), ?_⟩
  rw [scale]
  refine sound (-Nat.gcdB m (p^z.2) * z.1) ?_
  push_cast [pow_add] at b ⊢
  linear_combination -z.1 * (p:ℤ)^z.2 * (p:ℤ)^e * b

lemma ptZero (hp : Nat.Prime p) (a : ℤ) (k : ℕ) (h : pt p a k = 0) : (p:ℤ)^k ∣ a := by
  have hn (k) : (p:ℤ)^k ≠ 0 := pow_ne_zero k (mod_cast hp.ne_zero)
  have compat : ∀ x y, PruferRel p x y → ((p:ℤ)^x.2 ∣ x.1) = ((p:ℤ)^y.2 ∣ y.1) := by
    rintro x y ⟨q,hq⟩
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow] at hq
    rw [← mul_dvd_mul_iff_right (hn y.2), ← pow_add, sub_eq_iff_eq_add.mp hq,
      dvd_add_right (dvd_mul_left ..), add_comm x.2, pow_add, mul_dvd_mul_iff_right (hn x.2)]
  change Quot.lift _ compat (pt p a k)
  rw [h]
  exact dvd_zero _

lemma tors (hp : Nat.Prime p) : Finite (PTorsion p (pruferGrp p)) := by
  have : {x : (pruferGrp p).carrier | p • x = 0}.Finite := by
    refine (Set.finite_range fun i : Fin p => pt p i.1 1).subset fun x => ?_
    induction x using Quot.ind with | _ z =>
    change p • pt p z.1 z.2 = 0 → _
    rw [scale]
    intro h
    obtain ⟨q,hq⟩ := ptZero hp _ _ h
    have pos : (0:ℤ) < p := mod_cast hp.pos
    have lt := Int.emod_lt_of_pos q pos
    refine ⟨⟨(q % p).toNat, by omega⟩, sound (-(q / p)) ?_⟩
    simp only [pow_add, pow_one, Int.toNat_of_nonneg (Int.emod_nonneg q pos.ne')]
    linear_combination -hq + (p:ℤ)^z.2 * Int.emod_add_mul_ediv q p
  exact this.to_subtype

lemma evalMul (D : LambdaMod) (f : (pontryaginDual p D).carrier)
    (n : ℕ) (x : D.carrier) :
    hom (nsmul (pontryaginDual p D).toAbGrp n f) x = n • hom f x := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, ← ih]; rfl

lemma extHom {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, hom f x = hom g x) : f = g := by
  cases f; cases g; congr; exact funext h

def push {A B : AbGrp} (f : A.carrier →+ B.carrier) (x : PTorsion p A) : PTorsion p B :=
  ⟨f x.1, (map_nsmul f p x.1).symm.trans ((congrArg f x.2).trans (map_zero f))⟩

lemma dual (hp : Nat.Prime p) (D : LambdaMod) (h : IsFiniteType (PTorsion p D.toAbGrp)) :
    HasMuZero p (pontryaginDual p D) := by
  have := fin.mp h
  have := tors hp
  have : DivisibleBy (pruferGrp p).carrier ℕ := divisibleByOfSMulRightSurj _ _ (divNat hp _)
  have : DivisibleBy (pruferGrp p).carrier ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  refine fin.mpr (Finite.of_injective (β := PTorsion p D.toAbGrp → PTorsion p (pruferGrp p))
    (fun q => push (hom (Quot.out q))) fun x y he => ?_)
  let m : D.carrier →+ D.carrier := nsmulAddMonoidHom p
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible (pruferGrp p).carrier).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift m) (QuotientAddGroup.kerLift_injective m)
    (QuotientAddGroup.lift m.ker (hom (Quot.out x) - hom (Quot.out y)) fun a ha =>
      sub_eq_zero.mpr (congrArg (·.1) (congrFun he ⟨a,ha⟩)))
  rw [← Quot.out_eq x, ← Quot.out_eq y]
  refine Quot.sound ⟨⟨g,map_add g⟩, extHom fun a => ?_⟩
  exact (DFunLike.congr_fun hg (QuotientAddGroup.mk a)).symm.trans
    ((map_nsmul g p a).trans (evalMul (p := p) D ⟨g,map_add g⟩ p a).symm)

lemma reverseDual (hp : Nat.Prime p) (D : LambdaMod) (h : HasMuZero p D) :
    Finite (PTorsion p (pontryaginDual p D).toAbGrp) := by
  have : Finite (ModPQuot p D.toAbGrp) := fin.mp h
  have := tors hp
  have kill (f : PTorsion p (pontryaginDual p D).toAbGrp) (x : D.carrier) : p • hom f.1 x = 0 := by
    rw [← evalMul D, f.2]
    rfl
  refine Finite.of_injective (β := ModPQuot p D.toAbGrp → PTorsion p (pruferGrp p))
    (fun f => Quot.lift (fun x => ⟨hom f.1 x, kill f x⟩) fun x y ⟨z,hz⟩ =>
      Subtype.ext (sub_eq_zero.mp ((map_sub (hom f.1) x y).symm.trans ?_)))
    fun f g e => Subtype.ext (extHom fun x => congrArg (·.1) (congrFun e (Quot.mk _ x)))
  rw [show x - y = p • z from hz, map_nsmul, kill]

section
variable {G : OMA.S_mo_421634.FiniteGrp} {A : AbGrp} (α : GrpAction G A)

def delta : A.carrier →+ (G.carrier → A.carrier) :=
  AddMonoidHom.pi fun g => AddMonoidHom.mk' (α.act g) (α.act_add g) - AddMonoidHom.id _

def cls : (H1 G A α).carrier →+ ((G.carrier → A.carrier) ⧸ (delta α).range) :=
  AddMonoidHom.mk' (Quot.lift (fun c : Cocycle1 G A α => QuotientAddGroup.mk c.toFun)
    fun x y ⟨a,ha⟩ => QuotientAddGroup.eq.mpr ⟨-a, by
      rw [map_neg, ← show x.toFun - y.toFun = delta α a from funext ha]; abel⟩)
    fun x y => Quot.induction_on₂ x y fun _ _ => rfl
end

lemma cohom (hp : Nat.Prime p) (G : OMA.S_mo_421634.FiniteGrp) (β : GrpAction G (pruferGrp p)) :
    IsFiniteType (PTorsion p (H1 G (pruferGrp p) β)) := by
  have := tors hp
  have := fin.mp G.finite
  choose c hc using fun x : PTorsion p (H1 G (pruferGrp p) β) => Quot.exists_rep x.1
  have key (x) : ∃ b, p • ((c x).toFun - delta β b) = 0 := by
    have he : p • cls β x.1 = 0 := by rw [← map_nsmul, show p • x.1 = 0 from x.2, map_zero]
    rw [← hc] at he
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff (p • (c x).toFun)).mp he
    obtain ⟨b,rfl⟩ := divNat hp p hp.ne_zero a
    exact ⟨b, by rw [smul_sub, ← map_nsmul, ha, sub_self]⟩
  choose b hb using key
  refine fin.mpr (Finite.of_injective (β := G.carrier → PTorsion p (pruferGrp p))
    (fun x g => ⟨(c x).toFun g - delta β (b x) g, congrFun (hb x) g⟩) fun x y he => Subtype.ext ?_)
  rw [← hc, ← hc]
  refine Quot.sound ⟨b x - b y, fun g => ?_⟩
  exact (sub_eq_sub_iff_sub_eq_sub.mp (congrArg (·.1) (congrFun he g))).trans
    (congrFun (map_sub (delta β) _ _).symm g)

lemma selmer (hp : Nat.Prime p) (S : GreenbergVatsalSetup p) (h : HasMuZero p S.X_F) :
    HasMuZero p (pontryaginDual p S.selmerQ) := by
  have := reverseDual hp S.X_F h
  have := fin.mp S.unitPart_ptorsion_finite
  have := fin.mp (cohom hp S.Delta S.C_act)
  let f : PTorsion p S.selmerF → _ := push (p := p) (hom S.kummerClass)
  have : Nonempty (PTorsion p S.selmerF) := ⟨⟨0, smul_zero p⟩⟩
  let r := fun x => Function.invFun f (f x)
  have diff (x) : ∃ u : PTorsion p S.unitPart, hom S.kummerUnit u.1 = x.1 - (r x).1 := by
    obtain ⟨u,hu⟩ := S.kummer_exact (x.1 - (r x).1) ((map_sub (hom S.kummerClass) _ _).trans
      (sub_eq_zero.mpr (congrArg (·.1) (Function.invFun_eq (f := f) ⟨x,rfl⟩).symm)))
    change hom S.kummerUnit u = _ at hu
    refine ⟨⟨u,S.kummerUnit_inj _ ?_⟩,hu⟩
    change hom S.kummerUnit (p • u) = 0
    rw [map_nsmul, hu, smul_sub, show p • x.1 = 0 from x.2, show p • (r x).1 = 0 from (r x).2,
      sub_self]
  choose u hu using diff
  have : Finite (PTorsion p S.selmerF) :=
    Finite.of_injective (fun x => (f x, u x)) fun x y he => by
      obtain ⟨e,d⟩ := Prod.mk.inj he
      have er : r x = r y := congrArg (Function.invFun f) e
      have eq := hu x
      rw [d,hu,er] at eq
      exact Subtype.ext (sub_left_inj.mp eq.symm)
  refine dual hp _ (fin.mpr (Finite.of_injective
    (fun x => (push (p := p) (hom S.res) x, push (p := p) (hom S.infMap) x)) fun x y e =>
    Subtype.ext (sub_eq_zero.mp (S.ker_res_inj _
      ((map_sub (hom S.res) _ _).trans (sub_eq_zero.mpr (congrArg (·.1.1) e)))
      ((map_sub (hom S.infMap) _ _).trans (sub_eq_zero.mpr (congrArg (·.2.1) e)))))))

lemma nonzero (hp : p ≥ 2) : ¬ HasMuZero p (lambdaModP p hp) := by
  intro h
  let M := (lambdaModP p hp).toAbGrp
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  have kill (f : M.carrier) : p • f = 0 := by
    funext i
    exact (map_nsmul (AddMonoidHom.mk' (fun f : M.carrier => (f i : Fin p)) fun _ _ => rfl) p f).trans
      (show p • f i = 0 by simpa using card_nsmul_eq_zero (x := f i))
  have : Finite (ModPQuot p M) := fin.mp h
  have : Finite (ℕ → Fin p) := Finite.of_injective (β := ModPQuot p M) (Quot.mk _) fun x y e =>
    congrArg (Quot.lift (β := M.carrier) id fun x y ⟨z,hz⟩ => sub_eq_zero.mp (hz.trans (kill z))) e
  exact not_finite (ℕ → Fin p)

end FW

theorem OMA.solution : type_of% @OMA.S_mo_421634.main := by
  intro p hp
  have h := Nat.prime_def.mpr hp
  exact ⟨FW.selmer h, FW.dual h, FW.cohom h, FW.nonzero hp.1⟩
