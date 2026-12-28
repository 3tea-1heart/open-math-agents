import OMAStatements.S_mo_381033
import Mathlib

-- Problem: mo-381033
-- Upstream: https://mathoverflow.net/questions/381033
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_381033
open OMA.S_mo_381033

variable {R : RawCommRing} {M K N : RawMod R}

abbrev ag (h : IsMod M) : AddCommGroup M.car :=
  letI : Add M.car := ⟨M.add⟩
  letI : Neg M.car := ⟨M.neg⟩
  letI : Zero M.car := ⟨M.zero⟩
  { AddGroup.ofLeftAxioms h.add_assoc h.zero_add fun x => (h.add_comm _ _).trans (h.add_neg x) with
    add_comm := h.add_comm }

theorem rz (h : IsMod M) (x : M.car) : M.add x M.zero = x := let _ := ag h; add_zero x

theorem nz (h : IsMod M) : M.neg M.zero = M.zero := let _ := ag h; neg_zero

theorem na (h : IsMod M) (x y : M.car) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) :=
  let _ := ag h; neg_add x y

theorem ac (h : IsMod M) : Std.Associative M.add ∧ Std.Commutative M.add :=
  ⟨⟨h.add_assoc⟩, ⟨h.add_comm⟩⟩

theorem am (hm : IsMod M) (hn : IsMod N) {f : M.car → N.car}
    (h : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    f M.zero = N.zero ∧ ∀ x, f (M.neg x) = N.neg (f x) :=
  let _ := ag hm
  let _ := ag hn
  let g := AddMonoidHom.mk' f h
  ⟨map_zero g, map_neg g⟩

theorem sz (h : IsMod M) (r : R.car) : M.smul r M.zero = M.zero := (am h h (h.smul_add r)).1

theorem sn (h : IsMod M) (r : R.car) (x : M.car) : M.smul r (M.neg x) = M.neg (M.smul r x) :=
  (am h h (h.smul_add r)).2 x

theorem bz (hm : IsMod M) (hk : IsMod K) (hn : IsMod N) {f : M.car → K.car → N.car}
    (hf : IsBilinMap M K N f) :
    (∀ y, f M.zero y = N.zero) ∧ (∀ x, f x K.zero = N.zero) ∧
      (∀ x y, f (M.neg x) y = N.neg (f x y)) ∧ ∀ x y, f x (K.neg y) = N.neg (f x y) :=
  ⟨fun y => (am hm hn (f := (f · y)) (hf.map_add_left · · y)).1,
    fun x => (am hk hn (hf.map_add_right x)).1,
    fun x y => (am hm hn (f := (f · y)) (hf.map_add_left · · y)).2 x,
    fun x y => (am hk hn (hf.map_add_right x)).2 y⟩

theorem lm (h : IsCommRing R) (a b c : R.car) : R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← h.mul_assoc, h.mul_comm a b, h.mul_assoc]

theorem unit_ok (h : IsCommRing R) : IsMod (unitMod R) :=
  ⟨h.add_assoc, h.zero_add, h.add_neg, h.add_comm, h.left_distrib,
    fun _ _ _ => (h.mul_comm _ _).trans <| (h.left_distrib _ _ _).trans <|
      congrArg₂ R.add (h.mul_comm _ _) (h.mul_comm _ _),
    h.mul_assoc, h.one_mul⟩

theorem mul_ok (h : IsCommRing R) : IsBilinMap (unitMod R) (unitMod R) (unitMod R) R.mul :=
  ⟨(unit_ok h).add_smul, h.mul_assoc, h.left_distrib, fun _ _ _ => lm h _ _ _⟩

theorem evaluation {T : RawPoissonMonad R} (hr : IsCommRing R) (ht : IsPoissonMonad R T) :
    IsPoissonAlg (evalAtUnit R T) :=
  have H := unit_ok hr
  have B := mul_ok hr
  ⟨ht.obj_mod _ H, ht.lift₂_bilin H H H B,
    ht.lift₂_assoc _ _ _ _ H H H H H H B B B B hr.mul_assoc,
    ht.lift₂_comm (M₁ := unitMod R) (M₂ := unitMod R) _ _ H hr.mul_comm,
    fun x => (ht.lift₂_eta_left R.mul R.one x H H H B).trans <| by
      rw [funext hr.one_mul]; exact ht.map_id _ x,
    ⟨ht.br₂_bilin H H H B, ht.br₂_self (M := unitMod R) _ H H B hr.mul_comm,
      ht.br₂_jacobi R.mul _ H H B B (fun a b c => hr.mul_comm c a ▸ lm hr a b c) hr.mul_comm⟩,
    ht.br₂_leibniz R.mul _ R.mul _ R.mul _ H H H H H H H B B B B B B
      (fun _ _ _ => (hr.mul_assoc _ _ _).symm) (lm hr)⟩

theorem symp_ok : IsPoissonMonad R (sympPoissonMonad R) := by
  constructor
  all_goals try
    (intros
     try constructor
     all_goals
       intros
       try casesm* IsBilinMap _ _ _ _, IsLinMap _ _ _
       obtain ⟨_, _⟩ := ac ‹IsMod _›
       simp (disch := assumption) only [*, sympPoissonMonad, quadMod, IsMod.zero_add, rz, IsMod.add_neg,
         IsMod.smul_add, IsMod.add_smul, IsMod.mul_smul, IsMod.one_smul, sz, sn, na, Prod.mk.injEq,
         and_self, true_and] <;> and_intros <;> ac_rfl)
  · intro M N f hm hn hf x
    simp only [sympPoissonMonad, quadMod, (am hm hn hf.map_add).1]
  · intro A B N f a y ha hb hn hf
    simp (disch := assumption) only [sympPoissonMonad, quadMod, bz ha hb hn hf, rz]
  · intro M N f g hm hn hf hg eq comm x y z
    simp (disch := assumption) only [sympPoissonMonad, quadMod, bz hm hm hn hg, nz, IsMod.zero_add]
  · intro A B C D E F N f g k l p q ha hb hc hd he hf hn hfg hg hk hl hp hq eq₁ eq₂ x y z
    obtain ⟨_, _⟩ := ac hn
    simp (disch := assumption) only [sympPoissonMonad, quadMod, hg.map_add_right, hl.map_add_left,
      hq.map_add_right, bz hd hc hn hl, bz hb hf hn hq, ← eq₁, ← eq₂, na, IsMod.zero_add, rz,
      Prod.mk.injEq, true_and]
    ac_rfl

theorem part1 : part1_unit_evaluation :=
  ⟨fun _ _ => evaluation, fun _ _ _ _ hr h =>
    ⟨h.comp_lin _ (unit_ok hr), h.comp_eta _ _, h.comp_lift₂ _, h.comp_br₂ _⟩⟩

theorem part2 : part2_symplectic_monad := fun _ hr => ⟨symp_ok, evaluation hr symp_ok⟩

theorem bad_lie : IsLieStructure (evalAtUnit intRing (badLieMonad intRing)) := by
  have : ∀ a : Int, Int.neg a = -a := fun _ => rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;>
    simp [this, evalAtUnit, badLieMonad, quadMod, intRing] <;> ring

theorem part3 : part3_witnesses :=
  ⟨rfl, by decide, bad_lie, fun h =>
    absurd (h.leibniz (0, 1, 0, 0) (1, 0, 0, 0) (1, 0, 0, 0)) (by decide)⟩

end OMA.Aux_mo_381033

theorem OMA.solution : type_of% @OMA.S_mo_381033.main := by
  exact ⟨OMA.Aux_mo_381033.part1, OMA.Aux_mo_381033.part2, OMA.Aux_mo_381033.part3⟩
