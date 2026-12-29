import OMAStatements.S_mo_47116
import Mathlib
-- Credit: @pankajarm

namespace OMA.R47116
open OMA.S_mo_47116 (CRing CRingHom IsLocalFO NonUnitsAddClosed IsProperIdeal ReflectsUnits
  OpenLattice RingedPresheaf IsInternalLocal PartialSec secExtends secSameDom unitRing f2Ring
  f2ProdRing proj1F2 pointLattice pointPresheaf twoPtLattice spec2Sheaf)

section
variable {R : Type} (r : CRing R)

theorem add_zero' (x : R) : r.add x r.zero = x := by rw [r.add_comm, r.zero_add]
theorem add_neg' (x : R) : r.add x (r.neg x) = r.zero := by rw [r.add_comm, r.add_left_neg]
theorem rdist (x y z : R) : r.mul (r.add x y) z = r.add (r.mul x z) (r.mul y z) := by
  rw [r.mul_comm, r.left_distrib, r.mul_comm z x, r.mul_comm z y]
theorem sub_cancel' (a : R) : r.add a (r.add r.one (r.neg a)) = r.one := by
  rw [← r.add_assoc, r.add_comm a r.one, r.add_assoc, add_neg', add_zero']
theorem neg_unique (x y : R) (h : r.add x y = r.zero) : x = r.neg y := by
  rw [← add_zero' r x, ← add_neg' r y, ← r.add_assoc, h, r.zero_add]
theorem unit_of_mul (x u : R) (h : OMA.S_mo_47116.IsUnit r (r.mul x u)) :
    OMA.S_mo_47116.IsUnit r x := by
  obtain ⟨b, hb⟩ := h
  exact ⟨r.mul u b, by rw [← r.mul_assoc, hb]⟩
end

theorem p1a {R : Type} (r : CRing R) (h : IsLocalFO r) :
    r.zero ≠ r.one ∧ NonUnitsAddClosed r ∧
      ∀ (I : R → Prop), IsProperIdeal r I → ∀ x : R, I x → ¬ OMA.S_mo_47116.IsUnit r x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro x y hx hy ⟨u, hu⟩
    rw [rdist] at hu
    rcases h.2 (r.mul x u) with h1 | h1
    · exact hx (unit_of_mul r x u h1)
    · apply hy
      apply unit_of_mul r y u
      have : r.add r.one (r.neg (r.mul x u)) = r.mul y u := by
        rw [← hu, r.add_comm (r.mul x u), r.add_assoc, add_neg', add_zero']
      rw [← this]; exact h1
  · intro I hI x hx ⟨b, hb⟩
    apply hI.2.2.2
    have := hI.2.2.1 b x hx
    rwa [r.mul_comm, hb] at this

theorem p1b {R : Type} (r : CRing R) (hd : ∀ a : R, OMA.S_mo_47116.IsUnit r a ∨
    ¬ OMA.S_mo_47116.IsUnit r a) (h0 : r.zero ≠ r.one) (hc : NonUnitsAddClosed r) :
    IsLocalFO r := by
  refine ⟨h0, fun a => ?_⟩
  rcases hd a with h | h
  · exact Or.inl h
  · rcases hd (r.add r.one (r.neg a)) with h' | h'
    · exact Or.inr h'
    · exact absurd (by rw [sub_cancel']; exact ⟨r.one, r.one_mul _⟩) (hc _ _ h h')

theorem p2a {A B : Type} (rA : CRing A) (rB : CRing B) (f : CRingHom rA rB)
    (hf : ReflectsUnits f) (hB : IsLocalFO rB) : IsLocalFO rA := by
  refine ⟨fun h => hB.1 (by rw [← f.map_zero, ← f.map_one, h]), fun a => ?_⟩
  have hneg : f.toFun (rA.neg a) = rB.neg (f.toFun a) := by
    apply neg_unique
    rw [← f.map_add, rA.add_left_neg, f.map_zero]
  rcases hB.2 (f.toFun a) with h | h
  · exact Or.inl (hf a h)
  · refine Or.inr (hf _ ?_)
    rw [f.map_add, f.map_one, hneg]; exact h

theorem f2loc : IsLocalFO f2Ring := by
  refine ⟨by decide, fun a => ?_⟩
  cases a
  · exact Or.inr ⟨true, rfl⟩
  · exact Or.inl ⟨true, rfl⟩

theorem f2prod_not : ¬ IsLocalFO f2ProdRing := by
  rintro ⟨_, h⟩
  rcases h (true, false) with ⟨⟨b1, b2⟩, hb⟩ | ⟨⟨b1, b2⟩, hb⟩ <;>
    cases b1 <;> cases b2 <;> exact absurd hb (by decide)

theorem not_refl : ¬ ReflectsUnits proj1F2 := by
  intro h
  obtain ⟨⟨b1, b2⟩, hb⟩ := h (true, false) ⟨true, rfl⟩
  cases b1 <;> cases b2 <;> exact absurd hb (by decide)

theorem p3 {R : Type} (rR : CRing R) :
    IsInternalLocal (pointPresheaf rR) ↔ IsLocalFO rR := by
  constructor
  · rintro ⟨h0, h2⟩
    refine ⟨fun h => ?_, fun a => ?_⟩
    · have := h0 true h
      exact absurd this (by decide)
    · obtain ⟨V, W, hV, hW, hj, hu1, hu2⟩ := h2 true a
      cases V
      · cases W
        · exact absurd hj (by decide)
        · exact Or.inr hu2
      · exact Or.inl hu1
  · intro hl
    refine ⟨fun U hU => ?_, fun U a => ?_⟩
    · cases U
      · rfl
      · exact absurd hU hl.1
    · cases U
      · exact ⟨false, false, Or.inl rfl, Or.inl rfl, rfl, ⟨(), rfl⟩, ⟨(), rfl⟩⟩
      · rcases hl.2 a with h | h
        · exact ⟨true, false, Or.inr rfl, Or.inl rfl, rfl, h, ⟨(), rfl⟩⟩
        · exact ⟨false, true, Or.inl rfl, Or.inr rfl, rfl, ⟨(), rfl⟩, h⟩

theorem le2 {u v : Bool × Bool} (h1 : u.1 = true → v.1 = true) (h2 : u.2 = true → v.2 = true) :
    twoPtLattice.le u v := ⟨h1, h2⟩

theorem p4a : IsInternalLocal spec2Sheaf := by
  refine ⟨fun U hU => ?_, fun U a => ?_⟩
  · rcases U with ⟨u1, u2⟩
    cases u1 <;> cases u2
    · rfl
    · exact Bool.noConfusion (show false = true from hU)
    · exact Bool.noConfusion (show false = true from hU)
    · exact Bool.noConfusion (show false = true from
        congrArg Prod.fst (show ((false, false) : Bool × Bool) = (true, true) from hU))
  · rcases U with ⟨u1, u2⟩
    cases u1 <;> cases u2
    · exact ⟨(false, false), (false, false), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨(), rfl⟩, ⟨(), rfl⟩⟩
    · cases a
      · exact ⟨(false, false), (false, true), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨(), rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(false, true), (false, false), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨true, rfl⟩, ⟨(), rfl⟩⟩
    · cases a
      · exact ⟨(false, false), (true, false), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨(), rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(true, false), (false, false), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨true, rfl⟩, ⟨(), rfl⟩⟩
    · rcases a with ⟨x, y⟩
      cases x <;> cases y
      · exact ⟨(false, false), (true, true), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨(), rfl⟩, ⟨(true, true), rfl⟩⟩
      · exact ⟨(false, true), (true, false), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨true, rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(true, false), (false, true), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨true, rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(true, true), (false, false), le2 (by decide) (by decide), le2 (by decide) (by decide), rfl, ⟨(true, true), rfl⟩, ⟨(), rfl⟩⟩

theorem p5 : ∀ {Ω : Type} (L : OpenLattice Ω) (O : RingedPresheaf L),
        (∀ s : PartialSec O, secExtends s s) ∧
        (∀ s t u : PartialSec O, secExtends s t → secExtends t u → secExtends s u) ∧
        (∀ s : PartialSec O, secSameDom s s) ∧
        (∀ s t : PartialSec O, secSameDom s t → secSameDom t s) ∧
        (∀ s t u : PartialSec O, secSameDom s t → secSameDom t u → secSameDom s u) := by
  intro Ω L O
  refine ⟨fun s => ⟨L.le_refl _, O.res_id _ _⟩, ?_, fun s => rfl, fun s t h => h.symm,
    fun s t u h1 h2 => h1.trans h2⟩
  rintro s t u ⟨h1, e1⟩ ⟨h2, e2⟩
  exact ⟨L.le_trans h2 h1, by rw [← O.res_comp h2 h1, e1, e2]⟩

end OMA.R47116

theorem OMA.solution : type_of% @OMA.S_mo_47116.main :=
  ⟨⟨fun r h => OMA.R47116.p1a r h, fun r hd h0 hc => OMA.R47116.p1b r hd h0 hc⟩,
   ⟨fun rA rB f hf hB => OMA.R47116.p2a rA rB f hf hB,
    OMA.R47116.f2loc, OMA.R47116.not_refl, OMA.R47116.f2prod_not⟩,
   fun rR => OMA.R47116.p3 rR,
   ⟨OMA.R47116.p4a, OMA.R47116.f2prod_not⟩,
   ⟨OMA.R47116.p5, fun h => OMA.R47116.f2prod_not ((OMA.R47116.p3 _).1 h)⟩⟩
