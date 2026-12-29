import OMAStatements.S_mo_291485
import Mathlib
open OMA.S_mo_291485

namespace OMA.W233

universe u

theorem alg {R : Type u} [Ring R] (a f : R) (m : ℕ) (hff : f * f = f)
    (h1 : a * f = f * a * f) (h2 : f * a ^ (m + 1) = a ^ (m + 1)) : IsNilpotent (a - f * a) := by
  have hz : (a - f * a) * f = 0 := sub_mul _ _ _ |>.trans (sub_eq_zero.mpr h1)
  have hb : ∀ k : ℕ, (a - f * a) ^ (k + 1) = a ^ (k + 1) - f * a ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, mul_sub, ← mul_assoc _ f, hz, zero_mul, sub_zero,
        sub_mul, mul_assoc f, pow_succ' a (k + 1)]
  exact ⟨m + 1, by rw [hb, h2, sub_self]⟩

def lm {R : Type u} [Ring R] (a : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun x := a * x
  map_add' := mul_add a
  map_smul' r x := by simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

theorem memspan {R : Type u} [Ring R] (g x : R) :
    x ∈ Submodule.span Rᵐᵒᵖ ({g} : Set R) ↔ ∃ r : R, x = g * r := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, h⟩ => ⟨c.unop, h.symm⟩, fun ⟨r, h⟩ => ⟨MulOpposite.op r, h.symm⟩⟩

theorem mulr {R : Type u} [Ring R] (N : Submodule Rᵐᵒᵖ R) {x : R} (hx : x ∈ N) (y : R) :
    x * y ∈ N := N.smul_mem (MulOpposite.op y) hx

theorem mapAtom {R : Type u} [Ring R] (I : Submodule Rᵐᵒᵖ R) (hI : IsAtom I)
    (f : R →ₗ[Rᵐᵒᵖ] R) : I.map f ≤ rightSocle R := by
  by_cases h0 : I.map f = ⊥
  · rw [h0]; exact bot_le
  · refine le_sSup ?_
    refine ⟨h0, fun J hJ => ?_⟩
    have h : J = (I ⊓ J.comap f).map f :=
      (inf_eq_right.mpr hJ.le).symm.trans Submodule.map_inf_eq_map_inf_comap
    rcases hI.le_iff.mp (inf_le_left : I ⊓ J.comap f ≤ I) with e | e
    · rw [h, e, Submodule.map_bot]
    · exact (hJ.ne (h.trans (congrArg (Submodule.map f) e))).elim

theorem mull {R : Type u} [Ring R] (a : R) {x : R} (hx : x ∈ rightSocle R) :
    a * x ∈ rightSocle R := by
  have h : rightSocle R ≤ (rightSocle R).comap (lm a) := by
    refine sSup_le fun I hI => ?_
    exact Submodule.map_le_iff_le_comap.1 (mapAtom I hI (lm a))
  exact h hx

theorem idealSub {R : Type u} [Ring R] {x : R} (hx : x ∈ rightSocleIdeal R) :
    x ∈ rightSocle R := by
  let S := rightSocle R
  let T : TwoSidedIdeal R := TwoSidedIdeal.mk' (S : Set R) S.zero_mem
    (fun h1 h2 => S.add_mem h1 h2) (fun h => S.neg_mem h) (fun {x y} h => mull x h)
    (fun {x y} h => mulr S h y)
  have h : rightSocleIdeal R ≤ T :=
    TwoSidedIdeal.span_le.2 (fun y hy => by simpa [T] using hy)
  have := h hx
  simpa [T] using this

theorem finLen {R : Type u} [Ring R] {s : R} (hs : s ∈ rightSocle R) :
    IsNoetherian Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ ({s} : Set R)) ∧
      IsArtinian Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ ({s} : Set R)) := by
  have hss : IsSemisimpleModule Rᵐᵒᵖ
      ↥(⨆ i ∈ {I : Submodule Rᵐᵒᵖ R | IsAtom I}, (id i : Submodule Rᵐᵒᵖ R)) := by
    refine isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (fun I hI => ?_)
    have : IsSimpleModule Rᵐᵒᵖ ↥I := isSimpleModule_iff_isAtom.2 hI
    exact (inferInstance : IsSemisimpleModule Rᵐᵒᵖ ↥I)
  have hle : Submodule.span Rᵐᵒᵖ ({s} : Set R) ≤
      ⨆ i ∈ {I : Submodule Rᵐᵒᵖ R | IsAtom I}, (id i : Submodule Rᵐᵒᵖ R) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have : rightSocle R =
        ⨆ i ∈ {I : Submodule Rᵐᵒᵖ R | IsAtom I}, (id i : Submodule Rᵐᵒᵖ R) := by
      unfold rightSocle
      rw [sSup_eq_iSup]; rfl
    rw [← this]; exact hs
  have h1 : IsSemisimpleModule Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ ({s} : Set R)) :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h2 : Module.Finite Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ ({s} : Set R)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span_singleton s)
  exact ⟨inferInstance, inferInstance⟩

theorem alg2 {R : Type u} [Ring R] (a G r : R) (hG : G = a * (G * r)) :
    ∀ j : ℕ, G = a ^ j * G * r ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc G = a ^ j * G * r ^ j := ih
      _ = a ^ j * (a * (G * r)) * r ^ j := by rw [← hG]
      _ = a ^ (j + 1) * G * r ^ (j + 1) := by rw [pow_succ, pow_succ']; simp only [mul_assoc]

theorem red2 {R : Type u} [Ring R]
    (hN : ∀ x : R, IsNilpotent x → x ∈ rightSocle R) (a r : R) (m : ℕ)
    (hG0 : a ^ (m + 1) = a * (a ^ (m + 1) * r))
    (hGS0 : a ^ (m + 1) ∈ rightSocle R) : a ∈ rightSocle R := by
  obtain ⟨G, hGe⟩ : ∃ G, G = a ^ (m + 1) := ⟨_, rfl⟩
  have hG : G = a * (G * r) := by rw [hGe]; exact hG0
  have hGS : G ∈ rightSocle R := by rw [hGe]; exact hGS0
  have hcomm : a * G = G * a := by rw [hGe, ← pow_succ', pow_succ]
  obtain ⟨hNoe, _⟩ := finLen hGS
  have hMa : ∀ x ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R),
      lm a x ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R) := by
    intro x hx
    obtain ⟨t, rfl⟩ := (memspan G x).1 hx
    refine (memspan G _).2 ⟨a * t, ?_⟩
    show a * (G * t) = G * (a * t)
    rw [← mul_assoc, hcomm, mul_assoc]
  have surj : Function.Surjective ((lm a).restrict hMa) := by
    rintro ⟨y, hy⟩
    obtain ⟨t, rfl⟩ := (memspan G y).1 hy
    refine ⟨⟨G * (r * t), (memspan G _).2 ⟨r * t, rfl⟩⟩, Subtype.ext ?_⟩
    show a * (G * (r * t)) = G * t
    calc a * (G * (r * t)) = (a * (G * r)) * t := by simp only [mul_assoc]
      _ = G * t := by rw [← hG]
  have inj := IsNoetherian.injective_of_surjective_endomorphism _ surj
  have hinj1 : ∀ y ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R), a * y = 0 → y = 0 := by
    intro y hy h0
    have h3 : (lm a).restrict hMa ⟨y, hy⟩ = (lm a).restrict hMa 0 := by
      rw [map_zero]; exact Subtype.ext h0
    have h4 := inj h3
    exact congrArg Subtype.val h4
  have hinjk : ∀ j : ℕ, ∀ y ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R), a ^ j * y = 0 → y = 0 := by
    intro j
    induction j with
    | zero => intro y _ h; simpa using h
    | succ j ih =>
      intro y hy h
      rw [pow_succ, mul_assoc] at h
      exact hinj1 y hy (ih (a * y) (hMa y hy) h)
  have hGinj : ∀ y ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R), G * y = 0 → y = 0 := by
    intro y hy h
    rw [hGe] at h
    exact hinjk (m + 1) y hy h
  have hit := alg2 a G r hG (m + 1)
  rw [← hGe] at hit
  obtain ⟨q, hq⟩ : ∃ q, q = r ^ (m + 1) := ⟨_, rfl⟩
  rw [← hq] at hit
  have hGM : G ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R) := Submodule.subset_span rfl
  have hfM : G * q ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R) := (memspan G _).2 ⟨q, rfl⟩
  have hGf : G * (G * q) = G := by rw [← mul_assoc]; exact hit.symm
  have hff : (G * q) * (G * q) = G * q := by
    have hm := sub_mem (mulr _ hfM (G * q)) hfM
    have := hGinj _ hm (by rw [mul_sub, ← mul_assoc, hGf, hGf, sub_self])
    exact sub_eq_zero.1 this
  have hfG : (G * q) * G = G := by
    have hm := sub_mem hGM (mulr _ hfM G)
    have := hGinj _ hm (by rw [mul_sub, ← mul_assoc, hGf, sub_self])
    exact (sub_eq_zero.1 this).symm
  have haf : a * (G * q) = (G * q) * a * (G * q) := by
    have h5 : (G * q) * a * (G * q) ∈ Submodule.span Rᵐᵒᵖ ({G} : Set R) := by
      rw [mul_assoc]; exact mulr _ hfM _
    have hm := sub_mem (hMa _ hfM) h5
    have := hGinj _ hm (by
      show G * (a * (G * q) - (G * q) * a * (G * q)) = 0
      rw [mul_sub, ← mul_assoc G (G * q * a), ← mul_assoc G (G * q), hGf, mul_assoc, sub_self])
    exact sub_eq_zero.1 this
  have hnil : IsNilpotent (a - (G * q) * a) :=
    alg a (G * q) m hff haf (by rw [← hGe]; exact hfG)
  have hb := hN _ hnil
  have hfa : (G * q) * a ∈ rightSocle R := mulr _ (mulr _ hGS q) a
  have := (rightSocle R).add_mem hb hfa
  simpa using this

theorem red {R : Type u} [Ring R]
    (hN : ∀ x : R, IsNilpotent x → x ∈ rightSocle R) (a : R)
    (ha : a * a ∈ rightSocle R) : a ∈ rightSocle R := by
  obtain ⟨_, hArt⟩ := finLen ha
  have hPanti : ∀ k : ℕ, Submodule.span Rᵐᵒᵖ ({a ^ (k + 1 + 2)} : Set R) ≤
      Submodule.span Rᵐᵒᵖ ({a ^ (k + 2)} : Set R) := by
    intro k
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (memspan _ _).2 ⟨a, pow_succ a (k + 2)⟩
  have hPN : ∀ k : ℕ, a ^ (k + 2) ∈ Submodule.span Rᵐᵒᵖ ({a * a} : Set R) := by
    intro k
    exact (memspan _ _).2 ⟨a ^ k, by rw [add_comm, pow_add, pow_two]⟩
  let Q : ℕ →o (Submodule Rᵐᵒᵖ ↥(Submodule.span Rᵐᵒᵖ ({a * a} : Set R)))ᵒᵈ :=
    ⟨fun k => OrderDual.toDual ((Submodule.span Rᵐᵒᵖ ({a ^ (k + 2)} : Set R)).comap
      (Submodule.span Rᵐᵒᵖ ({a * a} : Set R)).subtype),
      monotone_nat_of_le_succ (fun k => Submodule.comap_mono (hPanti k))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes Q
  have h := hn (n + 1) (Nat.le_succ n)
  have h' : (Submodule.span Rᵐᵒᵖ ({a ^ (n + 2)} : Set R)).comap
      (Submodule.span Rᵐᵒᵖ ({a * a} : Set R)).subtype =
      (Submodule.span Rᵐᵒᵖ ({a ^ (n + 1 + 2)} : Set R)).comap
      (Submodule.span Rᵐᵒᵖ ({a * a} : Set R)).subtype := congrArg OrderDual.ofDual h
  have hmem : (⟨a ^ (n + 2), hPN n⟩ : ↥(Submodule.span Rᵐᵒᵖ ({a * a} : Set R))) ∈
      (Submodule.span Rᵐᵒᵖ ({a ^ (n + 2)} : Set R)).comap
      (Submodule.span Rᵐᵒᵖ ({a * a} : Set R)).subtype := by
    rw [Submodule.mem_comap]
    exact Submodule.subset_span rfl
  rw [h', Submodule.mem_comap] at hmem
  obtain ⟨r, hr⟩ := (memspan _ _).1 hmem
  have hr' : a ^ (n + 1 + 1) = a * (a ^ (n + 1 + 1) * r) := by
    have e : a ^ (n + 1 + 2) = a * a ^ (n + 1 + 1) := pow_succ' a (n + 1 + 1)
    rw [← mul_assoc, ← e]
    exact hr
  have hGS : a ^ (n + 1 + 1) ∈ rightSocle R := by
    have : a ^ (n + 1 + 1) = a * a * a ^ n := by
      rw [show n + 1 + 1 = 2 + n by ring, pow_add, pow_two]
    rw [this]; exact mulr _ ha _
  exact red2 hN a r (n + 1) hr' hGS

theorem aux.{v} : ∀ (R : Type v) [Ring R],
    (∀ x : R, IsNilpotent x → x ∈ rightSocle R) →
    IsAbelianRing (rightSocleIdeal R).ringCon.Quotient := by
  intro R _ hN
  have hred : ∀ q : (rightSocleIdeal R).ringCon.Quotient, q * q = 0 → q = 0 := by
    intro q hq
    induction q using Quotient.inductionOn' with
    | h a =>
      have h1 : (((a * a : R)) : (rightSocleIdeal R).ringCon.Quotient) =
          ((0 : R) : (rightSocleIdeal R).ringCon.Quotient) := hq
      have h2 : a * a ∈ rightSocleIdeal R :=
        (TwoSidedIdeal.mem_iff _ _).2 ((RingCon.eq _).1 h1)
      have h3 := red hN a (idealSub h2)
      have h4 : a ∈ rightSocleIdeal R := TwoSidedIdeal.subset_span h3
      exact (RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1 h4)
  intro e he x
  have z (a b : (rightSocleIdeal R).ringCon.Quotient) (h : b * a = 0) :
      a * x * b = 0 := by
    apply hred
    rw [mul_assoc, ← mul_assoc b, ← mul_assoc b, h, zero_mul, zero_mul, mul_zero]
  have he' : e * e = e := he
  have y1 := z e (1 - e) (by rw [sub_mul, one_mul, he', sub_self])
  have y2 := z (1 - e) e (by rw [mul_sub, mul_one, he', sub_self])
  rw [mul_sub, mul_one, sub_eq_zero] at y1
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at y2
  rw [y1, y2]

end OMA.W233

theorem OMA.solution : type_of% @OMA.S_mo_291485.main := OMA.W233.aux
