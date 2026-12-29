import OMAStatements.S_mo_134596
import Mathlib

/-!
# Formal smoothness fails to descend along formally smooth fpqc morphisms

Source: https://mathoverflow.net/questions/134596
Formal statement by @Toolbloxindex. Disproof by @Cameron-Lyons.

Use monomial quotients A and B over a two-element field. The exponents in P
are nonnegative rational step functions. Those in Q can oscillate as they
approach a rational cut from below. A linear map into the reals records
oscillation in a way that forces irrational values at every later point.

Kill a monomial if its exponent reaches 1 arbitrarily close to a cut from
the left and stays positive from there on. In Q such an exponent splits
into two killed exponents by alternating intervals. In P the constant
exponent 1 is killed and cannot split. This gives the lifting properties
upstairs and the obstructed lift downstairs.

For flatness, group the terms of a tensor by degree modulo differences
of P. Within one degree all terms admit a common lower exponent. The
trimming lemma clears the resulting coefficient by passing to a still
lower exponent. We use the same decomposition in degree zero to check
faithfulness. All affine lifting squares are treated in the final section.
-/
noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u

/-! ## The linear map that detects a left singularity -/

def LeftGood {α : Type*} (v : ℚ → α) : Prop :=
  ∀ x : ℚ, ∃ b : ℚ, b < x ∧ ∃ c, ∀ t, b < t → t < x → v t = c

def RightGood {α : Type*} (v : ℚ → α) : Prop :=
  ∀ x : ℚ, ∃ b : ℚ, x < b ∧ ∀ t, x ≤ t → t < b → v t = v x

theorem LeftGood.comp₂ {α β γ : Type*} {v : ℚ → α} {w : ℚ → β}
    (hv : LeftGood v) (hw : LeftGood w) (f : α → β → γ) :
    LeftGood (fun t ↦ f (v t) (w t)) := by
  intro x
  obtain ⟨a,ha,c,hc⟩ := hv x
  obtain ⟨b,hb,d,hd⟩ := hw x
  exact ⟨max a b, max_lt ha hb, f c d, fun t ht h ↦ by
    dsimp only
    rw [hc t (max_lt_iff.mp ht).1 h, hd t (max_lt_iff.mp ht).2 h]⟩

theorem RightGood.comp₂ {α β γ : Type*} {v : ℚ → α} {w : ℚ → β}
    (hv : RightGood v) (hw : RightGood w) (f : α → β → γ) :
    RightGood (fun t ↦ f (v t) (w t)) := by
  intro x
  obtain ⟨a,ha,hc⟩ := hv x
  obtain ⟨b,hb,hd⟩ := hw x
  exact ⟨min a b, lt_min ha hb, fun t ht h ↦ by
    dsimp only
    rw [hc t ht (lt_min_iff.mp h).1, hd t ht (lt_min_iff.mp h).2]⟩

def regular : Submodule ℚ (ℚ → ℚ) where
  carrier := {v | LeftGood v}
  zero_mem' := fun x ↦ ⟨x-1, by linarith, 0, fun _ _ _ ↦ rfl⟩
  add_mem' := fun {_ _} hv hw ↦ LeftGood.comp₂ hv hw (· + ·)
  smul_mem' := fun c _ hv ↦ LeftGood.comp₂ hv hv (fun a _ ↦ c * a)

abbrev TagSpace := ℚ × ((ℚ → ℚ) ⧸ regular)

open Cardinal in
theorem tagSpace_embedding : ∃ l : TagSpace →ₗ[ℚ] ℝ, Function.Injective l := by
  apply rank_le_iff_exists_linearMap.mp
  rw [Real.rank_rat_real]
  refine (rank_le_card ℚ _).trans ?_
  unfold TagSpace
  rw [mk_prod, lift_id, lift_id, mk_eq_aleph0 ℚ]
  apply mul_le_of_le aleph0_le_continuum aleph0_le_continuum
  refine (mk_le_of_surjective regular.mkQ_surjective).trans ?_
  rw [mk_arrow, lift_id, mk_eq_aleph0 ℚ, aleph0_power_aleph0]

def code : TagSpace →ₗ[ℚ] ℝ := tagSpace_embedding.choose

theorem code_inj : Function.Injective code := tagSpace_embedding.choose_spec

def tag (v : ℚ → ℚ) : ℝ := code (0, regular.mkQ v) / code (1, 0)

theorem tag_add (v w : ℚ → ℚ) : tag (v+w) = tag v + tag w := by
  unfold tag
  rw [map_add, ← add_div, ← map_add code]
  simp only [Prod.mk_add_mk, add_zero]

theorem tag_smul (a : ℚ) (v : ℚ → ℚ) : tag (a • v) = (a : ℝ) * tag v := by
  unfold tag
  rw [map_smul, ← mul_div_assoc]
  have h : ((0, a • regular.mkQ v) : TagSpace) = a • (0, regular.mkQ v) := by simp
  rw [h, map_smul, Rat.smul_def]

theorem tag_zero {v : ℚ → ℚ} (h : LeftGood v) : tag v = 0 := by
  have e : regular.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero regular).mpr h
  unfold tag
  rw [e]
  change code 0 / _ = 0
  rw [map_zero, zero_div]

theorem tag_rat {v : ℚ → ℚ} {a : ℚ} (h : tag v = (a : ℝ)) : LeftGood v := by
  have hn : code (1, 0) ≠ 0 := fun hz ↦ by
    have hh := congrArg Prod.fst (code_inj (hz.trans (map_zero code).symm))
    exact one_ne_zero (show (1:ℚ) = 0 from hh)
  have hh := (div_eq_iff hn).mp h
  rw [← Rat.smul_def, ← map_smul] at hh
  have he := congrArg Prod.snd (code_inj hh)
  change v ∈ regular
  apply (Submodule.Quotient.mk_eq_zero regular).mp
  simpa [Submodule.mkQ_apply] using he

def cut (v : ℚ → ℚ) (x t : ℚ) : ℚ := if t < x then v t else 0

theorem left_cut {v : ℚ → ℚ} (h : LeftGood v) (x : ℚ) : LeftGood (cut v x) := by
  intro y
  by_cases hy : y ≤ x
  · obtain ⟨b,hb,c,hc⟩ := h y
    exact ⟨b,hb,c,fun t ht hty ↦ by rw [cut, if_pos (hty.trans_le hy), hc t ht hty]⟩
  · exact ⟨x,lt_of_not_ge hy,0,fun t ht _ ↦ by rw [cut, if_neg (not_lt.mpr ht.le)]⟩

def mark (v : ℚ → ℚ) (t : ℚ) : ℝ := (v t : ℝ) + tag (cut v t)

theorem mark_add (v w : ℚ → ℚ) : mark (v+w) = mark v + mark w := by
  ext t
  have hh : cut (v+w) t = cut v t + cut w t := by
    ext y
    simp only [cut,Pi.add_apply]
    split <;> simp
  simp only [mark, hh, tag_add, Pi.add_apply, Rat.cast_add]
  ring

theorem mark_smul (a : ℚ) (v : ℚ → ℚ) :
    mark (a • v) = fun t ↦ (a : ℝ) * mark v t := by
  ext t
  have hh : cut (a • v) t = a • cut v t := by
    ext y
    simp only [cut,Pi.smul_apply]
    split <;> simp
  simp only [mark, hh, tag_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_add]

theorem mark_reg {v : ℚ → ℚ} (h : LeftGood v) (t : ℚ) :
    mark v t = (v t : ℝ) := by
  rw [mark, tag_zero (left_cut h t), add_zero]

theorem mark_prev {v : ℚ → ℚ} {x : ℚ} {a : ℚ} (h : mark v x = (a : ℝ)) :
    ∀ t, t < x → mark v t = (v t : ℝ) := by
  have hcut : LeftGood (cut v x) := by
    apply tag_rat (a := a-v x)
    rw [Rat.cast_sub]
    exact eq_sub_of_add_eq' h
  intro t ht
  have he : cut (cut v x) t = cut v t := by
    ext s
    by_cases hs : s < t
    · simp [cut, hs, hs.trans ht]
    · simp [cut, hs]
  rw [mark, ← he, tag_zero (left_cut hcut t), add_zero]

theorem mark_left {v : ℚ → ℚ} {x a : ℚ} (h : mark v x = (a : ℝ)) :
    ∃ b : ℚ, b < x ∧ ∃ c, ∀ t, b < t → t < x → mark v t = c := by
  have hcut : LeftGood (cut v x) := by
    apply tag_rat (a := a-v x)
    rw [Rat.cast_sub]
    exact eq_sub_of_add_eq' h
  obtain ⟨b,hb,c,hc⟩ := hcut x
  exact ⟨b,hb,c,fun t ht htx ↦ by
    rw [mark_prev h t htx, ← hc t ht htx, cut, if_pos htx]⟩

abbrev Path := ℚ → ℝ

theorem range₂ {v w : Path} (hv : (Set.range v).Finite) (hw : (Set.range w).Finite)
    (f : ℝ → ℝ → ℝ) : (Set.range fun t ↦ f (v t) (w t)).Finite :=
  (hv.image2 f hw).subset (by rintro _ ⟨t,rfl⟩; exact ⟨_,⟨t,rfl⟩,_,⟨t,rfl⟩,rfl⟩)

structure Step (p : Path) : Prop where
  left : LeftGood p
  right : RightGood p
  fin : (Set.range p).Finite
  rat : ∀ t, ∃ r : ℚ, p t = (r : ℝ)

structure Wide (q : Path) : Prop where
  right : RightGood q
  fin : (Set.range q).Finite
  marked : ∃ v, q = mark v

theorem Step.wide {f : Path} (h : Step f) : Wide f := by
  choose v hv using h.rat
  have hl : LeftGood v := by
    intro x
    obtain ⟨b,hb,c,hc⟩ := h.left x
    obtain ⟨s,hbs,hsx⟩ := exists_between hb
    refine ⟨b,hb,v s,fun t ht htx ↦ ?_⟩
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [← hv, ← hv, hc t ht htx, hc s hbs hsx]
  exact ⟨h.right,h.fin,v,funext fun t ↦ (hv t).trans (mark_reg hl t).symm⟩

theorem Step.const {c : ℝ} (h : ∃ a : ℚ, c = (a : ℝ)) : Step (fun _ ↦ c) :=
  ⟨fun x ↦ ⟨x-1,by linarith,c,fun _ _ _ ↦ rfl⟩,
   fun x ↦ ⟨x+1,by linarith,fun _ _ _ ↦ rfl⟩,
   (Set.finite_singleton c).subset (by rintro _ ⟨_, rfl⟩; rfl),
   fun _ ↦ h⟩

theorem Step.zero : Step 0 := Step.const (c:=0) ⟨0, by simp⟩
theorem Step.one : Step 1 := Step.const (c:=1) ⟨1, by simp⟩

theorem Step.apply₂ {p q : Path} (hp : Step p) (hq : Step q) (f : ℝ → ℝ → ℝ)
    (hf : ∀ a b : ℚ, ∃ c : ℚ, f a b = (c : ℝ)) : Step (fun t ↦ f (p t) (q t)) := by
  refine ⟨hp.left.comp₂ hq.left f, hp.right.comp₂ hq.right f, range₂ hp.fin hq.fin f, ?_⟩
  intro t
  obtain ⟨a,ha⟩ := hp.rat t
  obtain ⟨b,hb⟩ := hq.rat t
  rw [ha,hb]
  exact hf a b

theorem Step.add {p q : Path} (hp : Step p) (hq : Step q) : Step (p+q) :=
  hp.apply₂ hq (·+·) (fun a b ↦ ⟨a+b, by simp⟩)

theorem Step.sub {p q : Path} (hp : Step p) (hq : Step q) : Step (p-q) :=
  hp.apply₂ hq (·-·) (fun a b ↦ ⟨a-b, by simp⟩)

theorem Step.supremum {p q : Path} (hp : Step p) (hq : Step q) : Step (p ⊔ q) :=
  hp.apply₂ hq (fun a b ↦ Max.max a b) (fun a b ↦ ⟨Max.max a b, by simp⟩)

theorem Wide.add {p q : Path} (hp : Wide p) (hq : Wide q) : Wide (p+q) := by
  obtain ⟨v,rfl⟩ := hp.marked
  obtain ⟨w,rfl⟩ := hq.marked
  exact ⟨hp.right.comp₂ hq.right (·+·),range₂ hp.fin hq.fin (·+·),v+w,(mark_add v w).symm⟩

theorem Wide.smul {q : Path} (hq : Wide q) (a : ℚ) :
    Wide (fun t ↦ (a : ℝ)*q t) := by
  obtain ⟨v,rfl⟩ := hq.marked
  exact ⟨hq.right.comp₂ hq.right (fun x _ ↦ a*x),
    range₂ hq.fin hq.fin (fun x _ ↦ a*x),a • v,(mark_smul a v).symm⟩

theorem Wide.sub {p q : Path} (hp : Wide p) (hq : Wide q) : Wide (p-q) := by
  have h := hp.add (hq.smul (-1))
  simpa [sub_eq_add_neg, Pi.neg_def] using h

theorem Step.splice {p q : Path} (hp : Step p) (hq : Step q) (x : ℚ) :
    Step (fun t ↦ if t < x then p t else q t) := by
  constructor
  · intro y
    by_cases h : y ≤ x
    · obtain ⟨b,hb,c,hc⟩ := hp.left y
      exact ⟨b,hb,c,fun t ht hty ↦ (if_pos (hty.trans_le h)).trans (hc t ht hty)⟩
    · obtain ⟨b,hb,c,hc⟩ := hq.left y
      exact ⟨max b x,max_lt hb (not_le.mp h),c,fun t ht hty ↦
        (if_neg (not_lt.mpr ((max_lt_iff.mp ht).2.le))).trans (hc t (max_lt_iff.mp ht).1 hty)⟩
  · intro y
    by_cases h : y < x
    · obtain ⟨b,hb,hc⟩ := hp.right y
      refine ⟨min b x,lt_min hb h,fun t ht hty ↦ ?_⟩
      simp only [if_pos (lt_min_iff.mp hty).2,if_pos h,hc t ht (lt_min_iff.mp hty).1]
    · obtain ⟨b,hb,hc⟩ := hq.right y
      exact ⟨b,hb,fun t ht hty ↦ by
        simp only [if_neg (not_lt.mpr ((not_lt.mp h).trans ht)), if_neg h, hc t ht hty]⟩
  · apply (hp.fin.union hq.fin).subset
    rintro _ ⟨t,rfl⟩
    dsimp only
    split
    · exact Or.inl ⟨t,rfl⟩
    · exact Or.inr ⟨t,rfl⟩
  · intro t
    split
    · exact hp.rat t
    · exact hq.rat t

def Peak (q : Path) (x : ℚ) : Prop :=
  (∀ b : ℚ, b < x → ∃ t : ℚ, b < t ∧ t < x ∧ 1 ≤ q t) ∧
    ∀ t : ℚ, x ≤ t → 0 < q t

def Bad (q : Path) : Prop := ∃ x, Peak q x

theorem Bad.mono {q p : Path} (h : Bad q) (hp : q ≤ p) : Bad p := by
  obtain ⟨x,hx,hx'⟩ := h
  refine ⟨x,fun b hb ↦ ?_,fun t ht ↦ (hx' t ht).trans_le (hp t)⟩
  obtain ⟨t,ht,h',hn⟩ := hx b hb
  exact ⟨t,ht,h',hn.trans (hp t)⟩

theorem one_bad : Bad 1 := by
  refine ⟨0,fun b hb ↦ ?_,fun t _ ↦ one_pos⟩
  obtain ⟨t,ht,h'⟩ := exists_between hb
  exact ⟨t,ht,h',le_rfl⟩

theorem peak_overlap {p q : Path} (hp : Step p) (hq : Step q)
    {x y : ℚ} (px : Peak p x) (qy : Peak q y) (hxy : x ≤ y) :
    ∃ t, 1 < p t + q t := by
  rcases hxy.eq_or_lt with rfl|hlt
  · obtain ⟨b,hb,c,hc⟩ := hp.left x
    obtain ⟨d,hd,e,he⟩ := hq.left x
    obtain ⟨u,hu,hux,hu'⟩ := px.1 b hb
    obtain ⟨v,hv,hvx,hv'⟩ := qy.1 d hd
    obtain ⟨t,ht,htx⟩ := exists_between (max_lt hb hd)
    rw [hc u hu hux] at hu'
    rw [he v hv hvx] at hv'
    exact ⟨t, by rw [hc t (max_lt_iff.mp ht).1 htx,he t (max_lt_iff.mp ht).2 htx]; linarith⟩
  · obtain ⟨t,ht,_,hh⟩ := qy.1 x hlt
    exact ⟨t,by linarith [px.2 t ht.le]⟩

theorem cannot_split_one {p q : Path} (hp : Step p) (hq : Step q)
    (bp : Bad p) (bq : Bad q) : p + q ≠ 1 := by
  obtain ⟨x,hx⟩ := bp
  obtain ⟨y,hy⟩ := bq
  intro he
  rcases le_total x y with h|h
  · obtain ⟨t,ht⟩ := peak_overlap hp hq hx hy h
    exact (ne_of_lt ht) (congrFun he.symm t)
  · obtain ⟨t,ht⟩ := peak_overlap hq hp hy hx h
    rw [add_comm] at he
    exact (ne_of_lt ht) (congrFun he.symm t)

theorem tiny {q : Path} (hf : (Set.range q).Finite) :
    ∃ e : ℝ, 0 < e ∧ ∀ t, 0 < q t → e ≤ q t := by
  let S := insert (1:ℝ) (Set.range q ∩ Set.Ioi (0:ℝ))
  have hS : S.Finite := (hf.inter_of_left _).insert _
  obtain ⟨e,he,hem⟩ := Set.exists_min_image S id hS ⟨1,Set.mem_insert _ _⟩
  refine ⟨e,?_,fun t ht ↦ hem (q t) (Set.mem_insert_of_mem _ ⟨⟨t,rfl⟩,ht⟩)⟩
  rcases he with he|he
  · rw [he]
    exact one_pos
  · exact he.2

/-- A peak of a sum has a positive left neighborhood if the second term has no peak. -/
theorem pre_trim {p q : Path} (hp : Step p) (hq : Wide q) (hq0 : 0 ≤ q) (hn : ¬Bad q)
    {x : ℚ} (hs : Peak (p+q) x) :
    ∃ b : ℚ, b < x ∧ ∀ t, b < t → 0 < p t + q t := by
  obtain ⟨b,hb,c,hc⟩ := hp.left x
  obtain ⟨v,rfl⟩ := hq.marked
  by_cases h : ∃ a : ℚ, mark v x = (a : ℝ)
  · obtain ⟨a,ha⟩ := h
    obtain ⟨d,hd,e,he⟩ := mark_left ha
    obtain ⟨s,hsb,hsx,hss⟩ := hs.1 _ (max_lt hb hd)
    rw [Pi.add_apply,hc s (max_lt_iff.mp hsb).1 hsx,he s (max_lt_iff.mp hsb).2 hsx] at hss
    refine ⟨max b d,max_lt hb hd,fun t ht ↦ ?_⟩
    rcases lt_or_ge t x with htx|htx
    · rw [hc t (max_lt_iff.mp ht).1 htx, he t (max_lt_iff.mp ht).2 htx]
      exact zero_lt_one.trans_le hss
    · exact hs.2 t htx
  · have hpos : ∀ t, x ≤ t → mark v t ≠ 0 := by
      intro t hxt h0
      rcases hxt.eq_or_lt with rfl|hxt
      · exact h ⟨0,by simpa using h0⟩
      · exact h ⟨v x,mark_prev (a:=0) (by simpa using h0) _ hxt⟩
    have hfail : ¬∀ d : ℚ, d < x → ∃ t : ℚ, d < t ∧ t < x ∧ 1 ≤ mark v t :=
      fun hpeak ↦ hn ⟨x,hpeak,fun t ht ↦ lt_of_le_of_ne (hq0 t) (hpos t ht).symm⟩
    push Not at hfail
    obtain ⟨d,hd,he⟩ := hfail
    obtain ⟨s,hsb,hsx,hss⟩ := hs.1 _ (max_lt hb hd)
    rw [Pi.add_apply,hc s (max_lt_iff.mp hsb).1 hsx] at hss
    have hcs : 0 < c := by linarith [he s (max_lt_iff.mp hsb).2 hsx]
    refine ⟨b,hb,fun t ht ↦ ?_⟩
    rcases lt_or_ge t x with htx|htx
    · rw [hc t ht htx]
      exact add_pos_of_pos_of_nonneg hcs (hq0 t)
    · exact hs.2 t htx

theorem trim {p q : Path} (hp : Step p) (hp0 : 0 ≤ p) (hq : Wide q) (hq0 : 0 ≤ q)
    (hn : ¬Bad q) (hs : Bad (p+q)) :
    ∃ r : Path, Step r ∧ 0 ≤ r ∧ r ≤ q ∧ Bad (p+r) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨b,hb,hpos⟩ := pre_trim hp hq hq0 hn hx
  obtain ⟨t,hbt,_,hh⟩ := hx.1 b hb
  rw [Pi.add_apply] at hh
  obtain ⟨u₀,hu₀,h₀⟩ := hp.right t
  obtain ⟨u₁,hu₁,h₁⟩ := hq.right t
  let u := min u₀ u₁
  have htu : t < u := lt_min hu₀ hu₁
  obtain ⟨e,he,he'⟩ := tiny hq.fin
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn he
  let g : Path := fun z ↦ if p z = 0 then (δ : ℝ) else 0
  have hg : Step g := by
    refine hp.apply₂ hp (fun a _ ↦ if a = 0 then (δ:ℝ) else 0) ?_
    intro a _
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0,by simp⟩
  let m := max 0 (1-p t)
  have hm : Step (fun _ ↦ m) := by
    obtain ⟨v,hv⟩ := hp.rat t
    exact Step.const ⟨max 0 (1-v),by simp [m,hv]⟩
  let r : Path := fun z ↦ if z < t then 0 else if z < u then m else g z
  refine ⟨r,Step.zero.splice (hm.splice hg u) t,?_,?_,u,?_,?_⟩
  · intro z
    change (0:ℝ) ≤ r z
    unfold r g m
    split_ifs <;> first | exact le_rfl | exact hδ.le | exact le_max_left _ _
  · intro z
    change r z ≤ q z
    dsimp only [r]
    split
    · exact hq0 z
    next hz =>
      split
      next hzu =>
        rw [h₁ z (not_lt.mp hz) (lt_min_iff.mp hzu).2]
        exact max_le (hq0 t) (by linarith)
      next _ =>
        unfold g
        split
        next hpz =>
          have hzz := hpos z (hbt.trans_le (not_lt.mp hz))
          rw [hpz,zero_add] at hzz
          exact hδ'.le.trans (he' z hzz)
        next _ => exact hq0 z
  · intro a ha
    obtain ⟨z,hz,hzu⟩ := exists_between (max_lt ha htu)
    obtain ⟨haz,htz⟩ := max_lt_iff.mp hz
    refine ⟨z,haz,hzu,?_⟩
    simp only [Pi.add_apply,r,if_neg (not_lt.mpr htz.le),if_pos hzu,
      h₀ z htz.le (lt_min_iff.mp hzu).1]
    linarith [show 1-p t ≤ m from le_max_right _ _]
  · intro z hz
    have htz := htu.trans_le hz
    simp only [Pi.add_apply,r,if_neg (not_lt.mpr htz.le),if_neg (not_lt.mpr hz),g]
    split
    next h => simpa [h] using hδ
    next h => exact (add_zero (p z)).symm ▸ lt_of_le_of_ne (hp0 z) (Ne.symm h)

end SmoothDescent
end

noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u

/-! ## Oscillations give an idempotent ideal -/

structure Blocks (q : Path) (x : ℚ) where
  a : ℕ → ℚ
  b : ℕ → ℚ
  ab : ∀ n, a n < b n
  bx : ∀ n, b n < x
  sep : ∀ n, b n < a (n+1)
  high : ∀ n t, a n ≤ t → t ≤ b n → 1 ≤ q t
  cofinal : ∀ y < x, ∃ n, y < a n

theorem make_blocks {q : Path} {x : ℚ} (hq : Wide q) (hx : Peak q x) :
    Nonempty (Blocks q x) := by
  have step : ∀ (n : ℕ) (y : Set.Iio x), ∃ (s : ℚ) (z : Set.Iio x),
      y.1 < s ∧ s < z.1 ∧ x - 1 / ((n:ℚ)+1) < s ∧
        ∀ t, s ≤ t → t ≤ z.1 → 1 ≤ q t := by
    intro n y
    have hh : x - 1 / ((n:ℚ)+1) < x := sub_lt_self _ (by positivity)
    obtain ⟨s,hs,hsx,hqs⟩ := hx.1 _ (max_lt y.2 hh)
    obtain ⟨c,hc,hqc⟩ := hq.right s
    obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hsx hc)
    obtain ⟨hzx,hzc⟩ := lt_min_iff.mp hz'
    exact ⟨s,⟨z,hzx⟩,(max_lt_iff.mp hs).1,hz,(max_lt_iff.mp hs).2,
      fun t ht ht' ↦ by rw [hqc t ht (lt_of_le_of_lt ht' hzc)]; exact hqs⟩
  choose s z h using step
  let y : ℕ → Set.Iio x := Nat.rec ⟨x-1,by change x-1 < x; linarith⟩ (fun n t ↦ z n t)
  refine ⟨⟨fun n ↦ s n (y n),fun n ↦ (y (n+1)).1,fun n ↦ (h n (y n)).2.1,
    fun n ↦ (y (n+1)).2,fun n ↦ (h (n+1) (y (n+1))).1,fun n ↦ (h n (y n)).2.2.2,?_⟩⟩
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
  exact ⟨n,lt_trans (by linarith : t < x - 1 / ((n:ℚ)+1)) (h n (y n)).2.2.1⟩

variable {q : Path} {x : ℚ}

def Blocks.signal (u : Blocks q x) (t : ℚ) : ℚ :=
  if ∃ i, u.a i ≤ t ∧ t < u.b i then 1 else 0

theorem Blocks.ordered (u : Blocks q x) {i j : ℕ} (h : i < j) : u.b i < u.a j := by
  have ha : StrictMono u.a := strictMono_nat_of_lt_succ fun n ↦ (u.ab n).trans (u.sep n)
  exact (u.sep i).trans_le (ha.monotone h)

theorem Blocks.on (u : Blocks q x) (i : ℕ) : u.signal (u.a i) = 1 :=
  if_pos ⟨i,le_rfl,u.ab i⟩

theorem Blocks.off (u : Blocks q x) (i : ℕ) : u.signal (u.b i) = 0 := by
  apply if_neg
  rintro ⟨j,hl,hr⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (u.ordered h).not_ge hl
  · exact hr.ne (congrArg u.b h)
  · exact hr.not_ge ((u.ordered h).trans (u.ab i)).le

theorem Blocks.after (u : Blocks q x) {t : ℚ} (h : x ≤ t) : u.signal t = 0 := by
  apply if_neg
  rintro ⟨i,_,hi⟩
  exact hi.not_ge ((u.bx i).le.trans h)

theorem Blocks.left_near (u : Blocks q x) {t : ℚ} (ht : t < x) :
    ∃ s, s < t ∧ ∃ c, ∀ y, s < y → y < t → u.signal y = c := by
  have h : ∃ n, t ≤ u.b n := by
    obtain ⟨n,hn⟩ := u.cofinal t ht
    exact ⟨n,(hn.trans (u.ab n)).le⟩
  let n := Nat.find h
  have ht' : t ≤ u.b n := Nat.find_spec h
  rcases lt_or_ge (u.a n) t with ha|ha
  · exact ⟨_,ha,1,fun y h₁ h₂ ↦ if_pos ⟨n,h₁.le,h₂.trans_le ht'⟩⟩
  have lower : ∃ s, s < t ∧ ∀ i < n, u.b i ≤ s := by
    by_cases hn : n = 0
    · exact ⟨t-1, by linarith, fun i hi ↦ by omega⟩
    refine ⟨u.b (n-1), not_le.mp (Nat.find_min h (show n-1 < n by omega)), ?_⟩
    intro i hi
    rcases (show i ≤ n-1 by omega).eq_or_lt with he|he
    · rw [he]
    · exact ((u.ordered he).trans (u.ab _)).le
  obtain ⟨s,hs,hs'⟩ := lower
  refine ⟨s,hs,0,fun y h₁ h₂ ↦ ?_⟩
  apply if_neg
  rintro ⟨i,hi,hi'⟩
  rcases lt_trichotomy i n with l|e|r
  · exact h₁.not_ge (hi'.le.trans (hs' i l))
  · exact h₂.not_ge (ha.trans ((congrArg u.a e.symm).le.trans hi))
  · exact h₂.not_ge (ht'.trans ((u.ordered r).le.trans hi))

theorem Blocks.right (u : Blocks q x) : RightGood u.signal := by
  intro t
  by_cases ht : t < x
  · have h : ∃ n, t < u.b n := by
      obtain ⟨n,hn⟩ := u.cofinal t ht
      exact ⟨n,hn.trans (u.ab n)⟩
    let n := Nat.find h
    have ht' : t < u.b n := Nat.find_spec h
    rcases lt_or_ge t (u.a n) with ha|ha
    · have gap : ∀ y, t ≤ y → y < u.a n → u.signal y = 0 := by
        intro y h₁ h₂
        apply if_neg
        rintro ⟨i,hi,hi'⟩
        rcases lt_trichotomy i n with l|e|r
        · exact Nat.find_min h l (h₁.trans_lt hi')
        · exact h₂.not_ge ((congrArg u.a e.symm).le.trans hi)
        · exact h₂.not_ge (((u.ab n).trans (u.ordered r)).le.trans hi)
      exact ⟨_,ha,fun y h₁ h₂ ↦ (gap y h₁ h₂).trans (gap t le_rfl ha).symm⟩
    · exact ⟨_,ht',fun y h₁ h₂ ↦ by
        unfold signal
        rw [if_pos ⟨n,ha.trans h₁,h₂⟩,if_pos ⟨n,ha,ht'⟩]⟩
  · exact ⟨t+1,by linarith,fun y hy _ ↦
      (u.after ((not_lt.mp ht).trans hy)).trans (u.after (not_lt.mp ht)).symm⟩

theorem Blocks.tag_before (u : Blocks q x) {s : ℚ} (hs : s < x) :
    mark u.signal s = (u.signal s : ℝ) := by
  have hl : LeftGood (cut u.signal s) := by
    intro t
    rcases le_or_gt t s with ht|ht
    · obtain ⟨b,hb,c,hc⟩ := u.left_near (ht.trans_lt hs)
      exact ⟨_,hb,c,fun y h₁ h₂ ↦ by rw [cut,if_pos (h₂.trans_le ht),hc y h₁ h₂]⟩
    · exact ⟨s,ht,0,fun y h₁ _ ↦ by rw [cut,if_neg h₁.not_gt]⟩
  rw [mark,tag_zero hl,add_zero]

theorem Blocks.tag_after (u : Blocks q x) {s : ℚ} (hs : x ≤ s) :
    mark u.signal s = tag u.signal := by
  have he : cut u.signal s = u.signal := by
    ext t
    by_cases ht : t < s
    · rw [cut,if_pos ht]
    · rw [cut,if_neg ht,u.after (hs.trans (not_lt.mp ht))]
  rw [mark, he, u.after hs,Rat.cast_zero,zero_add]

theorem Blocks.wide (u : Blocks q x) : Wide (mark u.signal) := by
  refine ⟨?_,?_,u.signal,rfl⟩
  · intro t
    rcases lt_or_ge t x with h|h
    · obtain ⟨c,hc,hc'⟩ := u.right t
      exact ⟨min c x,lt_min hc h,fun y h₁ h₂ ↦ by
        rw [u.tag_before (lt_min_iff.mp h₂).2,u.tag_before h,hc' y h₁ (lt_min_iff.mp h₂).1]⟩
    · exact ⟨t+1,by linarith,fun y hy _ ↦ (u.tag_after (h.trans hy)).trans (u.tag_after h).symm⟩
  · refine (Set.finite_singleton (tag u.signal) |>.insert 0 |>.insert 1).subset ?_
    rintro _ ⟨t,rfl⟩
    by_cases ht : t < x
    · rw [u.tag_before ht,signal]
      split <;> simp
    · simp [u.tag_after (not_lt.mp ht)]

theorem split_peak (hq : Wide q) (hn : 0 ≤ q) (hb : Bad q) :
    ∃ g, Wide g ∧ 0 ≤ g ∧ g ≤ q ∧ Bad g ∧ Bad (q-g) := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨u⟩ := make_blocks hq hx
  obtain ⟨e,he,he'⟩ := tiny hq.fin
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn
    (show -tag u.signal < e-tag u.signal by linarith)
  let p : Path := fun t ↦ if t < x then 0 else (d : ℝ)
  have hp : Step p := Step.zero.splice (Step.const (c:=(d:ℝ)) ⟨d,rfl⟩) x
  let g := mark u.signal + p
  have hbefore : ∀ t, t < x → g t = (u.signal t : ℝ) := by
    intro t ht
    simp [g,p,ht,u.tag_before ht]
  have hafter : ∀ t, x ≤ t → 0 < g t ∧ g t < q t := by
    intro t ht
    have htq := he' t (hx.2 t ht)
    simp only [g,p,Pi.add_apply,if_neg (not_lt.mpr ht),u.tag_after ht]
    constructor <;> linarith
  have hbounds : ∀ t, 0 ≤ g t ∧ g t ≤ q t := by
    intro t
    rcases lt_or_ge t x with h|h
    · rw [hbefore t h, Blocks.signal]
      split
      next h =>
        obtain ⟨n,hn₁,hn₂⟩ := h
        rw [Rat.cast_one]
        exact ⟨zero_le_one,u.high n t hn₁ hn₂.le⟩
      next _ =>
        rw [Rat.cast_zero]
        exact ⟨le_rfl,hn t⟩
    · exact ⟨(hafter t h).1.le,(hafter t h).2.le⟩
  refine ⟨g,u.wide.add hp.wide,fun t ↦ (hbounds t).1,fun t ↦ (hbounds t).2,
    ⟨x,?_,fun t ht ↦ (hafter t ht).1⟩,x,?_,fun t ht ↦ sub_pos.mpr (hafter t ht).2⟩
  · intro b hb
    obtain ⟨n,hn⟩ := u.cofinal b hb
    have hax := (u.ab n).trans (u.bx n)
    exact ⟨_,hn,hax, by rw [hbefore _ hax,u.on,Rat.cast_one]⟩
  · intro b hb
    obtain ⟨n,hn⟩ := u.cofinal b hb
    refine ⟨_,hn.trans (u.ab n),u.bx n,?_⟩
    rw [Pi.sub_apply,hbefore _ (u.bx n),u.off,Rat.cast_zero,sub_zero]
    exact u.high n _ (u.ab n).le le_rfl

end SmoothDescent
end

noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u

/-! ## Passing from functions to the exponents of monomials -/

def small : AddSubmonoid Path where
  carrier := {p | Step p ∧ 0 ≤ p}
  zero_mem' := ⟨Step.zero,le_rfl⟩
  add_mem' := fun {_ _} a b ↦ ⟨a.1.add b.1,add_nonneg a.2 b.2⟩

def large : AddSubmonoid Path where
  carrier := {q | Wide q ∧ 0 ≤ q}
  zero_mem' := ⟨Step.zero.wide,le_rfl⟩
  add_mem' := fun {_ _} a b ↦ ⟨a.1.add b.1,add_nonneg a.2 b.2⟩

abbrev P := ↥small
abbrev Q := ↥large

def inc : P →+ Q where
  toFun p := ⟨p.val,p.property.1.wide,p.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inc_inj : Function.Injective inc :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : Q ↦ z.val) h)

def I (p : P) : Prop := Bad p.val
def J (q : Q) : Prop := Bad q.val

theorem I_up {p : P} (h : I p) (r : P) : I (p+r) :=
  Bad.mono h (le_add_of_nonneg_right r.property.2)
theorem J_up {q : Q} (h : J q) (r : Q) : J (q+r) :=
  Bad.mono h (le_add_of_nonneg_right r.property.2)

theorem notJ0 : ¬J 0 := by
  rintro ⟨x,hx⟩
  exact lt_irrefl (0:ℝ) (hx.2 x le_rfl)

def distinguished : P := ⟨1,Step.one, fun _ ↦ zero_le_one⟩

theorem distinguished_mem : I distinguished := one_bad

theorem distinguished_unsplit {p r : P} (hp : I p) (hr : I r) :
    p + r ≠ distinguished :=
  fun h ↦ cannot_split_one p.property.1 r.property.1 hp hr (congrArg Subtype.val h)

theorem J_split {q : Q} (h : J q) : ∃ y z : Q, J y ∧ J z ∧ y+z = q := by
  obtain ⟨w,hw,h0,hq,hy,hz⟩ := split_peak q.property.1 q.property.2 h
  exact ⟨⟨w,hw,h0⟩,⟨q.val-w,q.property.1.sub hw,sub_nonneg.mpr hq⟩,
    hy,hz,Subtype.ext (add_sub_cancel _ _)⟩

theorem trim_exp {p : P} {q : Q} (hn : ¬J q) (h : J (inc p + q)) :
    ∃ r : P, ∃ y : Q, inc r + y = q ∧ I (p+r) := by
  obtain ⟨w,hw,h0,hq,hi⟩ :=
    trim p.property.1 p.property.2 q.property.1 q.property.2 hn h
  exact ⟨⟨w,hw,h0⟩,⟨q.val-w,q.property.1.sub hw.wide,sub_nonneg.mpr hq⟩,
    Subtype.ext (add_sub_cancel _ _),hi⟩

theorem half_P (p : P) : ∃ r : P, r+r = p := by
  have h : Step (fun t ↦ p.val t / 2) :=
    p.property.1.apply₂ p.property.1 (fun x _ ↦ x / 2) (fun a _ ↦ ⟨a/2,by simp⟩)
  refine ⟨⟨_,h, fun t ↦ div_nonneg (p.property.2 t) (by norm_num : (0:ℝ) ≤ 2)⟩,Subtype.ext ?_⟩
  exact funext fun t ↦ add_halves _

theorem half_Q (q : Q) : ∃ r : Q, r+r = q := by
  have h : Wide (fun t ↦ q.val t / 2) := by
    simpa [div_eq_mul_inv,mul_comm] using q.property.1.smul (1/2)
  refine ⟨⟨_,h, fun t ↦ div_nonneg (q.property.2 t) (by norm_num : (0:ℝ) ≤ 2)⟩,Subtype.ext ?_⟩
  exact funext fun t ↦ add_halves _

theorem double_inj {T : AddSubmonoid Path} : Function.Injective (fun x : T ↦ x+x) := by
  intro a b h
  apply Subtype.ext
  ext t
  have he : a.val t + a.val t = b.val t + b.val t :=
    congrArg (fun z : T ↦ z.val t) h
  linarith

def Same (q r : Q) : Prop := Step (q.val - r.val)

theorem same_shift (q : Q) (p : P) : Same (inc p + q) q := by
  change Step ((p.val + q.val) - q.val)
  rw [add_sub_cancel_right]
  exact p.property.1

theorem Same.symm {q r : Q} (h : Same q r) : Same r q := by
  have hh := Step.zero.sub h
  unfold Same
  simpa only [zero_sub,neg_sub] using hh

theorem Same.trans {a b c : Q} (h : Same a b) (h' : Same b c) : Same a c := by
  have hh := Step.add h h'
  rw [sub_add_sub_cancel] at hh
  exact hh

theorem same_self (q : Q) : Same q q := by
  unfold Same
  rw [sub_self]
  exact Step.zero

theorem same_zero {q : Q} (h : Same q 0) : ∃ p, inc p = q := by
  change Step (q.val - 0) at h
  rw [sub_zero] at h
  exact ⟨⟨q.val,h,q.property.2⟩,rfl⟩

theorem lower_pair {q r : Q} (h : Same q r) :
    ∃ y : Q, ∃ a b : P, inc a + y = q ∧ inc b + y = r := by
  let y : Path := q.val ⊓ r.val
  let a : Path := (q.val-r.val) ⊔ 0
  let b : Path := (r.val-q.val) ⊔ 0
  have ha : Step a := Step.supremum h Step.zero
  have hb : Step b := Step.supremum h.symm Step.zero
  have e : a + y = q.val := by
    ext t
    change max (q.val t-r.val t) 0 + min (q.val t) (r.val t) = q.val t
    rcases le_total (q.val t) (r.val t) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),zero_add]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_add_cancel]
  have hy : Wide y := by
    have he : q.val - a = y := by rw [← e,add_sub_cancel_left]
    exact he ▸ q.property.1.sub ha.wide
  refine ⟨⟨y,hy,le_inf q.property.2 r.property.2⟩,⟨a,ha,le_sup_right⟩,
    ⟨b,hb,le_sup_right⟩, Subtype.ext e,Subtype.ext ?_⟩
  change b + y = r.val
  ext t
  change max (r.val t-q.val t) 0 + min (q.val t) (r.val t) = r.val t
  rcases le_total (q.val t) (r.val t) with ht|ht
  · rw [min_eq_left ht,max_eq_left (sub_nonneg.mpr ht),sub_add_cancel]
  · rw [min_eq_right ht,max_eq_right (sub_nonpos.mpr ht),zero_add]

end SmoothDescent
end

noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u
open AddMonoidAlgebra
variable (K : Type u) [Field K]

/-! ## Monomial ideals, supports and quotient rings -/

class Binary : Prop where
  cases' : ∀ c : K, c = 0 ∨ c = 1

variable {M : Type} [AddCommMonoid M]

def X (a : M) : AddMonoidAlgebra K M := single a 1

theorem X_zero : X K (0 : M) = 1 := rfl

theorem X_add (a b : M) : X K (a+b) = X K a * X K b := by
  simp [X,single_mul_single]

def monId (D : M → Prop) : Ideal (AddMonoidAlgebra K M) :=
  Ideal.span {z | ∃ m, D m ∧ z = X K m}

theorem monId_le {D : M → Prop} {U : Ideal (AddMonoidAlgebra K M)} :
    monId K D ≤ U ↔ ∀ m, D m → X K m ∈ U := by
  rw [monId,Ideal.span_le]
  exact ⟨fun h m hm ↦ h ⟨m,hm,rfl⟩,fun h _ ⟨m,hm,he⟩ ↦ he.symm ▸ h m hm⟩

theorem X_mem {D : M → Prop} {m : M} (h : D m) : X K m ∈ monId K D :=
  Ideal.subset_span ⟨m,h,rfl⟩

theorem coeff_out {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n))
    {z : AddMonoidAlgebra K M} (hz : z ∈ monId K D)
    {t : M} (ht : ¬D t) : z.coeff t = 0 := by
  have aux : ∀ w : AddMonoidAlgebra K M, (z*w).coeff t = 0 := by
    change z ∈ Submodule.span (AddMonoidAlgebra K M) {z | ∃ m, D m ∧ z = X K m} at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m,hm,rfl⟩ := hz
      intro w
      induction w using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [mul_add, coeff_add, Finsupp.add_apply,ha,hb,add_zero]
      | single n r =>
        have hne : m+n ≠ t := fun e ↦ ht (e ▸ hu hm n)
        simp [X,single_mul_single, hne]
    | zero => simp
    | add a b _ _ ha hb =>
      intro w
      simp only [add_mul,coeff_add,Finsupp.add_apply,ha,hb,add_zero]
    | smul a x _ h =>
      intro w
      rw [smul_eq_mul,mul_comm a,mul_assoc]
      exact h _
  simpa using aux 1

theorem X_out {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n))
    {t : M} (h : ¬D t) : X K t ∉ monId K D := by
  intro h'
  have hh := coeff_out K hu h' h
  simp [X] at hh

theorem unsplit : X K distinguished ∉ monId K I ^ 2 := by
  let E (c : P) := ∃ a b, I a ∧ I b ∧ a+b = c
  have hu : ∀ {m}, E m → ∀ n, E (m+n) := by
    rintro _ ⟨a,b,ha,hb,rfl⟩ n
    exact ⟨a,b+n,ha,I_up hb n,(add_assoc _ _ _).symm⟩
  have he : ¬E distinguished := by
    rintro ⟨a,b,ha,hb,he⟩
    exact distinguished_unsplit ha hb he
  suffices monId K I ^ 2 ≤ monId K E from fun h ↦ X_out K hu he (this h)
  rw [sq,monId,Ideal.span_mul_span,Ideal.span_le]
  intro z hz
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
  rw [← X_add]
  exact X_mem K (D:=E) ⟨a,b,ha,hb,rfl⟩

theorem idempotent_J : monId K J ≤ monId K J ^ 2 := by
  rw [monId_le K,sq]
  intro m hm
  obtain ⟨a,b,ha,hb,rfl⟩ := J_split hm
  rw [X_add]
  exact Ideal.mul_mem_mul (X_mem K ha) (X_mem K hb)

theorem binary_induction [Binary K] {C : AddMonoidAlgebra K M → Prop}
    (z : AddMonoidAlgebra K M) (zero : C 0) (add : ∀ a b, C a → C b → C (a+b))
    (single : ∀ m, C (X K m)) : C z := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | single m c =>
    rcases Binary.cases' c with rfl|rfl
    · simpa using zero
    · exact single m

abbrev A := AddMonoidAlgebra K P ⧸ monId K I
abbrev B := AddMonoidAlgebra K Q ⧸ monId K J
abbrev T := AddMonoidAlgebra K P ⧸ monId K I ^ 2

def mkA := Ideal.Quotient.mk (monId K I)
def mkB := Ideal.Quotient.mk (monId K J)
def mkT := Ideal.Quotient.mk (monId K I ^ 2)
def baseMon (p : P) : A K := mkA K (X K p)
def topMon (q : Q) : B K := mkB K (X K q)
def incl := mapDomainRingHom K inc

theorem incl_X (p : P) : incl K (X K p) = X K (inc p) :=
  AddMonoidAlgebra.mapDomain_single

def into : A K →+* B K :=
  Ideal.Quotient.lift _ ((mkB K).comp (incl K)) (by
    suffices monId K I ≤ RingHom.ker ((mkB K).comp (incl K)) from fun _ h ↦ this h
    rw [monId_le]
    intro p hp
    rw [RingHom.mem_ker, RingHom.comp_apply, incl_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem K (D:=J) hp))

instance algAB : Algebra (A K) (B K) := (into K).toAlgebra

theorem into_mk (z : AddMonoidAlgebra K P) :
    algebraMap (A K) (B K) (mkA K z) = mkB K (incl K z) := rfl

theorem into_base (p : P) :
    algebraMap (A K) (B K) (baseMon K p) = topMon K (inc p) := by
  rw [baseMon,into_mk,incl_X]
  rfl

theorem base_zero : baseMon K 0 = 1 := by
  rw [baseMon,X_zero,map_one]

theorem top_zero : topMon K 0 = 1 := by
  rw [topMon,X_zero,map_one]

theorem base_add (p r : P) :
    baseMon K (p+r) = baseMon K p * baseMon K r := by
  simp only [baseMon,X_add,map_mul]

theorem top_add (q r : Q) :
    topMon K (q+r) = topMon K q * topMon K r := by
  simp only [topMon,X_add,map_mul]

theorem base_bad {p : P} (hp : I p) : baseMon K p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem K hp)

theorem top_bad {q : Q} (hq : J q) : topMon K q = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem K hq)

theorem mon_smul (p : P) (q : Q) :
    baseMon K p • topMon K q = topMon K (inc p + q) := by
  rw [Algebra.smul_def,into_base,top_add]

theorem A_ind [Binary K] {C : A K → Prop} (z : A K)
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) (single : ∀ p, C (baseMon K p)) :
    C z := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine binary_induction K (C:=fun u ↦ C (mkA K u)) u ?_ ?_ single
  · rw [map_zero]; exact zero
  · intro a b ha hb
    rw [map_add]
    exact add _ _ ha hb

theorem B_ind [Binary K] {C : B K → Prop} (z : B K)
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) (single : ∀ q, C (topMon K q)) :
    C z := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine binary_induction K (C:=fun u ↦ C (mkB K u)) u ?_ ?_ single
  · rw [map_zero]; exact zero
  · intro a b ha hb
    rw [map_add]
    exact add _ _ ha hb

end SmoothDescent
end

noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u
open AddMonoidAlgebra
variable (K : Type u) [Field K]

/-! ## Lifts across arbitrary square-zero surjections -/

theorem proj_le : monId K I ^ 2 ≤ monId K I := by
  rw [sq]
  exact Ideal.mul_le_right

def project : T K →+* A K := Ideal.Quotient.factor (proj_le K)

theorem project_surj : Function.Surjective (project K) :=
  Ideal.Quotient.factor_surjective _

theorem project_ker : (RingHom.ker (project K)) ^ 2 = ⊥ := by
  rw [project,Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker,
    Ideal.mk_ker]

theorem project_mk (z : AddMonoidAlgebra K P) :
    project K (mkT K z) = mkA K z := rfl

variable [Binary K]

theorem char_two : (1:K) + 1 = 0 := by
  rcases Binary.cases' ((1:K)+1) with h|h
  · exact h
  · exact False.elim (one_ne_zero (add_left_cancel (h.trans (add_zero (1:K)).symm)))

theorem from_two {R : Type*} [CommRing R] (f : K →+* R) : (1:R)+1 = 0 := by
  simpa using congrArg f (char_two K)

theorem unique_from_K {R : Type*} [CommRing R] (f g : K →+* R) : f = g := by
  ext z
  rcases Binary.cases' z with rfl|rfl <;> simp

variable {R S : Type*} [CommRing R] [CommRing S]

theorem sq_add (h : (1:R)+1 = 0) (x y : R) :
    (x+y)^2 = x^2 + y^2 := by
  have h2 : (2:R) = 0 := by rw [one_add_one_eq_two] at h; exact h
  rw [add_sq,h2,zero_mul,zero_mul,add_zero]

theorem same_sq {π : R →+* S} (h : (1:R)+1 = 0) (hk : (RingHom.ker π)^2 = ⊥)
    {x y : R} (e : π x = π y) : x^2 = y^2 := by
  have hx : x-y ∈ RingHom.ker π := by rw [RingHom.mem_ker,map_sub,e,sub_self]
  have he : (x-y)^2 ∈ (RingHom.ker π)^2 := Ideal.pow_mem_pow hx _
  rw [hk, Ideal.mem_bot] at he
  have ht := sq_add h (x-y) y
  rwa [sub_add_cancel,he,zero_add] at ht

def squareLift (π : R →+* S) (hπ : Function.Surjective π)
    (hk : (RingHom.ker π)^2 = ⊥) (h : (1:R)+1 = 0) : S →+* R where
  toFun s := (hπ s).choose ^ 2
  map_one' := by
    exact (same_sq h hk ((hπ 1).choose_spec.trans (map_one π).symm)).trans (one_pow 2)
  map_zero' := by
    exact (same_sq h hk ((hπ 0).choose_spec.trans (map_zero π).symm)).trans (zero_pow (by decide))
  map_add' := by
    intro a b
    rw [← sq_add h]
    exact same_sq h hk (by rw [map_add,(hπ _).choose_spec,(hπ a).choose_spec,(hπ b).choose_spec])
  map_mul' := by
    intro a b
    rw [← mul_pow]
    exact same_sq h hk (by rw [map_mul,(hπ _).choose_spec,(hπ a).choose_spec,(hπ b).choose_spec])

theorem squareLift_proj (π : R →+* S) (hπ : Function.Surjective π)
    (hk : (RingHom.ker π)^2 = ⊥) (h : (1:R)+1 = 0) (s : S) :
    π (squareLift π hπ hk h s) = s^2 := by
  change π ((hπ s).choose ^ 2) = _
  rw [map_pow,(hπ s).choose_spec]

def halfQ : Q →+ Q where
  toFun q := (half_Q q).choose
  map_zero' := by
    apply double_inj
    exact (half_Q 0).choose_spec.trans (zero_add _).symm
  map_add' := by
    intro x y
    apply double_inj
    dsimp only
    rw [(half_Q _).choose_spec,add_add_add_comm,(half_Q x).choose_spec,(half_Q y).choose_spec]

def liftAux (π : R →+* S) (hπ : Function.Surjective π) (hk : (RingHom.ker π)^2 = ⊥)
    (h : (1:R)+1 = 0) (f : B K →+* S) : AddMonoidAlgebra K Q →+* R :=
  (squareLift π hπ hk h).comp (f.comp ((mkB K).comp (mapDomainRingHom K halfQ)))

theorem liftAux_ok (π : R →+* S) (hπ : Function.Surjective π) (hk : (RingHom.ker π)^2 = ⊥)
    (h : (1:R)+1 = 0) (f : B K →+* S) (z : AddMonoidAlgebra K Q) :
    π (liftAux K π hπ hk h f z) = f (mkB K z) := by
  refine binary_induction K (C:=fun w ↦ π (liftAux K π hπ hk h f w) = f (mkB K w)) z ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,map_add,map_add]
  · intro q
    have he : mapDomainRingHom K halfQ (X K q) = X K (halfQ q) :=
      AddMonoidAlgebra.mapDomain_single
    have hh : halfQ q + halfQ q = q := (half_Q q).choose_spec
    rw [liftAux, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,he,
      squareLift_proj,← map_pow,← map_pow,sq,← X_add,hh]

theorem lift_B (π : R →+* S) (hπ : Function.Surjective π) (hk : (RingHom.ker π)^2 = ⊥)
    (h : (1:R)+1 = 0) (f : B K →+* S) :
    ∃ g : B K →+* R, π.comp g = f := by
  let l := liftAux K π hπ hk h f
  have hmap : Ideal.map l (monId K J) ≤ RingHom.ker π := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change π (liftAux K π hπ hk h f z) = 0
    rw [liftAux_ok,show mkB K z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero]
  have kill : monId K J ≤ RingHom.ker l := by
    rw [← Ideal.map_eq_bot_iff_le_ker]
    apply le_bot_iff.mp
    calc
      Ideal.map l (monId K J) ≤ Ideal.map l ((monId K J)^2) :=
        Ideal.map_mono (idempotent_J K)
      _ = (Ideal.map l (monId K J))^2 := Ideal.map_pow _ _ _
      _ ≤ (RingHom.ker π)^2 := Ideal.pow_right_mono hmap _
      _ = ⊥ := hk
  refine ⟨Ideal.Quotient.lift _ l (fun _ hz ↦ kill hz),?_⟩
  apply RingHom.ext
  intro z
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact liftAux_ok K π hπ hk h f w

theorem uniq_A {π : R →+* S} (hk : (RingHom.ker π)^2 = ⊥)
    (h : (1:R)+1 = 0) (g f : A K →+* R) (he : π.comp g = π.comp f) : g = f := by
  apply RingHom.ext
  intro z
  refine A_ind K (C:=fun t ↦ g t = f t) z ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [map_add,ha,hb,map_add]
  · intro p
    obtain ⟨r,hr⟩ := half_P p
    rw [← hr, base_add, ← sq, map_pow, map_pow]
    exact same_sq h hk (DFunLike.congr_fun he (baseMon K r))

def constA := (mkA K).comp (algebraMap K (AddMonoidAlgebra K P))
def constT := (mkT K).comp (algebraMap K (AddMonoidAlgebra K P))
def constB := (into K).comp (constA K)

theorem no_section (g : A K →+* T K) (h : (project K).comp g = RingHom.id _) : False := by
  have hu : ∀ p, g (baseMon K p) = mkT K (X K p) := by
    intro p
    obtain ⟨r,hr⟩ := half_P p
    rw [← hr,base_add,X_add,← sq,← sq,map_pow,map_pow]
    apply same_sq (from_two K (constT K)) (project_ker K)
    exact DFunLike.congr_fun h (baseMon K r)
  have he := hu distinguished
  rw [base_bad K distinguished_mem,map_zero] at he
  exact unsplit K (Ideal.Quotient.eq_zero_iff_mem.mp he.symm)

end SmoothDescent
end

noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u
open AddMonoidAlgebra
variable (K : Type u) [Field K]
open scoped TensorProduct

/-! ## Testing equality in the two quotients -/

variable {M : Type} [AddCommMonoid M]

theorem support_in [Binary K] {z : AddMonoidAlgebra K M} {D : M → Prop}
    (hz : ∀ m ∈ z.coeff.support, D m) : z ∈ monId K D := by
  rw [← sum_coeff_single z]
  unfold Finsupp.sum
  apply Ideal.sum_mem
  intro m hm
  rcases Binary.cases' (z.coeff m) with he|he
  · exact (Finsupp.mem_support_iff.mp hm he).elim
  · rw [he]
    exact X_mem K (hz m hm)

def evalAt {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n)) (t : M)
    (ht : ¬D t) : (AddMonoidAlgebra K M ⧸ monId K D) →+ K :=
  QuotientAddGroup.lift (monId K D).toAddSubgroup
    { toFun := fun z ↦ z.coeff t
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl } (fun _ hz ↦ coeff_out K hu hz ht)

theorem evalAt_mk {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n)) (t : M)
    (ht : ¬D t) (z : AddMonoidAlgebra K M) :
    evalAt K hu t ht (Ideal.Quotient.mk _ z) = z.coeff t := rfl

theorem eval_X {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n)) (t : M)
    (ht : ¬D t) (m : M) :
    evalAt K hu t ht (Ideal.Quotient.mk _ (X K m)) = if m = t then 1 else 0 := by
  rw [evalAt_mk,X,coeff_single,Finsupp.single_apply]

theorem detect [Binary K] {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n))
    (z : AddMonoidAlgebra K M ⧸ monId K D)
    (h : ∀ t, ∀ ht : ¬ D t, evalAt K hu t ht z = 0) : z = 0 := by
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply support_in
  intro m hm
  by_contra hn
  exact Finsupp.mem_support_iff.mp hm (h m hn)

theorem inc_bad {p : P} (hp : I p) : J (inc p) := hp

theorem acts_add (a b : A K) (x : B K) : (a+b) • x = a • x + b • x := by
  simp only [Algebra.smul_def, map_add, add_mul]

theorem acts_zero (x : B K) : (0:A K) • x = 0 := by
  rw [Algebra.smul_def,map_zero,zero_mul]

variable [Binary K]

theorem eval_shift (a : A K) (q : Q) (p : P) (h : ¬J (inc p + q)) :
    evalAt K J_up (inc p + q) h (a • topMon K q) =
      evalAt K I_up p (fun hp ↦ h (J_up (inc_bad hp) q)) a := by
  refine A_ind K (C:=fun z ↦ evalAt K J_up (inc p + q) h (z • topMon K q) =
      evalAt K I_up p (fun hp ↦ h (J_up (inc_bad hp) q)) z) a ?_ ?_ ?_
  · rw [acts_zero,map_zero,map_zero]
  · intro b c hb hc
    rw [acts_add,map_add,hb,hc,map_add]
  · intro b
    rw [mon_smul]
    unfold topMon baseMon mkA mkB
    rw [eval_X,eval_X,add_left_inj, inc_inj.eq_iff]

theorem inject_into : Function.Injective (algebraMap (A K) (B K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  refine detect K I_up a (fun t ht ↦ ?_)
  have hj : ¬ J (inc t + 0) := by rw [add_zero]; exact ht
  have he := eval_shift K a 0 t hj
  rw [top_zero,Algebra.smul_def,ha,zero_mul,map_zero] at he
  exact he.symm

theorem eval_else (a : A K) (q t : Q) (ht : ¬J t) (h : ¬Same t q) :
    evalAt K J_up t ht (a • topMon K q) = 0 := by
  refine A_ind K (C:=fun z ↦ evalAt K J_up t ht (z • topMon K q) = 0) a ?_ ?_ ?_
  · rw [acts_zero,map_zero]
  · intro b c hb hc
    rw [acts_add,map_add,hb,hc,zero_add]
  · intro p
    have hn : inc p + q ≠ t := fun e ↦ h (e ▸ same_shift q p)
    rw [mon_smul,topMon,mkB,eval_X,if_neg hn]

theorem cancelled_terms (z : AddMonoidAlgebra K P) (q : Q)
    (h : mkA K z • topMon K q = 0) :
    ∀ p ∈ z.coeff.support, J (inc p + q) := by
  intro p hp
  by_contra hn
  have he := eval_shift K (mkA K z) q p hn
  rw [h,map_zero] at he
  exact Finsupp.mem_support_iff.mp hp he.symm

theorem simultaneous_trim (s : Finset P) (q : Q) (hn : ¬J q)
    (hs : ∀ p ∈ s, J (inc p + q)) :
    ∃ r : P, ∃ y : Q, inc r + y = q ∧ ∀ p ∈ s, I (p+r) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,q,by rw [map_zero,zero_add],by simp⟩
  | @insert p s _ ih =>
    obtain ⟨r,y,hr,hI⟩ := ih (fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    have hn' : ¬ J y := fun hy ↦ hn (by rw [← hr,add_comm]; exact J_up hy _)
    have hj : J (inc (p+r)+y) := by
      rw [map_add,add_assoc,hr]
      exact hs p (Finset.mem_insert_self _ _)
    obtain ⟨b,z,hb,hi⟩ := trim_exp hn' hj
    refine ⟨r+b,z,by rw [map_add,add_assoc,hb,hr],?_⟩
    intro a ha
    rw [← add_assoc]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hi
    · exact I_up (hI a ha) b

theorem clear_kernel (a : A K) (q : Q) (hn : ¬J q)
    (h : a • topMon K q = 0) :
    ∃ r : P, ∃ y : Q, inc r + y = q ∧ a * baseMon K r = 0 := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨r,y,hr,hI⟩ := simultaneous_trim z.coeff.support q hn (cancelled_terms K z q h)
  refine ⟨r,y,hr,?_⟩
  change mkA K z * baseMon K r = 0
  have e : z = ∑ p ∈ z.coeff.support, X K p := by
    refine (sum_coeff_single z).symm.trans ?_
    apply Finset.sum_congr rfl
    intro p hp
    rcases Binary.cases' (z.coeff p) with he|he
    · exact (Finsupp.mem_support_iff.mp hp he).elim
    · rw [he]
      rfl
  rw [e,map_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro p hp
  change baseMon K p * baseMon K r = 0
  rw [← base_add]
  exact base_bad K (hI p hp)

end SmoothDescent
end

noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u
open AddMonoidAlgebra
variable (K : Type u) [Field K]
open scoped TensorProduct

/-! ## Tensor products with ideals, grouped by degree -/

variable (L : Ideal (A K))

abbrev Tens := L ⊗[A K] B K

def mult : Tens K L →ₗ[A K] B K :=
  TensorProduct.lift (LinearMap.lsmul (A K) (B K) ∘ₗ L.subtype)

def atom (a : L) (q : Q) : Tens K L := a ⊗ₜ[A K] topMon K q

theorem mult_atom (a : L) (q : Q) : mult K L (atom K L a q) = a.val • topMon K q :=
  rfl

def assemble (l : List (L × Q)) : Tens K L :=
  (l.map (fun z ↦ atom K L z.1 z.2)).sum

theorem assemble_nil : assemble K L [] = 0 := rfl

theorem assemble_cons (a : L) (q : Q) (l : List (L × Q)) :
    assemble K L ((a,q) :: l) = atom K L a q + assemble K L l :=
  by simp [assemble]

theorem atom_shift (a : L) (r : P) (y : Q) :
    atom K L a (inc r + y) = atom K L (baseMon K r • a) y := by
  rw [atom,atom,← mon_smul]
  exact (TensorProduct.smul_tmul (R:=A K) (baseMon K r) a (topMon K y)).symm

theorem combine {q r : Q} (h : Same q r) (a b : L) :
    ∃ c : L, ∃ y, Same q y ∧ atom K L a q + atom K L b r = atom K L c y := by
  obtain ⟨y,u,v,hu,hv⟩ := lower_pair h
  refine ⟨baseMon K u • a + baseMon K v • b,y,hu ▸ same_shift y u,?_⟩
  rw [← hu,← hv,atom_shift,atom_shift,atom,atom,atom,TensorProduct.add_tmul]

theorem collect_atoms (a : L) (q : Q) (l : List (L × Q)) :
    ∃ (b : L) (r : Q) (w : List (L × Q)), Same q r ∧
      (∀ z ∈ w, ¬ Same q z.2) ∧ w.length ≤ l.length ∧
      atom K L a q + assemble K L l = atom K L b r + assemble K L w := by
  induction l generalizing a q with
  | nil => exact ⟨a,q,[],same_self q,by simp,le_rfl,rfl⟩
  | cons z l ih =>
    obtain ⟨c,s⟩ := z
    by_cases h : Same q s
    · obtain ⟨d,y,hy,he⟩ := combine K L h a c
      obtain ⟨b,r,w,hr,hw,hlen,ha⟩ := ih d y
      refine ⟨b,r,w,hy.trans hr,fun z hz hz' ↦ hw z hz (hy.symm.trans hz'),
        hlen.trans (Nat.le_succ _),?_⟩
      rw [assemble_cons,← add_assoc,he,ha]
    · obtain ⟨b,r,w,hr,hw,hlen,ha⟩ := ih a q
      refine ⟨b,r,(c,s)::w,hr,?_,Nat.succ_le_succ hlen,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h'
        · exact h
        · exact hw z h'
      · rw [assemble_cons,assemble_cons,add_left_comm,ha,add_left_comm]

theorem kernel_atom [Binary K] (a : L) (q : Q)
    (h : mult K L (atom K L a q) = 0) : atom K L a q = 0 := by
  by_cases hn : J q
  · rw [atom,top_bad K hn,TensorProduct.tmul_zero]
  rw [mult_atom] at h
  obtain ⟨p,y,he,hp⟩ := clear_kernel K a.val q hn h
  have hz : baseMon K p • a = 0 := by
    apply Subtype.ext
    change baseMon K p * a.val = 0
    rw [mul_comm,hp]
  rw [← he,atom_shift,hz,atom,TensorProduct.zero_tmul]

theorem assemble_add {x y : Tens K L} (hx : ∃ l, x = assemble K L l)
    (hy : ∃ l, y = assemble K L l) : ∃ l, x+y = assemble K L l := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨s++t,by simp [assemble]⟩

variable [Binary K]

theorem represent (z : Tens K L) : ∃ l, z = assemble K L l := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨[],rfl⟩
  | add x y hx hy => exact assemble_add K L hx hy
  | tmul a b =>
    refine B_ind K (C:=fun t ↦ ∃ l, a ⊗ₜ[A K] t = assemble K L l) b ?_ ?_ ?_
    · exact ⟨[],by rw [TensorProduct.tmul_zero,assemble_nil]⟩
    · intro x y hx hy
      rw [TensorProduct.tmul_add]
      exact assemble_add K L hx hy
    · intro q
      exact ⟨[(a,q)],by rw [assemble_cons,assemble_nil,add_zero]; rfl⟩

theorem apart (q : Q) (w : List (L × Q)) (hw : ∀ z ∈ w, ¬Same q z.2)
    (t : Q) (ht : ¬J t) (h : Same t q) :
    evalAt K J_up t ht (mult K L (assemble K L w)) = 0 := by
  induction w with
  | nil => rw [assemble_nil,map_zero,map_zero]
  | cons z l ih =>
    obtain ⟨a,s⟩ := z
    have h' : ¬Same t s := fun he ↦ hw _ (List.mem_cons_self) (h.symm.trans he)
    have hl : ∀ z ∈ l, ¬Same q z.2 := fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)
    rw [assemble_cons,map_add,map_add,mult_atom,eval_else K _ _ _ ht h',ih hl,add_zero]

theorem separate_degree {q r : Q} {b : L} {w : List (L × Q)}
    (hr : Same q r) (hw : ∀ z ∈ w, ¬Same q z.2) {target : B K}
    (h : mult K L (atom K L b r + assemble K L w) = target)
    (htarget : ∀ t (ht : ¬J t), ¬Same t q → evalAt K J_up t ht target = 0) :
    mult K L (assemble K L w) = 0 := by
  refine detect K J_up _ (fun t ht ↦ ?_)
  by_cases hs : Same t q
  · exact apart K L q w hw t ht hs
  · have hn : ¬Same t r := fun e ↦ hs (e.trans hr.symm)
    have he := htarget t ht hs
    rw [← h,map_add,map_add,mult_atom,eval_else K _ _ _ ht hn,zero_add] at he
    exact he

theorem assemble_kernel (n : ℕ) (l : List (L × Q)) (hlen : l.length ≤ n)
    (h : mult K L (assemble K L l) = 0) : assemble K L l = 0 := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    rw [e,assemble_nil]
  | succ n ih =>
    cases l with
    | nil => exact assemble_nil _ _
    | cons z l =>
      obtain ⟨a,q⟩ := z
      obtain ⟨b,r,w,hr,hw,hwl,e⟩ := collect_atoms K L a q l
      rw [assemble_cons,e] at h ⊢
      have hw0 := separate_degree K L hr hw h (fun t ht _ ↦ map_zero _)
      have hw' := ih w (hwl.trans (Nat.le_of_succ_le_succ hlen)) hw0
      rw [hw',add_zero] at h ⊢
      exact kernel_atom K L b r h

theorem mult_inj : Function.Injective (mult K L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z h
  obtain ⟨l,rfl⟩ := represent K L z
  exact assemble_kernel K L l.length l le_rfl h

theorem flat_AB : Module.Flat (A K) (B K) := by
  apply Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr
  intro M _
  exact mult_inj K M

theorem unit_preimage (z : Tens K L) (h : mult K L z = 1) : (1:A K) ∈ L := by
  obtain ⟨l,rfl⟩ := represent K L z
  obtain ⟨b,r,w,hr,hw,_,he⟩ := collect_atoms K L 0 0 l
  have h0 : atom K L 0 0 = 0 := by rw [atom,TensorProduct.zero_tmul]
  rw [h0,zero_add] at he
  rw [he] at h
  have hw0 := separate_degree K L hr hw h (by
    intro t ht hn
    have he := eval_else K 1 0 t ht hn
    rw [top_zero,Algebra.smul_def,map_one,one_mul] at he
    exact he)
  rw [map_add,hw0,add_zero,mult_atom] at h
  obtain ⟨p,rfl⟩ := same_zero hr.symm
  rw [Algebra.smul_def,← into_base,← map_mul] at h
  have hb : b.val * baseMon K p = 1 := inject_into K (h.trans (map_one _).symm)
  rw [← hb,mul_comm]
  exact L.mul_mem_left _ b.property

theorem faithful_AB : Module.FaithfullyFlat (A K) (B K) := by
  apply (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr
  refine ⟨flat_AB K,?_⟩
  intro U hU he
  have hr : U • (⊤ : Submodule (A K) (B K)) ≤ LinearMap.range (mult K U) := by
    apply Submodule.smul_le.mpr
    intro r hr n _
    exact ⟨(⟨r,hr⟩ : U) ⊗ₜ[A K] n,rfl⟩
  rw [he] at hr
  obtain ⟨z,hz⟩ := hr (show (1:B K) ∈ (⊤ : Submodule (A K) (B K)) from Submodule.mem_top)
  exact hU ((Ideal.eq_top_iff_one U).mpr (unit_preimage K U z hz))

end SmoothDescent
end

noncomputable section
namespace SmoothDescent

open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u
open AddMonoidAlgebra
variable (K : Type u) [Field K]
open scoped TensorProduct

/-! ## Affine lifting squares -/
variable [Binary K]

theorem affine_test {C D : Type u} [CommRing C] [CommRing D] (u : C →+* D) :
    OMA.S_mo_134596.FormallySmooth (Spec.map (CommRingCat.ofHom u)) ↔
    ∀ {R S : Type u} [CommRing R] [CommRing S] (π : R →+* S),
      Function.Surjective π → (RingHom.ker π)^2 = ⊥ →
      ∀ (f : D →+* S) (g : C →+* R), f.comp u = π.comp g →
        ∃ l : D →+* R, π.comp l = f ∧ l.comp u = g := by
  constructor
  · intro h R S _ _ π hπ hk f g he
    have hs : CommSq (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom π))
        (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom g)) := by
      constructor
      rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,he]
    have hL : HasLiftingProperty (Spec.map (CommRingCat.ofHom π))
        (Spec.map (CommRingCat.ofHom u)) :=
      h _ _ (CommRingCat.ofHom π) hπ hk
    obtain ⟨⟨diag,h₁,h₂⟩⟩ := (hL.sq_hasLift hs).exists_lift
    obtain ⟨r,rfl⟩ := Spec.map_surjective diag
    rw [← Spec.map_comp] at h₁ h₂
    refine ⟨r.hom,?_,?_⟩
    · exact congrArg CommRingCat.Hom.hom (Spec.map_injective h₁)
    · exact congrArg CommRingCat.Hom.hom (Spec.map_injective h₂)
  · intro h R S π hπ hk
    change HasLiftingProperty (Spec.map π) _
    constructor
    intro f g sq
    obtain ⟨f,rfl⟩ := Spec.map_surjective f
    obtain ⟨g,rfl⟩ := Spec.map_surjective g
    have he := sq.w
    rw [← Spec.map_comp,← Spec.map_comp] at he
    have he' : f.hom.comp u = π.hom.comp g.hom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective he)
    obtain ⟨l,hl₁,hl₂⟩ := h π.hom hπ hk f.hom g.hom he'
    refine ⟨⟨⟨Spec.map (CommRingCat.ofHom l),?_,?_⟩⟩⟩
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hl₁)
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hl₂)

theorem source_smooth :
    OMA.S_mo_134596.FormallySmooth (Spec.map (CommRingCat.ofHom (constB K))) := by
  rw [affine_test]
  intro R S _ _ π hπ hk f g _
  obtain ⟨l,hl⟩ := lift_B K π hπ hk (from_two K g) f
  exact ⟨l,hl,unique_from_K K _ _⟩

theorem cover_smooth :
    OMA.S_mo_134596.FormallySmooth (Spec.map (CommRingCat.ofHom (into K))) := by
  rw [affine_test]
  intro R S _ _ π hπ hk f g he
  have h2 := from_two K (g.comp (constA K))
  obtain ⟨l,hl⟩ := lift_B K π hπ hk h2 f
  refine ⟨l,hl,uniq_A K hk h2 _ _ ?_⟩
  rw [← RingHom.comp_assoc,hl,he]

theorem target_failure :
    ¬ OMA.S_mo_134596.FormallySmooth (Spec.map (CommRingCat.ofHom (constA K))) := by
  rw [affine_test]
  intro h
  obtain ⟨l,hl,_⟩ := h (project K) (project_surj K) (project_ker K)
    (RingHom.id _) (constT K) (unique_from_K K _ _)
  exact no_section K l hl

end SmoothDescent
end

open SmoothDescent AlgebraicGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134596.main) := by
  intro h
  let k := ULift (ZMod 2)
  have : Binary k := by
    constructor
    rintro ⟨x⟩
    have he : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases he with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ff : (CommRingCat.ofHom (into k)).hom.FaithfullyFlat := by
    change (algebraMap (A k) (B k)).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr (faithful_AB k)
  obtain ⟨flat,surj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (into k))).mpr ff
  apply target_failure k
  refine h k _ _ (Spec.map (CommRingCat.ofHom (constB k)))
    (Spec.map (CommRingCat.ofHom (constA k))) (Spec.map (CommRingCat.ofHom (into k)))
    ?_ ⟨flat,surj,by infer_instance⟩ (cover_smooth k) (source_smooth k)
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl
