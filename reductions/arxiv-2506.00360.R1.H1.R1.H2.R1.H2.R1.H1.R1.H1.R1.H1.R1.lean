import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction arxiv-2506.00360.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step arxiv-2506.00360.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_arxiv_2506_00360

-- Given a family of matchings, eliminate the other side by a two-step walk.
open Equiv Finset Classical

def H1 : Prop :=
  ∀ (E O I : Type) [Fintype E] [Fintype O] [Fintype I]
    (P : I → E ≃ O) (a : E → ℕ) (b : O → ℕ),
    1 < Fintype.card I → Fintype.card I % 2 = 0 →
    (∀ x, a x + (∑ i, b (P i x)) = 1) →
    (∀ y, b y + (∑ i, a ((P i).symm y)) = 1) →
    (Fintype.card I + 1) * (∑ x, a x) = Fintype.card E ∧
    (∀ x, (a x + ∑ i, ∑ j, a ((P j).symm (P i x))) % 2 = 1)

-- Strict packing bound for a normalized code in the even permutations.
-- The only local data used here are Hamming distances and parity.
def H2 : Prop :=
  ∀ X : Finset (Perm (Fin 9049)),
    (∀ x ∈ X, Perm.sign x = 1) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 < (univ.filter fun i => x i ≠ y i).card) →
    (∀ x : Perm (Fin 9049), Perm.sign x = 1 → x ∉ X →
      (X.filter (fun y => (univ.filter fun i => x i ≠ y i).card = 3)).card % 2 = 1) →
    6033 ≤ (X.filter fun y => y.support.card = 3).card →
    40937677 * X.card < Fintype.card {x : Perm (Fin 9049) // Perm.sign x = 1}

variable {n : ℕ}

-- Each transposition exchanges the sign classes and acts as its own inverse.
private lemma swap_hyp (s : {s : Perm (Fin n) // s.IsSwap}) :
    Perm.sign s.val = -1 ∧ s.val * s.val = 1 ∧ s.val ≠ 1 := by
  rcases s with ⟨s,i,j,hij,rfl⟩
  refine ⟨Perm.sign_swap hij,swap_mul_self _ _,?_⟩
  intro h
  have he : Equiv.swap i j j = (1 : Perm (Fin n)) j := congrArg (fun g : Perm (Fin n) => g j) h
  rw [swap_apply_right] at he
  exact hij he

private lemma swap_edge (s : {s : Perm (Fin n) // s.IsSwap}) :
    ∃ e : {g : Perm (Fin n) // Perm.sign g = 1} ≃ {g : Perm (Fin n) // Perm.sign g = -1},
      (∀ x, (e x).val = s.val * x.val) ∧ (∀ y, (e.symm y).val = s.val * y.val) := by
  obtain ⟨hs,ht,_⟩ := swap_hyp s
  let e : {g : Perm (Fin n) // Perm.sign g = 1} ≃ {g : Perm (Fin n) // Perm.sign g = -1} := {
    toFun := fun x => ⟨s.val*x.val,by rw [map_mul,hs,x.property,mul_one]⟩
    invFun := fun y => ⟨s.val*y.val,by rw [map_mul,hs,y.property];simp⟩
    left_inv := fun x => Subtype.ext (by change s.val * (s.val*x.val) = x.val;rw [←mul_assoc,ht,one_mul])
    right_inv := fun y => Subtype.ext (by change s.val * (s.val*y.val) = y.val;rw [←mul_assoc,ht,one_mul]) }
  exact ⟨e,fun _ => rfl,fun _ => rfl⟩

-- Read the unique factorization at g as a closed-neighborhood sum.
private lemma unique_sum {J : Type} [Fintype J] (A : J → Prop) [DecidablePred A] (h : ∃! j, A j) :
    (∑ i, if A i then 1 else 0 : ℕ) = 1 := by
  obtain ⟨x,hx,hu⟩ := h
  rw [sum_eq_single x]
  · simp [hx]
  · intro y _ hy
    exact if_neg (fun ha => hy (hu y ha))
  · simp

private lemma landing (Y : Set (Perm (Fin n)))
    (ht : ∀ g : Perm (Fin n), ∃! z : Perm (Fin n) × Perm (Fin n),
      (z.1 = 1 ∨ z.1.IsSwap) ∧ z.2 ∈ Y ∧ z.1 * z.2 = g)
    (g : Perm (Fin n)) :
    (if g ∈ Y then 1 else 0 : ℕ) +
      (∑ s : {s : Perm (Fin n) // s.IsSwap}, if s.val * g ∈ Y then 1 else 0) = 1 := by
  let D := {s : Perm (Fin n) // s.IsSwap}
  let f : Option D → Perm (Fin n) := fun o => o.elim 1 Subtype.val
  have hf : Function.Injective f := by
    rintro (_|s) (_|t) h
    · rfl
    · exact ((swap_hyp t).2.2 h.symm).elim
    · exact ((swap_hyp s).2.2 h).elim
    · exact congrArg some (Subtype.ext h)
  have ht' : ∃! u : Option D, f u * g ∈ Y := by
    obtain ⟨⟨s,y⟩,hs,hu⟩ := ht g
    rcases hs with ⟨hs,hy,hg⟩
    change s = 1 ∨ s.IsSwap at hs
    change s * y = g at hg
    subst g
    obtain ⟨u,Fu⟩ : ∃ u : Option D, f u = s := by
      rcases hs with hs | hs
      · exact ⟨none,hs.symm⟩
      · exact ⟨some ⟨s,hs⟩,rfl⟩
    have hh (v : Option D) : (f v = 1 ∨ (f v).IsSwap) ∧ f v * f v = 1 := by
      cases v with
      | none => exact ⟨Or.inl rfl,one_mul _⟩
      | some t => exact ⟨Or.inr t.property,(swap_hyp t).2.1⟩
    refine ⟨u,?_,fun v hv => ?_⟩
    · change f u * (s*y) ∈ Y
      rw [← Fu,← mul_assoc,(hh u).2,one_mul]
      exact hy
    · apply hf
      rw [Fu]
      exact congrArg Prod.fst (hu (f v,f v*(s*y)) ⟨(hh v).1,hv,
        by change f v * (f v * (s*y)) = _;rw [← mul_assoc,(hh v).2,one_mul]⟩)
  have h := unique_sum _ ht'
  rw [Fintype.sum_option] at h
  simp only [f,Option.elim_none,Option.elim_some,one_mul,D] at h
  exact h

-- Identify a transposition with its two moved points.
private lemma swaps_support_inj {s t : {s : Perm (Fin n) // s.IsSwap}}
    (h : s.val.support = t.val.support) : s = t := by
  rcases s with ⟨s,i,j,hij,rfl⟩
  rcases t with ⟨t,k,l,hkl,rfl⟩
  change (swap i j).support = (swap k l).support at h
  rw [Perm.support_swap hij,Perm.support_swap hkl] at h
  have hi : i ∈ ({k,l} : Finset (Fin n)) := by rw [←h];simp
  have hj : j ∈ ({k,l} : Finset (Fin n)) := by rw [←h];simp
  simp only [mem_insert,mem_singleton] at hi hj
  apply Subtype.ext
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · contradiction
  · rfl
  · exact swap_comm _ _
  · contradiction

private lemma count_swaps (n : ℕ) : Fintype.card {s : Perm (Fin n) // s.IsSwap} =
    n * (n-1) / 2 := by
  rw [← Nat.choose_two_right]
  have e : (univ.powersetCard 2 : Finset (Finset (Fin n))).card = n.choose 2 := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  rw [← e,← card_univ]
  refine card_bij (fun s _ => s.val.support) ?_ ?_ ?_
  · rintro ⟨s,i,j,hij,rfl⟩ _
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [Perm.support_swap hij,card_pair hij]⟩
  · exact fun _ _ _ _ h => swaps_support_inj h
  · intro t ht
    obtain ⟨i,j,hi,rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp ht).2
    exact ⟨⟨swap i j,i,j,hi,rfl⟩,mem_univ _,Perm.support_swap hi⟩

-- A product of distinct transpositions moves both endpoints of each factor.
private lemma swap_base (s : Perm (Fin n)) (hs : s.IsSwap) (x : Fin n) (hx : s x ≠ x) :
    s = swap x (s x) := by
  obtain ⟨i,j,hi,rfl⟩ := hs
  by_cases hi' : x = i
  · subst x; rw [swap_apply_left]
  by_cases hj' : x = j
  · subst x; rw [swap_apply_right,swap_comm]
  exact (hx (swap_apply_of_ne_of_ne hi' hj')).elim

private lemma factor_support {s t : Perm (Fin n)} (hs : s.IsSwap) (ht : t.IsSwap) (h : t ≠ s) :
    s.support ⊆ (t*s).support := by
  intro x hx
  have hm := Perm.mem_support.mp hx
  apply Perm.mem_support.mpr
  intro he
  have hc : s x = t x := by
    apply t.injective
    rw [← Perm.mul_apply,← Perm.mul_apply,(swap_hyp ⟨t,ht⟩).2.1]
    exact he
  exact h ((swap_base _ ht x (by rwa [←hc])).trans (by rw [←hc,← swap_base _ hs _ hm]))

private lemma small_swap (p : Perm (Fin n)) (hp : Perm.sign p = -1)
    (hs : p.support.card ≤ 3) : p.IsSwap := by
  have hne : p ≠ 1 := by
    intro he
    rw [he,map_one] at hp
    norm_num at hp
  rw [← Perm.card_support_eq_two]
  have hm := Perm.two_le_card_support_of_ne_one hne
  by_contra! hn
  have h := (card_support_eq_three_iff.mp (show p.support.card = 3 by omega)).sign
  rw [h] at hp
  norm_num at hp

private lemma overlap_moves_three (s t : {s : Perm (Fin n) // s.IsSwap})
    (hne : s ≠ t) (h : ¬ s.val.Disjoint t.val) : (t.val*s.val).IsThreeCycle := by
  rw [Perm.disjoint_iff_disjoint_support] at h
  have hcard := Finset.card_union_add_card_inter t.val.support s.val.support
  have hi : 0 < (t.val.support ∩ s.val.support).card := by
    rw [card_pos]
    obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨i,mem_inter.mpr ⟨hj,hi⟩⟩
  rw [Perm.card_support_eq_two.mpr t.property,Perm.card_support_eq_two.mpr s.property] at hcard
  have hl := Perm.support_mul_le t.val s.val
  rw [Finset.sup_eq_union] at hl
  have hb := card_le_card hl
  have ht : t.val*s.val ≠ 1 := by
    intro he
    have hex : t.val * s.val = s.val*s.val := he.trans (swap_hyp s).2.1.symm
    exact hne (Subtype.ext (mul_right_cancel hex.symm))
  have hge := Perm.two_le_card_support_of_ne_one ht
  apply card_support_eq_three_iff.mp
  have hn : (t.val*s.val).support.card ≠ 2 := by
    intro hh
    have hsg := (Perm.card_support_eq_two.mp hh).sign_eq
    rw [map_mul,t.property.sign_eq,s.property.sign_eq] at hsg
    norm_num at hsg
  omega

-- Fixing a moved point of a short even permutation leaves a single swap.
private lemma factor_short {p : Perm (Fin n)} (hp : Perm.sign p = 1) (hne : p ≠ 1)
    (h : p.support.card ≤ 4) :
    ∃ s t : {s : Perm (Fin n) // s.IsSwap}, p = t.val * s.val := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (Perm.two_le_card_support_of_ne_one hne))
  let s : {s : Perm (Fin n) // s.IsSwap} :=
    ⟨swap (p i) i,p i,i,Perm.mem_support.mp hi,rfl⟩
  have hsub : (s.val*p).support ⊆ p.support.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,?_⟩
    · intro he
      subst j
      exact (Perm.mem_support.mp hj) (swap_apply_left _ _)
    · by_contra hx
      have hfix := not_not.mp (mt Perm.mem_support.mpr hx)
      have hji : j ≠ i := fun he => hx (he.symm ▸ hi)
      have hjp : j ≠ p i := fun he => hji (p.injective (hfix.trans he))
      exact (Perm.mem_support.mp hj) (by rw [Perm.mul_apply,hfix]; exact swap_apply_of_ne_of_ne hjp hji)
  have hsp := small_swap (s.val*p) (by rw [map_mul,hp,s.property.sign_eq,mul_one])
    ((card_le_card hsub).trans (by rw [card_erase_of_mem hi];omega))
  exact ⟨⟨_,hsp⟩,s,by change p = s.val * (s.val*p); rw [←mul_assoc,(swap_hyp s).2.1,one_mul]⟩

private lemma separated (Y : Set (Perm (Fin n)))
    (ht : ∀ g : Perm (Fin n), ∃! z : Perm (Fin n) × Perm (Fin n),
      (z.1 = 1 ∨ z.1.IsSwap) ∧ z.2 ∈ Y ∧ z.1 * z.2 = g)
    {x y : Perm (Fin n)} (hx : Perm.sign x = 1) (hy : Perm.sign y = 1)
    (hX : x ∈ Y) (hY : y ∈ Y) (hne : x ≠ y) :
    4 < (y*x⁻¹).support.card := by
  by_contra! h
  obtain ⟨s,t,he⟩ := factor_short (p:=y*x⁻¹) (by rw [map_mul,map_inv,hx,hy,inv_one,mul_one])
    (fun hz => hne (mul_inv_eq_one.mp hz).symm) h
  have eq : t.val*y = s.val*x := by
    rw [mul_inv_eq_iff_eq_mul.mp he,mul_assoc,←mul_assoc,(swap_hyp t).2.1,one_mul]
  have hz := (ht (s.val*x)).unique (y₁ := (s.val,x)) (y₂ := (t.val,y))
    ⟨Or.inr s.property,hX,rfl⟩ ⟨Or.inr t.property,hY,eq⟩
  exact hne (congrArg Prod.snd hz)

-- The right factor can be any pair in the support, and determines the left one.
private lemma three_factors {p : Perm (Fin n)} (hp : p.IsThreeCycle) :
    let D := {s : Perm (Fin n) // s.IsSwap}
    (univ.filter (fun w : D × D => w.2.val*w.1.val = p)).card = 3 := by
  intro D
  have hcard : (p.support.powersetCard 2).card = 3 := by
    rw [card_powersetCard,hp.card_support];decide
  rw [← hcard]
  refine card_bij (fun w _ => w.1.val.support) ?_ ?_ ?_
  · rintro ⟨s,t⟩ h
    have he : t.val * s.val = p := (mem_filter.mp h).2
    have hn : t.val ≠ s.val := fun e => hp.ne_one (by rw [←he,e,(swap_hyp s).2.1])
    exact mem_powersetCard.mpr ⟨he ▸ factor_support s.property t.property hn,
      Perm.card_support_eq_two.mpr s.property⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    have he : b.val*a.val = p := (mem_filter.mp ha).2
    have hf : d.val*c.val = p := (mem_filter.mp hc).2
    have hac : a = c := swaps_support_inj h
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel (he.trans hf.symm)))
  · intro A hA
    obtain ⟨hsub,ha⟩ := mem_powersetCard.mp hA
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ha
    let s : D := ⟨swap i j,i,j,hij,rfl⟩
    have hs : s.val.support = {i,j} := Perm.support_swap hij
    have ht : (p*s.val).IsSwap := by
      apply small_swap
      · rw [map_mul,hp.sign,s.property.sign_eq,one_mul]
      · have hl := Perm.support_mul_le p s.val
        rw [Finset.sup_eq_union,hs,union_eq_left.mpr hsub] at hl
        exact (card_le_card hl).trans_eq hp.card_support
    refine ⟨(s,⟨_,ht⟩),mem_filter.mpr ⟨mem_univ _,?_⟩,hs⟩
    change p*s.val*s.val = p
    rw [mul_assoc,(swap_hyp s).2.1,mul_one]

-- On the diagonal the degree is even. Off the diagonal the commuting pairs cancel.
private lemma parity_factors {p : Perm (Fin n)} (hm : n * (n-1) / 2 % 2 = 0) :
    let D := {s : Perm (Fin n) // s.IsSwap}
    (univ.filter (fun w : D × D => w.2.val*w.1.val = p)).card % 2 =
      if p.IsThreeCycle then 1 else 0 := by
  intro D
  by_cases h : p.IsThreeCycle
  · rw [if_pos h,three_factors h]
  rw [if_neg h]
  by_cases he : p = 1
  · subst p
    have hit : (univ.filter (fun w : D × D => w.2.val*w.1.val = 1)).card = Fintype.card D := by
      rw [← card_univ]
      refine card_bij (fun w _ => w.1) (fun _ _ => mem_univ _) ?_ ?_
      · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (ha : a = c)
        subst c
        have hb : b.val * a.val = 1 := (mem_filter.mp hab).2
        have hd : d.val * a.val = 1 := (mem_filter.mp hcd).2
        exact Prod.ext rfl (Subtype.ext (mul_right_cancel (hb.trans hd.symm)))
      · intro a _
        exact ⟨(a,a),mem_filter.mpr ⟨mem_univ _,(swap_hyp a).2.1⟩,rfl⟩
    rw [hit]
    simpa only [D,count_swaps] using hm
  let F := univ.filter (fun w : D × D => w.2.val*w.1.val = p)
  have neq (w : D × D) (hw : w ∈ F) : w.1 ≠ w.2 := by
    intro eq
    have hx : w.2.val*w.1.val = p := (mem_filter.mp hw).2
    exact he (by rw [←hx,eq,(swap_hyp w.2).2.1])
  have hsum : (∑ _w ∈ F, (1 : ZMod 2)) = 0 := by
    refine sum_involution (fun w _ => w.swap) (by intros;decide) ?_ ?_ (by intros;rfl)
    · intro w hw _ hs
      exact neq w hw (congrArg Prod.snd hs)
    · intro w hw
      have hx : w.2.val*w.1.val = p := (mem_filter.mp hw).2
      have hd : w.1.val.Disjoint w.2.val := by
        by_contra hn
        exact h (hx ▸ overlap_moves_three _ _ (neq w hw) hn)
      exact mem_filter.mpr ⟨mem_univ _,hd.commute.eq.trans hx⟩
  rw [sum_const,nsmul_eq_mul,mul_one] at hsum
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsum)

-- Group the two-step sum by its endpoint. Only three-cycles contribute modulo two.
private lemma parity_line (a : Perm (Fin n) → ℕ) (x : Perm (Fin n))
    (hm : n * (n-1) / 2 % 2 = 0) :
    let D := {s : Perm (Fin n) // s.IsSwap}
    (∑ s : D, ∑ t : D, a (t.val * (s.val*x))) % 2 =
    (∑ z : Perm (Fin n), if (z*x⁻¹).IsThreeCycle then a z else 0) % 2 := by
  intro D
  let P := fun w : D × D => w.2.val * (w.1.val*x)
  have h (z : Perm (Fin n)) :
      (∑ w with P w = z, a (P w)) % 2 = (if (z*x⁻¹).IsThreeCycle then a z else 0) % 2 := by
    have eq : univ.filter (fun w => P w = z) =
        univ.filter (fun w : D × D => w.2.val*w.1.val = z*x⁻¹) := by
      ext w
      simp only [P,mem_filter,mem_univ,true_and,← mul_assoc,eq_mul_inv_iff_mul_eq]
    rw [sum_eq_card_nsmul (b := a z) (fun w hw => congrArg a (mem_filter.mp hw).2),
      smul_eq_mul,eq,Nat.mul_mod,parity_factors hm]
    split <;> simp
  have e : (∑ s : D, ∑ t : D, a (t.val * (s.val*x))) = ∑ w, a (P w) :=
    (Fintype.sum_prod_type (fun w => a (P w))).symm
  rw [e,← sum_fiberwise univ P (fun w => a (P w))]
  change Nat.ModEq 2 _ _
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sum,Nat.cast_sum]
  exact sum_congr rfl (fun z _ => (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h z))

private lemma card_even (Y : Set (Perm (Fin n))) :
    let E := {x : Perm (Fin n) // Perm.sign x = 1}
    let X := univ.filter (fun x : Perm (Fin n) => Perm.sign x = 1 ∧ x ∈ Y)
    X.card = ∑ x : E, if x.val ∈ Y then 1 else 0 := by
  intro E X
  have sub := sum_subtype (F := inferInstanceAs (Fintype E)) (p:=fun x : Perm (Fin n) => Perm.sign x = 1)
    (univ.filter fun x : Perm (Fin n) => Perm.sign x = 1) (by simp)
    (fun x => if x ∈ Y then 1 else 0 : Perm (Fin n) → ℕ)
  rw [←sub,sum_boole,filter_filter]
  rfl

private lemma card_triangle (Y : Set (Perm (Fin n))) {x : Perm (Fin n)} (hx : Perm.sign x = 1) :
    let X := univ.filter (fun z : Perm (Fin n) => Perm.sign z = 1 ∧ z ∈ Y)
    (X.filter (fun z => (z*x⁻¹).support.card = 3)).card =
      ∑ z : Perm (Fin n), if (z*x⁻¹).IsThreeCycle then (if z ∈ Y then 1 else 0 : ℕ) else 0 := by
  intro X
  rw [← sum_filter,sum_boole,filter_filter,Nat.cast_id]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and,card_support_eq_three_iff]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · rintro ⟨h,hy⟩
    have hs := h.sign
    rw [map_mul,map_inv,hx,inv_one,mul_one] at hs
    exact ⟨⟨hs,hy⟩,h⟩

-- Eliminate all odd centers, retaining size, separation and parity on even words.
private lemma extract_even (h1 : H1)
    (hm : 1 < n * (n-1) / 2) (hmod : n * (n-1) / 2 % 2 = 0)
    (Y : Set (Perm (Fin n)))
    (ht : ∀ g : Perm (Fin n), ∃! z : Perm (Fin n) × Perm (Fin n),
      (z.1 = 1 ∨ z.1.IsSwap) ∧ z.2 ∈ Y ∧ z.1 * z.2 = g) :
    ∃ X : Finset (Perm (Fin n)),
      (∀ x ∈ X, Perm.sign x = 1) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 < (y*x⁻¹).support.card) ∧
      (∀ x : Perm (Fin n), Perm.sign x = 1 → x ∉ X →
        (X.filter (fun y => (y*x⁻¹).support.card = 3)).card % 2 = 1) ∧
      (n*(n-1)/2+1)*X.card = Fintype.card {g : Perm (Fin n) // Perm.sign g = 1} := by
  let D := {s : Perm (Fin n) // s.IsSwap}
  let E := {x : Perm (Fin n) // Perm.sign x = 1}
  let O := {x : Perm (Fin n) // Perm.sign x = -1}
  choose P hP hi using (fun s : D => swap_edge s)
  let f : Perm (Fin n) → ℕ := fun x => if x ∈ Y then 1 else 0
  let a : E → ℕ := fun x => f x.val
  let b : O → ℕ := fun y => f y.val
  have cd : Fintype.card D = n*(n-1)/2 := count_swaps n
  have he (x : E) : a x + (∑ s, b (P s x)) = 1 := by
    simp only [a,b,hP]
    exact landing Y ht x.val
  have ho (y : O) : b y + (∑ s, a ((P s).symm y)) = 1 := by
    simp only [a,b,hi]
    exact landing Y ht y.val
  have result := h1 E O D P a b (by omega) (by omega) he ho
  let X := univ.filter (fun z : Perm (Fin n) => Perm.sign z = 1 ∧ z ∈ Y)
  have hX (x) : x ∈ X ↔ Perm.sign x = 1 ∧ x ∈ Y := by simp [X]
  refine ⟨X,fun x hx => ((hX x).mp hx).1,?_,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨hs,hx⟩ := (hX x).mp hx
    obtain ⟨ht',hy⟩ := (hX y).mp hy
    exact separated Y ht hs ht' hx hy hne
  · intro x hx hn
    have hn' : x ∉ Y := fun h => hn ((hX x).mpr ⟨hx,h⟩)
    have hp := result.2 ⟨x,hx⟩
    simp only [a,hi,hP] at hp
    have hz : f x = 0 := if_neg hn'
    rw [hz,zero_add] at hp
    rw [card_triangle Y hx,← parity_line f x hmod]
    exact hp
  · rw [card_even Y,← cd]
    exact result.1

private lemma ham_support (x y : Perm (Fin n)) :
    (y*x⁻¹).support.card = (univ.filter fun i => x i ≠ y i).card := by
  symm
  refine card_bij (fun i _ => x i) ?_ (fun _ _ _ _ h => x.injective h) ?_
  · intro i hi
    have hn := (mem_filter.mp hi).2
    rw [Perm.mem_support,Perm.mul_apply]
    simpa using Ne.symm hn
  · intro j hj
    refine ⟨x⁻¹ j,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
    rw [Perm.mem_support,Perm.mul_apply] at hj
    simpa using Ne.symm hj

-- A sphere of radius exactly three has two orientations per triple.
private lemma sphere_size (hn : 3 ≤ n) {y : Perm (Fin n)} (hy : Perm.sign y = 1) :
    ((univ.filter (fun x : Perm (Fin n) => Perm.sign x = 1)).filter
      (fun x => (y*x⁻¹).support.card = 3)).card = 2 * n.choose 3 := by
  have h := Perm.card_of_cycleType_singleton (α := Fin n) (n := 3)
    (by decide) (by simpa using hn)
  rw [Fintype.card_fin] at h
  refine Eq.trans ?_ h
  refine card_bij (fun x _ => y*x⁻¹) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,card_support_eq_three_iff.mp (mem_filter.mp hx).2⟩
  · intro x _ z _ he
    exact inv_injective (mul_left_cancel he)
  · intro p hp
    have ht : p.IsThreeCycle := (mem_filter.mp hp).2
    have he : y*(p⁻¹*y)⁻¹ = p := by simp [mul_inv_rev]
    refine ⟨p⁻¹*y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,he⟩
    · rw [map_mul,map_inv,ht.sign,hy,inv_one,mul_one]
    · rw [he,ht.card_support]

-- Double-count ordered incidences of a center and a word at distance three.
private lemma crowded (hn : 3 ≤ n) (X : Finset (Perm (Fin n)))
    (hs : ∀ x ∈ X, Perm.sign x = 1) {d l : ℕ}
    (he : d * X.card = Fintype.card {x : Perm (Fin n) // Perm.sign x = 1})
    (hl : d * l < 2 * n.choose 3) :
    ∃ x : Perm (Fin n), Perm.sign x = 1 ∧
       l < (X.filter fun y => (y*x⁻¹).support.card = 3).card := by
  let E := univ.filter (fun x : Perm (Fin n) => Perm.sign x = 1)
  have ht : d * X.card = E.card := he.trans (Fintype.card_subtype _)
  have hne : 0 < X.card := by
    have hp : 0 < E.card := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,map_one _⟩⟩
    rw [←ht] at hp
    exact Nat.pos_of_mul_pos_left hp
  by_contra! h
  have hsum : (∑ x ∈ E, (X.filter fun y => (y*x⁻¹).support.card = 3).card) ≤
      ∑ _x ∈ E, l := sum_le_sum fun x hx => h x (mem_filter.mp hx).2
  have hsph (x : Perm (Fin n)) := card_filter (fun y => (y*x⁻¹).support.card = 3) X
  simp_rw [hsph] at hsum
  rw [sum_comm] at hsum
  have hc (y : Perm (Fin n)) (hy : y ∈ X) :
      (∑ x ∈ E, if (y*x⁻¹).support.card = 3 then 1 else 0 : ℕ) = 2 * n.choose 3 := by
    rw [←card_filter]
    exact sphere_size hn (hs y hy)
  rw [sum_congr rfl hc,sum_const,sum_const,smul_eq_mul,smul_eq_mul,←ht,mul_comm d X.card,
    mul_assoc] at hsum
  exact (Nat.mul_lt_mul_of_pos_left hl hne).not_ge hsum

private lemma arithmetic : 40937677 * 6031 < 2 * Nat.choose 9049 3 := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose 9049 3
  norm_num [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial] at eq
  omega

-- Translate a crowded sphere to the identity. Separation puts its center outside the code.
private lemma center_code (X : Finset (Perm (Fin n)))
    (hs : ∀ x ∈ X, Perm.sign x = 1)
    (hp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 < (y*x⁻¹).support.card)
    (ho : ∀ x : Perm (Fin n), Perm.sign x = 1 → x ∉ X →
      (X.filter (fun y => (y*x⁻¹).support.card = 3)).card % 2 = 1)
    {z : Perm (Fin n)} (hz : Perm.sign z = 1)
    (hv : 6031 < (X.filter fun y => (y*z⁻¹).support.card = 3).card) :
    ∃ Z : Finset (Perm (Fin n)),
      (∀ x ∈ Z, Perm.sign x = 1) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 4 < (y*x⁻¹).support.card) ∧
      (∀ x : Perm (Fin n), Perm.sign x = 1 → x ∉ Z →
        (Z.filter (fun y => (y*x⁻¹).support.card = 3)).card % 2 = 1) ∧
      6033 ≤ (Z.filter fun y => y.support.card = 3).card ∧ Z.card = X.card := by
  let f : Perm (Fin n) → Perm (Fin n) := fun y => y*z⁻¹
  have inj : Function.Injective f := fun _ _ he => mul_right_cancel he
  have hn : z ∉ X := by
    intro h
    obtain ⟨y,hy⟩ := card_pos.mp (lt_trans (by decide : 0 < 6031) hv)
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    by_cases hne : z = y
    · rw [← hne,mul_inv_cancel] at he
      simp at he
    · have := hp z h y hy hne
      omega
  refine ⟨X.image f,?_,?_,?_,?_,card_image_of_injective X inj⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [show f x = x*z⁻¹ from rfl,map_mul,hs x hx,map_inv,hz,inv_one,mul_one]
  · intro u hu v hv' hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv'
    have he : f y*(f x)⁻¹ = y*x⁻¹ := by simp [f,mul_inv_rev,←mul_assoc]
    rw [he]
    exact hp x hx y hy (mt (congrArg f) hne)
  · intro u hu h
    have hne : u*z ∉ X := fun he => h (mem_image.mpr ⟨u*z,he,by simp [f]⟩)
    have he (y : Perm (Fin n)) : f y*u⁻¹ = y*(u*z)⁻¹ := by rw [mul_inv_rev,←mul_assoc]
    rw [filter_image,card_image_of_injective _ inj]
    simp_rw [he]
    exact ho _ (by rw [map_mul,hu,hz,mul_one]) hne
  · rw [filter_image,card_image_of_injective _ inj]
    have odd := ho z hz hn
    dsimp only [f]
    omega

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro h1 h2 _ _ ⟨Y,ht,_⟩
  have eq (p : Perm (Fin 9049)) :
      p ∈ insert 1 (transpositions 9049) ↔ p = 1 ∨ p.IsSwap := by
    rw [Set.mem_insert_iff]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨i,j,hi,h⟩
      exact ⟨i,j,hi,h.symm⟩
    · rintro ⟨i,j,hi,h⟩
      exact ⟨i,j,hi,h.symm⟩
  have tt : ∀ g : Perm (Fin 9049), ∃! z : Perm (Fin 9049) × Perm (Fin 9049),
      (z.1 = 1 ∨ z.1.IsSwap) ∧ z.2 ∈ Y ∧ z.1 * z.2 = g := by
    intro g
    simpa only [eq] using ht g
  obtain ⟨X,hx,hsep,hpar,he⟩ := extract_even h1 (by norm_num) (by norm_num) Y tt
  rw [show 9049 * (9049 - 1) / 2 + 1 = (40937677 : ℕ) by norm_num] at he
  obtain ⟨z,hz,hv⟩ := crowded (by decide) X hx he arithmetic
  obtain ⟨Z,hs,hp,ho,hv',hc⟩ := center_code X hx hsep hpar hz hv
  simp_rw [ham_support] at hp ho
  have h := h2 Z hs hp ho hv'
  rw [hc,he] at h
  exact lt_irrefl _ h

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
