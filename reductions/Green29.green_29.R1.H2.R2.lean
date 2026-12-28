import OMAReductions.R_Green29_green_29_R1
import Mathlib

-- Reduction Green29.green_29.R1.H2.R2
-- Credit: @kumagi
-- Source: https://arxiv.org/abs/1301.7718 (Theorem 6.5 and Problem 6.6)

/-!
# From asymmetric products to symmetric roots

A box consists of 2L independent finite factors, listed in consecutive
pairs. Write V for the product of their cardinalities and U for their
ordered product set. No factor need lie in A, contain the identity,
or be related to any of the other factors.

The lemma `synchronize` gives X ⊆ A and g ∈ U such that
  (X X⁻¹)^L g ⊆ U,     |A| V ≤ |A⁻¹ W|^(2L) |X|
whenever 1 ∈ A, U is nonempty and U U⁻¹ ⊆ W. Taking right quotients
then gives (X X⁻¹)^(2L) ⊆ W. The reverse comparison for difference
roots uses the same L copies of the pair (X,X⁻¹).

The first open input asks for a six-factor box with W = A⁴. This
produces a symmetric T ⊆ A² with T⁶ ⊆ A⁴, so T⁷ ⊆ A⁶. The second
input asks for an eight-factor box on this type of difference set
with W = T⁶. Its loss is measured by the growth of T⁷.

For comparison, the quasipolynomial long-root bound of Gupta,
https://arxiv.org/abs/2612.19666, Theorem 1.3, does not give the
polynomial volume estimates in these two hypotheses. We use the
arbitrary-set formulation in Breuillard, Green and Tao, Problem 6.6.
-/

open scoped Pointwise
open Finset

namespace OMA.R_Green29_green_29_R1_H2_R2

variable {G : Type} [Group G] [DecidableEq G]

private theorem fiber {α β : Type} [DecidableEq β] (D : Finset α) (V : Finset β)
    (f : α → β) (hf : ∀ a ∈ D, f a ∈ V) (hv : V.Nonempty) :
    ∃ y ∈ V, D.card ≤ V.card * (D.filter fun a => f a = y).card := by
  obtain ⟨y,hy,hm⟩ := exists_max_image V (fun y => (D.filter fun a => f a = y).card) hv
  refine ⟨y,hy,?_⟩
  calc
    _ = ∑ b ∈ V, (D.filter fun a => f a = b).card :=
      card_eq_sum_card_fiberwise (f := f) (fun a ha => hf a ha)
    _ ≤ ∑ _b ∈ V, (D.filter fun a => f a = y).card := sum_le_sum hm
    _ = _ := by simp

-- Write U for the entire ordered product and P for the product without
-- its last pair B,C. Keep the old endpoint g in P. Fixing two coordinates
-- of the map below allows the first components of its largest fiber to
-- supply another arbitrary difference before the new endpoint.
private theorem align (A X P B C W : Finset G) (g : G)
    (ha : 1 ∈ A) (hx : X ⊆ A) (hg : g ∈ P)
    (hu : (P * (B*C)).Nonempty) (hw : (P * (B*C)) * (P * (B*C))⁻¹ ⊆ W) :
    ∃ Y ⊆ X, ∃ z ∈ P * (B*C),
      X.card * (B.card*C.card) ≤ (A⁻¹ * W).card^2 * Y.card ∧
      ∀ u ∈ Y * Y⁻¹, ∃ v ∈ B*C, u*z = g*v := by
  let U := P * (B*C)
  obtain ⟨w,hw'⟩ := hu
  obtain ⟨_,_,bc,hbc,_⟩ := mem_mul.mp hw'
  obtain ⟨_,_,c₀,hc₀,_⟩ := mem_mul.mp hbc
  have ha' : 1 ∈ A⁻¹ := mem_inv.mpr ⟨1,ha,inv_one⟩
  have hin : U ⊆ A⁻¹ * U := fun z hz => mem_mul.mpr ⟨1,ha',z,hz,one_mul _⟩
  have size : (A⁻¹ * U).card ≤ (A⁻¹ * W).card := by
    apply card_le_card_of_injOn (fun v => v*w⁻¹)
    · intro v hv
      obtain ⟨a,ha'',b,hb,rfl⟩ := mem_mul.mp hv
      have hbw := hw (mem_mul.mpr ⟨b,hb,w⁻¹,mem_inv.mpr ⟨_,hw',rfl⟩,rfl⟩)
      exact mem_mul.mpr ⟨a,ha'',_,hbw,(mul_assoc _ _ _).symm⟩
    · exact fun _ _ _ _ h => mul_right_cancel h
  let D := X ×ˢ (B ×ˢ C)
  let V := (A⁻¹ * U) ×ˢ U
  let f (t : G × G × G) := (t.1⁻¹ * g * t.2.1 * c₀, g*(t.2.1 * t.2.2))
  have hmap : ∀ t ∈ D, f t ∈ V := by
    rintro ⟨x,b,c⟩ ht
    simp only [D, mem_product] at ht
    have hi : x⁻¹ ∈ A⁻¹ := mem_inv.mpr ⟨x,hx ht.1,rfl⟩
    have hh (y) (hy : y ∈ C) : g*(b*y) ∈ U :=
      mem_mul.mpr ⟨g,hg,_,mem_mul.mpr ⟨_,ht.2.1,_,hy,rfl⟩,rfl⟩
    exact mem_product.mpr ⟨mem_mul.mpr ⟨_,hi,_,hh c₀ hc₀,by simp [f,mul_assoc]⟩,hh c ht.2.2⟩
  obtain ⟨⟨t,h⟩,hv,hsize⟩ := fiber D V f hmap
    ⟨(w,w),mem_product.mpr ⟨hin hw',hw'⟩⟩
  let F := D.filter fun a => f a = (t,h)
  let Y := F.image Prod.fst
  have eqs {x b c : G} (ha' : (x,b,c) ∈ F) :
      x ∈ X ∧ b ∈ B ∧ c ∈ C ∧ x⁻¹*g*b*c₀ = t ∧ g*(b*c) = h := by
    simp only [F, D, f, mem_filter, mem_product, Prod.mk.injEq] at ha'
    exact ⟨ha'.1.1,ha'.1.2.1,ha'.1.2.2,ha'.2⟩
  have e : Y.card = F.card := by
    apply card_image_of_injOn
    rintro ⟨x,b,c⟩ hx' ⟨y,d,e⟩ hy' hxy
    change x = y at hxy
    subst y
    obtain ⟨_,_,_,h₁,h₂⟩ := eqs hx'
    obtain ⟨_,_,_,h₃,h₄⟩ := eqs hy'
    have hbd := mul_left_cancel (mul_right_cancel (h₁.trans h₃.symm))
    subst d
    rw [mul_left_cancel (mul_left_cancel (h₂.trans h₄.symm))]
  refine ⟨Y, ?_, h, (mem_product.mp hv).2, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨x,b,c⟩,ht,rfl⟩ := mem_image.mp hy
    exact (eqs ht).1
  · rw [e,sq]
    simp only [D,V,card_product] at hsize
    exact hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul size ((card_le_card hin).trans size)))
  · intro u hu
    obtain ⟨x,hx',y,hy',rfl⟩ := mem_mul.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_inv.mp hy'
    obtain ⟨⟨x,b,c⟩,h₁,rfl⟩ := mem_image.mp hx'
    obtain ⟨⟨y,d,e⟩,h₂,rfl⟩ := mem_image.mp (show w ∈ F.image Prod.fst from hw)
    obtain ⟨_,hb',_,ht,_⟩ := eqs h₁
    obtain ⟨_,_,he',ht',hh⟩ := eqs h₂
    refine ⟨b*e,mem_mul.mpr ⟨_,hb',_,he',rfl⟩,?_⟩
    change x*y⁻¹*h = g*(b*e)
    have heq := mul_right_cancel (ht'.trans ht.symm)
    rw [← hh, ← mul_assoc g d e, ← mul_assoc, mul_assoc x, ← mul_assoc y⁻¹, heq]
    group

-- Retain one common subset of A for all pairs, in the given order.
theorem synchronize (A W : Finset G) (ha : 1 ∈ A)
    (l : List (Finset G × Finset G))
    (hu : (l.map (fun p : Finset G × Finset G => p.1*p.2)).prod.Nonempty)
    (hw : let U := (l.map (fun p : Finset G × Finset G => p.1*p.2)).prod
          U * U⁻¹ ⊆ W) :
    ∃ X ⊆ A, ∃ g ∈ (l.map (fun p : Finset G × Finset G => p.1*p.2)).prod,
      A.card * (l.map (fun p => p.1.card*p.2.card)).prod ≤
        (A⁻¹ * W).card^(2*l.length) * X.card ∧
      ∀ u ∈ (X * X⁻¹)^l.length, u*g ∈ (l.map (fun p : Finset G × Finset G => p.1*p.2)).prod := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨A, Subset.rfl, 1, by simp, by simp, ?_⟩
    simp
  | append_singleton l p ih =>
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hu hw ⊢
    let P := (l.map (fun q => q.1*q.2)).prod
    obtain ⟨w,hw'⟩ := hu
    obtain ⟨a,ha',b,hb,_⟩ := mem_mul.mp hw'
    have hsub : P * P⁻¹ ⊆ W := by
      intro v hv
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hv
      obtain ⟨z,hz,rfl⟩ := mem_inv.mp hy
      exact hw (mem_mul.mpr ⟨x*b,mem_mul.mpr ⟨x,hx,b,hb,rfl⟩,_,
        mem_inv.mpr ⟨z*b,mem_mul.mpr ⟨z,hz,b,hb,rfl⟩,rfl⟩,by group⟩)
    obtain ⟨X,hx,g,hg,hn,hu'⟩ := ih ⟨a,ha'⟩ hsub
    obtain ⟨Y,hy,z,hz,hm,hv⟩ := align A X P p.1 p.2 W g ha hx hg ⟨w,hw'⟩ hw
    refine ⟨Y,hy.trans hx,z,hz,?_,?_⟩
    · rw [← Nat.mul_assoc, Nat.mul_succ, pow_add, Nat.mul_assoc _ (_^2)]
      exact (Nat.mul_le_mul_right _ hn).trans (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hm)
    · have hm' : (Y * Y⁻¹)^l.length ⊆ (X * X⁻¹)^l.length := by
        exact pow_subset_pow_left (mul_subset_mul hy (inv_subset_inv hy))
      intro u h
      rw [pow_succ] at h
      obtain ⟨a,ha',b,hb',rfl⟩ := mem_mul.mp h
      obtain ⟨v,hv',he⟩ := hv b hb'
      exact mem_mul.mpr ⟨_,hu' a (hm' ha'),v,hv',by rw [mul_assoc, mul_assoc a b, he]⟩

private theorem diff_symm (X : Finset G) : (X * X⁻¹)⁻¹ = X * X⁻¹ := by
  have h : ∀ y ∈ X * X⁻¹, y⁻¹ ∈ X * X⁻¹ := by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_inv.mp hb
    exact mem_mul.mpr ⟨c,hc,a⁻¹,mem_inv.mpr ⟨a,ha,rfl⟩,by simp⟩
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_inv.mp hy
    exact h z hz
  · exact fun hy => mem_inv.mpr ⟨_,h y hy,inv_inv y⟩

private theorem reverse_word {T : Finset G} (hs : T⁻¹ = T) (r : ℕ) :
    ∀ y ∈ T^r, y⁻¹ ∈ T^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro y hy
    rw [pow_succ] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hy
    rw [pow_succ']
    have hi : b⁻¹ ∈ T := hs ▸ (show b⁻¹ ∈ T⁻¹ from mem_inv.mpr ⟨_,hb,rfl⟩)
    exact mem_mul.mpr ⟨_,hi,_,ih a ha,by simp⟩

private theorem cancel_size {a v x u R D n : ℕ} (ha : 0 < a) (hv : a^n ≤ R*v)
    (hu : u ≤ D*a) (hs : a*v ≤ u^n*x) : a ≤ R*D^n*x := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a^n by positivity)
  calc
    a^n*a ≤ R*v*a := Nat.mul_le_mul_right _ hv
    _ = R*(a*v) := by ring
    _ ≤ R*((D*a)^n*x) := Nat.mul_le_mul_left _
      (hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)))
    _ = a^n*(R*D^n*x) := by rw [mul_pow]; ring

/-- Extract a single symmetric set from a Cartesian product of 2L
possibly different sets. Only the volume and the quotient set of
the image of the product are constrained. -/
theorem rectangle (A W : Finset G) (ha : 1 ∈ A)
    (L R D : ℕ) (hd : (A⁻¹ * W).card ≤ D*A.card)
    (l : List (Finset G × Finset G)) (hl : l.length = L)
    (hu : (l.map (fun p : Finset G × Finset G => p.1*p.2)).prod.Nonempty)
    (hv : A.card^(2*L) ≤ R * (l.map (fun p => p.1.card*p.2.card)).prod)
    (hw : let U := (l.map (fun p => p.1*p.2)).prod
          U * U⁻¹ ⊆ W) :
    ∃ X ⊆ A, A.card ≤ R*D^(2*L)*X.card ∧ (X * X⁻¹)^(2*L) ⊆ W := by
  obtain ⟨X,hx,g,_,hc,hm⟩ := synchronize A W ha l hu hw
  rw [hl] at hc hm
  refine ⟨X,hx,cancel_size (card_pos.mpr ⟨_,ha⟩) hv hd hc,?_⟩
  rw [two_mul, pow_add]
  intro x h
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp h
  have hi := hm _ (reverse_word (diff_symm X) L z hz)
  apply hw
  exact mem_mul.mpr ⟨_,hm y hy,_,mem_inv.mpr ⟨_,hi,rfl⟩,by group⟩

private theorem diff_size (X : Finset G) (hx : 0 < X.card) :
    1 ∈ X * X⁻¹ ∧ X.card ≤ (X * X⁻¹).card := by
  obtain ⟨x,hx⟩ := card_pos.mp hx
  have hi : x⁻¹ ∈ X⁻¹ := mem_inv.mpr ⟨_,hx,rfl⟩
  exact ⟨mem_mul.mpr ⟨x,hx,_,hi,mul_inv_cancel _⟩,card_le_card_mul_right ⟨_,hi⟩⟩

/-- Conversely, a root made of differences supplies a box of the same
word length, with volume exactly the corresponding power of the size
of X. This comparison concerns difference roots, not arbitrary roots. -/
theorem rectangle_of_differences (X W : Finset G) (hx : X.Nonempty) (L : ℕ)
    (h : (X * X⁻¹)^(2*L) ⊆ W) :
    ∃ l : List (Finset G × Finset G), l.length = L ∧
      (l.map (fun b => b.1.card*b.2.card)).prod = X.card^(2*L) ∧
      let U := (l.map (fun b => b.1*b.2)).prod
      U.Nonempty ∧ U * U⁻¹ ⊆ W := by
  refine ⟨List.replicate L (X,X⁻¹), List.length_replicate, ?_, ?_⟩
  · simp only [List.map_replicate, List.prod_replicate, card_inv, pow_mul, sq]
  · simp only [List.map_replicate, List.prod_replicate]
    have h1 := (diff_size X (card_pos.mpr hx)).1
    refine ⟨⟨1,one_mem_pow h1⟩,?_⟩
    rw [two_mul, pow_add] at h
    intro x he
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp he
    obtain ⟨z,hz,rfl⟩ := mem_inv.mp hb
    exact h (mem_mul.mpr ⟨_,ha,_,reverse_word (diff_symm X) L z hz,rfl⟩)

private theorem stage (A : Finset G) (ha : 1 ∈ A) (hs : A⁻¹ = A)
    (L r p d K : ℕ) (hd : (A^(r+1)).card ≤ K^d*A.card)
    (l : List (Finset G × Finset G)) (hl : l.length = L)
    (hv : A.card^(2*L) ≤ K^p * (l.map (fun q => q.1.card*q.2.card)).prod)
    (hu : (l.map (fun q : Finset G × Finset G => q.1*q.2)).prod.Nonempty)
    (hw : let U := (l.map (fun q => q.1*q.2)).prod
          U * U⁻¹ ⊆ A^r) :
    ∃ T ⊆ A^2, (∃ X : Finset G, X.Nonempty ∧ T = X * X⁻¹) ∧ 1 ∈ T ∧ T⁻¹ = T ∧ A.card ≤ K^(p+d*(2*L))*T.card ∧ T^(2*L) ⊆ A^r := by
  have he : (A⁻¹ * A^r).card ≤ K^d*A.card := by rw [hs, ← pow_succ']; exact hd
  obtain ⟨X,hx,hc,ht⟩ := rectangle A (A^r) ha L (K^p) (K^d) he l hl hu hv hw
  have hp : 0 < X.card := by
    by_contra! h
    have hz : X.card = 0 := by omega
    rw [hz,mul_zero] at hc
    exact (card_pos.mpr ⟨_,ha⟩).not_ge hc
  obtain ⟨h1,h2⟩ := diff_size X hp
  refine ⟨X * X⁻¹, ?_,⟨X,card_pos.mp hp,rfl⟩,h1,diff_symm X,?_,ht⟩
  · rw [sq]
    have h := inv_subset_inv hx
    rw [hs] at h
    exact mul_subset_mul hx h
  · rw [pow_add, pow_mul K d]
    exact hc.trans (Nat.mul_le_mul_left _ h2)

/-- Six independent factors, with pairwise right quotients of their ordered
products in A⁴. A list item records two consecutive factors. -/
def H1 : Prop :=
  ∃ p : ℕ, ∀ (G : Type) [Group G] [DecidableEq G], (∃ x y : G, x*y ≠ y*x) →
    ∀ m : ℕ, 1 ≤ m → ∀ A : Finset G, IsApproximateSubgroup ((2:ℝ)^m) (A : Set G) →
      ∃ l : List (Finset G × Finset G), l.length = 3 ∧
        A.card^6 ≤ (2^m)^p * (l.map (fun q => q.1.card*q.2.card)).prod ∧
        let U := (l.map (fun q => q.1*q.2)).prod
        U.Nonempty ∧ U * U⁻¹ ⊆ A^4

/-- Eight independent factors with the more generous target T⁶. Here T is
itself a difference set, and the loss is measured by its seventh power. -/
def H2 : Prop :=
  ∃ q : ℕ, ∀ (G : Type) [Group G] [DecidableEq G], (∃ x y : G, x*y ≠ y*x) →
    ∀ X : Finset G, X.Nonempty →
      let T := X * X⁻¹
      ∀ M : ℕ, 1 ≤ M → (T^7).card ≤ M*T.card →
        ∃ l : List (Finset G × Finset G), l.length = 4 ∧
          T.card^8 ≤ M^q * (l.map (fun b => b.1.card*b.2.card)).prod ∧
          let U := (l.map (fun b => b.1*b.2)).prod
          U.Nonempty ∧ U * U⁻¹ ⊆ T^6

private theorem growth (m : ℕ) (A : Finset G)
    (ha : IsApproximateSubgroup ((2:ℝ)^m) (A : Set G)) (r : ℕ) :
    (A^(r+1)).card ≤ ((2:ℕ)^m)^r*A.card := by
  have h := ha.card_pow_le (n := r+1)
  rw [Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem main : H1 → H2 → OMA.R_Green29_green_29_R1.H2 := by
  rintro ⟨p,hfirst⟩ ⟨q,hsecond⟩
  let a := p+4*6
  let b := q+8
  let c := a+(5+a)*b
  have hc : 0 < (c:ℝ) := by unfold c a b; positivity
  refine ⟨1,c,zero_lt_one,hc,?_⟩
  intro G _ _ hnc m hm A ha
  let K : ℕ := 2^m
  have h1 : 1 ∈ A := ha.one_mem
  have hs : A⁻¹ = A := by
    apply Finset.coe_injective
    rw [Finset.coe_inv]
    exact ha.inv_eq_self
  obtain ⟨l,hl,hv,hu,hw⟩ := hfirst G hnc m hm A ha
  obtain ⟨T,ht,⟨X,hx,hxt⟩,ht1,hts,hsize,ht6⟩ :=
    stage A h1 hs 3 4 p 4 K (growth m A ha 4) l hl hv hu hw
  change T^6 ⊆ A^4 at ht6
  change A.card ≤ K^a*T.card at hsize
  let M := K^(5+a)
  have hM : 1 ≤ M := by
    show 0 < M
    unfold M K; positivity
  have h7 : (T^7).card ≤ M*T.card := by
    have hsub : T^7 ⊆ A^6 := by
      change T^(6+1) ⊆ A^(4+2)
      rw [pow_succ T 6, pow_add A 4 2]
      exact mul_subset_mul ht6 ht
    calc
      _ ≤ (A^6).card := card_le_card hsub
      _ ≤ K^5*A.card := growth m A ha 5
      _ ≤ K^5*(K^a*T.card) := Nat.mul_le_mul_left _ hsize
      _ = M*T.card := by unfold M; rw [pow_add K 5 a, mul_assoc]
  have h := hsecond G hnc X hx
  dsimp only at h
  rw [← hxt] at h
  obtain ⟨l',hl',hv',hu',hw'⟩ := h M hM h7
  obtain ⟨S,_,_,_,_,hsmall,hprod⟩ := stage T ht1 hts 4 6 q 1 M
    (by rw [pow_one]; exact h7) l' hl' hv' hu' hw'
  change T.card ≤ M^b*S.card at hsmall
  have hn : A.card ≤ K^c*S.card := by
    refine hsize.trans ((Nat.mul_le_mul_left _ hsmall).trans_eq ?_)
    unfold c M
    rw [pow_add K a ((5+a)*b), pow_mul K (5+a) b, mul_assoc]
  refine ⟨S, ?_, hprod.trans ht6⟩
  rw [one_mul, Real.rpow_neg (by positivity), Real.rpow_natCast]
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  unfold K at hn
  exact_mod_cast hn

end OMA.R_Green29_green_29_R1_H2_R2
