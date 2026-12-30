import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1_H2_R2
import Mathlib

/-!
# Hamilton paths on a prime-power number of vertices

Credit: @mjkang-estrella

The root is Lovász's question, as formalized at
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/LovaszConjecture.lean
(see https://en.wikipedia.org/wiki/Lov%C3%A1sz_conjecture ).
This is the known-result step isolated by @samuelmichelich in
https://github.com/lefttosolve2/open-math-agents/pull/202844 .
The result for at least three vertices follows from Theorem 1.1 of
Maghsoudi, Marušič and Miraftab, https://arxiv.org/pdf/2611.13415v1 .
The proof here builds on their inductive strategy and their cyclic-layer
lemma. Earlier work includes Witte on Cayley digraphs of p-groups,
https://doi.org/10.1016/0095-8956(86)90068-7 , and Zhang, Lemma 2.3,
https://doi.org/10.37236/4034 .

We give a different proof of the lifting step. Work with a minimal invariant
strongly connected subrelation. If a vertex has several outgoing arcs,
removing each arc orbit separately produces additive potentials by passing
from a return subgroup to a maximal subgroup. Normalize each potential to
give its deleted orbit increment one. Their sum increases by one on leaving
the chosen layer and is constant on all other arcs. The subgroup preserving
the sum is strictly smaller and still acts transitively on each set of
successors. This gives descent without explicit cyclic coordinates.

For the outer induction take a point stabilizer element w of minimal central
series height acting nontrivially. Its normal closure J has the same orbits
as the intersection with the preceding central-series term. That intersection
acts freely modulo the kernel. After lifting a tour from the J-orbits, the
potential obstruction vanishes because each conjugate of w fixes a vertex.
This proves the directed statement and covers the two-vertex case too.
The final simple path is a maximal initial segment of the tour.
-/

open Relation MulAction
namespace PrimePowerTours

variable {p : ℕ} [Fact p.Prime] {A X : Type} [Group A] [Finite A] [MulAction A X]

/-- A proper subgroup of a finite p-group lies in the kernel of a nonzero
additive character to the field with p elements. -/
lemma character (hp : IsPGroup p A) (H : Subgroup A) (hh : H ≠ ⊤) :
    ∃ c : A → ZMod p, (∀ a b, c (a*b) = c a + c b) ∧
      (∀ a ∈ H, c a = 0) ∧ ∃ a, c a ≠ 0 := by
  classical
  obtain ⟨M, hm, hl⟩ := (eq_top_or_exists_le_coatom H).resolve_left hh
  have := hp.isNilpotent
  have := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm
  let q := QuotientGroup.mk' M
  have he (g : A) : q g = 1 ↔ g ∈ M := QuotientGroup.eq_one_iff g
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective M
  obtain ⟨a,ha⟩ : ∃ a : A, a ∉ M := by
    by_contra! h
    exact hm.1 (top_unique fun b _ => h b)
  have hne := mt (he a).mp ha
  have : Nontrivial (A ⧸ M) := ⟨q a, 1, hne⟩
  let := Fintype.ofFinite (A ⧸ M)
  have hd : p ∣ Fintype.card (A ⧸ M) := by
    obtain ⟨n,hn,heq⟩ := (hp.to_quotient M).nontrivial_iff_card.mp inferInstance
    rw [← Nat.card_eq_fintype_card, heq]
    exact dvd_pow_self _ hn.ne'
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card p hd
  have hgen : Subgroup.zpowers u = ⊤ := by
    let L := (Subgroup.zpowers u).comap q
    have hlt : M < L := by
      refine lt_of_le_not_ge (fun b hb => ?_) ?_
      · change q b ∈ Subgroup.zpowers u
        rw [(he b).mpr hb]
        exact Subgroup.one_mem _
      · intro h
        obtain ⟨g,hg⟩ := hs u
        have hg' : g ∈ L := show q g ∈ Subgroup.zpowers u from
          hg.symm ▸ Subgroup.mem_zpowers u
        have hone := hg.symm.trans ((he g).mpr (h hg'))
        exact (Fact.out : p.Prime).ne_one (hu.symm.trans (by rw [hone, orderOf_one]))
    apply top_unique
    intro b _
    obtain ⟨g,rfl⟩ := hs b
    exact show g ∈ L from (hm.2 L hlt).symm ▸ Subgroup.mem_top g
  have hc := (orderOf_eq_card_of_zpowers_eq_top hgen).symm.trans hu
  let e : (A ⧸ M) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hc (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
      ZMod.card])
  refine ⟨fun g => (e (q g)).toAdd, ?_, ?_, a, ?_⟩
  · intro g h
    dsimp only
    rw [map_mul, map_mul]
    rfl
  · intro g hg
    dsimp only
    rw [(he g).mpr (hl hg), map_one]
    rfl
  · intro h
    apply hne
    exact e.injective (by rw [map_one]; exact congrArg Multiplicative.ofAdd h)

def Strong (R : X → X → Prop) := ∀ x y, ReflTransGen R x y
def Serial (R : X → X → Prop) := ∀ x, ∃ y, R x y
def UniqueNext (R : X → X → Prop) := ∀ x y z, R x y → R x z → y = z
def Preserves (A : Type) [Group A] [MulAction A X] (R : X → X → Prop) :=
  ∀ (g : A) x y, R x y → R (g • x) (g • y)
def Across (A : Type) [Group A] [MulAction A X] (R : X → X → Prop) :=
  ∀ x y, ∃ g : A, ReflTransGen R x (g • y)
def Parallel (A : Type) [Group A] [MulAction A X] (R : X → X → Prop) :=
  ∀ x y z, R x y → R x z → ∃ g : A, g • y = z
def RegularOnOrbits (A : Type) (X : Type) [Group A] [MulAction A X] :=
  ∀ (g : A) (x : X), g • x = x → ∀ z : X, g • z = z

variable {R : X → X → Prop}

omit [Finite A] in
lemma Preserves.moves (h : Preserves A R) (g : A) {x y : X} (r : ReflTransGen R x y) :
    ReflTransGen R (g • x) (g • y) :=
  ReflTransGen.lift (fun a => g • a) (p := R) (h g) _ _ r

/-- A potential separating components, equivariant up to additive constants.
The only connectivity assumption here concerns the *orbits*. -/
lemma obstruction (hp : IsPGroup p A) (h : Preserves A R) (d : Across A R)
    (bad : ¬ Strong R) :
    ∃ f : X → ZMod p, (∀ x y, R x y → f y = f x) ∧
      (∀ (g : A) (x y : X), f (g • x) - f x = f (g • y) - f y) ∧
      ∃ (g : A) (x : X), f (g • x) ≠ f x := by
  unfold Strong at bad
  push Not at bad
  obtain ⟨v,w,hvw⟩ := bad
  let B : A → Prop := fun g => ReflTransGen R v (g • v)
  have one : B 1 := by simp only [B, one_smul]; exact .refl
  have mul : ∀ {a b}, B a → B b → B (a*b) := by
    intro a b ha hb
    unfold B at *
    rw [mul_smul]
    exact ha.trans (h.moves a hb)
  have inv : ∀ {a}, B a → B a⁻¹ := by
    intro a ha
    have pow (n : ℕ) : B (a^n) := by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ]; exact mul ih ha
    have e : a^(orderOf a-1) = a⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos a).ne', pow_orderOf_eq_one])
    rw [← e]
    exact pow _
  let H : Subgroup A := {carrier := B, one_mem' := one, mul_mem' := mul, inv_mem' := inv}
  have hh : H ≠ ⊤ := by
    intro he
    obtain ⟨g,hg⟩ := d v w
    have hi : B g⁻¹ := show g⁻¹ ∈ H from he.symm ▸ Subgroup.mem_top _
    apply hvw
    exact (show ReflTransGen R v (g⁻¹ • v) from hi).trans
      (by simpa using h.moves g⁻¹ hg)
  obtain ⟨c,cm,cH,a,ca⟩ := character hp H hh
  choose u hu using d v
  have key (x : X) (g : A) (r : ReflTransGen R v (g • x)) : c g = c (u x) := by
    obtain ⟨b,hb⟩ := d x v
    have kill (k : A) (hk : ReflTransGen R v (k • x)) : c k + c b = 0 := by
      rw [← cm]
      apply cH
      change ReflTransGen R v ((k*b) • v)
      rw [mul_smul]
      exact hk.trans (h.moves k hb)
    exact add_right_cancel ((kill g r).trans (kill (u x) (hu x)).symm)
  let f := fun x => -c (u x)
  have shift (g : A) (x : X) : f (g • x) - f x = c g := by
    have e := key x (u (g • x) * g) (by rw [mul_smul]; exact hu _)
    rw [cm] at e
    dsimp [f]
    rw [← e]
    abel
  refine ⟨f, ?_, fun g x y => (shift g x).trans (shift g y).symm, a, v, ?_⟩
  · intro x y r
    exact congrArg Neg.neg (key y (u x) ((hu x).tail (h _ _ _ r))).symm
  · intro e
    exact ca ((shift a v).symm.trans (sub_eq_zero.mpr e))

omit [Finite A] in
lemma shifted_eq (f : X → ZMod p) (sh : ∀ (g : A) (u v : X),
    f (g • u) - f u = f (g • v) - f v) (g : A) (a b : X) :
    f (g • b) - f (g • a) = f b - f a := by
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact sh g b a

lemma potential [Finite X] (hp : IsPGroup p A) (reg : RegularOnOrbits A X)
    (h : Preserves A R) (s : Strong R) (ser : Serial R) (par : Parallel A R)
    (minim : ∀ D : X → X → Prop, D ≤ R → Preserves A D → Strong D → Serial D → R ≤ D)
    (x y : X) (xy : R x y) (other : ∃ z, R x z ∧ z ≠ y) :
    ∃ f : X → ZMod p,
      (∀ (g : A) (a b : X), f (g • a) - f a = f (g • b) - f b) ∧
      f y - f x = 1 ∧ (∀ z, R x z → z ≠ y → f z = f x) ∧
      ∀ u v, R u v → (¬ ∃ g : A, g • x = u) → f v = f u := by
  obtain ⟨z,xz,zy⟩ := other
  let D := fun a b => R a b ∧ ¬∃ g : A, g • x = a ∧ g • y = b
  have dh : Preserves A D := by
    rintro g a b ⟨r,n⟩
    refine ⟨h g a b r, ?_⟩
    rintro ⟨t,tx,ty⟩
    exact n ⟨g⁻¹*t, by rw [mul_smul, tx, inv_smul_smul],
      by rw [mul_smul, ty, inv_smul_smul]⟩
  have keep (b : X) (r : R x b) (ne : b ≠ y) : D x b := by
    refine ⟨r, ?_⟩
    rintro ⟨g,gx,gy⟩
    exact ne (gy.symm.trans (reg g x gx y))
  have ds : Serial D := by
    intro u
    obtain ⟨v,r⟩ := ser u
    by_cases hv : ∃ g : A, g • x = u ∧ g • y = v
    · obtain ⟨g,rfl,_⟩ := hv
      exact ⟨_, dh g _ _ (keep z xz zy)⟩
    · exact ⟨v, r, hv⟩
  have across : Across A D := by
    intro a b
    induction s a b with
    | refl => exact ⟨1, by rw [one_smul]⟩
    | @tail c b _ cb ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨e,ce⟩ := ds c
      obtain ⟨g,hg⟩ := par c b e cb ce.1
      exact ⟨t*g, by rw [mul_smul, hg]; exact ht.tail (dh t c e ce)⟩
  have bad : ¬ Strong D := by
    intro hd
    exact (minim D (fun _ _ r => r.1) dh hd ds x y xy).2
      ⟨1,one_smul _ _,one_smul _ _⟩
  obtain ⟨f,flat,sh,g,a,moved⟩ := obstruction hp dh across bad
  have ne : f y - f x ≠ 0 := by
    intro e
    apply moved
    generalize g • a = b
    induction s a b with
    | refl => rfl
    | @tail u v _ r ih =>
      refine Eq.trans ?_ ih
      by_cases hc : ∃ t : A, t • x = u ∧ t • y = v
      · obtain ⟨t,rfl,rfl⟩ := hc
        exact sub_eq_zero.mp ((shifted_eq f sh t x y).trans e)
      · exact flat u v ⟨r,hc⟩
  refine ⟨fun a => f a / (f y - f x), ?_, ?_, ?_, ?_⟩
  · intro t u v
    dsimp only
    rw [← sub_div, ← sub_div, sh t u v]
  · dsimp only
    rw [← sub_div, div_self ne]
  · intro b r n
    exact congrArg (· / (f y - f x)) (flat _ _ (keep b r n))
  · intro u v r n
    exact congrArg (· / (f y - f x)) (flat _ _ ⟨r, fun ⟨t,tx,_⟩ => n ⟨t,tx⟩⟩)

/-- Sum over the fan at a branching point. Each arc leaving that orbit has
total increment one, and all other arcs have zero increment. -/
lemma descend [Finite X] (hp : IsPGroup p A) (reg : RegularOnOrbits A X)
    (h : Preserves A R) (s : Strong R) (ser : Serial R) (par : Parallel A R)
    (minim : ∀ D : X → X → Prop, D ≤ R → Preserves A D → Strong D → Serial D → R ≤ D)
    (branch : ¬ UniqueNext R) :
    ∃ B : Subgroup A, B ≠ ⊤ ∧ Parallel B R := by
  classical
  unfold UniqueNext at branch
  push Not at branch
  obtain ⟨x,y,z,xy,xz,ne⟩ := branch
  let Y := {v : X // R x v}
  let := Fintype.ofFinite Y
  have other (v : Y) : ∃ w, R x w ∧ w ≠ v.val := by
    by_cases hy : y = v.val
    · exact ⟨z,xz, by rw [← hy]; exact ne.symm⟩
    · exact ⟨y,xy,hy⟩
  choose f shift incr outside away using
    fun v : Y => potential hp reg h s ser par minim x v.val v.property (other v)
  let F := fun a => ∑ v : Y, f v a
  have sh (g : A) (a b : X) : F (g • a) - F a = F (g • b) - F b := by
    simp only [F, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => shift v g a b
  have jump (a b : X) (ab : R a b) (hx : ∃ g : A, g • x = a) : F b - F a = 1 := by
    obtain ⟨g,rfl⟩ := hx
    let v : Y := ⟨g⁻¹ • b, by simpa using h g⁻¹ _ _ ab⟩
    have e : g • v.val = b := smul_inv_smul _ _
    rw [← e, shifted_eq F sh]
    simp only [F, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single v]
    · exact incr v
    · intro w _ nw
      exact sub_eq_zero.mpr (outside w v.val v.property fun e' => nw (Subtype.ext e'.symm))
    · simp
  have flat (a b : X) (ab : R a b) (hx : ¬ ∃ g : A, g • x = a) : F b = F a :=
    Finset.sum_congr rfl fun v _ => away v a b ab hx
  let B : Subgroup A := {
    carrier := {g | ∀ a : X, F (g • a) = F a}
    one_mem' := by intro a; rw [one_smul]
    mul_mem' := by
      intro g u hg hu a
      rw [mul_smul, hg _, hu _]
    inv_mem' := by
      intro g hg a
      simpa using (hg (g⁻¹ • a)).symm
  }
  refine ⟨B, ?_, ?_⟩
  · intro eq
    have diff : F y ≠ F x :=
      sub_ne_zero.mp (by rw [jump x y xy ⟨1,one_smul _ _⟩]; exact one_ne_zero)
    have reach (a : X) : F a = F y := by
      induction s y a with
      | refl => rfl
      | @tail u v _ r ih =>
        refine (flat u v r ?_).trans ih
        rintro ⟨g,rfl⟩
        have hg : g ∈ B := eq.symm ▸ Subgroup.mem_top _
        exact diff (ih.symm.trans (hg x))
    exact diff (reach x).symm
  · intro u a b ua ub
    obtain ⟨g,rfl⟩ := par u a b ua ub
    refine ⟨⟨g, ?_⟩,rfl⟩
    intro v
    apply sub_eq_zero.mp
    rw [sh g v a]
    by_cases e : ∃ t : A, t • x = u
    · exact sub_eq_zero.mpr (sub_left_inj.mp
        ((jump _ _ ub e).trans (jump _ _ ua e).symm))
    · rw [flat _ _ ua e, flat _ _ ub e, sub_self]

lemma card_drop (B : Subgroup A) (hb : B ≠ ⊤) : Nat.card B < Nat.card A := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective B.subtype B.subtype_injective
  intro hs
  apply hb
  apply top_unique
  intro a _
  obtain ⟨b,rfl⟩ := hs a
  exact b.property

def Tour (R : X → X → Prop) :=
  ∃ S : X → X → Prop, S ≤ R ∧ Strong S ∧ Serial S ∧ UniqueNext S

/-- The lifting theorem for cyclically arranged layers with a p-group of
translations. The orbit set is implicit, with no choice of coordinates. -/
theorem layered [Finite X] (hp : IsPGroup p A) (reg : RegularOnOrbits A X)
    (h : Preserves A R) (s : Strong R) (ser : Serial R) (par : Parallel A R) :
    Tour R := by
  classical
  induction hn : Nat.card A using Nat.strong_induction_on generalizing A R with
  | h n ih =>
    let W : Set (X → X → Prop) :=
      {D | D ≤ R ∧ Preserves A D ∧ Strong D ∧ Serial D}
    obtain ⟨D,⟨dr,dh,ds,dt⟩,dm⟩ := (Set.toFinite W).exists_minimal ⟨R,le_rfl,h,s,ser⟩
    by_cases e : UniqueNext D
    · exact ⟨D,dr,ds,dt,e⟩
    have dp : Parallel A D :=
      fun a b c ab ac => par a b c (dr a b ab) (dr a c ac)
    obtain ⟨B,hb,pb⟩ := descend hp reg dh ds dt dp
      (fun E ed eh es et => dm ⟨ed.trans dr,eh,es,et⟩ ed) e
    have drop : Nat.card B < n := hn ▸ card_drop B hb
    have rb : RegularOnOrbits B X := fun g a => reg g.val a
    have tb : Preserves B D := fun g => dh g.val
    obtain ⟨U,ud,us,ut,ue⟩ := ih _ drop (hp.to_subgroup B) rb tb ds dt pb rfl
    exact ⟨U,ud.trans dr,us,ut,ue⟩
open commutatorElement

/-- Conjugates of a point stabilizer element all have fixed points.
An additive shift from the obstruction lemma must vanish on each. -/
lemma force (hp : IsPGroup p A) (w : A) (v : X) (fix : w • v = v)
    (h : Preserves (Subgroup.normalClosure {w}) R)
    (d : Across (Subgroup.normalClosure {w}) R) : Strong R := by
  classical
  let J := Subgroup.normalClosure ({w} : Set A)
  by_contra bad
  obtain ⟨f,_,sh,g,a,move⟩ := obstruction (hp.to_subgroup J) h d bad
  have key (k : A) (hk : k ∈ J) : ∀ x : X, f (k • x) = f x := by
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      obtain ⟨u,hu,hc'⟩ := Group.mem_conjugatesOfSet_iff.mp hk
      obtain ⟨c,hc⟩ := isConj_iff.mp hc'
      have he : k • (c • v) = c • v := by
        have hu' : u = w := hu
        rw [← hc,hu',mul_smul,inv_smul_smul,mul_smul,fix]
      intro x
      have ht := sh (⟨k,Subgroup.conjugatesOfSet_subset_normalClosure hk⟩ : J) x (c • v)
      simp only [Subgroup.smul_def, he, sub_self, sub_eq_zero] at ht
      exact ht
    | one => simp
    | mul a b _ _ ia ib => intro x; rw [mul_smul,ia,ib]
    | inv a _ ia => intro x; simpa using (ia (a⁻¹ • x)).symm
  exact move (key g.val g.property a)

def TransitiveOn (A X : Type) [Group A] [MulAction A X] :=
  ∀ x y : X, ∃ g : A, g • x = y

/-- Find the lowest stage at which a point stabilizer acts nontrivially.
At the preceding stage the action is free modulo its kernel. -/
lemma height (hp : IsPGroup p A) (bad : ¬ RegularOnOrbits A X) :
    ∃ (n : ℕ) (w : A) (v u : X), w ∈ Subgroup.upperCentralSeries A (n+1) ∧
      w • v = v ∧ w • u ≠ u ∧ RegularOnOrbits (Subgroup.upperCentralSeries A n) X := by
  classical
  let P (n : ℕ) := ¬ RegularOnOrbits (Subgroup.upperCentralSeries A n) X
  have ex : ∃ n, P n := by
    obtain ⟨n,hn⟩ := hp.isNilpotent.nilpotent'
    refine ⟨n, fun h => bad fun g => h ⟨g, hn.symm ▸ Subgroup.mem_top _⟩⟩
  have z : ¬P 0 := by
    intro h
    apply h
    intro g _ _ x
    have he : g.val = 1 := by simpa using g.property
    rw [Subgroup.smul_def,he,one_smul]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find ex ≠ 0 from fun e => z (e ▸ Nat.find_spec ex))
  have hn0 := Nat.find_min ex (show n < Nat.find ex by omega)
  have hn1 := Nat.find_spec ex
  rw [hn] at hn1
  unfold P RegularOnOrbits at hn1
  push Not at hn1
  obtain ⟨g,v,gv,u,gu⟩ := hn1
  exact ⟨n,g.val,v,u,g.property,gv,gu,not_not.mp hn0⟩

omit [Finite A] in
/-- The normal closure of w and its intersection with the preceding
central-series term have the same vertex orbits. -/
lemma orbit_match (tr : TransitiveOn A X) {n : ℕ} {w : A} {v : X}
    (hw : w ∈ Subgroup.upperCentralSeries A (n+1)) (fix : w • v = v)
    (j : Subgroup.normalClosure ({w} : Set A)) (x : X) :
    ∃ b : (Subgroup.normalClosure ({w} : Set A) ⊓ Subgroup.upperCentralSeries A n : Subgroup A),
      b • x = j • x := by
  let J := Subgroup.normalClosure ({w} : Set A)
  let N := J ⊓ Subgroup.upperCentralSeries A n
  have wJ : w ∈ J := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have rep (a : X) : ∃ b : N, b • a = w • a := by
    obtain ⟨g,rfl⟩ := tr v a
    have m1 : ⁅w,g⁆ ∈ J := by
      rw [commutatorElement_def, mul_assoc, mul_assoc]
      exact J.mul_mem wJ (by rw [← mul_assoc]
                             exact Subgroup.Normal.conj_mem inferInstance _ (J.inv_mem wJ) _)
    refine ⟨⟨⁅w,g⁆,m1,Subgroup.mem_upperCentralSeries_succ_iff.mp hw g⟩, ?_⟩
    have hi : w⁻¹ • v = v := inv_smul_eq_iff.mpr fix.symm
    simp only [Subgroup.smul_def, commutatorElement_def, mul_smul, inv_smul_smul,hi]
  have key (k : A) (hk : k ∈ J) : ∀ a : X, ∃ b : N, b • a = k • a := by
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      obtain ⟨u,hu,hu'⟩ := Group.mem_conjugatesOfSet_iff.mp hk
      obtain ⟨c,rfl⟩ := isConj_iff.mp hu'
      have e : u = w := hu
      intro a
      obtain ⟨b,hb⟩ := rep (c⁻¹ • a)
      refine ⟨⟨c*b.val*c⁻¹,Subgroup.Normal.conj_mem inferInstance _ b.property _⟩, ?_⟩
      change (c * b.val * c⁻¹) • a = _
      simp only [Subgroup.smul_def] at hb
      rw [mul_smul,mul_smul,hb,e,mul_smul,mul_smul]
    | one => exact fun a => ⟨1, by simp⟩
    | mul c d _ _ ic id =>
      intro a
      obtain ⟨b,hb⟩ := id a
      obtain ⟨t,ht⟩ := ic (d • a)
      exact ⟨t*b, by rw [mul_smul,hb,ht,mul_smul]⟩
    | inv c _ ic =>
      intro a
      obtain ⟨b,hb⟩ := ic (c⁻¹ • a)
      exact ⟨b⁻¹, inv_smul_eq_iff.mpr (by simpa using hb.symm)⟩
  exact key j.val j.property x

section Blocks

variable (J : Subgroup A) [J.Normal]

omit [Finite A] in
/-- The natural action of A on the J-orbits. -/
abbrev blockAction : MulAction A (orbitRel.Quotient J X) where
  smul g := Quotient.map (fun x => g • x) (by
    intro x y h
    obtain ⟨j,hj⟩ := orbitRel_apply.mp h
    apply orbitRel_apply.mpr
    refine ⟨⟨g*j.val*g⁻¹,Subgroup.Normal.conj_mem inferInstance _ j.property _⟩, ?_⟩
    change (g*j.val*g⁻¹) • (g • y) = g • x
    rw [mul_smul,inv_smul_smul,mul_smul,← hj]
    rfl)
  one_smul := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk (orbitRel J X)) (one_smul A x)
  mul_smul := by
    intro g t x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk (orbitRel J X)) (mul_smul g t x)

end Blocks

variable {Y : Type}

def project (q : X → Y) (R : X → X → Prop) (a b : Y) : Prop :=
  ∃ u v, R u v ∧ q u = a ∧ q v = b

omit [Finite A] in
lemma project_good [MulAction A Y] (q : X → Y) (onto : Function.Surjective q)
    (equiv : ∀ (g : A) x, q (g • x) = g • q x)
    (tr : TransitiveOn A X) (h : Preserves A R) (s : Strong R) (se : Serial R) :
    TransitiveOn A Y ∧ Preserves A (project q R) ∧ Strong (project q R) ∧
      Serial (project q R) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨y,rfl⟩ := onto v
    obtain ⟨g,rfl⟩ := tr x y
    exact ⟨g,(equiv g x).symm⟩
  · rintro g _ _ ⟨x,y,r,rfl,rfl⟩
    exact ⟨_,_,h g x y r,equiv _ _,equiv _ _⟩
  · intro u v
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨y,rfl⟩ := onto v
    exact ReflTransGen.lift q (r := R) (p := project q R)
      (fun a b r => ⟨a,b,r,rfl,rfl⟩) x y (s x y)
  · intro u
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨y,r⟩ := se x
    exact ⟨q y,x,y,r,rfl,rfl⟩

omit [Finite A] in
lemma lift_tour (q : X → Y)
    (fib : ∀ x y, q x = q y ↔ ∃ g : A, g • y = x)
    (h : Preserves A R) (t : Tour (project q R)) :
    ∃ D : X → X → Prop, D ≤ R ∧ Preserves A D ∧ Across A D ∧ Serial D ∧ Parallel A D := by
  obtain ⟨S,sub,s,se,un⟩ := t
  let D := fun x y => R x y ∧ S (q x) (q y)
  have step (x : X) (b : Y) (hb : S (q x) b) : ∃ y, D x y ∧ q y = b := by
    obtain ⟨u,v,r,hu,hv⟩ := sub _ _ hb
    obtain ⟨g,rfl⟩ := (fib x u).mp hu.symm
    have eq : q (g • v) = b := ((fib _ _).mpr ⟨g,rfl⟩).trans hv
    exact ⟨_,⟨h g _ _ r,eq.symm ▸ hb⟩,eq⟩
  refine ⟨D,fun _ _ r => r.1,?_,?_,?_,?_⟩
  · intro g x y r
    refine ⟨h g x y r.1,?_⟩
    rw [(fib (g • x) x).mpr ⟨g,rfl⟩,(fib (g • y) y).mpr ⟨g,rfl⟩]
    exact r.2
  · intro x y
    have reach (b : Y) : ∃ z, ReflTransGen D x z ∧ q z = b := by
      induction s (q x) b with
      | refl => exact ⟨x,.refl,rfl⟩
      | @tail a b _ ab ih =>
        obtain ⟨u,r,rfl⟩ := ih
        obtain ⟨v,d,e⟩ := step u b ab
        exact ⟨v,r.tail d,e⟩
    obtain ⟨z,r,e⟩ := reach (q y)
    obtain ⟨g,rfl⟩ := (fib z y).mp e
    exact ⟨g,r⟩
  · intro x
    obtain ⟨b,hb⟩ := se (q x)
    obtain ⟨y,d,_⟩ := step x b hb
    exact ⟨y,d⟩
  · intro x y z r t
    exact (fib z y).mp (un _ _ _ t.2 r.2)

lemma transitive_tour [Finite X] (hp : IsPGroup p A)
    (tr : TransitiveOn A X) (h : Preserves A R) (s : Strong R) (se : Serial R) :
    Tour R := by
  classical
  induction hn : Nat.card X using Nat.strong_induction_on generalizing X with
  | h m ih =>
    by_cases reg : RegularOnOrbits A X
    · exact layered hp reg h s se (fun _ y z _ _ => tr y z)
    obtain ⟨n,w,v,u,hu,fix,moves,reg0⟩ := height hp reg
    let J := Subgroup.normalClosure ({w} : Set A)
    let N := J ⊓ Subgroup.upperCentralSeries A n
    let Y := orbitRel.Quotient J X
    let q : X → Y := Quotient.mk (orbitRel J X)
    let := blockAction (X := X) J
    have onto : Function.Surjective q := Quotient.mk_surjective
    have fib (x y : X) : q x = q y ↔ ∃ j : J, j • y = x :=
      Quotient.eq.trans orbitRel_apply
    have drop : Nat.card Y < m := by
      let := Fintype.ofFinite X
      let := Fintype.ofFinite Y
      rw [← hn,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_surjective_not_injective q onto fun inj => moves (inj ?_)
      exact (fib _ _).mpr ⟨⟨w,Subgroup.subset_normalClosure (Set.mem_singleton _)⟩,rfl⟩
    obtain ⟨tr',h',s',se'⟩ := project_good q onto (fun (g : A) x => rfl) tr h s se
    obtain ⟨D,dr,dh,dd,de,dp⟩ := lift_tour q fib (show Preserves J R from fun g => h g.val)
      (ih _ drop tr' h' s' se' rfl)
    have ds := force hp w v fix dh dd
    have dn : Preserves N D := fun g => dh ⟨g.val,g.property.1⟩
    have pn : Parallel N D := by
      intro x y z xy xz
      obtain ⟨j,rfl⟩ := dp x y z xy xz
      exact orbit_match tr hu fix j y
    have rn : RegularOnOrbits N X := fun g => reg0 ⟨g.val,g.property.2⟩
    obtain ⟨L,ld,ls,le,lu⟩ := layered (hp.to_subgroup N) rn dn ds de pn
    exact ⟨L,ld.trans dr,ls,le,lu⟩

lemma sylow_transitive [Finite X] (tr : TransitiveOn A X)
    (P : Sylow p A) {k : ℕ} (hk : Nat.card X = p^k) :
    TransitiveOn P.toSubgroup X := by
  classical
  intro x y
  let H := stabilizer A x
  let B := P.toSubgroup
  have hi : H.index = p^k := by
    have all : orbit A x = Set.univ := Set.eq_univ_of_forall fun z => tr x z
    rw [← hk,← Set.ncard_univ,← all]
    exact index_stabilizer A x
  have dvd : H.index ∣ H.relIndex B * B.index := by
    rw [← Subgroup.inf_relIndex_right H B,Subgroup.relIndex_mul_index inf_le_right]
    exact Subgroup.index_dvd_of_le inf_le_left
  have cop : H.index.Coprime B.index := by
    rw [hi]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
  have le : H.index ≤ H.relIndex B := Nat.le_of_dvd (by
    change 0 < (stabilizer B x).index
    rw [index_stabilizer]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self x⟩) (cop.dvd_of_dvd_mul_right dvd)
  change H.index ≤ (stabilizer B x).index at le
  rw [hi,← hk,index_stabilizer B] at le
  have eq : orbit B x = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ]; exact le)
  exact show y ∈ orbit B x from eq.symm ▸ Set.mem_univ _

open SimpleGraph

lemma path_of_tour [Finite X] [DecidableEq X] (G : SimpleGraph X) (v : X)
    (t : Tour G.Adj) : ∃ (a b : X) (w : G.Walk a b), w.IsHamiltonian := by
  classical
  obtain ⟨S,sub,s,se,un⟩ := t
  let W : Set (Set X) := {U | ∃ (b : X) (w : G.Walk v b),
    w.support.Nodup ∧ U = {x | x ∈ w.support} ∧
      ∀ x ∈ U, x ≠ b → ∀ y, S x y → y ∈ U}
  have ne : W.Nonempty := by
    refine ⟨{v},v,.nil,by simp,by ext; simp,?_⟩
    intro x hx hn
    exact (hn hx).elim
  obtain ⟨U,⟨b,w,nd,e,good⟩,mx⟩ := (Set.toFinite W).exists_maximal ne
  have endmem : b ∈ U := by rw [e]; exact w.end_mem_support
  have closed (x : X) (hx : x ∈ U) (y : X) (r : S x y) : y ∈ U := by
    by_cases xb : x = b
    · subst x
      by_contra no
      have nw : y ∉ w.support := by rw [e] at no; exact no
      have bigger : insert y U ∈ W := by
        refine ⟨y,w.concat (sub b y r),?_,?_,?_⟩
        · rw [Walk.support_concat, List.nodup_append]
          exact ⟨nd, by simp, by simpa using fun a ha => (show a ≠ y from
            fun ay => nw (ay ▸ ha))⟩
        · ext a
          simp [e, or_comm]
        · intro a ha nay c ac
          have aU : a ∈ U := (Set.mem_insert_iff.mp ha).resolve_left nay
          by_cases h : a = b
          · subst a
            exact Set.mem_insert_iff.mpr (.inl (un _ _ _ ac r))
          · exact Set.mem_insert_iff.mpr (.inr (good a aU h c ac))
      exact no (mx bigger (Set.subset_insert _ _) (Set.mem_insert _ _))
    · exact good x hx xb y r
  refine ⟨v,b,w,(Walk.IsPath.mk' nd).isHamiltonian_of_mem ?_⟩
  intro a
  have all : a ∈ U := by
    induction s v a with
    | refl => rw [e]; exact w.start_mem_support
    | tail _ r ih => exact closed _ ih _ r
  rw [e] at all
  exact all

end PrimePowerTours

open PrimePowerTours SimpleGraph

theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R2.H1 := by
  classical
  intro V _ _ G _
  rintro ⟨p,k,hp,hk⟩ conn vt
  obtain ⟨v⟩ := conn.nonempty
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨v,v,.nil,Walk.IsHamiltonian.of_subsingleton⟩
  | inr h =>
    have : Fact p.Prime := ⟨hp⟩
    have : Finite (G ≃g G) := Finite.of_injective (fun f : G ≃g G => (f : V → V))
      (fun _ _ e => RelIso.ext (congrFun e))
    let P : Sylow p (G ≃g G) := Classical.choice Sylow.nonempty
    have tr : TransitiveOn (G ≃g G) V := vt
    have pt := sylow_transitive tr P ((Nat.card_eq_fintype_card).trans hk)
    have aut : Preserves P.toSubgroup G.Adj :=
      fun g _ _ r => g.val.map_adj_iff.mpr r
    have s : Strong G.Adj :=
      fun a b => (reachable_iff_reflTransGen a b).mp (conn.preconnected a b)
    have se : Serial G.Adj := by
      intro a
      obtain ⟨b,ne⟩ := exists_ne a
      obtain ⟨c,r,_⟩ := (s a b).cases_head.resolve_left ne.symm
      exact ⟨c,r⟩
    exact path_of_tour G v (transitive_tour P.isPGroup' pt aut s se)
