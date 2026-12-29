import OMAReductions.R_mo_325358_R1

-- Reduction mo-325358.R1.H1.R2 of step mo-325358.R1.H1
-- Credit: @kumagi
/-!
# Ordered separation by locally labelled partitions
Zhi-Wei Sun, MathOverflow 325358. See @UlteriorAI's parent reduction.
A competitor can be enlarged to one level of a nonzero mod-p character
on a subgroup. Use left translates of this subgroup as blocks. Each block
is coloured cyclically, and differences of colours within blocks are
translation invariant. This yields a directed separation problem.
An ordered list of maps acting by global colour increments suffices if
only the empty subword stays in the base class. The finite-difference
argument needs neither commutativity of the maps nor a free action.
-/
namespace OMA.R_mo_325358_R1_H1_R2
open Finset

/-- Residual separation problem on finite transitive sets. At least one
local difference fails to extend globally. Even after changing colour
origins independently within blocks there is no sequence of colour shifts
isolating the base class. -/
def H1 : Prop := ∀ (p e : ℕ) [Fact p.Prime], 2 < p → 2 ≤ e →
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
  ∀ (X : Type) [Finite X] [MulAction G X] (o : X),
  (∀ x : X, ∃ g : G, g • o = x) →
  ∀ (Y : Type) (q : X → Y), Function.Surjective q → Nat.card Y = p^e →
  (∀ g : G, ∀ x y : X, q x = q y ↔ q (g • x) = q (g • y)) →
  ∀ (I : Type) [Fintype I] (B : I → X → X → Prop) (c : I → X → ZMod p)
    (b : I → ZMod p), (∀ i, b i ≠ 0) →
  (∀ i, Equivalence (B i)) →
  (∀ i, ∀ g : G, ∀ x y : X, B i x y → B i (g • x) (g • y) ∧
    c i (g • y) - c i (g • x) = c i y - c i x) →
  (∀ x y, q x ≠ q y → ∃ i, B i x y ∧ c i y - c i x = b i) →
  (∃ i, ¬ ∃ f : X → ZMod p,
    (∀ x y, B i x y → f y - f x = c i y - c i x) ∧
    ∀ g : G, ∀ x y, f (g • y) - f (g • x) = f y - f x) →
  (∀ f : I → X → ZMod p, (∀ i x y, B i x y → f i y - f i x = c i y - c i x) →
    ¬ ∃ d : List (X → X), d.length = e*(p-1) ∧
      (∀ a ∈ d, ∀ i, ∃ z, ∀ x, f i (a x) = f i x + z) ∧
      ∀ s : List (X → X), s.Sublist d → s ≠ [] →
        q (s.foldl (fun x a => a x) o) ≠ q o) →
  e*(p-1) ≤ Fintype.card I

/-- Finite differences of products for possibly noncommuting transformations. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (X I : Type) [Fintype I]
    (f : I → X → ZMod p) (d : List (X → X)),
    (∀ a ∈ d, ∀ i, ∃ z, ∀ x, f i (a x) = f i x + z) →
    Fintype.card I < d.length →
    ∀ x : X, d.foldr (fun a h y => h y - h (a y)) (fun y => ∏ i, f i y) x = 0

variable {p : ℕ} [Fact p.Prime] {X I : Type}

lemma diff_sum (d : List (X → X)) {J : Type} (s : Finset J)
    (f : J → X → ZMod p) (x : X) :
    d.foldr (fun a h y => h y - h (a y)) (fun y => ∑ j ∈ s, f j y) x =
    ∑ j ∈ s, d.foldr (fun a h y => h y - h (a y)) (f j) x := by
  induction d generalizing x with
  | nil => rfl
  | cons a d ih => simp only [List.foldr_cons, ih, sum_sub_distrib]

lemma affine_diff (f : I → X → ZMod p) (d : List (X → X))
    (ha : ∀ a ∈ d, ∀ i, ∃ z, ∀ x, f i (a x) = f i x + z)
    (s : Finset I) (hs : s.card < d.length) (k : ZMod p) (x : X) :
    d.foldr (fun a h y => h y - h (a y)) (fun y => (∏ i ∈ s, f i y) * k) x = 0 := by
  classical
  induction d using List.reverseRecOn generalizing s k x with
  | nil => simp at hs
  | append_singleton d a ih =>
    choose z hz using ha a (by simp)
    have expand : (fun y => (∏ i ∈ s, f i y) * k - (∏ i ∈ s, f i (a y)) * k) =
        fun y => ∑ t ∈ s.powerset.erase s, (∏ i ∈ t, f i y) * (-(∏ i ∈ s \ t, z i) * k) := by
      funext y
      simp_rw [hz]
      rw [prod_add (fun i => f i y) z, ← sum_erase_add _ _ (mem_powerset_self s)]
      simp only [show s \ s = ∅ by simp,prod_empty,mul_one,add_mul,sum_mul]
      simp only [mul_neg,neg_mul,mul_assoc, sum_neg_distrib]
      ring
    rw [List.foldr_append]
    simp only [List.foldr_cons,List.foldr_nil]
    rw [expand, diff_sum d _ (fun t y => (∏ i ∈ t, f i y) * (-(∏ i ∈ s \ t, z i) * k))]
    apply sum_eq_zero
    intro t ht
    obtain ⟨ne,sub⟩ := mem_erase.mp ht
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub,ne⟩)
    apply ih (fun b hb => ha b (by simp [hb]))
    simp at hs
    omega

theorem H2_holds : H2 := by
  intro p _ X I _ f d ha hs x
  simpa using affine_diff f d ha univ (by simpa using hs) 1 x

lemma isolate (d : List (X → X)) (f : X → ZMod p) (o : X)
    (h : ∀ s : List (X → X), s.Sublist d → s ≠ [] → f (s.foldl (fun x a => a x) o) = 0) :
    d.foldr (fun a h y => h y - h (a y)) f o = f o := by
  induction d generalizing o with
  | nil => rfl
  | cons a d ih =>
    simp only [List.foldr_cons]
    rw [ih o (fun s hs => h s (hs.cons a)),
        ih (a o) (fun s hs _ => h (a :: s) (hs.cons_cons a) (by simp))]
    simpa using h [a] ((List.nil_sublist d).cons_cons a) (by simp)


variable {G : Type} [Group G] [Finite G]

/-- Choose a last layer over any proper subgroup, without assuming it normal. -/
lemma layer (hg : IsPGroup p G) (D : Subgroup G) (hd : D ≠ ⊤) :
    ∃ M : Subgroup G, D ≤ M ∧ M.index = p ∧ M.Normal := by
  have hp : p.Prime := Fact.out
  obtain ⟨n,hn⟩ := (hg.to_subgroup D).exists_card_eq
  obtain ⟨k,hk⟩ := hg.index D
  cases k with
  | zero => exact (hd (Subgroup.index_eq_one.mp (by simpa using hk))).elim
  | succ k =>
    have sz : Nat.card G = p * p^(k+n) := by
      rw [← D.index_mul_card,hk,hn,pow_succ',pow_add,mul_assoc]
    obtain ⟨M,hm,dm⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := k+n)
      (by rw [sz]; exact dvd_mul_left ..) D hn (by omega)
    have im : M.index = p := Nat.mul_right_cancel (pow_pos hp.pos (k+n))
      (by rw [← hm,M.index_mul_card,sz,hm])
    refine ⟨M,dm,im,Subgroup.normal_of_index_eq_minFac_card ?_⟩
    rw [im,sz,← pow_succ',hp.pow_minFac (Nat.succ_ne_zero _)]

/-- A local character nonzero at a specified element and vanishing on K. -/
lemma separate (hg : IsPGroup p G) (K : Subgroup G) (a : G) (ha : a⁻¹ ∉ K) :
    ∃ H : Subgroup G, ∃ χ : H →* Multiplicative (ZMod p), ∃ b : ZMod p,
      b ≠ 0 ∧ ∀ x : G, a⁻¹*x ∈ K → ∃ h : x ∈ H, (χ ⟨x,h⟩).toAdd = b := by
  let H := K ⊔ Subgroup.zpowers a
  have kh : K ≤ H := le_sup_left
  have ah : a ∈ H := (show Subgroup.zpowers a ≤ H from le_sup_right) (Subgroup.mem_zpowers a)
  have ne : K.subgroupOf H ≠ ⊤ := fun h =>
    ha (K.inv_mem (Subgroup.subgroupOf_eq_top.mp h ah))
  obtain ⟨M,km,im,nm⟩ := layer (hg.to_subgroup H) (K.subgroupOf H) ne
  let A : H := ⟨a,ah⟩
  have am : A ∉ M := by
    intro am
    have all : H ≤ M.map H.subtype := by
      refine sup_le (fun x hx => ⟨⟨x,kh hx⟩,km hx,rfl⟩) ?_
      exact Subgroup.zpowers_le.mpr ⟨A,am,rfl⟩
    apply (show p.Prime from Fact.out).ne_one
    apply im.symm.trans
    apply Subgroup.index_eq_one.mpr
    exact top_unique fun y _ => by
      obtain ⟨x,hx,e⟩ := all y.property
      exact (H.subtype_injective e : x = y) ▸ hx
  let E : (H ⧸ M) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (M.index_eq_card.symm.trans im) (Nat.card_zmod p)
  let χ := E.toMonoidHom.comp (QuotientGroup.mk' M)
  refine ⟨H,χ,(χ A).toAdd,?_,?_⟩
  · intro eq
    apply am
    apply (QuotientGroup.eq_one_iff _).mp
    apply E.injective
    rw [map_one]
    exact (show χ A = 1 from congrArg Multiplicative.ofAdd eq)
  · intro x hx
    have xh : x ∈ H := by simpa using H.mul_mem ah (kh hx)
    refine ⟨xh,?_⟩
    have eq : (A : H ⧸ M) = (⟨x,xh⟩ : H) := QuotientGroup.eq.mpr (km hx)
    exact congrArg (fun t => (E t).toAdd) eq.symm


/-- Extend the labelling across all left cosets. Only differences taken
inside a common block are used. -/
lemma colour (hg : IsPGroup p G) (K : Subgroup G) (a : G) (ha : a⁻¹ ∉ K) :
    ∃ (B : G → G → Prop) (c : G → ZMod p) (b : ZMod p),
      b ≠ 0 ∧ Equivalence B ∧
      (∀ g x y, B x y → B (g*x) (g*y) ∧ c (g*y) - c (g*x) = c y - c x) ∧
      ∀ x y, a⁻¹ * (x⁻¹*y) ∈ K → B x y ∧ c y - c x = b := by
  obtain ⟨H,χ,b,hb,sep⟩ := separate hg K a ha
  let q : G → G ⧸ H := fun x => ↑x
  have belong (x : G) : (q x).out⁻¹ * x ∈ H :=
    QuotientGroup.eq.mp (Quotient.out_eq (q x))
  let v (x : G) : H := ⟨_,belong x⟩
  let c (x : G) := (χ (v x)).toAdd
  have diff (x y : G) (h : x⁻¹*y ∈ H) : c y - c x = (χ ⟨_,h⟩).toAdd := by
    have e : q x = q y := QuotientGroup.eq.mpr h
    have ev : v x * ⟨_,h⟩ = v y := by
      apply Subtype.ext
      change (q x).out⁻¹*x*(x⁻¹*y) = (q y).out⁻¹*y
      rw [e]
      group
    dsimp only [c]
    rw [← ev,map_mul]
    exact add_sub_cancel_left _ _
  refine ⟨fun x y => q x = q y,c,b,hb,⟨fun _ => rfl,Eq.symm,Eq.trans⟩,?_,?_⟩
  · intro g x y e
    have h : x⁻¹*y ∈ H := QuotientGroup.eq.mp e
    have ex : (g*x)⁻¹*(g*y) = x⁻¹*y := by group
    have h' : (g*x)⁻¹*(g*y) ∈ H := ex.symm ▸ h
    refine ⟨QuotientGroup.eq.mpr h',?_⟩
    rw [diff _ _ h',diff _ _ h]
    exact congrArg (fun t => (χ t).toAdd) (Subtype.ext ex)
  · intro x y h
    obtain ⟨hh,e⟩ := sep _ h
    exact ⟨QuotientGroup.eq.mpr hh,(diff _ _ hh).trans e⟩

/-- An ordered sequence of length e(p-1) all of whose nonempty
subwords avoid D. Each level contributes p-1 copies of a lift. -/
lemma word (hg : IsPGroup p G) (D : Subgroup G) {e : ℕ} (he : D.index = p^e) :
    ∃ d : List G, d.length = e*(p-1) ∧ ∀ s : List G, s.Sublist d → s ≠ [] → s.prod ∉ D := by
  have hp : p.Prime := Fact.out
  induction e generalizing G with
  | zero =>
    refine ⟨[],by simp,?_⟩
    simp
  | succ e ih =>
    have hd : D ≠ ⊤ := fun h => (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero e)).ne
      ((Subgroup.index_eq_one.mpr h).symm.trans he)
    obtain ⟨M,dm,im,nm⟩ := layer hg D hd
    have rel : (D.subgroupOf M).index = p^e := by
      apply Nat.mul_right_cancel hp.pos
      calc
        _ = D.relIndex M * M.index := by rw [im]; rfl
        _ = _ := by rw [Subgroup.relIndex_mul_index dm,he,pow_succ]
    obtain ⟨d,sz,avoid⟩ := ih (hg.to_subgroup M) (D.subgroupOf M) rel
    let F : (G ⧸ M) ≃* Multiplicative (ZMod p) :=
      mulEquivOfPrimeCardEq (M.index_eq_card.symm.trans im) (Nat.card_zmod p)
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective M (F.symm (Multiplicative.ofAdd 1))
    let φ := F.toMonoidHom.comp (QuotientGroup.mk' M)
    have val : φ a = Multiplicative.ofAdd 1 := by change F (QuotientGroup.mk' M a) = _; rw [ha]; simp
    refine ⟨List.replicate (p-1) a ++ d.map M.subtype,by simp [sz,Nat.succ_mul,add_comm],?_⟩
    intro s sub ne inside
    obtain ⟨t,u,rfl,ht,hu⟩ := List.sublist_append_iff.mp sub
    obtain ⟨m,hm,rfl⟩ := List.sublist_replicate_iff.mp ht
    obtain ⟨v,hv,rfl⟩ := List.sublist_map_iff.mp hu
    rw [List.prod_append,List.prod_replicate,← map_list_prod] at inside
    have mem : a^m ∈ M := (M.mul_mem_cancel_right v.prod.property).mp (dm inside)
    have eq : φ (a^m) = 1 := by
      change F (QuotientGroup.mk' M _) = 1
      rw [show QuotientGroup.mk' M (a^m) = 1 from (QuotientGroup.eq_one_iff _).mpr mem,map_one]
    rw [map_pow,val] at eq
    have zero : (m : ZMod p) = 0 := by
      simpa using congrArg Multiplicative.toAdd eq
    have mz : m = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff m p).mp zero)
      (by have := hp.two_le; omega)
    subst m
    simp only [pow_zero,one_mul] at inside
    exact avoid v hv (by intro h; simp [h] at ne) inside


lemma shift_bound (h : H2) [Fintype I] {Y : Type} (q : X → Y) (o : X)
    (c : I → X → ZMod p) (b : I → ZMod p) (hb : ∀ i, b i ≠ 0)
    (sep : ∀ x, q x ≠ q o → ∃ i, c i x - c i o = b i)
    (d : List (X → X)) (ha : ∀ a ∈ d, ∀ i, ∃ z, ∀ x, c i (a x) = c i x + z)
    (iso : ∀ s : List (X → X), s.Sublist d → s ≠ [] →
      q (s.foldl (fun x a => a x) o) ≠ q o) : d.length ≤ Fintype.card I := by
  let f (i : I) (x : X) := b i - (c i x - c i o)
  have h0 : (∏ i, f i o) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => by simpa [f] using hb i)
  have hz (s : List (X → X)) (hs : s.Sublist d) (ne : s ≠ []) :
      (∏ i, f i (s.foldl (fun x a => a x) o)) = 0 := by
    obtain ⟨i,hi⟩ := sep _ (iso s hs ne)
    exact prod_eq_zero (mem_univ i) (by simp [f,hi])
  by_contra! lt
  apply h0
  rw [← isolate d (fun y => ∏ i, f i y) o hz]
  apply h p X I f d _ lt o
  intro a mem i
  obtain ⟨z,hz'⟩ := ha a mem i
  refine ⟨-z,fun x => ?_⟩
  dsimp only [f]
  rw [hz']
  ring

theorem main : H1 → H2 → OMA.R_mo_325358_R1.H1 := by
  intro hard diff p e hp odd he G _ _ hg D _ index I _ a K avoid cover _
  let : Fact p.Prime := ⟨hp⟩
  choose B c b hb equiv inv sep using fun i => colour hg (K i) (a i) (avoid i)
  let q : G → G ⧸ D := fun x => ↑x
  have edge (x y : G) (hxy : q x ≠ q y) : ∃ i, B i x y ∧ c i y - c i x = b i := by
    obtain ⟨i,hi⟩ := cover (x⁻¹*y) (fun mem => hxy (QuotientGroup.eq.mpr mem))
    exact ⟨i,sep i x y hi⟩
  by_contra fail
  have no (f : I → G → ZMod p)
      (agree : ∀ i x y, B i x y → f i y - f i x = c i y - c i x) :
      ¬ ∃ d : List (G → G), d.length = e*(p-1) ∧
        (∀ u ∈ d, ∀ i, ∃ z, ∀ x, f i (u x) = f i x + z) ∧
        ∀ s : List (G → G), s.Sublist d → s ≠ [] →
          q (s.foldl (fun x u => u x) 1) ≠ q 1 := by
    rintro ⟨d,len,ha,iso⟩
    apply fail
    rw [← len]
    apply shift_bound diff q 1 f b hb _ d ha iso
    intro x hx
    obtain ⟨i,mem,eq⟩ := edge 1 x (Ne.symm hx)
    exact ⟨i,(agree i 1 x mem).trans eq⟩
  apply fail
  apply hard p e odd he G hg G 1 (fun x => ⟨x,mul_one x⟩) (G ⧸ D) q
    QuotientGroup.mk_surjective (D.index_eq_card.symm.trans index) _
    I B c b hb equiv inv edge _ no
  · intro g x y
    change ((x : G ⧸ D) = (y : G ⧸ D)) ↔ (↑(g*x) : G ⧸ D) = ↑(g*y)
    rw [QuotientGroup.eq,QuotientGroup.eq,show (g*x)⁻¹*(g*y) = x⁻¹*y by group]
  · by_contra h
    have all := fun i => Classical.byContradiction (fun bad => h ⟨i,bad⟩)
    choose f agree rotate using all
    apply no f agree
    obtain ⟨d,sz,out⟩ := word hg D index
    let T (g x : G) := x*g
    refine ⟨d.map T,by simpa using sz,?_,?_⟩
    · intro u hu i
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hu
      refine ⟨f i g - f i 1,fun x => ?_⟩
      have E : f i (x*g) - f i (x*1) = f i g - f i 1 := rotate i x 1 g
      rw [mul_one] at E
      exact (sub_eq_iff_eq_add'.mp E)
    · intro s hs ne eq
      obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
      have ev (w : List G) (x : G) :
          (w.map T).foldl (fun y u => u y) x = x*w.prod := by
        induction w generalizing x with
        | nil => simp
        | cons a w ih => simp [ih,T,mul_assoc]
      apply out t ht (by intro e; simp [e] at ne)
      rw [ev,one_mul] at eq
      simpa using (show (1 : G)⁻¹*t.prod ∈ D from QuotientGroup.eq.mp eq.symm)

end OMA.R_mo_325358_R1_H1_R2
