import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-440101.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step mo-440101.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped commutatorElement

open Filter
variable {G : Type} [Group G] {p d : ℕ}

private lemma lower_ne {x : G} {a b : ℕ} (hab : a ≤ b) (hne : x ^ p ^ b ≠ 1) :
    x ^ p ^ a ≠ 1 := by
  intro he
  obtain ⟨m,hm⟩ := pow_dvd_pow p hab
  exact hne (by rw [hm, pow_mul, he, one_pow])

-- A high element escapes a prescribed p-power. The curried filter lets the
-- lower bound for the second element depend on the first one.
private lemma threshold_filter (p : ℕ) :
    ∃ F : Filter G, ∀ P : G → Prop,
      (∀ᶠ x in F, P x) ↔ ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → P x := by
  let F : Filter G := {
    sets := {T | ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → x ∈ T}
    univ_sets := ⟨0,fun _ _ => Set.mem_univ _⟩
    sets_of_superset := by
      rintro A B ⟨r,hr⟩ hab
      exact ⟨r,fun x hx => hab (hr x hx)⟩
    inter_sets := by
      rintro A B ⟨r,hr⟩ ⟨s,hs⟩
      exact ⟨max r s,fun x hx =>
        ⟨hr x (lower_ne (le_max_left _ _) hx),hs x (lower_ne (le_max_right _ _) hx)⟩⟩ }
  exact ⟨F,fun _ => Iff.rfl⟩

private lemma threshold_pair {F : Filter G}
    (hf : ∀ P : G → Prop,
      (∀ᶠ x in F, P x) ↔ ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → P x)
    (P : G × G → Prop) :
    (∀ᶠ z in F.curry F, P z) ↔ ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 →
      ∃ s : ℕ, ∀ y : G, y ^ p ^ s ≠ 1 → P (x,y) := by
  rw [eventually_curry_iff,hf]
  simp only [hf]

-- A finite generating set fits in one common finite pair group.
private lemma local_captured {F : Filter (G × G)} (U : G × G → Subgroup G)
    (H : Subgroup G) (hc : ∀ a ∈ H, ∀ᶠ z in F, a ∈ U z)
    (hf : ∀ᶠ z in F, Finite (U z))
    (hev : ∀ P : G × G → Prop, (∀ᶠ z in F, P z) → ∃ z, P z) :
     ∀ A : Subgroup H, A.FG → Finite A := by
  intro A hA
  obtain ⟨T,rfl,hT⟩ := A.fg_iff.mp hA
  have ht : ∀ᶠ z in F, ∀ a ∈ T, a.val ∈ U z :=
    hT.eventually_all.mpr fun a _ => hc _ a.property
  obtain ⟨z,hu,hz⟩ := hev _ (hf.and ht)
  have hle : Subgroup.closure T ≤ (U z).comap H.subtype :=
    (Subgroup.closure_le _).mpr (fun a ha => hz a ha)
  let f : Subgroup.closure T → U z := fun a => ⟨a.val.val,hle a.property⟩
  exact Finite.of_injective f fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun u : U z => u.val) h))

private lemma kill_abelian {A : Subgroup G} {S : Set G} {n : ℕ}
    (ha : ∀ x ∈ A, ∀ y ∈ A, Commute x y) (hs : S ⊆ A)
    (h : ∀ x ∈ S, x^n=1) : ∀ x ∈ Subgroup.closure S, x^n=1 := by
  intro x hx
  have le := (Subgroup.closure_le A).mpr hs
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact one_pow n
  | inv x _ ih => rw [inv_pow, ih, inv_one]
  | mul x y hx hy ix iy => rw [(ha x (le hx) y (le hy)).mul_pow, ix, iy, one_mul]

-- If w has no p-power order, the diagonal pair (w,w) meets every
-- threshold. Its cyclic subgroup cannot contribute a high element through
-- products of elements killed by p^d.
private lemma force_pgroup {H : Subgroup G} {P : G × G → Prop} (ad : ∀ x y : H, P (x.val,y.val)) (U : G × G → Subgroup G)
    (hu : ∀ z, U z = Subgroup.closure {a : G | a ^ p ^ d = 1 ∧
      a ∈ Subgroup.closure ({z.1,z.2} : Set G)})
    {a : G} (ha : a ^ p ^ d ≠ 1)
    (h : ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
       ∀ y : G, y ^ p ^ s ≠ 1 → P (x,y) →
        a ∈ U (x,y)) : IsPGroup p H := by
  intro w
  by_contra! hw
  let g := w.val
  have hg (n : ℕ) : g ^ p ^ n ≠ 1 := fun h => hw n (Subtype.ext h)
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := hr g (hg r)
  have hm := hs g (hg s) (ad w w)
  rw [hu] at hm
  have hac : ∀ u ∈ Subgroup.zpowers g, ∀ v ∈ Subgroup.zpowers g, Commute u v := by
    intro u hu v hv
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    exact ((Commute.refl g).zpow_left m).zpow_right n
  have hle : Subgroup.closure ({g,g} : Set G) ≤ Subgroup.zpowers g := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_self] at hx
    exact hx.symm ▸ Subgroup.mem_zpowers g
  apply ha
  refine kill_abelian hac ?_ ?_ a hm
  · exact fun _ hx => hle hx.2
  · exact fun _ hx => hx.1

private lemma pull_caught {H : Subgroup G} {P : G × G → Prop} (ad : ∀ x y : H, P (x.val,y.val)) (a : H)
    (h : ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
       ∀ y : G, y ^ p ^ s ≠ 1 → P (x,y) →
         a.val ∈ Subgroup.closure ({x,y} : Set G)) :
    ∃ r : ℕ, ∀ x : H, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
       ∀ y : H, y ^ p ^ s ≠ 1 → a ∈ Subgroup.closure ({x,y} : Set H) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,fun x hx => ?_⟩
  obtain ⟨s,hs⟩ := hr x.val (fun he => hx (Subtype.ext he))
  refine ⟨s,fun y hy => ?_⟩
  have hxy : a.val ∈ (Subgroup.closure ({x,y} : Set H)).map H.subtype := by
    rw [MonoidHom.map_closure, Set.image_pair]
    exact hs y.val (fun he => hy (Subtype.ext he)) (ad x y)
  obtain ⟨u,hu,he⟩ := hxy
  exact (show u = a from Subtype.ext he) ▸ hu

private lemma finite_support {S : Set G} {z : G} (hz : z ∈ Subgroup.closure S) :
    ∃ T : Set G, T.Finite ∧ T ⊆ S ∧ z ∈ Subgroup.closure T := by
  induction hz using Subgroup.closure_induction with
  | mem x hx => exact ⟨{x},Set.finite_singleton x,Set.singleton_subset_iff.mpr hx,
      Subgroup.subset_closure (Set.mem_singleton x)⟩
  | one => exact ⟨∅,Set.finite_empty,Set.empty_subset _,(Subgroup.closure _).one_mem⟩
  | inv x _ ih =>
    obtain ⟨T,ht,hs,hx⟩ := ih
    exact ⟨T,ht,hs,(Subgroup.closure T).inv_mem hx⟩
  | mul x y _ _ ix iy =>
    obtain ⟨T,ht,hs,hx⟩ := ix
    obtain ⟨U,hu,hv,hy⟩ := iy
    exact ⟨T∪U,ht.union hu,Set.union_subset hs hv,(Subgroup.closure _).mul_mem
      (Subgroup.closure_mono Set.subset_union_left hx)
      (Subgroup.closure_mono Set.subset_union_right hy)⟩

private lemma pull_generated {A : Subgroup G} {d : ℕ}
    (h : A ≤ Subgroup.closure {a : G | a ^ p ^ d = 1 ∧ a ∈ A}) :
    Subgroup.closure {a : A | a ^ p ^ d = 1} = ⊤ := by
  let V := {a : A | a ^ p ^ d = 1}
  have hV : A ≤ (Subgroup.closure V).map A.subtype := by
    rw [MonoidHom.map_closure]
    refine h.trans (Subgroup.closure_mono ?_)
    rintro a ⟨ha,hA⟩
    exact ⟨⟨a,hA⟩,Subtype.ext ha,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := hV x.property
  exact (show y = x from Subtype.ext he) ▸ hy

private lemma small_product {K J : Subgroup G} (hj : K ≤ J) [Finite J] (hp : p.Prime) :
    Nat.card {z : G // ∃ u ∈ K, ∃ v ∈ J, u * v = z} < p ^ (0 + 1) * Nat.card J := by
  let f : {z : G // ∃ u ∈ K, ∃ v ∈ J, u * v = z} → J := fun z =>
    ⟨z.val,by
      obtain ⟨u,hu,v,hv,he⟩ := z.property
      rw [← he]
      exact J.mul_mem (hj hu) hv⟩
  refine lt_of_le_of_lt (Nat.card_le_card_of_injective f ?_) ?_
  · intro a b he
    exact Subtype.ext (congrArg (fun u : J => u.val) he)
  · rw [pow_one]
    exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt

-- Finite support of a word supplies K. The pair test captures its whole
-- generating set at once, so the product inequality holds already at b = 0.
private lemma witness {d : ℕ} (hp : p.Prime) (hg : IsPGroup p G)
    (lf : ∀ H : Subgroup G, H.FG → Finite H) (he : Monoid.exponent G = 0)
    (hc : ∀ z : G, ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
       ∀ y : G, y ^ p ^ s ≠ 1 → z ∈ Subgroup.closure ({x,y} : Set G))
    (h : Subgroup.closure {a : G | a ^ p ^ d = 1} = ⊤) :
    OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨p,d,G,_,hp,hg,lf,?_⟩
  intro n hn
  obtain ⟨z,hz⟩ := Monoid.exponent_eq_zero_iff_forall.mp he n hn
  have hz' : z ∈ Subgroup.closure {a : G | a ^ p ^ d = 1} := by rw [h]; trivial
  obtain ⟨T,hT,ht,hm⟩ := finite_support hz'
  let K := Subgroup.closure T
  have hK : Finite K := lf K (K.fg_iff.mpr ⟨T,rfl,hT⟩)
  obtain ⟨F,hF⟩ := threshold_filter (G := G) p
  have ht' : ∀ᶠ w in F.curry F, ∀ a ∈ T, a ∈ Subgroup.closure ({w.1,w.2} : Set G) :=
    hT.eventually_all.mpr (fun a _ => (threshold_pair hF _).mpr (hc a))
  obtain ⟨r,hr⟩ := (threshold_pair hF _).mp ht'
  refine ⟨K,0,r,hK,⟨z,Subgroup.closure_mono ?_ hm,hz⟩,?_⟩
  · intro a ha
    exact ⟨ht ha,Subgroup.subset_closure ⟨a,Subgroup.subset_closure ha,by simp⟩⟩
  intro x hx
  obtain ⟨s,hs⟩ := hr x hx
  refine ⟨s,fun y hy => ?_⟩
  let J := Subgroup.closure ({x,y} : Set G)
  let : Finite J := lf J (J.fg_iff.mpr ⟨{x,y},rfl,(Set.finite_singleton y).insert x⟩)
  have hle : K ≤ J := (Subgroup.closure_le J).mpr (fun a ha => hs y hy a ha)
  exact small_product (J := J) hle hp

-- Restrict to admitted pairs. The only closure condition needed on the test
-- relation is that any two elements in an admitted pair group are admitted.
private lemma assemble (hp : p.Prime) (U : G × G → Subgroup G)
    (hu : ∀ z, U z = Subgroup.closure {a : G | a ^ p ^ d = 1 ∧
      a ∈ Subgroup.closure ({z.1,z.2} : Set G)})
    (P : G × G → Prop)
    (fin : ∀ z, P z → Finite (Subgroup.closure ({z.1,z.2} : Set G)))
    (down : ∀ z, P z → ∀ x ∈ Subgroup.closure ({z.1,z.2} : Set G),
      ∀ y ∈ Subgroup.closure ({z.1,z.2} : Set G), P (x,y))
    (hco : ∀ r : ℕ, ∃ x : G, x ^ p ^ r ≠ 1 ∧ ∀ s : ℕ, ∃ y : G, y ^ p ^ s ≠ 1 ∧
      P (x,y))
    (h : ∀ n > 0, ∃ a : G, a ^ n ≠ 1 ∧
      ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
       ∀ y : G, y ^ p ^ s ≠ 1 → P (x,y) → a ∈ U (x,y)) : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  obtain ⟨F,hF⟩ := threshold_filter (G := G) p
  let J := fun z : G × G => Subgroup.closure ({z.1,z.2} : Set G)
  let E := (F.curry F) ⊓ Filter.principal {z | P z}
  have hE (Q : G × G → Prop) : (∀ᶠ z in E, Q z) ↔
      ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
        ∀ y : G, y ^ p ^ s ≠ 1 → P (x,y) → Q (x,y) := by
    unfold E
    rw [eventually_inf_principal,threshold_pair hF]
    rfl
  have hex (Q : G × G → Prop) (ht : ∀ᶠ z in E, Q z) : ∃ z, Q z := by
    obtain ⟨r,hr⟩ := (hE _).mp ht
    obtain ⟨x,hx,hy⟩ := hco r
    obtain ⟨s,hs⟩ := hr x hx
    obtain ⟨y,hy',hf⟩ := hy s
    exact ⟨(x,y),hs y hy' hf⟩
  have hadm : ∀ᶠ z in E, P z :=
    (hE _).mpr ⟨0,fun _ _ => ⟨0,fun _ _ ht => ht⟩⟩
  have h' (n : ℕ) (hn : n > 0) : ∃ a : G, a ^ n ≠ 1 ∧ ∀ᶠ z in E, a ∈ U z := by
    obtain ⟨a,ha,ht⟩ := h n hn
    exact ⟨a,ha,(hE _).mpr ht⟩
  -- Intersect the low-order subgroups along the restricted filter.
  let H : Subgroup G := {
    carrier := {a : G | ∀ᶠ z in E, a ∈ U z}
    one_mem' := by
      change ∀ᶠ z in E, (1:G) ∈ U z
      exact Eventually.of_forall (fun z => (U z).one_mem)
    inv_mem' := by
      intro a ha
      change ∀ᶠ z in E, a ∈ U z at ha
      change ∀ᶠ z in E, a⁻¹ ∈ U z
      exact Eventually.mono ha (fun z h => (U z).inv_mem h)
    mul_mem' := by
      intro a b ha hb
      change ∀ᶠ z in E, a ∈ U z at ha
      change ∀ᶠ z in E, b ∈ U z at hb
      change ∀ᶠ z in E, a*b ∈ U z
      exact Eventually.mono (Eventually.and ha hb) (fun z h => (U z).mul_mem h.1 h.2) }
  have hc (a : G) (ha : a ∈ H) : ∀ᶠ z in E, a ∈ U z := ha
  have he : Monoid.exponent H = 0 := by
    apply Monoid.exponent_eq_zero_iff_forall.mpr
    intro n hn
    obtain ⟨z,hz,ht'⟩ := h' n hn
    exact ⟨⟨z,ht'⟩,fun hh => hz (congrArg (fun u : H => u.val) hh)⟩
  have high (k : ℕ) : ∃ g ∈ H, g ^ p ^ k ≠ 1 := by
    obtain ⟨x,hx⟩ := Monoid.exponent_eq_zero_iff_forall.mp he (p^k) (pow_pos hp.pos _)
    exact ⟨x.val,x.property,fun hx' => hx (Subtype.ext hx')⟩
  have hcJ (a : G) (ha : a ∈ H) : ∀ᶠ z in E, a ∈ J z := by
    exact (hc a ha).mono fun z hz => by
      rw [hu] at hz
      exact (Subgroup.closure_le _).mpr (fun _ ht => ht.2) hz
  have hf : ∀ᶠ z in E, Finite (J z) := hadm.mono fin
  have lf := local_captured J H hcJ hf hex
  -- Both elements are present in one admitted pair group. Hence the
  -- relation holds for every pair in H, even if it was sparse in G.
  have ad (x y : H) : P (x.val,y.val) := by
    obtain ⟨z,hz,hx,hy⟩ := hex _ (hadm.and
      ((hcJ _ x.property).and (hcJ _ y.property)))
    exact down z hz _ hx _ hy
  obtain ⟨a,ha,ht⟩ := h' (p^d) (pow_pos hp.pos _)
  have hg : IsPGroup p H := force_pgroup ad U hu ha ((hE _).mp ht)
  -- Evaluate eventual membership on elements of H itself to obtain
  -- generation by low-order elements internal to H.
  have hev (Q : G × G → Prop) (hP : ∀ᶠ z in E, Q z) :
      ∃ x ∈ H, ∃ y ∈ H, Q (x,y) := by
    obtain ⟨r,hr⟩ := (hE _).mp hP
    obtain ⟨x,hx,hx'⟩ := high r
    obtain ⟨s,hs⟩ := hr x hx'
    obtain ⟨y,hy,hy'⟩ := high s
    exact ⟨x,hx,y,hy,hs y hy' (ad ⟨x,hx⟩ ⟨y,hy⟩)⟩
  refine witness (d := d) hp hg lf he ?_ (pull_generated ?_)
  · intro v
    exact pull_caught ad v ((hE _).mp (hcJ _ v.property))
  · intro v hv
    obtain ⟨x,hx,y,hy,hm⟩ := hev _ (hc v hv)
    have hle : Subgroup.closure ({x,y} : Set G) ≤ H := by
      apply (Subgroup.closure_le H).mpr
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl
      · exact hx
      · exact hy
    rw [hu] at hm
    refine Subgroup.closure_mono ?_ hm
    exact fun _ ht => ⟨ht.1,hle ht.2⟩

-- Finite commutator probability bound. No normality of R is assumed.
def H1 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (R : Subgroup L),
    let q := (Nat.card L).minFac
    (q^2+q-1) * Nat.card L ^ 2 <
      q^3 * Nat.card {z : L × L // ⁅z.1,z.2⁆ ∈ R} →
      commutator L ≤ R

-- Choose any family of finite subgroups in an arbitrary ambient group.
-- Read x and y in a common member of the family and count the commutators
-- from K that lie in the low-order part of the pair group. The family need
-- not cover the group or be directed by inclusion. K may be external to it.
def H2 : Prop :=
  ∃ (p d : ℕ) (G : Type) (_ : Group G) (𝒜 : Set (Subgroup G)),
    p.Prime ∧ (∀ B ∈ 𝒜, Finite B) ∧
    (∀ r : ℕ, ∃ x : G, x ^ p ^ r ≠ 1 ∧ ∀ s : ℕ, ∃ y : G, y ^ p ^ s ≠ 1 ∧
      (∃ B ∈ 𝒜, x ∈ B ∧ y ∈ B)) ∧
    ∀ n > 0, ∃ K : Subgroup G, Finite K ∧ ¬ Monoid.exponent (commutator K) ∣ n ∧
      ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ, ∀ y : G, y ^ p ^ s ≠ 1 →
        let U := Subgroup.closure {a : G | a ^ p ^ d = 1 ∧
          a ∈ Subgroup.closure ({x,y} : Set G)}
        let q := (Nat.card K).minFac
        (∃ B ∈ 𝒜, x ∈ B ∧ y ∈ B) →
          (q^2+q-1) * Nat.card K ^ 2 <
            q^3 * Nat.card {z : K × K // ⁅z.1.val,z.2.val⁆ ∈ U}

theorem main : H1 → H2 → OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro hcount ⟨p,d,G,gG,𝒜,hp,hfin,hco,h⟩
  let U := fun z : G × G => Subgroup.closure {a : G | a ^ p ^ d = 1 ∧
      a ∈ Subgroup.closure ({z.1,z.2} : Set G)}
  let P := fun z : G × G => ∃ B ∈ 𝒜, z.1 ∈ B ∧ z.2 ∈ B
  have sub (z : G × G) (B : Subgroup G) (hx : z.1 ∈ B) (hy : z.2 ∈ B) :
      Subgroup.closure ({z.1,z.2} : Set G) ≤ B := by
    apply (Subgroup.closure_le B).mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact hx
    · exact Set.mem_singleton_iff.mp ha ▸ hy
  refine assemble (d := d) hp U (fun _ => rfl) P ?_ ?_ hco ?_
  · rintro z ⟨B,hB,hx,hy⟩
    have hB' := hfin B hB
    exact Finite.of_injective (Subgroup.inclusion (sub z B hx hy))
      (Subgroup.inclusion_injective _)
  · rintro z ⟨B,hB,hx,hy⟩ a ha b hb
    exact ⟨B,hB,sub z B hx hy ha,sub z B hx hy hb⟩
  intro n hn
  obtain ⟨K,hK,hdiv,r,hr⟩ := h n hn
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hdiv
  push Not at hdiv
  obtain ⟨a,ha⟩ := hdiv
  refine ⟨a.val.val,fun he => ha (Subtype.ext (Subtype.ext he)),r,fun x hx => ?_⟩
  obtain ⟨s,hs⟩ := hr x hx
  refine ⟨s,fun y hy => ?_⟩
  intro hf
  have hc := hs y hy hf
  -- The subgroup of K cut out by U need not be normal.
  let R := (U (x,y)).subgroupOf K
  have hle : commutator K ≤ R := hcount K R hc
  exact hle a.property

end OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
