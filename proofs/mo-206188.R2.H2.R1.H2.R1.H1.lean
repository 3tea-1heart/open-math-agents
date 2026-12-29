import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1

/-!
## Maximal supplements to a nonsimple nonabelian chief factor

Work in the original group, adjoining factors to the intersection of the
supplement with the upper group of the section. We count successive indices
without choosing any isomorphism with an external direct product.
-/

namespace ChiefSection
open Subgroup
open scoped Classical Pointwise
variable {G : Type} [Group G] [Finite G] {A B D M T U V K : Subgroup G} {F S : Finset (Subgroup G)}

lemma fixed_iff {g : G} : g ∈ normalizer T ↔ MulAut.conj g • T = T :=
  mem_normalizer_iff_map_conj_eq

lemma fixesInf (h : A ≤ normalizer T) (h' : A ≤ normalizer U) :
    A ≤ normalizer (↑(T ⊓ U) : Set G) :=
  (le_inf h h').trans inf_normalizer_le_normalizer_inf

lemma fixesSup (h : A ≤ normalizer T) (h' : A ≤ normalizer U) :
    A ≤ normalizer (↑(T ⊔ U) : Set G) :=
  (le_inf h h').trans (normalizer_inf_normalizer_le_normalizer_sup T U)

lemma idx_right (h : U ≤ normalizer T) : T.relIndex (U ⊔ T) = T.relIndex U := by
  let := normal_subgroupOf_sup_of_le_normalizer h
  rw [← relIndex_subgroupOf (H := T) (le_refl (U ⊔ T)),
    subgroupOf_sup le_sup_left le_sup_right, relIndex_sup_right, relIndex_subgroupOf le_sup_left]

lemma idx_join (h : U ≤ normalizer T) : U.relIndex (U ⊔ T) = U.relIndex T := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (n := T.relIndex U)
    (index_ne_zero_of_finite (H := T.subgroupOf U))) ?_
  rw [← inf_relIndex_right, relIndex_mul_relIndex _ _ _ inf_le_right le_sup_left,
    ← relIndex_mul_relIndex _ _ _ (inf_le_left : T ⊓ U ≤ T) le_sup_right, inf_relIndex_left,
    idx_right h, inf_relIndex_right, mul_comm]

lemma idx_suppl [A.Normal] (m : IsCoatom M) (h : ¬ A ≤ M) :
    (M ⊓ A).relIndex A = M.index := by
  rw [inf_relIndex_right, ← idx_join (T := A) (U := M) le_normalizer_of_normal,
    m.2 _ (left_lt_sup.mpr h), relIndex_top_right]

/-- A proper overgroup in A of the intersection, invariant under M,
would itself supplement M with the same intersection. -/
lemma no_middle [A.Normal] (m : IsCoatom M) (h : ¬ A ≤ M)
    (lo : M ⊓ A ≤ V) (hi : V < A) (n : M ≤ normalizer V) : V ≤ M := by
  by_contra bad
  have iv : (M ⊓ A).relIndex V = M.index := by
    have e : M ⊓ A = M ⊓ V := le_antisymm (le_inf inf_le_left lo)
      (inf_le_inf_left _ hi.le)
    rw [e, inf_relIndex_right, ← idx_join n, m.2 _ (left_lt_sup.mpr bad), relIndex_top_right]
  have q := relIndex_mul_relIndex _ _ _ lo hi.le
  rw [iv, idx_suppl m h] at q
  exact hi.not_ge (relIndex_eq_one.mp ((mul_eq_left₀ (index_ne_zero_of_finite (H := M))).mp q))

def AtomOver (B A T : Subgroup G) : Prop :=
  B < T ∧ T ≤ A ∧ A ≤ normalizer T ∧
  ∀ L : Subgroup G, B < L → L ≤ T → A ≤ normalizer L → T ≤ L

lemma conjStable [A.Normal] (g : G) (h : A ≤ normalizer T) :
    A ≤ normalizer (↑(MulAut.conj g • T) : Set G) :=
  ((Normal.conj_smul_eq_self g A).ge.trans (pointwise_smul_le_pointwise_smul_iff.mpr h)).trans
    (map_equiv_normalizer_eq T (MulAut.conj g)).le

lemma AtomOver.conj [A.Normal] [B.Normal] (h : AtomOver B A T) (g : G) :
    AtomOver B A (MulAut.conj g • T) := by
  have left (k : G) (L : Subgroup G) (hL : B < L) : B < MulAut.conj k • L :=
    (Normal.conj_smul_eq_self k B).ge.trans_lt ((MulAut.conj k).mapSubgroup.strictMono hL)
  refine ⟨left g T h.1, (pointwise_smul_le_pointwise_smul_iff.mpr h.2.1).trans_eq
    (Normal.conj_smul_eq_self g A), conjStable g h.2.2.1, fun L l u n => ?_⟩
  rw [pointwise_smul_subset_iff, ← map_inv]
  exact h.2.2.2 _ (left _ _ l) (by rwa [map_inv, ← subset_pointwise_smul_iff]) (conjStable _ n)

lemma AtomOver.commute (h : AtomOver B A T) (j : AtomOver B A U) (hne : T ≠ U) :
    ⁅T, U⁆ ≤ B := by
  apply (le_inf (le_normalizer_iff_commutator_le_left.mp (j.2.1.trans h.2.2.1))
    (le_normalizer_iff_commutator_le_right.mp (h.2.1.trans j.2.2.1))).trans
  by_contra h'
  have l := lt_of_le_not_ge (le_inf h.1.le j.1.le) h'
  have n := fixesInf h.2.2.1 j.2.2.1
  exact hne (le_antisymm ((h.2.2.2 _ l inf_le_left n).trans inf_le_right)
    ((j.2.2.2 _ l inf_le_right n).trans inf_le_left))

def spanF (S : Finset (Subgroup G)) : Subgroup G := S.sup id

lemma inSpan (h : T ∈ S) : T ≤ spanF S := Finset.le_sup (f := id) h

lemma span_le (h : ∀ T ∈ S, T ≤ U) : spanF S ≤ U := Finset.sup_le h

lemma moveSpan (g : G) (h : ∀ T ∈ S, MulAut.conj g • T ≤ U) :
    MulAut.conj g • spanF S ≤ U := by
  rw [pointwise_smul_subset_iff]
  exact span_le fun T hT => pointwise_smul_subset_iff.mp (h T hT)

structure Family (B A : Subgroup G) (F : Finset (Subgroup G)) : Prop where
  atom : ∀ T ∈ F, AtomOver B A T
  closed : ∀ g : G, ∀ T ∈ F, MulAut.conj g • T ∈ F
  trans : ∀ T ∈ F, ∀ U ∈ F, ∃ g : G, MulAut.conj g • T = U
  full : spanF F = A

lemma family_exists [B.Normal] [A.Normal]
    (chief : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A)
    (bl : B < D) (da : D < A) (nd : A ≤ normalizer D) :
    ∃ F : Finset (Subgroup G), Family B A F ∧ 2 ≤ F.card := by
  obtain ⟨T, ht⟩ := exists_minimal_of_wellFoundedLT
    (fun T : Subgroup G => B < T ∧ T ≤ D ∧ A ≤ normalizer T) ⟨D, bl, le_rfl, nd⟩
  obtain ⟨bt, td, nt⟩ := ht.prop
  have atT : AtomOver B A T := ⟨bt, td.trans da.le, nt,
    fun _ l u n => ht.le_of_le ⟨l, u.trans td, n⟩ u⟩
  let := Fintype.ofFinite G
  let F := (Set.range fun g : G => MulAut.conj g • T).toFinset
  have mem (U : Subgroup G) : U ∈ F ↔ ∃ g : G, MulAut.conj g • T = U :=
    Set.mem_toFinset
  have tF : T ∈ F := (mem T).mpr ⟨1, by rw [map_one, one_smul]⟩
  have atom (U) (hu : U ∈ F) : AtomOver B A U := by
    obtain ⟨g, rfl⟩ := (mem _).mp hu
    exact atT.conj g
  have closed (g : G) (U) (hu : U ∈ F) : MulAut.conj g • U ∈ F := by
    obtain ⟨k, rfl⟩ := (mem _).mp hu
    exact (mem _).mpr ⟨g*k, by rw [map_mul, mul_smul]⟩
  have nn : (spanF F).Normal :=
    ⟨fun n hn g => moveSpan g (fun U hu => inSpan (closed g U hu))
      (smul_mem_pointwise_smul n (MulAut.conj g) _ hn)⟩
  have full : spanF F = A :=
    (chief _ nn (bt.le.trans (inSpan tF)) (span_le fun U hu => (atom U hu).2.1)).resolve_left
      (fun e => bt.not_ge ((inSpan tF).trans e.le))
  refine ⟨F, ⟨atom, closed, ?_, full⟩, ?_⟩
  · intro U hu V hv
    obtain ⟨g, rfl⟩ := (mem _).mp hu
    obtain ⟨k, rfl⟩ := (mem _).mp hv
    exact ⟨k*g⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel_right]⟩
  · by_contra! h
    have e := Finset.card_le_one.mp (Nat.le_of_lt_succ h)
    exact da.not_ge (full.ge.trans (span_le fun U hu => (e U hu T tF).trans_le td))

lemma five_of_noncommuting (x y : G) (ne : x*y ≠ y*x) : 5 ≤ Nat.card G := by
  have := Fintype.ofFinite G
  have hx : x ≠ 1 := by rintro rfl; simp at ne
  have hy : y ≠ 1 := by rintro rfl; simp at ne
  have hxy : x ≠ y := by rintro rfl; exact ne rfl
  have h1 : x*y ≠ 1 := fun e => ne (e.trans (mul_eq_one_comm.mp e).symm)
  have h : [x*y, y*x, x, y, 1].Nodup := by
    simp [ne, hx, hy, hxy, h1, mt mul_eq_one_comm.mp h1]
  simpa using h.length_le_card

lemma five_factor [B.Normal] (bad : ¬ ⁅T,T⁆ ≤ B) : 5 ≤ B.relIndex T := by
  simp only [commutator_le, not_forall] at bad
  obtain ⟨x, hx, y, hy, ne⟩ := bad
  rw [← QuotientGroup.ker_mk' B, relIndex_ker]
  refine five_of_noncommuting (G := T.map (QuotientGroup.mk' B)) ⟨_, mem_map_of_mem _ hx⟩
    ⟨_, mem_map_of_mem _ hy⟩ fun h => ne ?_
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  exact congrArg Subtype.val h

lemma Family.factor_size [B.Normal] (fam : Family B A F) (ht : T ∈ F) (hu : U ∈ F) :
    B.relIndex T = B.relIndex U := by
  obtain ⟨g, e⟩ := fam.trans _ ht _ hu
  rw [← e, ← relIndex_pointwise_smul (MulAut.conj g) B T, Normal.conj_smul_eq_self]

lemma Family.large [B.Normal] (fam : Family B A F) (ht : T ∈ F)
    (bad : ¬ ⁅A,A⁆ ≤ B) : 5 ≤ B.relIndex T := by
  by_contra small
  have c (U) (hu : U ∈ F) (V) (hv : V ∈ F) : ⁅U,V⁆ ≤ B := by
    by_cases e : U = V
    · subst V
      exact of_not_not fun h => small ((fam.factor_size hu ht) ▸ five_factor h)
    exact (fam.atom U hu).commute (fam.atom V hv) e
  have commute (U V : Subgroup G) : ⁅U,V⁆ ≤ B ↔
      U ≤ (centralizer (V.map (QuotientGroup.mk' B))).comap (QuotientGroup.mk' B) := by
    rw [← map_le_iff_le_comap, ← commutator_eq_bot_iff_le_centralizer, ← map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have span (X : Subgroup G) (h : ∀ U ∈ F, ⁅U,X⁆ ≤ B) : ⁅A,X⁆ ≤ B := by
    rw [← fam.full, commute]
    exact span_le fun U hu => (commute _ _).mp (h U hu)
  refine bad (span _ fun U hu => ?_)
  rw [commutator_comm]
  exact span _ fun V hv => c V hv U hu

lemma Family.upper (fam : Family B A F) (s : S ⊆ F) : spanF S ≤ A :=
  (Finset.sup_mono s).trans fam.full.le

lemma Family.normal (fam : Family B A F) (s : S ⊆ F) :
    A ≤ normalizer (↑(spanF S) : Set G) :=
  Finset.sup_induction (p := fun X : Subgroup G => A ≤ normalizer (X : Set G))
    le_normalizer_of_normal (fun _ h _ k => fixesSup h k) fun U hu => (fam.atom U (s hu)).2.2.1

lemma Family.same_index [A.Normal] (fam : Family B A F) (m : IsCoatom M)
    (h : ¬ A ≤ M) (ht : T ∈ F) (hu : U ∈ F) :
    (M ⊓ A).relIndex T = (M ⊓ A).relIndex U := by
  obtain ⟨g, e⟩ := fam.trans _ ht _ hu
  have hg : g ∈ M ⊔ A := (m.2 _ (left_lt_sup.mpr h)).symm ▸ mem_top g
  obtain ⟨r, hr, a, ha, rfl⟩ := mem_sup_of_normal_right.mp hg
  rw [map_mul, mul_smul, fixed_iff.mp ((fam.atom T ht).2.2.1 ha)] at e
  rw [← e, ← relIndex_pointwise_smul (MulAut.conj r) (M ⊓ A) T, Subgroup.smul_inf,
    conj_smul_eq_self_of_mem hr, Normal.conj_smul_eq_self]

/-- If even one projection is proper then the intersection of the inverse images of all projections
lies in M. Hence adjoining any set of other factors leaves the intersection with T unchanged. -/
lemma Family.proper [A.Normal] (fam : Family B A F) (m : IsCoatom M)
    (h : ¬ A ≤ M) (hu : U ∈ F) (small : M ⊓ A ⊔ spanF (F.erase U) ≠ A)
    (ht : T ∈ F) (s : S ⊆ F) (miss : T ∉ S) :
    (M ⊓ A ⊔ spanF S) ⊓ T = (M ⊓ A) ⊓ T := by
  let K := M ⊓ A
  let H := ⨅ X ∈ F, K ⊔ spanF (F.erase X)
  have n : M ≤ normalizer K := fixesInf le_normalizer le_normalizer_of_normal
  have hv : H ≤ M := by
    refine no_middle m h (le_iInf₂ fun _ _ => le_sup_left) ((iInf₂_le U hu).trans_lt
      (lt_of_le_of_ne (sup_le inf_le_right (fam.upper (Finset.erase_subset _ _))) small))
      fun g hg => mem_normalizer_fintype fun x hx =>
        (?_ : MulAut.conj g • H ≤ H) (smul_mem_pointwise_smul x (MulAut.conj g) _ hx)
    refine le_iInf₂ fun X hX => (pointwise_smul_le_pointwise_smul_iff.mpr
      (iInf₂_le _ (fam.closed g⁻¹ X hX))).trans ?_
    rw [Subgroup.smul_sup, fixed_iff.mp (n hg)]
    refine sup_le_sup_left (moveSpan g fun Y hY => inSpan (Finset.mem_erase.mpr
      ⟨fun e => (Finset.mem_erase.mp hY).1 ?_, fam.closed g _ (Finset.mem_erase.mp hY).2⟩)) _
    rw [map_inv, ← e, inv_smul_smul]
  have inc : (K ⊔ spanF S) ⊓ T ≤ H := by
    refine le_iInf₂ fun X hx => ?_
    by_cases e : T = X
    · subst X
      exact inf_le_left.trans (sup_le_sup_left (Finset.sup_mono (Finset.subset_erase.mpr ⟨s, miss⟩)) _)
    · exact inf_le_right.trans ((inSpan (Finset.mem_erase.mpr ⟨e, ht⟩)).trans le_sup_right)
  exact le_antisymm (le_inf (le_inf (inc.trans hv)
    (inf_le_right.trans (fam.atom _ ht).2.1)) inf_le_right) (inf_le_inf_right _ le_sup_left)

/-- When all projections are onto, K and all the factors other than T
normalize the new intersection with T. Thus the intersection is an
A-normal subgroup between B and T. -/
lemma Family.onto (fam : Family B A F) (bk : B ≤ K) (ka : K ≤ A)
    (all : ∀ T ∈ F, K ⊔ spanF (F.erase T) = A)
    (ht : T ∈ F) (s : S ⊆ F) :
    (K ⊔ spanF S).relIndex T = B.relIndex T ∨ (K ⊔ spanF S).relIndex T = 1 := by
  let L := (K ⊔ spanF S) ⊓ T
  have bt := fam.atom _ ht
  have bl : B ≤ L := le_inf (bk.trans le_sup_left) bt.1.le
  have lt : L ≤ T := inf_le_right
  have nl : A ≤ normalizer L := by
    rw [← all T ht]
    refine sup_le (fixesInf (fixesSup le_normalizer (ka.trans (fam.normal s)))
      (ka.trans bt.2.2.1)) (span_le fun U hu => ?_)
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hu
    rw [le_normalizer_iff_commutator_le_right]
    exact (commutator_mono le_rfl lt).trans (((fam.atom _ mem).commute bt ne).trans bl)
  rcases bl.eq_or_lt with e|e
  · exact .inl (by rw [← inf_relIndex_right, e])
  · exact .inr (relIndex_eq_one.mpr ((bt.2.2.2 L e lt nl).trans inf_le_left))

/-- Adjoin factors in arbitrary order. A compulsory increment gives
the full exponent, an optional one gives a power with unknown exponent. -/
lemma Family.count (fam : Family B A F) (ka : K ≤ A) (d : ℕ) (strict : Prop)
    (step : ∀ T ∈ F, ∀ S ⊆ F, T ∉ S →
      (K ⊔ spanF S).relIndex T = d ∨ (¬ strict ∧ (K ⊔ spanF S).relIndex T = 1)) :
    ∃ j : ℕ, (strict → j = F.card) ∧ K.relIndex A = d^j := by
  have aux (S : Finset (Subgroup G)) (s : S ⊆ F) :
      ∃ j : ℕ, (strict → j = S.card) ∧ K.relIndex (K ⊔ spanF S) = d^j := by
    induction S using Finset.induction with
    | empty => exact ⟨0, fun _ => rfl, by simp [spanF]⟩
    | insert T S miss ih =>
      obtain ⟨ht, sub⟩ := Finset.insert_subset_iff.mp s
      obtain ⟨j, hj, hj'⟩ := ih sub
      rw [show K ⊔ spanF (insert T S) = (K ⊔ spanF S) ⊔ T by
          simp [spanF, sup_comm, sup_left_comm],
        ← relIndex_mul_relIndex K (K ⊔ spanF S) _ le_sup_left le_sup_left,
        idx_join ((sup_le ka (fam.upper sub)).trans (fam.atom _ ht).2.2.1), hj',
        Finset.card_insert_of_notMem miss]
      rcases step T ht S sub miss with e|⟨ns,e⟩
      · exact ⟨j+1, fun h => by rw [hj h], by rw [e, pow_succ]⟩
      · exact ⟨j, fun h => (ns h).elim, by rw [e, mul_one]⟩
  simpa only [fam.full, sup_of_le_right ka] using aux F subset_rfl

lemma Family.result [A.Normal] [B.Normal] (fam : Family B A F)
    (ht : T ∈ F) (m : IsCoatom M) (bm : B ≤ M) (h : ¬ A ≤ M) :
    (∃ d : ℕ, 2 ≤ d ∧ M.index = d^F.card) ∨
    (∃ j : ℕ, 1 ≤ j ∧ M.index = (B.relIndex T)^j) := by
  have ne : M.index ≠ 1 := mt index_eq_one.mp m.1
  by_cases all : ∀ U ∈ F, M ⊓ A ⊔ spanF (F.erase U) = A
  · have bk : B ≤ M ⊓ A := le_inf bm ((fam.atom _ ht).1.le.trans (fam.atom _ ht).2.1)
    obtain ⟨j, -, e⟩ := fam.count (K := M ⊓ A) inf_le_right (B.relIndex T) False fun U hu S s _ => by
      rw [fam.factor_size ht hu]
      exact (fam.onto bk inf_le_right all hu s).imp_right fun e => ⟨not_false, e⟩
    rw [idx_suppl m h] at e
    exact .inr ⟨j, Nat.pos_of_ne_zero (by rintro rfl; exact ne (e.trans (pow_zero _))), e⟩
  · push Not at all
    obtain ⟨V,hv,bad⟩ := all
    obtain ⟨j, hj, e⟩ := fam.count (K := M ⊓ A) inf_le_right ((M ⊓ A).relIndex T) True
      fun U hu S s miss => by
        rw [← inf_relIndex_right, fam.proper m h hv bad hu s miss, inf_relIndex_right]
        exact .inl (fam.same_index m h hu ht)
    rw [hj trivial, idx_suppl m h] at e
    exact .inl ⟨(M ⊓ A).relIndex T, Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨index_ne_zero_of_finite (H := (M ⊓ A).subgroupOf T), fun eq => ne (by rw [e, eq, one_pow])⟩, e⟩

end ChiefSection

section
open ChiefSection Subgroup

theorem OMA.solution : OMA.R_mo_206188_R2_H2_R1_H2_R1.H1 := by
  intro G _ _ B A _ _ _ chief bad ⟨D, bl, da, stable⟩
  obtain ⟨F, fam, big⟩ := family_exists chief bl da fun x hx => mem_normalizer_fintype (stable x hx)
  obtain ⟨T, ht⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  exact ⟨F.card, B.relIndex T, big, fam.large ht (fun h => bad (commutator_le.mp h)),
    fun _ => fam.result ht⟩

end
