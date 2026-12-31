import OMAStatements.S_arxiv_2403_17783

/-!
# The sharp simple-group criterion for the quasiprimitive intersection problem

Credit: @PythonProgrammer77

Working with quotients of pairs removes the action from the input.
The projection estimate handles arbitrary stabilizers in direct products.
Closure under direct products suffices on a minimal normal subgroup.
-/

namespace OMA.R_arxiv_2403_17783_R2

open Finset MulAction

/-- The sharp inequality for finite simple groups of alternating type. -/
def H1 : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    (∃ n : ℕ, Nonempty (T ≃* alternatingGroup (Fin n))) →
    ∀ H : Subgroup T, H ≠ ⊥ → H ≠ ⊤ → ∀ S : Finset T,
    (∀ g ∈ S, ∀ h ∈ S, ∃ u : T, u * (g⁻¹ * h) * u⁻¹ ∈ H) →
    S.card ^ 2 ≤ Nat.card T * Nat.card H

/-- The sharp inequality for finite simple groups outside the alternating family. -/
def H2 : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    (∀ n : ℕ, IsEmpty (T ≃* alternatingGroup (Fin n))) →
    ∀ H : Subgroup T, H ≠ ⊥ → H ≠ ⊤ → ∀ S : Finset T,
    (∀ g ∈ S, ∀ h ∈ S, ∃ u : T, u * (g⁻¹ * h) * u⁻¹ ∈ H) →
    S.card ^ 2 ≤ Nat.card T * Nat.card H

variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B]

/-- Choose a lift of each element of the projection and translate by the kernel. -/
lemma projection_size (H : Subgroup (A × B)) :
    Nat.card (H.comap (MonoidHom.inr A B)) * Nat.card (H.map (MonoidHom.fst A B)) ≤
    Nat.card H := by
  classical
  let K := H.comap (MonoidHom.inr A B)
  let L := H.map (MonoidHom.fst A B)
  have lift : ∀ t : L, ∃ b : B, (t.val, b) ∈ H := by
    intro t
    obtain ⟨⟨a,b⟩,hab,he⟩ := t.property
    change a = t.val at he
    exact ⟨b, he ▸ hab⟩
  choose s hs using lift
  let f : K × L → H := fun z =>
    ⟨(1,z.1.val) * (z.2.val,s z.2), H.mul_mem z.1.property (hs z.2)⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have he := congrArg Subtype.val eq
  change (1,a.val) * (b.val,s b) = (1,c.val) * (d.val,s d) at he
  have hh : b = d := Subtype.ext (by simpa using congrArg Prod.fst he)
  subst d
  exact Prod.ext (Subtype.ext (mul_right_cancel (show a.val * s b = c.val * s b from
    congrArg Prod.snd he))) rfl

lemma prod_bound
    (ha : ∀ (H : Subgroup A) (S : Finset A),
      (∀ g ∈ S, ∀ h ∈ S, ∃ u : A, u * (g⁻¹ * h) * u⁻¹ ∈ H) →
      S.card ^ 2 ≤ Nat.card A * Nat.card H)
    (hb : ∀ (H : Subgroup B) (S : Finset B),
      (∀ g ∈ S, ∀ h ∈ S, ∃ u : B, u * (g⁻¹ * h) * u⁻¹ ∈ H) →
      S.card ^ 2 ≤ Nat.card B * Nat.card H)
    (H : Subgroup (A × B)) (S : Finset (A × B))
    (hS : ∀ g ∈ S, ∀ h ∈ S, ∃ u : A × B, u * (g⁻¹ * h) * u⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card (A × B) * Nat.card H := by
  classical
  let K := H.comap (MonoidHom.inr A B)
  let L := H.map (MonoidHom.fst A B)
  have hi : (S.image Prod.fst).card ^ 2 ≤ Nat.card A * Nat.card L := by
    apply ha
    intro a ha' b hb'
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha'
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hb'
    obtain ⟨u,hu⟩ := hS g hg h hh
    exact ⟨u.1,_,hu,rfl⟩
  have hf : S.card ≤ Nat.sqrt (Nat.card B * Nat.card K) * (S.image Prod.fst).card := by
    apply card_le_mul_card_image
    intro a _
    let F := S.filter (fun g => g.1 = a)
    have hF : (F.image Prod.snd).card = F.card := by
      apply card_image_iff.mpr
      exact fun g hg h hh e => Prod.ext
        ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm) e
    apply Nat.le_sqrt.mpr
    change F.card * F.card ≤ _
    rw [← pow_two, ← hF]
    apply hb
    intro b hb' c hc
    obtain ⟨⟨x,y⟩,hg,rfl⟩ := mem_image.mp hb'
    obtain ⟨⟨z,w⟩,hh,rfl⟩ := mem_image.mp hc
    have hx : x = z := (mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm
    subst z
    obtain ⟨⟨u,v⟩,hu⟩ := hS _ (mem_filter.mp hg).1 _ (mem_filter.mp hh).1
    refine ⟨v,?_⟩
    change (1,v * (y⁻¹ * w) * v⁻¹) ∈ H
    change (u * (x⁻¹ * x) * u⁻¹,v * (y⁻¹ * w) * v⁻¹) ∈ H at hu
    simpa using hu
  refine (Nat.pow_le_pow_left hf 2).trans ?_
  rw [mul_pow, Nat.card_prod]
  have hk := Nat.sqrt_le (Nat.card B * Nat.card K)
  rw [← pow_two] at hk
  refine (Nat.mul_le_mul hk hi).trans ?_
  rw [show Nat.card B * Nat.card K * (Nat.card A * Nat.card L) =
      Nat.card A * Nat.card B * (Nat.card K * Nat.card L) by ring]
  exact Nat.mul_le_mul_left _ (projection_size H)

lemma exists_min_normal (A : Type) [Group A] [Finite A] [Nontrivial A] :
    ∃ N : Subgroup A, Minimal (fun K : Subgroup A => K.Normal ∧ K ≠ ⊥) N := by
  exact (Set.toFinite {K : Subgroup A | K.Normal ∧ K ≠ ⊥}).exists_minimal
    ⟨⊤, inferInstance, top_ne_bot⟩

omit [Finite A] in
lemma independent_join (D V : Subgroup A) [D.Normal] [V.Normal] (hd : Disjoint D V) :
    Nonempty ((D × V) ≃* ↥(D ⊔ V)) := by
  have hc : ∀ x : D, ∀ y : V, Commute (D.subtype x) (V.subtype y) :=
    fun x y => D.commute_of_normal_of_disjoint V (by infer_instance) (by infer_instance)
      hd _ _ x.property y.property
  let f := D.subtype.noncommCoprod V.subtype hc
  have fi : Function.Injective f := (MonoidHom.noncommCoprod_injective _ _ hc).mpr
    ⟨D.subtype_injective,V.subtype_injective,by simpa only [Subgroup.subtype_range] using hd⟩
  have fr : f.range = D ⊔ V := by
    unfold f
    rw [MonoidHom.noncommCoprod_range, Subgroup.subtype_range,
      Subgroup.subtype_range]
  exact ⟨(MonoidHom.ofInjective fi).trans (MulEquiv.subgroupCongr fr)⟩

/-- An isomorphism invariant of finite groups true of simple groups and closed under
direct products holds for every minimal nontrivial normal subgroup. -/
lemma minimal_induction
    (P : ∀ (T : Type) [Group T] [Finite T], Prop)
    (iso : ∀ {T U : Type} [Group T] [Finite T] [Group U] [Finite U],
      (T ≃* U) → P T → P U)
    (prod : ∀ {T U : Type} [Group T] [Finite T] [Group U] [Finite U],
      P T → P U → P (T × U))
    (simple : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], P T)
    (N : Subgroup A) (hn : Minimal (fun K : Subgroup A => K.Normal ∧ K ≠ ⊥) N) :
    P N := by
  classical
  induction kEq : Nat.card N using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have : N.Normal := hn.prop.1
    have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hn.prop.2
    obtain ⟨D,hd⟩ := exists_min_normal N
    have : D.Normal := hd.prop.1
    by_cases ht : D = ⊤
    · have : IsSimpleGroup N := by
        refine (isSimpleGroup_iff _).mpr ⟨inferInstance, fun W hw => ?_⟩
        by_cases h : W = ⊥
        · exact Or.inl h
        · exact Or.inr (top_unique (ht ▸ hd.le_of_le ⟨hw,h⟩ (ht.symm ▸ le_top)))
      exact simple N
    have hlt : Nat.card D < k := by
      rw [← kEq]
      exact lt_of_le_of_ne (Nat.card_le_card_of_injective _ D.subtype_injective)
        (mt D.eq_top_of_card_eq ht)
    have pd : P D := ih _ hlt D hd rfl
    obtain ⟨V,hv⟩ := (Set.toFinite {W : Subgroup N | W.Normal ∧ P W}).exists_maximal
      ⟨D,hd.prop.1,pd⟩
    have : V.Normal := hv.prop.1
    -- Each ambient conjugate of D must already be in V.
    have hc : D.map N.subtype ≤ (V.map N.subtype).normalCore := by
      rintro _ ⟨x,hx,rfl⟩ g
      let e : MulAut N := MulAut.conjNormal g
      let E := D.map e.toMonoidHom
      have : E.Normal := hd.prop.1.map _ e.surjective
      have he : E ≤ V := by
        by_contra h
        have hdis : Disjoint E V := by
          apply Subgroup.disjoint_def.mpr
          rintro _ ⟨z,hz,rfl⟩ hz'
          have hz0 : D ⊓ V.comap e.toMonoidHom = ⊥ := by
            by_contra nb
            exact h (Subgroup.map_le_iff_le_comap.mpr
              ((hd.le_of_le ⟨inferInstance,nb⟩ inf_le_left).trans inf_le_right))
          have hm : z ∈ D ⊓ V.comap e.toMonoidHom := ⟨hz,hz'⟩
          rw [hz0,Subgroup.mem_bot] at hm
          rw [hm,map_one]
        have pe : P E := iso (D.equivMapOfInjective _ e.injective) pd
        obtain ⟨eqv⟩ := independent_join E V hdis
        have pj : P ↥(E ⊔ V) := iso eqv (prod pe hv.prop.2)
        exact h (le_sup_left.trans (hv.le_of_ge ⟨inferInstance,pj⟩ le_sup_right))
      exact ⟨e x,he ⟨x,hx,rfl⟩,rfl⟩
    have hne : (V.map N.subtype).normalCore ≠ ⊥ := by
      intro eq
      rw [eq,le_bot_iff,D.map_eq_bot_iff_of_injective N.subtype_injective] at hc
      exact hd.prop.2 hc
    have hNV : N ≤ V.map N.subtype :=
      (hn.le_of_le ⟨inferInstance,hne⟩
        ((V.map N.subtype).normalCore_le.trans (Subgroup.map_subtype_le V))).trans
        (V.map N.subtype).normalCore_le
    have vt : V = ⊤ := by
      apply Subgroup.map_injective N.subtype_injective
      rw [← MonoidHom.range_eq_map, Subgroup.subtype_range]
      exact le_antisymm (Subgroup.map_subtype_le V) hNV
    have pv : P V := hv.prop.2
    subst V
    exact iso Subgroup.topEquiv pv

omit [Finite A] [Finite B] in
lemma iso_bound (e : A ≃* B)
    (ha : ∀ (H : Subgroup A) (S : Finset A),
      (∀ g ∈ S, ∀ h ∈ S, ∃ u : A, u * (g⁻¹ * h) * u⁻¹ ∈ H) →
      S.card ^ 2 ≤ Nat.card A * Nat.card H)
    (H : Subgroup B) (S : Finset B)
    (hS : ∀ g ∈ S, ∀ h ∈ S, ∃ u : B, u * (g⁻¹ * h) * u⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card B * Nat.card H := by
  rw [Nat.card_congr e.symm.toEquiv,
    Nat.card_congr (H.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).toEquiv,
    ← card_map (f := e.symm.toEquiv.toEmbedding) (s := S)]
  apply ha
  intro g hg h hh
  obtain ⟨a,ha',rfl⟩ := mem_map.mp hg
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hh
  obtain ⟨u,hu⟩ := hS a ha' b hb
  refine ⟨e.symm u,_,hu,?_⟩
  change e.symm (u * (a⁻¹ * b) * u⁻¹) = e.symm u * ((e.symm a)⁻¹ * e.symm b) * (e.symm u)⁻¹
  simp

omit [Finite A] in
lemma orbit_size {n : ℕ} [MulAction A (Fin n)] [IsPretransitive A (Fin n)] (x : Fin n) :
    Nat.card A = n * Nat.card (stabilizer A x) := by
  rw [(stabilizer A x).card_eq_card_quotient_mul_card_subgroup,
    ← Nat.card_congr (orbitEquivQuotientStabilizer A x),orbit_eq_univ]
  simp

/-- Slice an intersecting family along left cosets of a transitive subgroup. -/
lemma slice_bound {n : ℕ} [MulAction A (Fin n)] [IsPretransitive A (Fin n)]
    (N : Subgroup A) [IsPretransitive N (Fin n)]
    (hn : ∀ (H : Subgroup N) (S : Finset N),
      (∀ g ∈ S, ∀ h ∈ S, ∃ u : N, u * (g⁻¹ * h) * u⁻¹ ∈ H) →
      S.card ^ 2 ≤ Nat.card N * Nat.card H)
    (S : Finset A) (x : Fin n)
    (hS : ∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) :
    S.card ^ 2 ≤ Nat.card (stabilizer A x) ^ 2 * n := by
  classical
  let := Fintype.ofFinite N
  let := Fintype.ofFinite (A ⧸ N)
  let q := fun g : A => (g : A ⧸ N)
  let m := Nat.card N * Nat.card (stabilizer N x)
  have hf : S.card ≤ Nat.sqrt m * (univ : Finset (A ⧸ N)).card := by
    refine card_le_mul_card_image_of_maps_to (f := q) (fun _ _ => mem_univ _) _ ?_
    intro z _
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
    let F := univ.filter (fun b : N => a * b.val ∈ S)
    have hF : F.card ^ 2 ≤ m := by
      apply hn
      intro g hg h hh
      obtain ⟨y,hy⟩ := hS _ (mem_filter.mp hg).2 _ (mem_filter.mp hh).2
      rw [mul_smul,mul_smul] at hy
      have he : g • y = h • y := (MulAction.injective a) hy
      obtain ⟨u,hu⟩ := exists_smul_eq N y x
      refine ⟨u,mem_stabilizer_iff.mpr ?_⟩
      rw [← hu,mul_smul,inv_smul_smul,mul_smul,mul_smul,← he,inv_smul_smul]
    have hcov : S.filter (fun b => q b = (a : A ⧸ N)) ⊆ F.image (fun c : N => a * c.val) := by
      intro b hb
      obtain ⟨hbs,hq⟩ := mem_filter.mp hb
      refine mem_image.mpr ⟨⟨a⁻¹ * b,QuotientGroup.eq.mp hq.symm⟩,?_,mul_inv_cancel_left _ _⟩
      exact mem_filter.mpr ⟨mem_univ _, by simpa using hbs⟩
    rw [pow_two] at hF
    exact (card_le_card hcov).trans (card_image_le.trans (Nat.le_sqrt.mpr hF))
  rw [card_univ,← Nat.card_eq_fintype_card] at hf
  have hq : Nat.card (A ⧸ N) * Nat.card (stabilizer N x) = Nat.card (stabilizer A x) := by
    have eq := N.card_eq_card_quotient_mul_card_subgroup
    rw [orbit_size (A := A) x,orbit_size (A := N) x,mul_left_comm (Nat.card (A ⧸ N))] at eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt x.isLt) eq.symm
  refine (Nat.pow_le_pow_left hf 2).trans ?_
  have hk := Nat.sqrt_le m
  rw [← pow_two] at hk
  rw [mul_pow,← hq]
  refine (Nat.mul_le_mul_right _ hk).trans ?_
  unfold m
  rw [orbit_size (A := N) x]
  exact le_of_eq (by ring)

lemma simple_bound (alt : H1) (other : H2) (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    (H : Subgroup T) (S : Finset T)
    (hS : ∀ g ∈ S, ∀ h ∈ S, ∃ u : T, u * (g⁻¹ * h) * u⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  classical
  by_cases hb : H = ⊥
  · have h1 : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb'
      obtain ⟨u,hu⟩ := hS a ha b hb'
      rw [hb,Subgroup.mem_bot,mul_inv_eq_one] at hu
      exact (inv_mul_eq_one.mp (mul_left_cancel (hu.trans (mul_one u).symm)))
    have hp : 0 < Nat.card T * Nat.card H := Nat.mul_pos Nat.card_pos Nat.card_pos
    exact (Nat.pow_le_pow_left h1 2).trans (by rw [one_pow];exact hp)
  by_cases ht : H = ⊤
  · have hh : Nat.card H = Nat.card T := by
      rw [ht]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    let := Fintype.ofFinite T
    rw [hh,Nat.card_eq_fintype_card,← pow_two]
    exact Nat.pow_le_pow_left (card_le_univ S) 2
  by_cases h : ∃ n : ℕ, Nonempty (T ≃* alternatingGroup (Fin n))
  · exact alt T h H hb ht S hS
  · exact other T (fun n => ⟨fun e => h ⟨n,⟨e⟩⟩⟩) H hb ht S hS

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_17783.main := by
  intro alt other
  refine ⟨1, ?_⟩
  intro n hn G hG S x hS
  have sq : S.card ^ 2 ≤ Nat.card (stabilizer G x) ^ 2 * n := by
    rcases subsingleton_or_nontrivial G with hs | hg
    · have h1 : S.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
      have h2 : 0 < Nat.card (stabilizer G x) := Nat.card_pos
      exact (Nat.pow_le_pow_left h1 2).trans (by rw [one_pow]; exact Nat.mul_pos (pow_pos h2 2) hn)
    have : IsPretransitive G (Fin n) := hG.1
    obtain ⟨N,hN⟩ := exists_min_normal G
    have : IsPretransitive N (Fin n) := hG.2 N hN.prop.1 hN.prop.2
    apply slice_bound N _ S x hS
    let P : ∀ (T : Type) [Group T] [Finite T], Prop := fun T _ _ =>
      ∀ (H : Subgroup T) (R : Finset T),
        (∀ g ∈ R, ∀ b ∈ R, ∃ u : T, u * (g⁻¹ * b) * u⁻¹ ∈ H) →
        R.card ^ 2 ≤ Nat.card T * Nat.card H
    exact minimal_induction P (fun e => iso_bound e)
      (fun a b => prod_bound a b) (fun T => simple_bound alt other T) N hN
  rw [one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact_mod_cast sq

end OMA.R_arxiv_2403_17783_R2
