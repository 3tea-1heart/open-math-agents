import OMAReductions.R_wp_mckay_conjecture_R2

/-!
# Central descent for the nonabelian Sylow case

For a Sylow subgroup P of G, put N = Z(G) ∩ [P,P]. Each element of N acts
by a scalar in a simple representation. Its determinant is trivial and its
order is a power of p, so the scalar is one in every degree prime to p.
This applies both to G and to the normalizer of P. Inflation therefore
preserves the two counts, and the normalizer descends exactly.

Iterate until the intersection is trivial or the Sylow image becomes
abelian. In the latter case commutators of lifts define a nontrivial
alternating pairing on the image, invariant under the whole normalizer.
-/

namespace OMA.R_wp_mckay_conjecture_R2_H3_R1

open CategoryTheory OMA.S_wp_mckay_conjecture OMA.R_wp_mckay_conjecture_R2

open scoped commutatorElement

variable {G : Type} [Group G]

private lemma central_scalar (V : FDRep ℂ G) [Simple V] (z : G)
    (hz : z ∈ Subgroup.center G) : ∃ c : ℂ, V.ρ z = c • (1 : Module.End ℂ V) := by
  let T : V ⟶ V := ⟨(Action.ρ V) z, fun g => by
    change (Action.ρ V) z * (Action.ρ V) g = (Action.ρ V) g * (Action.ρ V) z
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g]⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ T
  refine ⟨c, ?_⟩
  exact congrArg (fun f : V ⟶ V => f.hom.hom.hom) hc.symm

private lemma killed {p : ℕ} [hp : Fact p.Prime] (V : FDRep ℂ G) [Simple V]
    (hd : ¬ p ∣ Module.finrank ℂ V) (z : G) (hz : z ∈ Subgroup.center G)
    (hpow : ∃ k : ℕ, z ^ (p ^ k) = 1)
    (hdet : ∀ f : G →* ℂ, f z = 1) : V.ρ z = 1 := by
  obtain ⟨c, hc⟩ := central_scalar V z hz
  have h : LinearMap.det (V.ρ z) = 1 := hdet (LinearMap.det.comp V.ρ)
  rw [hc, LinearMap.det_smul, map_one, mul_one] at h
  obtain ⟨k, hk⟩ := hpow
  have ha : (V.ρ z) ^ (p ^ k) = 1 := by rw [← map_pow, hk, map_one]
  have hb : (V.ρ z) ^ Module.finrank ℂ V = 1 := by
    rw [hc, smul_pow, h, one_smul, one_pow]
  have ho : orderOf (V.ρ z) ∣ 1 := by
    rw [← ((hp.out.coprime_iff_not_dvd.mpr hd).pow_left k).gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho)

variable [Finite G]

private lemma simple_quot (N : Subgroup G) [N.Normal] (V : FDRep ℂ G)
    (W : FDRep ℂ (G ⧸ N)) (hc : ∀ x : G, V.character x = W.character (QuotientGroup.mk' N x)) :
    Simple V ↔ Simple W := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite N
  let _ := Fintype.ofFinite (G ⧸ N)
  rw [FDRep.simple_iff_char_is_norm_one, FDRep.simple_iff_char_is_norm_one]
  let e : G ≃ (G ⧸ N) × N := Subgroup.groupEquivQuotientProdSubgroup
  have hs := Fintype.sum_equiv e (fun x => V.character x * V.character x⁻¹)
    (fun y => W.character y.1 * W.character y.1⁻¹) (fun x => by
      rw [hc, hc, map_inv]
      rfl)
  rw [hs, Fintype.sum_prod_type, Subgroup.card_eq_card_quotient_mul_card_subgroup N,
    Nat.cast_mul, mul_comm (Nat.card (G ⧸ N) : ℂ)]
  have hn : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Finset.mul_sum, mul_right_inj' hn]

private lemma count_quot (p : ℕ) (N : Subgroup G) [N.Normal]
    (h : ∀ (V : FDRep ℂ G) [Simple V], ¬ p ∣ Module.finrank ℂ V → N ≤ V.ρ.ker) :
    p'Count G p = p'Count (G ⧸ N) p := by
  let q := QuotientGroup.mk' N
  let inflate := fun χ : (G ⧸ N) → ℂ => χ ∘ q
  have hi : Function.Injective inflate := by
    intro a b hab
    funext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact congrFun hab g
  unfold p'Count
  rw [← Set.ncard_image_of_injective _ hi]
  apply congrArg Set.ncard
  ext χ
  constructor
  · rintro ⟨V, hV, rfl, hd⟩
    let W := FDRep.of (QuotientGroup.lift N V.ρ (h V hd))
    have hc (x : G) : V.character x = W.character (q x) := rfl
    exact ⟨W.character, ⟨W, (simple_quot N V W hc).mp hV, rfl, hd⟩, (funext hc).symm⟩
  · rintro ⟨_, ⟨W, hW, rfl, hd⟩, rfl⟩
    let V : FDRep ℂ G := (Action.res (FGModuleCat ℂ) q).obj W
    have hc := character_res_comp q W
    exact ⟨V, (simple_quot N V W (congrFun hc)).mpr hW, hc, hd⟩

omit [Finite G] in
private lemma det_trivial (P : Subgroup G) (f : G →* ℂ) : ⁅P, P⁆ ≤ f.ker := by
  rw [Subgroup.commutator_le]
  intro a _ b _
  change f ⁅a,b⁆ = 1
  rw [commutatorElement_def, mul_assoc (a*b), ← mul_inv_rev, map_mul, map_mul,
    mul_comm (f a), ← map_mul, ← map_mul, mul_inv_cancel, map_one]

private lemma descend {L : Type} [Group L] [Finite L] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) (hp : IsPGroup p P) (f : G →* L) (hf : Function.Surjective f)
    (hz : f.ker ≤ Subgroup.center G) (hd : f.ker ≤ ⁅P,P⁆) :
    p'Count G p = p'Count L p := by
  refine Eq.trans (count_quot p f.ker ?_)
    (p'Count_congr p (QuotientGroup.quotientKerEquivOfSurjective f hf))
  intro V _ hv z h
  have hzP : z ∈ P := Subgroup.commutator_le_self P (hd h)
  obtain ⟨k,hk⟩ := hp (⟨z,hzP⟩ : P)
  exact killed V hv z (hz h) ⟨k, congrArg Subtype.val hk⟩
    (fun g => det_trivial P g (hd h))

private lemma descend_local {L : Type} [Group L] [Finite L] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) (hp : IsPGroup p P) (f : G →* L) (hf : Function.Surjective f)
    (hz : f.ker ≤ Subgroup.center G) (hd : f.ker ≤ ⁅P,P⁆)
    (U : Subgroup G) (V : Subgroup L) (hU : P ≤ U) (he : V.comap f = U) :
    p'Count U p = p'Count V p := by
  let g : U →* V := (f.domRestrict U).codRestrict V fun x =>
    show (x : G) ∈ V.comap f from he.symm ▸ x.property
  have hg : Function.Surjective g := by
    intro v
    obtain ⟨x, hx⟩ := hf v
    have hu : x ∈ U := by rw [← he, Subgroup.mem_comap, hx]; exact v.property
    exact ⟨⟨x,hu⟩, Subtype.ext hx⟩
  have hk (x : U) (hx : x ∈ g.ker) : (x : G) ∈ f.ker :=
    show f x = 1 from congrArg Subtype.val (show g x = 1 from hx)
  let B := P.subgroupOf U
  have hb : IsPGroup p B := by
    intro x
    obtain ⟨k,hk'⟩ := hp (⟨x.val.val,x.property⟩ : P)
    exact ⟨k, Subtype.ext (Subtype.ext (congrArg (fun z : P => (z : G)) hk'))⟩
  apply descend B hb g hg
  · intro x hx
    rw [Subgroup.mem_center_iff]
    exact fun y => Subtype.ext (Subgroup.mem_center_iff.mp (hz (hk x hx)) y)
  · have hle : ⁅P,P⁆ ≤ (⁅B,B⁆).map U.subtype := by
      rw [Subgroup.commutator_le]
      intro a ha b hb'
      let x : U := ⟨a,hU ha⟩
      let y : U := ⟨b,hU hb'⟩
      exact ⟨⁅x,y⁆, Subgroup.commutator_mem_commutator (show x ∈ B from ha)
        (show y ∈ B from hb'), map_commutatorElement U.subtype x y⟩
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hle (hd (hk x hx))
    exact (show y = x from Subtype.ext hyx) ▸ hy

omit [Finite G] in
private lemma comm_change {L : Type} [Group L] (f : G →* L)
    (hz : f.ker ≤ Subgroup.center G) {a b x y : G}
    (ha : f a = f x) (hb : f b = f y) : ⁅a,b⁆ = ⁅x,y⁆ := by
  have hu : x⁻¹ * a ∈ f.ker := by change f _ = 1; rw [map_mul, map_inv, ha, inv_mul_cancel]
  have hv : y⁻¹ * b ∈ f.ker := by change f _ = 1; rw [map_mul, map_inv, hb, inv_mul_cancel]
  have h (u v : G) (hu' : u ∈ Subgroup.center G) (hv' : v ∈ Subgroup.center G) :
      ⁅x*u,y*v⁆ = ⁅x,y⁆ := by
    rw [commutatorElement_def, commutatorElement_def, mul_assoc x u,
      ← Subgroup.mem_center_iff.mp hu' (y*v), mul_inv_rev x u, mul_inv_rev y v]
    calc
      _ = x * y * (v * x⁻¹) * v⁻¹ * y⁻¹ := by group
      _ = _ := by rw [← Subgroup.mem_center_iff.mp hv' x⁻¹]; group
  simpa using h _ _ (hz hu) (hz hv)

omit [Finite G] in
private lemma comm_mul (a b c : G) (ha : ⁅b,c⁆ ∈ Subgroup.center G) :
    ⁅a*b,c⁆ = ⁅a,c⁆ * ⁅b,c⁆ := by
  calc
    _ = a * ⁅b,c⁆ * a⁻¹ * ⁅a,c⁆ := by simp only [commutatorElement_def]; group
    _ = _ := by rw [Subgroup.mem_center_iff.mp ha a, mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp ha ⁅a,c⁆]

omit [Finite G] in
private lemma comm_swap (a b : G) : ⁅a,b⁆ = ⁅b,a⁆⁻¹ := by
  simp only [commutatorElement_def]
  group

/-- The abelian Sylow case reached by a final central quotient.
The normalizer must preserve a nontrivial alternating pairing. -/
def H1 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (p : ℕ) [Fact p.Prime] (Q : Sylow p L),
    ¬ (Q : Subgroup L).Normal → IsMulCommutative (Q : Subgroup L) →
    (∃ (A : Type) (_ : CommGroup A) (_ : Finite A)
        (b : ↥(Q : Subgroup L) → ↥(Q : Subgroup L) → A),
      (∀ x, b x x = 1) ∧ (∀ x y z, b (x*y) z = b x z * b y z) ∧
      (∀ x y z, b x (y*z) = b x y * b x z) ∧
      (∀ g : Subgroup.normalizer (Q : Set L), ∀ x y,
        b ((Q : Subgroup L).normalizerMonoidHom g x)
          ((Q : Subgroup L).normalizerMonoidHom g y) = b x y) ∧
      ∃ x y, b x y ≠ 1) →
    p'Count L p = p'Count (Subgroup.normalizer (Q : Set L)) p

/-- Residual nonabelian Sylow case with no central part in its derived subgroup. -/
def H2 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (p : ℕ) [Fact p.Prime] (Q : Sylow p L),
    ¬ (Q : Subgroup L).Normal →
    (∃ x ∈ (Q : Subgroup L), ∃ y ∈ (Q : Subgroup L), x * y ≠ y * x) →
    Subgroup.center L ⊓ ⁅(Q : Subgroup L), (Q : Subgroup L)⁆ = ⊥ →
    p'Count L p = p'Count (Subgroup.normalizer (Q : Set L)) p

lemma final_step (h : H1) {L : Type} [Group L] [Finite L] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) (Q : Sylow p L)
    (f : G →* L) (hf : Function.Surjective f) (hz : f.ker ≤ Subgroup.center G)
    (he : P.map f = (Q : Subgroup L))
    (hne : ∃ x ∈ P, ∃ y ∈ P, x * y ≠ y * x)
    (hn : ¬ (Q : Subgroup L).Normal)
    (hab : ∀ x ∈ (Q : Subgroup L), ∀ y ∈ (Q : Subgroup L), x * y = y * x) :
    p'Count L p = p'Count (Subgroup.normalizer (Q : Set L)) p := by
  let B := (Q : Subgroup L)
  have hlift (x : B) : ∃ a ∈ P, f a = x :=
    Subgroup.mem_map.mp (show x.val ∈ P.map f from he.symm ▸ x.property)
  choose r _hr hfr using hlift
  have hc (x y : B) : ⁅r x, r y⁆ ∈ Subgroup.center G := by
    apply hz
    change f _ = 1
    rw [map_commutatorElement, hfr, hfr, commutatorElement_eq_one_iff_mul_comm]
    exact hab x x.property y y.property
  let _ : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x) }
  let b (x y : B) : Subgroup.center G := ⟨⁅r x, r y⁆, hc x y⟩
  have hb (x y z : B) : b (x*y) z = b x z * b y z := by
    apply Subtype.ext
    change ⁅r (x*y), r z⁆ = ⁅r x, r z⁆ * ⁅r y, r z⁆
    rw [← comm_mul _ _ _ (hc y z)]
    exact comm_change f hz (by rw [map_mul, hfr, hfr, hfr]; rfl) rfl
  have hs (x y : B) : b x y = (b y x)⁻¹ := Subtype.ext (comm_swap _ _)
  apply h L p Q hn ⟨⟨fun x y => Subtype.ext (hab x x.property y y.property)⟩⟩
  refine ⟨Subgroup.center G, inferInstance, inferInstance, b, ?_, hb, ?_, ?_, ?_⟩
  · intro x
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr rfl)
  · intro x y z
    rw [hs x, hb, mul_inv_rev, ← hs x y, ← hs x z, mul_comm]
  · intro g x y
    obtain ⟨a, ha⟩ := hf g
    have heq (u : B) : f (r (B.normalizerMonoidHom g u)) = f (MulAut.conj a (r u)) := by
      rw [hfr, MulAut.conj_apply, map_mul, map_mul, map_inv, ha, hfr]
      rfl
    apply Subtype.ext
    exact (comm_change f hz (heq x) (heq y)).trans (by
      rw [← map_commutatorElement, MulAut.conj_apply, Subgroup.mem_center_iff.mp (hc x y) a,
        mul_inv_cancel_right])
  · obtain ⟨x,hx,y,hy,hxy⟩ := hne
    let u : B := ⟨f x, by change _ ∈ (Q : Subgroup L); rw [← he]; exact Subgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩
    let v : B := ⟨f y, by change _ ∈ (Q : Subgroup L); rw [← he]; exact Subgroup.mem_map.mpr ⟨y,hy,rfl⟩⟩
    refine ⟨u, v, fun eq => hxy (commutatorElement_eq_one_iff_mul_comm.mp ?_)⟩
    have hxu : f (r u) = f x := hfr u
    have hyv : f (r v) = f y := hfr v
    exact (comm_change f hz hxu hyv).symm.trans (congrArg Subtype.val eq)

theorem main : H1 → H2 → OMA.R_wp_mckay_conjecture_R2.H3 := by
  intro h₁ h₂ L _ _ p _ Q hn hne
  induction hm : Nat.card L using Nat.strong_induction_on generalizing L with
  | h m ih =>
    let P := (Q : Subgroup L)
    let N := Subgroup.center L ⊓ ⁅P,P⁆
    by_cases hN : N = ⊥
    · exact h₂ L p Q hn hne hN
    have hz : N ≤ Subgroup.center L := inf_le_left
    have hd : N ≤ ⁅P,P⁆ := inf_le_right
    have hnp := hd.trans (Subgroup.commutator_le_self P)
    have hnormal : N.Normal := by
      constructor
      intro x hx g
      rw [Subgroup.mem_center_iff.mp (hz hx) g, mul_inv_cancel_right]
      exact hx
    let f := QuotientGroup.mk' N
    have hf : Function.Surjective f := QuotientGroup.mk_surjective
    have hk : f.ker = N := QuotientGroup.ker_mk' N
    let R := Sylow.mapSurjective hf Q
    have he : P.map f = (R : Subgroup (L ⧸ N)) := rfl
    have hp : (R : Subgroup (L ⧸ N)).comap f = P := by
      rw [← he]
      exact Subgroup.comap_map_eq_self (hk.le.trans hnp)
    have hu : (Subgroup.normalizer (R : Set (L ⧸ N))).comap f =
        Subgroup.normalizer (Q : Set L) := by
      exact (Subgroup.comap_normalizer_eq_of_surjective (R : Subgroup (L ⧸ N)) hf).trans
        (congrArg (fun H : Subgroup L => Subgroup.normalizer (H : Set L)) hp)
    have hn' : ¬ (R : Subgroup (L ⧸ N)).Normal := by
      intro h
      apply hn
      change P.Normal
      rw [← hp]
      infer_instance
    refine (descend P Q.isPGroup' f hf (hk.le.trans hz) (hk.le.trans hd)).trans
      (Eq.trans ?_ (descend_local P Q.isPGroup' f hf (hk.le.trans hz) (hk.le.trans hd)
        (Subgroup.normalizer (Q : Set L)) (Subgroup.normalizer (R : Set (L ⧸ N)))
        Subgroup.le_normalizer hu).symm)
    by_cases hab : ∀ x ∈ (R : Subgroup (L ⧸ N)), ∀ y ∈ (R : Subgroup (L ⧸ N)), x*y = y*x
    · exact final_step h₁ P R f hf (hk.le.trans hz) he hne hn' hab
    push Not at hab
    have hlt : Nat.card (L ⧸ N) < m := by
      rw [← hm, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
      exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN)
    exact ih _ hlt (L ⧸ N) R hn' hab rfl

end OMA.R_wp_mckay_conjecture_R2_H3_R1

