import OMAStatements.S_mo_251956_c2
namespace OMA.P_mo_251956_c2
open Finset

/-- The norm element `∑ g ^ i`, `i < |G|`, in the group ring. -/
noncomputable def NN (R : Type) [CommRing R] {G : Type} [Group G] (g : G) : MonoidAlgebra R G :=
  ∑ i ∈ range (Nat.card G), (MonoidAlgebra.of R G g) ^ i

lemma of_mul_NN (R : Type) [CommRing R] {G : Type} [Group G] [Finite G] (g : G) :
    MonoidAlgebra.of R G g * NN R g = NN R g := by
  have h := mul_geom_sum (MonoidAlgebra.of R G g) (Nat.card G)
  rw [← map_pow, pow_card_eq_one', map_one, sub_self, sub_mul, one_mul, sub_eq_zero] at h
  exact h

lemma NN_mul_NN (R : Type) [CommRing R] {G : Type} [Group G] [Finite G] (g : G) :
    NN R g * NN R g = Nat.card G • NN R g := by
  have h : ∀ i : ℕ, (MonoidAlgebra.of R G g) ^ i * NN R g = NN R g := by
    intro i
    induction i with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, of_mul_NN, ih]
  have h0 : NN R g * NN R g = ∑ i ∈ range (Nat.card G), (MonoidAlgebra.of R G g) ^ i * NN R g := by
    rw [← Finset.sum_mul]; rfl
  rw [h0, Finset.sum_congr rfl (fun i _ => h i)]
  simp

/-- A saturated proper left ideal of `ℤ[G]` which contains all multiples of the norms. -/
def Good {G : Type} [Group G] (K : Ideal (MonoidAlgebra ℤ G)) : Prop :=
  (1 : MonoidAlgebra ℤ G) ∉ K ∧ (∀ (D : ℤ) (y : MonoidAlgebra ℤ G), D ≠ 0 → D • y ∈ K → y ∈ K) ∧
    ∀ g : G, g ≠ 1 → ∀ x, NN ℤ g * x ∈ K

lemma NN_fix {R G V : Type} [CommRing R] [Group G] [AddCommGroup V]
    (Φ : MonoidAlgebra R G →+* AddMonoid.End V) (g : G) (v : V)
    (h : Φ (MonoidAlgebra.of R G g) v = v) : Φ (NN R g) v = Nat.card G • v := by
  have hi : ∀ i : ℕ, (Φ (MonoidAlgebra.of R G g) ^ i) v = v := by
    intro i
    induction i with
    | zero => rfl
    | succ n ih => 
      rw [pow_succ]
      change (Φ (MonoidAlgebra.of R G g) ^ n) (Φ (MonoidAlgebra.of R G g) v) = v
      rw [h, ih]
  rw [NN, map_sum]
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
  simp only [map_pow]
  refine (Finset.sum_congr rfl (fun i _ => hi i)).trans ?_
  simp

lemma NN_fix_mat {R G : Type} {n : ℕ} [CommRing R] [Group G]
    (Φ : MonoidAlgebra R G →+* Matrix (Fin n) (Fin n) ℂ) (g : G) (v : Fin n → ℂ)
    (h : (Φ (MonoidAlgebra.of R G g)).mulVec v = v) :
    (Φ (NN R g)).mulVec v = Nat.card G • v := by
  have hi : ∀ i : ℕ, (Φ (MonoidAlgebra.of R G g) ^ i).mulVec v = v := by
    intro i
    induction i with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, ih]
  rw [NN, map_sum, Matrix.sum_mulVec]
  simp only [map_pow]
  rw [Finset.sum_congr rfl (fun i _ => hi i)]
  simp

lemma good_of_rep {G : Type} [Group G] [Finite G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (h : ∀ g : G, g ≠ 1 → ∀ v : Fin n → ℂ,
      (ρ g : Matrix (Fin n) (Fin n) ℂ).mulVec v = v → v = 0) :
    ∃ K : Ideal (MonoidAlgebra ℤ G), Good K := by
  let Φ : MonoidAlgebra ℤ G →ₐ[ℤ] Matrix (Fin n) (Fin n) ℂ :=
    MonoidAlgebra.lift ℤ _ G ((Units.coeHom _).comp ρ)
  have hΦ : ∀ g, Φ (MonoidAlgebra.of ℤ G g) = (ρ g : Matrix (Fin n) (Fin n) ℂ) := by
    intro g
    simp [Φ]
  let v : Fin n → ℂ := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)
  let K : Ideal (MonoidAlgebra ℤ G) :=
    { carrier := {y | (Φ y).mulVec v = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, Matrix.add_mulVec, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro c y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero] }
  have hK : ∀ y, y ∈ K ↔ (Φ y).mulVec v = 0 := fun y => Iff.rfl
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [hK, map_one, Matrix.one_mulVec]
    exact hv
  · intro D y hD hy
    rw [hK] at hy ⊢
    rw [map_smul, Matrix.smul_mulVec, smul_eq_zero] at hy
    exact hy.resolve_left hD
  · intro g hg x
    rw [hK]
    apply h g hg
    rw [← hΦ, Matrix.mulVec_mulVec, ← map_mul, ← mul_assoc, of_mul_NN]

lemma frob_of_good {G : Type} [Group G] [Finite G] (K : Ideal (MonoidAlgebra ℤ G)) (hK : Good K) :
    ∃ (N : Type) (_ : Group N) (_ : Finite N) (_ : Nontrivial N) (φ : G →* MulAut N),
      ∀ g : G, g ≠ 1 → ∀ x : N, φ g x = x → x = 1 := by
  obtain ⟨hK1, hK2, hK3⟩ := hK
  obtain ⟨p, hpc, hp⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  have hcop : Nat.Coprime p (Nat.card G) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd Nat.card_pos hd
    omega
  let I : Ideal (MonoidAlgebra ℤ G) := K ⊔ Ideal.span {(p : MonoidAlgebra ℤ G)}
  have hfin : Module.Finite ℤ (MonoidAlgebra ℤ G) := inferInstance
  have hI1 : (1 : MonoidAlgebra ℤ G) ∉ I := by
    intro h1
    obtain ⟨k, hk, z, hz, hs⟩ := Submodule.mem_sup.1 h1
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hf : Module.Finite ℤ (MonoidAlgebra ℤ G ⧸ K) :=
      Module.Finite.of_surjective (K.mkQ.toAddMonoidHom.toIntLinearMap)
        (Submodule.mkQ_surjective K)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(p : ℤ)}) (⊤ : Submodule ℤ (MonoidAlgebra ℤ G ⧸ K)) hf.fg_top (by
        intro y _
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K y
        have e : K.mkQ y = (p : ℤ) • K.mkQ (y * x) := by
          have e1 : y = y * k + (p : ℤ) • (y * x) := by
            conv_lhs => rw [← mul_one y, ← hs]
            rw [mul_add, natCast_zsmul, nsmul_eq_mul, (Nat.cast_commute p (y * x)).eq, mul_assoc]
          conv_lhs => rw [e1]
          rw [map_add, map_zsmul]
          have : K.mkQ (y * k) = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact K.mul_mem_left _ hk
          rw [this, zero_add]
        rw [e]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
    have h2 := hr0 (K.mkQ 1) trivial
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
    refine hK1 (hK2 r 1 ?_ h2)
    rintro rfl
    rw [Ideal.mem_span_singleton, zero_sub, dvd_neg] at hr
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hr)
  have hpN : ∀ x : MonoidAlgebra ℤ G ⧸ I, p • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I x
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, nsmul_eq_mul]
    apply Submodule.mem_sup_right
    rw [(Nat.cast_commute p y).eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hf : Module.Finite ℤ (MonoidAlgebra ℤ G ⧸ I) :=
    Module.Finite.of_surjective (I.mkQ.toAddMonoidHom.toIntLinearMap)
      (Submodule.mkQ_surjective I)
  have hfin2 : Finite (MonoidAlgebra ℤ G ⧸ I) := by
    apply Module.finite_of_fg_torsion
    intro x
    refine ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hp.ne_zero)⟩, ?_⟩
    change (p : ℤ) • x = 0
    rw [natCast_zsmul]
    exact hpN x
  have hnt : Nontrivial (MonoidAlgebra ℤ G ⧸ I) := by
    refine ⟨I.mkQ 1, 0, ?_⟩
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hI1
  let act : MonoidAlgebra ℤ G →+* AddMonoid.End (MonoidAlgebra ℤ G ⧸ I) :=
    Module.toAddMonoidEnd _ _
  have hact : ∀ (g h : G) (x : MonoidAlgebra ℤ G ⧸ I), act (MonoidAlgebra.of ℤ G (g * h)) x =
      act (MonoidAlgebra.of ℤ G g) (act (MonoidAlgebra.of ℤ G h) x) := by
    intro g h x
    rw [map_mul, map_mul]
    rfl
  have hact1 : ∀ x : MonoidAlgebra ℤ G ⧸ I, act (MonoidAlgebra.of ℤ G 1) x = x := by
    intro x
    rw [map_one, map_one]
    rfl
  let φ : G →* MulAut (Multiplicative (MonoidAlgebra ℤ G ⧸ I)) :=
    { toFun := fun g =>
        { toFun := fun x => Multiplicative.ofAdd (act (MonoidAlgebra.of ℤ G g) x.toAdd)
          invFun := fun x => Multiplicative.ofAdd (act (MonoidAlgebra.of ℤ G g⁻¹) x.toAdd)
          left_inv := fun x => by
            simp only [toAdd_ofAdd]
            rw [← hact, inv_mul_cancel, hact1, ofAdd_toAdd]
          right_inv := fun x => by
            simp only [toAdd_ofAdd]
            rw [← hact, mul_inv_cancel, hact1, ofAdd_toAdd]
          map_mul' := fun x y => by rw [toAdd_mul, map_add, ofAdd_add] }
      map_one' := by
        ext x
        exact hact1 x.toAdd
      map_mul' := by
        intro g h
        ext x
        exact hact g h x.toAdd }
  refine ⟨Multiplicative (MonoidAlgebra ℤ G ⧸ I), inferInstance, inferInstance, inferInstance,
    φ, ?_⟩
  intro g hg x hx
  have hx' : act (MonoidAlgebra.of ℤ G g) x.toAdd = x.toAdd := hx
  have h1 := NN_fix act g x.toAdd hx'
  have h2 : act (NN ℤ g) x.toAdd = 0 := by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective I x.toAdd
    rw [← hy]
    change NN ℤ g • I.mkQ y = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (hK3 g hg y)
  rw [h2] at h1
  have h3 := hpN x.toAdd
  have h4 : x.toAdd = 0 := by
    have ho1 := addOrderOf_dvd_of_nsmul_eq_zero h3
    have ho2 := addOrderOf_dvd_of_nsmul_eq_zero h1.symm
    have := Nat.dvd_gcd ho1 ho2
    rw [hcop.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at this
    exact this
  exact h4

/-- counting: if every `g ≠ 1` has exactly one fixed point then there is a common fixed point -/
lemma common_fixed {G X : Type} [Group G] [Finite G] [Finite X] [Nonempty X] [MulAction G X]
    (h1 : ∀ g : G, g ≠ 1 → ∃ x : X, g • x = x)
    (h2 : ∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y) :
    ∃ x : X, ∀ g : G, g • x = x := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  by_cases hG : ∀ g : G, g = 1
  · exact ⟨Classical.arbitrary X, fun g => by rw [hG g, one_smul]⟩
  push Not at hG
  obtain ⟨g0, hg0⟩ := hG
  choose! f hf using h1
  -- the elements whose fixed point is in the orbit of x
  let A : X → Finset G := fun x => univ.filter (fun g => g ≠ 1 ∧ f g ∈ MulAction.orbit G x)
  have key : ∀ x, (A x).card + Nat.card (MulAction.orbit G x) = Nat.card G := by
    intro x
    have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (MulAction.orbit G x)
    have h3 : Fintype.card (Quotient (MulAction.orbitRel G (MulAction.orbit G x))) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨Quotient.mk'' ⟨x, MulAction.mem_orbit_self x⟩, ?_⟩
      intro q
      induction q using Quotient.inductionOn' with
      | h a =>
        apply Quotient.sound'
        change a ∈ MulAction.orbit G _
        exact MulAction.exists_smul_eq G _ a
    rw [h3, one_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))] at hb
    have h4 : ∀ g ∈ (univ.erase (1 : G)),
        Fintype.card (MulAction.fixedBy (MulAction.orbit G x) g) =
          if f g ∈ MulAction.orbit G x then 1 else 0 := by
      intro g hg
      have hg1 : g ≠ 1 := (Finset.mem_erase.1 hg).1
      split_ifs with hx
      · rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨f g, hx⟩, Subtype.ext (hf g hg1)⟩, ?_⟩
        rintro ⟨⟨y, hy⟩, hy'⟩
        apply Subtype.ext
        apply Subtype.ext
        exact h2 g hg1 _ _ (congrArg Subtype.val hy') (hf g hg1)
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨?_⟩
        rintro ⟨⟨y, hy⟩, hy'⟩
        apply hx
        rw [← h2 g hg1 _ _ (congrArg Subtype.val hy') (hf g hg1)]
        exact hy
    rw [Finset.sum_congr rfl h4, Finset.sum_boole] at hb
    have h5 : (univ.erase (1 : G)).filter (fun g => f g ∈ MulAction.orbit G x) = A x := by
      ext g
      simp [A]
    have h6 : Fintype.card (MulAction.fixedBy (MulAction.orbit G x) (1 : G)) =
        Nat.card (MulAction.orbit G x) := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_congr
      refine (Equiv.subtypeUnivEquiv ?_)
      intro y
      exact one_smul G y
    rw [h5, h6, ← Nat.card_eq_fintype_card] at hb
    simp only [Nat.cast_id] at hb
    omega
  have small : ∀ g : G, g ≠ 1 → 2 * Nat.card (MulAction.orbit G (f g)) ≤ Nat.card G := by
    intro g hg
    have h3 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (f g)
    simp only [← Nat.card_eq_fintype_card] at h3
    have h4 : 1 < Nat.card (MulAction.stabilizer G (f g)) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨g, hf g hg⟩, 1, fun h => hg (congrArg Subtype.val h)⟩⟩
    rw [← h3, mul_comm]
    exact Nat.mul_le_mul_left _ h4
  have all : ∀ g : G, g ≠ 1 → f g ∈ MulAction.orbit G (f g0) := by
    intro g hg
    by_contra hcon
    have hd : Disjoint (A (f g0)) (A (f g)) := by
      rw [Finset.disjoint_left]
      intro h ha hb
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      apply hcon
      have e1 := MulAction.orbit_eq_iff.2 ha.2
      have e2 := MulAction.orbit_eq_iff.2 hb.2
      rw [← e1, e2]
      exact MulAction.mem_orbit_self _
    have hsub : A (f g0) ∪ A (f g) ⊆ univ.erase 1 := by
      intro h hh
      simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card] at hc
    have := key (f g0)
    have := key (f g)
    have := small g0 hg0
    have := small g hg
    have : 0 < Nat.card G := Nat.card_pos
    omega
  have hA : A (f g0) = univ.erase 1 := by
    ext g
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, all g h⟩⟩
  have hk := key (f g0)
  rw [hA, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hk
  have h0 : 0 < Nat.card G := Nat.card_pos
  have h1' : Nat.card (MulAction.orbit G (f g0)) = 1 := by omega
  rw [Nat.card_eq_one_iff_unique] at h1'
  have hs := h1'.1
  refine ⟨f g0, fun g => ?_⟩
  exact congrArg Subtype.val (hs.elim ⟨g • f g0, MulAction.mem_orbit _ _⟩
    ⟨f g0, MulAction.mem_orbit_self _⟩)

lemma ideal_lift {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ Nat.card G) (K : Ideal (MonoidAlgebra (ZMod p) G))
    (h1 : (1 : MonoidAlgebra (ZMod p) G) ∉ K)
    (hN : ∀ g : G, g ≠ 1 → ∀ x, NN (ZMod p) g * x ∈ K) :
    ∃ ε : MonoidAlgebra (ZMod p) G, IsIdempotentElem ε ∧ ε ≠ 0 ∧
      ∀ g : G, g ≠ 1 → ∀ x, NN (ZMod p) g * x * ε = 0 := by
  have : NeZero (Nat.card G : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨K', hK⟩ := exists_isCompl K
  have ht : (1 : MonoidAlgebra (ZMod p) G) ∈ K ⊔ K' := by rw [hK.sup_eq_top]; trivial
  obtain ⟨k, hk, ε, hε, hs⟩ := Submodule.mem_sup.1 ht
  have hz : ∀ y, y ∈ K → y ∈ K' → y = 0 := fun y a b =>
    Submodule.disjoint_def.1 hK.disjoint y a b
  have hkill : ∀ y, y ∈ K → y * ε = 0 := by
    intro y hy
    apply hz
    · have : y * ε = y - y * k := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm ε k, hs]; exact mul_one y
      rw [this]
      exact K.sub_mem hy (K.mul_mem_left _ hk)
    · exact K'.mul_mem_left _ hε
  refine ⟨ε, ?_, ?_, fun g hg x => hkill _ (hN g hg x)⟩
  · have h2 := hkill k hk
    have h3 : (k + ε) * ε = ε := by rw [hs, one_mul]
    rw [add_mul, h2, zero_add] at h3
    exact h3
  · rintro rfl
    rw [add_zero] at hs
    exact h1 (hs ▸ hk)

lemma map_NN {R S G : Type} [CommRing R] [CommRing S] [Group G] (f : R →+* S) (g : G) :
    MonoidAlgebra.mapRingHom G f (NN R g) = NN S g := by
  simp [NN, map_sum]

lemma ker_div {G : Type} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    (x : MonoidAlgebra (ZMod (p ^ k)) G)
    (hx : MonoidAlgebra.mapRingHom G (ZMod.castHom (dvd_pow_self p hk) (ZMod p)) x = 0) :
    ∃ z : MonoidAlgebra (ZMod (p ^ k)) G, x = p • z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ∀ g, ∃ c : ZMod (p ^ k), x.coeff g = p • c := by
    intro g
    have h1 := congrArg (fun y => y.coeff g) hx
    simp only [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h1
    rw [← ZMod.natCast_zmod_val (x.coeff g), map_natCast, ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨d, hd⟩ := h1
    refine ⟨d, ?_⟩
    rw [← ZMod.natCast_zmod_val (x.coeff g), hd]
    simp
  choose c hc using h
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c), ?_⟩
  ext g
  exact hc g

lemma lift_k {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ Nat.card G)
    (ε : MonoidAlgebra (ZMod p) G) (h1 : IsIdempotentElem ε)
    (h2 : ∀ g : G, g ≠ 1 → ∀ x, NN (ZMod p) g * x * ε = 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ e : MonoidAlgebra (ZMod (p ^ k)) G,
      MonoidAlgebra.mapRingHom G (ZMod.castHom (dvd_pow_self p hk) (ZMod p)) e = ε ∧
      ∀ g : G, g ≠ 1 → ∀ x, NN (ZMod (p ^ k)) g * x * e = 0 := by
  have hz : ∀ y : MonoidAlgebra (ZMod (p ^ k)) G, (p ^ k) • y = 0 := by
    intro y
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)), ZMod.natCast_self, zero_smul]
  have hsurj : Function.Surjective
      (MonoidAlgebra.mapRingHom G (ZMod.castHom (dvd_pow_self p hk) (ZMod p))) := by
    rw [MonoidAlgebra.coe_mapRingHom]
    exact MonoidAlgebra.map_surjective _ (ZMod.ringHom_surjective _)
  obtain ⟨e, he, hee⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (MonoidAlgebra.mapRingHom G (ZMod.castHom (dvd_pow_self p hk) (ZMod p)))
    (by
      intro x hx
      obtain ⟨z, rfl⟩ := ker_div hk x hx
      exact ⟨k, by rw [smul_pow, hz]⟩) ε (hsurj ε) h1
  refine ⟨e, hee, ?_⟩
  have key : ∀ j : ℕ, ∀ g : G, g ≠ 1 → ∀ x, ∃ z, NN (ZMod (p ^ k)) g * x * e = p ^ j • z := by
    intro j
    induction j with
    | zero => exact fun g _ x => ⟨_, by rw [pow_zero, one_smul]⟩
    | succ j ih =>
      intro g hg x
      obtain ⟨z, hz1⟩ := ker_div hk (NN (ZMod (p ^ k)) g * x * e) (by
        rw [map_mul, map_mul, map_NN, hee]
        exact h2 g hg _)
      obtain ⟨z', hz'⟩ := ih g hg z
      have h3 : Nat.card G • (NN (ZMod (p ^ k)) g * x * e) = p ^ (j + 1) • z' := by
        calc Nat.card G • (NN (ZMod (p ^ k)) g * x * e)
            = (Nat.card G • NN (ZMod (p ^ k)) g) * x * e := by
              rw [smul_mul_assoc, smul_mul_assoc]
          _ = NN (ZMod (p ^ k)) g * (NN (ZMod (p ^ k)) g * x * (e * e)) := by
              rw [← NN_mul_NN, he.eq]; simp only [mul_assoc]
          _ = NN (ZMod (p ^ k)) g * (NN (ZMod (p ^ k)) g * x * e) * e := by
              simp only [mul_assoc]
          _ = p • (NN (ZMod (p ^ k)) g * z * e) := by
              rw [hz1, mul_smul_comm, smul_mul_assoc]
          _ = _ := by rw [hz', smul_smul, pow_succ']
      have hcop : Nat.Coprime (Nat.card G) (p ^ k) :=
        (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hp).symm).pow_right k
      have hu := ZMod.coe_mul_inv_eq_one _ hcop
      refine ⟨((Nat.card G : ZMod (p ^ k))⁻¹) • z', ?_⟩
      rw [smul_comm, ← h3, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)) (Nat.card G), smul_smul,
        mul_comm, hu, one_smul]
  intro g hg x
  obtain ⟨z, h⟩ := key k g hg x
  rw [h, hz]

lemma good_of_ideal {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ Nat.card G) (K : Ideal (MonoidAlgebra (ZMod p) G))
    (h1 : (1 : MonoidAlgebra (ZMod p) G) ∉ K)
    (hN : ∀ g : G, g ≠ 1 → ∀ x, NN (ZMod p) g * x ∈ K) :
    ∃ K : Ideal (MonoidAlgebra ℤ G), Good K := by
  obtain ⟨ε, he1, he2, he3⟩ := ideal_lift hp K h1 hN
  let I : Ideal (MonoidAlgebra ℤ G) := Ideal.span {a | ∃ g : G, g ≠ 1 ∧ ∃ x, a = NN ℤ g * x}
  let L : Ideal (MonoidAlgebra ℤ G) :=
    { carrier := {y | ∃ D : ℤ, D ≠ 0 ∧ D • y ∈ I}
      add_mem' := by
        rintro a b ⟨D, hD, ha⟩ ⟨E, hE, hb⟩
        refine ⟨D * E, mul_ne_zero hD hE, ?_⟩
        rw [smul_add]
        apply I.add_mem
        · rw [mul_comm, mul_smul]; exact zsmul_mem ha E
        · rw [mul_smul]; exact zsmul_mem hb D
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      smul_mem' := by
        rintro c y ⟨D, hD, hy⟩
        refine ⟨D, hD, ?_⟩
        rw [smul_eq_mul, ← mul_smul_comm]
        exact I.mul_mem_left _ hy }
  have hL : ∀ y, y ∈ L ↔ ∃ D : ℤ, D ≠ 0 ∧ D • y ∈ I := fun y => Iff.rfl
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [hL]
    rintro ⟨D, hD, hDI⟩
    obtain ⟨k, hk, hpk⟩ : ∃ k : ℕ, k ≠ 0 ∧ D.natAbs < p ^ k :=
      ⟨D.natAbs + 1, by omega,
        lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)⟩
    obtain ⟨e, hee, he⟩ := lift_k hp ε he1 he3 k hk
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have hI : ∀ a ∈ I, MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod (p ^ k))) a * e = 0 := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨g, hg, x, rfl⟩ := ha
        rw [map_mul, map_NN]
        exact he g hg _
      | zero => simp
      | add a b _ _ iha ihb => rw [map_add, add_mul, iha, ihb, add_zero]
      | smul c a _ iha => rw [smul_eq_mul, map_mul, mul_assoc, iha, mul_zero]
    have h2 := hI _ hDI
    rw [map_zsmul, map_one, smul_mul_assoc, one_mul] at h2
    apply he2
    ext h
    by_contra hne
    rw [← hee, MonoidAlgebra.coeff_mapRingHom] at hne
    have h3 := congrArg (fun y => y.coeff h) h2
    simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, MonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h3 hne
    set b := e.coeff h with hb
    rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff] at hne
    have hcop : Nat.Coprime b.val (p ^ k) :=
      (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hne).symm).pow_right k
    have hu := ZMod.coe_mul_inv_eq_one _ hcop
    rw [ZMod.natCast_zmod_val] at hu
    have h4 : ((D : ℤ) : ZMod (p ^ k)) = 0 := by
      rw [zsmul_eq_mul] at h3
      calc ((D : ℤ) : ZMod (p ^ k)) = D * b * b⁻¹ := by rw [mul_assoc, hu, mul_one]
        _ = 0 := by rw [h3, zero_mul]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    have h5 := Int.natAbs_dvd_natAbs.2 h4
    rw [Int.natAbs_natCast] at h5
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hD) h5
    omega
  · rintro D y hD ⟨E, hE, hy⟩
    exact ⟨E * D, mul_ne_zero hE hD, by rwa [mul_smul]⟩
  · intro g hg x
    exact ⟨1, one_ne_zero, by rw [one_smul]; exact Ideal.subset_span ⟨g, hg, x, rfl⟩⟩

lemma smul_conj_smul {G N : Type} [Group G] [Group N] [MulDistribMulAction G N] {p : ℕ}
    (g : G) (m : N) (P : Sylow p N) : g • (m • P) = (g • m) • (g • P) := by
  ext z
  simp only [Sylow.pointwise_smul_def, Sylow.smul_def,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  have h1 : ∀ (a b : N), (MulAut.conj a)⁻¹ • b = a⁻¹ * b * a := by
    intro a b
    rw [← map_inv]
    simp [MulAut.smul_def]
  rw [h1, h1]
  simp [smul_mul', smul_inv']

lemma exists_fixed_sylow {G N : Type} [Group G] [Finite G] [Group N] [Finite N]
    [MulDistribMulAction G N] (h : ∀ g : G, g ≠ 1 → ∀ x : N, g • x = x → x = 1)
    (p : ℕ) [Fact p.Prime] : ∃ P : Sylow p N, ∀ g : G, g • P = P := by
  have hinj : ∀ g : G, g ≠ 1 → ∀ a b : N, a⁻¹ * g • a = b⁻¹ * g • b → a = b := by
    intro g hg a b hab
    have h1 : g • (a * b⁻¹) = a * b⁻¹ := by
      rw [smul_mul', smul_inv']
      have : g • a = a * (b⁻¹ * g • b) := by rw [← hab]; group
      rw [this]
      group
    exact mul_inv_eq_one.1 (h g hg _ h1)
  apply common_fixed
  · intro g hg
    obtain ⟨P⟩ : Nonempty (Sylow p N) := inferInstance
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq N P (g • P)
    obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.1
      (fun a b hab => hinj g hg a b hab : Function.Injective (fun a : N => a⁻¹ * g • a))) x⁻¹
    refine ⟨m • P, ?_⟩
    rw [smul_conj_smul, ← hx, smul_smul]
    congr 1
    have : g • m = m * x⁻¹ := by rw [← hm]; group
    rw [this]
    group
  · intro g hg P Q hP hQ
    obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq N P Q
    have hst : ∀ y : MulAction.stabilizer N P, (g • (y : N)) ∈ MulAction.stabilizer N P := by
      intro y
      rw [MulAction.mem_stabilizer_iff]
      calc (g • (y : N)) • P = (g • (y : N)) • (g • P) := by rw [hP]
        _ = g • ((y : N) • P) := (smul_conj_smul _ _ _).symm
        _ = P := by rw [MulAction.mem_stabilizer_iff.1 y.2, hP]
    have hm : m⁻¹ * g • m ∈ MulAction.stabilizer N P := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      calc (g • m) • P = (g • m) • (g • P) := by rw [hP]
        _ = g • (m • P) := (smul_conj_smul _ _ _).symm
        _ = m • P := hQ
    let F : MulAction.stabilizer N P → MulAction.stabilizer N P :=
      fun y => ⟨(y : N)⁻¹ * g • (y : N), mul_mem (inv_mem y.2) (hst y)⟩
    have hF : Function.Injective F := by
      intro a b hab
      exact Subtype.ext (hinj g hg _ _ (congrArg Subtype.val hab))
    obtain ⟨m', hm'⟩ := Finite.injective_iff_surjective.1 hF ⟨_, hm⟩
    have h2 := hinj g hg _ _ (congrArg Subtype.val hm')
    rw [← h2]
    exact (MulAction.mem_stabilizer_iff.1 m'.2).symm

lemma module_of_frob {G N : Type} [Group G] [Finite G] [Group N] [Finite N] [Nontrivial N]
    [MulDistribMulAction G N] (h : ∀ g : G, g ≠ 1 → ∀ x : N, g • x = x → x = 1) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A : Type) (_ : AddCommGroup A) (_ : Nontrivial A)
      (σ : G →* AddMonoid.End A), (∀ a : A, p • a = 0) ∧
        ∀ g : G, g ≠ 1 → ∀ a : A, σ g a = a → a = 0 := by
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := N)).ne'
  have hpf : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := exists_fixed_sylow h p
  have hPmem : ∀ g : G, ∀ x ∈ P, g • x ∈ P := by
    intro g x hx
    have h1 : g • x ∈ g • P := by
      change g • x ∈ ((g • P : Sylow p N) : Subgroup N)
      rw [Sylow.pointwise_smul_def]
      exact Subgroup.smul_mem_pointwise_smul _ _ _ hx
    rwa [hP g] at h1
  let B : Subgroup N :=
    { carrier := {z | z ∈ P ∧ (∀ y ∈ P, y * z = z * y) ∧ z ^ p = 1}
      mul_mem' := by
        rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
        refine ⟨mul_mem ha1 hb1, ?_, ?_⟩
        · intro y hy
          rw [← mul_assoc, ha2 y hy, mul_assoc, hb2 y hy, mul_assoc]
        · rw [Commute.mul_pow (hb2 a ha1), ha3, hb3, one_mul]
      one_mem' := ⟨one_mem _, by simp, one_pow _⟩
      inv_mem' := by
        rintro a ⟨ha1, ha2, ha3⟩
        refine ⟨inv_mem ha1, ?_, by rw [inv_pow, ha3, inv_one]⟩
        intro y hy
        exact (Commute.inv_right (ha2 y hy : Commute y a)).eq }
  have hB : ∀ z, z ∈ B ↔ z ∈ P ∧ (∀ y ∈ P, y * z = z * y) ∧ z ^ p = 1 := fun z => Iff.rfl
  have hBG : ∀ (g : G) (z : B), g • (z : N) ∈ B := by
    rintro g ⟨z, hz1, hz2, hz3⟩
    refine ⟨hPmem g z hz1, ?_, ?_⟩
    · intro y hy
      have := hz2 (g⁻¹ • y) (hPmem _ y hy)
      have := congrArg (fun t => g • t) this
      simpa [smul_mul'] using this
    · change (g • z) ^ p = 1
      rw [← smul_pow', hz3, smul_one]
  let iB : CommGroup B :=
    { (inferInstance : Group B) with
      mul_comm := fun a b => Subtype.ext (b.2.2.1 a a.2.1) }
  have hBn : Nontrivial B := by
    have hPn : Nontrivial P := by
      have h1 := P.dvd_card_of_dvd_card hpN
      rw [← Finite.one_lt_card_iff_nontrivial]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos h1)
    have hc : Nontrivial (Subgroup.center P) := P.isPGroup'.center_nontrivial
    have hcp : p ∣ Nat.card (Subgroup.center P) := by
      obtain ⟨n, hn, hn'⟩ := (P.isPGroup'.to_subgroup (Subgroup.center P)).nontrivial_iff_card.1 hc
      rw [hn']
      exact dvd_pow_self p hn.ne'
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hcp
    refine ⟨⟨((z : P) : N), (z : P).2, ?_, ?_⟩, 1, ?_⟩
    · intro y hy
      exact congrArg Subtype.val (Subgroup.mem_center_iff.1 z.2 ⟨y, hy⟩)
    · have := pow_orderOf_eq_one z
      rw [hz] at this
      exact congrArg (fun t : Subgroup.center P => ((t : P) : N)) this
    · intro h1
      have h2 : ((z : P) : N) = 1 := congrArg Subtype.val h1
      have h3 : z = 1 := Subtype.ext (Subtype.ext h2)
      rw [h3, orderOf_one] at hz
      exact hp.one_lt.ne hz
  let σ : G →* AddMonoid.End (Additive B) :=
    { toFun := fun g =>
        { toFun := fun a => Additive.ofMul ⟨g • ((a.toMul : B) : N), hBG g _⟩
          map_zero' := congrArg Additive.ofMul (Subtype.ext (smul_one g))
          map_add' := fun a b => congrArg Additive.ofMul
            (Subtype.ext (smul_mul' g ((a.toMul : B) : N) ((b.toMul : B) : N))) }
      map_one' := by
        apply AddMonoidHom.ext
        intro a
        exact congrArg Additive.ofMul (Subtype.ext (one_smul G ((a.toMul : B) : N)))
      map_mul' := by
        intro g g'
        apply AddMonoidHom.ext
        intro a
        exact congrArg Additive.ofMul (Subtype.ext (mul_smul g g' ((a.toMul : B) : N))) }
  refine ⟨p, hpf, Additive B, inferInstance, inferInstance, σ, ?_, ?_⟩
  · intro a
    exact congrArg Additive.ofMul (Subtype.ext a.toMul.2.2.2 : a.toMul ^ p = 1)
  · intro g hg a ha
    have h1 : g • ((a.toMul : B) : N) = ((a.toMul : B) : N) :=
      congrArg (fun t : Additive B => ((t.toMul : B) : N)) ha
    exact congrArg Additive.ofMul (Subtype.ext (h g hg _ h1) : a.toMul = 1)

lemma exists_lin {G A : Type} [Group G] {p : ℕ} [AddCommGroup A] [Module (ZMod p) A]
    (σ : G →* AddMonoid.End A) :
    ∃ τ : G →* Module.End (ZMod p) A, ∀ (g : G) (a : A), τ g a = σ g a := by
  let f : G → Module.End (ZMod p) A := fun g => AddMonoidHom.toZModLinearMap p (σ g : A →+ A)
  have hf : ∀ g a, f g a = σ g a := fun g a => rfl
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · apply LinearMap.ext
    intro a
    rw [hf, map_one]
    rfl
  · intro g g'
    apply LinearMap.ext
    intro a
    rw [Module.End.mul_apply, hf, hf, hf, map_mul]
    rfl

lemma ideal_of_module {G A : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [AddCommGroup A]
    [Module (ZMod p) A] [Nontrivial A] (σ : G →* AddMonoid.End A)
    (h : ∀ g : G, g ≠ 1 → ∀ a : A, σ g a = a → a = 0) :
    ¬ p ∣ Nat.card G ∧ ∃ K : Ideal (MonoidAlgebra (ZMod p) G), (1 : MonoidAlgebra (ZMod p) G) ∉ K ∧
      ∀ g : G, g ≠ 1 → ∀ x, NN (ZMod p) g * x ∈ K := by
  obtain ⟨τ, hτ⟩ := exists_lin σ (p := p)
  constructor
  · intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    have hg1 : g ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hg
      exact (Fact.out : p.Prime).one_lt.ne hg
    have hch : CharP (Module.End (ZMod p) A) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (Module.End (ZMod p) A)).injective p
    have hgp : g ^ p = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hg)
    have h1 : (τ g - 1) ^ p = 0 := by
      rw [sub_pow_char_of_commute p (Commute.one_right _), ← map_pow, hgp,
        map_one, one_pow, sub_self]
    have hi : Function.Injective ⇑(τ g - 1) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      apply h g hg1
      rw [LinearMap.sub_apply, sub_eq_zero, hτ, Module.End.one_apply] at ha
      exact ha
    have hi2 : Function.Injective ⇑((τ g - 1) ^ p) := by
      rw [Module.End.coe_pow]
      exact hi.iterate p
    rw [h1] at hi2
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    exact hab (hi2 rfl)
  · obtain ⟨w, hw⟩ := exists_ne (0 : A)
    let Φ : MonoidAlgebra (ZMod p) G →ₐ[ZMod p] Module.End (ZMod p) A :=
      MonoidAlgebra.lift (ZMod p) _ G τ
    have hΦ : ∀ g, Φ (MonoidAlgebra.of (ZMod p) G g) = τ g := by
      intro g
      simp [Φ]
    let K : Ideal (MonoidAlgebra (ZMod p) G) :=
      { carrier := {y | Φ y w = 0}
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := by
          intro c y hy
          simp only [Set.mem_ofPred_eq] at hy ⊢
          rw [smul_eq_mul, map_mul, Module.End.mul_apply, hy, map_zero] }
    have hK : ∀ y, y ∈ K ↔ Φ y w = 0 := fun y => Iff.rfl
    refine ⟨K, ?_, ?_⟩
    · rw [hK, map_one]
      exact hw
    · intro g hg x
      rw [hK]
      apply h g hg
      rw [← hτ, ← hΦ, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, of_mul_NN]

lemma rep_of_good {G : Type} [Group G] [Finite G] (K : Ideal (MonoidAlgebra ℤ G)) (hK : Good K) :
    ∃ n : ℕ, 0 < n ∧ ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ,
      ∀ g : G, g ≠ 1 → ∀ v : Fin n → ℂ,
        (ρ g : Matrix (Fin n) (Fin n) ℂ).mulVec v = v → v = 0 := by
  obtain ⟨hK1, hK2, hK3⟩ := hK
  have hfin : Module.Finite ℤ (MonoidAlgebra ℤ G) := inferInstance
  have hf : Module.Finite ℤ (MonoidAlgebra ℤ G ⧸ K) :=
    Module.Finite.of_surjective (K.mkQ.toAddMonoidHom.toIntLinearMap)
      (Submodule.mkQ_surjective K)
  have hsm : ∀ (D : ℤ) (x : MonoidAlgebra ℤ G ⧸ K), D • x = 0 → D = 0 ∨ x = 0 := by
    intro D x hx
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K x
    by_cases hD : D = 0
    · exact Or.inl hD
    right
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hK2 D y hD hx
  have htf : Module.IsTorsionFree ℤ (MonoidAlgebra ℤ G ⧸ K) :=
    Module.IsTorsionFree.of_smul_eq_zero hsm
  have hfree : Module.Free ℤ (MonoidAlgebra ℤ G ⧸ K) := Module.free_of_finite_type_torsion_free'
  have hnt : Nontrivial (MonoidAlgebra ℤ G ⧸ K) := by
    refine ⟨K.mkQ 1, 0, ?_⟩
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hK1
  let b := Module.finBasis ℤ (MonoidAlgebra ℤ G ⧸ K)
  let act : MonoidAlgebra ℤ G →+* Module.End ℤ (MonoidAlgebra ℤ G ⧸ K) :=
    Module.toModuleEnd ℤ _
  let Φ : MonoidAlgebra ℤ G →+* Matrix (Fin (Module.finrank ℤ (MonoidAlgebra ℤ G ⧸ K)))
      (Fin (Module.finrank ℤ (MonoidAlgebra ℤ G ⧸ K))) ℂ :=
    ((Int.castRingHom ℂ).mapMatrix).comp
      (((LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom).comp act)
  have hΦ : ∀ g : G, g ≠ 1 → Φ (NN ℤ g) = 0 := by
    intro g hg
    have h1 : act (NN ℤ g) = 0 := by
      ext x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K x
      change NN ℤ g • K.mkQ y = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hK3 g hg y
    simp only [Φ, RingHom.comp_apply, h1, map_zero]
  refine ⟨_, Module.finrank_pos (R := ℤ) (M := MonoidAlgebra ℤ G ⧸ K),
    MonoidHom.toHomUnits (Φ.toMonoidHom.comp (MonoidAlgebra.of ℤ G)), ?_⟩
  intro g hg v hv
  have h1 := NN_fix_mat Φ g v hv
  rw [hΦ g hg, Matrix.zero_mulVec] at h1
  have h2 : (Nat.card G : ℂ) • v = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact h1.symm
  rw [smul_eq_zero] at h2
  exact h2.resolve_left (by exact_mod_cast Nat.card_pos.ne')

end OMA.P_mo_251956_c2

theorem OMA.solution : type_of% @OMA.S_mo_251956_c2.main := by
  intro G _ _
  constructor
  · rintro ⟨n, hn, ρ, h⟩
    obtain ⟨K, hK⟩ := OMA.P_mo_251956_c2.good_of_rep hn ρ h
    exact OMA.P_mo_251956_c2.frob_of_good K hK
  · rintro ⟨N, _, _, _, φ, h⟩
    let : MulDistribMulAction G N := MulDistribMulAction.compHom N φ
    obtain ⟨p, _, A, _, _, σ, h1, h2⟩ := OMA.P_mo_251956_c2.module_of_frob (G := G) (N := N) h
    have : Module (ZMod p) A := AddCommGroup.zmodModule h1
    obtain ⟨h3, K, h4, h5⟩ := OMA.P_mo_251956_c2.ideal_of_module (p := p) σ h2
    obtain ⟨L, hL⟩ := OMA.P_mo_251956_c2.good_of_ideal h3 K h4 h5
    exact OMA.P_mo_251956_c2.rep_of_good L hL
