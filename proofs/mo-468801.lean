import OMAStatements.S_mo_468801
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_468801 Matrix

lemma cohDim_add {F : Type} [Field F] {a b c : ℕ} (A : Matrix (Fin b) (Fin a) F)
    (B : Matrix (Fin c) (Fin b) F) (h : B * A = 0) :
    cohDim F A B + A.rank + B.rank = b := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [Matrix.mulVec_mulVec, h]
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fin_fun] at h3
  unfold cohDim Matrix.rank
  omega

lemma cohDim_eq {F : Type} [Field F] {a b c h : ℕ} (A : Matrix (Fin b) (Fin a) F)
    (B : Matrix (Fin c) (Fin b) F) (S : Matrix (Fin b) (Fin h) F) (hS : B * S = 0)
    (hu : ∀ x : Fin b → F, B.mulVec x = 0 →
      ∃! z : Fin h → F, ∃ y : Fin a → F, x = A.mulVec y + S.mulVec z) :
    h = cohDim F A B := by
  let g : (Fin h → F) →ₗ[F] LinearMap.ker B.mulVecLin :=
    S.mulVecLin.codRestrict _ (by intro z; simp [Matrix.mulVec_mulVec, hS])
  let W := (LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype
  have hb : Function.Bijective (W.mkQ.comp g) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have hz' : g z ∈ W := by simpa using hz
      obtain ⟨y, hy⟩ := hz'
      have hy' : A.mulVec y = S.mulVec z := hy
      obtain ⟨w, _, hw⟩ := hu 0 (by simp)
      rw [hw z ⟨-y, by rw [Matrix.mulVec_neg, hy']; simp⟩, hw 0 ⟨0, by simp⟩]
    · intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := W.mkQ_surjective q
      obtain ⟨z, ⟨y, hy⟩, _⟩ := hu x (by simpa using hx)
      refine ⟨z, ?_⟩
      rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨-y, ?_⟩
      change A.mulVec (-y) = S.mulVec z - x
      rw [hy, Matrix.mulVec_neg]; abel
  have := (LinearEquiv.ofBijective _ hb).finrank_eq
  rw [Module.finrank_fin_fun] at this
  exact this

lemma field_split {F : Type} [Field F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    ∃ (U : Matrix (Fin M.rank) (Fin m) F) (V : Matrix (Fin n) (Fin M.rank) F),
      U * M * V = 1 := by
  let e : LinearMap.range M.mulVecLin ≃ₗ[F] (Fin M.rank → F) :=
    (Module.finBasisOfFinrankEq F (LinearMap.range M.mulVecLin) rfl).equivFun
  obtain ⟨s, hs⟩ := M.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨t, ht⟩ := (LinearMap.range M.mulVecLin).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ t), LinearMap.toMatrix' (s ∘ₗ e.symm.toLinearMap), ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, Matrix.toLin'_one,
    LinearMap.id_apply, LinearEquiv.coe_coe]
  have h1 := LinearMap.congr_fun hs (e.symm z)
  have h2 : Matrix.toLin' M (s (e.symm z)) = (e.symm z : Fin m → F) := congrArg Subtype.val h1
  have h3 := LinearMap.congr_fun ht (e.symm z)
  rw [h2]
  have h4 : t (e.symm z : Fin m → F) = e.symm z := h3
  rw [h4, LinearEquiv.apply_symm_apply]

lemma lift_split {R : Type} [CommRing R] [IsLocalRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) :
    ∃ (U : Matrix (Fin (M.map (IsLocalRing.residue R)).rank) (Fin m) R)
      (V : Matrix (Fin n) (Fin (M.map (IsLocalRing.residue R)).rank) R),
      IsUnit (U * M * V) := by
  obtain ⟨U, V, h⟩ := field_split (M.map (IsLocalRing.residue R))
  have hs := IsLocalRing.residue_surjective (R := R)
  choose l hl using hs
  refine ⟨U.map l, V.map l, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  apply (isUnit_map_iff (IsLocalRing.residue R) _).1
  have hU : (U.map l).map (IsLocalRing.residue R) = U := by ext i j; simp [hl]
  have hV : (V.map l).map (IsLocalRing.residue R) = V := by ext i j; simp [hl]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, hU, hV, h]
  simp

lemma field_factor {F : Type} [Field F] {m n r : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (U : Matrix (Fin r) (Fin m) F) (V : Matrix (Fin n) (Fin r) F) (E : Matrix (Fin r) (Fin r) F)
    (hE : E * (U * M * V) = 1) (hr : M.rank = r) : M * V * E * U * M = M := by
  have h1 : r ≤ (M * V).rank := by
    have : (E * U * (M * V)).rank = r := by
      rw [show E * U * (M * V) = 1 by rw [← hE]; simp only [Matrix.mul_assoc]]
      simp
    exact this.symm.le.trans (Matrix.rank_mul_le_right _ _)
  have h2 : LinearMap.range (M * V).mulVecLin = LinearMap.range M.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
    · change M.rank ≤ (M * V).rank
      omega
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have hx : M.mulVecLin x ∈ LinearMap.range (M * V).mulVecLin := h2 ▸ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  have hy' : (M * V).mulVec y = M.mulVec x := hy
  change (M * V * E * U * M).mulVec x = M.mulVec x
  rw [← Matrix.mulVec_mulVec, ← hy', Matrix.mulVec_mulVec]
  congr 1
  calc M * V * E * U * (M * V) = M * V * (E * (U * M * V)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE, Matrix.mul_one]

lemma rank_le {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) :
    (M.map (IsLocalRing.residue R)).rank ≤ (M.map (algebraMap R (FractionRing R))).rank ∧
    ((M.map (algebraMap R (FractionRing R))).rank = (M.map (IsLocalRing.residue R)).rank →
      ∃ N : Matrix (Fin n) (Fin m) R, M * N * M = M) := by
  obtain ⟨U, V, hu⟩ := lift_split M
  obtain ⟨E, hE⟩ := hu.exists_left_inv
  have hE' := congrArg (fun X => X.map (algebraMap R (FractionRing R))) hE
  simp only [Matrix.map_mul] at hE'
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at hE'
  constructor
  · have h := Matrix.rank_mul_le_right
      (E.map (algebraMap R (FractionRing R)) * U.map (algebraMap R (FractionRing R)))
      (M.map (algebraMap R (FractionRing R)) * V.map (algebraMap R (FractionRing R)))
    rw [show E.map (algebraMap R (FractionRing R)) * U.map (algebraMap R (FractionRing R)) *
      (M.map (algebraMap R (FractionRing R)) * V.map (algebraMap R (FractionRing R))) = 1 by
        rw [← hE']; simp only [Matrix.mul_assoc], Matrix.rank_one, Fintype.card_fin] at h
    exact h.trans (Matrix.rank_mul_le_left _ _)
  · intro hr
    refine ⟨V * E * U, ?_⟩
    have := field_factor _ _ _ _ hE' hr
    apply Matrix.map_injective (IsFractionRing.injective R (FractionRing R))
    simp only [Matrix.map_mul]
    simpa only [Matrix.mul_assoc] using this

lemma idem_split {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}
    (p : Matrix (Fin n) (Fin n) R) (hp : p * p = p) :
    ∃ (h : ℕ) (S : Matrix (Fin n) (Fin h) R) (S' : Matrix (Fin h) (Fin n) R),
      S * S' = p ∧ S' * S = 1 := by
  let L := LinearMap.range p.mulVecLin
  have hs : p.mulVecLin.rangeRestrict ∘ₗ L.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, y, rfl⟩
    apply Subtype.ext
    change p.mulVec (p.mulVec y) = p.mulVec y
    rw [Matrix.mulVec_mulVec, hp]
  haveI : Module.Projective R L := Module.Projective.of_split _ _ hs
  haveI : Module.Free R L := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R L).equivFun
  refine ⟨_, LinearMap.toMatrix' (L.subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ p.mulVecLin.rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    simp
  · rw [← LinearMap.toMatrix'_comp]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    have := LinearMap.congr_fun hs (e.symm x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    simp

lemma univ_of_split {R : Type} [CommRing R] {a b c h : ℕ} (A : Matrix (Fin b) (Fin a) R)
    (B : Matrix (Fin c) (Fin b) R) (hBA : B * A = 0)
    (A' : Matrix (Fin a) (Fin b) R) (B' : Matrix (Fin b) (Fin c) R)
    (hA : A * A' * A = A) (hB : B * B' * B = B)
    (S : Matrix (Fin b) (Fin h) R) (S' : Matrix (Fin h) (Fin b) R)
    (h1 : S * S' = (1 - A * A') * (1 - B' * B)) (h2 : S' * S = 1) : IsUniversalBasis A B S := by
  have hBS : B * S = 0 := by
    have t : B * (1 - A * A') = B := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hBA, Matrix.zero_mul, Matrix.mul_one, sub_zero]
    have : B * (S * S') = 0 := by
      rw [h1, ← Matrix.mul_assoc, t, Matrix.mul_sub, ← Matrix.mul_assoc, hB, Matrix.mul_one,
        sub_self]
    calc B * S = B * (S * S') * S := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = 0 := by rw [this, Matrix.zero_mul]
  have hSA : S' * A = 0 := by
    have : S * S' * A = 0 := by
      rw [h1, Matrix.mul_assoc, Matrix.sub_mul 1 (B' * B), Matrix.mul_assoc B', hBA,
        Matrix.mul_zero, sub_zero, Matrix.one_mul, Matrix.sub_mul, hA, Matrix.one_mul, sub_self]
    calc S' * A = S' * S * S' * A := by rw [h2, Matrix.one_mul]
      _ = S' * (S * S' * A) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [this, Matrix.mul_zero]
  have h3 : S * S' + A * A' + (1 - A * A') * B' * B = 1 := by
    rw [h1, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]; abel
  intro T _ f
  have tr : ∀ {i j k : ℕ} (X : Matrix (Fin i) (Fin j) R) (Y : Matrix (Fin j) (Fin k) R),
      X.map f * Y.map f = (X * Y).map f := fun X Y => Matrix.map_mul.symm
  have one : ∀ i : ℕ, (1 : Matrix (Fin i) (Fin i) R).map f = 1 := fun i =>
    Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨by rw [tr, hBS]; ext; simp, fun x hx => ⟨(S'.map f).mulVec x, ⟨(A'.map f).mulVec x, ?_⟩, ?_⟩⟩
  · have h4 := congrArg (fun X => (X.map f).mulVec x) h3
    simp only [Matrix.map_add _ (map_add f), Matrix.map_mul, one, Matrix.add_mulVec,
      Matrix.one_mulVec] at h4
    rw [← Matrix.mulVec_mulVec x _ (B.map f), hx, Matrix.mulVec_zero, add_zero] at h4
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_comm]
    exact h4.symm
  · rintro z ⟨y, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, tr, tr, hSA, h2, one]
    have : (0 : Matrix (Fin h) (Fin a) R).map f = 0 := by ext; simp
    rw [this]; simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_468801 in
theorem OMA.solution : type_of% @OMA.S_mo_468801.main := by
  intro R _ _ _ n₀ n₁ n₂ A B hBA
  have key : ∀ (F : Type) [Field F] (f : R →+* F) (h : ℕ) (S : Matrix (Fin n₁) (Fin h) R),
      IsUniversalBasis A B S → h = cohDim F (A.map f) (B.map f) := fun F _ f h S hS =>
    cohDim_eq _ _ _ (hS F f).1 (hS F f).2
  have hz : ∀ (F : Type) [Field F] (f : R →+* F), B.map f * A.map f = 0 := fun F _ f => by
    rw [← Matrix.map_mul, hBA]; ext; simp
  refine ⟨⟨fun heq => ?_, fun ⟨h, S, hS⟩ => (key _ _ h S hS).symm.trans (key _ _ h S hS)⟩,
    fun h S hS => key _ _ h S hS⟩
  have e1 := cohDim_add _ _ (hz _ (IsLocalRing.residue R))
  have e2 := cohDim_add _ _ (hz _ (algebraMap R (FractionRing R)))
  obtain ⟨a1, a2⟩ := rank_le A
  obtain ⟨b1, b2⟩ := rank_le B
  obtain ⟨A', hA⟩ := a2 (by omega)
  obtain ⟨B', hB⟩ := b2 (by omega)
  have hE : (A * A') * (A * A') = A * A' := by rw [← Matrix.mul_assoc, hA]
  have hF : (B' * B) * (B' * B) = B' * B := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB]
  have hFE : (B' * B) * (A * A') = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, Matrix.zero_mul, Matrix.mul_zero]
  obtain ⟨h, S, S', h1, h2⟩ := idem_split ((1 - A * A') * (1 - B' * B)) (by
    generalize A * A' = E at *
    generalize B' * B = F at *
    have x1 : (1 - F) * (1 - E) = 1 - E - F := by
      rw [sub_mul, mul_sub, mul_sub, hFE]; simp
    calc (1 - E) * (1 - F) * ((1 - E) * (1 - F)) = (1 - E) * ((1 - F) * (1 - E)) * (1 - F) := by
          simp only [mul_assoc]
      _ = (1 - E) * (1 - F) := by
          rw [x1]
          have x2 : (1 - E) * (1 - E - F) = (1 - E) * (1 - F) := by
            simp only [mul_sub, sub_mul, mul_one, one_mul, hE]; abel
          have x3 : (1 - F) * (1 - F) = 1 - F := by
            simp only [mul_sub, sub_mul, mul_one, one_mul, hF]; abel
          rw [x2, mul_assoc, x3])
  exact ⟨h, S, univ_of_split A B hBA A' B' hA hB S S' h1 h2⟩
