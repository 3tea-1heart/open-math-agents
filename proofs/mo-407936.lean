import OMAStatements.S_mo_407936
import Mathlib

namespace OMA.P407936

open Polynomial OMA.S_mo_407936

lemma two_zero (A : Type) [CommRing A] [Algebra (ZMod 2) A] : (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) A), show (2 : ZMod 2) = 0 from rfl, map_zero]

variable {A : Type} [CommRing A]

lemma delta (g : A[X]) (m : ℕ) (hg : g.natDegree ≤ m + 1) :
    (g.comp (X + 1) - g).natDegree ≤ m ∧
      (g.comp (X + 1) - g).coeff m = ((m : A) + 1) * g.coeff (m + 1) := by
  have h : ∀ j, m ≤ j → (g.comp (X + 1) - g).coeff j = ((j : A) + 1) * g.coeff (j + 1) := fun j hj => by
    rw [coeff_sub, ← C_1, ← taylor_apply, taylor_coeff,
      eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le g j).trans_lt (by omega))]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm 1 j]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, h m le_rfl⟩
  rw [h j hj.le, coeff_eq_zero_of_natDegree_lt (show g.natDegree < j + 1 by omega), mul_zero]

lemma rep {p : A[X]} (hp : p.Monic) [Nontrivial A] {m : ℕ} (hd : p.natDegree = m + 1) (y : AdjoinRoot p) :
    (AdjoinRoot.modByMonicHom hp y).natDegree ≤ m := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  have := natDegree_modByMonic_lt g hp (by rintro rfl; simp at hd)
  rw [AdjoinRoot.modByMonicHom_mk]; omega

variable [Algebra (ZMod 2) A] {𝒜 : ℕ → Submodule (ZMod 2) A} [GradedAlgebra 𝒜] {n : ℕ}

/-- the residue computation behind the Riemann-Roch formula -/
lemma key [Nontrivial A] (p : A[X]) (m : ℕ) (hp : p.Monic) (hd : p.natDegree = m + 1)
    (hu : IsCoprime p (p.comp (X + 1))) (f r : A[X]) (hf : f.natDegree ≤ m) (hr : r.natDegree ≤ m)
    (h : p ∣ f.comp (X + X ^ 2) - p.comp (X + 1) * r) : r.coeff m = f.coeff m := by
  have h2 : (2 : A[X]) = 0 := two_zero A[X]
  have hX : (X + 1 : A[X]).comp (X + 1) = X := by
    simp only [add_comp, X_comp, one_comp]; linear_combination h2
  have hX2 : (X + X ^ 2 : A[X]).comp (X + 1) = X + X ^ 2 := by
    simp only [add_comp, X_comp, pow_comp]; linear_combination (X + 1) * h2
  have d1 : p ∣ r.comp (X + 1) * p - (f.comp (X + X ^ 2) - p.comp (X + 1) * r) :=
    dvd_sub (dvd_mul_left _ _) h
  have d2 : p.comp (X + 1) ∣ r.comp (X + 1) * p - (f.comp (X + X ^ 2) - p.comp (X + 1) * r) := by
    have := _root_.map_dvd (compRingHom (X + 1)) d1
    simp only [coe_compRingHom_apply, sub_comp, mul_comp, comp_assoc, hX, hX2, comp_X] at this
    convert this using 1; ring
  have ht : ∀ g : A[X], (g.comp (X + 1)).natDegree = g.natDegree := fun g => by
    rw [← C_1, ← taylor_apply, natDegree_taylor]
  have hp1 : (p.comp (X + 1)).Monic := by simpa using hp.comp_X_add_C (1 : A)
  have hD : r.comp (X + 1) * p - (f.comp (X + X ^ 2) - p.comp (X + 1) * r) = 0 := by
    by_contra hne
    refine (hp.mul hp1).not_dvd_of_natDegree_lt hne ?_ (hu.mul_dvd d1 d2)
    rw [hp.natDegree_mul hp1, ht, hd]
    exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le ((ht r).trans_le hr) hd.le)
      (natDegree_sub_le_of_le (natDegree_comp_le.trans (Nat.mul_le_mul hf
        (show (X + X ^ 2 : A[X]).natDegree ≤ 2 by compute_degree)))
        (natDegree_mul_le_of_le ((ht p).trans_le hd.le) hr))).trans_lt (by omega)
  have hc : (f.comp (X + X ^ 2)).coeff (m + m) = f.coeff m := by
    have hq : (X + X ^ 2 : A[X]).natDegree = 2 := by compute_degree!
    rcases hf.lt_or_eq with hf | rfl
    · rw [coeff_eq_zero_of_natDegree_lt hf,
        coeff_eq_zero_of_natDegree_lt (natDegree_comp_le.trans_lt (by rw [hq]; omega))]
    · have := coeff_comp_degree_mul_degree (p := f) (q := X + X ^ 2) (by omega)
      rw [hq, mul_two] at this
      rw [this, leadingCoeff, leadingCoeff, hq]; simp [coeff_X]
  have e : f.comp (X + X ^ 2) =
      (r * p).comp (X + 1) - r * p - (r.comp (X + 1) - r) * (p.comp (X + 1) - p) := by
    rw [mul_comp]; linear_combination r * p * h2 - hD
  rw [← hc, e, coeff_sub, (delta (r * p) (m + m) ((natDegree_mul_le_of_le hr hd.le).trans le_rfl)).2,
    coeff_mul_add_eq_of_natDegree_le (delta r m (by omega)).1 (delta p m hd.le).1,
    (delta r m (by omega)).2, coeff_eq_zero_of_natDegree_lt (show r.natDegree < m + 1 by omega),
    mul_zero, zero_mul, sub_zero, add_assoc, coeff_mul_add_eq_of_natDegree_le hr hd.le,
    show p.coeff (m + 1) = 1 from hd ▸ hp.coeff_natDegree]
  push_cast; linear_combination -(m : A) * r.coeff m * two_zero A

lemma sq_injective (B : ManifoldCohomology A 𝒜 n) : Function.Injective B.Sq := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let F : ℕ → Submodule (ZMod 2) A := fun m => ⨆ j : ℕ, ⨆ _ : m ≤ j, 𝒜 j
  have hF : ∀ m, F m ≤ (F (m + 1)).comap (B.Sq.toAddMonoidHom.toZModLinearMap 2 - .id) := fun m =>
    iSup₂_le fun j hj y hy =>
      biSup_mono (f := 𝒜) (fun k (hk : j < k) => show m + 1 ≤ k by omega) (B.Sq_leading j y hy)
  have hx' : ∀ m, x ∈ F m := fun m => by
    induction m with
    | zero => simp [F, (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top]
    | succ m ih => simpa [hx] using hF m ih
  exact (iSup₂_le fun j hj => (B.above j hj).le : F (n + 1) ≤ ⊥) (hx' (n + 1))

lemma wu_exists [Module.Finite (ZMod 2) A] (B : ManifoldCohomology A 𝒜 n) :
    ∃ v, IsWuClass B.Sq B.μ v := by
  let T := (LinearMap.mul (ZMod 2) A).compr₂ B.μ
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun a ha =>
    B.duality a (LinearMap.congr_fun ha)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hT (B.μ ∘ₗ B.Sq.toAddMonoidHom.toZModLinearMap 2)
  exact ⟨v, fun x => (LinearMap.congr_fun hv x).symm⟩

lemma fiber_unit (B : ManifoldCohomology A 𝒜 n) {k : ℕ} {p : A[X]}
    (hp : IsSWPolynomial 𝒜 B.Sq k p) : IsUnit (fiberClass p) := by
  have hq : IsNilpotent (p - X ^ k) := Polynomial.isNilpotent_iff.mpr fun i => by
    rw [coeff_sub, coeff_X_pow]
    split_ifs with h
    · rw [h, ← hp.natDegree, hp.monic.coeff_natDegree, sub_self]; exact .zero
    rw [sub_zero]
    rcases Ne.lt_or_gt h with h | h
    · have := Nat.sub_sub_self h.le ▸ hp.degree_coeff _ (Nat.sub_le k i)
      exact ⟨n + 1, by
        simpa [B.above ((n + 1) * (k - i)) (by nlinarith [Nat.sub_pos_of_lt h])]
          using SetLike.pow_mem_graded (n + 1) this⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hp.natDegree.trans_lt h)]; exact .zero
  have h1 : IsNilpotent (AdjoinRoot.root p) :=
    .of_pow (m := k) (by simpa using (hq.map (AdjoinRoot.mk p)).neg)
  rw [show fiberClass p = (AdjoinRoot.root p + 1) ^ k + AdjoinRoot.mk p ((p - X ^ k).comp (X + 1)) by
    simp [fiberClass]]
  exact ((hq.map (compRingHom (X + 1))).map (AdjoinRoot.mk p)).isUnit_add_left_of_commute
    (h1.isUnit_add_one.pow k) (Commute.all _ _)

end OMA.P407936

open Polynomial OMA.S_mo_407936 OMA.P407936 in
theorem OMA.solution : type_of% @OMA.S_mo_407936.main := by
  refine ⟨?_, fun A _ _ _ 𝒜 _ Sq k x hx => ⟨monic_prod_of_monic _ _ fun i _ => monic_X_add_C _,
    by simp [natDegree_prod_of_monic, monic_X_add_C], fun i hi => ?_, ?_⟩⟩
  rotate_left
  · rw [Finset.prod_X_add_C_coeff _ _ (by simp)]
    refine sum_mem fun t ht => ?_
    have := SetLike.prod_mem_graded 𝒜 (fun _ => 1) x (F := t) fun j _ => (hx j).1
    simp [(Finset.mem_powersetCard.mp ht).2, Nat.sub_sub_self hi] at this
    exact this
  · rw [Polynomial.map_prod, prod_comp, prod_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.map_add, map_X, map_C, (hx i).2, add_comp, X_comp, C_comp, C_add, C_pow, pow_comp]
    linear_combination (- X * C (x i)) * two_zero A[X]
  intro A _ _ _ 𝒜 _ n B k p hk hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd := hp.natDegree
  have hm := hp.monic
  have : Nontrivial A := nontrivial_iff.mp ⟨p, 0, by rintro rfl; simp at hd⟩
  have hW := fiber_unit B hp
  have hev : ∀ g : A[X], eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p + AdjoinRoot.root p ^ 2) g =
      AdjoinRoot.mk p (g.comp (X + X ^ 2)) := fun g => by
    rw [← AdjoinRoot.aeval_eq, aeval_comp, aeval_def]
    simp [AdjoinRoot.algebraMap_eq]
  have hlift : eval₂ ((AdjoinRoot.of p).comp B.Sq) (AdjoinRoot.root p + AdjoinRoot.root p ^ 2) p = 0 := by
    rw [← eval₂_map, hev, hp.wu, map_mul, AdjoinRoot.mk_self, zero_mul]
  let S : AdjoinRoot p →+* AdjoinRoot p := AdjoinRoot.lift _ _ hlift
  have hS : ∀ g : A[X], S (AdjoinRoot.mk p g) = AdjoinRoot.mk p ((g.map B.Sq).comp (X + X ^ 2)) :=
    fun g => by
    rw [← hev, eval₂_map]
    exact AdjoinRoot.lift_mk hlift g
  let I : AdjoinRoot p →ₗ[A] A := (lcoeff A m).comp (AdjoinRoot.modByMonicHom hm)
  have hcop : IsCoprime p (p.comp (X + 1)) := by
    obtain ⟨u, hu⟩ := hW.exists_left_inv
    obtain ⟨U, rfl⟩ := AdjoinRoot.mk_surjective u
    rw [fiberClass, ← map_mul, ← map_one (AdjoinRoot.mk p), AdjoinRoot.mk_eq_mk] at hu
    obtain ⟨q, hq⟩ := hu
    exact ⟨-q, U, by linear_combination hq⟩
  -- the Riemann-Roch formula
  have RR : ∀ y z, S y = fiberClass p * z → B.Sq (I y) = I z := fun y z h => by
    rw [← AdjoinRoot.mk_leftInverse hm y, ← AdjoinRoot.mk_leftInverse hm z, hS, fiberClass, ← map_mul,
      AdjoinRoot.mk_eq_mk] at h
    exact (coeff_map _ _).symm.trans
      (key p m hm hd hcop _ _ (natDegree_map_le.trans (rep hm hd y)) (rep hm hd z) h).symm
  have dualI : ∀ y, (∀ z, I (y * z) = 0) → y = 0 := fun y h => by
    obtain ⟨g, hg, rfl⟩ : ∃ g : A[X], g.natDegree ≤ m ∧ AdjoinRoot.mk p g = y :=
      ⟨_, rep hm hd y, AdjoinRoot.mk_leftInverse hm y⟩
    suffices g = 0 by rw [this, map_zero]
    have h1 : (g * X ^ (m - g.natDegree) %ₘ p).coeff m = 0 := h (AdjoinRoot.mk p (X ^ (m - g.natDegree)))
    rw [(modByMonic_eq_self_iff hm).mpr, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self hg] at h1
    · exact leadingCoeff_eq_zero.mp h1
    · exact degree_lt_degree ((natDegree_mul_le_of_le le_rfl (natDegree_X_pow_le _)).trans_lt (by omega))
  have dual : ∀ y, (∀ z, B.μ (I (y * z)) = 0) → y = 0 := fun y hy =>
    dualI y fun z => B.duality _ fun b => by simpa [mul_comm] using hy (b • z)
  have injS : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun y hy =>
    dualI y fun z => sq_injective B (by rw [RR (y * z) 0 (by simp [hy]), map_zero, map_zero])
  have : Finite A := Module.finite_of_finite (ZMod 2)
  have := hm.finite_adjoinRoot
  have : Finite (AdjoinRoot p) := Module.finite_of_finite A
  obtain ⟨vB, hvB⟩ := wu_exists B
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective injS (fiberClass p)
  have hv : IsWuClass S (fun y => B.μ (I y)) (AdjoinRoot.of p vB * u) := fun y => by
    dsimp only
    rw [mul_assoc, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_eq_mul, ← hvB,
      RR (u * y) (S y) (by rw [map_mul, hu])]
  refine ⟨S, I, fun a => AdjoinRoot.lift_of hlift, AdjoinRoot.lift_root hlift, fun j hj => ?_, RR, hW,
    dual, vB, AdjoinRoot.of p vB * u, fun v' => ⟨fun h => sub_eq_zero.mp (B.duality _ fun b => by
      rw [sub_mul, map_sub, sub_eq_zero]; exact (h b).symm.trans (hvB b)), fun e => e ▸ hvB⟩,
    fun v' => ⟨fun h => sub_eq_zero.mp (dual _ fun b => by
      rw [sub_mul, map_sub, map_sub, sub_eq_zero]; exact (h b).symm.trans (hv b)), fun e => e ▸ hv⟩,
    ⟨u, hu, fun u' hu' => injS (hu'.trans hu.symm)⟩, fun u' hu' => by rw [injS (hu'.trans hu.symm)], ?_⟩
  · rw [← AdjoinRoot.mk_X, ← map_pow]
    change (X ^ j %ₘ p).coeff m = _
    rw [(modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by simpa [hd] using hj)), coeff_X_pow]
    simp [eq_comm]
  · rw [map_mul, hu]
    exact congrArg (· * _) (AdjoinRoot.lift_of hlift)
