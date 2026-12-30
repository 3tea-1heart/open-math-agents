import OMAReductions.R_mo_195557_R1
import Mathlib

/-!
# Foster upper bound per vertex on finite-by-Z Cayley graphs

This file proves `OMA.R_mo_195557_R1.H2`: for every finite-by-`ℤ` group `G` and symmetric
generating set `S`, `∑ s ∈ S, freeR S 1 s ≤ 2`.

## Proof strategy

1. `freeR` is nonnegative, and left translation preserves unit flows and energy, so
   `freeR S (g * x) (g * y) = freeR S x y`.
2. Finite Foster bound by projection: for a finite vertex set `V` let `d` send a potential to its
   differences along the edges inside `V`, and let `P` be the orthogonal projection onto the range
   of `d`. For an edge `(u, v)` the vector `P (δ_(u,v) - δ_(v,u))`, read as a current, is a unit
   flow from `u` to `v`, so `freeR S u v ≤ ‖P δ_(u,v)‖² + ‖P δ_(v,u)‖²`. Summed over all pairs this
   is at most twice the rank of `P`, hence at most `2 * V.card`.
3. Strip exhaustion: `π : G →* Multiplicative ℤ` is surjective with finite kernel. Take `V` to be the
   fibers of heights `[0, n + 2D]` and `I` those of heights `[D, n + D]`, where `D` bounds the heights
   of the generators. Every edge at a vertex of `I` stays in `V`, giving
   `(n + 1) * ∑ s ∈ S, freeR S 1 s ≤ 2 * (n + 2D + 1)` for all `n`.
-/

namespace OMA.Proof_mo_195557_R1_H2

open OMA.S_mo_195557 OMA.R_mo_195557_R1

private lemma freeR_nonneg {G : Type} [Group G] (S : Finset G) (u v : G) : 0 ≤ freeR S u v :=
  Real.sInf_nonneg (by rintro _ ⟨f, -, -, rfl⟩; unfold energy Finsupp.sum; positivity)

private lemma freeR_mul_left {G : Type} [Group G] (S : Finset G) (g x y : G) :
    freeR S (g * x) (g * y) = freeR S x y := by
  classical
  have hshift : ∀ h a b : G,
      energies S a b (fun _ => True) ⊆ energies S (h * a) (h * b) (fun _ => True) := by
    rintro h a b _ ⟨f, ⟨hanti, hsupp, hnet⟩, -, rfl⟩
    let e := (Equiv.mulLeft h).prodCongr (Equiv.mulLeft h)
    refine ⟨f.equivMapDomain e, ⟨fun _ _ => hanti _ _, fun p hp => ?_, fun w => ?_⟩, trivial, ?_⟩
    · simpa [e, mul_assoc] using hsupp (e.symm p) (by simpa using hp)
    · have : net (f.equivMapDomain e) w = net f (h⁻¹ * w) := by
        simp [net, Finsupp.sum_equivMapDomain, e, ← eq_inv_mul_iff_mul_eq]
      simp [this, hnet, inv_mul_eq_iff_eq_mul]
    · simp [energy, Finsupp.sum_equivMapDomain]
  exact congrArg sInf (Set.Subset.antisymm (by simpa using hshift g⁻¹ (g * x) (g * y)) (hshift g x y))

open Classical in
private lemma foster_finite_bound {G : Type} [Group G] (S : Finset G) (hm : marking S)
    (V : Finset G) :
    (∑ u ∈ V, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0) ≤ 2 * (V.card : ℝ) := by
  have hsymm : ∀ a b : G, a⁻¹ * b ∈ S → b⁻¹ * a ∈ S := fun a b h => by simpa using hm.2.1 _ h
  let d : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (V × V) :=
    { toFun := fun φ => WithLp.toLp 2 fun e => if e.1.1⁻¹ * e.2.1 ∈ S then φ e.1 - φ e.2 else 0
      map_add' := fun _ _ => by ext; simp; split_ifs <;> ring
      map_smul' := fun _ _ => by ext; simp; split_ifs <;> ring }
  have hd : ∀ φ e, d φ e = if e.1.1⁻¹ * e.2.1 ∈ S then φ e.1 - φ e.2 else 0 := fun _ _ => rfl
  let R := LinearMap.range d
  let P (e : V × V) : ℝ := ‖R.starProjection (EuclideanSpace.single e 1)‖ ^ 2
  have htr : ∑ e, P e ≤ (V.card : ℝ) := by
    let r := stdOrthonormalBasis ℝ R
    have hP : ∀ e, P e = ∑ i, ((r i : EuclideanSpace ℝ (V × V)) e) ^ 2 := fun e => by
      change ‖R.orthogonalProjectionOnto (EuclideanSpace.single e 1)‖ ^ 2 = _
      rw [← r.sum_sq_inner_right]
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, EuclideanSpace.inner_single_right,
        one_mul, conj_trivial]
    have h1 : ∀ i, ∑ e, ((r i : EuclideanSpace ℝ (V × V)) e) ^ 2 = 1 := fun i => by
      rw [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe, r.orthonormal.1, one_pow]
    simp only [hP]
    rw [Finset.sum_comm]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, Nat.cast_le]
    exact (LinearMap.finrank_range_le d).trans_eq (by simp)
  have key : ∀ u v : V, u.1⁻¹ * v.1 ∈ S → freeR S u v ≤ P (u, v) + P (v, u) := by
    intro u v huv
    let g : EuclideanSpace ℝ (V × V) := .single (u, v) 1 - .single (v, u) 1
    obtain ⟨φ, hφ⟩ : R.starProjection g ∈ R := R.starProjection_apply_mem g
    have anti : ∀ a b : V, d φ (a, b) = -d φ (b, a) := fun a b => by
      simp only [hd, show a.1⁻¹ * b.1 ∈ S ↔ b.1⁻¹ * a.1 ∈ S from ⟨hsymm _ _, hsymm _ _⟩]
      split_ifs <;> ring
    have flux : ∀ w : V, ∑ b, d φ (w, b) = (if u = w then 1 else 0) - if v = w then 1 else 0 := by
      intro w
      let ψ : V → ℝ := Pi.single w 1
      have h1 := R.starProjection_inner_eq_zero g (d ψ) (LinearMap.mem_range_self _ _)
      rw [← hφ, inner_sub_left, sub_eq_zero] at h1
      have h2 : inner ℝ g (d ψ) = 2 * ((if u = w then 1 else 0) - if v = w then (1 : ℝ) else 0) := by
        simp [g, ψ, inner_sub_left, EuclideanSpace.inner_single_left, hd, huv, hsymm _ _ huv,
          Pi.single_apply]
        ring
      have h3 : inner ℝ (d φ) (d ψ) = 2 * ∑ b, d φ (w, b) := by
        have : ∀ a b, inner ℝ (d φ (a, b)) (d ψ (a, b)) = d φ (a, b) * ψ a + d φ (b, a) * ψ b := by
          intro a b
          rw [anti b a]
          simp only [hd]
          split_ifs <;> simp <;> ring
        simp only [PiLp.inner_apply, Fintype.sum_prod_type, this, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun a b => d φ (b, a) * ψ b), ← two_mul]
        simp [ψ, Pi.single_apply]
      linarith
    let x (a b : G) : ℝ := if h : a ∈ V ∧ b ∈ V then d φ (⟨a, h.1⟩, ⟨b, h.2⟩) else 0
    let f : Current G := Finsupp.onFinset (V ×ˢ V) (fun p => x p.1 p.2) fun p hp =>
      Finset.mem_product.mpr (by by_contra h; exact hp (dif_neg h))
    have hf : unitFlow S u v f := by
      refine ⟨fun a b => ?_, fun p hp => ?_, fun w => ?_⟩
      · change x a b = -x b a
        by_cases h : a ∈ V ∧ b ∈ V
        · simp only [x, dif_pos h, dif_pos h.symm]; exact anti _ _
        · simp [x, h, mt And.symm h]
      · by_contra h
        exact Finsupp.mem_support_iff.mp hp (by simp [f, x, hd, h])
      · simp only [net, f]
        rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_product]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
        by_cases hw : w ∈ V
        · rw [if_pos hw, ← Finset.sum_coe_sort V]
          simpa [x, hw, eq_comm, Subtype.ext_iff] using flux ⟨w, hw⟩
        · rw [if_neg hw, if_neg (ne_of_mem_of_not_mem u.2 hw).symm,
            if_neg (ne_of_mem_of_not_mem v.2 hw).symm, sub_zero]
    have hen : energy f = ‖R.starProjection g‖ ^ 2 / 2 := by
      rw [← hφ, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      simp only [energy, f]
      rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_product]
      simp [← Finset.sum_coe_sort V, x]
    refine (csInf_le (bounded S _ _ _) ⟨f, hf, trivial, hen⟩).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (R.starProjection (.single (u, v) 1))
      (R.starProjection (.single (v, u) 1))) 2
    rw [← map_sub] at this
    change _ ≤ ‖R.starProjection (.single (u, v) 1)‖ ^ 2 + ‖R.starProjection (.single (v, u) 1)‖ ^ 2
    linarith [add_sq_le (a := ‖R.starProjection (.single (u, v) 1)‖)
      (b := ‖R.starProjection (.single (v, u) 1)‖)]
  simp only [← Finset.sum_coe_sort V]
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    show _ ≤ P (u, v) + P (v, u) by
      split_ifs with h
      exacts [key u v h, add_nonneg (sq_nonneg _) (sq_nonneg _)]).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => P (v, u))]
  rw [Fintype.sum_prod_type] at htr
  linarith

private lemma main_H2 : OMA.R_mo_195557_R1.H2 := by
  classical
  intro G _ S hm ⟨π, hπ_surj, hker_fin⟩
  let h : G → ℤ := fun g => Multiplicative.toAdd (π g)
  have hh_mul : ∀ a b : G, h (a * b) = h a + h b := fun a b => by
    simp only [h, map_mul, toAdd_mul]
  obtain ⟨t, ht⟩ := hπ_surj (Multiplicative.ofAdd (1 : ℤ))
  let K : Finset G := hker_fin.toFinset
  let fiber : ℤ → Finset G := fun m => K.map (Equiv.mulRight (t ^ m)).toEmbedding
  have hfiber : ∀ m g, g ∈ fiber m ↔ h g = m := fun m g => by
    rw [Finset.mem_map_equiv]
    simp [K, ht, mul_inv_eq_one, ← ofAdd_zsmul]
    rfl
  have hU : ∀ a b, ((Finset.Icc a b).biUnion fiber).card = (b + 1 - a).toNat * K.card := fun a b => by
    rw [Finset.card_biUnion fun m _ n _ hmn => Finset.disjoint_left.mpr fun g h1 h2 =>
      hmn (((hfiber _ _).1 h1).symm.trans ((hfiber _ _).1 h2))]
    simp [fiber]
  let D : ℕ := S.sup fun s => (h s).natAbs
  have strip : ∀ n : ℕ, ((n : ℝ) + 1) * (∑ s ∈ S, freeR S 1 s) ≤ 2 * ((n : ℝ) + 2 * D + 1) := by
    intro n
    let V := (Finset.Icc (0 : ℤ) (n + 2 * D)).biUnion fiber
    let I := (Finset.Icc (D : ℤ) (n + D)).biUnion fiber
    have hIV : I ⊆ V := Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.Icc_subset_Icc (by omega) (by omega))
    have hpos : ∀ u v, 0 ≤ if u⁻¹ * v ∈ S then freeR S u v else 0 := fun u v => by
      split_ifs
      exacts [freeR_nonneg _ _ _, le_rfl]
    have hI : ∀ u ∈ I, ∑ s ∈ S, freeR S 1 s ≤ ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0 := by
      intro u hu
      have hstep : S.image (u * ·) ⊆ V := Finset.image_subset_iff.mpr fun s hs => by
        have : (h s).natAbs ≤ D := Finset.le_sup (f := fun s => (h s).natAbs) hs
        simp [I, V, hfiber, hh_mul] at hu ⊢
        omega
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hstep fun v _ _ => hpos u v)
      rw [Finset.sum_image (mul_right_injective u).injOn]
      exact Finset.sum_congr rfl fun s hs => by simp [hs, ← freeR_mul_left S u 1 s]
    have key := (Finset.card_nsmul_le_sum I _ _ hI).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hIV fun u _ _ => Finset.sum_nonneg fun v _ => hpos u v).trans
        (foster_finite_bound S hm V))
    rw [nsmul_eq_mul, hU, hU, show ((n : ℤ) + D + 1 - D).toNat = n + 1 by omega,
      show ((n : ℤ) + 2 * D + 1 - 0).toNat = n + 2 * D + 1 by omega] at key
    push_cast at key
    exact le_of_mul_le_mul_right (by linarith)
      (show (0 : ℝ) < K.card by exact_mod_cast Finset.card_pos.mpr ⟨1, by simp [K]⟩)
  by_contra! hgt
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (D : ℝ) / (∑ s ∈ S, freeR S 1 s - 2))
  rw [div_lt_iff₀ (sub_pos.2 hgt)] at hn
  linarith [strip n]

end OMA.Proof_mo_195557_R1_H2

theorem OMA.solution : OMA.R_mo_195557_R1.H2 :=
  OMA.Proof_mo_195557_R1_H2.main_H2
