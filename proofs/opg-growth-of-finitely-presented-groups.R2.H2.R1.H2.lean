import OMAReductions.R_opg_growth_of_finitely_presented_groups_R2_H2_R1

/-!
# Proof of `opg-growth-of-finitely-presented-groups.R2.H2.R1.H2`

By induction on `k` there is a family `c : ι → G` of `|S| ^ (k + 1)` elements of
`γ_k` such that, for every normal `N`, if all `c j` are central modulo `N`
then so is all of `γ_k`.  Since `[c j, -]` is a homomorphism from `G` to the center of
`G ⧸ γ_{k+2}`, it factors through the abelianization, and the product of these
homomorphisms covers `γ_{k+1}` modulo `γ_{k+2}`.
-/

open Subgroup QuotientGroup commutatorElement IsMulCommutative in
theorem OMA.solution : OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R1.H2 :=
  by
  classical
  intro G _ _ S b hSb hS i hi
  -- commuting with the generators modulo `N` means being central modulo `N`
  have mem (N : Subgroup G) [N.Normal] (x : G) (h : ∀ s ∈ S, ⁅x, s⁆ ∈ N) :
      x ∈ N.upperCentralSeriesStep := fun y => (eq_one_iff _).1 <| mul_inv_eq_one.2 <|
    DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hS
      (f := (MulAut.conj (x : G ⧸ N)).toMonoidHom.comp (mk' N)) (g := mk' N)
      fun s hs => mul_inv_eq_one.1 <| (eq_one_iff _).2 (h s hs)) y
  have key : ∀ k, ∃ (ι : Type) (_ : Finite ι) (c : ι → G), Nat.card ι = S.ncard ^ (k+1) ∧
      (∀ j, c j ∈ Subgroup.lowerCentralSeries ⊤ k) ∧
      ∀ (N : Subgroup G) [N.Normal], (∀ j, c j ∈ N.upperCentralSeriesStep) →
        Subgroup.lowerCentralSeries ⊤ k ≤ N.upperCentralSeriesStep := by
    intro k
    induction k with
    | zero =>
      exact ⟨S, inferInstance, (↑), by simp, fun _ => mem_top _,
        fun N _ h => hS.ge.trans ((closure_le _).2 fun x hx => h ⟨x, hx⟩)⟩
    | succ k ih =>
      obtain ⟨ι, _, c, hι, hc, h⟩ := ih
      refine ⟨ι × S, inferInstance, fun p => ⁅c p.1, p.2⁆,
        by simp [hι, pow_succ],
        fun p => commutator_mem_commutator (hc _) (mem_top _), fun N _ hN => ?_⟩
      have : N.upperCentralSeriesStep.Normal :=
        N.upperCentralSeriesStep_eq_comap_center ▸ inferInstance
      exact commutator_le.2 fun x hx y _ =>
        h _ (fun u => mem _ _ fun s hs => hN (u, ⟨s, hs⟩)) hx y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hi
  obtain ⟨ι, _, c, hι, hc, h⟩ := key k
  have cen (j : ι) (g : G) :
      ((⁅c j, g⁆ : G) : G ⧸ Subgroup.lowerCentralSeries (G := G) ⊤ (k+2)) ∈ center _ := by
    show ⁅c j, g⁆ ∈ comap (mk' _) (center _)
    rw [← Subgroup.upperCentralSeriesStep_eq_comap_center]
    exact fun y =>
      commutator_mem_commutator (commutator_mem_commutator (hc j) (mem_top g)) (mem_top y)
  let β (j : ι) := Abelianization.lift <| MonoidHom.mk'
    (fun g => (⟨_, cen j g⟩ : center _)) fun x y => Subtype.ext <| by
      simp only [commutatorElement_mul_right_eq_mul_conj, Subgroup.coe_mul, mk_mul, mk_inv,
        mul_assoc]
      rw [← mem_center_iff.1 (cen j y), mul_inv_cancel_left]
  have := Fintype.ofFinite ι
  let Φ := MonoidHom.noncommPiCoprod β fun _ _ _ _ _ => .all _ _
  let e := (Finite.equivFin ι).toEmbedding.trans
    (Fin.castLEEmb (hι ▸ Nat.pow_le_pow_left hSb _))
  refine ⟨fun a => (Φ (a ∘ e)).1.out, fun x hx => ?_⟩
  have : ((center _).subtype.comp Φ).range.Normal := ⟨fun _ ⟨a, h⟩ g =>
    h ▸ ⟨a, (Commute.mul_inv_cancel (mem_center_iff.1 (Φ a).2 g)).symm⟩⟩
  have : Subgroup.lowerCentralSeries ⊤ (k+1) ≤ ((center _).subtype.comp Φ).range.comap (mk' _) :=
    commutator_le.2 fun y hy g _ => h _ (fun j => mem _ _ fun s _ =>
      by exact ⟨Pi.mulSingle j (Abelianization.of s),
        congrArg Subtype.val (MonoidHom.noncommPiCoprod_mulSingle _ _ _)⟩) hy g
  obtain ⟨a, ha⟩ := this hx
  refine ⟨Function.extend e a 1, QuotientGroup.eq.1 ((out_eq' _).trans ?_)⟩
  rwa [Function.extend_comp e.injective]
