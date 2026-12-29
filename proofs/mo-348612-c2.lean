import OMAStatements.S_mo_348612_c2
import Mathlib

namespace OMA.P_mo_348612_c2
open Module OMA.S_mo_348612_c2

theorem finrank_inj {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (W : Submodule ℂ V) (f : V →ₗ[ℂ] V') (hf : Function.Injective f) :
    Module.finrank ℂ W = Module.finrank ℂ (W.map f) :=
  LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf W)

theorem common_eigen (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (_ : finrank ℂ V = n) (_ : Nontrivial V) (S : Set (End ℂ V))
    (_ : ∀ f ∈ S, ∀ g ∈ S, f * g = g * f), ∃ v : V, v ≠ 0 ∧ ∀ f ∈ S, ∃ c : ℂ, f v = c • v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn _ S hS
  by_cases hall : ∀ f ∈ S, ∃ c : ℂ, ∀ v, f v = c • v
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, fun f hf => (hall f hf).imp fun c hc => hc v⟩
  · push Not at hall
    obtain ⟨f, hf, hfs⟩ := hall
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    let E := End.eigenspace f μ
    have hE : ∀ g ∈ S, ∀ x ∈ E, g x ∈ E := by
      intro g hg x hx
      rw [End.mem_eigenspace_iff] at hx ⊢
      have := LinearMap.congr_fun (hS f hf g hg) x
      simp only [Module.End.mul_apply] at this
      rw [this, hx, map_smul]
    have hlt : finrank ℂ E < n := by
      rw [← hn]
      apply Submodule.finrank_lt
      intro h
      obtain ⟨v, hv⟩ := hfs μ
      exact hv (End.mem_eigenspace_iff.1 (by change v ∈ E; rw [h]; trivial))
    have hnt : Nontrivial E := (Submodule.nontrivial_iff_ne_bot).2 hμ
    obtain ⟨v, hv, h⟩ := ih _ hlt E rfl hnt {g | ∃ f ∈ S, ∀ x : E, (g x : V) = f x} (by
      rintro g ⟨g', hg', hg⟩ k ⟨k', hk', hk⟩
      ext x
      simp only [Module.End.mul_apply, hg, hk]
      exact LinearMap.congr_fun (hS g' hg' k' hk') x)
    refine ⟨v, fun h0 => hv (Subtype.ext h0), fun g hg => ?_⟩
    obtain ⟨c, hc⟩ := h (g.restrict (hE g hg)) ⟨g, hg, fun x => rfl⟩
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩

/-- Schur: a commuting space of endomorphisms has dimension at most `n² / 4 + 1`. -/
theorem schur_bound (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (_ : finrank ℂ V = n) (W : Submodule ℂ (End ℂ V))
    (_ : ∀ f ∈ W, ∀ g ∈ W, f * g = g * f), finrank ℂ W ≤ n ^ 2 / 4 + 1 := by
  induction n with
  | zero =>
    intro V _ _ _ hn W _
    have := Submodule.finrank_le W
    rw [Module.finrank_linearMap, hn] at this
    omega
  | succ n ih =>
  intro V _ _ _ hn W hW
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have := Submodule.finrank_le W
    rw [Module.finrank_linearMap, hn] at this
    omega
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv, hvW⟩ := common_eigen _ V rfl hnt W hW
  obtain ⟨φ, hφ, hφW⟩ := common_eigen _ (Dual ℂ V) rfl inferInstance
    {g | ∃ f ∈ W, g = LinearMap.dualMap f} (by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
      ext α x
      have := LinearMap.congr_fun (hW f hf g hg) x
      simp only [Module.End.mul_apply] at this
      simp [this])
  have hφW : ∀ f ∈ W, ∃ c : ℂ, ∀ x, φ (f x) = c * φ x := by
    intro f hf
    obtain ⟨c, hc⟩ := hφW _ ⟨f, hf, rfl⟩
    exact ⟨c, fun x => by simpa using LinearMap.congr_fun hc x⟩
  -- the two families of rank one maps
  let K : Submodule ℂ (Dual ℂ V) := W.comap ((LinearMap.smulRightₗ (R := ℂ) (M := V) (M₂ := V)).flip v)
  let L : Submodule ℂ V := W.comap (LinearMap.smulRightₗ (R := ℂ) (M := V) (M₂ := V) φ)
  have hK : ∀ α, α ∈ K ↔ LinearMap.smulRight α v ∈ W := fun α => Iff.rfl
  have hL : ∀ w, w ∈ L ↔ LinearMap.smulRight φ w ∈ W := fun α => Iff.rfl
  -- quotient by v
  let S : Submodule ℂ V := ℂ ∙ v
  have hS : ∀ f ∈ W, S ≤ S.comap f := by
    intro f hf
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hvW f hf
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  let q : W →ₗ[ℂ] End ℂ (V ⧸ S) :=
    { toFun := fun f => S.mapQ S f.1 (hS _ f.2)
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c g => by ext x; simp }
  have hq : ∀ (f : W) x, q f (S.mkQ x) = S.mkQ (f.1 x) := fun f x => rfl
  have h1 : finrank ℂ (LinearMap.range q) ≤ n ^ 2 / 4 + 1 := by
    apply ih (V ⧸ S)
    · have := S.finrank_quotient_add_finrank
      rw [finrank_span_singleton hv] at this
      omega
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
      ext x
      have := LinearMap.congr_fun (hW f f.2 g g.2) x
      simp only [Module.End.mul_apply] at this
      simp only [LinearMap.comp_apply, Module.End.mul_apply, hq, this]
  have h2 : finrank ℂ (LinearMap.ker q) ≤ finrank ℂ K := by
    have : (LinearMap.ker q).map W.subtype ≤ K.map ((LinearMap.smulRightₗ (R := ℂ) (M := V) (M₂ := V)).flip v) := by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨β, hβ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
      have key : ∀ x, f.1 x = β (f.1 x) • v := by
        intro x
        have : S.mkQ (f.1 x) = 0 := by rw [← hq, LinearMap.mem_ker.1 hf]; rfl
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at this
        obtain ⟨c, hc⟩ := this
        rw [← hc]; simp [hβ]
      have e : LinearMap.smulRight (β ∘ₗ f.1) v = f.1 := by
        ext x; exact (key x).symm
      exact ⟨β ∘ₗ f.1, (hK _).2 (by rw [e]; exact f.2), e⟩
    calc finrank ℂ (LinearMap.ker q) = finrank ℂ ((LinearMap.ker q).map W.subtype) :=
          finrank_inj _ _ W.subtype_injective
      _ ≤ _ := Submodule.finrank_mono this
      _ ≤ _ := Submodule.finrank_map_le _ _
  -- restriction to ker φ
  let T : Submodule ℂ V := LinearMap.ker φ
  have hT : ∀ f ∈ W, ∀ x ∈ T, f x ∈ T := by
    intro f hf x hx
    obtain ⟨c, hc⟩ := hφW f hf
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hc, hx, mul_zero]
  let ρ : W →ₗ[ℂ] End ℂ T :=
    { toFun := fun f => f.1.restrict (hT _ f.2)
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c g => by ext x; simp }
  have hρ : ∀ (f : W) x, (ρ f x : V) = f.1 x := fun f x => rfl
  have h3 : finrank ℂ (LinearMap.range ρ) ≤ n ^ 2 / 4 + 1 := by
    apply ih T
    · have := φ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ), finrank_top, finrank_self] at this
      change finrank ℂ (LinearMap.ker φ) = n
      omega
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
      ext x
      have := LinearMap.congr_fun (hW f f.2 g g.2) x
      simp only [Module.End.mul_apply] at this
      simp only [Module.End.mul_apply, hρ, this]
  obtain ⟨u, hu⟩ : ∃ u, φ u = 1 := LinearMap.surjective hφ 1
  have h4 : finrank ℂ (LinearMap.ker ρ) ≤ finrank ℂ L := by
    have : (LinearMap.ker ρ).map W.subtype ≤ L.map (LinearMap.smulRightₗ (R := ℂ) (M := V) (M₂ := V) φ) := by
      rintro _ ⟨f, hf, rfl⟩
      have key : ∀ x, f.1 x = φ x • f.1 u := by
        intro x
        have hx : x - φ x • u ∈ T := by
          rw [LinearMap.mem_ker]; simp [hu]
        have : f.1 (x - φ x • u) = 0 := by
          have := hρ f ⟨_, hx⟩
          rw [LinearMap.mem_ker.1 hf] at this
          exact this.symm
        rw [map_sub, sub_eq_zero, map_smul] at this
        exact this
      have e : LinearMap.smulRight φ (f.1 u) = f.1 := by
        ext x; exact (key x).symm
      exact ⟨f.1 u, (hL _).2 (by rw [e]; exact f.2), e⟩
    calc finrank ℂ (LinearMap.ker ρ) = finrank ℂ ((LinearMap.ker ρ).map W.subtype) :=
          finrank_inj _ _ W.subtype_injective
      _ ≤ _ := Submodule.finrank_mono this
      _ ≤ _ := Submodule.finrank_map_le _ _
  have h5 := q.finrank_range_add_finrank_ker
  have h6 := ρ.finrank_range_add_finrank_ker
  have key : ∀ α ∈ K, ∀ w ∈ L, ∀ x, (φ x * α w) • v = (α x * φ v) • w := by
    intro α hα w hw x
    have := LinearMap.congr_fun (hW _ ((hK α).1 hα) _ ((hL w).1 hw)) x
    simpa [mul_smul] using this
  have h7 : finrank ℂ K ≤ (n + 1) / 2 ∨ finrank ℂ L ≤ (n + 1) / 2 := by
    by_cases h0 : φ v = 0
    · have hle : L ≤ K.dualCoannihilator := by
        intro w hw
        rw [Submodule.mem_dualCoannihilator]
        intro α hα
        have := key α hα w hw u
        rw [h0, hu, mul_zero, zero_smul, one_mul, smul_eq_zero] at this
        exact this.resolve_right hv
      have := Submodule.finrank_mono hle
      have := Subspace.finrank_add_finrank_dualCoannihilator_eq K
      omega
    · by_cases hL0 : L = ⊥
      · right; rw [hL0]; simp
      · left
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
        have : K ≤ ℂ ∙ φ := by
          intro α hα
          refine Submodule.mem_span_singleton.2 ⟨α u, ?_⟩
          ext x
          have hh := key α hα w hw (x - φ x • u)
          simp only [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self, zero_mul, zero_smul] at hh
          have := (smul_eq_zero.1 hh.symm).resolve_right hw0
          have := (mul_eq_zero.1 this).resolve_right h0
          simp only [LinearMap.smul_apply, smul_eq_mul]
          linear_combination -this
        have := Submodule.finrank_mono this
        rw [finrank_span_singleton hφ] at this
        omega
  have h8 : (n + 1) ^ 2 / 4 = n ^ 2 / 4 + (n + 1) / 2 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    · have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      have : (2 * k + 1 + 1) ^ 2 = 4 * (k ^ 2 + 2 * k + 1) := by ring
      omega
  omega
abbrev Lo (n : ℕ) := {a : Fin n // (a : ℕ) < n / 2}
abbrev Hi (n : ℕ) := {b : Fin n // n / 2 ≤ (b : ℕ)}
abbrev Idx {ι : Type} (m : ι → ℕ) := Σ p : {p : ι // m p ≠ 0}, Option (Lo (m p) × Hi (m p))

noncomputable def fam {ι : Type} [DecidableEq ι] (m : ι → ℕ) : Idx m → MatProd m
  | ⟨p, none⟩ => Pi.single p.1 1
  | ⟨p, some (a, b)⟩ => Pi.single p.1 (Matrix.single a.1 b.1 1)

theorem range_fam {ι : Type} [DecidableEq ι] (m : ι → ℕ) : Set.range (fam m) = schurSet m := by
  ext x
  constructor
  · rintro ⟨⟨p, _ | ⟨a, b⟩⟩, rfl⟩
    · exact Or.inl ⟨p.1, p.2, rfl⟩
    · exact Or.inr ⟨p.1, a.1, b.1, a.2, b.2, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, a, b, ha, hb, rfl⟩)
    · exact ⟨⟨⟨p, hp⟩, none⟩, rfl⟩
    · exact ⟨⟨⟨p, fun h => by have := a.2; omega⟩, some (⟨a, ha⟩, ⟨b, hb⟩)⟩, rfl⟩

def ent {ι : Type} (m : ι → ℕ) (p : ι) (a b : Fin (m p)) : Dual ℂ (MatProd m) where
  toFun x := x p a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ent_same {ι : Type} [DecidableEq ι] (m : ι → ℕ) (p : ι) (a b : Fin (m p))
    (x : Matrix (Fin (m p)) (Fin (m p)) ℂ) : ent m p a b (Pi.single p x) = x a b := by
  change (Pi.single p x : MatProd m) p a b = _
  rw [Pi.single_eq_same]

theorem ent_ne {ι : Type} [DecidableEq ι] (m : ι → ℕ) (p q : ι) (h : p ≠ q) (a b : Fin (m p))
    (x : Matrix (Fin (m q)) (Fin (m q)) ℂ) : ent m p a b (Pi.single q x) = 0 := by
  change (Pi.single q x : MatProd m) p a b = _
  rw [Pi.single_eq_of_ne h]
  rfl

def dualFam {ι : Type} (m : ι → ℕ) : Idx m → Dual ℂ (MatProd m)
  | ⟨p, none⟩ => ent m p.1 ⟨0, Nat.pos_of_ne_zero p.2⟩ ⟨0, Nat.pos_of_ne_zero p.2⟩
  | ⟨p, some (a, b)⟩ => ent m p.1 a.1 b.1

theorem fam_li {ι : Type} [DecidableEq ι] (m : ι → ℕ) : LinearIndependent ℂ (fam m) := by
  apply LinearIndependent.of_pairwise_dual_eq_zero_one (fam m) (dualFam m)
  · rintro ⟨p, x⟩ ⟨q, y⟩ hne
    by_cases hpq : p = q
    · subst hpq
      rcases x with _ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ <;> rcases y with _ | ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
      · exact absurd rfl hne
      · simp only [dualFam, fam, ent_same]
        rw [Matrix.single_apply_of_ne]
        rintro ⟨h1, h2⟩
        rw [Fin.ext_iff] at h1 h2
        simp only at h1 h2
        omega
      · simp only [dualFam, fam, ent_same]
        rw [Matrix.one_apply_ne]
        intro h
        rw [h] at ha
        omega
      · simp only [dualFam, fam, ent_same]
        rw [Matrix.single_apply_of_ne]
        rintro ⟨h1, h2⟩
        subst h1 h2
        exact hne rfl
    · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      rcases x with _ | ⟨a, b⟩ <;> rcases y with _ | ⟨a', b'⟩ <;>
        simp [dualFam, fam, ent_ne _ _ _ hpq']
  · rintro ⟨p, _ | ⟨a, b⟩⟩ <;> simp [dualFam, fam, ent_same]

theorem fam_comm {ι : Type} [DecidableEq ι] (m : ι → ℕ) (i j : Idx m) :
    fam m i * fam m j = fam m j * fam m i := by
  obtain ⟨p, x⟩ := i
  obtain ⟨q, y⟩ := j
  by_cases hpq : p = q
  · subst hpq
    rcases x with _ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ <;> rcases y with _ | ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    · rfl
    · simp [fam, ← Pi.single_mul]
    · simp [fam, ← Pi.single_mul]
    · simp only [fam, ← Pi.single_mul]
      rw [Matrix.single_mul_single_of_ne, Matrix.single_mul_single_of_ne]
      · intro h; rw [h] at hb'; omega
      · intro h; rw [h] at hb; omega
  · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    have key : ∀ (a : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) (b : Matrix (Fin (m q.1)) (Fin (m q.1)) ℂ),
        (Pi.single p.1 a : MatProd m) * Pi.single q.1 b = Pi.single q.1 b * Pi.single p.1 a := by
      intro a b
      ext1 k
      by_cases hk : k = p.1
      · subst hk
        simp [Pi.single_eq_of_ne hpq']
      · simp [Pi.single_eq_of_ne hk]
    rcases x with _ | ⟨a, b⟩ <;> rcases y with _ | ⟨a', b'⟩ <;> exact key _ _

theorem card_lohi (n : ℕ) : Fintype.card (Lo n) * Fintype.card (Hi n) = n ^ 2 / 4 := by
  have h1 : Fintype.card (Lo n) = n / 2 := by
    have e : Lo n ≃ Fin (n / 2) :=
      { toFun := fun a => ⟨a.1, a.2⟩
        invFun := fun a => ⟨⟨a, by omega⟩, a.2⟩
        left_inv := fun a => rfl
        right_inv := fun a => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have h2 : Fintype.card (Hi n) = n - n / 2 := by
    have h3 := Fintype.card_subtype_compl (fun a : Fin n => (a : ℕ) < n / 2)
    rw [Fintype.card_fin, h1] at h3
    rw [← h3]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => not_lt.symm)
  rw [h1, h2]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have e1 : 2 * k / 2 = k := by omega
    have e2 : 2 * k - k = k := by omega
    rw [e1, e2]
    have : (2 * k) ^ 2 = 4 * (k * k) := by ring
    omega
  · have e1 : (2 * k + 1) / 2 = k := by omega
    have e2 : 2 * k + 1 - k = k + 1 := by omega
    rw [e1, e2]
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega

theorem card_idx {ι : Type} [Fintype ι] (m : ι → ℕ) : Fintype.card (Idx m) = schurSum m := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_option, Fintype.card_prod, card_lohi]
  unfold schurSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => m p ≠ 0)]
  rw [Finset.sum_subtype (Finset.univ.filter fun p => m p ≠ 0) (p := fun p => m p ≠ 0) (by simp)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun p => ¬ (m p ≠ 0)) (by
    intro p hp
    simp only [Finset.mem_filter, ne_eq, not_not] at hp
    simp [hp.2]), add_zero]
  exact Finset.sum_congr rfl fun p _ => (if_neg p.2).symm

theorem mat_bound (n : ℕ) (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hW : ∀ f ∈ W, ∀ g ∈ W, f * g = g * f) :
    finrank ℂ W ≤ if n = 0 then 0 else n ^ 2 / 4 + 1 := by
  split_ifs with h
  · subst h
    have h0 : finrank ℂ (Matrix (Fin 0) (Fin 0) ℂ) = 0 := Module.finrank_zero_of_subsingleton
    exact (Submodule.finrank_le W).trans h0.le
  · have := schur_bound n (Fin n → ℂ) (by simp)
      (W.map (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toLinearMap) (by
        rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
        have := congrArg (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) (hW f hf g hg)
        rw [map_mul, map_mul] at this
        exact this)
    exact (finrank_inj W (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toLinearMap (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).injective).le.trans this

theorem prod_bound {ι : Type} [Fintype ι] (m : ι → ℕ) (W : Submodule ℂ (MatProd m))
    (hW : ∀ f ∈ W, ∀ g ∈ W, f * g = g * f) : finrank ℂ W ≤ schurSum m := by
  classical
  let F : W →ₗ[ℂ] (∀ p, W.map (LinearMap.proj (R := ℂ) (φ := fun p => Matrix (Fin (m p)) (Fin (m p)) ℂ) p)) :=
    LinearMap.pi fun p => (LinearMap.proj (R := ℂ) (φ := fun p => Matrix (Fin (m p)) (Fin (m p)) ℂ) p).submoduleMap W
  have hF : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext p
    exact congrArg Subtype.val (congrFun h p)
  refine (LinearMap.finrank_le_finrank_of_injective hF).trans ?_
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_le_sum fun p _ => mat_bound _ _ ?_
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  exact congrFun (hW f hf g hg) p
theorem root_eq (N k : ℕ) : root N k = Complex.exp (2 * Real.pi * Complex.I / N) ^ k := by
  rw [root, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem geom (N : ℕ) (w : ℂ) (h : w ^ N = 1) :
    ∑ j ∈ Finset.range N, w ^ j = if w = 1 then (N : ℂ) else 0 := by
  split_ifs with h1
  · simp [h1]
  · rw [geom_sum_eq h1, h, sub_self, zero_div]

section
variable {N : ℕ} (hN : N ≠ 0) {V : Type} [AddCommGroup V] [Module ℂ V] (f : End ℂ V)

noncomputable def pr (N : ℕ) (f : End ℂ V) (k : ℕ) : End ℂ V :=
  (N : ℂ)⁻¹ • ∑ j ∈ Finset.range N, (root N (j * k))⁻¹ • f ^ j

include hN in
theorem root_pow (k : ℕ) : root N k ^ N = 1 := by
  rw [root_eq, ← pow_mul, mul_comm k N, pow_mul, (Complex.isPrimitiveRoot_exp N hN).pow_eq_one, one_pow]

theorem root_ne (k : ℕ) : root N k ≠ 0 := Complex.exp_ne_zero _

theorem root_mul (j k : ℕ) : root N (j * k) = root N k ^ j := by
  rw [root_eq, root_eq, ← pow_mul, mul_comm j k]

include hN in
theorem root_inj {k l : ℕ} (hk : k < N) (hl : l < N) (h : root N k = root N l) : k = l := by
  rw [root_eq, root_eq] at h
  exact (Complex.isPrimitiveRoot_exp N hN).pow_inj hk hl h

include hN in
theorem f_pr (hf : f ^ N = 1) (k : ℕ) : f * pr N f k = root N k • pr N f k := by
  have h0 := root_ne (N := N) k
  have e : pr N f k = (N : ℂ)⁻¹ • ∑ j ∈ Finset.range N, ((root N k)⁻¹ • f) ^ j := by
    unfold pr
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_pow, root_mul, inv_pow]
  have h1 := mul_geom_sum ((root N k)⁻¹ • f) N
  rw [smul_pow, hf, inv_pow, root_pow hN, inv_one, one_smul, sub_self, sub_mul, one_mul,
    sub_eq_zero] at h1
  have h2 : ∀ g : End ℂ V, f * g = root N k • ((root N k)⁻¹ • f * g) := by
    intro g
    rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ h0, one_smul]
  rw [e, h2, mul_smul_comm, h1]

theorem pr_f (k : ℕ) : pr N f k * f = f * pr N f k := by
  unfold pr
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']

include hN in
theorem pr_mem (hf : f ^ N = 1) (k : ℕ) (v : V) : pr N f k v ∈ End.eigenspace f (root N k) := by
  rw [End.mem_eigenspace_iff]
  exact LinearMap.congr_fun (f_pr hN f hf k) v

include hN in
theorem pr_apply {k l : ℕ} (hk : k < N) (hl : l < N) {v : V}
    (hv : v ∈ End.eigenspace f (root N l)) : pr N f k v = if k = l then v else 0 := by
  rw [End.mem_eigenspace_iff] at hv
  have hj : ∀ j : ℕ, (f ^ j) v = root N l ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
  have h1 : pr N f k v = ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ((root N k)⁻¹ * root N l) ^ j) • v := by
    unfold pr
    rw [LinearMap.smul_apply, LinearMap.sum_apply, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, hj, smul_smul, mul_pow, root_mul, inv_pow]
  rw [h1, geom _ _ (by rw [mul_pow, inv_pow, root_pow hN, root_pow hN]; simp)]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  by_cases h : k = l
  · subst h
    rw [inv_mul_cancel₀ (root_ne k), if_pos rfl, if_pos rfl, inv_mul_cancel₀ hN', one_smul]
  · rw [if_neg h, if_neg, mul_zero, zero_smul]
    intro h2
    apply h
    apply root_inj hN hk hl
    rw [inv_mul_eq_one₀ (root_ne k)] at h2
    exact h2

include hN in
theorem pr_sum : ∑ k : Fin N, pr N f k = 1 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  unfold pr
  rw [← Finset.smul_sum, Finset.sum_comm]
  have h1 : ∀ j ∈ Finset.range N, ∑ k : Fin N, (root N (j * k))⁻¹ • f ^ j =
      if j = 0 then (N : ℂ) • (1 : End ℂ V) else 0 := by
    intro j hj
    rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun k => (root N (j * k))⁻¹) N]
    have : ∀ k ∈ Finset.range N, (root N (j * k))⁻¹ = ((root N j)⁻¹) ^ k := by
      intro k _
      rw [mul_comm, root_mul, inv_pow]
    rw [Finset.sum_congr rfl this, geom _ _ (by rw [inv_pow, root_pow hN, inv_one])]
    by_cases h : j = 0
    · subst h
      have : root N 0 = 1 := by simp [root]
      simp [this]
    · rw [if_neg h, if_neg, zero_smul]
      intro h2
      apply h
      apply root_inj hN (Finset.mem_range.1 hj) (Nat.pos_of_ne_zero hN)
      rw [inv_eq_one] at h2
      rw [h2]
      simp [root]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range N) 0,
    if_pos (Finset.mem_range.2 (Nat.pos_of_ne_zero hN)), smul_smul, inv_mul_cancel₀ hN', one_smul]

include hN in
theorem finrank_eig [FiniteDimensional ℂ V] (hf : f ^ N = 1) {k : ℕ} (hk : k < N) :
    (finrank ℂ (End.eigenspace f (root N k)) : ℂ) = LinearMap.trace ℂ V (pr N f k) := by
  have h : LinearMap.IsProj (End.eigenspace f (root N k)) (pr N f k) :=
    ⟨pr_mem hN f hf k, fun v hv => by rw [pr_apply hN f hk hk hv, if_pos rfl]⟩
  exact h.trace.symm
end

theorem sigma_pow (N : ℕ) : finRotate N ^ N = 1 := by
  rcases Nat.lt_or_ge N 2 with h | h
  · interval_cases N
    · rfl
    · exact Subsingleton.elim _ _
  · have h1 := (isCycle_finRotate_of_le h).orderOf
    rw [support_finRotate_of_le h, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := pow_orderOf_eq_one (finRotate N)
    rwa [h1] at h2

noncomputable abbrev s (N : ℕ) : CS N := MonoidAlgebra.single (finRotate N) 1

theorem s_pow (N j : ℕ) : s N ^ j = MonoidAlgebra.single (finRotate N ^ j) 1 := by
  rw [MonoidAlgebra.single_pow, one_pow]

theorem mem_cent {N : ℕ} (x : CS N) : (∀ h ∈ H N, h * x = x * h) ↔ s N * x = x * s N := by
  constructor
  · intro h
    exact h _ ⟨_, Subgroup.mem_zpowers _, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    have hg' := (mem_powers_iff_mem_zpowers (x := finRotate N) (y := g)).2 hg
    obtain ⟨j, rfl⟩ := hg'
    have : Commute (s N) x := h
    have := (this.pow_left j).eq
    rwa [s_pow] at this

section
variable {N r : ℕ} (hN : N ≠ 0) {d : Fin r → ℕ} (φ : CS N ≃ₐ[ℂ] MatProd d)

noncomputable def rep (i : Fin r) : CS N →ₐ[ℂ] End ℂ (Fin (d i) → ℂ) :=
  ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (d i))).toAlgHom.comp
    (Pi.evalAlgHom ℂ (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) i)).comp φ.toAlgHom

theorem rep_apply (i : Fin r) (x : CS N) (v : Fin (d i) → ℂ) : rep φ i x v = (φ x i).mulVec v := rfl

theorem rep_lin (i : Fin r) (x : CS N) : rep φ i x = Matrix.toLin' (φ x i) := rfl

theorem rep_pow (i : Fin r) : rep φ i (s N) ^ N = 1 := by
  rw [← map_pow, s_pow, sigma_pow]
  exact map_one _

theorem eig_eq (p : Fin r × Fin N) : eig φ p = End.eigenspace (rep φ p.1 (s N)) (root N p.2) := rfl

include hN in
theorem mult_eq (p : Fin r × Fin N) : (mult φ p : ℂ) = (1 / N : ℂ) * ∑ j ∈ Finset.range N,
        (root N (j * p.2))⁻¹ * (φ (MonoidAlgebra.single (finRotate N ^ j) 1) p.1).trace := by
  unfold mult
  rw [eig_eq, finrank_eig hN _ (rep_pow φ p.1) p.2.2]
  unfold pr
  rw [map_smul, map_sum, one_div, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, ← map_pow, s_pow, rep_lin, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem rep_mem (x : Cent N) (p : Fin r × Fin N) : ∀ v ∈ eig φ p, rep φ p.1 x v ∈ eig φ p := by
  intro v hv
  rw [eig_eq, End.mem_eigenspace_iff] at hv ⊢
  have h := (mem_cent (x : CS N)).1 (Subalgebra.mem_centralizer_iff ℂ |>.1 x.2)
  have h := LinearMap.congr_fun (congrArg (rep φ p.1) h) v
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv, map_smul] at h
  exact h

noncomputable def res (p : Fin r × Fin N) : Cent N →ₐ[ℂ] End ℂ (eig φ p) :=
  AlgHom.ofLinearMap
    { toFun := fun x => (rep φ p.1 x).restrict (rep_mem φ x p)
      map_add' := fun x y => by ext v; simp
      map_smul' := fun c y => by ext v; simp }
    (by ext v; simp)
    (by intro x y; ext v; simp)

theorem res_apply (p : Fin r × Fin N) (x : Cent N) (v : eig φ p) :
    (res φ p x v : Fin (d p.1) → ℂ) = rep φ p.1 x v := rfl

noncomputable def Phi (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p)) :
    Cent N →ₐ[ℂ] MatProd (mult φ) :=
  AlgHom.pi fun p => (LinearMap.toMatrixAlgEquiv (b p)).toAlgHom.comp (res φ p)

theorem Phi_apply (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p)) (x : Cent N)
    (p : Fin r × Fin N) : Phi φ b x p = LinearMap.toMatrixAlgEquiv (b p) (res φ p x) := rfl

include hN in
theorem ext_eig (i : Fin r) (g h : End ℂ (Fin (d i) → ℂ))
    (H : ∀ k : Fin N, ∀ v ∈ eig φ (i, k), g v = h v) : g = h := by
  have e := pr_sum hN (rep φ i (s N))
  rw [← mul_one g, ← mul_one h, ← e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine LinearMap.ext fun v => ?_
  exact H k _ (pr_mem hN _ (rep_pow φ i) k v)

include hN in
theorem Phi_inj (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p)) :
    Function.Injective (Phi φ b) := by
  intro x y h
  apply Subtype.ext
  apply φ.injective
  funext i
  apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (d i))).injective
  change rep φ i x = rep φ i y
  apply ext_eig hN φ
  intro k v hv
  have h1 := (LinearMap.toMatrixAlgEquiv (b (i, k))).injective (congrFun h (i, k))
  exact congrArg Subtype.val (LinearMap.congr_fun h1 ⟨v, hv⟩)

include hN in
theorem Phi_surj (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p)) :
    Function.Surjective (Phi φ b) := by
  intro M
  let g : ∀ p : Fin r × Fin N, End ℂ (eig φ p) := fun p => (LinearMap.toMatrixAlgEquiv (b p)).symm (M p)
  let A : ∀ i, End ℂ (Fin (d i) → ℂ) := fun i => ∑ k : Fin N, (eig φ (i, k)).subtype ∘ₗ g (i, k) ∘ₗ
    (pr N (rep φ i (s N)) k).codRestrict (eig φ (i, k)) (pr_mem hN _ (rep_pow φ i) k)
  have hA : ∀ i, ∀ l : Fin N, ∀ v (hv : v ∈ eig φ (i, l)), A i v = g (i, l) ⟨v, hv⟩ := by
    intro i l v hv
    simp only [A, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single l]
    · have : (pr N (rep φ i (s N)) l).codRestrict (eig φ (i, l)) (pr_mem hN _ (rep_pow φ i) l) v = ⟨v, hv⟩ := by
        apply Subtype.ext
        exact (pr_apply hN _ l.2 l.2 hv).trans (if_pos rfl)
      rw [this]
      rfl
    · intro k _ hk
      have : (pr N (rep φ i (s N)) k).codRestrict (eig φ (i, k)) (pr_mem hN _ (rep_pow φ i) k) v = 0 := by
        apply Subtype.ext
        exact (pr_apply hN _ k.2 l.2 hv).trans (if_neg fun h => hk (Fin.ext h))
      rw [this, map_zero, map_zero]
    · simp
  let y : CS N := φ.symm fun i => (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (d i))).symm (A i)
  have hy : ∀ i, rep φ i y = A i := by
    intro i
    change Matrix.toLinAlgEquiv' (φ y i) = A i
    simp only [y, AlgEquiv.apply_symm_apply]
  have hyc : y ∈ Cent N := by
    refine (Subalgebra.mem_centralizer_iff ℂ).2 ((mem_cent y).2 ?_)
    apply φ.injective
    funext i
    apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (d i))).injective
    change rep φ i (s N * y) = rep φ i (y * s N)
    rw [map_mul, map_mul, hy]
    apply ext_eig hN φ
    intro k v hv
    have h1 : rep φ i (s N) v = root N k • v := End.mem_eigenspace_iff.1 hv
    rw [Module.End.mul_apply, Module.End.mul_apply, h1, map_smul, hA i k v hv]
    exact End.mem_eigenspace_iff.1 (g (i, k) ⟨v, hv⟩).2
  refine ⟨⟨y, hyc⟩, ?_⟩
  funext p
  rw [Phi_apply, ← AlgEquiv.eq_symm_apply]
  refine LinearMap.ext fun v => ?_
  apply Subtype.ext
  rw [res_apply, hy]
  exact hA p.1 p.2 v.1 v.2

noncomputable def Psi (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p)) :
    Cent N ≃ₐ[ℂ] MatProd (mult φ) :=
  AlgEquiv.ofBijective (Phi φ b) ⟨Phi_inj hN φ b, Phi_surj hN φ b⟩

theorem Psi_spec (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p))
    (x : Cent N) (p : Fin r × Fin N) (j : Fin (mult φ p)) :
    (φ (x : CS N) p.1).mulVec (b p j : Fin (d p.1) → ℂ) =
      ∑ i, Psi hN φ b x p i j • (b p i : Fin (d p.1) → ℂ) := by
  change rep φ p.1 x (b p j) = ∑ i, LinearMap.toMatrixAlgEquiv (b p) (res φ p x) i j • (b p i : Fin (d p.1) → ℂ)
  rw [← res_apply]
  conv_lhs => rw [← (b p).sum_repr (res φ p x (b p j))]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl
end

theorem wedder (N : ℕ) : ∃ (r : ℕ) (d : Fin r → ℕ), Nonempty (CS N ≃ₐ[ℂ] MatProd d) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin N)) : ℂ) :=
    ⟨by exact_mod_cast (Nat.card_pos (α := Equiv.Perm (Fin N))).ne'⟩
  obtain ⟨r, d, _, h⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (CS N)
  exact ⟨r, d, h⟩

theorem mem_cent' {N : ℕ} {x : CS N} : x ∈ Cent N ↔ ∀ h ∈ H N, h * x = x * h :=
  Subalgebra.mem_centralizer_iff ℂ

section
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} (Ψ : Cent N ≃ₐ[ℂ] MatProd m)

noncomputable def cfam (i : Idx m) : CS N := (Ψ.symm (fam m i) : CS N)

theorem cfam_range : Set.range (cfam Ψ) = maxSet Ψ := by
  unfold maxSet
  rw [← range_fam, ← Set.range_comp]
  rfl

theorem cfam_li : LinearIndependent ℂ (cfam Ψ) := by
  have h1 := (fam_li m).map' Ψ.symm.toLinearMap (LinearMap.ker_eq_bot.2 Ψ.symm.injective)
  exact h1.map' (Cent N).toSubmodule.subtype (Submodule.ker_subtype _)

theorem cfam_comm (i j : Idx m) : cfam Ψ i * cfam Ψ j = cfam Ψ j * cfam Ψ i := by
  have := congrArg (fun y => (Ψ.symm y : CS N)) (fam_comm m i j)
  simpa [cfam] using this

theorem cfam_mem (i : Idx m) : ∀ h ∈ H N, h * cfam Ψ i = cfam Ψ i * h :=
  mem_cent'.1 (Ψ.symm (fam m i)).2

theorem cfam_ncard : (maxSet Ψ).ncard = schurSum m := by
  rw [← cfam_range, ← card_idx, ← Set.image_univ,
    Set.ncard_image_of_injective _ (cfam_li Ψ).injective, Set.ncard_univ, Nat.card_eq_fintype_card]

include Ψ in
theorem greatest : IsGreatest {c : ℕ | ∃ v : Fin c → CS N, LinearIndependent ℂ v ∧
        (∀ i j, v i * v j = v j * v i) ∧ ∀ i, ∀ h ∈ H N, h * v i = v i * h} (schurSum m) := by
  constructor
  · let e : Fin (schurSum m) ≃ Idx m := (finCongr (card_idx m).symm).trans (Fintype.equivFin _).symm
    exact ⟨cfam Ψ ∘ e, (cfam_li Ψ).comp _ e.injective, fun i j => cfam_comm Ψ _ _, fun i => cfam_mem Ψ _⟩
  · rintro c ⟨v, hv, hc, hm⟩
    let w : Fin c → Cent N := fun i => ⟨v i, mem_cent'.2 (hm i)⟩
    have hw : LinearIndependent ℂ w := LinearIndependent.of_comp (Cent N).toSubmodule.subtype hv
    have hu := hw.map' Ψ.toLinearMap (LinearMap.ker_eq_bot.2 Ψ.injective)
    have hcomm : ∀ i j, Ψ (w i) * Ψ (w j) = Ψ (w j) * Ψ (w i) := by
      intro i j
      rw [← map_mul, ← map_mul]
      exact congrArg Ψ (Subtype.ext (hc i j))
    have h1 := finrank_span_eq_card hu
    rw [Fintype.card_fin] at h1
    rw [← h1]
    apply prod_bound
    intro f hf g hg
    have h2 : ∀ i, ∀ g ∈ Submodule.span ℂ (Set.range (Ψ.toLinearMap ∘ w)), Ψ (w i) * g = g * Ψ (w i) := by
      intro i g hg
      induction hg using Submodule.span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hcomm i j
      | zero => rw [mul_zero, zero_mul]
      | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
      | smul a x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h2 j g hg
    | zero => rw [mul_zero, zero_mul]
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul a x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
end

theorem finrank_le_sum {r : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    {V : Fin r → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (P : ∀ i, U →ₗ[ℂ] V i)
    (hP : ∀ x y, (∀ i, P i x = P i y) → x = y) (W : Submodule ℂ U) :
    finrank ℂ W ≤ ∑ i, finrank ℂ (W.map (P i)) := by
  let F : W →ₗ[ℂ] (∀ i, W.map (P i)) := LinearMap.pi fun i => (P i).submoduleMap W
  have hF : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    exact hP _ _ fun i => congrArg Subtype.val (congrFun h i)
  refine (LinearMap.finrank_le_finrank_of_injective hF).trans ?_
  rw [Module.finrank_pi_fintype]

theorem diag_bound {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : InnerProductSpace.Core ℂ V) {n : ℕ} (T : Fin n → End ℂ V)
    (hs : ∀ i u v, c.inner (T i u) v = c.inner u (T i v))
    (hc : ∀ i j, T i * T j = T j * T i) :
    finrank ℂ (Submodule.span ℂ (Set.range T)) ≤ finrank ℂ V := by
  classical
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have hT : ∀ i, (T i).IsSymmetric := fun i u v => hs i u v
  have hI := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT
    (fun i j _ => hc i j)
  let β := hI.collectedBasis fun γ => Module.finBasis ℂ
    (⨅ j, End.eigenspace (T j) (γ j) : Submodule ℂ V)
  have hβ : ∀ i a, ∃ z : ℂ, T i (β a) = z • β a := by
    intro i a
    have h1 := hI.collectedBasis_mem (fun γ => Module.finBasis ℂ
      (⨅ j, End.eigenspace (T j) (γ j) : Submodule ℂ V)) a
    exact ⟨a.1 i, End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 h1 i)⟩
  have := Module.Finite.finite_basis β
  have := Fintype.ofFinite (Σ γ : Fin n → ℂ, Fin (finrank ℂ
    (⨅ j, End.eigenspace (T j) (γ j) : Submodule ℂ V)))
  have hW : ∀ f ∈ Submodule.span ℂ (Set.range T), ∀ a, ∃ z : ℂ, f (β a) = z • β a := by
    intro f hf a
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hβ i a
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, by rw [LinearMap.add_apply, hz, hw, add_smul]⟩
    | smul t x _ hx =>
      obtain ⟨z, hz⟩ := hx
      exact ⟨t * z, by rw [LinearMap.smul_apply, hz, smul_smul]⟩
  let F : Submodule.span ℂ (Set.range T) →ₗ[ℂ]
      ((Σ γ : Fin n → ℂ, Fin (finrank ℂ (⨅ j, End.eigenspace (T j) (γ j) : Submodule ℂ V))) → ℂ) :=
    { toFun := fun f a => β.repr (f.1 (β a)) a
      map_add' := fun f g => by ext a; simp
      map_smul' := fun t g => by ext a; simp }
  have hF : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    apply β.ext
    intro a
    obtain ⟨z, hz⟩ := hW f.1 f.2 a
    obtain ⟨w, hw⟩ := hW g.1 g.2 a
    have h1 : β.repr (f.1 (β a)) a = β.repr (g.1 (β a)) a := congrFun h a
    rw [hz, hw] at h1 ⊢
    simp at h1
    rw [h1]
  have h1 := LinearMap.finrank_le_finrank_of_injective hF
  rwa [Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_basis β] at h1

theorem ortho_basis {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : InnerProductSpace.Core ℂ V) (W : Submodule ℂ V) :
    ∃ b : Module.Basis (Fin (finrank ℂ W)) ℂ W, ∀ j k, j ≠ k → c.inner (b j : V) (b k : V) = 0 := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  refine ⟨(stdOrthonormalBasis ℂ W).toBasis, fun j k h => ?_⟩
  have := (stdOrthonormalBasis ℂ W).orthonormal.2 h
  rw [OrthonormalBasis.coe_toBasis]
  exact this

section
variable {N r : ℕ} {d : Fin r → ℕ} (φ : CS N ≃ₐ[ℂ] MatProd d)

theorem form_def (i : Fin r) (u v : Fin (d i) → ℂ) : form φ i u v =
    ∑ g : Equiv.Perm (Fin N), star (rep φ i (MonoidAlgebra.single g 1) u) ⬝ᵥ
      rep φ i (MonoidAlgebra.single g 1) v := rfl

theorem form_add_left (i : Fin r) (u u' v : Fin (d i) → ℂ) :
    form φ i (u + u') v = form φ i u v + form φ i u' v := by
  simp only [form_def, map_add, star_add, add_dotProduct, Finset.sum_add_distrib]

theorem form_smul_left (i : Fin r) (t : ℂ) (u v : Fin (d i) → ℂ) :
    form φ i (t • u) v = starRingEnd ℂ t * form φ i u v := by
  simp only [form_def, map_smul, star_smul, smul_dotProduct, Finset.mul_sum, smul_eq_mul]
  rfl

theorem form_symm (i : Fin r) (u v : Fin (d i) → ℂ) :
    starRingEnd ℂ (form φ i v u) = form φ i u v := by
  simp only [form_def, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [starRingEnd_apply, ← Matrix.star_dotProduct_star, star_star, dotProduct_comm]

theorem form_add_right (i : Fin r) (u v v' : Fin (d i) → ℂ) :
    form φ i u (v + v') = form φ i u v + form φ i u v' := by
  simp only [form_def, map_add, dotProduct_add, Finset.sum_add_distrib]

theorem form_smul_right (i : Fin r) (t : ℂ) (u v : Fin (d i) → ℂ) :
    form φ i u (t • v) = t * form φ i u v := by
  simp only [form_def, map_smul, dotProduct_smul, Finset.mul_sum, smul_eq_mul]

open ComplexOrder in
theorem form_nonneg (i : Fin r) (u : Fin (d i) → ℂ) : 0 ≤ form φ i u u := by
  rw [form_def]
  exact Finset.sum_nonneg fun g _ => dotProduct_star_self_nonneg _

open ComplexOrder in
theorem form_def0 (i : Fin r) (u : Fin (d i) → ℂ) (h : form φ i u u = 0) : u = 0 := by
  rw [form_def, Finset.sum_eq_zero_iff_of_nonneg fun g _ => dotProduct_star_self_nonneg _] at h
  have h1 := h 1 (Finset.mem_univ _)
  rw [dotProduct_star_self_eq_zero] at h1
  have h2 : rep φ i (MonoidAlgebra.single 1 1) = 1 := map_one (rep φ i)
  rwa [h2] at h1

open ComplexOrder in
noncomputable def core (i : Fin r) : InnerProductSpace.Core ℂ (Fin (d i) → ℂ) where
  inner := form φ i
  conj_inner_symm u v := form_symm φ i u v
  re_inner_nonneg u := (Complex.le_def.1 (form_nonneg φ i u)).1
  add_left u v w := form_add_left φ i u v w
  smul_left u v t := form_smul_left φ i t u v
  definite u h := form_def0 φ i u h

theorem exists_ortho : ∃ b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p),
    IsOrtho φ b := by
  choose b hb using fun p : Fin r × Fin N => ortho_basis (core φ p.1) (eig φ p)
  exact ⟨b, hb⟩

theorem form_group (i : Fin r) (h : Equiv.Perm (Fin N)) (u v : Fin (d i) → ℂ) :
    form φ i (rep φ i (MonoidAlgebra.single h⁻¹ 1) u) v =
      form φ i u (rep φ i (MonoidAlgebra.single h 1) v) := by
  rw [form_def, form_def, ← Equiv.sum_comp (Equiv.mulRight h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp

theorem form_sum_left (i : Fin r) {α : Type} (S : Finset α) (f : α → Fin (d i) → ℂ)
    (v : Fin (d i) → ℂ) : form φ i (∑ a ∈ S, f a) v = ∑ a ∈ S, form φ i (f a) v :=
  map_sum (AddMonoidHom.mk' (fun u => form φ i u v) fun a b => form_add_left φ i a b v) f S

theorem form_sum_right (i : Fin r) {α : Type} (S : Finset α) (f : α → Fin (d i) → ℂ)
    (v : Fin (d i) → ℂ) : form φ i v (∑ a ∈ S, f a) = ∑ a ∈ S, form φ i v (f a) :=
  map_sum (AddMonoidHom.mk' (fun u => form φ i v u) fun a b => form_add_right φ i v a b) f S

theorem sum_single' (x : CS N) : x = ∑ g : Equiv.Perm (Fin N), x.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext h
  simp

theorem form_adj (i : Fin r) (x : CS N) (u v : Fin (d i) → ℂ) :
    form φ i (rep φ i (adj x) u) v = form φ i u (rep φ i x v) := by
  conv_rhs => rw [sum_single' x]
  unfold adj
  rw [map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, form_sum_left, form_sum_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : (MonoidAlgebra.single g⁻¹ (starRingEnd ℂ (x.coeff g)) : CS N) =
      starRingEnd ℂ (x.coeff g) • MonoidAlgebra.single g⁻¹ 1 := by simp
  rw [h1, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, form_smul_left,
    form_smul_right, form_group]
  simp

theorem form_ext (i : Fin r) (u u' : Fin (d i) → ℂ) (h : ∀ v, form φ i u v = form φ i u' v) :
    u = u' := by
  rw [← sub_eq_zero]
  apply form_def0 φ i
  have h1 := h (u - u')
  have h2 : form φ i (u - u') (u - u') + form φ i u' (u - u') = form φ i u (u - u') := by
    rw [← form_add_left, sub_add_cancel]
  rw [h1] at h2
  simpa using h2

include φ in
theorem herm_bound {c : ℕ} (v : Fin c → CS N) (hv : LinearIndependent ℂ v)
    (ha : ∀ i, adj (v i) = v i) (hc : ∀ i j, v i * v j = v j * v i) : c ≤ ∑ i, d i := by
  let P : ∀ i, CS N →ₗ[ℂ] End ℂ (Fin (d i) → ℂ) := fun i => (rep φ i).toLinearMap
  let W := Submodule.span ℂ (Set.range v)
  have hP : ∀ x y, (∀ i, P i x = P i y) → x = y := by
    intro x y h
    apply φ.injective
    funext i
    apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (d i))).injective
    exact h i
  have h1 := finrank_span_eq_card hv
  rw [Fintype.card_fin] at h1
  rw [← h1]
  refine (finrank_le_sum P hP W).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : W.map (P i) = Submodule.span ℂ (Set.range fun j => rep φ i (v j)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h2]
  refine (diag_bound (core φ i) (fun j => rep φ i (v j)) ?_ ?_).trans (by simp)
  · intro j u w
    have := form_adj φ i (v j) u w
    rw [ha] at this
    exact this
  · intro j k
    rw [← map_mul, ← map_mul, hc]

theorem sum_mult (hN : N ≠ 0) : ∑ p, mult φ p = ∑ i, d i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((∑ k : Fin N, mult φ (i, k) : ℕ) : ℂ) = (d i : ℂ) := by
    rw [Nat.cast_sum]
    have h1 : ∀ k : Fin N, (mult φ (i, k) : ℂ) =
        LinearMap.trace ℂ _ (pr N (rep φ i (s N)) k) := by
      intro k
      unfold mult
      rw [eig_eq]
      exact finrank_eig hN _ (rep_pow φ i) k.2
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← map_sum, pr_sum hN, LinearMap.trace_one]
    simp
  exact_mod_cast h

theorem conj_root (k : ℕ) : starRingEnd ℂ (root N k) * root N k = 1 := by
  rw [root, ← Complex.exp_conj, ← Complex.exp_add]
  have : starRingEnd ℂ (2 * Real.pi * Complex.I * k / N) + 2 * Real.pi * Complex.I * k / N = 0 := by
    simp [Complex.conj_ofNat]
    ring
  rw [this, Complex.exp_zero]

theorem eig_ortho (hN : N ≠ 0) (i : Fin r) (k l : Fin N) (hkl : k ≠ l) (u v : Fin (d i) → ℂ)
    (hu : u ∈ eig φ (i, k)) (hv : v ∈ eig φ (i, l)) : form φ i u v = 0 := by
  have hu1 : rep φ i (s N) u = root N k • u := End.mem_eigenspace_iff.1 hu
  have hv1 : rep φ i (s N) v = root N l • v := End.mem_eigenspace_iff.1 hv
  have h1 := form_group φ i (finRotate N) (rep φ i (s N) u) v
  rw [← Module.End.mul_apply, ← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul] at h1
  have h2 : rep φ i (MonoidAlgebra.single 1 1) = 1 := map_one (rep φ i)
  rw [h2, Module.End.one_apply] at h1
  change form φ i u v = form φ i _ (rep φ i (s N) v) at h1
  rw [hu1, hv1, form_smul_left, form_smul_right] at h1
  by_contra h0
  apply hkl
  apply Fin.ext
  apply root_inj hN k.2 l.2
  have h3 : starRingEnd ℂ (root N k) * root N l = 1 := by
    apply mul_right_cancel₀ h0
    rw [one_mul, mul_assoc]
    exact h1.symm
  have h4 := conj_root (N := N) k
  have h5 : starRingEnd ℂ (root N k) ≠ 0 := left_ne_zero_of_mul_eq_one h4
  exact mul_left_cancel₀ h5 (h4.trans h3.symm)

/-- An element whose blocks are real diagonal matrices in orthogonal bases is Hermitian. -/
theorem adj_of_diag (hN : N ≠ 0) (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p))
    (hb : IsOrtho φ b) (Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ)) (hΨ : IsAction φ b Ψ) (x : Cent N)
    (hd : ∀ p i j, i ≠ j → Ψ x p i j = 0) (hr : ∀ p i, starRingEnd ℂ (Ψ x p i i) = Ψ x p i i) :
    adj (x : CS N) = x := by
  have hx : ∀ p j, rep φ p.1 (x : CS N) (b p j) = Ψ x p j j • (b p j : Fin (d p.1) → ℂ) := by
    intro p j
    have h1 : rep φ p.1 (x : CS N) (b p j) = _ := hΨ x p j
    rw [h1, Finset.sum_eq_single j]
    · intro i _ hi
      rw [hd p i j hi, zero_smul]
    · simp
  -- two linear maps that agree on all `b (i, k) j` agree
  have key : ∀ i (g h : End ℂ (Fin (d i) → ℂ)),
      (∀ k j, g (b (i, k) j) = h (b (i, k) j)) → g = h := by
    intro i g h H
    apply ext_eig hN φ
    intro k v hv
    have : g ∘ₗ (eig φ (i, k)).subtype = h ∘ₗ (eig φ (i, k)).subtype :=
      (b (i, k)).ext fun j => H k j
    exact LinearMap.congr_fun this ⟨v, hv⟩
  apply φ.injective
  funext i
  apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (d i))).injective
  change rep φ i (adj (x : CS N)) = rep φ i x
  apply key
  intro k j
  apply form_ext φ i
  intro v
  rw [form_adj]
  have hpt : ∀ l m, form φ i (b (i, k) j) (rep φ i x (b (i, l) m)) =
      form φ i (rep φ i x (b (i, k) j)) (b (i, l) m) := by
    intro l m
    rw [hx (i, l) m, hx (i, k) j, form_smul_left, form_smul_right, hr]
    by_cases hkl : k = l
    · subst hkl
      by_cases hjm : j = m
      · rw [hjm]
      · rw [hb (i, k) j m hjm, mul_zero, mul_zero]
    · rw [eig_ortho φ hN i k l hkl _ _ (b (i, k) j).2 (b (i, l) m).2, mul_zero, mul_zero]
  -- as maps in `v`, with values multiples of a fixed vector
  let z : Fin (d i) → ℂ := b (i, k) j
  let A : End ℂ (Fin (d i) → ℂ) :=
    { toFun := fun v => form φ i z (rep φ i x v) • z
      map_add' := fun a c => by rw [map_add, form_add_right, add_smul]
      map_smul' := fun a c => by rw [map_smul, form_smul_right, mul_smul]; rfl }
  let B : End ℂ (Fin (d i) → ℂ) :=
    { toFun := fun v => form φ i (rep φ i x z) v • z
      map_add' := fun a c => by rw [form_add_right, add_smul]
      map_smul' := fun a c => by rw [form_smul_right, mul_smul]; rfl }
  have hAB : A = B := key i A B fun l m => by
    change form φ i z _ • z = form φ i _ _ • z
    rw [hpt l m]
  have hz : z ≠ 0 := fun h => (b (i, k)).ne_zero j (Subtype.ext h)
  exact smul_left_injective ℂ hz (LinearMap.congr_fun hAB v)

end

section
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} (Ψ : Cent N ≃ₐ[ℂ] MatProd m)

noncomputable def dg (m : ι → ℕ) (q : Σ p, Fin (m p)) : MatProd m :=
  Pi.single q.1 (Matrix.single q.2 q.2 1)

theorem dg_li : LinearIndependent ℂ (dg m) := by
  apply LinearIndependent.of_pairwise_dual_eq_zero_one (dg m) (fun q => ent m q.1 q.2 q.2)
  · rintro ⟨p, a⟩ ⟨q, b⟩ hne
    by_cases hpq : p = q
    · subst hpq
      simp only [dg, ent_same]
      rw [Matrix.single_apply_of_ne]
      rintro ⟨h1, _⟩
      subst h1
      exact hne rfl
    · simp [dg, ent_ne _ _ _ hpq]
  · rintro ⟨p, a⟩
    simp [dg, ent_same]

theorem dg_apply (q : Σ p, Fin (m p)) (p : ι) (i j : Fin (m p)) (h : i ≠ j) : dg m q p i j = 0 := by
  obtain ⟨p', a⟩ := q
  by_cases hp : p = p'
  · subst hp
    simp only [dg, Pi.single_eq_same]
    rw [Matrix.single_apply_of_ne]
    rintro ⟨h1, h2⟩
    exact h (h1.symm.trans h2)
  · simp only [dg, Pi.single_eq_of_ne hp]
    rfl

theorem dg_real (q : Σ p, Fin (m p)) (p : ι) (i : Fin (m p)) :
    starRingEnd ℂ (dg m q p i i) = dg m q p i i := by
  obtain ⟨p', a⟩ := q
  by_cases hp : p = p'
  · subst hp
    simp only [dg, Pi.single_eq_same, Matrix.single_apply]
    split_ifs <;> simp
  · simp only [dg, Pi.single_eq_of_ne hp]
    simp

theorem dg_comm (q q' : Σ p, Fin (m p)) : dg m q * dg m q' = dg m q' * dg m q := by
  have hdiag : ∀ q, dg m q = fun p => Matrix.diagonal fun i => dg m q p i i := by
    intro q
    funext p
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h, dg_apply q p i j h]
  rw [hdiag q, hdiag q']
  funext p
  simp only [Pi.mul_apply, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

noncomputable def dfam (q : Σ p, Fin (m p)) : CS N := (Ψ.symm (dg m q) : CS N)

theorem dfam_range : Set.range (dfam Ψ) = diagSet Ψ := by
  ext x
  constructor
  · rintro ⟨⟨p, a⟩, rfl⟩
    exact ⟨p, a, rfl⟩
  · rintro ⟨p, a, rfl⟩
    exact ⟨⟨p, a⟩, rfl⟩

theorem dfam_li : LinearIndependent ℂ (dfam Ψ) := by
  have h1 := (dg_li (m := m)).map' Ψ.symm.toLinearMap (LinearMap.ker_eq_bot.2 Ψ.symm.injective)
  exact h1.map' (Cent N).toSubmodule.subtype (Submodule.ker_subtype _)

theorem dfam_comm (i j : Σ p, Fin (m p)) : dfam Ψ i * dfam Ψ j = dfam Ψ j * dfam Ψ i := by
  have := congrArg (fun y => (Ψ.symm y : CS N)) (dg_comm i j)
  simpa [dfam] using this

theorem dfam_mem (i : Σ p, Fin (m p)) : ∀ h ∈ H N, h * dfam Ψ i = dfam Ψ i * h :=
  mem_cent'.1 (Ψ.symm (dg m i)).2

theorem card_dg : Fintype.card (Σ p, Fin (m p)) = ∑ p, m p := by simp

theorem dfam_ncard : (diagSet Ψ).ncard = ∑ p, m p := by
  rw [← dfam_range, ← card_dg, ← Set.image_univ,
    Set.ncard_image_of_injective _ (dfam_li Ψ).injective, Set.ncard_univ, Nat.card_eq_fintype_card]
end

section
variable {N r : ℕ} (hN : N ≠ 0) {d : Fin r → ℕ} (φ : CS N ≃ₐ[ℂ] MatProd d)

include hN in
theorem dfam_adj (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p))
    (hb : IsOrtho φ b) (Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ)) (hΨ : IsAction φ b Ψ)
    (q : Σ p, Fin (mult φ p)) : adj (dfam Ψ q) = dfam Ψ q := by
  apply adj_of_diag φ hN b hb Ψ hΨ
  · intro p i j h
    rw [AlgEquiv.apply_symm_apply]
    exact dg_apply q p i j h
  · intro p i
    rw [AlgEquiv.apply_symm_apply]
    exact dg_real q p i

include hN in
theorem diag_all (b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p))
    (hb : IsOrtho φ b) (Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ)) (hΨ : IsAction φ b Ψ) :
    LinearIndepOn ℂ id (diagSet Ψ) ∧
          (∀ x ∈ diagSet Ψ, adj x = x) ∧
          (∀ x ∈ diagSet Ψ, ∀ y ∈ diagSet Ψ, x * y = y * x) ∧
          (∀ x ∈ diagSet Ψ, ∀ h ∈ H N, h * x = x * h) ∧
          (diagSet Ψ).ncard = ∑ p, mult φ p := by
  refine ⟨?_, ?_, ?_, ?_, dfam_ncard Ψ⟩
  · rw [← dfam_range]
    exact (dfam_li _).linearIndepOn_id
  · rw [← dfam_range]
    rintro _ ⟨i, rfl⟩
    exact dfam_adj hN φ b hb Ψ hΨ i
  · rw [← dfam_range]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact dfam_comm _ i j
  · rw [← dfam_range]
    rintro _ ⟨i, rfl⟩
    exact dfam_mem _ i

include hN in
theorem greatest_adj : IsGreatest {c : ℕ | ∃ v : Fin c → CS N, LinearIndependent ℂ v ∧
      (∀ i, adj (v i) = v i) ∧ (∀ i j, v i * v j = v j * v i) ∧ ∀ i, ∀ h ∈ H N, h * v i = v i * h}
      (∑ p, mult φ p) := by
  constructor
  · obtain ⟨b, hb⟩ := exists_ortho φ
    let Ψ := Psi hN φ b
    have hΨ : IsAction φ b Ψ := Psi_spec hN φ b
    let e : Fin (∑ p, mult φ p) ≃ (Σ p, Fin (mult φ p)) :=
      (finCongr card_dg.symm).trans (Fintype.equivFin _).symm
    exact ⟨dfam Ψ ∘ e, (dfam_li Ψ).comp _ e.injective, fun i => dfam_adj hN φ b hb Ψ hΨ _,
      fun i j => dfam_comm Ψ _ _, fun i => dfam_mem Ψ _⟩
  · rintro c ⟨v, hv, ha, hc, _⟩
    rw [sum_mult φ hN]
    exact herm_bound φ v hv ha hc
end

end OMA.P_mo_348612_c2

open OMA.S_mo_348612_c2 OMA.P_mo_348612_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_348612_c2.main := by
  intro N hN
  have hN0 : N ≠ 0 := by omega
  refine ⟨wedder N, fun r d φ => ⟨mult_eq hN0 φ, ?_⟩⟩
  have b0 : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p) :=
    fun p => Module.finBasis ℂ (eig φ p)
  refine ⟨⟨Psi hN0 φ b0⟩, greatest (Psi hN0 φ b0), fun b => ⟨Psi hN0 φ b, Psi_spec hN0 φ b, ?_, ?_, ?_, cfam_ncard _⟩,
    ⟨greatest_adj hN0 φ, sum_mult φ hN0⟩, exists_ortho φ, fun b hb Ψ hΨ => diag_all hN0 φ b hb Ψ hΨ⟩
  · rw [← cfam_range]
    exact (cfam_li _).linearIndepOn_id
  · rw [← cfam_range]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact cfam_comm _ i j
  · rw [← cfam_range]
    rintro _ ⟨i, rfl⟩
    exact cfam_mem _ i
