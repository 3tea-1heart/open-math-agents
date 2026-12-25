import OMAStatements.S_arxiv_2408_10728

-- Reduction arxiv-2408.10728.R2 (Choi-Kiem-Lee, Conjecture 1.5)
-- Credit: @SirMacke

/-!
Reduction of Choi-Kiem-Lee Conjecture 1.5. Write `V_k = H n k` and `N = n - 3`.
- `H1`: equivariant Poincaré duality `V_a ≅ V_b` for `a + b = N` (known for `M̄_{0,n}`).
- `H2`: equivariant unimodality `V_k ↪ V_{k+1}` below the middle degree, a consequence of
  hard Lefschetz for an invariant ample class (known for `M̄_{0,n}`).
- `H3`: the open core, `V_i ⊗ V_l ↪ V_{i+1} ⊗ V_{l-1}` for `1 ≤ i`, `i + 2 ≤ l`, `2l ≤ N`.
  Both degrees are at most the middle one, so this is empty for `n ≤ 8`.
Proved here: the case `i = 0` (the cup product splits by averaging), the adjacent steps with
`l` above the middle, the reflection of steps by duality, and the composition of adjacent steps.
-/

open MvPolynomial TensorProduct

namespace OMA.R_arxiv_2408_10728_R2

open OMA.S_arxiv_2408_10728

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a b : ℕ, a + b = n - 3 →
    ∃ e : OMA.S_arxiv_2408_10728.H n a ≃ₗ[ℚ] OMA.S_arxiv_2408_10728.H n b,
      ∀ (σ : Equiv.Perm (Fin n)) (x : OMA.S_arxiv_2408_10728.H n a),
        e (OMA.S_arxiv_2408_10728.actH σ a x) = OMA.S_arxiv_2408_10728.actH σ b (e x)

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 * k + 1 ≤ n - 3 →
    ∃ f : OMA.S_arxiv_2408_10728.H n k →ₗ[ℚ] OMA.S_arxiv_2408_10728.H n (k + 1),
      Function.Injective f ∧
      ∀ (σ : Equiv.Perm (Fin n)) (x : OMA.S_arxiv_2408_10728.H n k),
        f (OMA.S_arxiv_2408_10728.actH σ k x) = OMA.S_arxiv_2408_10728.actH σ (k + 1) (f x)

def H3 : Prop :=
  ∀ n i l : ℕ, 1 ≤ i → i + 2 ≤ l → 2 * l ≤ n - 3 →
    ∃ f : OMA.S_arxiv_2408_10728.H n i ⊗[ℚ] OMA.S_arxiv_2408_10728.H n l →ₗ[ℚ]
        OMA.S_arxiv_2408_10728.H n (i + 1) ⊗[ℚ] OMA.S_arxiv_2408_10728.H n (l - 1),
      Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin n),
        f ∘ₗ TensorProduct.map (OMA.S_arxiv_2408_10728.actH σ i)
            (OMA.S_arxiv_2408_10728.actH σ l) =
          TensorProduct.map (OMA.S_arxiv_2408_10728.actH σ (i + 1))
            (OMA.S_arxiv_2408_10728.actH σ (l - 1)) ∘ₗ f

/-- Averaging: an equivariant surjection of rational representations of a finite group splits. -/
theorem split_surj {G W U : Type*} [Group G] [Fintype G] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup U] [Module ℚ U] (a : G →* (W →ₗ[ℚ] W)) (b : G →* (U →ₗ[ℚ] U))
    (φ : W →ₗ[ℚ] U) (hφ : Function.Surjective φ) (he : ∀ g w, φ (a g w) = b g (φ w)) :
    ∃ s : U →ₗ[ℚ] W, Function.Injective s ∧ ∀ g u, s (b g u) = a g (s u) := by
  classical
  obtain ⟨s0, hs0⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hφ)
  have hs0' : ∀ u, φ (s0 u) = u := fun u => LinearMap.congr_fun hs0 u
  have hbb : ∀ g u, b g (b g⁻¹ u) = u := fun g u => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hcard : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let t : U →ₗ[ℚ] W := ∑ g : G, (a g) ∘ₗ s0 ∘ₗ (b g⁻¹)
  have ht : ∀ u, t u = ∑ g : G, a g (s0 (b g⁻¹ u)) := fun u => by
    simp [t, LinearMap.sum_apply]
  have hφt : ∀ u, φ (t u) = (Fintype.card G : ℚ) • u := fun u => by
    rw [ht, map_sum]
    simp only [he, hs0', hbb]
    simp [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  refine ⟨t, ?_, ?_⟩
  · intro u v huv
    have := congrArg φ huv
    rw [hφt, hφt] at this
    exact smul_right_injective U hcard this
  · intro h u
    rw [ht, ht, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ ?_
    intro g
    have h1 : b (h⁻¹ * g)⁻¹ u = b g⁻¹ (b h u) := by
      rw [← Module.End.mul_apply, ← map_mul]; congr 2; group
    have h2 : a h (a (h⁻¹ * g) (s0 (b g⁻¹ (b h u)))) = a g (s0 (b g⁻¹ (b h u))) := by
      rw [← Module.End.mul_apply, ← map_mul]; congr 3; group
    simp only [Equiv.coe_mulLeft, h1, h2]

theorem act_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Bnd n) ℚ) :
    act σ (Ideal.Quotient.mk (keelIdeal n) p) =
      Ideal.Quotient.mk (keelIdeal n) (rename (permBnd σ) p) := rfl

theorem permBnd_one {n : ℕ} : permBnd (1 : Equiv.Perm (Fin n)) = id := by
  funext S; apply Subtype.ext; ext x; simp [permBnd]; exact Iff.rfl

theorem permBnd_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permBnd (σ * τ) = permBnd σ ∘ permBnd τ := by
  funext S; apply Subtype.ext; simp [permBnd, Finset.map_map]; rfl

theorem exists_rho (n k : ℕ) : ∃ ρ : Equiv.Perm (Fin n) →* (H n k →ₗ[ℚ] H n k),
    ∀ σ, ρ σ = actH σ k := by
  refine ⟨{ toFun := fun σ => actH σ k, map_one' := ?_, map_mul' := ?_ }, fun _ => rfl⟩
  · ext ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change act 1 (Ideal.Quotient.mk (keelIdeal n) p) = Ideal.Quotient.mk (keelIdeal n) p
    rw [act_mk, permBnd_one, rename_id_apply]
  intro σ τ
  ext ⟨x, hx⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change act (σ * τ) (Ideal.Quotient.mk (keelIdeal n) p) =
    act σ (act τ (Ideal.Quotient.mk (keelIdeal n) p))
  rw [act_mk, act_mk, act_mk, permBnd_mul, rename_rename]

/-- Cup product on graded pieces: equivariant and surjective. -/
theorem exists_cup (n j k m : ℕ) (hm : j + k = m) :
    ∃ c : H n j ⊗[ℚ] H n k →ₗ[ℚ] H n m,
      (∀ x y, ((c (x ⊗ₜ y) : H n m) : KeelRing n) = x.1 * y.1) ∧ Function.Surjective c ∧
      ∀ σ w, c (TensorProduct.map (actH σ j) (actH σ k) w) = actH σ m (c w) := by
  subst hm
  let c : H n j ⊗[ℚ] H n k →ₗ[ℚ] H n (j + k) :=
    TensorProduct.lift (LinearMap.mk₂ ℚ
      (fun x y => ⟨x.1 * y.1, by
        obtain ⟨x, p, hp, rfl⟩ := x
        obtain ⟨y, q, hq, rfl⟩ := y
        exact ⟨p * q, IsHomogeneous.mul hp hq, map_mul (Ideal.Quotient.mk (keelIdeal n)) p q⟩⟩)
      (fun x y z => Subtype.ext (add_mul _ _ _))
      (fun c x y => Subtype.ext (smul_mul_assoc _ _ _))
      (fun x y z => Subtype.ext (mul_add _ _ _))
      (fun c x y => Subtype.ext (mul_smul_comm _ _ _)))
  have hc : ∀ x y, ((c (x ⊗ₜ y) : H n (j + k)) : KeelRing n) = x.1 * y.1 := fun _ _ => rfl
  refine ⟨c, hc, ?_, ?_⟩
  · have key : ∀ p : MvPolynomial (Bnd n) ℚ, p.IsHomogeneous (j + k) →
        ∃ w, ((c w : H n (j + k)) : KeelRing n) = Ideal.Quotient.mk (keelIdeal n) p := by
      intro p hp
      have hmon : ∀ d ∈ p.support, ∃ w, ((c w : H n (j + k)) : KeelRing n) =
          Ideal.Quotient.mk (keelIdeal n) (monomial d (coeff d p)) := by
        intro d hd
        have hdeg : d.degree = j + k := by
          by_contra hne
          exact mem_support_iff.1 hd (hp.coeff_eq_zero hne)
        obtain ⟨e, f, hef, he, hf⟩ : ∃ e f : Bnd n →₀ ℕ, e + f = d ∧ e.degree = j ∧ f.degree = k := by
          obtain ⟨e, hed, he⟩ := Finsupp.exists_le_degree_eq d j (by omega)
          obtain ⟨f, rfl⟩ := exists_add_of_le hed
          refine ⟨e, f, rfl, he, ?_⟩
          rw [map_add] at hdeg
          omega
        refine ⟨(⟨Ideal.Quotient.mk (keelIdeal n) (monomial e (coeff d p)),
            monomial e (coeff d p), isHomogeneous_monomial _ he, rfl⟩ : H n j) ⊗ₜ
          (⟨Ideal.Quotient.mk (keelIdeal n) (monomial f 1),
            monomial f 1, isHomogeneous_monomial _ hf, rfl⟩ : H n k), ?_⟩
        rw [hc, ← map_mul, monomial_mul, hef, mul_one]
      choose! w hw using hmon
      refine ⟨∑ d ∈ p.support, w d, ?_⟩
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl hw, ← map_sum,
        support_sum_monomial_coeff]
    rintro ⟨x, p, hp, rfl⟩
    obtain ⟨w, hw⟩ := key p hp
    exact ⟨w, Subtype.ext hw⟩
  · intro σ w
    induction w with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      apply Subtype.ext
      rw [hc]
      change act σ x.1 * act σ y.1 = act σ ((c (x ⊗ₜ y) : H n (j + k)) : KeelRing n)
      rw [hc, map_mul]

/-- The case `i = 0`: the cup product splits by Maschke. -/
theorem emb_zero (n l j k : ℕ) (h : j + k = l) :
    ∃ f : H n 0 ⊗[ℚ] H n l →ₗ[ℚ] H n j ⊗[ℚ] H n k, Function.Injective f ∧
      ∀ σ w, f (TensorProduct.map (actH σ 0) (actH σ l) w) =
        TensorProduct.map (actH σ j) (actH σ k) (f w) := by
  obtain ⟨c0, hc0, -, ec0⟩ := exists_cup n 0 l l (Nat.zero_add l)
  obtain ⟨c, hc, sc, ec⟩ := exists_cup n j k l h
  obtain ⟨rj, hrj⟩ := exists_rho n j
  obtain ⟨rk, hrk⟩ := exists_rho n k
  obtain ⟨rl, hrl⟩ := exists_rho n l
  let a : Equiv.Perm (Fin n) →* (H n j ⊗[ℚ] H n k →ₗ[ℚ] H n j ⊗[ℚ] H n k) :=
    { toFun := fun σ => TensorProduct.map (rj σ) (rk σ)
      map_one' := by rw [map_one, map_one]; exact TensorProduct.map_one
      map_mul' := fun σ τ => by rw [map_mul, map_mul]; exact TensorProduct.map_mul _ _ _ _ }
  have ha : ∀ σ, a σ = TensorProduct.map (actH σ j) (actH σ k) := fun σ => by
    rw [← hrj, ← hrk]; rfl
  obtain ⟨s, si, se⟩ :=
    split_surj (W := H n j ⊗[ℚ] H n k) (U := H n l) a rl c sc (fun g w => by rw [ha, hrl, ec])
  have hinj : Function.Injective c0 := by
    let one : H n 0 := ⟨1, 1, isHomogeneous_one _ _, map_one (Ideal.Quotient.mk (keelIdeal n))⟩
    have hone : ∀ w, ∃ v : H n l, w = one ⊗ₜ[ℚ] v := by
      intro w
      induction w with
      | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
      | add x y hx hy =>
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨u, rfl⟩ := hy
        exact ⟨v + u, (TensorProduct.tmul_add _ _ _).symm⟩
      | tmul x y =>
        obtain ⟨x, p, hp, rfl⟩ := x
        have hp0 : p = C (coeff 0 p) :=
          totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (IsHomogeneous.totalDegree_le hp))
        refine ⟨coeff 0 p • y, ?_⟩
        rw [← TensorProduct.smul_tmul]
        congr 1
        apply Subtype.ext
        change Ideal.Quotient.mk (keelIdeal n) p = coeff 0 p • (1 : KeelRing n)
        conv_lhs => rw [hp0]
        rw [← Algebra.algebraMap_eq_smul_one]
        rfl
    intro x y hxy
    obtain ⟨u, rfl⟩ := hone x
    obtain ⟨v, rfl⟩ := hone y
    have h1 := congrArg Subtype.val hxy
    rw [hc0, hc0] at h1
    have h2 : (u : KeelRing n) = v := by simpa [one] using h1
    rw [Subtype.ext h2]
  refine ⟨s ∘ₗ c0, si.comp hinj, fun σ w => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ec0, ← hrl, se, ha]

/-- Duality transports an embedding, exchanging the two factors. -/
theorem emb_dual (h1 : H1) (n : ℕ) (hn : 3 ≤ n) (i l j k i' l' j' k' : ℕ)
    (hi : l + i' = n - 3) (hl : i + l' = n - 3) (hj : k + j' = n - 3) (hk : j + k' = n - 3)
    (hf : ∃ f : H n i' ⊗[ℚ] H n l' →ₗ[ℚ] H n j' ⊗[ℚ] H n k', Function.Injective f ∧
      ∀ σ w, f (TensorProduct.map (actH σ i') (actH σ l') w) =
        TensorProduct.map (actH σ j') (actH σ k') (f w)) :
    ∃ f : H n i ⊗[ℚ] H n l →ₗ[ℚ] H n j ⊗[ℚ] H n k, Function.Injective f ∧
      ∀ σ w, f (TensorProduct.map (actH σ i) (actH σ l) w) =
        TensorProduct.map (actH σ j) (actH σ k) (f w) := by
  obtain ⟨f, fi, fe⟩ := hf
  obtain ⟨a, ha⟩ := h1 n hn l i' hi
  obtain ⟨b, hb⟩ := h1 n hn i l' hl
  obtain ⟨c, hc⟩ := h1 n hn j' k (by omega)
  obtain ⟨d, hd⟩ := h1 n hn k' j (by omega)
  let p := (TensorProduct.comm ℚ (H n i) (H n l)).trans (TensorProduct.congr a b)
  let q := (TensorProduct.congr c d).trans (TensorProduct.comm ℚ (H n k) (H n j))
  have hp : ∀ σ w, p (TensorProduct.map (actH σ i) (actH σ l) w) =
      TensorProduct.map (actH σ i') (actH σ l') (p w) := by
    intro σ w
    induction w with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [p, ha, hb]
  have hq : ∀ σ w, q (TensorProduct.map (actH σ j') (actH σ k') w) =
      TensorProduct.map (actH σ j) (actH σ k) (q w) := by
    intro σ w
    induction w with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [q, hc, hd]
  refine ⟨q.toLinearMap ∘ₗ f ∘ₗ p.toLinearMap,
    q.injective.comp (fi.comp p.injective), fun σ w => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hp, fe, hq]

/-- Above the middle degree, duality and `H2` embed `V_l` in `V_{l-1}`. -/
theorem down (h1 : H1) (h2 : H2) (n : ℕ) (hn : 3 ≤ n) (l m : ℕ) (hm : m + 1 = l)
    (hl : l ≤ n - 3) (hmid : n - 3 < 2 * l) :
    ∃ f : H n l →ₗ[ℚ] H n m, Function.Injective f ∧
      ∀ σ x, f (actH σ l x) = actH σ m (f x) := by
  obtain ⟨a, ha⟩ := h1 n hn l (n - 3 - l) (by omega)
  obtain ⟨g, gi, hg⟩ := h2 n hn (n - 3 - l) (by omega)
  obtain ⟨b, hb⟩ := h1 n hn (n - 3 - l + 1) m (by omega)
  refine ⟨b.toLinearMap ∘ₗ g ∘ₗ a.toLinearMap,
    b.injective.comp (gi.comp a.injective), fun σ x => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ha, hg, hb]

/-- One adjacent step, in the whole range. -/
theorem emb_step (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 3 ≤ n) (i l : ℕ)
    (hil : i + 2 ≤ l) (hl : l ≤ n - 3) :
    ∃ f : H n i ⊗[ℚ] H n l →ₗ[ℚ] H n (i + 1) ⊗[ℚ] H n (l - 1), Function.Injective f ∧
      ∀ σ w, f (TensorProduct.map (actH σ i) (actH σ l) w) =
        TensorProduct.map (actH σ (i + 1)) (actH σ (l - 1)) (f w) := by
  have low : ∀ i l : ℕ, i + 2 ≤ l → 2 * l ≤ n - 3 →
      ∃ f : H n i ⊗[ℚ] H n l →ₗ[ℚ] H n (i + 1) ⊗[ℚ] H n (l - 1), Function.Injective f ∧
        ∀ σ w, f (TensorProduct.map (actH σ i) (actH σ l) w) =
          TensorProduct.map (actH σ (i + 1)) (actH σ (l - 1)) (f w) := by
    intro i l hil hs
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact emb_zero n l (0 + 1) (l - 1) (by omega)
    · obtain ⟨f, fi, fe⟩ := h3 n i l hi hil hs
      exact ⟨f, fi, fun σ w => LinearMap.congr_fun (fe σ) w⟩
  by_cases hs : 2 * l ≤ n - 3
  · exact low i l hil hs
  by_cases ht : 2 * i + 1 ≤ n - 3
  · obtain ⟨f, fi, fe⟩ := h2 n hn i ht
    obtain ⟨g, gi, ge⟩ := down h1 h2 n hn l (l - 1) (by omega) hl (by omega)
    refine ⟨TensorProduct.map f g, TensorProduct.map_injective_of_flat_flat _ _ fi gi,
      fun σ w => ?_⟩
    induction w with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [TensorProduct.map_tmul, fe, ge]
  · exact emb_dual h1 n hn i l (i + 1) (l - 1) (n - 3 - l) (n - 3 - i) (n - 3 - l + 1)
      (n - 3 - i - 1) (by omega) (by omega) (by omega) (by omega)
      (low (n - 3 - l) (n - 3 - i) (by omega) (by omega))

theorem emb_chain (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 3 ≤ n) (t : ℕ) :
    ∀ i j k l : ℕ, i + t = j → j ≤ k → k + t = l → l ≤ n - 3 →
    ∃ f : H n i ⊗[ℚ] H n l →ₗ[ℚ] H n j ⊗[ℚ] H n k, Function.Injective f ∧
      ∀ σ w, f (TensorProduct.map (actH σ i) (actH σ l) w) =
        TensorProduct.map (actH σ j) (actH σ k) (f w) := by
  induction t with
  | zero =>
    rintro i j k l rfl _ rfl _
    exact ⟨LinearMap.id, Function.injective_id, fun _ _ => rfl⟩
  | succ t ih =>
    intro i j k l hij hjk hkl hl
    obtain ⟨f, fi, fe⟩ := emb_step h1 h2 h3 n hn i l (by omega) hl
    obtain ⟨g, gi, ge⟩ := ih (i + 1) j k (l - 1) (by omega) hjk (by omega) (by omega)
    exact ⟨g ∘ₗ f, gi.comp fi, fun σ w => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, fe, ge]⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2408_10728.main := by
  intro h1 h2 h3 n hn i j k l hij hjk hkl hsum hl
  obtain ⟨f, fi, fe⟩ := emb_chain h1 h2 h3 n hn (j - i) i j k l (by omega) hjk (by omega) hl
  exact ⟨f, fi, fun σ => LinearMap.ext (fe σ)⟩

end OMA.R_arxiv_2408_10728_R2
