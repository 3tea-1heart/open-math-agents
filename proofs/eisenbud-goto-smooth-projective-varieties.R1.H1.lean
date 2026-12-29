import OMAReductions.R_eisenbud_goto_smooth_projective_varieties_R1

-- Credit: @bigdegenenergy

namespace PlaneCech

open OMA.S_eisenbud_goto_smooth_projective_varieties MvPolynomial

private abbrev S := Coord 2
private abbrev K := Frac 2
private abbrev E := Fin 3 →₀ ℕ
private abbrev Face (p : ℕ) := Fin p ↪o Fin 3
private noncomputable abbrev A : S →+* K := algebraMap S K

private noncomputable def expo {p : ℕ} (s : Face p) (m : ℕ) : E :=
  ∑ j, Finsupp.single (s j) m

private theorem expo_apply {p : ℕ} (s : Face p) (m : ℕ) (j : Fin 3) :
    expo s m j = if j ∈ Set.range s then m else 0 := by
  simp only [expo, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    simp
  · exact Finset.sum_eq_zero fun b _ => if_neg fun he => h ⟨b, he⟩

private theorem expo_degree {p : ℕ} (s : Face p) (m : ℕ) : (expo s m).degree = p * m := by
  simp [expo]

private def topFace : Face 3 := RelEmbedding.refl _
private noncomputable def full (m : ℕ) : E := expo topFace m
private noncomputable def pad {p : ℕ} (s : Face p) (m : ℕ) : E := full m - expo s m

private theorem full_apply (m : ℕ) (j : Fin 3) : full m j = m :=
  (expo_apply topFace m j).trans (if_pos ⟨j, rfl⟩)

private theorem pad_apply {p : ℕ} (s : Face p) (m : ℕ) (j : Fin 3) :
    pad s m j = if j ∈ Set.range s then 0 else m := by
  change full m j - expo s m j = _
  rw [full_apply, expo_apply]
  split <;> simp_all

private theorem pad_add {p : ℕ} (s : Face p) (m : ℕ) : pad s m + expo s m = full m := by
  ext j
  simp only [Finsupp.add_apply, pad_apply, expo_apply, full_apply]
  split <;> simp_all

private theorem pad_degree {p : ℕ} (s : Face p) (m : ℕ) :
    (pad s m).degree + p * m = 3 * m := by
  rw [← expo_degree s m, ← map_add, pad_add, full, expo_degree]

private theorem coord_pow {p : ℕ} (s : Face p) (m : ℕ) :
    coordProd s ^ m = (monomial (expo s m) 1 : S) := by
  rw [coordProd, ← Finset.prod_pow, expo, monomial_sum_one]
  simp only [X_pow_eq_monomial]

private noncomputable def denom (m : ℕ) : S := monomial (full m) 1

private theorem denom_eq {p : ℕ} (s : Face p) (m : ℕ) :
    monomial (pad s m) 1 * coordProd s ^ m = denom m := by
  rw [coord_pow, monomial_mul, pad_add, one_mul, denom]

private theorem coord_hom {p : ℕ} (s : Face p) (m : ℕ) :
    (coordProd s ^ m).IsHomogeneous (p * m) := by
  rw [coord_pow]
  exact isHomogeneous_monomial _ (expo_degree s m)

private theorem hom_of_coeff {P : S} {q : ℕ}
    (h : ∀ e : E, e.degree ≠ q → coeff e P = 0) : P.IsHomogeneous q := by
  intro e he
  by_contra hn
  exact he (h e (by rwa [Finsupp.degree_eq_weight_one]))

private theorem hom_factor {f g : S} {d q : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (h : (f * g).IsHomogeneous (d + q)) : g.IsHomogeneous q := by
  have proj (t : ℕ) : homogeneousComponent (d + t) (f * g) = f * homogeneousComponent t g := by
    conv_lhs => rw [g.as_sum, Finset.mul_sum, map_sum]
    rw [homogeneousComponent_apply, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    rw [homogeneousComponent_of_mem (hf.mul (isHomogeneous_monomial (coeff e g) rfl))]
    by_cases ht : e.degree = t <;> simp [ht, eq_comm (a := t)]
  refine hom_of_coeff fun e he => ?_
  have hz := proj e.degree
  rw [homogeneousComponent_of_mem h, if_neg (by omega), zero_eq_mul] at hz
  simpa [coeff_homogeneousComponent] using congrArg (coeff e) (hz.resolve_left hf0)

private def Bound {p : ℕ} (s : Face p) (m : ℕ) (P : S) : Prop :=
  ∀ (e : E) (j : Fin 3), j ∉ Set.range s → e j < m → coeff e P = 0

private theorem bound_mul {p : ℕ} (s : Face p) (m : ℕ) (P : S) :
    Bound s m (monomial (pad s m) 1 * P) := by
  intro e j hj hlt
  rw [coeff_monomial_mul', if_neg]
  intro h
  have := h j
  rw [pad_apply, if_neg hj] at this
  omega

private noncomputable def lift (f : S) (m : ℕ) (P : S) : K := A P * (A f / A (denom m))

private theorem map_ne {P : S} (h : P ≠ 0) : A P ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.1 h

private theorem mon_ne (e : E) : (monomial e (1 : ℂ) : S) ≠ 0 := by simp

private theorem lift_inj {f : S} (hf : f ≠ 0) (m : ℕ) : Function.Injective (lift f m) :=
  fun _ _ h => IsFractionRing.injective S K
    (mul_right_cancel₀ (div_ne_zero (map_ne hf) (map_ne (mon_ne _))) h)

private theorem lift_cancel {p : ℕ} (s : Face p) (m : ℕ) (f Q : S) :
    lift f m (monomial (pad s m) 1 * Q) * A (coordProd s) ^ m = A (f * Q) := by
  rw [lift, mul_div_assoc', div_mul_eq_mul_div,
    div_eq_iff (map_ne (mon_ne _) : A (denom m) ≠ 0), ← denom_eq s m]
  simp only [map_mul, map_pow]
  ring

private theorem lift_sections {p m i d : ℕ} (s : Face p) (f P : S) (hf : f.IsHomogeneous d)
    (hm : i ≤ p * m) (hP : P.IsHomogeneous (3 * m - i)) (hB : Bound s m P) :
    lift f m P ∈ twistedSections (Ideal.span {f}) ((d : ℤ) - i) s := by
  have hdeg := pad_degree s m
  have hPQ : monomial (pad s m) 1 * P.divMonomial (pad s m) = P := by
    ext e
    rw [coeff_monomial_mul']
    split_ifs with he
    · rw [one_mul, coeff_divMonomial, add_tsub_cancel_of_le he]
    · obtain ⟨j, hj⟩ := not_forall.1 he
      rw [pad_apply] at hj
      split_ifs at hj with h
      · omega
      · exact (hB e j h (by omega)).symm
  refine ⟨m, d + (p * m - i), f * P.divMonomial (pad s m), Ideal.mem_span_singleton.mpr ⟨_, rfl⟩,
    hf.mul (hom_of_coeff fun e he => ?_), (by push_cast [Nat.cast_sub hm]; ring), ?_⟩
  · rw [coeff_divMonomial]
    apply hP.coeff_eq_zero
    rw [map_add]
    omega
  · rw [← lift_cancel s m, hPQ]

private theorem clear_cochain {p i d : ℕ} (hp : 1 ≤ p) (f : S) (hf : f.IsHomogeneous d)
    (hf0 : f ≠ 0) (z : Face p → K)
    (hz : ∀ s, z s ∈ twistedSections (Ideal.span {f}) ((d : ℤ) - i) s) :
    ∃ (m : ℕ) (P : Face p → S), i ≤ m ∧
    (∀ s, (P s).IsHomogeneous (3 * m - i)) ∧ (∀ s, Bound s m (P s)) ∧
    (∀ s, lift f m (P s) = z s) := by
  choose a e g hg hgh he hz using hz
  let m := i + Finset.univ.sup a
  have hpm : i ≤ p * m := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left m hp)
  have key (s : Face p) :
      ∃ P : S, P.IsHomogeneous (3 * m - i) ∧ Bound s m P ∧ lift f m P = z s := by
    have ha : a s ≤ m := (Finset.le_sup (f := a) (Finset.mem_univ s)).trans (Nat.le_add_left ..)
    obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton.mp (hg s)
    let Q := g' * coordProd s ^ (m - a s)
    have hQ : Q.IsHomogeneous (p * m - i) := hom_factor hf hf0 (by
      have h := (hgh s).mul (coord_hom s (m - a s))
      rwa [hg', mul_assoc, (by zify [ha, hpm]; linear_combination he s :
        e s + p * (m - a s) = d + (p * m - i))] at h)
    refine ⟨monomial (pad s m) 1 * Q, ?_, bound_mul s m Q, ?_⟩
    · have := pad_degree s m
      convert (isHomogeneous_monomial (1 : ℂ) (rfl : (pad s m).degree = _)).mul hQ using 1
      omega
    · apply mul_right_cancel₀ (by rw [← map_pow, coord_pow]; exact map_ne (mon_ne _) :
        A (coordProd s) ^ m ≠ 0)
      rw [lift_cancel, ← Nat.add_sub_of_le ha, pow_add, ← mul_assoc (z s), hz s, hg']
      simp [Q, mul_assoc]
  choose P hPh hPb hPz using key
  exact ⟨m, P, Nat.le_add_right .., hPh, hPb, hPz⟩

private noncomputable def delta {p : ℕ} (b : Face p → S) : Face (p + 1) → S :=
  fun s => ∑ j : Fin (p + 1), (-1) ^ (j : ℕ) * b ((Fin.succAboveOrderEmb j).trans s)

private theorem lift_delta {p : ℕ} (f : S) (m : ℕ) (b : Face p → S) (s : Face (p+1)) :
    cechDifferential (fun t => lift f m (b t)) s = lift f m (delta b s) := by
  simp [cechDifferential, lift, delta, Finset.sum_mul, mul_assoc]

private abbrev edge (j : Fin 3) : Face 2 := Fin.succAboveOrderEmb j

private theorem edge_surj (s : Face 2) : ∃ j, edge j = s := by
  have h := s.strictMono (show (0 : Fin 2) < 1 by decide)
  generalize h0 : s 0 = a at h
  generalize h1 : s 1 = b at h
  refine ⟨-(a + b), DFunLike.ext _ _ fun j => ?_⟩
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    first | exact h0.symm | exact h1.symm | (exfalso; revert h; decide)

private theorem delta_top (b : Face 2 → S) :
    delta b topFace = b (edge 0) - b (edge 1) + b (edge 2) := by
  simp [delta, Fin.sum_univ_three, topFace, sub_eq_add_neg]

private theorem delta_edge (b : Fin 3 → S) (s : Face 2) :
    delta (fun t : Face 1 => b (t 0)) s = b (s 1) - b (s 0) := by
  simp [delta, Fin.sum_univ_two, sub_eq_add_neg]

private noncomputable def mask (B : E → Prop) (P : S) : S := by
  classical
  exact ⟨(AddMonoidAlgebra.coeff P).filter B⟩

private theorem coeff_mask (B : E → Prop) (P : S) (e : E) :
    coeff e (mask B P) = @ite ℂ (B e) (Classical.propDecidable _) (coeff e P) 0 := rfl

-- Split the polynomial complex by Laurent exponent, using the first eligible
-- vertex as the anchor for the coefficient in that exponent.
private theorem exact_one (m q : ℕ) (P : Face 2 → S)
    (hP : ∀ s, (P s).IsHomogeneous q) (hB : ∀ s, Bound s m (P s))
    (hc : delta P topFace = 0) :
    ∃ T : Face 1 → S, (∀ s, (T s).IsHomogeneous q) ∧ (∀ s, Bound s m (T s)) ∧ delta T = P := by
  classical
  let lo (j : Fin 3) (e : E) := e j < m
  let B0 : E → Prop := fun e => ¬ lo 0 e
  let B1 : E → Prop := fun e => lo 0 e ∧ ¬ lo 1 e
  let B2 : E → Prop := fun e => lo 0 e ∧ lo 1 e
  let U := -mask B1 (P (edge 2)) - mask B2 (P (edge 1))
  let V := mask B0 (P (edge 2)) - mask B2 (P (edge 0))
  let W := mask B0 (P (edge 1)) + mask B1 (P (edge 0))
  let v : Fin 3 → S := ![U, V, W]
  have hrel : P (edge 0) - P (edge 1) + P (edge 2) = 0 := (delta_top P).symm.trans hc
  have hz (e : E) (j : Fin 3) (hj : lo j e) : coeff e (P (edge j)) = 0 :=
    hB _ e j (fun ⟨a, h⟩ => Fin.succAbove_ne j a h) hj
  have hvh (j : Fin 3) : (v j).IsHomogeneous q := hom_of_coeff fun e he => by
    fin_cases j <;> simp [v, U, V, W, coeff_mask, (hP _).coeff_eq_zero he]
  have hvb (k j : Fin 3) (e : E) (hjk : j ≠ k) (hj : lo j e) : coeff e (v k) = 0 := by
    fin_cases k <;> fin_cases j <;> try contradiction
    all_goals
      by_cases h0 : lo 0 e <;> by_cases h1 : lo 1 e <;> by_cases h2 : lo 2 e <;>
        simp_all [v, U, V, W, B0, B1, B2, coeff_mask, coeff_add, coeff_sub, coeff_neg]
  have hvd : V - U = P (edge 2) ∧ W - U = P (edge 1) ∧ W - V = P (edge 0) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext e
    all_goals
      have h := congrArg (coeff e) hrel
      simp only [coeff_add, coeff_sub, coeff_zero] at h
      by_cases h0 : lo 0 e <;> by_cases h1 : lo 1 e <;>
        simp [U, V, W, coeff_add, coeff_sub, coeff_neg, coeff_mask, B0, B1, B2, h0, h1] <;>
        first | (linear_combination (norm := ring) h; done) | linear_combination (norm := ring) -h
  refine ⟨fun s => v (s 0), fun s => hvh (s 0),
    fun s e j hj hjm => hvb (s 0) j e (fun h => hj ⟨0, h.symm⟩) hjm, ?_⟩
  funext s
  rw [delta_edge]
  obtain ⟨j, rfl⟩ := edge_surj s
  fin_cases j
  exacts [hvd.2.2, hvd.2.1, hvd.1]

private theorem exact_two (m : ℕ) (P : Face 3 → S)
    (hP : ∀ s, (P s).IsHomogeneous (3 * m - 2)) :
    ∃ T : Face 2 → S, (∀ s, (T s).IsHomogeneous (3 * m - 2)) ∧
      (∀ s, Bound s m (T s)) ∧ delta T = P := by
  classical
  let lo (j : Fin 3) (e : E) := e j < m
  let B0 : E → Prop := fun e => ¬ lo 0 e
  let B1 : E → Prop := fun e => lo 0 e ∧ ¬ lo 1 e
  let B2 : E → Prop := fun e => lo 0 e ∧ lo 1 e ∧ ¬ lo 2 e
  let F := P topFace
  let v : Fin 3 → S := ![mask B0 F, -mask B1 F, mask B2 F]
  have hvh (j : Fin 3) : (v j).IsHomogeneous (3 * m - 2) := hom_of_coeff fun e he => by
    fin_cases j <;> simp [v, F, coeff_mask, (hP _).coeff_eq_zero he]
  have hvb (j : Fin 3) (e : E) (hj : lo j e) : coeff e (v j) = 0 := by
    fin_cases j <;> simp_all [v, B0, B1, B2, coeff_mask]
  refine ⟨fun s => v (-(s 0 + s 1)), fun s => hvh _, fun s e j hj hlt => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := edge_surj s
    fin_cases k <;> simp at hj <;> subst hj <;> exact hvb _ _ hlt
  funext s
  rw [(DFunLike.coe_injective s.strictMono.eq_id : s = topFace), delta_top]
  change mask B0 F - (-mask B1 F) + mask B2 F = F
  ext e
  by_cases h0 : lo 0 e <;> by_cases h1 : lo 1 e <;> by_cases h2 : lo 2 e <;>
    simp [coeff_mask, B0, B1, B2, h0, h1, h2]
  exact ((hP topFace).coeff_eq_zero (by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    dsimp only [lo] at h0 h1 h2
    omega)).symm

private theorem plane_vanish (f : S) (d i : ℕ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (hi : 1 ≤ i) : CohomologyVanishes (Ideal.span {f}) ((d : ℤ) - i) i := by
  intro c hc hdc
  by_cases hsmall : i ≤ 2
  · obtain ⟨m, P, hm, hP, hB, hLift⟩ := clear_cochain (p := i + 1) (by omega) f hf hf0 c hc
    obtain ⟨T, hT, hTB, hδ⟩ : ∃ T : Face i → S, (∀ s, (T s).IsHomogeneous (3 * m - i)) ∧
        (∀ s, Bound s m (T s)) ∧ delta T = P := by
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · exact exact_one m _ P hP hB
          (lift_inj hf0 m (by rw [← lift_delta, funext hLift, congrFun hdc]; simp [lift]))
      · exact exact_two m P hP
    exact ⟨fun s => lift f m (T s),
      fun s => lift_sections s f _ hf (hm.trans (Nat.le_mul_of_pos_left m hi)) (hT s) (hTB s),
      funext fun s => by rw [lift_delta, hδ, hLift]⟩
  · exact ⟨0, fun s => ⟨1, d, 0, Ideal.zero_mem _, isHomogeneous_zero _ _ _, by simp, by simp⟩,
      funext fun s => absurd (Fin.le_of_embedding s.toEmbedding) (by omega)⟩

end PlaneCech

theorem OMA.solution : OMA.R_eisenbud_goto_smooth_projective_varieties_R1.H1 := by
  rintro I d - - - - - - ⟨f, hf0, hf, rfl⟩ i hi
  exact PlaneCech.plane_vanish f d i hf hf0 hi
