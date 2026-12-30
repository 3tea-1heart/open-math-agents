import OMAStatements.S_mo_236223

namespace OMA_Helpers

open OMA.S_mo_236223 Set Function

noncomputable section

variable {X I : Type*} [TopologicalSpace X] [LinearOrder I]

abbrev Δ (m : ℕ) := stdSimplex ℝ (Fin m)

def fs {h k m : ℕ} (e : h + k = m) : Fin h ⊕ Fin k ≃ Fin m :=
  finSumFinEquiv.trans (finCongr e)

lemma norm_mem {k : ℕ} (v : Fin k → ℝ) (hv : 0 ≤ v) (hn : ∑ j, v j ≠ 0) :
    (∑ j, v j)⁻¹ • v ∈ stdSimplex ℝ (Fin k) :=
  ⟨fun j => mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun j _ => hv j)) (hv j),
    by simp [← Finset.mul_sum, inv_mul_cancel₀ hn]⟩

lemma cone {k : ℕ} (v : Fin k → ℝ) (hv : 0 ≤ v) :
    v = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ ∃ w : Δ k, v = c • w.val :=
  (eq_or_ne (∑ j, v j) 0).imp (Fintype.sum_eq_zero_iff_of_nonneg hv).1 fun hn =>
    ⟨_, Finset.sum_nonneg fun j _ => hv j, ⟨_, norm_mem v hv hn⟩, (smul_inv_smul₀ hn v).symm⟩

def tail {k : ℕ} (ρ : PartitionOfUnity I X) (s : C(Δ k, X)) (v : Fin k → ℝ) (i : I) : ℝ :=
  (∑ j, v j) * extend Subtype.val (fun w : Δ k => ρ i (s w)) 0 ((∑ j, v j)⁻¹ • v)

lemma tail_smul {k : ℕ} (ρ : PartitionOfUnity I X) (s : C(Δ k, X)) (c : ℝ) (w : Δ k) (i : I) :
    tail ρ s (c • w.val) i = c * ρ i (s w) := by
  have h : ∑ j, (c • w.val) j = c := by simp [← Finset.mul_sum, w.2.2]
  rw [tail, h]
  obtain rfl | hc := eq_or_ne c 0
  · simp
  · rw [inv_smul_smul₀ hc, Subtype.val_injective.extend_apply]

lemma continuous_tail {Z : Type*} [TopologicalSpace Z] {k : ℕ} (ρ : PartitionOfUnity I X)
    (s : C(Δ k, X)) (v : Z → Fin k → ℝ) (hv : ∀ z, 0 ≤ v z) (hc : Continuous v) (i : I) :
    Continuous fun z => tail ρ s (v z) i := by
  have hm : Continuous fun z => ∑ j, v z j := by fun_prop
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : ∑ j, v z j = 0
  · have h : ∀ y, 0 ≤ tail ρ s (v y) i ∧ tail ρ s (v y) i ≤ ∑ j, v y j := fun y => by
      obtain h0 | ⟨c, hc0, w, h0⟩ := cone _ (hv y)
      · simp [tail, h0]
      · rw [h0, tail_smul]
        simpa [← Finset.mul_sum, w.2.2] using
          ⟨mul_nonneg hc0 (ρ.nonneg _ _), mul_le_of_le_one_right hc0 (ρ.le_one _ _)⟩
    rw [ContinuousAt, show tail ρ s (v z) i = 0 by simp [tail, hz]]
    exact squeeze_zero (fun y => (h y).1) (fun y => (h y).2) (hz ▸ hm.continuousAt)
  · refine ((isOpen_ne_fun hm continuous_const).isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := ⟨z, hz⟩)).1 (Continuous.continuousAt ?_)
    have hm' : Continuous fun y : {y | ∑ j, v y j ≠ 0} => ∑ j, v y j :=
      hm.comp continuous_subtype_val
    refine (hm'.mul ((ρ i).continuous.comp (s.continuous.comp (((hm'.inv₀ fun y => y.2).smul
      (hc.comp continuous_subtype_val)).subtype_mk fun y => norm_mem _ (hv y) y.2)))).congr
      fun y => ?_
    change (∑ j, v y j) * ρ i (s ⟨_, norm_mem _ (hv y) y.2⟩) = tail ρ s (v y) i
    exact (congr_arg (_ * ·) (Subtype.val_injective.extend_apply (fun w : Δ k => ρ i (s w)) 0
      ⟨_, norm_mem _ (hv y) y.2⟩)).symm

def joinWeights {h k m : ℕ} (e : h + k = m) (ρ : PartitionOfUnity I X) (t : Fin h → I)
    (s : C(Δ k, X)) (z : Δ m) : I → ℝ :=
  fun i => (∑ j with t j = i, z.val (fs e (.inl j))) +
    tail ρ s (fun j => z.val (fs e (.inr j))) i

lemma join_data {h k m : ℕ} (e : h + k = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin h → I) (s : C(Δ k, X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j)) :
    ∃ F : Finset I, ∀ z : Δ m, barycentric U (joinWeights e ρ t s z) ∧
      support (joinWeights e ρ t s z) ⊆ (F : Set I) := by
  have hK := ρ.locallyFinite.finite_nonempty_inter_compact (isCompact_range s.continuous)
  obtain ⟨F, htF, hsF⟩ : ∃ F : Finset I, (∀ j, t j ∈ F) ∧ ∀ i y, ρ i (s y) ≠ 0 → i ∈ F :=
    ⟨Finset.univ.image t ∪ hK.toFinset,
      fun j => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      fun i y hi => Finset.mem_union_right _ (hK.mem_toFinset.2 ⟨s y, hi, mem_range_self y⟩)⟩
  refine ⟨F, fun z => ?_⟩
  have hsum : (∑ j, z.val (fs e (.inl j))) + ∑ j, z.val (fs e (.inr j)) = 1 := by
    rw [← z.2.2, ← (fs e).sum_comp, Fintype.sum_sum_type]
  have hv : (0 : Fin k → ℝ) ≤ fun j => z.val (fs e (.inr j)) := fun _ => z.2.1 _
  unfold joinWeights
  generalize (fun j => z.val (fs e (.inr j))) = v at hv hsum ⊢
  obtain ⟨x, h1, h2, h3, h4⟩ : ∃ x, (∀ j, x ∈ U (t j)) ∧
      (∀ i, tail ρ s v i ≠ 0 → x ∈ U i ∧ i ∈ F) ∧ (∀ i, 0 ≤ tail ρ s v i) ∧
      ∑ i ∈ F, tail ρ s v i = ∑ j, v j := by
    obtain rfl | ⟨c, hc, w, rfl⟩ := cone v hv
    · exact hx.imp fun x hx => ⟨hx, by simp [tail]⟩
    · refine ⟨s w, hs w, fun i hi => ?_, fun i => ?_, ?_⟩
      · rw [tail_smul] at hi
        exact ⟨hρ i (subset_closure (right_ne_zero_of_mul hi)),
          hsF i w (right_ne_zero_of_mul hi)⟩
      · rw [tail_smul]
        exact mul_nonneg hc (ρ.nonneg _ _)
      · simp only [tail_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [← finsum_eq_sum_of_support_subset _ fun i => hsF i w, ρ.sum_eq_one (mem_univ _),
          w.2.2]
  have key : ∀ i, (∑ j with t j = i, z.val (fs e (.inl j))) + tail ρ s v i ≠ 0 →
      x ∈ U i ∧ i ∈ F := fun i hi => by
    by_cases ht : tail ρ s v i = 0
    · rw [ht, add_zero] at hi
      obtain ⟨j, hj, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      obtain rfl := (Finset.mem_filter.1 hj).2
      exact ⟨h1 j, htF j⟩
    · exact h2 i ht
  refine ⟨⟨fun i => add_nonneg (Finset.sum_nonneg fun _ _ => z.2.1 _) (h3 i),
    ⟨F, fun i hi => (key i hi).2, ?_⟩, x, fun i hi => (key i hi).1⟩, fun i hi => (key i hi).2⟩
  rw [Finset.sum_add_distrib, h4, Finset.sum_fiberwise_of_maps_to fun j _ => htF j, hsum]

def join {h k m : ℕ} (e : h + k = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin h → I) (s : C(Δ k, X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j)) :
    C(Δ m, Nerve U) := by
  choose F hF using join_data e ρ hρ t s hx hs
  refine ⟨fun z => chartInclusion U F ⟨_, hF z⟩,
    (chartContinuous U F).comp ((continuous_pi fun i => ?_).subtype_mk _)⟩
  have hz (l : Fin m) : Continuous fun z : Δ m => z.val l :=
    (continuous_apply l).comp continuous_subtype_val
  exact (continuous_finsetSum _ fun _ _ => hz _).add
    (continuous_tail ρ s _ (fun z _ => z.2.1 _) (continuous_pi fun _ => hz _) i)

lemma join_map {h k m h' k' m' : ℕ} {e : h + k = m} {e' : h' + k' = m'}
    {U : I → Set X} {ρ : PartitionOfUnity I X} {hρ : ρ.IsSubordinate U}
    {t : Fin h → I} {s : C(Δ k, X)} {hx hs} {f : Fin m' → Fin m} {g : Fin h' → Fin h}
    {g' : Fin k' → Fin k} {s' : C(Δ k', X)}
    (hf : ∀ a, f (fs e' a) = fs e (Sum.map g g' a)) (hg : ∀ z, s (stdSimplex.map g' z) = s' z) :
    (join e ρ hρ t s hx hs).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ =
      join e' ρ hρ (t ∘ g) s' (hx.imp fun _ hy l => hy (g l)) fun z l => hg z ▸ hs _ (g l) := by
  refine ContinuousMap.ext fun z => Subtype.ext <| funext fun i => ?_
  have h1 : (fun j => (stdSimplex.map f z).val (fs e (.inl j))) =
      FunOnFinite.linearMap ℝ ℝ g fun j => z.val (fs e' (.inl j)) := by
    funext j
    change FunOnFinite.linearMap ℝ ℝ f z.val _ = _
    simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, ← (fs e').sum_comp, hf]
  have h2 : (fun j => (stdSimplex.map f z).val (fs e (.inr j))) =
      FunOnFinite.linearMap ℝ ℝ g' fun j => z.val (fs e' (.inr j)) := by
    funext j
    change FunOnFinite.linearMap ℝ ℝ f z.val _ = _
    simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, ← (fs e').sum_comp, hf]
  change joinWeights e ρ t s (stdSimplex.map f z) i = joinWeights e' ρ (t ∘ g) s' z i
  simp only [joinWeights]
  rw [h1, h2]
  congr 1
  · simp [FunOnFinite.linearMap_apply_apply, Finset.sum_fiberwise_eq_sum_filter]
  · obtain h0 | ⟨c, -, w, h0⟩ := cone (fun j => z.val (fs e' (.inr j))) fun _ => z.2.1 _
    · simp [tail, h0]
    · rw [h0, map_smul]
      exact (tail_smul ρ s c (stdSimplex.map g' w) i).trans (by rw [hg, tail_smul])

lemma face_l {h k m : ℕ} (e : h + 1 + k = m + 1) (e' : h + k = m) (j : Fin (h + 1)) (a) :
    (fs e (.inl j)).succAbove (fs e' a) = fs e (Sum.map j.succAbove id a) := by
  obtain l | l := a <;> ext <;> simp [fs, Fin.succAbove, Fin.lt_def, apply_ite Fin.val] <;>
    (try split_ifs) <;> omega

lemma face_r {h k m : ℕ} (e : h + (k + 1) = m + 1) (e' : h + k = m) (j : Fin (k + 1)) (a) :
    (fs e (.inr j)).succAbove (fs e' a) = fs e (Sum.map id j.succAbove a) := by
  obtain l | l := a <;> ext <;> simp [fs, Fin.succAbove, Fin.lt_def, apply_ite Fin.val] <;>
    (try split_ifs) <;> omega

variable {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)

def mixed {p q n : ℕ} (h : p + q + 1 = n) (t : Tuple I p) (x : intersection U t)
    (s : SimplexIn (intersection U t) q) : SingularSimplex (Nerve U) n :=
  join (h := p + 1) (k := q + 1) (m := n + 1) (by omega) ρ hρ t s.val ⟨_, x.2⟩ s.2

lemma left_succ {p q n : ℕ} (e : p + 1 + 1 + (q + 1) = n + 2) (h : p + q + 1 = n)
    (t : Tuple I (p + 1)) (x : intersection U t) (s : SimplexIn (intersection U t) q) (j) :
    (mixed ρ hρ (by omega : p + 1 + q + 1 = n + 1) t x s).comp (simplexFace (fs e (.inl j))) =
      mixed ρ hρ h (deleteVertex t j) ⟨x.val, intersectionSubset U t j x.2⟩
        (enlarge (intersectionSubset U t j) s) :=
  join_map (face_l _ (by omega) j) fun _ => congr_arg _ (stdSimplex.map_id_apply _)

lemma right_succ {p q n : ℕ} (e : p + 1 + (q + 1 + 1) = n + 2) (h : p + q + 1 = n)
    (t : Tuple I p) (x : intersection U t) (s : SimplexIn (intersection U t) (q + 1)) (j) :
    (mixed ρ hρ (by omega : p + (q + 1) + 1 = n + 1) t x s).comp (simplexFace (fs e (.inr j))) =
      mixed ρ hρ h t x (faceIn s j) :=
  join_map (face_r _ (by omega) j) fun _ => rfl

lemma left_zero {q : ℕ} (e : 0 + 1 + (q + 1) = q + 2) (t : Tuple I 0)
    (x : intersection U t) (s : SimplexIn (intersection U t) q) (j) :
    (mixed ρ hρ (by omega : 0 + q + 1 = q + 1) t x s).comp (simplexFace (fs e (.inl j))) =
      (nerveMap U ρ hρ).comp s.val := by
  have e' : 0 + (q + 1) = q + 1 := by omega
  refine (join_map (face_l _ e' j) fun _ => congr_arg _ (stdSimplex.map_id_apply _)).trans
    (ContinuousMap.ext fun z => Subtype.ext <| funext fun i => ?_)
  have hv : (fun j => z.val (fs e' (.inr j))) = z.val :=
    funext fun j => congr_arg z.val (Fin.ext (Nat.zero_add _))
  change (∑ j with _, _) + tail ρ s.val (fun j => z.val (fs e' (.inr j))) i = ρ i (s.val z)
  rw [hv]
  simpa using tail_smul ρ s.val 1 z i

lemma right_zero {p : ℕ} (e : p + 1 + (0 + 1) = p + 2) (t : Tuple I p)
    (x : intersection U t) (s : SimplexIn (intersection U t) 0) (j) :
    (mixed ρ hρ (q := 0) (n := p + 1) rfl t x s).comp (simplexFace (fs e (.inr j))) =
      characteristic U ⟨t, _, x.2⟩ := by
  have e' : p + 1 + 0 = p + 1 := rfl
  refine (join_map (face_r _ e' j)
    (s' := s.val.comp ⟨_, stdSimplex.continuous_map j.succAbove⟩) fun _ => rfl).trans
    (ContinuousMap.ext fun z => Subtype.ext <| funext fun i => ?_)
  change (∑ j with t j = i, z.val j) + tail ρ _ (fun j : Fin 0 => z.val (fs e' (.inr j))) i =
    faceWeights t z i
  simp only [tail, Finset.univ_eq_empty, Finset.sum_empty, zero_mul, add_zero]
  by_cases hi : i ∈ range t
  · obtain ⟨j, rfl⟩ := hi
    rw [faceWeightsAt]
    simp [Finset.filter_eq']
  · rw [faceWeights, dif_neg hi]
    exact Finset.sum_eq_zero fun j hj => (hi ⟨j, (Finset.mem_filter.1 hj).2⟩).elim

end
end OMA_Helpers

open OMA.S_mo_236223 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_236223.main := by
  intro X I _ _ _ U hOpen _ ρ hρ n a ha
  have hO (p) (t : Tuple I p) : IsOpen (intersection U t) := by
    change IsOpen {x | ∀ i, x ∈ U (t i)}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => hOpen _
  let b : TotalPrimitive U n := fun p _ h t =>
    ⟨fun x s => (-1 : ℝ) ^ p * a (mixed ρ hρ h t x s), fun x =>
      ⟨_, hO p t, x.2, subset_rfl, fun y _ => ⟨_, hO p t, y.2, subset_rfl, fun _ => rfl⟩⟩⟩
  refine ⟨b, fun p q h t x => ⟨_, hO p t, x.2, subset_rfl, fun s => ?_⟩⟩
  dsimp only
  generalize enlarge _ s = s
  have e : p + 1 + (q + 1) = n + 2 := by omega
  have e2 : p + q + 1 = n + 1 := by omega
  have H := congrFun ha (mixed ρ hρ e2 t x s)
  simp only [coboundary, Pi.zero_apply] at H
  rw [← (fs e).sum_comp, Fintype.sum_sum_type] at H
  change (∑ j : Fin (p + 1), (-1 : ℝ) ^ j.val * _) +
    ∑ j : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + j.val) * _ = 0 at H
  simp only [pow_add, mul_assoc, ← Finset.mul_sum] at H
  have h1 : restrictionColumn (fun σ => a ((nerveMap U ρ hρ).comp σ)) p q h t s -
      horizontal b p q h t x s = (-1 : ℝ) ^ p * ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.val *
        a ((mixed ρ hρ e2 t x s).comp (simplexFace (fs e (.inl j)))) := by
    cases p with
    | zero =>
      obtain rfl : q = n := by omega
      simp [restrictionColumn, horizontal, left_zero]
    | succ p =>
      simp [restrictionColumn, horizontal, b, left_succ ρ hρ e (by omega : p + q + 1 = n),
        pow_succ, Finset.mul_sum, mul_left_comm]
  have h2 : vertical b p q h t x s + (-1 : ℝ) ^ p * constantRow U a p q h t x s =
      (-1 : ℝ) ^ p * ∑ j : Fin (q + 1), (-1 : ℝ) ^ j.val *
        a ((mixed ρ hρ e2 t x s).comp (simplexFace (fs e (.inr j)))) := by
    cases q with
    | zero =>
      obtain rfl : p = n := by omega
      simp [vertical, constantRow, right_zero]
    | succ q =>
      simp [vertical, constantRow, b, right_succ ρ hρ e (by omega : p + q + 1 = n),
        Finset.mul_sum, mul_left_comm]
  obtain hp | hp := neg_one_pow_eq_or ℝ p <;> simp only [hp, pow_one] at h1 h2 H ⊢ <;> linarith
