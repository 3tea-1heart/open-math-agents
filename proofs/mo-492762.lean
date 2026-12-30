import OMAStatements.S_mo_492762

open MvPolynomial OMA.S_mo_492762

namespace BigradedTruncation

section Noetherian

variable {R : Type} [CommRing R] [IsNoetherianRing R]

-- 对饱和理想使用 Artin–Rees，引入的常数只依赖于 I 和 B。
private theorem saturation_bound (I B : Ideal R) :
    let S := ⨆ k : ℕ, I.colon (↑(B ^ k) : Set R)
    ∃ n : ℕ, S ⊓ B ^ n ≤ I := by
  let F : ℕ →o Ideal R :=
    ⟨fun k => I.colon (↑(B ^ k) : Set R),
      fun _ _ h => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) F
  have hsup : (⨆ k, F k) = F m := by
    refine le_antisymm (iSup_le fun k => ?_) (le_iSup F m)
    exact (F.monotone (le_max_left k m)).trans_eq (hm _ (le_max_right k m)).symm
  change ∃ n : ℕ, (⨆ k, F k) ⊓ B ^ n ≤ I
  rw [hsup]
  obtain ⟨r, hr⟩ := B.exists_pow_inf_eq_pow_smul (F m)
  have h := hr (r + m) (Nat.le_add_right r m)
  simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left] at h
  refine ⟨r + m, ?_⟩
  rw [inf_comm, h]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  rw [mul_comm]
  exact Submodule.mem_colon.mp (show y ∈ I.colon (↑(B ^ m) : Set R) from hy.2) x hx

end Noetherian

variable {K σ τ : Type} [CommRing K]

private theorem split_degree (e : (σ ⊕ τ) →₀ ℕ) (c : ℕ × ℕ)
    (h : c ≤ Finsupp.weight biWeight e) :
    ∃ u v, e = u + v ∧ Finsupp.weight biWeight u = c := by
  induction e using Finsupp.induction_linear generalizing c with
  | zero =>
    rw [map_zero] at h
    exact ⟨0, 0, (zero_add _).symm, (map_zero _).trans (le_antisymm h zero_le).symm⟩
  | single i k =>
    obtain ⟨a, b⟩ := c
    cases i with
    | inl i =>
      simp [Finsupp.weight_single, biWeight, Prod.smul_mk, Prod.le_def] at h
      refine ⟨Finsupp.single (.inl i) a, Finsupp.single (.inl i) (k - a), ?_, ?_⟩
      · rw [← Finsupp.single_add, Nat.add_sub_of_le h.1]
      · simp [Finsupp.weight_single, biWeight, Prod.smul_mk, h.2]
    | inr i =>
      simp [Finsupp.weight_single, biWeight, Prod.smul_mk, Prod.le_def] at h
      refine ⟨Finsupp.single (.inr i) b, Finsupp.single (.inr i) (k - b), ?_, ?_⟩
      · rw [← Finsupp.single_add, Nat.add_sub_of_le h.2]
      · simp [Finsupp.weight_single, biWeight, Prod.smul_mk, h.1]
  | add x y hx hy =>
    rw [map_add] at h
    let d := Finsupp.weight biWeight x
    have h' : c - d ≤ Finsupp.weight biWeight y := tsub_le_iff_left.mpr h
    obtain ⟨u, v, hu, hcu⟩ := hx (c ⊓ d) inf_le_right
    obtain ⟨w, z, hw, hcw⟩ := hy (c - d) h'
    refine ⟨u + w, v + z, ?_, ?_⟩
    · rw [hu, hw, add_add_add_comm]
    · rw [map_add, hcu, hcw]
      ext <;> simp [Nat.min_def] <;> split <;> omega

private theorem mem_truncation (p : MvPolynomial (σ ⊕ τ) K) (c : ℕ × ℕ) :
    p ∈ truncation K σ τ c ↔ ∀ d ∈ p.support, c ≤ Finsupp.weight biWeight d := by
  rw [truncation, mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    obtain ⟨u, hu, huv⟩ := h d hd
    obtain ⟨v, rfl⟩ := le_iff_exists_add.mp huv
    rw [map_add, show Finsupp.weight biWeight u = c from hu]
    exact le_self_add
  · intro h d hd
    obtain ⟨u, v, rfl, hu⟩ := split_degree d c (h d hd)
    exact ⟨u, hu, le_self_add⟩

open scoped Pointwise in
private theorem truncation_add (K σ τ : Type) [CommRing K] (c d : ℕ × ℕ) :
    truncation K σ τ (c + d) = truncation K σ τ c * truncation K σ τ d := by
  unfold truncation
  rw [Ideal.span_mul_span']
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨e, he, rfl⟩
    change Finsupp.weight biWeight e = c + d at he
    obtain ⟨u, v, rfl, hu⟩ := split_degree e c (he.symm ▸ le_self_add)
    rw [map_add, hu] at he
    exact Set.mem_mul.mpr ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, add_left_cancel he, rfl⟩, by simp⟩
  · intro hp
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := Set.mem_mul.mp hp
    exact ⟨u + v, (map_add _ _ _).trans (congrArg₂ (· + ·) hu hv), by simp⟩

private theorem truncation_diag (K σ τ : Type) [CommRing K] (n : ℕ) :
    truncation K σ τ (n, n) = truncation K σ τ (1, 1) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact eq_top_iff.mpr fun p _ => (mem_truncation p _).mpr fun _ _ => zero_le
  | succ n ih =>
    rw [show (n + 1, n + 1) = (n, n) + (1, 1) from rfl, truncation_add, ih, pow_succ]

private theorem truncation_anti {c d : ℕ × ℕ} (h : c ≤ d) :
    truncation K σ τ d ≤ truncation K σ τ c := by
  intro p hp
  exact (mem_truncation p c).mpr fun e he => h.trans ((mem_truncation p d).mp hp e he)

private def generators (I : Ideal (MvPolynomial (σ ⊕ τ) K)) (n : ℕ) :
    Set (MvPolynomial (σ ⊕ τ) K) :=
  {p | p ∈ I ∧ ∃ d ≤ (n, n), IsWeightedHomogeneous biWeight p d}

-- 逐渐放宽生成元的双次数限制。双齐次分解保证这条升链穷尽 I。
private theorem bounded_generators [IsNoetherianRing K] [Finite σ] [Finite τ]
    (I : Ideal (MvPolynomial (σ ⊕ τ) K))
    (hi : ∀ p ∈ I, ∀ c : ℕ × ℕ, weightedHomogeneousComponent biWeight c p ∈ I) :
    ∃ n, I = Ideal.span (generators I n) := by
  classical
  let F : ℕ →o Ideal (MvPolynomial (σ ⊕ τ) K) :=
    ⟨fun n => Ideal.span (generators I n), by
      intro a b hab
      apply Ideal.span_mono
      rintro p ⟨hp, d, hd, hpd⟩
      exact ⟨hp, d, hd.trans ⟨hab, hab⟩, hpd⟩⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial (σ ⊕ τ) K) (MvPolynomial (σ ⊕ τ) K)) F
  refine ⟨n, le_antisymm ?_ (Ideal.span_le.mpr fun _ h => h.1)⟩
  intro p hp
  change p ∈ F n
  rw [← sum_weightedHomogeneousComponent biWeight p,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
  apply Submodule.sum_mem
  intro d _
  let m := max n (max d.1 d.2)
  rw [hn m (le_max_left _ _)]
  have hdm : d ≤ (m, m) :=
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  exact Ideal.subset_span (s := generators I m)
    ⟨hi p hp d, d, hdm, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩

private noncomputable def slice (I : Ideal (MvPolynomial (σ ⊕ τ) K)) (c : ℕ × ℕ) :=
  Ideal.span {p | p ∈ I ∧ IsWeightedHomogeneous biWeight p c}

-- 将乘在生成元 g 上的单项式分出恰好补足到 c 的因子。
private theorem monomial_times_generator (I : Ideal (MvPolynomial (σ ⊕ τ) K))
    (c d : ℕ × ℕ) (g : MvPolynomial (σ ⊕ τ) K) (hg : g ∈ I)
    (hgd : IsWeightedHomogeneous biWeight g d) (hd : d ≤ c)
    (e : (σ ⊕ τ) →₀ ℕ) (r : K) (he : c ≤ Finsupp.weight biWeight e + d) :
    monomial e r * g ∈ slice I c := by
  obtain ⟨u, v, huv, hu⟩ := split_degree e (c - d) (tsub_le_iff_right.mpr he)
  have hdeg : IsWeightedHomogeneous biWeight (monomial u (1 : K) * g) c := by
    have h := (isWeightedHomogeneous_monomial biWeight u (1 : K) hu).mul hgd
    rwa [tsub_add_cancel_of_le hd] at h
  have hm : monomial u (1 : K) * g ∈ slice I c :=
    Ideal.subset_span ⟨I.mul_mem_left _ hg, hdeg⟩
  have h := (slice I c).mul_mem_left (monomial v r) hm
  rwa [← mul_assoc, monomial_mul, mul_one, add_comm v u, ← huv] at h

private theorem high_component (I : Ideal (MvPolynomial (σ ⊕ τ) K))
    (n : ℕ) (hgen : I = Ideal.span (generators I n))
    (c d : ℕ × ℕ) (hn : (n, n) ≤ c) (hd : c ≤ d)
    (p : MvPolynomial (σ ⊕ τ) K) (hp : p ∈ I) :
    weightedHomogeneousComponent biWeight d p ∈ slice I c := by
  rw [hgen, Ideal.span] at hp
  induction hp using Submodule.closure_induction with
  | zero => rw [map_zero]; exact (slice I c).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (slice I c).add_mem hx hy
  | smul_mem f g hg =>
    obtain ⟨hgi, b, hb, hgb⟩ := hg
    rw [smul_eq_mul, f.as_sum, Finset.sum_mul, map_sum]
    apply Submodule.sum_mem
    intro e _
    have hm := (isWeightedHomogeneous_monomial biWeight e (coeff e f) rfl).mul hgb
    by_cases he : d = Finsupp.weight biWeight e + b
    · rw [he, hm.weightedHomogeneousComponent_same]
      exact monomial_times_generator I c b g hgi hgb (hb.trans hn) e _
        (hd.trans_eq he)
    · rw [hm.weightedHomogeneousComponent_ne d he]
      exact (slice I c).zero_mem

private theorem generated_at_corner (I : Ideal (MvPolynomial (σ ⊕ τ) K))
    (n : ℕ) (hgen : I = Ideal.span (generators I n))
    (c : ℕ × ℕ) (hn : (n, n) ≤ c) :
    I ⊓ truncation K σ τ c = slice I c := by
  classical
  apply le_antisymm
  · intro p hp
    have ht := (mem_truncation p c).mp hp.2
    rw [← sum_weightedHomogeneousComponent biWeight p,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
    apply Submodule.sum_mem
    intro d _
    by_cases hd : c ≤ d
    · exact high_component I n hgen c d hn hd p hp.1
    · have hz : weightedHomogeneousComponent biWeight d p = 0 := by
        apply weightedHomogeneousComponent_eq_zero'
        intro e he h
        exact hd ((ht e he).trans_eq h)
      rw [hz]
      exact (slice I c).zero_mem
  · apply Ideal.span_le.mpr
    rintro p ⟨hp, hc⟩
    exact ⟨hp, (mem_truncation p c).mpr fun _ he => (hc (mem_support_iff.mp he)).ge⟩

-- 夹在两个无关理想幂之间的截断理想 T，可以直接用于恢复饱和理想。
private theorem recover {R : Type} [CommRing R] (I B T J : Ideal R)
    {m l : ℕ} (hT : T ≤ B ^ m) (hB : B ^ l ≤ T) (hJ : I ⊓ T = J)
    (hm : (⨆ k : ℕ, I.colon (↑(B ^ k) : Set R)) ⊓ B ^ m ≤ I) :
    let S := ⨆ k : ℕ, I.colon (↑(B ^ k) : Set R)
    I ⊓ T = J ∧ S ⊓ T = J ∧ J.colon (T : Set R) = S := by
  intro S
  have hIS : I ≤ S :=
    Ideal.le_colon.trans (le_iSup (fun k : ℕ => I.colon (↑(B ^ k) : Set R)) 0)
  have hS : S ⊓ T = J := by
    rw [← hJ]
    exact le_antisymm (le_inf ((inf_le_inf_left S hT).trans hm) inf_le_right)
      (inf_le_inf_right T hIS)
  refine ⟨hJ, hS, le_antisymm ?_ ?_⟩
  · have hJI : J ≤ I := hJ.symm.trans_le inf_le_left
    exact (Submodule.colon_mono hJI (show (↑(B ^ l) : Set R) ⊆ T from hB)).trans
      (le_iSup (fun k : ℕ => I.colon (↑(B ^ k) : Set R)) l)
  · intro p hp
    apply Submodule.mem_colon.mpr
    intro q hq
    change p * q ∈ J
    rw [← hS]
    exact ⟨S.mul_mem_right q hp, T.mul_mem_left p hq⟩

end BigradedTruncation

open BigradedTruncation

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_492762.main := by
  intro K σ τ _ _ _ _ I hi B S
  obtain ⟨m, hm⟩ := saturation_bound I B
  obtain ⟨n, hn⟩ := bounded_generators I hi
  refine ⟨max m n, ?_⟩
  intro a b ha hb T J
  have hT : T ≤ B ^ m := by
    rw [show B ^ m = truncation K σ τ (m, m) from (truncation_diag K σ τ m).symm]
    exact truncation_anti ⟨(le_max_left m n).trans ha, (le_max_left m n).trans hb⟩
  have hB : B ^ (max a b) ≤ T := by
    rw [show B ^ (max a b) = truncation K σ τ (max a b, max a b) from
      (truncation_diag K σ τ (max a b)).symm]
    exact truncation_anti ⟨le_max_left a b, le_max_right a b⟩
  have hJ : I ⊓ T = J := generated_at_corner I n hn (a, b)
    ⟨(le_max_right m n).trans ha, (le_max_right m n).trans hb⟩
  exact recover I B T J hT hB hJ hm
