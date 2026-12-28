import OMAStatements.S_arxiv_1809_10938
-- Earlier partial proof by: gpt-6.3-astra
open OMA.S_arxiv_1809_10938
open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/arxiv-1809.10938.R1.lean (via LTS Wiki)
namespace OMA.R_arxiv_1809_10938_R1

lemma not_closedAt_of_one_lt {d : ℕ} {n : Fin d → ℕ} {A : Set (Tensor n)} {η : ℝ}
    (hη : 1 < η) (hn : ∀ i, 0 < n i) (hA : ClosedAt A η) : False := by
  rcases hA with ⟨hAne, hineq⟩
  set U : Set (Factors n) := {u | ∀ i, u i ≠ 0}
  set S : Set (Tensor n × Factors n) :=
    {p | p.1 ∈ A ∧ p.2 ∈ U ∧ p.1 + pureTensor p.2 ∈ A}
  have hsub : S ⊆ A ×ˢ U := by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hcard_le : S.ncard ≤ A.ncard * U.ncard := by
    calc
      S.ncard ≤ (A ×ˢ U).ncard := Set.ncard_le_ncard hsub (Set.toFinite (A ×ˢ U))
      _ = A.ncard * U.ncard := Set.ncard_prod
  have hApos : (0 : ℝ) < (A.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite A)).mpr hAne
  have hUne : U.Nonempty := by
    refine ⟨fun _ _ => 1, fun i h0 => ?_⟩
    have hval := congr_fun h0 ⟨0, hn i⟩
    exact one_ne_zero hval
  have hUpos : (0 : ℝ) < (U.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite U)).mpr hUne
  have hcard_leR : (S.ncard : ℝ) ≤ (A.ncard : ℝ) * (U.ncard : ℝ) := by
    exact_mod_cast hcard_le
  have hAUpos : (0 : ℝ) < (A.ncard : ℝ) * (U.ncard : ℝ) := mul_pos hApos hUpos
  nlinarith


end OMA.R_arxiv_1809_10938_R1

/-- Passing from `ClosedAt` (nonzero factors only) to the count over all of `Factors n`. -/
private lemma closedAt_count_all {d : ℕ} {n : Fin d → ℕ} (A : Set (Tensor n)) (η : ℝ)
    (hη1 : η ≤ 1) (hA : ClosedAt A η) :
    η * ((Set.toFinite A).toFinset.card : ℝ) * (Fintype.card (Factors n) : ℝ) ≤
      ((((Set.toFinite A).toFinset ×ˢ (Finset.univ : Finset (Factors n))).filter
        (fun p => p.1 + pureTensor p.2 ∈ (Set.toFinite A).toFinset)).card : ℝ) := by
  classical
  rcases hA with ⟨hAne, hineq⟩
  have hAfin := Set.toFinite A
  set A_fin : Finset (Tensor n) := hAfin.toFinset
  have hAcard : A.ncard = A_fin.card := Set.ncard_eq_toFinset_card A hAfin
  set U : Set (Factors n) := {u | ∀ i, u i ≠ 0}
  have hUfin := Set.toFinite U
  set U_fin : Finset (Factors n) := hUfin.toFinset
  have hUcard : U.ncard = U_fin.card := Set.ncard_eq_toFinset_card U hUfin
  set S_U : Set (Tensor n × Factors n) :=
    {p | p.1 ∈ A ∧ p.2 ∈ U ∧ p.1 + pureTensor p.2 ∈ A}
  have hSUfin := Set.toFinite S_U
  set S_U_fin : Finset (Tensor n × Factors n) := hSUfin.toFinset
  have hSUcard : S_U.ncard = S_U_fin.card := Set.ncard_eq_toFinset_card S_U hSUfin
  set S_all : Finset (Tensor n × Factors n) :=
    (A_fin ×ˢ (Finset.univ : Finset (Factors n))).filter (fun p => p.1 + pureTensor p.2 ∈ A_fin)
  have hS_union : S_all = S_U_fin ∪ (A_fin ×ˢ (Finset.univ \ U_fin)) := by
    ext p
    simp only [S_all, S_U_fin, A_fin, U_fin, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff, true_and,
      Set.Finite.mem_toFinset, S_U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp1, hp2⟩
      by_cases hu : p.2 ∈ U
      · exact Or.inl ⟨hp1, hu, hp2⟩
      · exact Or.inr ⟨hp1, hu⟩
    · rintro (⟨hp1, _, hp2⟩ | ⟨hp1, hnu⟩)
      · exact ⟨hp1, hp2⟩
      · refine ⟨hp1, ?_⟩
        have hex : ∃ i : Fin d, p.2 i = 0 := by
          by_contra hall
          push Not at hall
          exact hnu hall
        obtain ⟨i, hi⟩ := hex
        have hpure0 : pureTensor p.2 = 0 := by
          funext j
          unfold pureTensor
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simpa [hpure0] using hp1
  have hS_disj : Disjoint S_U_fin (A_fin ×ˢ (Finset.univ \ U_fin)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hmemU : p.2 ∈ U := (hSUfin.mem_toFinset.mp hp1).2.1
    have hnotU : p.2 ∉ U_fin := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp2).2).2
    exact hnotU (hUfin.mem_toFinset.mpr hmemU)
  have hS_all_card :
      S_all.card = S_U_fin.card + A_fin.card * (Finset.univ \ U_fin).card := by
    rw [hS_union, Finset.card_union_of_disjoint hS_disj, Finset.card_product]
  have hU_split : U_fin.card + (Finset.univ \ U_fin).card = Fintype.card (Factors n) := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ U_fin), Finset.card_univ]
  have hU_splitR :
      (U_fin.card : ℝ) + ((Finset.univ \ U_fin).card : ℝ) = (Fintype.card (Factors n) : ℝ) := by
    exact_mod_cast hU_split
  have hS_all_cardR :
      (S_all.card : ℝ) =
        (S_U_fin.card : ℝ) + (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by
    exact_mod_cast hS_all_card
  have hineq_fin : η * (A_fin.card : ℝ) * (U_fin.card : ℝ) ≤ (S_U_fin.card : ℝ) := by
    rw [← hAcard, ← hUcard, ← hSUcard]
    exact hineq
  change η * (A_fin.card : ℝ) * (Fintype.card (Factors n) : ℝ) ≤ (S_all.card : ℝ)
  have hnonneg : (0 : ℝ) ≤ (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by positivity
  have hextra :
      η * (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) ≤
        (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hη1 hnonneg
    linarith
  have hsplit_eq :
      η * (A_fin.card : ℝ) * (Fintype.card (Factors n) : ℝ) =
        η * (A_fin.card : ℝ) * (U_fin.card : ℝ) +
          η * (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by
    rw [← hU_splitR]
    ring
  linarith


namespace OMA.Rect
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def av (f : X → ℝ) : ℝ := 𝔼 x, f x

lemma mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  Finset.expect_le_expect (fun x _ => h x)

lemma congrAv {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

lemma av_const [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c :=
  Fintype.expect_const _

lemma av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g :=
  Finset.expect_add_distrib _ _ _

lemma av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g :=
  Finset.expect_sub_distrib _ _ _

lemma av_mul (c : ℝ) (f : X → ℝ) : av (fun x => c * f x) = c * av f :=
  (Finset.mul_expect _ _ _).symm

lemma mul_av (f : X → ℝ) (c : ℝ) : av (fun x => f x * c) = av f * c :=
  (Finset.expect_mul _ _ _).symm

lemma av_swap (f : X → Y → ℝ) :
    av (fun x => av fun y => f x y) = av (fun y => av fun x => f x y) :=
  Finset.expect_comm _ _ _

lemma av_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  Finset.expect_nonneg (fun x _ => h x)

lemma av_le [Nonempty X] {f : X → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) : av f ≤ b :=
  (mono h).trans_eq (av_const _)

lemma av_equiv (e : X ≃ Y) (f : Y → ℝ) : av (fun x => f (e x)) = av f :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

variable {G U : Type} [AddCommGroup G] [Fintype G] [Fintype U]

lemma av_shift (b : G) (f : G → ℝ) : av (fun x => f (x + b)) = av f :=
  av_equiv (Equiv.addRight b) f

def mass (f : G → ℝ) := av (fun x => f x ^ 2)

def corr (f : G → ℝ) (p : G) := av (fun x => f x * f (x + p))

def walk (step : U → G) (f : G → ℝ) := av (fun u => corr f (step u))

def cover (A : Set G) (f : G → ℝ) (m : ℕ) : Prop :=
  ∃ S : Finset G, S.card ≤ m ∧ ∀ x, f x ≠ 0 → ∃ t ∈ S, x + t ∈ A

def mix (f : G → ℝ) (q x : G) := Real.sqrt ((f x ^ 2 + f (x + q) ^ 2) / 2)

lemma mix_sq (f : G → ℝ) (q x : G) :
    mix f q x ^ 2 = (f x ^ 2 + f (x + q) ^ 2) / 2 :=
  Real.sq_sqrt (by positivity)

lemma mass_mix (f : G → ℝ) (q : G) : mass (mix f q) = mass f := by
  unfold mass
  simp_rw [mix_sq, div_eq_mul_inv, mul_av, av_add]
  rw [av_shift q (fun x => f x ^ 2)]
  ring

lemma cover_mix {A : Set G} {f : G → ℝ} {m : ℕ} (h : cover A f m) (q : G) :
    cover A (mix f q) (2*m) := by
  classical
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S ∪ S.image (q + ·), ?_, ?_⟩
  · have hc : (S.image (q + ·)).card ≤ S.card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro x hx
    by_cases h0 : f x = 0
    · have hn : f (x+q) ≠ 0 := by
        intro he
        exact hx (by simp [mix,h0,he])
      obtain ⟨t,ht,ha⟩ := h _ hn
      exact ⟨q+t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), by rwa [← add_assoc]⟩
    · obtain ⟨t,ht,ha⟩ := h _ h0
      exact ⟨t,Finset.mem_union_left _ ht,ha⟩

lemma corr_le (f : G → ℝ) (p : G) : corr f p ≤ mass f := by
  have h := mono (f := fun x => f x * f (x+p))
    (g := fun x => (f x^2 + f (x+p)^2) * (1/2)) (fun x => by nlinarith [sq_nonneg (f x - f (x+p))])
  rw [mul_av, av_add, av_shift p (fun x => f x ^ 2)] at h
  unfold corr mass
  linarith

lemma walk_le [Nonempty U] (step : U → G) (f : G → ℝ) : walk step f ≤ mass f :=
  av_le (fun _ => corr_le _ _)

def detCost (f : G → ℝ) (p q : G) :=
  av (fun x => |f x * f (x+p+q) - f (x+p) * f (x+q)|)

lemma scalar_det {a b c e h k t : ℝ} (hh : h ^ 2 = (a ^ 2 + c ^ 2) / 2)
    (hk : k ^ 2 = (b ^ 2 + e ^ 2) / 2) (h0 : 0 ≤ h) (k0 : 0 ≤ k) :
    t * |a * e - b * c| ≤
      2 * (h*k) - (a*b+c*e) + t^2 * (a^2 + b^2 + c^2 + e^2) := by
  let H := 2*(h*k)
  let L := a*b+c*e
  let D := |a*e-b*c|
  have hH : 0 ≤ H := by unfold H; positivity
  have hsq : (H-L)*(H+L) = D^2 := by
    unfold H L D
    rw [sq_abs,mul_comm (_ - _) (_ + _), ← sq_sub_sq, mul_pow, mul_pow, hh, hk]
    ring
  have hL : L ≤ H := by nlinarith [sq_nonneg D]
  have hM : H ≤ (a^2+b^2+c^2+e^2)/2 := by unfold H; nlinarith [sq_nonneg (h-k)]
  have hP : 0 ≤ H+L := by nlinarith [sq_nonneg D]
  have key : t * D ≤ H-L + t^2*(H+L) := by
    by_cases hp : H+L = 0
    · have hd : D = 0 := by rw [hp, mul_zero] at hsq; nlinarith
      rw [hd, hp, mul_zero, mul_zero, add_zero]
      linarith
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hP (Ne.symm hp))
    nlinarith only [hsq, sq_nonneg (D - t * (H+L)), sq_nonneg D, sq_nonneg (t * (H+L))]
  exact key.trans (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith : H + L ≤
    a^2+b^2+c^2+e^2) (sq_nonneg t)) _)

lemma det_corr (f : G → ℝ) (p q : G) (t : ℝ) :
    t * detCost f p q ≤ 2 * corr (mix f q) p - 2 * corr f p + t^2 * (4 * mass f) := by
  have h := mono (fun x =>
    scalar_det (a := f x) (b := f (x+p)) (c := f (x+q)) (e := f (x+p+q))
      (t := t) (mix_sq f q x) (mix_sq f q (x+p))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simp only [av_mul, av_add, av_sub] at h
  have h1 : av (fun x => f (x+q) * f (x+p+q)) = corr f p := by
    simpa only [add_right_comm,corr] using av_shift q (fun x => f x * f (x+p))
  have h2 : av (fun x => f (x+p+q)^2) = mass f := by
    simp only [add_assoc]
    exact av_shift (p+q) (fun x => f x^2)
  rw [h1, h2, av_shift p (fun x => f x ^ 2), av_shift q (fun x => f x ^ 2)] at h
  simp only [detCost,corr,mass] at h ⊢
  linarith

lemma det_walk [Nonempty U] (step : U → G) (f : G → ℝ) (q : G) (t : ℝ) :
    t * av (fun u => detCost f (step u) q) ≤
      2 * walk step (mix f q) - 2 * walk step f + t^2 * (4 * mass f) := by
  have h := mono (fun u => det_corr f (step u) q t)
  simpa only [av_mul,av_add,av_sub,av_const,walk] using h


lemma find_mix [Nonempty U] (step : U → G) {A : Set G} {f : G → ℝ} {m : ℕ} {t : ℝ}
    (ht : 0 < t) (hf : ∀ x, 0 ≤ f x) (hA : cover A f m) (hm : 0 < mass f)
    (l : ℕ) (hl : mass f < walk step f + l * t^2 * mass f) :
    ∃ g : G → ℝ, (∀ x, 0 ≤ g x) ∧ cover A g (2^l * m) ∧ mass g = mass f ∧
      walk step f ≤ walk step g ∧
      ∀ q, av (fun u => detCost g (step u) q) ≤ (6*t) * mass g := by
  induction l generalizing f m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hl
    exact False.elim ((walk_le step f).not_gt hl)
  | succ l ih =>
    by_cases h : ∀ q, walk step (mix f q) ≤ walk step f + t^2 * mass f
    · refine ⟨f,hf,?_,rfl,le_rfl,?_⟩
      · obtain ⟨S,hS,hS'⟩ := hA
        exact ⟨S,hS.trans (Nat.le_mul_of_pos_left m (by positivity)),hS'⟩
      · intro q
        apply le_of_mul_le_mul_left _ ht
        linarith only [det_walk step f q t, h q]
    · push Not at h
      obtain ⟨q,hq⟩ := h
      rw [Nat.cast_succ] at hl
      have hl' : mass (mix f q) < walk step (mix f q) + l * t^2 * mass (mix f q) := by
        rw [mass_mix]
        linarith
      obtain ⟨g,hg,hc,he,hw,hg'⟩ := ih (f := mix f q) (fun x => Real.sqrt_nonneg _) (cover_mix hA q)
        (by rwa [mass_mix]) hl'
      refine ⟨g,hg,?_,he.trans (mass_mix _ _),?_,hg'⟩
      · rwa [pow_succ,mul_assoc]
      · exact (le_of_lt ((lt_add_of_pos_right _ (by positivity : 0 < t^2 * mass f)).trans hq)).trans hw

theorem smoothing [Nonempty U] (step : U → G) {A : Set G} {f : G → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : ∀ x, 0 ≤ f x) (hA : cover A f 1) (hm : 0 < mass f)
    (l : ℕ) (hl : 1 < l * t^2) :
    ∃ g : G → ℝ, (∀ x, 0 ≤ g x) ∧ cover A g (2^l) ∧ mass g = mass f ∧
      walk step f ≤ walk step g ∧
      ∀ q, av (fun u => detCost g (step u) q) ≤ (6*t) * mass g := by
  have hw : 0 ≤ walk step f := av_nn fun _ => av_nn fun _ => mul_nonneg (hf _) (hf _)
  simpa only [mul_one] using find_mix step ht hf hA hm l
    (by linarith only [hw,mul_lt_mul_of_pos_right hl hm])

def close (K a b : ℝ) := a ≤ K * b ∧ b ≤ K * a

open Classical in
def bad (K t a b c e : ℝ) : ℝ :=
  if close K a b ∧ close K a c ∧ t*a^2 < |a*e-b*c| then a^2 else 0

lemma bad_nn (K t a b c e : ℝ) : 0 ≤ bad K t a b c e := by
  unfold bad
  split <;> positivity

lemma bad_le (K t a b c e : ℝ) : bad K t a b c e ≤ a^2 := by
  unfold bad
  split <;> first | exact le_rfl | exact sq_nonneg _

lemma bad_det (K t a b c e : ℝ) : t * bad K t a b c e ≤ |a*e-b*c| := by
  unfold bad
  split
  · next h => exact h.2.2.le
  · rw [mul_zero]; exact abs_nonneg _

lemma close_mono {K J a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : K ≤ J)
    (h : close K a b) : close J a b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle hb), h.2.trans (mul_le_mul_of_nonneg_right hle ha)⟩

lemma close_trans {K a b c : ℝ} (hk : 0 ≤ K) (h : close K a b) (g : close K a c) :
    close (K^2) b c := by
  constructor
  · exact h.2.trans ((mul_le_mul_of_nonneg_left g.1 hk).trans_eq (by ring))
  · exact g.2.trans ((mul_le_mul_of_nonneg_left h.1 hk).trans_eq (by ring))

lemma close_output {K t a b c e : ℝ} (hk : 1 ≤ K) (ht : t * (2*K^2) ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : close K a b) (h₂ : close K a c) (hd : |a*e-b*c| ≤ t*a^2) :
    close (2*K^2) a e := by
  have hK : 0 < K := by linarith
  have hK' : 1 ≤ K^2 := by nlinarith
  have ht' : t ≤ 1 := by nlinarith
  have l : a*a ≤ K*b*(K*c) := mul_le_mul h₁.1 h₂.1 ha.le (by positivity)
  have u : b*c ≤ K*a*(K*a) := mul_le_mul h₁.2 h₂.2 hc (by positivity)
  obtain ⟨hL,hU⟩ := abs_le.mp hd
  constructor
  · apply le_of_mul_le_mul_left _ ha
    linarith only [l,mul_le_mul_of_nonneg_right ht (sq_nonneg a),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*K^2 by positivity)]
  · apply le_of_mul_le_mul_left _ ha
    linarith only [u,hU,mul_le_mul_of_nonneg_right (ht'.trans hK') (sq_nonneg a)]

lemma small_det {K t a b c e : ℝ} (hb : close K a b) (hc : close K a c)
    (h : bad K t a b c e < a^2) : |a*e-b*c| ≤ t*a^2 := by
  by_contra! hn
  unfold bad at h
  rw [if_pos ⟨hb,hc,hn⟩] at h
  exact lt_irrefl _ h

lemma det_glue {a b c r s e Y Z W L J h t : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) (hy : 0 ≤ Y) (hw : 0 ≤ W)
    (hl : 0 ≤ L) (hj : 1 ≤ J) (hh : 0 ≤ h) (ht : 4*J*h*L ≤ t)
    (haW : a ≤ L*W) (hw' : W^2 ≤ J*a^2) (hy' : a*Y ≤ J*a^2)
    (hbs : b*s ≤ J*a^2) (hbc : b*c ≤ J*a^2)
    (hY : |a*Y-r*c| ≤ h*a^2) (hZ : |a*Z-b*s| ≤ h*a^2)
    (hW : |a*W-r*s| ≤ h*a^2) (hE : |W*e-Y*Z| ≤ h*W^2) :
    |a*e-b*c| ≤ t*a^2 := by
  have hJ : 0 ≤ J := le_trans zero_le_one hj
  have hpos : 0 < W := by
    by_contra! hn
    exact ha.not_ge (haW.trans (mul_nonpos_of_nonneg_of_nonpos hl hn))
  have aux (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ J*a^2) (hv : |v| ≤ h*a^2) :
      |u*v| ≤ J*a^2*(h*a^2) := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul hu' hv (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos ha hpos)
  rw [← abs_of_pos (mul_pos ha hpos), ← abs_mul]
  calc
    |a*W*(a*e-b*c)| =
        |a^2*(W*e-Y*Z) + a*Y*(a*Z-b*s) + b*s*(a*Y-r*c) - b*c*(a*W-r*s)| := by
          congr 1; ring
    _ ≤ |a^2*(W*e-Y*Z)| + |a*Y*(a*Z-b*s)| + |b*s*(a*Y-r*c)| + |b*c*(a*W-r*s)| := by
          refine (abs_sub _ _).trans (add_le_add_left ?_ _)
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 4*(J*a^2*(h*a^2)) := by
          have he : |a^2*(W*e-Y*Z)| ≤ J*a^2*(h*a^2) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
            exact (mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hw' hh))
              (sq_nonneg a)).trans_eq (by ring)
          linarith only [he,aux _ _ (by positivity) hy' hZ,aux _ _ (by positivity) hbs hY,
            aux _ _ (by positivity) hbc hW]
    _ ≤ |a*W| *(t*a^2) := by
          rw [abs_of_pos (mul_pos ha hpos)]
          linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ a^3*W by positivity),
            mul_le_mul_of_nonneg_right haW (show 0 ≤ 4*J*h*a^3 by positivity)]

lemma glue_cost {K t a b c e r s Y Z W L J h : ℝ} (hk : 1 ≤ K) (hl : L = 2*K^2)
    (hj : J = L^2) (hh : 0 < h) (hh' : h*L ≤ 1) (ht : 4*J*h*L ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hw : 0 ≤ W) (hr' : close K a r) (hs' : close K a s) :
    bad K t a b c e ≤
      bad J h a r c Y + bad J h a b s Z + bad J h a r s W + J*bad J h W Y Z e := by
  have hK : 0 < K := by linarith
  have hL : 1 ≤ L := by nlinarith
  have hJ : 1 ≤ J := by nlinarith
  have hJ0 : 0 ≤ J := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hKJ : K ≤ J := by nlinarith
  have nY := bad_nn J h a r c Y
  have nZ := bad_nn J h a b s Z
  have nW := bad_nn J h a r s W
  have nE := mul_nonneg hJ0 (bad_nn J h W Y Z e)
  by_contra! hcon
  have he : close K a b ∧ close K a c ∧ t*a^2 < |a*e-b*c| := by
    by_contra hn
    have hu : bad K t a b c e = 0 := if_neg hn
    linarith
  have hp := hcon.trans_le (bad_le _ _ _ _ _ _)
  have ha0 : 0 < a := by nlinarith
  obtain ⟨hb',hc',he⟩ := he
  have gY := small_det (K := J) (t := h) (e := Y) (close_mono ha hr hKJ hr')
    (close_mono ha hc hKJ hc') (by linarith)
  have gZ := small_det (K := J) (t := h) (e := Z) (close_mono ha hb hKJ hb')
    (close_mono ha hs hKJ hs') (by linarith)
  have gW := small_det (K := J) (t := h) (e := W) (close_mono ha hr hKJ hr')
    (close_mono ha hs hKJ hs') (by linarith)
  have ht0 : h*(2*K^2) ≤ 1 := by rwa [← hl]
  have cY : close L a Y := hl.symm ▸ close_output hk ht0 ha0 hr hc hr' hc' gY
  have cZ : close L a Z := hl.symm ▸ close_output hk ht0 ha0 hb hs hb' hs' gZ
  have cW : close L a W := hl.symm ▸ close_output hk ht0 ha0 hr hs hr' hs' gW
  have lo : a^2 ≤ J*W^2 := by rw [hj, ← mul_pow]; exact pow_le_pow_left₀ ha cW.1 _
  have gE : |W*e-Y*Z| ≤ h*W^2 := by
    apply small_det (K := J)
    · rw [hj]; exact close_trans hL0 cW cY
    · rw [hj]; exact close_trans hL0 cW cZ
    apply lt_of_mul_lt_mul_left _ hJ0
    linarith
  have aux {u v : ℝ} (hu : close K a u) (hv : close K a v) (hv0 : 0 ≤ v) :
      u*v ≤ J*a^2 := by
    have h₀ := mul_le_mul hu.2 hv.2 hv0 (by positivity)
    have h₁ : K^2 ≤ J := by nlinarith
    linarith only [h₀,mul_le_mul_of_nonneg_right h₁ (sq_nonneg a)]
  apply he.not_ge
  refine det_glue ha0 hb hc hs hy hw hL0 hJ hh.le ht cW.1 ?_ ?_
    (aux hb' hs' hs) (aux hb' hc' hc) gY gZ gW gE
  · rw [hj, ← mul_pow]; exact pow_le_pow_left₀ hw cW.2 _
  · have h₁ : L ≤ J := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left cY.2 ha,mul_le_mul_of_nonneg_right h₁ (sq_nonneg a)]

/-- A two-way randomization. If too few replacements are allowed, the original
event already has small probability in that fibre. -/
lemma resample [Nonempty X] (D : X → ℝ) (P Q : X → Prop) (E : X → X → X → ℝ)
    (M δ : ℝ) (hM : 0 ≤ M) (hd : 0 < δ)
    (hD : ∀ x, D x ≤ M)
    (hP : ∀ x, ¬P x → D x = 0) (hQ : ∀ x, ¬Q x → D x = 0)
    (hE : ∀ x y z, 0 ≤ E x y z)
    (h : ∀ x y z, P y → Q z → D x ≤ E x y z) :
    av D ≤ δ * M + (δ^2)⁻¹ * av (fun x => av fun y => av fun z => E x y z) := by
  classical
  let p : X → ℝ := fun x => if P x then 1 else 0
  let q : X → ℝ := fun x => if Q x then 1 else 0
  have h0 : 0 ≤ (δ^2)⁻¹ * av (fun x => av fun y => av fun z => E x y z) :=
    mul_nonneg (by positivity) (av_nn fun x => av_nn fun y => av_nn fun z => hE x y z)
  by_cases hp : av p ≤ δ
  · have h1 : av D ≤ av (fun x => p x * M) := by
      apply mono
      intro x
      by_cases hx : P x
      · simpa [p,hx] using hD x
      · simp [p,hx,hP x hx]
    rw [mul_av] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hp hM).trans (le_add_of_nonneg_right h0))
  by_cases hq : av q ≤ δ
  · have h1 : av D ≤ av (fun x => q x * M) := by
      apply mono
      intro x
      by_cases hx : Q x
      · simpa [q,hx] using hD x
      · simp [q,hx,hQ x hx]
    rw [mul_av] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hq hM).trans (le_add_of_nonneg_right h0))
  have hl : av (fun x => av fun y => av fun z => p y * (q z * D x)) ≤
      av (fun x => av fun y => av fun z => E x y z) := by
    refine mono fun x => mono fun y => mono fun z => ?_
    by_cases hy : P y
    · by_cases hz : Q z
      · simpa [p,q,hy,hz] using h x y z hy hz
      · simpa [p,q,hy,hz] using hE x y z
    · simpa [p,hy] using hE x y z
  simp only [av_mul, mul_av] at hl
  apply le_add_of_nonneg_of_le (mul_nonneg hd.le hM)
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < δ^2)]
  by_cases hdn : 0 ≤ av D
  · have hu := mul_le_mul (le_of_not_ge hp) (le_of_not_ge hq) hd.le
      (hd.le.trans (le_of_not_ge hp))
    linarith only [hl,mul_le_mul_of_nonneg_right hu hdn]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hdn) (by positivity)).trans
      (av_nn fun x => av_nn fun y => av_nn fun z => hE x y z)

def loss (K t : ℝ) (f : G → ℝ) (p q x : G) :=
  bad K t (f x) (f (x+p)) (f (x+q)) (f (x+p+q))

def defect (K t : ℝ) (f : G → ℝ) (p q : G) :=
  av (loss K t f p q)

lemma loss_nn (K t : ℝ) (f : G → ℝ) (p q x : G) : 0 ≤ loss K t f p q x :=
  bad_nn .. 

lemma loss_glue {K t L J h : ℝ} (hk : 1 ≤ K) (hl : L = 2*K^2)
    (hj : J = L^2) (hh : 0 < h) (hh' : h*L ≤ 1) (ht : 4*J*h*L ≤ t)
    (dbl : ∀ a : G, a+a=0) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (x p q r s : G)
    (hr : close K (f x) (f (x+r))) (hs : close K (f x) (f (x+s))) :
    loss K t f p q x ≤ loss J h f r q x + loss J h f p s x + loss J h f r s x +
      J * loss J h f (p+r) (q+s) (x+r+s) := by
  have eq₁ : x+r+s+(p+r) = x+p+s := by
    calc
      _ = x+p+s+(r+r) := by abel
      _ = _ := by rw [dbl,add_zero]
  have eq₂ : x+r+s+(q+s) = x+r+q := by
    calc
      _ = x+r+q+(s+s) := by abel
      _ = _ := by rw [dbl,add_zero]
  have eq₃ : x+r+s+(p+r)+(q+s) = x+p+q := by
    rw [eq₁]
    calc
      _ = x+p+q+(s+s) := by abel
      _ = _ := by rw [dbl,add_zero]
  unfold loss
  rw [eq₃,eq₁,eq₂]
  have he : ∀ a b c e, bad J h a b c e = bad J h a c b e := by
    intro a b c e
    unfold bad
    rw [mul_comm b c]
    split_ifs <;> tauto
  rw [he (f (x+r+s))]
  exact glue_cost hk hl hj hh hh' ht (hf _) (hf _) (hf _) (hf _) (hf _) (hf _) (hf _)
    (hf _) hr hs

variable {V : Type} [Fintype V] [AddCommGroup V]

lemma av3swap (F : X → Y → U → G → ℝ) :
    av (fun x => av fun y => av fun u => av fun z => F x y u z) =
      av (fun z => av fun x => av fun y => av fun u => F x y u z) := by
  rw [av_swap (fun z x => av fun y => av fun u => F x y u z)]
  refine congrAv fun x => ?_
  rw [av_swap (fun z y => av fun u => F x y u z)]
  exact congrAv fun y => av_swap _

lemma insert_coordinate {K t L J h δ : ℝ} (hk : 1 ≤ K) (hl : L = 2*K^2)
    (hj : J = L^2) (hh : 0 < h) (hh' : h*L ≤ 1) (ht : 4*J*h*L ≤ t)
    (hd : 0 < δ) (dbl : ∀ a : G, a+a=0) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (p q : V → G) (hp : ∀ i j, p (i+j) = p i + p j) (hq : ∀ i j, q (i+j) = q i + q j) :
    av (fun i => defect K t f (p i) (q i)) ≤
      δ * mass f + (δ^2)⁻¹ * ((3+J) *
        av (fun i => av fun j => defect J h f (p i) (q j))) := by
  let E := fun i j k x =>
    loss J h f (p j) (q i) x + loss J h f (p i) (q k) x + loss J h f (p j) (q k) x +
    J*loss J h f (p i+p j) (q i+q k) (x+p j+q k)
  have hJ : 0 ≤ J := hj.symm ▸ sq_nonneg L
  have hu (x : G) :
      av (fun i => loss K t f (p i) (q i) x) ≤
      δ*f x^2 + (δ^2)⁻¹ * av (fun i => av fun j => av fun k => E i j k x) := by
    apply resample _ (fun i => close K (f x) (f (x+p i))) (fun i => close K (f x) (f (x+q i)))
      _ _ _ (sq_nonneg _) hd
    · exact fun i => bad_le ..
    · intro i hn
      simp [loss,bad,hn]
    · intro i hn
      simp [loss,bad,hn]
    · exact fun i j k => add_nonneg (add_nonneg (add_nonneg (loss_nn ..) (loss_nn ..))
        (loss_nn ..)) (mul_nonneg hJ (loss_nn ..))
    · exact fun i j k => loss_glue hk hl hj hh hh' ht dbl hf x (p i) (q i) (p j) (q k)
  have hE (i j k : V) : av (E i j k) =
      defect J h f (p j) (q i) + defect J h f (p i) (q k) + defect J h f (p j) (q k) +
        J * defect J h f (p (j+i)) (q (k+i)) := by
    unfold E defect
    rw [av_add,av_add,av_add,av_mul,add_comm j i,add_comm k i,hp,hq]
    simp only [add_assoc]
    rw [av_shift (p j+q k) (loss J h f (p i+p j) (q i+q k))]
  have hx (i : V) : av (fun j => av fun k => defect J h f (p (j+i)) (q (k+i))) =
      av (fun j => av fun k => defect J h f (p j) (q k)) := by
    refine Eq.trans (congrAv (fun j => av_shift i (fun k => defect J h f (p (j+i)) (q k)))) ?_
    exact av_shift i (fun j => av fun k => defect J h f (p j) (q k))
  have ht' := mono hu
  rw [av_swap, av_add, av_mul, av_mul, ← av3swap E] at ht'
  change av (fun i => defect K t f (p i) (q i)) ≤ δ * mass f +
    (δ^2)⁻¹ * av (fun i => av fun j => av fun k => av (E i j k)) at ht'
  simp only [hE,av_add,av_mul,av_const,hx] at ht'
  rwa [av_swap (fun i j => defect J h f (p j) (q i)),
    show ∀ a : ℝ, a + a + a + J*a = (3+J)*a by intro a; ring] at ht'

variable {d : ℕ} {n : Fin d → ℕ}

def splice (I : Finset (Fin d)) (u v : Factors n) : Factors n :=
  fun i => if i ∈ I then u i else v i

def couple (I : Finset (Fin d)) (F : Factors n → Factors n → ℝ) :=
  av (fun u => av fun v => F u (splice I u v))

lemma update_av (i : Fin d) (F : Factors n → ℝ) :
    av (fun u : Factors n => av fun z => F (Function.update u i z)) = av F := by
  let inc (z : Fin (n i) → ZMod 2) : Factors n := Pi.single i z
  have he (u : Factors n) (z : Fin (n i) → ZMod 2) :
      Function.update u i (z + u i) = u + inc z := by
    funext j
    by_cases h : j = i
    · subst j; simp [inc,add_comm]
    · simp [inc,h]
  have hu (u : Factors n) :
      av (fun z => F (Function.update u i z)) = av (fun z => F (u+inc z)) := by
    rw [← av_shift (u i) (fun z => F (Function.update u i z))]
    simp only [he]
  simp_rw [hu]
  rw [av_swap]
  simp_rw [av_shift, av_const]

lemma splice_update {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I) (u v : Factors n)
    (y z : Fin (n i) → ZMod 2) :
    splice I (Function.update u i y) (Function.update v i z) =
      Function.update (splice I u v) i z := by
  funext j
  by_cases hj : j = i
  · subst j; simp [splice,hi]
  · simp [splice,hj]

lemma splice_insert (I : Finset (Fin d)) (i : Fin d) (u v : Factors n)
    (z : Fin (n i) → ZMod 2) :
    splice (insert i I) (Function.update u i z) v = Function.update (splice I u v) i z := by
  funext j
  by_cases hj : j = i
  · subst j; simp [splice]
  · simp [splice,hj]

lemma couple_free {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I)
    (F : Factors n → Factors n → ℝ) :
    couple I F = av (fun u => av fun v => av fun y => av fun z =>
      F (Function.update u i y) (Function.update (splice I u v) i z)) := by
  unfold couple
  rw [← update_av i (fun u => av fun v => F u (splice I u v))]
  refine congrAv fun u => ?_
  rw [av_swap]
  rw [← update_av i (fun v => av fun y => F (Function.update u i y)
    (splice I (Function.update u i y) v))]
  refine congrAv fun v => ?_
  rw [av_swap]
  simp only [splice_update hi]

lemma couple_fixed (I : Finset (Fin d)) (i : Fin d) (F : Factors n → Factors n → ℝ) :
    couple (insert i I) F = av (fun u => av fun v => av fun z =>
      F (Function.update u i z) (Function.update (splice I u v) i z)) := by
  unfold couple
  rw [← update_av i (fun u => av fun v => F u (splice (insert i I) u v))]
  refine congrAv fun u => ?_
  rw [av_swap]
  simp only [splice_insert]

lemma tensor_update (u : Factors n) (i : Fin d) (y z : Fin (n i) → ZMod 2) :
    pureTensor (Function.update u i (y+z)) =
      pureTensor (Function.update u i y) + pureTensor (Function.update u i z) := by
  funext j
  have h (w : Fin (n i) → ZMod 2) : pureTensor (Function.update u i w) j =
      w (j i) * ∏ k ∈ Finset.univ.erase i, u k (j k) := by
    unfold pureTensor
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  simp only [Pi.add_apply,h,add_mul]

lemma tensor_dbl (x : Tensor n) : x+x = 0 := by
  funext j
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) (x j)

def error (I : Finset (Fin d)) (K t : ℝ) (f : Tensor n → ℝ) :=
  couple I (fun u v => defect K t f (pureTensor u) (pureTensor v))

lemma error_step {K t L J h δ : ℝ} (hk : 1 ≤ K) (hl : L = 2*K^2)
    (hj : J = L^2) (hh : 0 < h) (hh' : h*L ≤ 1) (ht : 4*J*h*L ≤ t)
    (hd : 0 < δ) {f : Tensor n → ℝ} (hf : ∀ x, 0 ≤ f x)
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I) :
    error (insert i I) K t f ≤ δ * mass f + (δ^2)⁻¹ * ((3+J)*error I J h f) := by
  unfold error
  rw [couple_fixed,couple_free hi]
  have hu (u v : Factors n) := insert_coordinate hk hl hj hh hh' ht hd tensor_dbl hf
    (fun z => pureTensor (Function.update u i z))
    (fun z => pureTensor (Function.update (splice I u v) i z))
    (tensor_update u i) (tensor_update _ i)
  have H := mono fun u => mono (hu u)
  simpa only [av_add,av_mul,av_const] using H

lemma error_empty {K t : ℝ} (ht : 0 < t) {f : Tensor n → ℝ} {r : ℝ}
    (h : ∀ q, av (fun u : Factors n => detCost f (pureTensor u) q) ≤ r * mass f) :
    t * error ∅ K t f ≤ r * mass f := by
  have he (u v : Factors n) : splice ∅ u v = v := by funext i; simp [splice]
  unfold error couple
  simp only [he]
  rw [av_swap, ← av_mul]
  apply av_le
  intro v
  rw [← av_mul]
  refine le_trans (mono ?_) (h (pureTensor v))
  intro u
  unfold defect detCost
  rw [← av_mul]
  exact mono fun x => bad_det .. 

theorem remove_shared_coordinates (I : Finset (Fin d)) :
    ∀ K t ε : ℝ, 1 ≤ K → 0 < t → 0 < ε →
    ∃ r : ℝ, 0 < r ∧
      ∀ {n : Fin d → ℕ} (f : Tensor n → ℝ), (∀ x, 0 ≤ f x) →
      (∀ q, av (fun u : Factors n => detCost f (pureTensor u) q) ≤ r * mass f) →
      error I K t f ≤ ε * mass f := by
  induction I using Finset.induction_on with
  | empty =>
    intro K t ε hk ht he
    refine ⟨t*ε,by positivity,?_⟩
    intro n f hf hc
    exact le_of_mul_le_mul_left ((error_empty (K := K) ht hc).trans_eq (by ring)) ht
  | @insert i I hi ih =>
    intro K t ε hk ht he
    let L := 2*K^2
    let J := L^2
    have hK : 0 < K := by linarith
    have hL : 0 < L := by unfold L; positivity
    have hJ : 1 ≤ J := by
      have h1 : 1 ≤ L := by unfold L; nlinarith
      unfold J
      nlinarith
    have hJ0 : 0 < J := by linarith
    let h := min (1/L) (t/(4*J*L))
    have hh : 0 < h := by unfold h; positivity
    have hh' : h*L ≤ 1 := (le_div_iff₀ hL).mp (min_le_left _ _)
    have hht : 4*J*h*L ≤ t := by
      have hu : h ≤ t/(4*J*L) := min_le_right _ _
      linarith only [(le_div_iff₀ (by positivity : 0 < 4*J*L)).mp hu]
    let δ := ε/2
    have hd : 0 < δ := half_pos he
    obtain ⟨r,hr,hr'⟩ := ih J h (δ^3/(3+J)) hJ hh (by positivity)
    refine ⟨r,hr,?_⟩
    intro n f hf hc
    refine (error_step hk (L := L) (J := J) rfl rfl hh hh' hht hd hf hi).trans ?_
    have hu := mul_le_mul_of_nonneg_left (hr' f hf hc) (show 0 ≤ 3+J by positivity)
    have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ (δ^2)⁻¹ by positivity)
    refine (add_le_add_right hv (δ * mass f)).trans_eq ?_
    have hd' : ε = δ+δ := by unfold δ; ring
    rw [hd']
    field_simp


def bit (s a : ℝ) : ℝ := if s ≤ a then 1 else 0

lemma bit_min (s a b : ℝ) : bit s a * bit s b = bit s (min a b) := by
  unfold bit
  by_cases ha : s ≤ a <;> by_cases hb : s ≤ b <;> simp [ha,hb]

lemma level_weights (s : Finset ℝ) (h : ∀ a ∈ s, 0 ≤ a) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧ (∀ t ∈ s, w t ≠ 0 → 0 < t) ∧
      ∀ a ∈ s, ∑ t ∈ s, w t * bit t a = a := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0,by simp⟩
  | insert a s ha ih =>
    have ha0 := h a (Finset.mem_insert_self _ _)
    have hn : a ∉ s := fun hu => (ha a hu).false
    obtain ⟨w,hw,hp,he⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    have hu : ∑ t ∈ s, w t ≤ a := by
      rcases s.eq_empty_or_nonempty with hs | hs
      · simpa [hs]
      · have hh := he _ (s.max'_mem hs)
        rw [Finset.sum_congr (s₁ := s) (s₂ := s) rfl (g := w)
          (fun t ht => by simp [bit,Finset.le_max' s t ht])] at hh
        exact hh.le.trans (ha _ (s.max'_mem hs)).le
    have hnn := Finset.sum_nonneg hw
    let z : ℝ → ℝ := fun t => if t=a then a - ∑ x ∈ s, w x else w t
    have hz (t : ℝ) (ht : t ∈ s) : z t = w t := if_neg (ha t ht).ne
    refine ⟨z,?_,?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · simpa [z] using sub_nonneg.mpr hu
      · rw [hz t ht]; exact hw t ht
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · simp only [z,if_true]
        intro hne
        exact lt_of_le_of_ne ha0 (by intro heq; apply hne; linarith)
      · rw [hz t ht]; exact hp t ht
    · intro b hb
      rw [Finset.sum_insert hn, Finset.sum_congr (s₁ := s) (s₂ := s) rfl
        (g := fun t => w t * bit t b) (fun t ht => by rw [hz t ht])]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · have h₀ : (∑ t ∈ s, w t * bit t b) = ∑ t ∈ s, w t :=
          Finset.sum_congr rfl fun t ht => by simp [bit,(ha t ht).le]
        rw [h₀]
        simp [z,bit]
      · rw [he b hb]
        simp [bit,(ha b hb).not_ge]

lemma threshold_pair {s : Finset ℝ} {w : ℝ → ℝ}
    (he : ∀ a ∈ s, ∑ t ∈ s, w t * bit t a = a) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ∑ t ∈ s, w t * (bit t a * bit t b) = min a b := by
  simp_rw [bit_min]
  exact he _ (by rcases le_total a b with l | l
                 · rwa [min_eq_left l]
                 · rwa [min_eq_right l])

lemma threshold_corner {s : Finset ℝ} {w : ℝ → ℝ}
    (he : ∀ a ∈ s, ∑ t ∈ s, w t * bit t a = a)
    {a b c e : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (he' : e ∈ s) :
    (∑ t ∈ s, w t * (bit t a * bit t b * bit t c * (1 - bit t e))) =
      max (min (min a b) c - e) 0 := by
  have hm {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) : min u v ∈ s := by
    rcases le_total u v with l | l
    · rwa [min_eq_left l]
    · rwa [min_eq_right l]
  simp_rw [bit_min, mul_sub, mul_one,bit_min]
  rw [Finset.sum_sub_distrib,he _ (hm (hm ha hb) hc),he _ (hm (hm (hm ha hb) hc) he')]
  rcases le_total (min (min a b) c) e with h|h
  · rw [min_eq_left h,sub_self,max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

lemma av_sum {ι : Type} (s : Finset ι) (F : X → ι → ℝ) :
    av (fun x => ∑ i ∈ s, F x i) = ∑ i ∈ s, av (fun x => F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [av]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,av_add,ih]

lemma off_scale {K a b : ℝ} (hk : 1 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : ¬close K a b) :
    K * (a*b) ≤ a^2+b^2 ∧ K * min (a^2) (b^2) ≤ a^2+b^2 := by
  have hk0 : 0 ≤ K := by linarith
  have hl : min (a^2) (b^2) ≤ a*b := by
    rcases le_total a b with hu | hu
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  suffices h : K * (a*b) ≤ a^2 + b^2 from ⟨h,(mul_le_mul_of_nonneg_left hl hk0).trans h⟩
  unfold close at hn
  by_cases h₁ : a ≤ K*b
  · have h₂ : K*a < b := lt_of_not_ge fun h₂ => hn ⟨h₁,h₂⟩
    nlinarith [mul_le_mul_of_nonneg_right h₂.le hb,sq_nonneg a]
  · have h₂ := lt_of_not_ge h₁
    nlinarith [mul_le_mul_of_nonneg_right h₂.le ha,sq_nonneg b]

lemma edge_bound {K t a b : ℝ} (hk : 1 ≤ K) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b ≤ min (a^2) (b^2) + (K⁻¹ * (a^2+b^2) + t*a^2) + K * bad K t a b b a := by
  have hk0 : 0 < K := by linarith
  have h₀ : 0 ≤ K⁻¹ * (a^2+b^2) := by positivity
  have h₁ : 0 ≤ min (a^2) (b^2) := by positivity
  have h₂ := mul_nonneg hk0.le (bad_nn K t a b b a)
  by_cases h : close K a b
  · by_cases h' : bad K t a b b a < a^2
    · have hl := abs_le.mp (small_det h h h')
      rcases le_total (a^2) (b^2) with l | l
      · rw [min_eq_left l]; nlinarith [sq_nonneg (a-b),mul_nonneg ht.le (sq_nonneg a)]
      · rw [min_eq_right l]; nlinarith [sq_nonneg (a-b),mul_nonneg ht.le (sq_nonneg a)]
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_gt h') hk0.le
      linarith only [h₀,h₁,hh,mul_nonneg ht.le (sq_nonneg a),mul_le_mul_of_nonneg_left h.2 ha]
  · have hl : a*b ≤ K⁻¹ * (a^2+b^2) := by
      rw [← div_eq_inv_mul,le_div_iff₀ hk0,mul_comm]
      exact (off_scale hk ha hb h).1
    linarith [mul_nonneg ht.le (sq_nonneg a)]

lemma corner_bound {K t a b c e : ℝ} (hk : 1 ≤ K) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max (min (min (a^2) (b^2)) (c^2) - e^2) 0 ≤
      K⁻¹ * (a^2+b^2+c^2) + 4*t*a^2 + bad K t a b b a + bad K t a c c a + bad K t a b c e := by
  have hk0 : 0 < K := by linarith
  have h₀ : 0 ≤ K⁻¹ * (a^2+b^2+c^2) := by positivity
  have h₁ : 0 ≤ 4*t*a^2 := by positivity
  have h₂ := bad_nn K t a b b a
  have h₃ := bad_nn K t a c c a
  have h₄ := bad_nn K t a b c e
  have hu : min (min (a^2) (b^2)) (c^2) ≤ a^2 := (min_le_left _ _).trans (min_le_left _ _)
  refine max_le ?_ (by linarith)
  by_cases h : close K a b
  · by_cases g : close K a c
    · by_cases hu₁ : bad K t a b b a < a^2
      · by_cases hu₂ : bad K t a c c a < a^2
        · by_cases hu₃ : bad K t a b c e < a^2
          · have hl := (abs_le.mp (small_det h h hu₁)).2
            have hm := (abs_le.mp (small_det g g hu₂)).2
            have hn := (abs_le.mp (small_det h g hu₃)).1
            have hbc : a^2-t*a^2 ≤ b*c := by
              rcases le_total b c with h' | h' <;> nlinarith
            nlinarith [sq_nonneg (a-e)]
          · linarith [sq_nonneg e]
        · linarith [sq_nonneg e]
      · linarith [sq_nonneg e]
    · have hl : min (a^2) (c^2) ≤ K⁻¹ * (a^2+b^2+c^2) := by
        rw [← div_eq_inv_mul,le_div_iff₀ hk0,mul_comm]
        linarith [(off_scale hk ha hc g).2,sq_nonneg b]
      have hv : min (min (a^2) (b^2)) (c^2) ≤ min (a^2) (c^2) :=
        min_le_min_right _ (min_le_left _ _)
      linarith [sq_nonneg e]
  · have hl : min (a^2) (b^2) ≤ K⁻¹ * (a^2+b^2+c^2) := by
      rw [← div_eq_inv_mul,le_div_iff₀ hk0,mul_comm]
      linarith [(off_scale hk ha hb h).2,sq_nonneg c]
    linarith [min_le_left (min (a^2) (b^2)) (c^2),sq_nonneg e]

lemma av_prod (F : X × Y → ℝ) : av F = av (fun x => av fun y => F (x,y)) := by
  unfold av
  rw [← Finset.univ_product_univ,Finset.expect_product]

lemma av_splice (I : Finset (Fin d)) (F : Factors n → ℝ) :
    av (fun u => av fun v => F (splice I u v)) = av F := by
  let m : Factors n × Factors n → Factors n × Factors n :=
    fun p => (splice I p.1 p.2, splice I p.2 p.1)
  have hm : Function.Involutive m := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ I <;> simp [m,splice,h]
  let e : (Factors n × Factors n) ≃ (Factors n × Factors n) := ⟨m,m,hm,hm⟩
  have hu := av_equiv e (fun p => F p.1)
  rw [av_prod,av_prod (fun p : Factors n × Factors n => F p.1)] at hu
  simp only [av_const] at hu
  exact hu

lemma splice_all (u v : Factors n) : splice Finset.univ u v = u := by
  funext i; simp [splice]

lemma full_error (K t : ℝ) (f : Tensor n → ℝ) :
    error Finset.univ K t f =
      av (fun u : Factors n => av fun x =>
        bad K t (f x) (f (x+pureTensor u)) (f (x+pureTensor u)) (f x)) := by
  unfold error couple defect loss
  simp only [splice_all,av_const,add_assoc,tensor_dbl,add_zero]

def edgeLayer (step : U → G) (f : G → ℝ) :=
  av (fun u => av fun x => min (f x ^ 2) (f (x+step u) ^ 2))

def cornerLayer (I : Finset (Fin d)) (f : Tensor n → ℝ) :=
  couple I (fun u v => av fun x =>
    max (min (min (f x^2) (f (x+pureTensor u)^2)) (f (x+pureTensor v)^2) -
      f (x+pureTensor u+pureTensor v)^2) 0)

lemma edge_layer_le {K t : ℝ} (hk : 1 ≤ K) (ht : 0 < t) {f : Tensor n → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    walk pureTensor f ≤ edgeLayer pureTensor f +
      (K⁻¹ * (mass f + mass f) + t*mass f) + K * error Finset.univ K t f := by
  rw [full_error]
  have hh (u : Factors n) := mono fun x =>
    edge_bound hk ht (hf x) (hf (x+pureTensor u))
  have hu (u : Factors n) :
      av (fun x => f (x + pureTensor u)^2) = av (fun x => f x^2) :=
    av_shift _ (fun x => f x^2)
  have h := mono hh
  simp only [av_add,av_mul,hu,av_const] at h
  exact h

lemma corner_layer_le {K t : ℝ} (hk : 1 ≤ K) (ht : 0 < t) {f : Tensor n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (I : Finset (Fin d)) :
    cornerLayer I f ≤ K⁻¹ * (mass f + mass f + mass f) + 4*t*mass f +
      error Finset.univ K t f + error Finset.univ K t f + error I K t f := by
  rw [full_error]
  let F := fun u : Factors n => av fun x =>
    bad K t (f x) (f (x+pureTensor u)) (f (x+pureTensor u)) (f x)
  have hh (u v : Factors n) := mono fun x => corner_bound (e := f (x+pureTensor u+pureTensor v))
    hk ht (hf x) (hf (x+pureTensor u)) (hf (x+pureTensor v))
  have hu (u : Factors n) :
      av (fun x => f (x + pureTensor u)^2) = av (fun x => f x^2) :=
    av_shift _ (fun x => f x^2)
  have h := mono fun u => mono fun v => hh u (splice I u v)
  simp only [av_add,av_mul,hu,av_const] at h
  rw [av_splice I F] at h
  exact h

def cut (f : X → ℝ) (t : ℝ) (x : X) : ℝ := bit t (f x ^ 2)

def corners (I : Finset (Fin d)) (g : Tensor n → ℝ) : ℝ :=
  couple I (fun u v => av fun x =>
    g x * g (x+pureTensor u) * g (x+pureTensor v) * (1-g (x+pureTensor u+pureTensor v)))

lemma cut_bit (f : X → ℝ) (t : ℝ) (x : X) : cut f t x = 0 ∨ cut f t x = 1 := by
  unfold cut bit
  split <;> simp

lemma layer_mass {s : Finset ℝ} {w : ℝ → ℝ}
    (he : ∀ a ∈ s, ∑ t ∈ s, w t * bit t a = a)
    (f : G → ℝ) (hs : ∀ x, f x^2 ∈ s) :
    ∑ t ∈ s, w t * mass (cut f t) = mass f := by
  unfold mass
  simp_rw [← av_mul,← av_sum]
  refine congrAv fun x => ?_
  refine (Finset.sum_congr rfl (fun t _ => ?_)).trans (he _ (hs x))
  change w t * cut f t x ^ 2 = w t * cut f t x
  rcases cut_bit f t x with h | h <;> simp [h]

lemma layer_edge {s : Finset ℝ} {w : ℝ → ℝ} (step : U → G)
    (he : ∀ a ∈ s, ∑ t ∈ s, w t * bit t a = a)
    (f : G → ℝ) (hs : ∀ x, f x^2 ∈ s) :
    ∑ t ∈ s, w t * walk step (cut f t) = edgeLayer step f := by
  unfold walk corr edgeLayer
  simp_rw [← av_mul,← av_sum]
  exact congrAv fun u => congrAv fun x => threshold_pair he (hs x) (hs (x+step u))

lemma layer_corner {s : Finset ℝ} {w : ℝ → ℝ} (I : Finset (Fin d))
    (he : ∀ a ∈ s, ∑ t ∈ s, w t * bit t a = a)
    (f : Tensor n → ℝ) (hs : ∀ x, f x^2 ∈ s) :
    ∑ t ∈ s, w t * corners I (cut f t) = cornerLayer I f := by
  unfold corners cornerLayer couple
  simp_rw [← av_mul,← av_sum]
  exact congrAv fun u => congrAv fun v => congrAv fun x =>
    threshold_corner he (hs x) (hs (x+pureTensor u)) (hs (x+pureTensor (splice I u v)))
      (hs (x+pureTensor u+pureTensor (splice I u v)))

lemma corner_nonneg {g : Tensor n → ℝ} (hg : ∀ x, g x = 0 ∨ g x = 1)
    (I : Finset (Fin d)) : 0 ≤ corners I g := by
  have h0 : ∀ x, 0 ≤ g x := by intro x; rcases hg x with h|h <;> simp [h]
  have h1 : ∀ x, 0 ≤ 1-g x := by intro x; rcases hg x with h|h <;> simp [h]
  exact av_nn fun _ => av_nn fun _ => av_nn fun _ => mul_nonneg
    (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _)) (h1 _)

def tidy (η ε : ℝ) (g : Tensor n → ℝ) : Prop :=
  (∀ x, g x = 0 ∨ g x = 1) ∧ 0 < mass g ∧ η * mass g ≤ walk pureTensor g ∧
  ∀ I, corners I g ≤ ε * mass g

lemma select_layer {A : Set (Tensor n)} {f : Tensor n → ℝ} {m : ℕ}
    (hA : cover A f m) {η ε : ℝ} (he : 0 < ε) (hη : 0 < η)
    (h : η * mass f + ε⁻¹ * ∑ I, cornerLayer I f < edgeLayer pureTensor f) :
    ∃ g : Tensor n → ℝ, cover A g m ∧ tidy η ε g := by
  classical
  let s := Finset.univ.image (fun x => f x^2)
  have hs : ∀ x, f x^2 ∈ s := fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨w, hw, hp, hc⟩ := level_weights s (by
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact sq_nonneg _)
  obtain ⟨t,ht,htw,hg⟩ : ∃ t ∈ s, w t ≠ 0 ∧
      η * mass (cut f t) + ε⁻¹ * ∑ I, corners I (cut f t) < walk pureTensor (cut f t) := by
    by_contra! hn
    have hu : ∑ t ∈ s, w t * walk pureTensor (cut f t) ≤
        ∑ t ∈ s, w t * (η * mass (cut f t) + ε⁻¹ * ∑ I, corners I (cut f t)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      by_cases hz : w t = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hn t ht hz) (hw t ht)
    simp only [mul_add,mul_left_comm (w _) η,mul_left_comm (w _) ε⁻¹,Finset.sum_add_distrib,
      ← Finset.mul_sum,layer_edge pureTensor hc f hs,layer_mass hc f hs] at hu
    have hq : ∑ t ∈ s, w t * ∑ I, corners I (cut f t) = ∑ I, cornerLayer I f := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [layer_corner _ hc f hs]
    rw [hq] at hu
    exact h.not_ge hu
  obtain ⟨S,hS,hSf⟩ := hA
  have hcv : cover A (cut f t) m := by
    refine ⟨S,hS,fun x hx => hSf _ ?_⟩
    intro hz
    exact hx (by simp [cut,bit,hz,not_le.mpr (hp t ht htw)])
  have hb := cut_bit f t
  have h₁ := walk_le pureTensor (cut f t)
  have h₂ : 0 ≤ ∑ I, corners I (cut f t) := Finset.sum_nonneg fun I _ => corner_nonneg hb I
  have h₃ : 0 ≤ mass (cut f t) := av_nn fun _ => sq_nonneg _
  have h₄ : 0 ≤ ε⁻¹ * ∑ I, corners I (cut f t) := mul_nonneg (by positivity) h₂
  have h₅ := mul_nonneg hη.le h₃
  refine ⟨cut f t, hcv,hb,by linarith,by linarith,?_⟩
  intro I
  refine (Finset.single_le_sum (f := fun J => corners J (cut f t))
    (fun J _ => corner_nonneg hb J) (Finset.mem_univ I)).trans ?_
  rw [← div_le_iff₀' he, div_eq_inv_mul]
  linarith

lemma all_errors (d : ℕ) {K t ε : ℝ} (hk : 1 ≤ K) (ht : 0 < t) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {n : Fin d → ℕ} (f : Tensor n → ℝ), (∀ x, 0 ≤ f x) →
      (∀ q, av (fun u : Factors n => detCost f (pureTensor u) q) ≤ r * mass f) →
      ∀ I, error I K t f ≤ ε * mass f := by
  classical
  choose r hr H using fun I : Finset (Fin d) => remove_shared_coordinates I K t ε hk ht he
  obtain ⟨J,_,hJ⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset (Fin d))) r
    Finset.univ_nonempty
  refine ⟨r J,hr J,?_⟩
  intro n f hf hc I
  exact H I f hf (fun q => (hc q).trans
    (mul_le_mul_of_nonneg_right (hJ I (Finset.mem_univ _)) (av_nn fun _ => sq_nonneg _)))

lemma choose_accuracy (d : ℕ) {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (4 + ε⁻¹ * ((Fintype.card (Finset (Fin d)) : ℝ) * 10)) * t < η/2 := by
  let c := 4 + ε⁻¹ * ((Fintype.card (Finset (Fin d)) : ℝ) * 10)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min 1 (η/4/c),by positivity,min_le_left _ _,?_⟩
  have hl := (le_div_iff₀ hc).mp (min_le_right (1:ℝ) (η/4/c))
  change c * min 1 (η/4/c) < η/2
  linarith

lemma layer_estimates {η ε t : ℝ} (he : 0 < ε) (ht : 0 < t) (ht1 : t ≤ 1)
    (ht' : (4 + ε⁻¹ * ((Fintype.card (Finset (Fin d)) : ℝ) * 10)) * t < η/2)
    {f : Tensor n → ℝ} (hf : ∀ x, 0 ≤ f x) (hm : 0 < mass f)
    (hw : η * mass f ≤ walk pureTensor f)
    (herr : ∀ I, error I t⁻¹ t f ≤ t^2 * mass f) :
    η/2 * mass f + ε⁻¹ * ∑ I, cornerLayer I f < edgeLayer pureTensor f := by
  have hk : 1 ≤ t⁻¹ := one_le_inv₀ ht |>.mpr ht1
  have h₁ : η * mass f ≤ edgeLayer pureTensor f + 4*t*mass f := by
    have hl := edge_layer_le hk ht hf
    rw [inv_inv] at hl
    have hu := mul_le_mul_of_nonneg_left (herr Finset.univ) (show 0 ≤ t⁻¹ by positivity)
    have ht2 : t⁻¹ * (t^2 * mass f) = t*mass f := by field_simp
    linarith only [hw, hl, hu, ht2]
  have h₂ (I : Finset (Fin d)) : cornerLayer I f ≤ 10*t*mass f := by
    have hu := corner_layer_le hk ht hf I
    rw [inv_inv] at hu
    have hle : t^2 * mass f ≤ t * mass f := mul_le_mul_of_nonneg_right (by nlinarith) hm.le
    linarith only [hu,herr I,herr Finset.univ,hle]
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun I _ => h₂ I)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h₃
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ε⁻¹ by positivity),
    mul_lt_mul_of_pos_right ht' hm]

theorem smooth_to_rectangles (d : ℕ) {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
    ∀ {n : Fin d → ℕ} {A : Set (Tensor n)} {f : Tensor n → ℝ},
      (∀ x, 0 ≤ f x) → cover A f 1 → 0 < mass f → η * mass f ≤ walk pureTensor f →
      ∃ g : Tensor n → ℝ, cover A g m ∧ tidy (η/2) ε g := by
  obtain ⟨t,ht,ht1,ht'⟩ := choose_accuracy d hη he
  have hk : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  obtain ⟨r,hr,H⟩ := all_errors d hk ht (show 0 < t^2 by positivity)
  have hp : 0 < r/6 := by positivity
  obtain ⟨l,hl⟩ := exists_nat_gt (1/(r/6)^2)
  have hl' := (div_lt_iff₀ (by positivity : 0 < (r/6)^2)).mp hl
  refine ⟨2^l,by positivity,?_⟩
  intro n A f hf hcv hm hw
  obtain ⟨g,hg,hcg,hmg,hwg,hdg⟩ := smoothing pureTensor hp hf hcv hm l hl'
  have herr := H g hg (by intro q; exact (hdg q).trans_eq (by ring))
  refine select_layer hcg he (half_pos hη) ?_
  exact layer_estimates he ht ht1 ht' hg (by rwa [hmg]) (by rw [hmg]; exact hw.trans hwg) herr

open Classical in
def mark (A : Set X) (x : X) : ℝ := if x ∈ A then 1 else 0

lemma mark_cases (A : Set X) (x : X) : mark A x = 0 ∨ mark A x = 1 := by
  classical
  unfold mark
  split <;> simp

lemma mark_nn (A : Set X) (x : X) : 0 ≤ mark A x := by
  rcases mark_cases A x with h|h <;> simp [h]

lemma av_mark (A : Set X) : av (mark A) = (A.ncard : ℝ) / Fintype.card X := by
  classical
  unfold av mark
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
  have hs : Finset.univ.filter (fun x => x ∈ A) = (Set.toFinite A).toFinset := by
    ext x; simp
  rw [hs,Set.ncard_eq_toFinset_card A (Set.toFinite A)]

lemma mark_mass (A : Set G) : mass (mark A) = av (mark A) := by
  exact congrAv fun x => by rcases mark_cases A x with h|h <;> simp [h]

lemma mark_mul (C A : Set X) (x : X) : mark C x * mark A x = mark (A ∩ C) x := by
  classical
  by_cases h : x ∈ C <;> simp [mark,h]

lemma mark_cover (A : Set G) : cover A (mark A) 1 := by
  classical
  refine ⟨{0},by simp,fun x hx => ⟨0,by simp,?_⟩⟩
  by_contra hn
  rw [add_zero] at hn
  exact hx (by simp [mark,hn])

lemma mark_pos {A : Set G} (h : A.Nonempty) : 0 < mass (mark A) := by
  rw [mark_mass,av_mark]
  exact div_pos (by exact_mod_cast (Set.ncard_pos (Set.toFinite A)).mpr h)
    (by exact_mod_cast Fintype.card_pos)

lemma mark_walk {A : Set (Tensor n)} {η : ℝ} (hη : η ≤ 1) (hA : ClosedAt A η) :
    η * mass (mark A) ≤ walk pureTensor (mark A) := by
  classical
  have hc := closedAt_count_all A η hη hA
  let s := (Set.toFinite A).toFinset
  let T : Finset (Factors n) := Finset.univ
  have hp : (0:ℝ) < Fintype.card (Factors n) := by positivity
  have hn : (0:ℝ) < Fintype.card (Tensor n) := by positivity
  have he : ∑ u : Factors n, ∑ x, mark A x * mark A (x + pureTensor u) =
      (((s ×ˢ T).filter (fun p => p.1 + pureTensor p.2 ∈ s)).card : ℝ) := by
    rw [Finset.sum_comm]
    have hsum : ∀ (x : Tensor n), (∑ u : Factors n, mark A x * mark A (x+pureTensor u)) =
        if x ∈ s then (∑ u ∈ T, mark A (x+pureTensor u)) else 0 := by
      intro x
      by_cases hx : x ∈ A <;> simp [s,T,mark,hx]
    simp_rw [hsum]
    rw [← Finset.sum_filter]
    have hfs : Finset.univ.filter (fun x => x ∈ s) = s := by ext x; simp
    rw [hfs,← Finset.sum_product' (f := fun x u => mark A (x+pureTensor u))]
    simp only [mark,Finset.sum_boole,s,Set.Finite.mem_toFinset]
  rw [mark_mass,av_mark,Set.ncard_eq_toFinset_card A (Set.toFinite A)]
  unfold walk corr av
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  rw [he]
  apply le_of_mul_le_mul_right _ (mul_pos hn hp)
  calc
    _ = η * (s.card : ℝ) * Fintype.card (Factors n) := by unfold s; field_simp
    _ ≤ _ := hc.trans_eq (by unfold s T; field_simp)

def translate (t : G) (C : Set G) : Set G := {x | x-t ∈ C}

lemma translate_mark (C : Set G) (t x : G) : mark (translate t C) (x+t) = mark C x := by
  classical
  simp [mark,translate]

lemma translate_simple {k : ℕ} {C : Set (Tensor n)} (h : IsSimple C k) (t : Tensor n) :
    IsSimple (translate t C) k := by
  obtain ⟨v,H,hH,hC⟩ := h
  refine ⟨t+v,H,hH,?_⟩
  ext x
  simp only [translate,Set.mem_ofPred_eq,hC,sub_add_eq_sub_sub]

lemma translate_av (C : Set G) (t : G) : av (mark (translate t C)) = av (mark C) := by
  rw [← av_shift t (mark _)]
  exact congrAv fun x => translate_mark C t x

lemma translate_inter (C A : Set G) (t : G) :
    av (mark (A ∩ translate t C)) = av (fun x => mark C x * mark A (x+t)) := by
  rw [← av_shift t (mark _)]
  exact congrAv fun x => by rw [← mark_mul,translate_mark]

lemma simple_volume {k : ℕ} {C : Set (Tensor n)} (h : IsSimple C k) : 0 < av (mark C) := by
  have hn : C.Nonempty := by
    obtain ⟨v,H,_,rfl⟩ := h
    refine ⟨v,?_⟩
    intro I _ b
    rw [sub_self]
    exact (H I).zero_mem
  rw [← mark_mass]
  exact mark_pos hn

lemma transfer {k m : ℕ} {A C : Set (Tensor n)} {g : Tensor n → ℝ}
    {ρ : ℝ} (hr : 0 < ρ) (hm : 0 < m) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hcv : cover A g m) (hc : IsSimple C k)
    (h : ρ * av (mark C) ≤ av (fun x => mark C x * g x)) :
    ∃ D : Set (Tensor n), IsSimple D k ∧
      (ρ/(2*m)) * (D.ncard : ℝ) ≤ ((A ∩ D).ncard : ℝ) := by
  classical
  obtain ⟨S,hS,hf⟩ := hcv
  by_contra! hn
  have ht (t : Tensor n) :
      av (fun x => mark C x * mark A (x+t)) ≤ (ρ/(2*m))*av (mark C) := by
    rw [← translate_inter,← translate_av C t,av_mark,av_mark,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hn _ (translate_simple hc t)).le (by positivity)
  have hle : av (fun x => mark C x * g x) ≤
      av (fun x => ∑ t ∈ S, mark C x * mark A (x+t)) := by
    apply mono
    intro x
    have hp (t : Tensor n) (_ : t ∈ S) := mul_nonneg (mark_nn C x) (mark_nn A (x+t))
    rcases hg x with hx|hx
    · rw [hx,mul_zero]; exact Finset.sum_nonneg hp
    · obtain ⟨t,ht',ha⟩ := hf x (by rw [hx]; exact one_ne_zero)
      have he : mark A (x+t) = 1 := by simp [mark,ha]
      rw [hx,← he]
      exact Finset.single_le_sum hp ht'
  rw [av_sum S (fun x t => mark C x * mark A (x+t))] at hle
  have hu := (h.trans hle).trans (Finset.sum_le_sum (fun t _ => ht t))
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  have hv := simple_volume hc
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hg' := hu.trans (mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ m by exact_mod_cast hS)
    (show 0 ≤ ρ/(2*m)*av (mark C) by positivity))
  have hq : (m : ℝ) * (ρ/(2*m)*av (mark C)) = ρ*av (mark C)/2 := by field_simp
  linarith only [hg',hq,mul_pos hr hv]

def TidyStructure : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ η : ℝ, 0 < η →
    ∃ (ε : ℝ) (k : ℕ) (ρ : ℝ), 0 < ε ∧ 0 < ρ ∧
    ∀ {n : Fin d → ℕ}, (∀ i, 0 < n i) →
    ∀ g : Tensor n → ℝ, tidy η ε g →
      ∃ C : Set (Tensor n), IsSimple C k ∧
        ρ * av (mark C) ≤ av (fun x => mark C x * g x)

theorem reduction (H : TidyStructure) : type_of% @OMA.S_arxiv_1809_10938.main := by
  intro η hη d hd
  by_cases hη1 : 1 < η
  · refine ⟨0,1,zero_lt_one,?_⟩
    intro n hn A hA
    exact False.elim (OMA.R_arxiv_1809_10938_R1.not_closedAt_of_one_lt hη1 hn hA)
  obtain ⟨ε,k,ρ,he,hr,hstruct⟩ := H d hd (η/2) (half_pos hη)
  obtain ⟨m,hm,hs⟩ := smooth_to_rectangles d hη he
  refine ⟨k,ρ/(2*m),by positivity,?_⟩
  intro n hn A hA
  obtain ⟨g,hcv,hg⟩ := hs (mark_nn A) (mark_cover A) (mark_pos hA.1)
    (mark_walk (le_of_not_gt hη1) hA)
  obtain ⟨C,hC,hρ⟩ := hstruct hn g hg
  exact transfer hr hm hg.1 hcv hC hρ

/-- Summing the two orientations of all edges across a cut. -/
lemma split_edges {ι : Type} (E : ι → ι → ℝ) (sym : ∀ x y, E x y = E y x)
    {S C : Finset ι} [DecidableEq ι] (hC : C ⊆ S) :
    ∑ x ∈ S, ∑ y ∈ S, E x y =
      (∑ x ∈ C, ∑ y ∈ C, E x y) + 2 * (∑ x ∈ C, ∑ y ∈ S \ C, E x y) +
        ∑ x ∈ S \ C, ∑ y ∈ S \ C, E x y := by
  have hu (F : ι → ℝ) :
      ∑ i ∈ S, F i = (∑ i ∈ C, F i) + ∑ i ∈ S \ C, F i :=
    by rw [add_comm,Finset.sum_sdiff hC]
  have hv : ∑ x ∈ S \ C, ∑ y ∈ C, E x y = ∑ x ∈ C, ∑ y ∈ S \ C, E x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => sym y x
  rw [hu]
  simp_rw [hu (E _),Finset.sum_add_distrib,hv]
  ring

/-- Clustering with a scale chosen separately for each centre. -/
lemma cluster_bound {ι : Type} (B : Finset ι) (E d : ι → ι → ℝ) (p D : ι → ℝ)
    (nn : ∀ x y, 0 ≤ E x y) (sym : ∀ x y, E x y = E y x)
    (pn : ∀ x, 0 ≤ p x) (pu : ∀ x, p x ≤ 1)
    (peq : ∀ x, ∑ y ∈ B, E x y = p x)
    (dn : ∀ x y, 0 ≤ d x y) (dz : ∀ x, d x x = 0)
    (tr : ∀ x y z, d x z ≤ d x y + d y z) (Dn : ∀ x, 0 ≤ D x)
    (a b κ : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : κ ≤ 1)
    (gap : ∀ x ∈ B, D x ≤ b → ∃ r, b ≤ r ∧ r ≤ a ∧
      ∀ y ∈ B, D y ≤ b → d x y ≤ r → d x y ≤ r/2)
    (inside : ∀ x ∈ B, ∀ C : Finset ι, C ⊆ B → C.Nonempty →
      (∀ y ∈ C, p y ≤ p x ∧ d x y ≤ a) →
      ∑ z ∈ C, ∑ y ∈ C, E z y ≤ ∑ z ∈ C, ((1-κ)*p z + a)) :
    ∑ x ∈ B, ∑ y ∈ B, E x y ≤
    ∑ x ∈ B, ((1-κ)*p x + a + (4/b)*(D x + ∑ y ∈ B, E x y * d x y)) := by
  classical
  let cost := fun x => (4/b)*(D x + ∑ y ∈ B, E x y * d x y)
  let bound := fun x => (1-κ)*p x + a + cost x
  have hs (x : ι) : 0 ≤ ∑ y ∈ B, E x y * d x y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (nn x y) (dn x y)
  have hc (x : ι) : 0 ≤ cost x := mul_nonneg (by positivity) (add_nonneg (Dn x) (hs x))
  have aux (S : Finset ι) (hS : S ⊆ B) :
      ∑ x ∈ S, ∑ y ∈ S, E x y ≤ ∑ x ∈ S, bound x := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    have cut (C : Finset ι) (hC : C ⊆ S) (hne : C.Nonempty)
        (hu : (∑ x ∈ C, ∑ y ∈ C, E x y) + 2*(∑ x ∈ C, ∑ y ∈ S \ C, E x y) ≤
          ∑ x ∈ C, bound x) :
        ∑ x ∈ S, ∑ y ∈ S, E x y ≤ ∑ x ∈ S, bound x := by
      obtain ⟨x,hx⟩ := hne
      have hlt : S \ C ⊂ S :=
        ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h (hC hx))).2 hx⟩
      rw [split_edges E sym hC]
      exact (add_le_add hu (ih _ hlt (Finset.sdiff_subset.trans hS))).trans_eq
        (by rw [add_comm,Finset.sum_sdiff hC])
    by_cases hgood : ∀ x ∈ S, D x ≤ b
    · obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S p h0
      obtain ⟨r,hr,hr',hr''⟩ := gap x (hS hx) (hgood x hx)
      let C := S.filter fun y => d x y ≤ r
      have hC : C ⊆ S := Finset.filter_subset _ _
      have hne : C.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,by rw [dz]; linarith⟩⟩
      apply cut C hC hne
      have hin := inside x (hS hx) C (hC.trans hS) hne (fun y hy =>
        ⟨hmax y (hC hy), (Finset.mem_filter.mp hy).2.trans hr'⟩)
      have hout (z : ι) (hz : z ∈ C) : 2*(∑ y ∈ S \ C, E z y) ≤ cost z := by
        have hd : d x z ≤ r/2 := hr'' z (hS (hC hz)) (hgood z (hC hz))
          (Finset.mem_filter.mp hz).2
        have hu : (b/2)*(∑ y ∈ S \ C, E z y) ≤ ∑ y ∈ B, E z y * d z y := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum (g := fun y => E z y * d z y) ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans hS)
              (fun y _ _ => mul_nonneg (nn z y) (dn z y)))
          intro y hy
          obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
          have hfar : r < d x y := lt_of_not_ge fun h => hy' (Finset.mem_filter.mpr ⟨hy,h⟩)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [tr x z y]) (nn z y)
        unfold cost
        rw [div_mul_eq_mul_div,le_div_iff₀ hb]
        linarith only [hu,Dn z]
      unfold bound
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      exact add_le_add hin (Finset.sum_le_sum hout)
    · push Not at hgood
      obtain ⟨x,hx,hbad⟩ := hgood
      apply cut {x} (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)
      simp only [Finset.sum_singleton]
      have hu : ∑ y ∈ S \ {x}, E x y ≤ p x := by
        rw [← peq x]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans hS)
          (fun y _ _ => nn x y)
      have hv : E x x ≤ p x := by
        rw [← peq x]
        exact Finset.single_le_sum (f := E x) (fun y _ => nn x y) (hS hx)
      have hcost : 4 ≤ cost x := by
        unfold cost
        rw [div_mul_eq_mul_div,le_div_iff₀ hb]
        linarith [hs x]
      unfold bound
      linarith [mul_nonneg (sub_nonneg.mpr hk) (pn x),pu x]
  exact aux B (Finset.Subset.refl _)

def Boolean (F : X → ℝ) := ∀ u, F u = 0 ∨ F u = 1

lemma Boolean.nn {F : X → ℝ} (h : Boolean F) (u : X) : 0 ≤ F u := by
  rcases h u with hu|hu <;> simp [hu]

lemma Boolean.le {F : X → ℝ} (h : Boolean F) (u : X) : F u ≤ 1 := by
  rcases h u with hu|hu <;> simp [hu]

lemma Boolean.one {F : X → ℝ} (h : Boolean F) {u : X} (hu : F u ≠ 0) : F u = 1 :=
  (h u).resolve_left hu

def diff (F H : X → ℝ) := av (fun u => F u * (1-H u))

lemma diff_nn {F H : X → ℝ} (hF : Boolean F) (hH : Boolean H) : 0 ≤ diff F H :=
  av_nn fun u => mul_nonneg (hF.nn u) (sub_nonneg.mpr (hH.le u))

lemma diff_refl {F : X → ℝ} (hF : Boolean F) : diff F F = 0 := by
  have hh (x : X) : F x * (1-F x) = 0 := by rcases hF x with hx|hx <;> simp [hx]
  simp [diff,hh,av]

lemma diff_tri {F H J : X → ℝ} (hF : Boolean F) (hH : Boolean H) (hJ : Boolean J) :
    diff F J ≤ diff F H + diff H J := by
  unfold diff
  rw [← av_add]
  apply mono
  intro x
  rcases hF x with hf|hf <;> rcases hH x with hh|hh <;> rcases hJ x with hj|hj <;>
    norm_num [hf,hh,hj]

lemma diff_comm (F H : X → ℝ) : diff F H = av F - av H + diff H F := by
  unfold diff
  rw [← av_sub,← av_add]
  exact congrAv fun x => by ring

def slot (i : Fin d) (u v : Factors n) : Factors n := Function.update u i (v i)

def joinAt (i : Fin d) (u v : Factors n) : Factors n := Function.update u i (u i+v i)

def violations (i : Fin d) (F : Factors n → ℝ) : ℝ :=
  av fun u => av fun v => F u * F (slot i u v) * (1 - F (joinAt i u v))

def total (F : Factors n → ℝ) := ∑ i, violations i F

lemma violation_nn (i : Fin d) {F : Factors n → ℝ} (hF : Boolean F) :
    0 ≤ violations i F :=
  av_nn fun u => av_nn fun v => mul_nonneg (mul_nonneg (hF.nn _) (hF.nn _))
    (sub_nonneg.mpr (hF.le _))

lemma total_nn {F : Factors n → ℝ} (hF : Boolean F) : 0 ≤ total F :=
  Finset.sum_nonneg fun i _ => violation_nn i hF

def Gap (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧
    ∀ {n : Fin d → ℕ} (F : Factors n → ℝ), Boolean F → total F ≤ b →
      ∃ r, b ≤ r ∧ r ≤ a ∧
        ∀ H : Factors n → ℝ, Boolean H → total H ≤ b → diff F H ≤ r → diff F H ≤ r/2

def profile (g : Tensor n → ℝ) (x : Tensor n) (u : Factors n) : ℝ :=
  g (x+pureTensor u)

lemma prof_bool {g : Tensor n → ℝ} (hg : Boolean g) (x : Tensor n) : Boolean (profile g x) :=
  fun _ => hg _

def kernel (p q : Tensor n) : ℝ :=
  av (fun u : Factors n => if p + pureTensor u = q then (1:ℝ) else 0)

lemma kernel_nn (p q : Tensor n) : 0 ≤ kernel p q :=
  av_nn fun u => by split <;> norm_num

lemma kernel_comm (p q : Tensor n) : kernel p q = kernel q p := by
  apply congrAv
  intro u
  have hu : ∀ x y : Tensor n, x+pureTensor u=y → y+pureTensor u=x := by
    rintro x _ rfl
    rw [add_assoc,tensor_dbl,add_zero]
  simp only [show p + pureTensor u = q ↔ q + pureTensor u = p from ⟨hu _ _,hu _ _⟩]

lemma kernel_integral (p : Tensor n) (B : Finset (Tensor n)) (F : Tensor n → ℝ) :
    ∑ q ∈ B, kernel p q * F q =
      av (fun u : Factors n => mark (B : Set (Tensor n)) (p+pureTensor u) * F (p+pureTensor u)) := by
  classical
  unfold kernel
  simp_rw [← mul_av,← av_sum]
  refine congrAv fun u => ?_
  by_cases h : p+pureTensor u ∈ B <;> simp [mark,ite_mul,h]

lemma kernel_sum (p : Tensor n) (B : Finset (Tensor n)) :
    ∑ q ∈ B, kernel p q = av (profile (mark (B : Set (Tensor n))) p) := by
  have h := kernel_integral p B (fun _ => 1)
  simp only [mul_one] at h
  exact h

lemma kernel_sum_on {B : Finset (Tensor n)} {g : Tensor n → ℝ}
    (hg : mark (B : Set (Tensor n)) = g) (p : Tensor n) :
    ∑ q ∈ B, kernel p q = av (profile g p) := by rw [kernel_sum,hg]

lemma sum_roots (B : Finset (Tensor n)) (F : Tensor n → ℝ) :
    ∑ x ∈ B, F x = Fintype.card (Tensor n) *
    av (fun x => mark (B : Set (Tensor n)) x * F x) := by
  classical
  unfold av
  rw [Fintype.card_mul_expect]
  simp [mark,ite_mul,← Finset.sum_filter]

lemma sum_degrees {B : Finset (Tensor n)} {g : Tensor n → ℝ}
    (hg : mark (B : Set (Tensor n)) = g) :
    ∑ x ∈ B, av (profile g x) = Fintype.card (Tensor n) * walk pureTensor g := by
  rw [sum_roots,hg]
  unfold walk corr profile
  simp_rw [← av_mul]
  rw [av_swap]

lemma sum_stability {B : Finset (Tensor n)} {g : Tensor n → ℝ}
    (hg : mark (B : Set (Tensor n)) = g) :
    ∑ x ∈ B, ∑ y ∈ B, kernel x y * diff (profile g x) (profile g y) =
      Fintype.card (Tensor n) * corners ∅ g := by
  have hu (x : Tensor n) :
      ∑ y ∈ B, kernel x y * diff (profile g x) (profile g y) =
        av (fun u => g (x+pureTensor u) * diff (profile g x) (profile g (x+pureTensor u))) := by
    rw [kernel_integral x B (fun y => diff (profile g x) (profile g y)),hg]
  have he (u v : Factors n) : splice ∅ u v = v := by funext i; simp [splice]
  rw [sum_roots,hg]
  apply congrArg (fun z : ℝ => (Fintype.card (Tensor n) : ℝ) * z)
  simp only [hu]
  simp only [diff,profile,corners,couple,he,← av_mul,← mul_assoc]
  rw [av_swap]
  exact congrAv fun u => av_swap _

lemma splice_slot (i : Fin d) (u v : Factors n) :
    splice (Finset.univ.erase i) u v = slot i u v := by
  funext j
  by_cases h : j=i
  · subst j; simp [splice,slot]
  · simp [splice,slot,h]

lemma join_pure (i : Fin d) (u v : Factors n) :
    pureTensor (joinAt i u v) = pureTensor u + pureTensor (slot i u v) := by
  simpa only [joinAt,slot,Function.update_eq_self] using tensor_update u i (u i) (v i)

lemma sum_violations {B : Finset (Tensor n)} {g : Tensor n → ℝ}
    (hg : mark (B : Set (Tensor n)) = g) (i : Fin d) :
    ∑ x ∈ B, violations i (profile g x) =
      Fintype.card (Tensor n) * corners (Finset.univ.erase i) g := by
  rw [sum_roots,hg]
  apply congrArg (fun z : ℝ => (Fintype.card (Tensor n) : ℝ) * z)
  simp only [violations,profile,corners,couple,splice_slot,join_pure,← av_mul,← mul_assoc,add_assoc]
  rw [av_swap]
  exact congrAv fun u => av_swap _

/-- A weakening of the many-direction near-perfect closure conclusion of Gowers and Janzer,
Corollary 1.11. A direction submultiset is given by an indicator on the tuples. -/
def Near (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
    ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
    ∀ {n : Fin d → ℕ}, (∀ i, 0 < n i) →
    ∀ (F : Factors n → ℝ), Boolean F → δ ≤ av F →
    ∀ (C : Finset (Tensor n)), C.Nonempty →
      (1-κ) * av F * C.card ≤
        ∑ z ∈ C, av (fun u => F u * profile (mark (C : Set (Tensor n))) z u) →
      ∃ L : Set (Tensor n), IsSimple L k ∧
        ρ * av (mark L) ≤ av (fun x => mark L x * mark (C : Set (Tensor n)) x)

lemma cluster_inside {A : Finset (Tensor n)} {g : Tensor n → ℝ}
    (hmark : mark (A : Set (Tensor n)) = g) (hg : Boolean g)
    {κ δ a : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) (ha : a = κ*δ)
    (hno : ∀ (F : Factors n → ℝ), Boolean F → δ ≤ av F →
      ∀ C : Finset (Tensor n), C ⊆ A → C.Nonempty →
      (∑ z ∈ C, av (fun u => F u * profile (mark (C : Set (Tensor n))) z u)) <
        (1-κ) * av F * C.card)
    (x : Tensor n) (_hx : x ∈ A) (C : Finset (Tensor n)) (hC : C ⊆ A) (hne : C.Nonempty)
    (hxy : ∀ y ∈ C, av (profile g y) ≤ av (profile g x) ∧
      diff (profile g x) (profile g y) ≤ a) :
    ∑ z ∈ C, ∑ y ∈ C, kernel z y ≤ ∑ z ∈ C, ((1-κ)*av (profile g z) + a) := by
  classical
  let H := fun z => profile (mark (C : Set (Tensor n))) z
  let F := profile g x
  have hp (z : Tensor n) (u : Factors n) : H z u ≤ profile g z u := by
    unfold H profile
    rw [← hmark]
    by_cases h : z+pureTensor u ∈ C
    · simp [mark,h,hC h]
    · simp only [mark,Finset.mem_coe,h,if_false]
      split <;> norm_num
  by_cases h : δ ≤ av F
  · have he (z : Tensor n) (hz : z ∈ C) :
        ∑ y ∈ C, kernel z y ≤
        av (fun u => F u * H z u) + (av (profile g z) - av F + a) := by
      have hv : av (H z) ≤ av (fun u => F u * H z u) + diff (profile g z) F := by
        unfold diff
        rw [← av_add]
        apply mono
        intro u
        have hl : F u ≤ 1 := (prof_bool hg x).le u
        linarith only [mul_le_mul_of_nonneg_right (hp z u) (sub_nonneg.mpr hl)]
      rw [diff_comm] at hv
      rw [kernel_sum]
      have hd : diff F (profile g z) ≤ a := (hxy z hz).2
      exact hv.trans (by linarith)
    have hu := Finset.sum_le_sum he
    rw [Finset.sum_add_distrib] at hu
    have hsum := (hno F (prof_bool hg x) h C hC hne).le
    have hh : (1-κ)*av F*C.card = ∑ _z ∈ C, (1-κ)*av F := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    rw [hh] at hsum
    refine hu.trans ((add_le_add_left hsum _).trans ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z hz => by
      have hl : av (profile g z) ≤ av F := (hxy z hz).1
      linarith only [mul_le_mul_of_nonneg_left hl hk.le]
  · refine Finset.sum_le_sum fun z hz => ?_
    rw [kernel_sum]
    refine (mono (hp z)).trans ?_
    have hl : av (profile g z) < δ := lt_of_le_of_lt (hxy z hz).1 (lt_of_not_ge h)
    rw [ha]
    linarith only [mul_lt_mul_of_pos_left hl hk]

lemma no_cluster {A : Finset (Tensor n)} {g : Tensor n → ℝ}
    (hmark : mark (A : Set (Tensor n)) = g) (hg : Boolean g)
    {κ a b : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) (ha : 0 < a) (hb : 0 < b)
    {η ε : ℝ} (ht : tidy η ε g)
    (gap : ∀ F : Factors n → ℝ, Boolean F → total F ≤ b →
      ∃ r, b ≤ r ∧ r ≤ a ∧
        ∀ H : Factors n → ℝ, Boolean H → total H ≤ b → diff F H ≤ r → diff F H ≤ r/2)
    (hin : ∀ x ∈ A, ∀ C : Finset (Tensor n), C ⊆ A → C.Nonempty →
        (∀ y ∈ C, av (profile g y) ≤ av (profile g x) ∧ diff (profile g x) (profile g y) ≤ a) →
        ∑ z ∈ C, ∑ y ∈ C, kernel z y ≤ ∑ z ∈ C, ((1-κ)*av (profile g z) + a)) :
    κ * η ≤ a + 4/b * (d+1) * ε := by
  let Δ := fun x y => diff (profile g x) (profile g y)
  have hgap (x : Tensor n) (_hx : x ∈ A) (hD : total (profile g x) ≤ b) :
      ∃ r, b ≤ r ∧ r ≤ a ∧ ∀ y ∈ A, total (profile g y) ≤ b →
        Δ x y ≤ r → Δ x y ≤ r/2 := by
    obtain ⟨r,hr,hr',h⟩ := gap _ (prof_bool hg x) hD
    exact ⟨r,hr,hr',fun y _ => h _ (prof_bool hg y)⟩
  have hbound := cluster_bound A kernel Δ (fun x => av (profile g x)) (fun x => total (profile g x))
    kernel_nn kernel_comm (fun x => av_nn (prof_bool hg x).nn) (fun x => av_le (prof_bool hg x).le)
    (kernel_sum_on hmark)
    (fun x y => diff_nn (prof_bool hg x) (prof_bool hg y)) (fun x => diff_refl (prof_bool hg x))
    (fun x y z => diff_tri (prof_bool hg x) (prof_bool hg y) (prof_bool hg z))
    (fun x => total_nn (prof_bool hg x)) a b κ ha hb hk1 hgap hin
  let N := (Fintype.card (Tensor n) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hm : (A.card : ℝ) = N * mass g := by
    rw [← hmark,mark_mass,av_mark,Set.ncard_coe_finset]
    unfold N
    field_simp
  have hD : (∑ x ∈ A, total (profile g x)) ≤ d * (N * (ε * mass g)) := by
    unfold total
    rw [Finset.sum_comm]
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (sum_violations hmark i).trans_le (mul_le_mul_of_nonneg_left (ht.2.2.2 _) hn.le))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hu
  have hst := (sum_stability hmark).trans_le (mul_le_mul_of_nonneg_left (ht.2.2.2 _) hn.le)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hD hst) (show 0 ≤ 4/b by positivity)
  have hw := mul_le_mul_of_nonneg_left ht.2.2.1 (mul_nonneg hk.le hn.le)
  simp only [kernel_sum_on hmark, Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,sum_degrees hmark,hm,Δ] at hbound
  apply le_of_mul_le_mul_right _ (mul_pos hn ht.2.1)
  unfold N at *
  linarith only [hbound,hmul,hw]

theorem cluster_of_gap (near : ∀ d : ℕ, 0 < d → Near d)
    (gap : ∀ d : ℕ, 0 < d → Gap d) : TidyStructure := by
  classical
  intro d hd η hη
  obtain ⟨κ,hk,hk1,k,ρ,hr,hnear⟩ := near d hd (η/2) (half_pos hη)
  let a := κ*(η/2)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨b,hb,hgap⟩ := gap d hd a ha
  let ε := (a/2)/(4/b*(d+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,k,ρ,he,hr,?_⟩
  intro n hn g hgood
  let B := Finset.univ.filter (fun x => g x = 1)
  have hg : Boolean g := hgood.1
  have hmark : mark (B : Set (Tensor n)) = g := by
    funext x
    rcases hg x with hx|hx <;> simp [mark,B,hx]
  by_contra! hno
  have hnocl (F : Factors n → ℝ) (hF : Boolean F) (hp : η/2 ≤ av F)
      (C : Finset (Tensor n)) (hC : C ⊆ B) (hne : C.Nonempty) :
      (∑ z ∈ C, av (fun u => F u * profile (mark (C : Set (Tensor n))) z u)) <
        (1-κ) * av F * C.card := by
    by_contra! h
    obtain ⟨L,hL,hρ⟩ := hnear hn F hF hp C hne h
    apply (hno L hL).not_ge
    refine hρ.trans (mono fun x => mul_le_mul_of_nonneg_left ?_ (mark_nn _ _))
    by_cases hcx : x ∈ C
    · have hbx := hC hcx
      rw [← hmark]
      simp [mark,hcx,hbx]
    · simpa [mark,hcx] using hg.nn x
  have hu := no_cluster hmark hg hk hk1 ha hb hgood hgap
    (cluster_inside hmark hg hk hk1 rfl hnocl)
  have heq : 4/b * ((d:ℝ)+1) * ε = a/2 := by unfold ε; field_simp
  have hka : κ * η = 2*a := by unfold a; ring
  linarith

theorem from_near_and_gap (near : ∀ d : ℕ, 0 < d → Near d)
    (gap : ∀ d : ℕ, 0 < d → Gap d) : type_of% @OMA.S_arxiv_1809_10938.main :=
  reduction (cluster_of_gap near gap)


/- Approximate coordinate subspaces. The operator P integrates a single variable.
Replacing every coordinate in any order gives the constant average. -/
def P (i : Fin d) (F : Factors n → ℝ) (u : Factors n) : ℝ :=
  av fun v => F (slot i u v)

def refresh (I : Finset (Fin d)) (F : Factors n → ℝ) (u : Factors n) : ℝ :=
  av fun v => F (splice Iᶜ u v)

lemma P_av (i : Fin d) (F : Factors n → ℝ) : av (P i F) = av F := by
  have h := av_splice (Finset.univ.erase i) F
  simp only [splice_slot] at h
  exact h

lemma refresh_av (I : Finset (Fin d)) (F : Factors n → ℝ) : av (refresh I F) = av F :=
  av_splice Iᶜ F

lemma P_coord (i : Fin d) (F : Factors n → ℝ) (u : Factors n) :
    P i F u = av (fun z => F (Function.update u i z)) := by
  unfold P slot
  rw [← update_av i (fun v => F (Function.update u i (v i)))]
  simp only [Function.update_self,av_const]

lemma P_const_slot (i : Fin d) (F : Factors n → ℝ) (u v : Factors n) :
    P i F (slot i u v) = P i F u := by
  simp only [P,slot,Function.update_idem]

lemma refresh_empty (F : Factors n → ℝ) (u : Factors n) : refresh ∅ F u = F u := by
  simp only [refresh,Finset.compl_empty,splice_all,av_const]

lemma refresh_all (F : Factors n → ℝ) (u : Factors n) : refresh Finset.univ F u = av F := by
  have hh (v : Factors n) : splice ∅ u v = v := by funext j; simp [splice]
  simp only [refresh,Finset.compl_univ,hh]

lemma refresh_insert {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I) (F : Factors n → ℝ)
    (u : Factors n) :
    refresh (insert i I) F u = refresh I (P i F) u := by
  have hu (v : Factors n) (z : Fin (n i) → ZMod 2) :
      splice (insert i I)ᶜ u (Function.update v i z) =
        Function.update (splice Iᶜ u v) i z := by
    funext j
    by_cases h : j=i
    · subst j; simp [splice]
    · simp [splice,h]
  unfold refresh
  rw [← update_av i (fun v => F (splice (insert i I)ᶜ u v))]
  simp only [hu,P_coord]

lemma P_times (i : Fin d) (F : Factors n → ℝ) (Q : ℝ → ℝ) :
    av (fun u => F u * Q (P i F u)) = av (fun u => P i F u * Q (P i F u)) := by
  rw [← P_av i (fun u => F u * Q (P i F u))]
  refine congrAv fun u => ?_
  change av (fun v => F (slot i u v) * Q (P i F (slot i u v))) = _
  simp only [P_const_slot,mul_av]
  rfl

lemma P_nn {F : Factors n → ℝ} (hF : Boolean F) (i : Fin d) (u : Factors n) :
    0 ≤ P i F u := av_nn fun _ => hF.nn _

lemma P_le {F : Factors n → ℝ} (hF : Boolean F) (i : Fin d) (u : Factors n) :
    P i F u ≤ 1 := av_le fun _ => hF.le _

lemma av_join (i : Fin d) (F : Factors n → ℝ) (u : Factors n) :
    av (fun v => F (joinAt i u v)) = P i F u := by
  rw [P_coord]
  unfold joinAt
  rw [← update_av i (fun v => F (Function.update u i (u i + v i)))]
  simp only [Function.update_self,av_const]
  exact av_equiv (Equiv.addLeft (u i)) (fun z => F (Function.update u i z))

lemma av_join_outer (i : Fin d) (F : Factors n → ℝ) :
    av (fun u => av fun v => F (joinAt i u v)) = av F := by
  simp only [av_join,P_av]

lemma slot_twice (i : Fin d) (u v : Factors n) :
    joinAt i (slot i u v) u = joinAt i u v := by
  simp only [joinAt,slot,Function.update_self,Function.update_idem,add_comm (v i)]

lemma slot_comm {i j : Fin d} (hne : i ≠ j) (u v w : Factors n) :
    slot i (slot j u v) w = slot j (slot i u w) (slot i v w) := by
  funext k
  by_cases h : k=i
  · subst k; simp [slot,hne]
  by_cases h' : k=j
  · subst k; simp [slot,hne.symm]
  simp [slot,h,h']

lemma slot_join {i j : Fin d} (hne : i ≠ j) (u v w : Factors n) :
    slot i (joinAt j u v) w = joinAt j (slot i u w) (slot i v w) := by
  funext k
  by_cases h : k=i
  · subst k; simp [slot,joinAt,hne]
  by_cases h' : k=j
  · subst k; simp [slot,joinAt,hne.symm]
  simp [slot,joinAt,h,h']

def excess (a b : ℝ) := max (a-b) 0

lemma ex_nn (a b : ℝ) : 0 ≤ excess a b := le_max_right _ _

lemma ex_le {a b c : ℝ} (hc : 0 ≤ c) (h : a ≤ b+c) : excess a b ≤ c :=
  max_le (by linarith) hc

lemma ex_sum (a b : ℝ) : a ≤ b + excess a b := by
  unfold excess
  linarith [le_max_left (a-b) 0]

lemma ex_comp {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (a b t : ℝ) :
    excess (c*a) (C*t) ≤ c * excess a (C*b) + C * excess (c*b) t := by
  exact ex_le (add_nonneg (mul_nonneg hc (ex_nn ..)) (mul_nonneg hC (ex_nn ..)))
    (by linarith only [mul_le_mul_of_nonneg_left (ex_sum a (C*b)) hc,
      mul_le_mul_of_nonneg_left (ex_sum (c*b) t) hC])

lemma refresh_ex (I : Finset (Fin d)) (F H : Factors n → ℝ) (c k : ℝ) :
    av (fun x => excess (c*refresh I F x) (k*refresh I H x)) ≤
      av (fun x => excess (c*F x) (k*H x)) := by
  rw [← refresh_av I (fun x => excess (c*F x) (k*H x))]
  refine mono fun x => ex_le (av_nn fun _ => ex_nn ..) ?_
  unfold refresh
  rw [← av_mul,← av_mul,← av_add]
  exact mono fun _ => ex_sum _ _

/-- Iterating the one-coordinate estimates without accumulating dimension factors
from the cardinalities of the vector spaces. -/
lemma propagate {c ε : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ ε)
    (F : ℕ → Factors n → ℝ)
    (step : ∀ j, j < d → ∀ i, av (fun x => excess (c*F (j+1) x) (2*P i (F j) x)) ≤ ε)
    (I : Finset (Fin d)) :
    av (fun x => excess (c^I.card * F I.card x) (2^I.card * refresh I (F 0) x)) ≤
      4^I.card * ε := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul,refresh_empty,excess,sub_self,max_self,av_const]
    exact he
  | @insert i I hi ih =>
    have hid : I.card < d := by
      have h := Finset.card_le_univ (insert i I)
      rw [Finset.card_insert_of_notMem hi,Fintype.card_fin] at h
      omega
    rw [Finset.card_insert_of_notMem hi]
    have hpt (x : Factors n) :
        excess (c^(I.card+1) * F (I.card+1) x) (2^(I.card+1) * refresh (insert i I) (F 0) x) ≤
        c^I.card * excess (c * F (I.card+1) x) (2*P i (F I.card) x) +
          2*excess (c^I.card * P i (F I.card) x) (2^I.card * P i (refresh I (F 0)) x) := by
      have hu : refresh (insert i I) (F 0) x = P i (refresh I (F 0)) x := by
        rw [refresh_insert hi]
        unfold refresh P
        rw [av_swap]
        refine congrAv fun w => congrAv fun v => ?_
        congr 1
        funext k
        by_cases h : k = i
        · subst k; simp [slot,splice,hi]
        · simp [slot,splice,h]
      rw [hu,pow_succ c,pow_succ' (2:ℝ),mul_assoc,mul_assoc (2:ℝ)]
      exact ex_comp (by positivity) (by norm_num) _ _ _
    have hv := mono hpt
    rw [av_add,av_mul,av_mul] at hv
    have hp :
        av (fun x => excess (c^I.card * P i (F I.card) x)
          (2^I.card * P i (refresh I (F 0)) x)) ≤ 4^I.card * ε := by
      have hu (H : Factors n → ℝ) (x : Factors n) : refresh {i} H x = P i H x := by
        simpa [refresh_empty] using
          refresh_insert (I := ∅) (i := i) (by simp) H x
      simpa only [hu] using (refresh_ex {i} (F I.card) (refresh I (F 0)) (c^I.card)
        (2^I.card)).trans ih
    have hh : c^I.card ≤ (4:ℝ)^I.card := pow_le_pow_left₀ hc (by linarith) _
    rw [pow_succ (4:ℝ)]
    linarith only [hv,hp,mul_le_mul_of_nonneg_left (step _ hid i) (pow_nonneg hc I.card),
      mul_le_mul_of_nonneg_right hh he,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤4) I.card) he]

lemma spread {c ε : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ ε)
    (F : ℕ → Factors n → ℝ) (hbit : Boolean (F d))
    (step : ∀ j, j < d → ∀ i, av (fun x => excess (c*F (j+1) x) (2*P i (F j) x)) ≤ ε) :
    (c^d - 2^d * av (F 0)) * av (F d) ≤ 4^d * ε := by
  have hh := propagate hc hc1 he F step Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin,refresh_all] at hh
  rw [← av_mul]
  refine (mono ?_).trans hh
  intro x
  rcases hbit x with h | h
  · rw [h,mul_zero]; exact ex_nn _ _
  · rw [h,mul_one,mul_one]; exact le_max_left _ _


def addErr (F : G → ℝ) : ℝ := av fun x => av fun y => F x * F y * (1-F (x+y))

lemma mean_sq [Nonempty X] (f : X → ℝ) : av f ^ 2 ≤ av (fun x => f x ^ 2) := by
  have h := mono (f := fun x => 2 * av f * f x - (av f)^2) (g := fun x => f x ^ 2)
    (fun x => by nlinarith [sq_nonneg (f x-av f)])
  rw [av_sub,av_mul,av_const] at h
  linarith

lemma av_translate2 (f : G → G → ℝ) (t : G) :
    av (fun x => av fun y => f (x+t) (y+t)) = av fun x => av fun y => f x y := by
  have hh (x : G) := av_shift t (f (x+t))
  simp only [hh]
  exact av_shift t (fun x => av (f x))

lemma bool_collision {a b c d e f : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    a*d*(b*e) ≤ c*f + a*b*(1-c) + d*e*(1-f) := by
  have aux {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
      x*y = 0 ∨ x*y = 1 := by rcases hx with rfl|rfl <;> simp [hy]
  rw [show a*d*(b*e) = (a*b)*(d*e) by ring]
  rcases aux ha hb with h|h <;> rw [h] <;> rcases aux hd he with g|g <;> rw [g] <;>
    rcases hc with rfl|rfl <;> rcases hf with rfl|rfl <;> norm_num

lemma collision (dbl : ∀ x : G, x+x=0) {F H : G → ℝ} (hF : Boolean F) (hH : Boolean H) :
    (av F * av H)^2 ≤ av (fun z => F z * H z) + addErr F + addErr H := by
  let k := fun t => av (fun x => F x * H (x+t))
  have hk : av k = av F * av H := by
    unfold k
    rw [av_swap]
    have ht (x : G) : av (fun t => H (x+t)) = av H := av_equiv (Equiv.addLeft x) H
    simp only [av_mul,ht,mul_av]
  have ht (t : G) : k t ^ 2 ≤ av (fun z => F z * H z) + addErr F + addErr H := by
    have hh (x y : G) : F x * H (x+t) * (F y * H (y+t)) ≤
        F (x+y)*H (x+y) + F x*F y*(1-F (x+y)) +
          H (x+t)*H (y+t)*(1-H (x+t+(y+t))) := by
      have he : x+t+(y+t) = x+y := by
        rw [add_add_add_comm,dbl,add_zero]
      rw [he]
      exact bool_collision (hF _) (hF _) (hF _) (hH _) (hH _) (hH _)
    have hv := mono fun x => mono (hh x)
    have h1 (x : G) : av (fun y => F (x+y)*H (x+y)) = av (fun z => F z*H z) :=
      av_equiv (Equiv.addLeft x) (fun z => F z*H z)
    simp only [av_add,h1,av_const] at hv
    rw [av_translate2 (fun x y => H x * H y * (1-H (x+y))) t] at hv
    unfold k
    rw [pow_two,← mul_av]
    simp_rw [← av_mul]
    exact hv
  rw [← hk]
  exact (mean_sq k).trans (av_le ht)

def row (i : Fin d) (F : Factors n → ℝ) (u v : Factors n) := F (slot i u v)

lemma factors_dbl (u : Factors n) : u+u = 0 := by
  funext i j
  exact (show ∀ z : ZMod 2, z+z = 0 by decide) (u i j)

lemma av_row_err (i : Fin d) (F : Factors n → ℝ) :
    av (fun u => addErr (row i F u)) = violations i F := by
  let h := fun u => av fun v => F u * F (slot i u v) * (1-F (joinAt i u v))
  change _ = av h
  rw [← P_av i h]
  refine congrAv fun u => congrAv fun v => congrAv fun w => ?_
  simp only [row,h,slot,joinAt,Function.update_idem,Function.update_self,Pi.add_apply]

def rowFail (i j : Fin d) (F : Factors n → ℝ) (u v : Factors n) :=
  excess ((P i F u * P i F (slot j u v))^2) (P i F (joinAt j u v))

lemma rowFail_sum {i j : Fin d} (hne : i ≠ j) {F : Factors n → ℝ} (hF : Boolean F) :
    av (fun u => av fun v => rowFail i j F u v) ≤ violations j F + violations i F + violations i F := by
  let E := fun u => addErr (row i F u)
  let T := fun u v => F u * F (slot j u v) * (1-F (joinAt j u v))
  have et (u : Factors n) (v : Factors n) : 0 ≤ T u v :=
    mul_nonneg (mul_nonneg (hF.nn _) (hF.nn _)) (sub_nonneg.mpr (hF.le _))
  have en (u : Factors n) : 0 ≤ E u :=
    av_nn fun x => av_nn fun y =>
      mul_nonneg (mul_nonneg (hF.nn _) (hF.nn _)) (sub_nonneg.mpr (hF.le _))
  have hi (u v : Factors n) : rowFail i j F u v ≤
      av (fun w => T (slot i u w) v) + E u + E (slot j u v) := by
    have hc : (P i F u * P i F (slot j u v))^2 ≤
        av (fun w => F (slot i u w)*F (slot i (slot j u v) w)) + E u + E (slot j u v) :=
      collision factors_dbl (F := row i F u) (H := row i F (slot j u v))
        (fun _ => hF _) (fun _ => hF _)
    have hh : av (fun w => F (slot i u w)*F (slot i (slot j u v) w)) ≤
        P i F (joinAt j u v) + av (fun w => T (slot i u w) v) := by
      unfold P
      rw [← av_add]
      refine mono fun w => ?_
      have h₁ : slot i (slot j u v) w = slot j (slot i u w) v := by
        rw [slot_comm hne]
        simp [slot,hne.symm]
      have h₂ : slot i (joinAt j u v) w = joinAt j (slot i u w) v := by
        rw [slot_join hne]
        simp [slot,joinAt,hne.symm]
      unfold T
      rw [h₁,h₂]
      rcases hF (joinAt j (slot i u w) v) with h|h
      · simp [h]
      · simp only [h,sub_self,mul_zero,add_zero]
        exact mul_le_one₀ (hF.le _) (hF.nn _) (hF.le _)
    exact ex_le (add_nonneg (add_nonneg (av_nn fun _ => et _ _) (en _)) (en _)) (by linarith)
  have hv := mono fun u => mono (hi u)
  have h₁ : av (fun u => av fun v => E (slot j u v)) = violations i F :=
    (P_av j E).trans (av_row_err i F)
  have h₂ : av (fun u => av fun v => av fun w => T (slot i u w) v) = violations j F := by
    refine (congrAv fun u => av_swap (fun v w => T (slot i u w) v)).trans ?_
    exact P_av i (fun u => av (T u))
  have h₃ : av E = violations i F := av_row_err i F
  simpa only [av_add,av_const,h₁,h₂,h₃] using hv


lemma bit_bool (u v : ℝ) : bit u v = 0 ∨ bit u v = 1 := by
  unfold bit; split <;> simp

lemma bit_ge {u v : ℝ} (h : bit u v = 1) : u ≤ v := by
  by_contra! hn
  simp [bit,hn.not_ge] at h

lemma bit_lt {u v : ℝ} (h : bit u v = 0) : v < u := by
  by_contra! hn
  simp [bit,hn] at h

def omitPart (F H : X → ℝ) (x : X) := F x * (1-H x)

lemma omit_bool {F H : X → ℝ} (hF : Boolean F) (hH : Boolean H) : Boolean (omitPart F H) := by
  intro x
  rcases hF x with h|h <;> rcases hH x with g|g <;> simp [omitPart,h,g]

lemma omit_prop {F H : X → ℝ} (hF : Boolean F) (hH : Boolean H) {x : X}
    (h : omitPart F H x = 1) : F x = 1 ∧ H x = 0 := by
  rcases hF x with he|he <;> rcases hH x with g|g <;>
    simp [omitPart,he,g] at h ⊢

lemma omit_le {F H : X → ℝ} (hf : Boolean F) (hh : Boolean H) (x : X) :
    omitPart F H x ≤ F x := by
  unfold omitPart
  exact mul_le_of_le_one_right (hf.nn x) (sub_le_self _ (hh.nn x))

def sparse (F p : X → ℝ) (t : ℝ) := omitPart F (fun x => bit t (p x))

lemma sparse_bit {F : X → ℝ} (hf : Boolean F) (p : X → ℝ) (t : ℝ) : Boolean (sparse F p t) :=
  omit_bool hf (fun _ => bit_bool _ _)

lemma sparse_prop {F p : X → ℝ} {t : ℝ} (hf : Boolean F) {x : X} (h : sparse F p t x = 1) :
    F x = 1 ∧ p x < t := by
  have he := omit_prop hf (H := fun x => bit t (p x)) (fun _ => bit_bool _ _) h
  exact ⟨he.1,bit_lt he.2⟩

lemma sparse_mono {F p : X → ℝ} (hf : Boolean F) {s t : ℝ} (hst : s ≤ t) (x : X) :
    sparse F p s x ≤ sparse F p t x := by
  rcases sparse_bit hf p s x with hx|hx
  · rw [hx]; exact (sparse_bit hf p t).nn _
  · have hu := sparse_prop hf hx
    rw [hx]
    simp [sparse,omitPart,bit,hu.1,(hu.2.trans_le hst).not_ge]

lemma join_sym (i : Fin d) (F : Factors n → Factors n → ℝ) :
    av (fun u => av fun v => F (joinAt i u v) v) = av (fun u => av fun v => F u v) := by
  rw [av_swap,av_swap F]
  refine congrAv fun v => ?_
  have hu (u : Factors n) : joinAt i u v = u + Pi.single i (v i) := by
    funext j
    by_cases h : j=i
    · subst j; simp [joinAt]
    · simp [joinAt,h]
  simp only [hu]
  exact av_shift _ (fun u => F u v)

lemma join_twice (i : Fin d) (u v : Factors n) : joinAt i (joinAt i u v) v = u := by
  have hv : v i + v i = 0 := congrFun (factors_dbl v) i
  simp only [joinAt,Function.update_self,Function.update_idem,add_assoc,hv,add_zero,
    Function.update_eq_self]

lemma slot_after_join (i : Fin d) (u v : Factors n) :
    slot i (joinAt i u v) v = slot i u v := by simp [slot,joinAt]

def fail (i : Fin d) (F R T : Factors n → ℝ) (u v : Factors n) :=
  R (joinAt i u v) * omitPart F T u * omitPart F T (slot i u v)

lemma fail_nn {F R T : Factors n → ℝ} (hF : Boolean F) (hR : Boolean R) (hT : Boolean T)
    (i : Fin d) (u v : Factors n) : 0 ≤ fail i F R T u v :=
  mul_nonneg (mul_nonneg (hR.nn _) ((omit_bool hF hT).nn _)) ((omit_bool hF hT).nn _)

lemma step_excess {F R T : Factors n → ℝ} (hF : Boolean F) (hR : Boolean R) (hT : Boolean T)
    (hsub : ∀ u, R u ≤ F u) (i : Fin d) {c : ℝ} (hc : c ≤ 1) :
    av (fun u => excess (c*R u) (2*P i T u)) ≤
    av (sparse F (P i F) c) + violations i F + av (fun u => av fun v => fail i F R T u v) := by
  let A := fun u v => F u * F (slot i u v) * (1-F (joinAt i u v))
  let B := fun u v => fail i F R T (joinAt i u v) v
  have ha (u v : Factors n) : 0 ≤ A u v :=
    mul_nonneg (mul_nonneg (hF.nn _) (hF.nn _)) (sub_nonneg.mpr (hF.le _))
  have hb (u v : Factors n) : 0 ≤ B u v := fail_nn hF hR hT _ _ _
  have h1 (u : Factors n) (hu : R u = 1) :
      P i F u ≤ 2 * P i T u + av (A u) + av (B u) := by
    have hx : F u = 1 := le_antisymm (hF.le _) (hu ▸ hsub u)
    have het : 2 * P i T u = av (fun v => T (slot i u v) + T (joinAt i u v)) := by
      rw [av_add,av_join,two_mul]; rfl
    rw [het,← av_add,← av_add]
    apply mono
    intro v
    have l := ha u v
    have m := hb u v
    rcases hT (slot i u v) with h|h
    · rcases hT (joinAt i u v) with g|g
      · unfold A B fail
        rw [join_twice,slot_after_join]
        simp only [omitPart,hu,hx,h,g]
        nlinarith
      · linarith [hF.le (slot i u v)]
    · linarith [hF.le (slot i u v),hT.nn (joinAt i u v)]
  have h2 (u : Factors n) :
      excess (c*R u) (2*P i T u) ≤ sparse F (P i F) c u + av (A u) + av (B u) := by
    have hn := (sparse_bit hF (P i F) c).nn u
    have hn' := av_nn (ha u)
    have hn'' := av_nn (hb u)
    have hnT := P_nn hT i u
    apply ex_le (by linarith)
    rcases hR u with h|h
    · rw [h]; linarith
    · rw [h]
      by_cases hu : c ≤ P i F u
      · linarith [h1 u h]
      · have he : F u = 1 := le_antisymm (hF.le _) (h ▸ hsub u)
        have he' : sparse F (P i F) c u = 1 := by simp [sparse,omitPart,he,bit,hu]
        linarith
  have h3 := mono h2
  rw [av_add,av_add] at h3
  have h4 : av (fun u => av (B u)) = av (fun u => av fun v => fail i F R T u v) :=
    join_sym i (fail i F R T)
  rw [h4] at h3
  exact h3

lemma diff_step {F H : Factors n → ℝ} (hF : Boolean F) (hH : Boolean H)
    (i : Fin d) {c : ℝ} (hc : c ≤ 1) :
    av (fun u => excess (c*omitPart F H u) (2*P i (omitPart F H) u)) ≤
      av (sparse F (P i F) c) + violations i F + violations i H := by
  refine (step_excess hF (omit_bool hF hH) (omit_bool hF hH) (omit_le hF hH) i hc).trans
    (add_le_add_right (mono fun u => mono fun v => ?_) _)
  have hu (z : Factors n) : omitPart F (omitPart F H) z ≤ H z := by
    rcases hF z with h|h <;> rcases hH z with h'|h' <;> norm_num [omitPart,h,h']
  have hn := omit_bool hF hH
  have he : omitPart F H (joinAt i u v) ≤ 1-H (joinAt i u v) :=
    mul_le_of_le_one_left (sub_nonneg.mpr (hH.le _)) (hF.le _)
  unfold fail
  rw [mul_assoc]
  exact (mul_le_mul he
    (mul_le_mul (hu _) (hu _) ((omit_bool hF hn).nn _) (hH.nn _))
    (mul_nonneg ((omit_bool hF hn).nn _) ((omit_bool hF hn).nn _))
    (sub_nonneg.mpr (hH.le _))).trans_eq (mul_comm _ _)

def lower (s : ℝ) := s^4/2

lemma lower_pos {s : ℝ} (hs : 0 < s) : 0 < lower s := by unfold lower; positivity

lemma lower_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : lower s ≤ s := by
  have h := pow_le_of_le_one hs.le hs1 (show 4 ≠ 0 by decide)
  unfold lower
  linarith

lemma proj_step {i j : Fin d} {F K : Factors n → ℝ} (hF : Boolean F) (hK : Boolean K)
    {c s : ℝ} (hc : c ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    av (fun u => excess (c*sparse K (P i F) (lower s) u) (2*P j (sparse K (P i F) s) u)) ≤
      av (sparse K (P j K) c) + violations j K +
        (lower s)⁻¹ * (violations j F + violations i F + violations i F) := by
  let R := sparse K (P i F) (lower s)
  let T := sparse K (P i F) s
  have hR : Boolean R := sparse_bit hK _ _
  have hT : Boolean T := sparse_bit hK _ _
  have hsub : ∀ u, R u ≤ K u := omit_le hK (fun _ => bit_bool _ _)
  refine (step_excess hK hR hT hsub j hc).trans (add_le_add_right ?_ _)
  have hhi := lower_pos hs
  have aux {x : Factors n} (h : omitPart K T x = 1) : s ≤ P i F x := by
    have hh := omit_prop hK hT h
    by_contra! hu
    have ht : T x = 1 := by simp [T,sparse,omitPart,hh.1,bit,hu.not_ge]
    exact one_ne_zero (ht.symm.trans hh.2)
  have hz {u v : Factors n} (hf : fail j K R T u v ≠ 0) :
      P i F (joinAt j u v) < lower s ∧ s ≤ P i F u ∧ s ≤ P i F (slot j u v) := by
    obtain ⟨hr,hv⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨hr,hu⟩ := mul_ne_zero_iff.mp hr
    exact ⟨(sparse_prop hK (hR.one hr)).2,aux ((omit_bool hK hT).one hu),
      aux ((omit_bool hK hT).one hv)⟩
  by_cases he : i=j
  · subst j
    refine (av_le (b := 0) fun u => av_le fun v => ?_).trans
      (mul_nonneg (by positivity) (add_nonneg (add_nonneg (violation_nn _ hF)
        (violation_nn _ hF)) (violation_nn _ hF)))
    by_contra! h
    obtain ⟨hh,hl,_⟩ := hz h.ne'
    have hpc : P i F (joinAt i u v) = P i F u := by
      simp only [P,slot,joinAt,Function.update_idem]
    linarith [lower_le hs hs1]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (rowFail_sum he hF) (by positivity : 0 ≤ (lower s)⁻¹))
    rw [← av_mul]
    refine mono fun u => ?_
    rw [← av_mul]
    refine mono fun v => ?_
    by_cases hf : fail j K R T u v = 0
    · rw [hf]; exact mul_nonneg (by positivity) (ex_nn _ _)
    obtain ⟨h₁,h₂,h₃⟩ := hz hf
    have hp : fail j K R T u v ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (hR.le _) ((omit_bool hK hT).nn _) ((omit_bool hK hT).le _))
        ((omit_bool hK hT).nn _) ((omit_bool hK hT).le _)
    apply hp.trans
    rw [← div_eq_inv_mul,le_div_iff₀ hhi,one_mul]
    refine le_trans ?_ (le_max_left _ _)
    have hl := mul_le_mul h₂ h₃ hs.le (P_nn hF _ _)
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ s*s) hl 2
    unfold lower at *
    linarith


open Filter

def limU : Ultrafilter ℕ := Ultrafilter.of atTop

def Tiny (f : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ j in limU, f j ≤ ε

lemma tiny_zero : Tiny (fun _ => 0) := fun _ h => Eventually.of_forall fun _ => h.le

lemma Tiny.mono {f g : ℕ → ℝ} (hf : Tiny f) (h : ∀ᶠ j in limU, g j ≤ f j) : Tiny g := by
  intro ε he
  filter_upwards [h,hf ε he] with j hj hj'
  exact hj.trans hj'

lemma Tiny.add {f g : ℕ → ℝ} (hf : Tiny f) (hg : Tiny g) : Tiny (fun j => f j + g j) := by
  intro ε he
  filter_upwards [hf (ε/2) (half_pos he),hg (ε/2) (half_pos he)] with j hj hj'
  linarith

lemma Tiny.scale {f : ℕ → ℝ} (hf : Tiny f) {a : ℝ} (ha : 0 < a) : Tiny (fun j => a * f j) := by
  intro ε he
  filter_upwards [hf (ε/a) (div_pos he ha)] with j hj
  exact (le_div_iff₀' ha).mp hj

def scale (j : ℕ) : ℝ := 1/((j:ℝ)+1)

lemma scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

lemma tiny_scale : Tiny scale := by
  intro ε he
  obtain ⟨l,hl⟩ := exists_nat_gt (1/ε)
  have hu : ∀ᶠ j in limU, l ≤ j :=
    (eventually_ge_atTop l).filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [hu] with j hj
  unfold scale
  rw [div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)]
  have hj' : (l:ℝ) ≤ j := by exact_mod_cast hj
  nlinarith [(div_lt_iff₀ he).mp hl]

lemma select_cut (μ : ℕ → ℝ → ℝ) (hn : ∀ j t, 0 ≤ μ j t) (hu : ∀ j t, μ j t ≤ 1) :
    ∃ τ : ℕ → ℝ, (∀ j, 0 < τ j) ∧ Tiny τ ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in limU, μ j (τ j) - μ j s ≤ ε := by
  classical
  let S : Set ℝ := {x | ∃ t : ℝ, 0 < t ∧ ∀ᶠ j in limU, x ≤ μ j t}
  have h₀ : 0 ∈ S := ⟨1,zero_lt_one,Eventually.of_forall fun j => hn j 1⟩
  have hs : S.Nonempty := ⟨0,h₀⟩
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro x ⟨t,ht,h⟩
    obtain ⟨j,hj⟩ := h.exists
    exact hj.trans (hu j t)
  let α := sSup S
  have ha : 0 ≤ α := le_csSup hb h₀
  have hup (t : ℝ) (ht : 0 < t) : ∀ᶠ j in limU, μ j t ≤ α+t := by
    rcases limU.em (fun j => μ j t ≤ α+t) with h|h
    · exact h
    · have hmem : α+t ∈ S := ⟨t,ht,h.mono fun _ hh => (lt_of_not_ge hh).le⟩
      have hle : α+t ≤ α := le_csSup hb hmem
      linarith
  let W := fun (j k : ℕ) => μ j (scale k) ≤ α + scale k
  let τ := fun j => scale (Nat.findGreatest (W j) j)
  have hτ (j : ℕ) : μ j (τ j) ≤ α+τ j := by
    have hw : W j 0 := by
      unfold W
      refine (hu _ _).trans ?_
      simp [scale,ha]
    exact Nat.findGreatest_spec (Nat.zero_le j) hw
  have htiny : Tiny τ := by
    intro ε he
    obtain ⟨k,hk⟩ := (tiny_scale ε he).exists
    have hu' : ∀ᶠ j in limU, k ≤ j :=
      (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [hu',hup (scale k) (scale_pos k)] with j hj h
    have hk' : k ≤ Nat.findGreatest (W j) j := Nat.le_findGreatest hj h
    refine le_trans ?_ hk
    dsimp [τ,scale]
    gcongr
  refine ⟨τ,fun _ => scale_pos _,htiny,?_⟩
  intro ε he
  obtain ⟨x,hx,hxl⟩ := exists_lt_of_lt_csSup hs (show α-ε/2 < sSup S by
    change α-ε/2 < α; linarith)
  obtain ⟨t,ht,h⟩ := hx
  refine ⟨t,ht,?_⟩
  filter_upwards [h,htiny (ε/2) (half_pos he)] with j hj hj'
  linarith [hτ j]

variable {N : ℕ → Fin d → ℕ}

def Light (F : ∀ j, Factors (N j) → ℝ) :=
  ∀ i, Tiny (fun j => violations i (F j))

def DenseRows (F : ∀ j, Factors (N j) → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i, Tiny (fun j => av (sparse (F j) (P i (F j)) c))

def Depends (I : Finset (Fin d)) (F : Factors n → ℝ) :=
  ∀ i, i ∉ I → ∀ u v, F (slot i u v) = F u

def badge (p : X → ℝ) (s : ℝ) (u : X) := bit s (p u)

lemma badge_bool (p : X → ℝ) (s : ℝ) : Boolean (badge p s) := fun _ => bit_bool _ _

lemma badge_low (p : X → ℝ) {s t : ℝ} (h : t ≤ s) :
    av (sparse (badge p t) p s) = av (badge p t) - av (badge p s) := by
  rw [← av_sub]
  refine congrAv fun x => ?_
  by_cases hx : s ≤ p x
  · simp [sparse,badge,omitPart,bit,hx,h.trans hx]
  · simp [sparse,badge,omitPart,bit,hx]

lemma badge_depends {I : Finset (Fin d)} {F : Factors n → ℝ} (h : Depends I F)
    (i : Fin d) (t : ℝ) : Depends (I.erase i) (badge (P i F) t) := by
  intro j hj u v
  unfold badge
  by_cases hji : j=i
  · subst j
    rw [P_const_slot]
  have hnot : j ∉ I := fun he => hj (Finset.mem_erase.mpr ⟨hji,he⟩)
  congr 1
  unfold P
  exact congrAv fun w => by rw [slot_comm (Ne.symm hji),h j hnot]

lemma badge_estimate {F : Factors n → ℝ} (hF : Boolean F) (i j : Fin d) {s t : ℝ}
    (hs : 0 < s) (ht : t ≤ lower s) :
    violations j (badge (P i F) t) ≤ 2*av (sparse (badge (P i F) t) (P i F) s) +
      (lower s)⁻¹ * (violations j F + violations i F + violations i F) := by
  let K := badge (P i F) t
  let L := sparse K (P i F) s
  have hk : Boolean K := badge_bool _ _
  have hl : Boolean L := sparse_bit hk _ _
  have hp := lower_pos hs
  have hn : 0 ≤ (lower s)⁻¹ * (violations j F + violations i F + violations i F) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (violation_nn _ hF) (violation_nn _ hF))
      (violation_nn _ hF))
  by_cases h : i=j
  · subst j
    have he (u v : Factors n) : K (joinAt i u v) = K u := by
      simp only [K,badge,P,slot,joinAt,Function.update_self,Function.update_idem]
    refine (av_le (b := 0) fun u => av_le fun v => ?_).trans
      (add_nonneg (mul_nonneg (by norm_num) (av_nn hl.nn)) hn)
    change K u * K (slot i u v) * (1-K (joinAt i u v)) ≤ 0
    rw [he]
    rcases hk u with hu|hu <;> simp [hu]
  have step (u v : Factors n) :
      K u * K (slot j u v) * (1-K (joinAt j u v)) ≤
        L u + L (slot j u v) + (lower s)⁻¹ * rowFail i j F u v := by
    have hr : 0 ≤ (lower s)⁻¹ * rowFail i j F u v := mul_nonneg (by positivity) (ex_nn ..)
    have hl0 := hl.nn u
    have hl1 := hl.nn (slot j u v)
    have ha : K u * K (slot j u v) * (1-K (joinAt j u v)) ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (hk.le _) (hk.nn _) (hk.le _)) (sub_nonneg.mpr (hk.le _))
        (sub_le_self _ (hk.nn _))
    by_cases hu : s ≤ P i F u
    · by_cases hv : s ≤ P i F (slot j u v)
      · rcases hk (joinAt j u v) with hw|hw
        · have hh : P i F (joinAt j u v) < lower s := (bit_lt hw).trans_le ht
          have hu' := pow_le_pow_left₀ (by positivity : 0 ≤ s*s) (mul_le_mul hu hv hs.le
            (P_nn hF _ _)) 2
          have hge : 1 ≤ (lower s)⁻¹ * rowFail i j F u v := by
            rw [← div_eq_inv_mul,le_div_iff₀ hp,one_mul]
            refine le_trans ?_ (le_max_left _ _)
            unfold lower at *
            linarith
          linarith
        · rw [hw,sub_self,mul_zero]; linarith
      · have he : L (slot j u v) = K (slot j u v) := by
          simp [L,sparse,omitPart,bit,hv]
        rcases hk (slot j u v) with h₁|h₁
        · rw [h₁,mul_zero,zero_mul]; linarith
        · linarith
    · have he : L u = K u := by simp [L,sparse,omitPart,bit,hu]
      rcases hk u with h₁|h₁
      · rw [h₁,zero_mul,zero_mul]; linarith
      · linarith
  have he := mono fun u => mono (step u)
  have heq : av (fun u => av fun v => L (slot j u v)) = av L := P_av _ _
  simp only [av_add,av_const,av_mul,heq] at he
  rw [two_mul]
  exact he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (rowFail_sum h hF) (by positivity)) _)


lemma badge_selection {F : ∀ j, Factors (N j) → ℝ} (hf : ∀ j, Boolean (F j)) (hF : Light F)
    (i : Fin d) :
    ∃ τ : ℕ → ℝ, Tiny τ ∧
      Light (fun j => badge (P i (F j)) (τ j)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
        ∀ᶠ j in limU, av (sparse (badge (P i (F j)) (τ j)) (P i (F j)) s) ≤ ε := by
  let μ := fun j s => av (badge (P i (F j)) s)
  obtain ⟨τ,hp,hτ,h⟩ := select_cut μ (fun j s => av_nn (badge_bool _ _).nn)
    (fun j s => av_le (badge_bool _ _).le)
  have hu (ε : ℝ) (he : 0 < ε) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ᶠ j in limU, av (sparse (badge (P i (F j)) (τ j)) (P i (F j)) s) ≤ ε := by
    obtain ⟨s,hs,hg⟩ := h ε he
    refine ⟨min s 1,by positivity,min_le_right _ _,?_⟩
    filter_upwards [hg,hτ s hs] with j hj hlt
    refine (mono (sparse_mono (p := P i (F j)) (badge_bool _ _) (min_le_left s 1))).trans ?_
    rw [badge_low _ hlt]
    exact hj
  refine ⟨τ,hτ,?_,hu⟩
  intro k ε he
  obtain ⟨s,hs,_,hhs⟩ := hu (ε/4) (by positivity)
  have ht := (((hF k).add (hF i)).add (hF i)).scale (inv_pos.mpr (lower_pos hs))
  filter_upwards [hhs,hτ (lower s) (lower_pos hs),ht (ε/2) (by positivity)] with j hj hlt hv
  exact (badge_estimate (hf j) i k hs hlt).trans (by linarith)

def descend (s : ℝ) : ℕ → ℝ
  | 0 => s
  | j+1 => lower (descend s j)

lemma descend_prop {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (j : ℕ) :
    0 < descend s j ∧ descend s j ≤ 1 := by
  induction j with
  | zero => exact ⟨hs,hs1⟩
  | succ j ih => exact ⟨lower_pos ih.1,(lower_le ih.1 ih.2).trans ih.2⟩

lemma spread_tiny (F : ∀ j, ℕ → Factors (N j) → ℝ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hb : ∀ j, Boolean (F j d))
    (hstep : ∀ l, l < d → ∀ i, Tiny
      (fun j => av (fun x => excess (c*F j (l+1) x) (2*P i (F j l) x)))) :
    Tiny (fun j => (c^d - 2^d * av (F j 0)) * av (F j d)) := by
  intro ε he
  let δ := ε / (4:ℝ)^d
  have hd : 0 < δ := by unfold δ; positivity
  have h : ∀ᶠ j in limU, ∀ l : Fin d, ∀ i : Fin d,
      av (fun x => excess (c*F j (l.val+1) x) (2*P i (F j l.val) x)) ≤ δ := by
    rw [eventually_all]
    intro l
    rw [eventually_all]
    exact fun i => hstep l l.isLt i δ hd
  filter_upwards [h] with j hj
  exact (spread hc.le hc1 hd.le (F j) (hb j) (fun l hl => hj ⟨l,hl⟩)).trans_eq
    (by unfold δ; field_simp)

lemma sparse_lift {i : Fin d} {F K : ∀ j, Factors (N j) → ℝ}
    (hf : ∀ j, Boolean (F j)) (hF : Light F) (hk : ∀ j, Boolean (K j)) (hK : Light K)
    (hd : DenseRows K)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ᶠ j in limU, av (sparse (K j) (P i (F j)) s) ≤ ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Tiny (fun j => av (sparse (K j) (P i (F j)) t)) := by
  obtain ⟨c,hc,hc1,hc'⟩ := hd
  obtain ⟨s,hs,hs1,hsmall'⟩ := hsmall (c^d/2/(2:ℝ)^d) (by positivity)
  let T := fun j l => sparse (K j) (P i (F j)) (descend s l)
  have hstep (l : ℕ) (_hl : l < d) (k : Fin d) :
      Tiny (fun j => av (fun x => excess (c*T j (l+1) x) (2*P k (T j l) x))) := by
    have hh := descend_prop hs hs1 l
    have h := (((hF k).add (hF i)).add (hF i)).scale (inv_pos.mpr (lower_pos hh.1))
    refine (((hc' k).add (hK k)).add h).mono (Eventually.of_forall fun j => ?_)
    exact proj_step (hf j) (hk j) hc1 hh.1 hh.2
  have ht := spread_tiny T hc hc1 (fun j => sparse_bit (hk j) _ _) hstep
  obtain ⟨h₀,h₁⟩ := descend_prop hs hs1 d
  refine ⟨descend s d,h₀,h₁,?_⟩
  intro ε he
  filter_upwards [hsmall',ht (c^d/2*ε) (by positivity)] with j hj hu
  have hh : av (T j 0) ≤ c^d/2/(2:ℝ)^d := hj
  have hl : c^d/2 ≤ c^d - 2^d * av (T j 0) := by
    linarith [(le_div_iff₀' (by positivity : 0 < (2:ℝ)^d)).mp hh]
  have hm : 0 ≤ av (T j d) := av_nn (sparse_bit (hk j) _ _).nn
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hl hm).trans hu) (by positivity)

lemma lift_back {F : Factors n → ℝ} (hf : Boolean F) (i : Fin d) {t τ : ℝ} (hτ : 0 ≤ τ) :
    av (sparse F (P i F) t) ≤ av (sparse (badge (P i F) τ) (P i F) t) + τ := by
  unfold sparse omitPart
  rw [P_times i F (fun r => 1-bit t r)]
  rw [← av_const (X := Factors n) τ] 
  refine (mono (g := fun u => badge (P i F) (av (fun _ : Factors n => τ)) u *
      (1 - bit t (P i F u)) + τ) ?_).trans_eq (av_add _ _)
  intro u
  rw [av_const]
  unfold badge
  by_cases h : τ ≤ P i F u
  · rw [show bit τ (P i F u)=1 by simp [bit,h]]
    rcases bit_bool t (P i F u) with g|g <;> rw [g] <;> linarith [P_le hf i u]
  · rw [show bit τ (P i F u)=0 by simp [bit,h]]
    rcases bit_bool t (P i F u) with g|g <;> rw [g] <;> linarith

lemma collect_rows {F : ∀ j, Factors (N j) → ℝ} (hf : ∀ j, Boolean (F j))
    (h : ∀ i, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      Tiny (fun j => av (sparse (F j) (P i (F j)) c))) : DenseRows F := by
  classical
  by_cases hd : Nonempty (Fin d)
  · choose c hc hc1 h' using h
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    refine ⟨c i,hc i,hc1 i,fun k => (h' k).mono (Eventually.of_forall fun j => ?_)⟩
    exact mono (sparse_mono (hf j) (hi k (Finset.mem_univ k)))
  · exact ⟨1,zero_lt_one,le_rfl,fun i => (hd ⟨i⟩).elim⟩

lemma dense_rows (I : Finset (Fin d)) (F : ∀ j, Factors (N j) → ℝ)
    (hf : ∀ j, Boolean (F j)) (hF : Light F) (hdep : ∀ j, Depends I (F j)) : DenseRows F := by
  induction I using Finset.strongInductionOn generalizing F with
  | _ I ih =>
    apply collect_rows hf
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨τ,hτ,hK,hsmall⟩ := badge_selection hf hF i
      let K := fun j => badge (P i (F j)) (τ j)
      have hk : ∀ j, Boolean (K j) := fun _ => badge_bool _ _
      have hkdep (j) : Depends (I.erase i) (K j) := badge_depends (hdep j) i _
      have hD := ih (I.erase i) (Finset.erase_ssubset hi) K hk hK hkdep
      obtain ⟨t,ht,ht1,hh⟩ := sparse_lift hf hF hk hK hD hsmall
      refine ⟨t,ht,ht1,?_⟩
      intro ε he
      filter_upwards [hh (ε/2) (half_pos he),hτ (ε/2) (half_pos he)] with j hj hj'
      by_cases hp : 0 ≤ τ j
      · apply (lift_back (hf j) i hp).trans
        change av (sparse (K j) (P i (F j)) t) + τ j ≤ ε
        linarith
      · have hu (u : Factors (N j)) : K j u = 1 := by
          have hl : τ j ≤ P i (F j) u := (le_of_not_ge hp).trans (P_nn (hf j) i u)
          simp [K,badge,bit,hl]
        refine (mono (g := sparse (K j) (P i (F j)) t) ?_).trans (hj.trans (by linarith))
        intro u
        unfold sparse omitPart
        rw [hu]
        exact mul_le_mul_of_nonneg_right ((hf j).le u) (sub_nonneg.mpr (badge_bool _ _ |>.le u))
    · refine ⟨1,zero_lt_one,le_rfl, tiny_zero.mono (Eventually.of_forall fun j => ?_)⟩
      refine av_le fun u => ?_
      have he : P i (F j) u = F j u := by simp [P,hdep j i hi,av_const]
      rcases hf j u with h|h <;> simp [sparse,omitPart,he,h,bit]


lemma light_of_total {F : ∀ j, Factors (N j) → ℝ} (hf : ∀ j, Boolean (F j))
    (ht : ∀ᶠ j in limU, total (F j) ≤ scale j) : Light F := by
  intro i
  exact tiny_scale.mono (ht.mono fun j hj =>
    (Finset.single_le_sum (f := fun k => violations k (F j))
      (fun k _ => violation_nn k (hf j)) (Finset.mem_univ i)).trans hj)

theorem profile_gap (d : ℕ) : Gap d := by
  classical
  intro a ha
  by_contra! hn
  choose N F hf ht hfail using fun j => hn (scale j) (scale_pos j)
  have hF := light_of_total hf (Eventually.of_forall ht)
  obtain ⟨c,hc,hc1,hrows⟩ := dense_rows Finset.univ F hf hF
    (fun _ i hi => False.elim (hi (Finset.mem_univ i)))
  let r := min a (c^d/2/(2:ℝ)^d)
  have hr : 0 < r := by unfold r; positivity
  have hu (j : ℕ) : ∃ H : Factors (N j) → ℝ, Boolean H ∧ total H ≤ scale j ∧
      (scale j ≤ r → diff (F j) H ≤ r ∧ r/2 < diff (F j) H) := by
    by_cases h : scale j ≤ r
    · obtain ⟨H,hb,hg,h₁,h₂⟩ := hfail j r h (min_le_left _ _)
      exact ⟨H,hb,hg,fun _ => ⟨h₁,h₂⟩⟩
    · exact ⟨F j,hf j,ht j,fun h' => (h h').elim⟩
  choose H hb ht' hv using hu
  have hH := light_of_total hb (Eventually.of_forall ht')
  let R := fun j (_ : ℕ) => omitPart (F j) (H j)
  have hstep (l : ℕ) (_hl : l < d) (i : Fin d) :
      Tiny (fun j => av (fun x => excess (c*R j (l+1) x) (2*P i (R j l) x))) :=
    (((hrows i).add (hF i)).add (hH i)).mono
      (Eventually.of_forall fun j => diff_step (hf j) (hb j) i hc1)
  have hsmall := spread_tiny R hc hc1 (fun j => omit_bool (hf j) (hb j)) hstep
  obtain ⟨j,hj,hs⟩ := ((tiny_scale r hr).and (hsmall (c^d/2*(r/2)) (by positivity))).exists
  change (c^d - 2^d * diff (F j) (H j)) * diff (F j) (H j) ≤ c^d/2*(r/2) at hs
  obtain ⟨hu',hl⟩ := hv j hj
  have hlow : c^d/2 ≤ c^d - 2^d * diff (F j) (H j) := by
    linarith [(le_div_iff₀' (by positivity : 0 < (2:ℝ)^d)).mp
      (hu'.trans (min_le_right a _))]
  exact (mul_lt_mul_of_pos_left hl (by positivity : 0 < c^d/2)).not_ge
    ((mul_le_mul_of_nonneg_right hlow (diff_nn (hf j) (hb j))).trans hs)

theorem from_near (near : ∀ d : ℕ, 0 < d → Near d) :
    type_of% @OMA.S_arxiv_1809_10938.main :=
  from_near_and_gap near (fun d _ => profile_gap d)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/arxiv-1809.10938.R1.H1.lean (via LTS Wiki)
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
  · right
    have hx : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
    rw [← hx, h1, Nat.cast_one]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact add_zero 0
  · decide

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ y = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

private lemma zmod2_sign_add (x y : ZMod 2) :
    (if x + y = 0 then (1 : ℝ) else -1) =
      (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · rw [add_zero, if_pos rfl]
    norm_num
  · rw [zero_add, if_neg one_ne_zero, if_pos rfl]
    norm_num
  · rw [add_zero, if_neg one_ne_zero, if_pos rfl]
    norm_num
  · rw [zmod2_add_self, if_pos rfl, if_neg one_ne_zero]
    norm_num

private lemma tensor_add_eq_zero_iff {d : ℕ} {n : Fin d → ℕ} (a b : Tensor n) :
    a + b = 0 ↔ b = a := by
  constructor
  · intro h
    funext j
    exact (zmod2_add_eq_zero_iff (a j) (b j)).mp (congr_fun h j)
  · rintro rfl
    funext j
    exact zmod2_add_self _

def dot {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ZMod 2 :=
  ∑ j : (∀ i : Fin d, Fin (n i)), R j * T j

def chi {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ℝ :=
  if dot R T = 0 then 1 else -1

private lemma dot_symm {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) :
    dot R T = dot T R := by
  unfold dot
  refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private lemma dot_zero_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    dot 0 T = 0 := by
  simp [dot]

private lemma dot_add_right {d : ℕ} {n : Fin d → ℕ} (R T₁ T₂ : Tensor n) :
    dot R (T₁ + T₂) = dot R T₁ + dot R T₂ := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma chi_symm {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) :
    chi R T = chi T R := by
  simp [chi, dot_symm]

private lemma chi_zero_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    chi 0 T = 1 := by
  simp [chi, dot_zero_left]

private lemma chi_add_right {d : ℕ} {n : Fin d → ℕ} (R T₁ T₂ : Tensor n) :
    chi R (T₁ + T₂) = chi R T₁ * chi R T₂ := by
  simp only [chi, dot_add_right]
  exact zmod2_sign_add _ _

private lemma sum_chi_right {d : ℕ} {n : Fin d → ℕ} (R : Tensor n) :
    ∑ T : Tensor n, chi R T = if R = 0 then (Fintype.card (Tensor n) : ℝ) else 0 := by
  split_ifs with hR
  · subst hR
    simp [chi_zero_left]
  · have hex : ∃ j₀ : (∀ i : Fin d, Fin (n i)), R j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hR (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hRj₀ : R j₀ = 1 := (zmod2_eq_zero_or_one (R j₀)).resolve_left hj₀
    let e₀ : Tensor n := fun j => if j = j₀ then 1 else 0
    have hdot : dot R e₀ = 1 := by
      unfold dot
      rw [Finset.sum_eq_single j₀]
      · simp [e₀, hRj₀]
      · intro j _ hj
        simp [e₀, hj]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    have hchi_e₀ : chi R e₀ = -1 := by
      unfold chi
      rw [hdot, if_neg one_ne_zero]
    have hshift : ∑ T : Tensor n, chi R (T + e₀) = ∑ T : Tensor n, chi R T :=
      Equiv.sum_comp (Equiv.addRight e₀) (fun T => chi R T)
    have hneg : ∑ T : Tensor n, chi R (T + e₀) = -(∑ T : Tensor n, chi R T) := by
      simp_rw [chi_add_right, hchi_e₀, mul_neg_one, Finset.sum_neg_distrib]
    linarith

private lemma sum_chi_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    ∑ R : Tensor n, chi R T = if T = 0 then (Fintype.card (Tensor n) : ℝ) else 0 := by
  simp_rw [chi_symm]
  exact sum_chi_right T

private lemma parseval {d : ℕ} {n : Fin d → ℕ} (A_fin : Finset (Tensor n)) :
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 =
      (Fintype.card (Tensor n) : ℝ) * (A_fin.card : ℝ) := by
  calc
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2
        = ∑ R : Tensor n, ∑ a ∈ A_fin, ∑ b ∈ A_fin, chi R (a + b) := by
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => (chi_add_right R a b).symm)
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin, ∑ R : Tensor n, chi R (a + b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin,
          (if b = a then (Fintype.card (Tensor n) : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [sum_chi_left]
          simp only [tensor_add_eq_zero_iff]
    _ = ∑ a ∈ A_fin, (Fintype.card (Tensor n) : ℝ) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          simp [ha]
    _ = (Fintype.card (Tensor n) : ℝ) * (A_fin.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

def zeroSet (S : Finset (Tensor n)) : Set (Tensor n) := {x | ∀ R ∈ S, dot R x = 0}

def gates (S : Finset (Tensor n)) (u : Factors n) : ℝ := mark (zeroSet S) (pureTensor u)

lemma gates_bool (S : Finset (Tensor n)) : Boolean (gates S) := fun _ => mark_cases _ _

lemma gates_one (S : Finset (Tensor n)) (u : Factors n) :
    gates S u = 1 ↔ ∀ R ∈ S, dot R (pureTensor u) = 0 := by
  unfold gates mark
  by_cases h : pureTensor u ∈ zeroSet S
  · rw [if_pos h]; exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' (by norm_num),fun h' => absurd h' h⟩

lemma gates_total (S : Finset (Tensor n)) : total (gates S) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h (u v : Factors n) :
      gates S u * gates S (slot i u v) * (1 - gates S (joinAt i u v)) = 0 := by
    rcases gates_bool S u with hu|hu
    · simp [hu]
    rcases gates_bool S (slot i u v) with hv|hv
    · simp [hv]
    have hw := (gates_one S (joinAt i u v)).mpr (fun R hR => by
      rw [join_pure,dot_add_right,(gates_one S _).mp hu R hR,(gates_one S _).mp hv R hR,add_zero])
    simp [hw]
  simp only [violations,h,av_const]

lemma gates_insert (S : Finset (Tensor n)) (R : Tensor n) (u : Factors n) :
    gates (insert R S) u = gates S u * gates {R} u := by
  classical
  by_cases hx : ∀ Q ∈ S, dot Q (pureTensor u) = 0 <;>
    simp [gates,mark,zeroSet,hx] <;> split_ifs <;> simp_all

lemma gates_subset {S T : Finset (Tensor n)} (h : S ⊆ T) (u : Factors n) :
    gates T u ≤ gates S u := by
  rcases gates_bool T u with hu|hu
  · exact hu.trans_le ((gates_bool S).nn _)
  · rw [hu,(gates_one _ _).mpr (fun R hR => (gates_one _ _).mp hu R (h hR))]

lemma gates_diff {S T : Finset (Tensor n)} (h : S ⊆ T) :
    diff (gates S) (gates T) = av (gates S) - av (gates T) := by
  rw [diff_comm]
  have hu (u : Factors n) : gates T u * (1 - gates S u) = 0 := by
    have hm := gates_subset h u
    rcases gates_bool S u with h₁|h₁ <;> rcases gates_bool T u with h₂|h₂ <;>
      simp_all only [zero_mul,sub_self,mul_zero,one_mul] <;> linarith
  simp only [diff,hu,av_const,add_zero]

lemma controlled_loss (S : Finset (Tensor n)) (R : Tensor n) (F : Factors n → ℝ)
    (hf : Boolean F) :
    diff F (gates (insert R S)) ≤ diff F (gates S) + diff F (gates {R}) := by
  unfold diff
  rw [← av_add]
  refine mono fun u => ?_
  rw [gates_insert]
  rcases gates_bool S u with h₁|h₁ <;> rcases gates_bool {R} u with h₂|h₂ <;>
    rw [h₁,h₂] <;> linarith [hf.nn u]

lemma barrier (T : Finset (Tensor n)) (F : Factors n → ℝ)
    (hf : Boolean F) {ε : ℝ} (hε : ∀ R ∈ T, diff F (gates {R}) ≤ ε) :
    diff F (gates T) ≤ T.card*ε := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [diff,gates,mark,zeroSet,av_const]
  | @insert R T h ih =>
    have hu := ih fun Q hQ => hε Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    exact (controlled_loss T R F hf).trans (by linarith [hε R (Finset.mem_insert_self _ _)])

lemma minimizing_gates (S : Finset (Tensor n)) {c : ℝ} (hc : 0 < c) :
    ∃ T ⊆ S, (T.card : ℝ) * c ≤ 1 ∧ ∀ R ∈ S,
      av (gates T) - av (gates (insert R T)) ≤ c := by
  classical
  let cost := fun T : Finset (Tensor n) => av (gates T) + (T.card : ℝ) * c
  obtain ⟨T,hT,hl⟩ := Finset.exists_min_image S.powerset cost
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hs := Finset.mem_powerset.mp hT
  refine ⟨T,hs,?_,?_⟩
  · have hu := hl ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    simp only [cost,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at hu
    linarith [av_nn (gates_bool T).nn,av_le (gates_bool (∅ : Finset (Tensor n))).le]
  · intro R hR
    have hu := hl (insert R T) (Finset.mem_powerset.mpr (Finset.insert_subset hR hs))
    by_cases h : R ∈ T
    · simpa [h] using hc.le
    simp only [cost,Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one] at hu
    linarith

lemma barrier_extend (S T : Finset (Tensor n)) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ R ∈ S, av (gates T) - av (gates (insert R T)) ≤ r/2)
    (hg : ∀ Q, diff (gates T) (gates Q) ≤ r → diff (gates T) (gates Q) ≤ r/2) :
    diff (gates T) (gates (S ∪ T)) ≤ r/2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [diff_refl (gates_bool T)] using (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2))
  | @insert R S _ ih =>
    have hu := ih fun Q hQ => h0 Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.insert_union]
    apply hg
    have he : diff (gates T) (gates {R}) = av (gates T) - av (gates (insert R T)) := by
      rw [← av_sub]
      exact congrAv fun u => by rw [gates_insert]; ring
    apply (controlled_loss (S ∪ T) R _ (gates_bool T)).trans
    rw [he]
    linarith [h0 R (Finset.mem_insert_self _ _)]

theorem many_zeroes (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : Fin d → ℕ} (F : Factors n → ℝ), Boolean F → δ ≤ av F →
      ∀ S : Finset (Tensor n), (∀ R ∈ S, diff F (gates {R}) ≤ ε) → δ/2 ≤ av (gates S) := by
  obtain ⟨b,hb,hh⟩ := profile_gap d (δ/2) (half_pos hd)
  refine ⟨(b/2)*(δ/4),by positivity,?_⟩
  intro n F hf hp S hS
  obtain ⟨T,ht,hcard,hmin⟩ := minimizing_gates S (half_pos hb)
  obtain ⟨r,hr,hr',hg⟩ := hh _ (gates_bool T) (by rw [gates_total]; exact hb.le)
  have hu := barrier_extend S T (hb.le.trans hr)
    (fun R hR => (hmin R hR).trans (by linarith))
    (fun Q => hg _ (gates_bool Q) (by rw [gates_total]; exact hb.le))
  rw [Finset.union_eq_left.mpr ht,gates_diff ht] at hu
  have hv := barrier T F hf (fun R hR => hS R (ht hR))
  rw [diff_comm] at hv
  linarith [diff_nn (gates_bool T) hf,
    mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ δ/4)]


def power (C : Finset (Tensor n)) (R : Tensor n) : ℝ := (∑ a ∈ C, chi R a)^2

def jump (C : Finset (Tensor n)) (t : Tensor n) : ℝ :=
  (C.card : ℝ) - ∑ z ∈ C, mark (C : Set (Tensor n)) (z+t)

lemma power_corr (C : Finset (Tensor n)) (t : Tensor n) :
    ∑ R, power C R * chi R t =
      Fintype.card (Tensor n) * ∑ z ∈ C, mark (C : Set (Tensor n)) (z+t) := by
  classical
  calc
    _ = ∑ R : Tensor n, ∑ a ∈ C, ∑ b ∈ C, chi R (a+t+b) := by
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [power,sq,mul_assoc,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [chi_add_right,chi_add_right]; ring
    _ = ∑ a ∈ C, ∑ b ∈ C, ∑ R : Tensor n, chi R (a+t+b) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [sum_chi_left,tensor_add_eq_zero_iff]
      by_cases ha : a+t ∈ C <;> simp [mark,ha]

lemma power_jump (C : Finset (Tensor n)) (t : Tensor n) :
    ∑ R, power C R * (1-chi R t) = Fintype.card (Tensor n) * jump C t := by
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,power_corr]
  have h : ∑ R, power C R = Fintype.card (Tensor n) * (C.card : ℝ) := parseval C
  rw [h,jump,mul_sub]

def quiet (F : Factors n → ℝ) (ε : ℝ) :=
  Finset.univ.filter fun R : Tensor n => diff F (gates {R}) ≤ ε

lemma chi_comp {F : Factors n → ℝ} (hf : Boolean F) (ε : ℝ) {t : Tensor n}
    (ht : t ∈ zeroSet (quiet F ε)) (R : Tensor n) :
    ε * (1-chi R t) ≤ av (fun u => F u * (1-chi R (pureTensor u))) := by
  have hh : av (fun u => F u * (1-chi R (pureTensor u))) = 2 * diff F (gates {R}) := by
    rw [diff,← av_mul]
    exact congrAv fun u => by
      by_cases h : dot R (pureTensor u) = 0 <;> simp [chi,gates,mark,zeroSet,h] <;> ring
  rw [hh]
  by_cases h : dot R t = 0
  · simp only [chi,h,if_true,sub_self,mul_zero]
    exact mul_nonneg (by norm_num) (diff_nn hf (gates_bool _))
  · have hu : ε < diff F (gates {R}) := lt_of_not_ge fun he =>
      h (ht R (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    rw [chi,if_neg h]
    linarith

lemma jump_comp (C : Finset (Tensor n)) {F : Factors n → ℝ} (hf : Boolean F) (ε : ℝ)
    {t : Tensor n} (ht : t ∈ zeroSet (quiet F ε)) :
    ε * jump C t ≤ av (fun u => F u * jump C (pureTensor u)) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (Tensor n) : ℝ))
  rw [mul_left_comm,← power_jump,Finset.mul_sum,← av_mul]
  have he (u : Factors n) :
      Fintype.card (Tensor n) * (F u * jump C (pureTensor u)) =
        ∑ R, F u * (power C R * (1 - chi R (pureTensor u))) := by
    rw [mul_left_comm,← power_jump,Finset.mul_sum]
  simp_rw [he]
  rw [av_sum]
  refine Finset.sum_le_sum fun R _ => ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (chi_comp hf ε ht R) (by unfold power; positivity :
      0 ≤ power C R)).trans_eq ?_
  rw [← av_mul]
  exact congrAv fun u => by ring

lemma jump_bound {C : Finset (Tensor n)} {F : Factors n → ℝ} (hf : Boolean F)
    {ε κ : ℝ} (he : 0 < ε) (hk : 0 < κ) (hke : κ ≤ ε/2)
    (h : (1-κ) * av F * C.card ≤
        ∑ z ∈ C, av (fun u => F u * profile (mark (C : Set (Tensor n))) z u))
    {t : Tensor n} (ht : t ∈ zeroSet (quiet F ε)) :
    (1/2:ℝ) * C.card ≤ ∑ z ∈ C, mark (C : Set (Tensor n)) (z+t) := by
  have hu := jump_comp C hf ε ht
  have hj : av (fun u => F u * jump C (pureTensor u)) = av F * C.card -
      ∑ z ∈ C, av (fun u => F u * mark (C : Set (Tensor n)) (z+pureTensor u)) := by
    rw [← av_sum,← mul_av,← av_sub]
    exact congrAv fun u => by rw [jump,mul_sub,Finset.mul_sum]
  rw [hj] at hu
  unfold jump at hu
  have hcap : κ * av F ≤ ε/2 := (mul_le_of_le_one_right hk.le (av_le hf.le)).trans hke
  unfold profile at h
  apply le_of_mul_le_mul_left _ he
  linarith [mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) C.card)]

lemma dense_translate {C : Finset (Tensor n)} (hc : C.Nonempty) {L : Set (Tensor n)} {k : ℕ}
    (hl : IsSimple L k)
    (h : ∀ t ∈ L, (1/2:ℝ) * C.card ≤ ∑ z ∈ C, mark (C : Set (Tensor n)) (z+t)) :
    ∃ D : Set (Tensor n), IsSimple D k ∧
      (1/2:ℝ) * av (mark D) ≤ av (fun x => mark D x * mark (C : Set (Tensor n)) x) := by
  classical
  by_contra! hn
  have hu (z : Tensor n) (_ : z ∈ C) :
      av (fun t => mark L t * mark (C : Set (Tensor n)) (z+t)) < (1/2:ℝ)*av (mark L) := by
    have he := hn (translate z L) (translate_simple hl z)
    rw [translate_av,← av_shift z] at he
    simpa only [translate_mark,add_comm z] using he
  have hc' := Finset.sum_lt_sum_of_nonempty hc hu
  rw [← av_sum C (fun t z => mark L t * mark (C : Set (Tensor n)) (z+t)),
    Finset.sum_const,nsmul_eq_mul] at hc'
  apply hc'.not_ge
  rw [← mul_assoc,mul_comm _ (1/2:ℝ),← av_mul]
  refine mono fun t => ?_
  rw [← Finset.mul_sum]
  by_cases ht : t ∈ L
  · simpa [mark,ht] using h t ht
  · simp [mark,ht]

def ExactCase (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ {n : Fin d → ℕ}, (∀ i, 0 < n i) →
    ∀ S : Finset (Tensor n), δ ≤ av (gates S) →
      ∃ L : Set (Tensor n), IsSimple L k ∧ L ⊆ zeroSet S

theorem near_of_exact (h : ExactCase d) : Near d := by
  intro δ hd
  obtain ⟨ε,he,hu⟩ := many_zeroes d hd
  obtain ⟨k,hk⟩ := h (δ/2) (half_pos hd)
  let κ := min 1 (ε/2)
  have hp : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hp,min_le_left _ _,k,1/2,by norm_num,?_⟩
  intro n hn F hf hF C hC hcl
  have hs := hu F hf hF (quiet F ε) (fun _ hR => (Finset.mem_filter.mp hR).2)
  obtain ⟨L,hL,hl⟩ := hk hn _ hs
  exact dense_translate hC hL fun _ ht => jump_bound hf he hp (min_le_right _ _) hcl (hl ht)

theorem from_exact (h : ∀ d : ℕ, 0 < d → ExactCase d) :
    type_of% @OMA.S_arxiv_1809_10938.main :=
  from_near (fun d hd => near_of_exact (h d hd))



/-! Exact subspace case: multilinear functions on tuples of vectors. -/

abbrev Form {d : ℕ} (n : Fin d → ℕ) := Factors n → ZMod 2

/-- Functions additive in each coordinate of `I` and independent of the others. -/
def ML (I : Finset (Fin d)) : Submodule (ZMod 2) (Form n) where
  carrier := {f | (∀ i ∈ I, ∀ u v, f (joinAt i u v) = f u + f (slot i u v)) ∧
    ∀ i ∉ I, ∀ u v, f (slot i u v) = f u}
  add_mem' := by
    intro f g hf hg
    refine ⟨fun i hi u v => ?_,fun i hi u v => ?_⟩
    · simp only [Pi.add_apply,hf.1 i hi,hg.1 i hi]; ring
    · simp only [Pi.add_apply,hf.2 i hi,hg.2 i hi]
  zero_mem' := ⟨fun _ _ _ _ => by simp,fun _ _ _ _ => rfl⟩
  smul_mem' := by
    intro c f hf
    refine ⟨fun i hi u v => ?_,fun i hi u v => ?_⟩
    · simp only [Pi.smul_apply,hf.1 i hi,smul_add]
    · simp only [Pi.smul_apply,hf.2 i hi]

/-- A finite list of generators, each with its nonempty set of coordinates. -/
def Valid (I : Finset (Fin d)) (G : Finset (Finset (Fin d) × Form n)) : Prop :=
  ∀ p ∈ G, p.1.Nonempty ∧ p.1 ⊆ I ∧ p.2 ∈ ML p.1

def idl (I : Finset (Fin d)) (G : Finset (Finset (Fin d) × Form n)) :
    Submodule (ZMod 2) (Form n) :=
  Submodule.span (ZMod 2) {f | ∃ p ∈ G, ∃ h ∈ ML (I \ p.1), f = p.2 * h}

/-- Sums of at most `k` elements of `A`. -/
def Sums (A : Set (Form n)) (k : ℕ) : Set (Form n) :=
  {f | ∃ l : List (Form n), l.length ≤ k ∧ (∀ x ∈ l, x ∈ A) ∧ l.sum = f}

/-- Products over the splittings of `I` whose first part is in `S`. -/
def Atom (I : Finset (Fin d)) (S : Finset (Finset (Fin d))) : Set (Form n) :=
  {f | ∃ J ∈ S, J ⊆ I ∧ ∃ a ∈ ML J, ∃ b ∈ ML (I \ J), f = a * b}

def fix (Q : Finset (Fin d)) (s : Factors n) (f : Form n) : Form n := fun u => f (splice Q s u)

/-- Weight of the points of `F` where `f` is nonzero. -/
def leak (F : Factors n → ℝ) (f : Form n) : ℝ := av (fun u => F u * (if f u = 0 then 0 else 1))

/-- The exact statement for the coordinate set `I`. -/
def Exact (I : Finset (Fin d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ {n : Fin d → ℕ} (F : Factors n → ℝ), Boolean F → δ ≤ av F →
    ∃ G : Finset (Finset (Fin d) × Form n), Valid I G ∧ G.card ≤ k ∧
      ∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) → R ∈ idl I G

/-- The same with a small error allowed. -/
def Robust (I : Finset (Fin d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∀ {n : Fin d → ℕ} (F : Factors n → ℝ),
    Boolean F → δ ≤ av F →
    ∃ G : Finset (Finset (Fin d) × Form n), Valid I G ∧ G.card ≤ k ∧
      ∀ R ∈ ML I, leak F R ≤ ε → R ∈ idl I G

open Classical in
def h1_gates (S : Finset (Form n)) (u : Factors n) : ℝ := if ∀ f ∈ S, f u = 0 then 1 else 0

lemma h1_gates_bool (S : Finset (Form n)) : Boolean (h1_gates S) := by
  intro u
  unfold h1_gates
  split_ifs <;> simp

lemma h1_gates_one (S : Finset (Form n)) (u : Factors n) :
    h1_gates S u = 1 ↔ ∀ f ∈ S, f u = 0 := by
  unfold h1_gates
  by_cases h : ∀ f ∈ S, f u = 0
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

lemma h1_slot_join (i : Fin d) (u v : Factors n) : slot i u (joinAt i u v) = joinAt i u v := by
  simp [slot, joinAt]

lemma h1_ml_join {I : Finset (Fin d)} {f : Form n} (hf : f ∈ ML I) (i : Fin d) (u v : Factors n)
    (hu : f u = 0) (hv : f (slot i u v) = 0) : f (joinAt i u v) = 0 := by
  by_cases hi : i ∈ I
  · rw [hf.1 i hi, hu, hv, add_zero]
  · have h2 := hf.2 i hi u (joinAt i u v)
    rw [h1_slot_join] at h2
    rw [h2, hu]

lemma h1_gates_total {I : Finset (Fin d)} (S : Finset (Form n)) (hS : ∀ f ∈ S, f ∈ ML I) :
    total (h1_gates S) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h (u v : Factors n) :
      h1_gates S u * h1_gates S (slot i u v) * (1 - h1_gates S (joinAt i u v)) = 0 := by
    rcases h1_gates_bool S u with hu|hu
    · simp [hu]
    rcases h1_gates_bool S (slot i u v) with hv|hv
    · simp [hv]
    have hw := (h1_gates_one S (joinAt i u v)).mpr (fun f hf =>
      h1_ml_join (hS f hf) i u v ((h1_gates_one S _).mp hu f hf) ((h1_gates_one S _).mp hv f hf))
    simp [hw]
  simp only [violations,h,av_const]

lemma h1_gates_insert (S : Finset (Form n)) (R : Form n) (u : Factors n) :
    h1_gates (insert R S) u = h1_gates S u * h1_gates {R} u := by
  unfold h1_gates
  split_ifs <;> simp_all

lemma h1_gates_subset {S T : Finset (Form n)} (h : S ⊆ T) (u : Factors n) :
    h1_gates T u ≤ h1_gates S u := by
  rcases h1_gates_bool T u with hu|hu
  · exact hu.trans_le ((h1_gates_bool S).nn _)
  · rw [hu,(h1_gates_one _ _).mpr (fun R hR => (h1_gates_one _ _).mp hu R (h hR))]

lemma h1_gates_diff {S T : Finset (Form n)} (h : S ⊆ T) :
    diff (h1_gates S) (h1_gates T) = av (h1_gates S) - av (h1_gates T) := by
  rw [diff_comm]
  have hu (u : Factors n) : h1_gates T u * (1 - h1_gates S u) = 0 := by
    have hm := h1_gates_subset h u
    rcases h1_gates_bool S u with h₁|h₁ <;> rcases h1_gates_bool T u with h₂|h₂ <;>
      simp_all only [zero_mul,sub_self,mul_zero,one_mul] <;> linarith
  simp only [diff,hu,av_const,add_zero]

lemma h1_controlled_loss (S : Finset (Form n)) (R : Form n) (F : Factors n → ℝ)
    (hf : Boolean F) :
    diff F (h1_gates (insert R S)) ≤ diff F (h1_gates S) + diff F (h1_gates {R}) := by
  unfold diff
  rw [← av_add]
  refine mono fun u => ?_
  rw [h1_gates_insert]
  rcases h1_gates_bool S u with h₁|h₁ <;> rcases h1_gates_bool {R} u with h₂|h₂ <;>
    rw [h₁,h₂] <;> linarith [hf.nn u]

lemma h1_barrier (T : Finset (Form n)) (F : Factors n → ℝ)
    (hf : Boolean F) {ε : ℝ} (hε : ∀ R ∈ T, diff F (h1_gates {R}) ≤ ε) :
    diff F (h1_gates T) ≤ T.card*ε := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [diff,h1_gates,av_const]
  | @insert R T h ih =>
    have hu := ih fun Q hQ => hε Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    exact (h1_controlled_loss T R F hf).trans (by linarith [hε R (Finset.mem_insert_self _ _)])

lemma h1_minimizing (S : Finset (Form n)) {c : ℝ} (hc : 0 < c) :
    ∃ T ⊆ S, (T.card : ℝ) * c ≤ 1 ∧ ∀ R ∈ S,
      av (h1_gates T) - av (h1_gates (insert R T)) ≤ c := by
  classical
  let cost := fun T : Finset (Form n) => av (h1_gates T) + (T.card : ℝ) * c
  obtain ⟨T,hT,hl⟩ := Finset.exists_min_image S.powerset cost
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hs := Finset.mem_powerset.mp hT
  refine ⟨T,hs,?_,?_⟩
  · have hu := hl ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    simp only [cost,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at hu
    linarith [av_nn (h1_gates_bool T).nn,av_le (h1_gates_bool (∅ : Finset (Form n))).le]
  · intro R hR
    have hu := hl (insert R T) (Finset.mem_powerset.mpr (Finset.insert_subset hR hs))
    by_cases h : R ∈ T
    · simpa [h] using hc.le
    simp only [cost,Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one] at hu
    linarith

lemma h1_barrier_extend {I : Finset (Fin d)} (S T : Finset (Form n)) {r : ℝ} (hr : 0 ≤ r)
    (hS : ∀ f ∈ S, f ∈ ML I) (hT : ∀ f ∈ T, f ∈ ML I)
    (h0 : ∀ R ∈ S, av (h1_gates T) - av (h1_gates (insert R T)) ≤ r/2)
    (hg : ∀ Q : Finset (Form n), (∀ f ∈ Q, f ∈ ML I) →
      diff (h1_gates T) (h1_gates Q) ≤ r → diff (h1_gates T) (h1_gates Q) ≤ r/2) :
    diff (h1_gates T) (h1_gates (S ∪ T)) ≤ r/2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [diff_refl (h1_gates_bool T)] using (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2))
  | @insert R S _ ih =>
    have hu := ih (fun f hf => hS f (Finset.mem_insert_of_mem hf))
      fun Q hQ => h0 Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.insert_union]
    refine hg _ ?_ ?_
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hS _ (Finset.mem_insert_self _ _)
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact hS f (Finset.mem_insert_of_mem hf)
        · exact hT f hf
    · have he : diff (h1_gates T) (h1_gates {R}) =
          av (h1_gates T) - av (h1_gates (insert R T)) := by
        rw [← av_sub]
        exact congrAv fun u => by rw [h1_gates_insert]; ring
      apply (h1_controlled_loss (S ∪ T) R _ (h1_gates_bool T)).trans
      rw [he]
      linarith [h0 R (Finset.mem_insert_self _ _)]

theorem h1_many (I : Finset (Fin d)) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : Fin d → ℕ} (F : Factors n → ℝ), Boolean F → δ ≤ av F →
      ∀ S : Finset (Form n), (∀ f ∈ S, f ∈ ML I) → (∀ f ∈ S, diff F (h1_gates {f}) ≤ ε) →
        δ/2 ≤ av (h1_gates S) := by
  obtain ⟨b,hb,hh⟩ := profile_gap d (δ/2) (half_pos hd)
  refine ⟨(b/2)*(δ/4),by positivity,?_⟩
  intro n F hf hp S hM hS
  obtain ⟨T,ht,hcard,hmin⟩ := h1_minimizing S (half_pos hb)
  have hMT : ∀ f ∈ T, f ∈ ML I := fun f hf => hM f (ht hf)
  obtain ⟨r,hr,hr',hg⟩ := hh _ (h1_gates_bool T) (by rw [h1_gates_total T hMT]; exact hb.le)
  have hu := h1_barrier_extend S T (hb.le.trans hr) hM hMT
    (fun R hR => (hmin R hR).trans (by linarith))
    (fun Q hQ => hg _ (h1_gates_bool Q) (by rw [h1_gates_total Q hQ]; exact hb.le))
  rw [Finset.union_eq_left.mpr ht,h1_gates_diff ht] at hu
  have hv := h1_barrier T F hf (fun R hR => hS R (ht hR))
  rw [diff_comm] at hv
  linarith [diff_nn (h1_gates_bool T) hf,
    mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ δ/4)]

lemma h1_leak (F : Factors n → ℝ) (f : Form n) : leak F f = diff F (h1_gates {f}) := by
  unfold leak diff
  refine congrAv fun u => ?_
  by_cases h : f u = 0 <;> simp [h1_gates, h]

lemma robust_of_exact {I : Finset (Fin d)} (h : Exact I) : Robust I := by
  classical
  intro δ hδ
  obtain ⟨ε, hε, hm⟩ := h1_many I hδ
  obtain ⟨k, hk⟩ := h (δ/2) (half_pos hδ)
  refine ⟨ε, hε, k, ?_⟩
  intro n F hF hFδ
  let S : Finset (Form n) := Finset.univ.filter (fun f => f ∈ ML I ∧ leak F f ≤ ε)
  have hS := hm F hF hFδ S (fun f hf => (Finset.mem_filter.mp hf).2.1)
    (fun f hf => by rw [← h1_leak]; exact (Finset.mem_filter.mp hf).2.2)
  obtain ⟨G, hG, hc, hR⟩ := hk (h1_gates S) (h1_gates_bool S) hS
  refine ⟨G, hG, hc, fun R hR1 hR2 => hR R hR1 fun u hu => (h1_gates_one S u).mp hu R ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR1, hR2⟩

def h1_sg {V : Type} (l : V → ZMod 2) (z : V) : ℝ := if l z = 0 then 1 else -1

lemma h1_sign_sum {V : Type} [AddCommGroup V] [Fintype V] (μ : V → ZMod 2)
    (hμ : ∀ z w, μ (z + w) = μ z + μ w) (z0 : V) (hz0 : μ z0 ≠ 0) : ∑ z, h1_sg μ z = 0 := by
  have h1 : μ z0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hz0
  have hshift : ∑ z, h1_sg μ (z + z0) = ∑ z, h1_sg μ z :=
    Equiv.sum_comp (Equiv.addRight z0) (h1_sg μ)
  have hneg : ∀ z, h1_sg μ (z + z0) = -h1_sg μ z := by
    intro z
    unfold h1_sg
    rw [hμ, h1]
    rcases zmod2_eq_zero_or_one (μ z) with h | h <;> rw [h]
    · simp
    · rw [zmod2_add_self]; simp
  simp only [hneg, Finset.sum_neg_distrib] at hshift
  linarith

lemma h1_few {V : Type} [AddCommGroup V] [Fintype V] (E : Finset V) (Λ : Finset (V → ZMod 2))
    (hadd : ∀ l ∈ Λ, ∀ z w, l (z + w) = l z + l w) (hE : ∀ l ∈ Λ, ∀ z ∈ E, l z = 0) :
    (E.card : ℝ) * Λ.card ≤ Fintype.card V := by
  classical
  have horth : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∑ z, h1_sg l z * h1_sg l' z =
      if l = l' then (Fintype.card V : ℝ) else 0 := by
    intro l hl l' hl'
    have hm : ∀ z, h1_sg l z * h1_sg l' z = h1_sg (fun z => l z + l' z) z :=
      fun z => (zmod2_sign_add _ _).symm
    simp only [hm]
    split_ifs with he
    · subst he
      simp [h1_sg, zmod2_add_self]
    · have hx : ∃ z0, l z0 + l' z0 ≠ 0 := by
        by_contra hc
        exact he (funext fun z => ((zmod2_add_eq_zero_iff (l z) (l' z)).mp
          (by by_contra h'; exact hc ⟨z, h'⟩)).symm)
      obtain ⟨z0, hz0⟩ := hx
      exact h1_sign_sum _ (fun z w => by rw [hadd l hl, hadd l' hl']; ring) z0 hz0
  have hsq : ∑ z, (∑ l ∈ Λ, h1_sg l z) ^ 2 = (Λ.card : ℝ) * Fintype.card V := by
    calc ∑ z, (∑ l ∈ Λ, h1_sg l z) ^ 2
        = ∑ z, ∑ l ∈ Λ, ∑ l' ∈ Λ, h1_sg l z * h1_sg l' z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ l ∈ Λ, ∑ l' ∈ Λ, ∑ z, h1_sg l z * h1_sg l' z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ l ∈ Λ, ∑ l' ∈ Λ, (if l = l' then (Fintype.card V : ℝ) else 0) :=
          Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l' hl' => horth l hl l' hl'
      _ = ∑ l ∈ Λ, (Fintype.card V : ℝ) :=
          Finset.sum_congr rfl fun l hl => by rw [Finset.sum_ite_eq, if_pos hl]
      _ = (Λ.card : ℝ) * Fintype.card V := by rw [Finset.sum_const, nsmul_eq_mul]
  have hE2 : ∀ z ∈ E, (∑ l ∈ Λ, h1_sg l z) ^ 2 = (Λ.card : ℝ) ^ 2 := by
    intro z hz
    rw [Finset.sum_congr rfl fun l hl => (show h1_sg l z = 1 by simp [h1_sg, hE l hl z hz])]
    simp
  have hlow : (E.card : ℝ) * (Λ.card : ℝ) ^ 2 ≤ ∑ z, (∑ l ∈ Λ, h1_sg l z) ^ 2 := by
    calc (E.card : ℝ) * (Λ.card : ℝ) ^ 2 = ∑ z ∈ E, (∑ l ∈ Λ, h1_sg l z) ^ 2 := by
          rw [Finset.sum_congr rfl hE2]; simp
      _ ≤ ∑ z, (∑ l ∈ Λ, h1_sg l z) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos Λ.card with h0 | h0
  · rw [h0]; simp
  · have hpos : (0:ℝ) < Λ.card := by exact_mod_cast h0
    nlinarith [hlow, hsq, hpos]

lemma h1_slot_join' (i : Fin d) (u v : Factors n) : slot i u (joinAt i u v) = joinAt i u v := by
  simp [slot, joinAt]

lemma h1_idl_sum {I : Finset (Fin d)} {G : Finset (Finset (Fin d) × Form n)} {f : Form n}
    (hf : f ∈ idl I G) : ∃ h : Finset (Fin d) × Form n → Form n,
      (∀ p ∈ G, h p ∈ ML (I \ p.1)) ∧ f = ∑ p ∈ G, p.2 * h p := by
  classical
  unfold idl at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, g, hg, rfl⟩ := hx
    refine ⟨fun q => if q = p then g else 0, fun q _ => ?_, ?_⟩
    · by_cases hq : q = p
      · subst hq; simpa using hg
      · simp only [hq, if_false]; exact (ML _).zero_mem
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq; simp [hq]
      · intro hp'; exact absurd hp hp'
  | zero => exact ⟨fun _ => 0, fun _ _ => (ML _).zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, hh1, rfl⟩ := hx
    obtain ⟨h2, hh2, rfl⟩ := hy
    refine ⟨fun q => h1 q + h2 q, fun q hq => (ML _).add_mem (hh1 q hq) (hh2 q hq), ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  | smul c x _ hx =>
    obtain ⟨h1, hh1, rfl⟩ := hx
    refine ⟨fun q => c • h1 q, fun q hq => (ML _).smul_mem c (hh1 q hq), ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (mul_smul_comm c q.2 (h1 q)).symm

lemma h1_upd_add {I : Finset (Fin d)} {R : Form n} (hR : R ∈ ML I) {i : Fin d} (hi : i ∈ I)
    (u : Factors n) (z w : Fin (n i) → ZMod 2) :
    R (Function.update u i (z + w)) = R (Function.update u i z) + R (Function.update u i w) := by
  have h := hR.1 i hi (Function.update u i z) (Function.update u i w)
  simp only [joinAt, slot, Function.update_self, Function.update_idem] at h
  exact h

lemma h1_lin {I : Finset (Fin d)} {R : Form n} (hR : R ∈ ML I) {i : Fin d} (hi : i ∈ I)
    (u : Factors n) : R u = ∑ c, u i c * R (Function.update u i (Pi.single c 1)) := by
  classical
  let L : (Fin (n i) → ZMod 2) →+ ZMod 2 :=
    AddMonoidHom.mk' (fun z => R (Function.update u i z)) (h1_upd_add hR hi u)
  have h1 : R u = L (∑ c, Pi.single c (u i c)) := by
    rw [Finset.univ_sum_single]
    show R u = R (Function.update u i (u i))
    rw [Function.update_eq_self]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases zmod2_eq_zero_or_one (u i c) with h | h
  · rw [h, Pi.single_zero, map_zero, zero_mul]
  · rw [h, one_mul]; rfl

lemma h1_upd_join {i j : Fin d} (hij : j ≠ i) (u v : Factors n) (e : Fin (n i) → ZMod 2) :
    Function.update (joinAt j u v) i e =
      joinAt j (Function.update u i e) (Function.update v i e) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [joinAt, hij, Ne.symm hij]
  · by_cases hk' : k = j
    · subst hk'; simp [joinAt, hk, Ne.symm hk]
    · simp [joinAt, hk, hk']

lemma h1_upd_slot {i j : Fin d} (hij : j ≠ i) (u v : Factors n) (e : Fin (n i) → ZMod 2) :
    Function.update (slot j u v) i e =
      slot j (Function.update u i e) (Function.update v i e) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [slot, hij, Ne.symm hij]
  · by_cases hk' : k = j
    · subst hk'; simp [slot, hk, Ne.symm hk]
    · simp [slot, hk, hk']

lemma h1_Rc_mem {I : Finset (Fin d)} {R : Form n} (hR : R ∈ ML I) {i : Fin d}
    (e : Fin (n i) → ZMod 2) : (fun u => R (Function.update u i e)) ∈ ML (I.erase i) := by
  refine ⟨fun j hj u v => ?_, fun j hj u v => ?_⟩
  · have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjI : j ∈ I := Finset.mem_of_mem_erase hj
    simp only [h1_upd_join hji, h1_upd_slot hji]
    exact hR.1 j hjI _ _
  · by_cases hji : j = i
    · subst hji
      simp only [slot, Function.update_idem]
    · have hjI : j ∉ I := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
      simp only [h1_upd_slot hji]
      exact hR.2 j hjI _ _

lemma h1_bmem {I J : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) (hJ : i ∉ J)
    (h : Fin (n i) → Form n) (hh : ∀ c, h c ∈ ML (I.erase i \ J)) :
    (fun u : Factors n => ∑ c, u i c * h c u) ∈ ML (I \ J) := by
  refine ⟨fun j hj u v => ?_, fun j hj u v => ?_⟩
  · by_cases hji : j = i
    · subst hji
      have hn : j ∉ I.erase j \ J := by simp
      have e1 : ∀ c, h c (joinAt j u v) = h c u := fun c => by
        have := (hh c).2 j hn u (joinAt j u v)
        rwa [h1_slot_join'] at this
      have e2 : ∀ c, h c (slot j u v) = h c u := fun c => (hh c).2 j hn u v
      simp only [e1, e2, ← Finset.sum_add_distrib, ← add_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [joinAt, slot]
    · have hj' : j ∈ I.erase i \ J := by
        simp only [Finset.mem_sdiff, Finset.mem_erase] at hj ⊢; exact ⟨⟨hji, hj.1⟩, hj.2⟩
      have e : ∀ c, h c (joinAt j u v) = h c u + h c (slot j u v) :=
        fun c => (hh c).1 j hj' u v
      simp only [e, mul_add, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;>
        simp [joinAt, slot, Ne.symm hji, hji]
  · have hji : j ≠ i := fun h' => hj (by rw [h']; exact Finset.mem_sdiff.mpr ⟨hi, hJ⟩)
    have hj' : j ∉ I.erase i \ J := fun h' => hj (by
      simp only [Finset.mem_sdiff, Finset.mem_erase] at h' ⊢; exact ⟨h'.1.2, h'.2⟩)
    have e : ∀ c, h c (slot j u v) = h c u := fun c => (hh c).2 j hj' u v
    simp only [e]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [slot, Ne.symm hji]

lemma h1_vec {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) (C : Factors n → ℝ)
    (G' : Finset (Finset (Fin d) × Form n)) (hG' : Valid (I.erase i) G')
    (hC : ∀ R' ∈ ML (I.erase i), (∀ u, C u = 1 → R' u = 0) → R' ∈ idl (I.erase i) G')
    {R : Form n} (hR : R ∈ ML I) (hv : ∀ s, C s = 1 → ∀ z, R (Function.update s i z) = 0) :
    R ∈ Sums (Atom I ((I.erase i).powerset.erase ∅)) G'.card := by
  classical
  have hc : ∀ c : Fin (n i), ∃ h : Finset (Fin d) × Form n → Form n,
      (∀ p ∈ G', h p ∈ ML (I.erase i \ p.1)) ∧
      (fun u => R (Function.update u i (Pi.single c 1))) = ∑ p ∈ G', p.2 * h p :=
    fun c => h1_idl_sum (hC _ (h1_Rc_mem hR _) fun u hu => hv u hu _)
  choose h hh he using hc
  let b : Finset (Fin d) × Form n → Form n := fun p u => ∑ c, u i c * h c p u
  have hR' : R = ∑ p ∈ G', p.2 * b p := by
    funext u
    rw [h1_lin hR hi u]
    simp only [Finset.sum_apply, Pi.mul_apply, b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show R (Function.update u i (Pi.single c 1)) = (∑ p ∈ G', p.2 * h c p) u from
      congrFun (he c) u]
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  refine ⟨G'.toList.map (fun p => p.2 * b p), by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hp' := Finset.mem_toList.mp hp
    obtain ⟨hne, hsub, hml⟩ := hG' p hp'
    have hiJ : i ∉ p.1 := fun h' => by simpa using hsub h'
    refine ⟨p.1, ?_, fun j hj => Finset.mem_of_mem_erase (hsub hj), p.2, hml, b p, ?_, rfl⟩
    · exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hsub⟩
    · exact h1_bmem hi hiJ (fun c => h c p) (fun c => hh c p hp')
  · rw [hR', Finset.sum_map_toList]

lemma h1_sums_mono {A : Set (Form n)} {k k' : ℕ} (hk : k ≤ k') {f : Form n}
    (hf : f ∈ Sums A k) : f ∈ Sums A k' := by
  obtain ⟨l, hl, hm, hs⟩ := hf
  exact ⟨l, hl.trans hk, hm, hs⟩

lemma h1_card_fibre {F : Factors n → ℝ} (hF : Boolean F) (i : Fin d) (s : Factors n)
    (E : Finset (Fin (n i) → ZMod 2)) (hE : ∀ z, z ∈ E ↔ F (Function.update s i z) = 1) :
    P i F s * Fintype.card (Fin (n i) → ZMod 2) = E.card := by
  classical
  have hV : (0:ℝ) < Fintype.card (Fin (n i) → ZMod 2) := Nat.cast_pos.mpr Fintype.card_pos
  rw [P_coord]
  unfold av
  rw [Fintype.expect_eq_sum_div_card, div_mul_cancel₀ _ hV.ne']
  have h1 : ∀ z, F (Function.update s i z) = if z ∈ E then 1 else 0 := by
    intro z
    rcases hF (Function.update s i z) with h0 | h1
    · have : z ∉ E := fun h => by rw [(hE z).mp h] at h0; norm_num at h0
      rw [if_neg this, h0]
    · rw [if_pos ((hE z).mpr h1), h1]
  simp only [h1]
  simp

lemma h1_fibre {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) {F : Factors n → ℝ}
    (hF : Boolean F) {δ : ℝ} (hδ : 0 < δ) {m0 : ℕ} (hm0 : 2 / δ < m0) (T : Finset (Form n))
    (hTc : T.card = m0) (hT : ∀ x ∈ T, x ∈ ML I ∧ ∀ u, F u = 1 → x u = 0) (s : Factors n)
    (hs : δ / 2 ≤ P i F s) :
    ∃ p ∈ T.offDiag, ∀ z, (p.1 + p.2) (Function.update s i z) = 0 := by
  classical
  by_contra hno
  let f : Form n → (Fin (n i) → ZMod 2) → ZMod 2 := fun x z => x (Function.update s i z)
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    by_contra hne
    exact hno ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, fun z => by
      have := congrFun hxy z
      simp only [f] at this
      show x (Function.update s i z) + y (Function.update s i z) = 0
      rw [this, zmod2_add_self]⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin (n i) → ZMod 2),
      ∀ z, z ∈ E ↔ F (Function.update s i z) = 1 :=
    ⟨Finset.univ.filter (fun z => F (Function.update s i z) = 1), fun z => by simp⟩
  have hfew := h1_few E (T.image f)
    (fun l hl z w => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
      exact h1_upd_add (hT x hx).1 hi s z w)
    (fun l hl z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
      exact (hT x hx).2 _ ((hE z).mp hz))
  rw [Finset.card_image_of_injOn hinj, hTc] at hfew
  have hV : (0:ℝ) < Fintype.card (Fin (n i) → ZMod 2) := Nat.cast_pos.mpr Fintype.card_pos
  have hEc := h1_card_fibre hF i s E hE
  have hδ0 : δ ≠ 0 := hδ.ne'
  have h2 : 2 / δ * (δ / 2) = 1 := by field_simp
  have h3 := mul_lt_mul_of_pos_right hm0 (half_pos hδ)
  rw [h2] at h3
  have h4 : δ / 2 * Fintype.card (Fin (n i) → ZMod 2) ≤ E.card := by
    rw [← hEc]; exact mul_le_mul_of_nonneg_right hs hV.le
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg m0), mul_lt_mul_of_pos_right h3 hV]

lemma h1_one_mem : (1 : Form n) ∈ ML (∅ : Finset (Fin d)) :=
  ⟨fun j hj => by simp at hj, fun _ _ _ _ => rfl⟩

lemma h1_add_self (f : Form n) : f + f = 0 := by
  funext u
  exact zmod2_add_self (f u)

lemma split_start {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) (h : Exact (I.erase i)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ k : ℕ, ∀ {n : Fin d → ℕ} (F : Factors n → ℝ), Boolean F → δ ≤ av F →
    ∃ G : Finset (Finset (Fin d) × Form n), Valid I G ∧ G.card ≤ k ∧
      ∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) → ∃ q ∈ idl I G,
        ∃ r ∈ Sums (Atom I ((I.erase i).powerset.erase ∅)) k, R = q + r := by
  classical
  obtain ⟨m0, hm0⟩ := exists_nat_gt (2 / δ)
  have hm0pos : (0:ℝ) < m0 := lt_of_le_of_lt (by positivity) hm0
  have hc0pos : 0 < δ / (4 * (m0:ℝ) ^ 2) := by positivity
  obtain ⟨k1, hk1⟩ := h _ hc0pos
  refine ⟨max m0 k1, ?_⟩
  intro n F hF hFδ
  let A : Set (Form n) := Atom I ((I.erase i).powerset.erase ∅)
  let good : Finset (Form n) → Prop := fun T => T.card ≤ m0 ∧
    (∀ x ∈ T, x ∈ ML I ∧ ∀ u, F u = 1 → x u = 0) ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x + y ∉ Sums A k1
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Form n))).filter good) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [good]⟩⟩
  have hTg : good T := (Finset.mem_filter.mp hT).2
  have hlt : T.card < m0 := by
    by_contra hge
    have hTc : T.card = m0 := le_antisymm hTg.1 (not_lt.mp hge)
    let D : Form n × Form n → Factors n → ℝ := fun p s =>
      if ∀ z, (p.1 + p.2) (Function.update s i z) = 0 then 1 else 0
    let Q : Factors n → ℝ := fun s => if δ / 2 ≤ P i F s then 1 else 0
    have hQ : δ / 2 ≤ av Q := by
      have h1 : ∀ s, P i F s ≤ Q s + δ / 2 := by
        intro s
        by_cases hs : δ / 2 ≤ P i F s
        · simp only [Q, if_pos hs]; linarith [P_le hF i s]
        · simp only [Q, if_neg hs]; linarith [(not_le.mp hs).le]
      have h2 := mono h1
      rw [av_add, av_const, P_av] at h2
      linarith
    have hQD : ∀ s, Q s ≤ ∑ p ∈ T.offDiag, D p s := by
      intro s
      by_cases hs : δ / 2 ≤ P i F s
      · obtain ⟨p, hp, hpz⟩ := h1_fibre hi hF hδ hm0 T hTc hTg.2.1 s hs
        simp only [Q, if_pos hs]
        refine le_trans ?_ (Finset.single_le_sum (f := fun p => D p s)
          (fun p _ => by simp only [D]; split_ifs <;> norm_num) hp)
        simp only [D, if_pos hpz, le_refl]
      · simp only [Q, if_neg hs]
        exact Finset.sum_nonneg fun p _ => by simp only [D]; split_ifs <;> norm_num
    have hex : ∃ p ∈ T.offDiag, δ / (4 * (m0:ℝ) ^ 2) ≤ av (D p) := by
      by_contra hall
      push Not at hall
      have h1 := mono hQD
      rw [av_sum] at h1
      have h2 : ∑ p ∈ T.offDiag, av (D p) ≤ T.offDiag.card • (δ / (4 * (m0:ℝ) ^ 2)) :=
        Finset.sum_le_card_nsmul _ _ _ fun p hp => (hall p hp).le
      have h3 : (T.offDiag.card : ℝ) ≤ (m0:ℝ) ^ 2 := by
        have hm2 : (m0:ℝ) ^ 2 ≠ 0 := by positivity
        rw [Finset.offDiag_card, hTc]
        have : m0 * m0 - m0 ≤ m0 ^ 2 := by rw [sq]; exact Nat.sub_le _ _
        exact_mod_cast this
      rw [nsmul_eq_mul] at h2
      have h4 : (T.offDiag.card : ℝ) * (δ / (4 * (m0:ℝ) ^ 2)) ≤ δ / 4 := by
        calc (T.offDiag.card : ℝ) * (δ / (4 * (m0:ℝ) ^ 2))
            ≤ (m0:ℝ) ^ 2 * (δ / (4 * (m0:ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = δ / 4 := by field_simp <;> ring
      linarith
    obtain ⟨p, hp, hpD⟩ := hex
    obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
    have hDb : Boolean (D p) := fun s => by simp only [D]; split_ifs <;> simp
    obtain ⟨G', hG', hG'c, hC'⟩ := hk1 (D p) hDb hpD
    have hML : p.1 + p.2 ∈ ML I := (ML I).add_mem (hTg.2.1 _ hp1).1 (hTg.2.1 _ hp2).1
    have hv : ∀ s, D p s = 1 → ∀ z, (p.1 + p.2) (Function.update s i z) = 0 := by
      intro s hs
      by_contra hc
      have h0 : D p s = 0 := if_neg hc
      rw [h0] at hs
      norm_num at hs
    have hS := h1_vec hi (D p) G' hG' hC' hML hv
    exact hTg.2.2 _ hp1 _ hp2 hp12 (h1_sums_mono hG'c hS)
  have hmemG : ∀ x ∈ T, x ∈ idl I (T.image fun x => (I, x)) := by
    intro x hx
    refine Submodule.subset_span ⟨(I, x), Finset.mem_image_of_mem _ hx, 1, ?_, (mul_one x).symm⟩
    simpa using (h1_one_mem : (1 : Form n) ∈ ML (∅ : Finset (Fin d)))
  refine ⟨T.image fun x => (I, x), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨i, hi⟩, subset_refl _, (hTg.2.1 x hx).1⟩
  · exact Finset.card_image_le.trans (hTg.1.trans (le_max_left _ _))
  · intro R hR hRv
    by_cases hRT : R ∈ T
    · exact ⟨R, hmemG R hRT, 0, ⟨[], by simp, by simp, by simp⟩, (add_zero R).symm⟩
    · have hex : ∃ x ∈ T, R + x ∈ Sums A k1 := by
        by_contra hno
        push Not at hno
        have hgood : good (insert R T) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hRT]; omega
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact ⟨hR, hRv⟩
            · exact hTg.2.1 x hx
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hno y hy'
            · rw [add_comm]; exact hno x hx'
            · exact hTg.2.2 x hx' y hy' hxy
        have h1 := hmax (insert R T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
        rw [Finset.card_insert_of_notMem hRT] at h1
        omega
      obtain ⟨x, hx, hRx⟩ := hex
      refine ⟨x, hmemG x hx, R + x, h1_sums_mono (le_max_right _ _) hRx, ?_⟩
      rw [add_comm R x, ← add_assoc, h1_add_self, zero_add]

lemma h1_dep {K : Finset (Fin d)} {f : Form n} (hf : f ∈ ML K) {u w : Factors n}
    (h : ∀ i ∈ K, u i = w i) : f u = f w := by
  classical
  have key : ∀ s : Finset (Fin d), f u = f (fun j => if j ∈ s then w j else u j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hs ih =>
      have he : (fun j => if j ∈ insert i s then w j else u j) =
          slot i (fun j => if j ∈ s then w j else u j) w := by
        funext j
        by_cases hj : j = i
        · rw [hj]; simp [slot]
        · simp [slot, hj]
      rw [ih, he]
      by_cases hi : i ∈ K
      · congr 1
        funext j
        by_cases hj : j = i
        · rw [hj]; simp [slot, hs, h i hi]
        · simp [slot, hj]
      · exact (hf.2 i hi _ _).symm
  have := key Finset.univ
  simpa using this

def h1_e (j : ∀ i : Fin d, Fin (n i)) : Factors n := fun i c => if c = j i then 1 else 0

lemma h1_dot_e (R : Tensor n) (j : ∀ i : Fin d, Fin (n i)) :
    dot R (pureTensor (h1_e j)) = R j := by
  have hp : pureTensor (h1_e j) = fun j' => if j' = j then 1 else 0 := by
    funext j'
    unfold pureTensor h1_e
    by_cases hj : j' = j
    · subst hj; simp
    · have hx : ∃ i, j' i ≠ j i := by
        by_contra hc
        exact hj (funext fun i => by_contra fun h' => hc ⟨i, h'⟩)
      obtain ⟨i, hi⟩ := hx
      rw [if_neg hj]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hp]
  unfold dot
  simp

def h1_inv (J : Finset (Fin d)) (x : PartialIndex n J) (b : PartialIndex n Jᶜ) :
    ∀ i : Fin d, Fin (n i) :=
  fun i => if h : i ∈ J then x ⟨i, h⟩ else b ⟨i, Finset.mem_compl.mpr h⟩

def h1_eqv (J : Finset (Fin d)) :
    (∀ i : Fin d, Fin (n i)) ≃ PartialIndex n J × PartialIndex n Jᶜ where
  toFun j := (fun i => j i, fun i => j i)
  invFun p := h1_inv J p.1 p.2
  left_inv j := by
    funext i
    by_cases h : i ∈ J <;> simp [h1_inv, h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp [h1_inv, i.2]
    · funext i
      simp [h1_inv, Finset.mem_compl.mp i.2]

lemma h1_split_sum (J : Finset (Fin d)) (φ : (∀ i : Fin d, Fin (n i)) → ZMod 2) :
    ∑ j, φ j = ∑ b : PartialIndex n Jᶜ, ∑ x : PartialIndex n J, φ (h1_inv J x b) := by
  rw [← (h1_eqv J).symm.sum_comp φ, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

def h1_ext (J : Finset (Fin d)) (x : PartialIndex n J) : Factors n :=
  fun i c => if h : i ∈ J then (if c = x ⟨i, h⟩ then 1 else 0) else 0

def h1_ext' (J : Finset (Fin d)) (b : PartialIndex n Jᶜ) : Factors n :=
  fun i c => if h : i ∈ J then 0 else (if c = b ⟨i, Finset.mem_compl.mpr h⟩ then 1 else 0)

lemma h1_gen {J : Finset (Fin d)} {q g : Form n} (hq : q ∈ ML J)
    (hg : g ∈ ML (Finset.univ \ J)) (a : Tensor n)
    (ha : ∀ b, ∑ x, q (h1_ext J x) * slice J a b x = 0) :
    ∑ j, (q * g) (h1_e j) * a j = 0 := by
  rw [h1_split_sum J]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hx : ∀ x, (q * g) (h1_e (h1_inv J x b)) * a (h1_inv J x b) =
      g (h1_ext' J b) * (q (h1_ext J x) * slice J a b x) := by
    intro x
    have h1 : q (h1_e (h1_inv J x b)) = q (h1_ext J x) := by
      refine h1_dep hq fun i hi => ?_
      funext c
      simp [h1_e, h1_inv, h1_ext, hi]
    have h2 : g (h1_e (h1_inv J x b)) = g (h1_ext' J b) := by
      refine h1_dep hg fun i hi => ?_
      have hi' : i ∉ J := (Finset.mem_sdiff.mp hi).2
      funext c
      simp [h1_e, h1_inv, h1_ext', hi']
    have hs : slice J a b x = a (h1_inv J x b) := rfl
    rw [Pi.mul_apply, h1, h2, hs]
    ring
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, ha b, mul_zero]

def h1_psi (a : Tensor n) : Form n →ₗ[ZMod 2] ZMod 2 where
  toFun f := ∑ j, f (h1_e j) * a j
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_assoc]

def h1_Phi (G : Finset (Finset (Fin d) × Form n)) (J : Finset (Fin d)) :
    PartialTensor n J →ₗ[ZMod 2] (↥G → ZMod 2) where
  toFun T := fun p => if p.1.1 = J then ∑ x, p.1.2 (h1_ext J x) * T x else 0
  map_add' T T' := by
    funext p
    by_cases hp : p.1.1 = J <;> simp [hp, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    funext p
    by_cases hp : p.1.1 = J <;> simp [hp, Finset.mul_sum, mul_left_comm]

lemma h1_rank (G : Finset (Finset (Fin d) × Form n)) (J : Finset (Fin d)) :
    Module.finrank (ZMod 2) (PartialTensor n J ⧸ LinearMap.ker (h1_Phi G J)) ≤ G.card := by
  rw [(h1_Phi G J).quotKerEquivRange.finrank_eq]
  refine (Submodule.finrank_le _).trans ?_
  simp [Module.finrank_fintype_fun_eq_card]

theorem exactCase_of_exact (h : Exact (Finset.univ : Finset (Fin d))) : ExactCase d := by
  classical
  intro δ hδ
  obtain ⟨k, hk⟩ := h δ hδ
  refine ⟨k, ?_⟩
  intro n hn S hS
  obtain ⟨G, hG, hc, hR⟩ := hk (gates S) (gates_bool S) hS
  refine ⟨_, ⟨0, fun J => LinearMap.ker (h1_Phi G J), fun J _ => (h1_rank G J).trans hc, rfl⟩, ?_⟩
  intro a ha
  have ha' : ∀ J : Finset (Fin d), J.Nonempty → ∀ b,
      slice J (a - 0) b ∈ LinearMap.ker (h1_Phi G J) := ha
  have hb : ∀ p ∈ G, ∀ b, ∑ x, p.2 (h1_ext p.1 x) * slice p.1 a b x = 0 := by
    intro p hp b
    have h2 := congrFun (LinearMap.mem_ker.mp (ha' p.1 (hG p hp).1 b)) ⟨p, hp⟩
    simpa [h1_Phi] using h2
  have hker : idl Finset.univ G ≤ LinearMap.ker (h1_psi a) := by
    unfold idl
    rw [Submodule.span_le]
    rintro f ⟨p, hp, g, hg, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact h1_gen (hG p hp).2.2 hg a (hb p hp)
  show ∀ R ∈ S, dot R a = 0
  intro R hRS
  have hML : (fun u => dot R (pureTensor u)) ∈ ML (Finset.univ : Finset (Fin d)) :=
    ⟨fun i _ u v => by simp only [join_pure, dot_add_right],
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hmem := hR _ hML (fun u hu => (gates_one S u).mp hu R hRS)
  have h0 : ∑ j, dot R (pureTensor (h1_e j)) * a j = 0 := LinearMap.mem_ker.mp (hker hmem)
  have h1 : ∀ j, dot R (pureTensor (h1_e j)) * a j = R j * a j := fun j => by rw [h1_dot_e]
  exact (Finset.sum_congr rfl fun j _ => h1 j).symm.trans h0


lemma h2_add {I : Finset (Fin d)} {f : Form n} (hf : f ∈ ML I) {i : Fin d} (hi : i ∈ I)
    (u v : Factors n) : f (joinAt i u v) = f u + f (slot i u v) := by
  obtain ⟨h,_⟩ := hf
  exact h i hi u v

lemma h2_const {I : Finset (Fin d)} {f : Form n} (hf : f ∈ ML I) {i : Fin d} (hi : i ∉ I)
    (u v : Factors n) : f (slot i u v) = f u := by
  obtain ⟨_,h⟩ := hf
  exact h i hi u v

lemma h2_slot_join (i : Fin d) (s z : Factors n) :
    slot i (slot i s z) (joinAt i s z) = joinAt i s z := by
  simp only [slot,joinAt,Function.update_self,Function.update_idem]

lemma h2_join_back (i : Fin d) (s z : Factors n) :
    joinAt i (slot i s z) (joinAt i s z) = s := by
  have h : z i + (s i + z i) = s i := by
    funext j
    exact (show ∀ a b : ZMod 2, b + (a + b) = a by decide) (s i j) (z i j)
  simp only [slot,joinAt,Function.update_self,Function.update_idem,h,Function.update_eq_self]

lemma h2_pair (i : Fin d) (g : Factors n → ℝ) :
    av (fun s => av fun z => g (slot i s z) * g (joinAt i s z)) = av (fun s => P i g s ^ 2) := by
  have h1 (s : Factors n) : av (fun z => g (slot i s z) * g (joinAt i s z)) =
      av (fun z => g (Function.update s i z) * g (Function.update s i (s i + z))) := by
    rw [← update_av i (fun z => g (slot i s z) * g (joinAt i s z))]
    simp only [slot,joinAt,Function.update_self,av_const]
  simp only [h1]
  rw [← update_av i]
  refine congrAv fun s => ?_
  simp only [Function.update_self,Function.update_idem]
  rw [av_swap]
  have h2 (z : Fin (n i) → ZMod 2) :
      av (fun y => g (Function.update s i z) * g (Function.update s i (y + z))) =
        g (Function.update s i z) * P i g s := by
    rw [av_mul,av_shift z (fun y => g (Function.update s i y)),P_coord]
  simp only [h2,mul_av,← P_coord]
  ring

lemma h2_step (i : Fin d) (C : Factors n → ℝ) (hC : Boolean C) (f : Form n) :
    ∃ R : Factors n → ℝ, Boolean R ∧ av C ^ 2 / 2 ≤ av R ∧ ∀ s, R s = 1 →
      ∃ z, C (slot i s z) = 1 ∧ C (joinAt i s z) = 1 ∧ f (slot i s z) = f (joinAt i s z) := by
  classical
  let R : Factors n → ℝ := fun s => if ∃ z, C (slot i s z) = 1 ∧ C (joinAt i s z) = 1 ∧
    f (slot i s z) = f (joinAt i s z) then 1 else 0
  let g (c : ZMod 2) : Factors n → ℝ := fun u => C u * (if f u = c then 1 else 0)
  have hsum (s : Factors n) : P i C s = P i (g 0) s + P i (g 1) s := by
    unfold P
    rw [← av_add]
    refine congrAv fun v => ?_
    rcases zmod2_eq_zero_or_one (f (slot i s v)) with h|h <;> simp [g,h]
  have h1 : av C ^ 2 ≤ av (fun s => 2 * (P i (g 0) s ^ 2 + P i (g 1) s ^ 2)) := by
    rw [← P_av i C]
    refine (mean_sq _).trans (mono fun s => ?_)
    rw [hsum]
    nlinarith [sq_nonneg (P i (g 0) s - P i (g 1) s)]
  rw [av_mul,av_add,← h2_pair,← h2_pair,← av_add] at h1
  refine ⟨R,fun s => ?_,?_,fun s hs => ?_⟩
  · by_cases h : ∃ z, C (slot i s z) = 1 ∧ C (joinAt i s z) = 1 ∧
      f (slot i s z) = f (joinAt i s z)
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  · have h2 : av (fun s => av (fun z => g 0 (slot i s z) * g 0 (joinAt i s z)) +
        av (fun z => g 1 (slot i s z) * g 1 (joinAt i s z))) ≤ av R := by
      refine mono fun s => ?_
      rw [← av_add]
      refine av_le fun z => ?_
      have hR0 : 0 ≤ R s := by
        simp only [R]
        split_ifs <;> norm_num
      rcases hC (slot i s z) with ha|ha
      · simpa [g,ha] using hR0
      rcases hC (joinAt i s z) with hb|hb
      · simpa [g,hb] using hR0
      by_cases hf : f (slot i s z) = f (joinAt i s z)
      · have hR1 : R s = 1 := if_pos ⟨z,ha,hb,hf⟩
        rw [hR1]
        rcases zmod2_eq_zero_or_one (f (joinAt i s z)) with h|h <;> simp [g,ha,hb,hf,h]
      · rcases zmod2_eq_zero_or_one (f (joinAt i s z)) with h|h <;>
          rcases zmod2_eq_zero_or_one (f (slot i s z)) with h'|h' <;>
          first
          | exact absurd (h'.trans h.symm) hf
          | simpa [g,h,h'] using hR0
    linarith
  · by_contra h
    have h0 : R s = 0 := if_neg h
    rw [h0] at hs
    exact zero_ne_one hs

lemma dense_vanish (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ' : ℝ, 0 < δ' ∧ ∀ {n : Fin d → ℕ}
    (C : Factors n → ℝ), Boolean C → δ ≤ av C →
    ∀ (good : ℕ → Factors n → Prop) (k : ℕ), (∀ s, C s = 1 → good k s) →
    (∀ k k' s, k ≤ k' → good k s → good k' s) →
    (∀ k i s v, good k s → good k (slot i s v) → good (2*k) (joinAt i s v)) →
    ∀ W : Finset (Finset (Fin d) × Form n), W.card ≤ m →
      (∀ w ∈ W, w.1.Nonempty ∧ w.2 ∈ ML w.1) →
    ∃ Q : Factors n → ℝ, Boolean Q ∧ δ' ≤ av Q ∧
      ∀ s, Q s = 1 → good (2^m*k) s ∧ ∀ w ∈ W, w.2 s = 0 := by
  classical
  induction m with
  | zero =>
    refine ⟨δ,hδ,?_⟩
    intro n C hC hd good k h0 _ _ W hW _
    have hw : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hW)
    subst hw
    exact ⟨C,hC,hd,fun s hs => ⟨by simpa using h0 s hs,by simp⟩⟩
  | succ m ih =>
    obtain ⟨c,hc,ih⟩ := ih
    refine ⟨min c (c^2/2),lt_min hc (by positivity),?_⟩
    intro n C hC hd good k h0 hm hj W hW hv
    by_cases hw : W.Nonempty
    · obtain ⟨w,hwW⟩ := hw
      obtain ⟨Q,hQ,hq,hg⟩ := ih C hC hd good k h0 hm hj (W.erase w)
        (by rw [Finset.card_erase_of_mem hwW]; omega)
        (fun v hv' => hv v (Finset.mem_of_mem_erase hv'))
      obtain ⟨i,hi⟩ := (hv w hwW).1
      obtain ⟨R,hR,hr,hs⟩ := h2_step i Q hQ w.2
      refine ⟨R,hR,(min_le_right _ _).trans (le_trans (by gcongr) hr),fun s hs' => ?_⟩
      obtain ⟨z,h1,h2,h3⟩ := hs s hs'
      have g1 := hg _ h1
      have g2 := hg _ h2
      refine ⟨?_,fun v hvW => ?_⟩
      · have hh := hj _ i _ (joinAt i s z) g1.1 (by rw [h2_slot_join]; exact g2.1)
        rw [h2_join_back] at hh
        rw [pow_succ',mul_assoc]
        exact hh
      · by_cases hvw : v = w
        · subst hvw
          have hh := h2_add (hv v hvW).2 hi s z
          rw [← h3] at hh
          simpa using hh
        · have e1 := g1.2 v (Finset.mem_erase.mpr ⟨hvw,hvW⟩)
          have e2 := g2.2 v (Finset.mem_erase.mpr ⟨hvw,hvW⟩)
          by_cases hiv : i ∈ v.1
          · have hh := h2_add (hv v hvW).2 hiv s z
            rw [e1,e2,add_zero] at hh
            exact hh.symm
          · rw [← h2_const (hv v hvW).2 hiv s z]
            exact e1
    · have hw' : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hw
      subst hw'
      obtain ⟨Q,hQ,hq,hg⟩ := ih C hC hd good k h0 hm hj ∅ (by simp) (by simp)
      exact ⟨Q,hQ,(min_le_left _ _).trans hq,fun s hs =>
        ⟨hm _ _ s (Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))
          (hg s hs).1,by simp⟩⟩

lemma h2_sums_add {A : Set (Form n)} {k l : ℕ} {f g : Form n} (hf : f ∈ Sums A k)
    (hg : g ∈ Sums A l) : f + g ∈ Sums A (k + l) := by
  obtain ⟨r,hr,hr',rfl⟩ := hf
  obtain ⟨t,ht,ht',rfl⟩ := hg
  refine ⟨r ++ t,?_,?_,List.sum_append⟩
  · rw [List.length_append]
    exact Nat.add_le_add hr ht
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hr' x h
    · exact ht' x h

lemma h2_form_dbl (f : Form n) : f + f = 0 := by
  funext s
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) (f s)

lemma h2_sums_zero (A : Set (Form n)) (k : ℕ) : (0 : Form n) ∈ Sums A k :=
  ⟨[],Nat.zero_le _,by simp,rfl⟩

open Classical in
lemma popular {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ∃ m : ℕ, ∀ {n : Fin d → ℕ}
    (A B : Set (Form n)) (k : ℕ) (q : Factors n → ℝ), Boolean q →
    ∀ T : Factors n → Finset (Form n), (∀ s, (T s).card ≤ K) →
    ∃ Z : Finset (Form n), Z.card ≤ m ∧ (∀ z ∈ Z, z ∈ B) ∧ ∀ x ∈ B,
      ε ≤ av (fun s => q s * (if ∃ t ∈ T s, x + t ∈ Sums A k then 1 else 0)) →
      ∃ z ∈ Z, x + z ∈ Sums A (2*k) := by
  refine ⟨⌈(K:ℝ)/ε⌉₊,?_⟩
  intro n A B k q hq T hT
  let X : Finset (Form n) := Finset.univ.filter fun x => x ∈ B ∧
    ε ≤ av (fun s => q s * (if ∃ t ∈ T s, x + t ∈ Sums A k then 1 else 0))
  let sep : Finset (Form n) → Prop := fun Z =>
    ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → x + y ∉ Sums A (2*k)
  obtain ⟨Z,hZ,hmax⟩ := Finset.exists_max_image (X.powerset.filter sep) Finset.card
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,by simp [sep]⟩⟩
  obtain ⟨hZX,hsep⟩ := Finset.mem_filter.mp hZ
  replace hZX := Finset.mem_powerset.mp hZX
  have hmem (x : Form n) (hx : x ∈ Z) := (Finset.mem_filter.mp (hZX hx)).2
  refine ⟨Z,?_,fun z hz => (hmem z hz).1,?_⟩
  · have h1 (s : Factors n) :
        ∑ x ∈ Z, q s * (if ∃ t ∈ T s, x + t ∈ Sums A k then (1:ℝ) else 0) ≤ K := by
      have h2 : (Z.filter fun x => ∃ t ∈ T s, x + t ∈ Sums A k).card ≤ (T s).card := by
        refine Finset.card_le_card_of_forall_subsingleton (fun x t => x + t ∈ Sums A k)
          (fun x hx => (Finset.mem_filter.mp hx).2) ?_
        intro t _ x hx y hy
        by_contra hne
        have hxZ := (Finset.mem_filter.mp hx.1).1
        have hyZ := (Finset.mem_filter.mp hy.1).1
        apply hsep x hxZ y hyZ hne
        have hh := h2_sums_add hx.2 hy.2
        have he : x + t + (y + t) = x + y := by
          rw [add_add_add_comm,h2_form_dbl t,add_zero]
        rw [he,← two_mul] at hh
        exact hh
      calc
        _ ≤ ∑ x ∈ Z, (if ∃ t ∈ T s, x + t ∈ Sums A k then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_of_le_one_left (by split_ifs <;> norm_num) (hq.le s)
        _ = ((Z.filter fun x => ∃ t ∈ T s, x + t ∈ Sums A k).card : ℝ) := by
          rw [Finset.sum_boole]
        _ ≤ K := by exact_mod_cast h2.trans (hT s)
    have h3 : (Z.card : ℝ) * ε ≤ K := by
      calc
        (Z.card : ℝ) * ε = ∑ x ∈ Z, ε := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ∑ x ∈ Z, av (fun s => q s * (if ∃ t ∈ T s, x + t ∈ Sums A k then 1 else 0)) :=
          Finset.sum_le_sum fun x hx => (hmem x hx).2
        _ = av (fun s => ∑ x ∈ Z, q s * (if ∃ t ∈ T s, x + t ∈ Sums A k then 1 else 0)) :=
          (av_sum _ _).symm
        _ ≤ K := av_le h1
    have h4 : (Z.card : ℝ) ≤ (⌈(K:ℝ)/ε⌉₊ : ℝ) :=
      ((le_div_iff₀ hε).mpr h3).trans (Nat.le_ceil _)
    exact_mod_cast h4
  · intro x hx hx'
    by_contra hno
    push Not at hno
    have hxZ : x ∉ Z := fun h => hno x h (by rw [h2_form_dbl]; exact h2_sums_zero _ _)
    have hins : insert x Z ∈ X.powerset.filter sep := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hx'⟩) hZX),?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl|hu' <;> rcases Finset.mem_insert.mp hv with rfl|hv'
      · exact absurd rfl huv
      · exact hno v hv'
      · rw [add_comm]; exact hno u hu'
      · exact hsep u hu' v hv' huv
    have hh := hmax _ hins
    rw [Finset.card_insert_of_notMem hxZ] at hh
    omega

lemma h2_span {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {S : Set V} {c : V}
    (hc : c ∈ Submodule.span (ZMod 2) S) : ∃ t : Finset V, (∀ x ∈ t, x ∈ S) ∧ ∑ x ∈ t, x = c := by
  classical
  obtain ⟨f,t,ht,_,rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hc
  refine ⟨t.filter fun x => f x ≠ 0,fun x hx => ht (Finset.mem_filter.mp hx).1,?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases zmod2_eq_zero_or_one (f x) with h|h <;> simp [h]

open Classical in
/-- Rewrite `∑ a_l b_l`, whose values mostly lie in `X`, with right factors that are sums of elements of `X`. -/
lemma trim {n : Fin d → ℕ} {k : ℕ} {Q : Finset (Fin d)} {F : Factors n → ℝ} (hF : Boolean F) {ε : ℝ}
    (a b : Fin k → Form n) (ha : ∀ l, a l ∈ ML Q) (X : Set (Form n))
    (N : Submodule (ZMod 2) (Form n)) (hN : ∀ f ∈ ML Q, leak F f ≤ ε → f ∈ N)
    (hX : av (fun s => F s * (if (∑ l, a l s • b l) ∈ X then 0 else 1)) ≤ ε) :
    ∃ y e : Fin k → Form n, (∀ l, e l ∈ N) ∧
      (∀ l, y l ∈ Sums (X ∩ Set.range (fun c : Fin k → ZMod 2 => ∑ l, c l • b l)) (2^k)) ∧
      ∑ l, a l * b l = ∑ l, a l * y l + ∑ l, e l * b l := by
  let β : (Fin k → ZMod 2) →ₗ[ZMod 2] Form n := ∑ l, (LinearMap.proj l).smulRight (b l)
  have hβ (c : Fin k → ZMod 2) : β c = ∑ l, c l • b l := by simp [β]
  let S : Set (Fin k → ZMod 2) := {c | β c ∈ X}
  obtain ⟨g,hg⟩ := (Submodule.span (ZMod 2) S).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let p : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := (Submodule.span (ZMod 2) S).subtype.comp g
  have hp (c : Fin k → ZMod 2) : p c ∈ Submodule.span (ZMod 2) S := (g c).2
  have hp' (c : Fin k → ZMod 2) (hc : c ∈ S) : p c = c := by
    have hh := LinearMap.congr_fun hg ⟨c,Submodule.subset_span hc⟩
    exact congrArg Subtype.val hh
  let r : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := LinearMap.id - p
  let v (l : Fin k) : Fin k → ZMod 2 := fun j => if l = j then 1 else 0
  have hv (l : Fin k) : β (v l) = b l := by simp [hβ,v]
  let e (m : Fin k) : Form n := ∑ l, r (v l) m • a l
  have he (m : Fin k) (s : Factors n) : e m s = r (fun l => a l s) m := by
    rw [LinearMap.pi_apply_eq_sum_univ r (fun l => a l s)]
    simp only [e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨fun l => β (p (v l)),e,fun m => ?_,fun l => ?_,?_⟩
  · refine hN _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ha l)) ?_
    refine le_trans (mono fun s => ?_) hX
    refine mul_le_mul_of_nonneg_left ?_ (hF.nn s)
    by_cases h : (∑ l, a l s • b l) ∈ X
    · have h1 : (fun l => a l s) ∈ S := by
        change β _ ∈ X
        rw [hβ]
        exact h
      have h2 : e m s = 0 := by
        rw [he]
        simp only [r,LinearMap.sub_apply,LinearMap.id_apply,hp' _ h1,sub_self,Pi.zero_apply]
      rw [if_pos h,if_pos h2]
    · rw [if_neg h]
      split_ifs <;> norm_num
  · obtain ⟨t,ht,hs⟩ := h2_span (hp (v l))
    refine ⟨t.toList.map β,?_,?_,?_⟩
    · rw [List.length_map,Finset.length_toList]
      refine (Finset.card_le_univ t).trans (le_of_eq ?_)
      simp [ZMod.card]
    · intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      exact ⟨ht c (Finset.mem_toList.mp hc),c,(hβ c).symm⟩
    · rw [Finset.sum_map_toList,← map_sum,hs]
  · have h1 (l : Fin k) : b l = β (p (v l)) + ∑ m, r (v l) m • b m := by
      rw [← hβ,← map_add]
      simp only [r,LinearMap.sub_apply,LinearMap.id_apply,add_sub_cancel,hv]
    have h2 : ∑ m, e m * b m = ∑ l, a l * ∑ m, r (v l) m • b m := by
      simp only [e,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [smul_mul_assoc,mul_smul_comm]
    rw [h2,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_add,← h1]


lemma h3_mem_ML {J : Finset (Fin d)} {f : Form n} : f ∈ ML J ↔
    ((∀ i ∈ J, ∀ u v, f (joinAt i u v) = f u + f (slot i u v)) ∧
      ∀ i ∉ J, ∀ u v, f (slot i u v) = f u) := Iff.rfl

lemma h3_splice_slot_out {Q : Finset (Fin d)} {i : Fin d} (hi : i ∉ Q) (s u v : Factors n) :
    splice Q s (slot i u v) = slot i (splice Q s u) v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [splice, slot, hi]
  · by_cases hq : j ∈ Q <;> simp [splice, slot, hj, hq]

lemma h3_splice_join_out {Q : Finset (Fin d)} {i : Fin d} (hi : i ∉ Q) (s u v : Factors n) :
    splice Q s (joinAt i u v) = joinAt i (splice Q s u) v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [splice, joinAt, hi]
  · by_cases hq : j ∈ Q <;> simp [splice, joinAt, hj, hq]

lemma h3_splice_slot_in {Q : Finset (Fin d)} {i : Fin d} (hi : i ∈ Q) (s u v : Factors n) :
    splice Q s (slot i u v) = splice Q s u := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [splice, slot, hi]
  · by_cases hq : j ∈ Q <;> simp [splice, slot, hj, hq]

lemma h3_splice_join_in {Q : Finset (Fin d)} {i : Fin d} (hi : i ∈ Q) (s u v : Factors n) :
    splice Q s (joinAt i u v) = splice Q s u := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [splice, joinAt, hi]
  · by_cases hq : j ∈ Q <;> simp [splice, joinAt, hj, hq]

lemma h3_ML_slot {J : Finset (Fin d)} {f : Form n} (hf : f ∈ ML J) {i : Fin d} (hi : i ∉ J)
    (u v : Factors n) : f (slot i u v) = f u := (h3_mem_ML.mp hf).2 i hi u v

lemma h3_ML_join_off {J : Finset (Fin d)} {f : Form n} (hf : f ∈ ML J) {i : Fin d} (hi : i ∉ J)
    (u v : Factors n) : f (joinAt i u v) = f u := by
  have : joinAt i u v = slot i u (joinAt i u v) := by
    simp [joinAt, slot]
  rw [this, h3_ML_slot hf hi]

lemma h3_ML_eq {J : Finset (Fin d)} {f : Form n} (hf : f ∈ ML J) {u v : Factors n}
    (h : ∀ j ∈ J, u j = v j) : f u = f v := by
  classical
  have key : ∀ T : Finset (Fin d), Disjoint T J →
      f (fun x => if x ∈ T then v x else u x) = f u := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert j T hj ih =>
      intro hd
      have hjJ : j ∉ J := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
      have he : (fun x => if x ∈ insert j T then v x else u x) =
          slot j (fun x => if x ∈ T then v x else u x) v := by
        funext x
        by_cases hx : x = j
        · subst hx; simp [slot]
        · simp [slot, hx]
      rw [he, h3_ML_slot hf hjJ, ih (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd)]
  have hv : (fun x => if x ∈ Jᶜ then v x else u x) = v := by
    funext x
    by_cases hx : x ∈ J
    · simp [hx, h x hx]
    · simp [hx]
  rw [← key Jᶜ disjoint_compl_left, hv]

lemma h3_ML_splice {J : Finset (Fin d)} {f : Form n} (hf : f ∈ ML J) (u v : Factors n) :
    f (splice J u v) = f u :=
  h3_ML_eq hf (fun j hj => by simp [splice, hj])

lemma h3_fix_mem {J Q : Finset (Fin d)} {f : Form n} (hf : f ∈ ML J) (s : Factors n) :
    fix Q s f ∈ ML (J \ Q) := by
  refine ⟨fun i hi u v => ?_, fun i hi u v => ?_⟩
  · rw [Finset.mem_sdiff] at hi
    simp only [fix, h3_splice_join_out hi.2, h3_splice_slot_out hi.2]
    exact (h3_mem_ML.mp hf).1 i hi.1 _ _
  · by_cases hq : i ∈ Q
    · simp only [fix, h3_splice_slot_in hq]
    · have : i ∉ J := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hq⟩)
      simp only [fix, h3_splice_slot_out hq]
      exact h3_ML_slot hf this _ _

lemma h3_fix_add (Q : Finset (Fin d)) (s : Factors n) (f g : Form n) :
    fix Q s (f + g) = fix Q s f + fix Q s g := rfl

lemma h3_fix_mul (Q : Finset (Fin d)) (s : Factors n) (f g : Form n) :
    fix Q s (f * g) = fix Q s f * fix Q s g := rfl

lemma h3_fix_smul (Q : Finset (Fin d)) (s : Factors n) (c : ZMod 2) (f : Form n) :
    fix Q s (c • f) = c • fix Q s f := rfl

lemma h3_fix_zero (Q : Finset (Fin d)) (s : Factors n) : fix Q s (0 : Form n) = 0 := rfl

lemma h3_fix_sum {ι : Type} (t : Finset ι) (Q : Finset (Fin d)) (s : Factors n) (f : ι → Form n) :
    fix Q s (∑ x ∈ t, f x) = ∑ x ∈ t, fix Q s (f x) := by
  funext u
  simp [fix, Finset.sum_apply]

lemma h3_fix_const {J Q : Finset (Fin d)} {f : Form n} (hf : f ∈ ML J) (hJ : J ⊆ Q) (s : Factors n) :
    fix Q s f = fun _ => f s := by
  funext u
  exact h3_ML_eq hf (fun j hj => by simp [splice, hJ hj])

lemma h3_fix_disj {J Q : Finset (Fin d)} {f : Form n} (hf : f ∈ ML J) (hJ : Disjoint J Q)
    (s : Factors n) : fix Q s f = f := by
  funext u
  exact h3_ML_eq hf (fun j hj => by simp [splice, Finset.disjoint_left.mp hJ hj])

lemma h3_ML_mul {J K : Finset (Fin d)} {f g : Form n} (hf : f ∈ ML J) (hg : g ∈ ML K)
    (hJK : Disjoint J K) : f * g ∈ ML (J ∪ K) := by
  refine ⟨fun i hi u v => ?_, fun i hi u v => ?_⟩
  · rcases Finset.mem_union.mp hi with h | h
    · have hk : i ∉ K := Finset.disjoint_left.mp hJK h
      simp only [Pi.mul_apply, (h3_mem_ML.mp hf).1 i h, h3_ML_join_off hg hk, h3_ML_slot hg hk]
      ring
    · have hk : i ∉ J := Finset.disjoint_right.mp hJK h
      simp only [Pi.mul_apply, (h3_mem_ML.mp hg).1 i h, h3_ML_join_off hf hk, h3_ML_slot hf hk]
      ring
  · simp only [Finset.mem_union, not_or] at hi
    simp only [Pi.mul_apply, h3_ML_slot hf hi.1, h3_ML_slot hg hi.2]

lemma h3_const_mem (c : ZMod 2) : (fun _ => c : Form n) ∈ ML (∅ : Finset (Fin d)) :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ _ => rfl⟩

lemma h3_idl_iff {I : Finset (Fin d)} {G : Finset (Finset (Fin d) × Form n)} {q : Form n} :
    q ∈ idl I G ↔ ∃ h : Finset (Fin d) × Form n → Form n,
      (∀ p ∈ G, h p ∈ ML (I \ p.1)) ∧ q = ∑ p ∈ G, p.2 * h p := by
  classical
  constructor
  · intro hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, h0, hh0, rfl⟩ := hx
      refine ⟨fun p' => if p' = p then h0 else 0, fun p' _ => ?_, ?_⟩
      · by_cases e : p' = p
        · subst e; simpa using hh0
        · simp only [e, if_false]; exact Submodule.zero_mem _
      · simp [Finset.sum_ite_eq', hp]
    | zero => exact ⟨fun _ => 0, fun _ _ => Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, hh1, rfl⟩ := hx
      obtain ⟨h2, hh2, rfl⟩ := hy
      refine ⟨fun p => h1 p + h2 p, fun p hp => Submodule.add_mem _ (hh1 p hp) (hh2 p hp), ?_⟩
      simp only [mul_add, Finset.sum_add_distrib]
    | smul c x _ hx =>
      obtain ⟨h1, hh1, rfl⟩ := hx
      refine ⟨fun p => c • h1 p, fun p hp => Submodule.smul_mem _ c (hh1 p hp), ?_⟩
      simp only [Finset.smul_sum, mul_smul_comm]
  · rintro ⟨h, hh, rfl⟩
    exact Submodule.sum_mem _ fun p hp => Submodule.subset_span ⟨p, hp, h p, hh p hp, rfl⟩

lemma h3_idl_mono {I : Finset (Fin d)} {G G' : Finset (Finset (Fin d) × Form n)} (hG : G ⊆ G') :
    idl I G ≤ idl I G' :=
  Submodule.span_mono fun _ ⟨p, hp, h, hh, e⟩ => ⟨p, hG hp, h, hh, e⟩

lemma h3_idl_gen {I : Finset (Fin d)} {G : Finset (Finset (Fin d) × Form n)} {p : Finset (Fin d) × Form n}
    (hp : p ∈ G) {h : Form n} (hh : h ∈ ML (I \ p.1)) : p.2 * h ∈ idl I G :=
  Submodule.subset_span ⟨p, hp, h, hh, rfl⟩

lemma h3_sums_zero (A : Set (Form n)) (k : ℕ) : (0 : Form n) ∈ Sums A k :=
  ⟨[], by simp, by simp, rfl⟩

lemma h3_sums_mono {A B : Set (Form n)} {k l : ℕ} (hAB : A ⊆ B) (hkl : k ≤ l) {f : Form n}
    (hf : f ∈ Sums A k) : f ∈ Sums B l := by
  obtain ⟨L, hL, hA, rfl⟩ := hf
  exact ⟨L, hL.trans hkl, fun x hx => hAB (hA x hx), rfl⟩

lemma h3_sums_add {A : Set (Form n)} {k l : ℕ} {f g : Form n} (hf : f ∈ Sums A k)
    (hg : g ∈ Sums A l) : f + g ∈ Sums A (k + l) := by
  obtain ⟨L, hL, hA, rfl⟩ := hf
  obtain ⟨L', hL', hA', rfl⟩ := hg
  refine ⟨L ++ L', by simp; omega, fun x hx => ?_, by simp⟩
  rcases List.mem_append.mp hx with h | h
  · exact hA x h
  · exact hA' x h

lemma h3_sums_single {A : Set (Form n)} {f : Form n} (hf : f ∈ A) : f ∈ Sums A 1 :=
  ⟨[f], by simp, by simpa using hf, by simp⟩

lemma h3_sums_sum {ι : Type} {A : Set (Form n)} {k : ℕ} (t : Finset ι) (f : ι → Form n)
    (hf : ∀ x ∈ t, f x ∈ Sums A k) : ∑ x ∈ t, f x ∈ Sums A (t.card * k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h3_sums_zero A 0
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, add_mul, one_mul, add_comm (t.card * k)]
    exact h3_sums_add (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

lemma h3_sums_empty {I : Finset (Fin d)} {k : ℕ} {r : Form n} (hr : r ∈ Sums (Atom I ∅) k) :
    r = 0 := by
  obtain ⟨L, _, hA, rfl⟩ := hr
  cases L with
  | nil => rfl
  | cons x L =>
    exfalso
    obtain ⟨J, hJ, _⟩ := hA x (by simp)
    simp at hJ

lemma h3_C_av {F : Factors n → ℝ} (hF : Boolean F) {δ : ℝ} (hδ : 0 < δ) (hav : δ ≤ av F)
    (Q : Finset (Fin d)) :
    δ/2 ≤ av (fun s => if δ/2 ≤ av (fun u => F (splice Q s u)) then (1:ℝ) else 0) := by
  have h1 : av F ≤ av (fun s => (if δ/2 ≤ av (fun u => F (splice Q s u)) then (1:ℝ) else 0) + δ/2) := by
    rw [← av_splice Q F]
    refine mono fun s => ?_
    split_ifs with h
    · have : av (fun u => F (splice Q s u)) ≤ 1 := av_le fun u => hF.le _
      linarith
    · linarith
  rw [av_add, av_const] at h1
  linarith

lemma h3_sums_split {I : Finset (Fin d)} {S : Finset (Finset (Fin d))} (Q : Finset (Fin d)) {k : ℕ}
    {r : Form n} (hr : r ∈ Sums (Atom I S) k) : ∃ a b : Fin k → Form n, (∀ l, a l ∈ ML Q) ∧
      (∀ l, b l ∈ ML (I \ Q)) ∧ ∃ r' ∈ Sums (Atom I (S.erase Q)) k, r = ∑ l, a l * b l + r' := by
  classical
  obtain ⟨L, hL, hA, rfl⟩ := hr
  induction L generalizing k with
  | nil => exact ⟨0, 0, fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _, 0,
      h3_sums_zero _ _, by simp⟩
  | cons x L ih =>
    obtain ⟨k, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by simp at hL; omega⟩
    obtain ⟨a, b, ha, hb, r', hr', he⟩ := ih (k := k) (by simp at hL; omega)
      (fun y hy => hA y (List.mem_cons_of_mem _ hy))
    obtain ⟨J, hJ, hJI, a0, ha0, b0, hb0, rfl⟩ := hA x (by simp)
    by_cases hJQ : J = Q
    · subst hJQ
      refine ⟨Fin.cons a0 a, Fin.cons b0 b, fun l => ?_, fun l => ?_, r',
        h3_sums_mono le_rfl (Nat.le_succ _) hr', ?_⟩
      · refine Fin.cases ?_ (fun l => ?_) l <;> simp [ha0, ha]
      · refine Fin.cases ?_ (fun l => ?_) l <;> simp [hb0, hb]
      · simp only [List.sum_cons, he, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
    · refine ⟨Fin.cons 0 a, Fin.cons 0 b, fun l => ?_, fun l => ?_, a0 * b0 + r', ?_, ?_⟩
      · refine Fin.cases ?_ (fun l => ?_) l <;> simp [ha]
      · refine Fin.cases ?_ (fun l => ?_) l <;> simp [hb]
      · have := h3_sums_add (h3_sums_single (A := Atom I (S.erase Q))
          ⟨J, Finset.mem_erase.mpr ⟨hJQ, hJ⟩, hJI, a0, ha0, b0, hb0, rfl⟩) hr'
        rwa [add_comm 1 k] at this
      · simp only [List.sum_cons, he, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

lemma h3_sums_map {A B : Set (Form n)} {k : ℕ} (φ : Form n →+ Form n) (hφ : ∀ x ∈ A, φ x ∈ B)
    {f : Form n} (hf : f ∈ Sums A k) : φ f ∈ Sums B k := by
  obtain ⟨L, hL, hA, rfl⟩ := hf
  refine ⟨L.map φ, by simpa using hL, fun x hx => ?_, (map_list_sum φ L).symm⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hφ y (hA y hy)

lemma h3_fix_atom {I Q J : Finset (Fin d)} {D : Finset (Finset (Fin d))}
    (hD : ∀ J, J ⊆ I \ Q → J.Nonempty → J ≠ I \ Q → J ∈ D) (hJI : J ⊆ I) (hJQ : ¬ J ⊆ Q)
    (hJc : ¬ I \ Q ⊆ J) (s : Factors n) {a b : Form n} (ha : a ∈ ML J) (hb : b ∈ ML (I \ J)) :
    fix Q s (a * b) ∈ Atom (I \ Q) D := by
  have hsub : J \ Q ⊆ I \ Q := Finset.sdiff_subset_sdiff hJI (Finset.Subset.refl Q)
  refine ⟨J \ Q, hD _ hsub ?_ ?_, hsub, fix Q s a, h3_fix_mem ha s, fix Q s b, ?_, rfl⟩
  · obtain ⟨x, hxJ, hxQ⟩ := Finset.not_subset.mp hJQ
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxQ⟩⟩
  · intro h
    exact hJc (h ▸ Finset.sdiff_subset)
  · have : (I \ Q) \ (J \ Q) = (I \ J) \ Q := by
      ext x
      by_cases hI : x ∈ I <;> by_cases hJ : x ∈ J <;> by_cases hQ : x ∈ Q <;> simp [hI, hJ, hQ]
    rw [this]; exact h3_fix_mem hb s

lemma h3_fix_sums {I Q : Finset (Fin d)} {S D : Finset (Finset (Fin d))} {i : Fin d} (hi : i ∈ I)
    (hiQ : i ∉ Q) (hD : ∀ J, J ⊆ I \ Q → J.Nonempty → J ≠ I \ Q → J ∈ D)
    (hS : ∀ J ∈ S, J.Nonempty ∧ J ⊆ I.erase i)
    (hmin : ∀ J ∈ S, J ⊆ Q → J = Q) (s : Factors n) {k : ℕ} {r : Form n}
    (hr : r ∈ Sums (Atom I (S.erase Q)) k) : fix Q s r ∈ Sums (Atom (I \ Q) D) k := by
  refine h3_sums_map (AddMonoidHom.mk' (fix Q s) (h3_fix_add Q s)) ?_ hr
  rintro x ⟨J, hJ, hJI, a, ha, b, hb, rfl⟩
  obtain ⟨hJQ, hJS⟩ := Finset.mem_erase.mp hJ
  have hiJ : i ∉ J := fun h => by simpa using (hS J hJS).2 h
  exact h3_fix_atom hD hJI (fun h => hJQ (hmin J hJS h))
    (fun h => hiJ (h (Finset.mem_sdiff.mpr ⟨hi, hiQ⟩))) s ha hb

lemma h3_atom_mul {I Q : Finset (Fin d)} {S D : Finset (Finset (Fin d))} {i : Fin d}
    (hQS : Q ∈ S) (hQ : Q ⊆ I.erase i)
    (hup : ∀ J ∈ S, ∀ K, J ⊆ K → K ⊆ I.erase i → K ∈ S)
    (hD : ∀ J ∈ D, J ⊆ I \ Q ∧ J.Nonempty ∧ J ≠ I \ Q)
    {a w : Form n} (ha : a ∈ ML Q) (hw : w ∈ Atom (I \ Q) D) : a * w ∈ Atom I (S.erase Q) := by
  obtain ⟨J, hJ, _, c, hc, e, he, rfl⟩ := hw
  obtain ⟨hJQc, hJne, hJQ⟩ := hD J hJ
  have hQI : Q ⊆ I := hQ.trans (Finset.erase_subset _ _)
  have h1 : ∀ x, x ∈ J → x ∈ I ∧ x ∉ Q := fun x h => Finset.mem_sdiff.mp (hJQc h)
  have h2 : ∀ x, x ∈ Q → x ∈ I ∧ x ≠ i := fun x h => by
    have := hQ h; simp at this; exact ⟨this.2, this.1⟩
  by_cases hiJ : i ∈ J
  · obtain ⟨x0, hx0, hx0J⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hJQc hJQ)
    have hx0' := Finset.mem_sdiff.mp hx0
    refine ⟨Q ∪ ((I \ Q) \ J), Finset.mem_erase.mpr ⟨?_, hup Q hQS _ Finset.subset_union_left ?_⟩,
      ?_, a * e, h3_ML_mul ha he ?_, c, ?_, by ring⟩
    · intro h
      have : x0 ∈ Q ∪ ((I \ Q) \ J) := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx0, hx0J⟩)
      rw [h] at this
      exact hx0'.2 this
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with hx | hx
      · exact hQ hx
      · exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hiJ), hx.1.1⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with hx | hx
      · exact hQI hx
      · exact hx.1.1
    · exact Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).2 hx
    · have : I \ (Q ∪ ((I \ Q) \ J)) = J := by
        ext x
        by_cases hJ : x ∈ J
        · have := h1 x hJ; simp [hJ, this.1, this.2]
        · by_cases hI : x ∈ I <;> by_cases hQ : x ∈ Q <;> simp [hI, hQ, hJ]
      rw [this]; exact hc
  · obtain ⟨x0, hx0⟩ := hJne
    refine ⟨Q ∪ J, Finset.mem_erase.mpr ⟨?_, hup Q hQS _ Finset.subset_union_left ?_⟩,
      Finset.union_subset hQI fun x hx => (h1 x hx).1, a * c, h3_ML_mul ha hc ?_, e, ?_, by ring⟩
    · intro h
      have : x0 ∈ Q ∪ J := Finset.mem_union_right _ hx0
      rw [h] at this
      exact (h1 x0 hx0).2 this
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hQ hx
      · exact Finset.mem_erase.mpr ⟨fun h => hiJ (h ▸ hx), (h1 x hx).1⟩
    · exact Finset.disjoint_left.mpr fun x hx hx' => (h1 x hx').2 hx
    · have : I \ (Q ∪ J) = (I \ Q) \ J := by
        ext x
        by_cases hI : x ∈ I <;> by_cases hJ : x ∈ J <;> by_cases hQ : x ∈ Q <;> simp [hI, hJ, hQ]
      rw [this]; exact he

lemma h3_idl_mul_right {I Q : Finset (Fin d)} {G2 : Finset (Finset (Fin d) × Form n)}
    (hG2 : Valid Q G2) (hQI : Q ⊆ I) {e b : Form n} (he : e ∈ idl Q G2) (hb : b ∈ ML (I \ Q)) :
    e * b ∈ idl I G2 := by
  obtain ⟨h, hh, rfl⟩ := h3_idl_iff.mp he
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [mul_assoc]
  refine h3_idl_gen hp ?_
  have hp1 := (hG2 p hp).2.1
  have : I \ p.1 = (Q \ p.1) ∪ (I \ Q) := by
    ext x
    have h1 : x ∈ p.1 → x ∈ Q := fun h => hp1 h
    have h2 : x ∈ Q → x ∈ I := fun h => hQI h
    by_cases hp : x ∈ p.1
    · simp [hp, h1 hp]
    · by_cases hQ : x ∈ Q
      · simp [hp, hQ, h2 hQ]
      · simp [hp, hQ]
  rw [this]
  exact h3_ML_mul (hh p hp) hb (Finset.disjoint_left.mpr fun x hx hx' =>
    (Finset.mem_sdiff.mp hx').2 (Finset.mem_sdiff.mp hx).1)

open Classical in
lemma h3_count {k : ℕ} {Qd : Factors n → ℝ} (hQd : Boolean Qd) {ε : ℝ} (hε : 0 ≤ ε)
    (a : Fin k → Form n) (β : (Fin k → ZMod 2) → Form n) (X : Set (Form n))
    (Pr : Form n → Factors n → Prop)
    (hP : ∀ s, Qd s = 1 → Pr (β (fun l => a l s)) s)
    (hX : ∀ c, β c ∉ X → av (fun s => Qd s * if Pr (β c) s then 1 else 0) ≤ ε / 2^k) :
    av (fun s => Qd s * if β (fun l => a l s) ∈ X then 0 else 1) ≤ ε := by
  have hpt : ∀ s, (Qd s * if β (fun l => a l s) ∈ X then 0 else 1) ≤
      ∑ c : Fin k → ZMod 2, (if β c ∈ X then 0 else Qd s * if Pr (β c) s then 1 else 0) := by
    intro s
    have hnn : ∀ c, 0 ≤ (if β c ∈ X then (0:ℝ) else Qd s * if Pr (β c) s then 1 else 0) := by
      intro c; split_ifs <;> simp [hQd.nn s]
    refine le_trans ?_ (Finset.single_le_sum (fun c _ => hnn c) (Finset.mem_univ (fun l => a l s)))
    rcases hQd s with h | h
    · simp [h]
    · by_cases hx : β (fun l => a l s) ∈ X
      · simp [hx]
      · simp [hx, h, hP s h]
  calc _ ≤ av (fun s => ∑ c : Fin k → ZMod 2,
          (if β c ∈ X then 0 else Qd s * if Pr (β c) s then 1 else 0)) := mono hpt
    _ = ∑ c : Fin k → ZMod 2, av (fun s =>
          if β c ∈ X then 0 else Qd s * if Pr (β c) s then 1 else 0) := av_sum _ _
    _ ≤ ∑ c : Fin k → ZMod 2, ε / 2^k := Finset.sum_le_sum fun c _ => by
        by_cases hx : β c ∈ X
        · simp only [hx, if_true]
          have : av (fun _ : Factors n => (0:ℝ)) = 0 := by simp [av]
          rw [this]; positivity
        · simpa [hx] using hX c hx
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
open Classical in
lemma h3_count2 {k : ℕ} {Qd : Factors n → ℝ} (hQd : Boolean Qd) {ε : ℝ} (hε : 0 ≤ ε)
    (a : Fin k → Form n) (β : (Fin k → ZMod 2) → Form n) (X : Set (Form n))
    (Pr : Form n → Factors n → Prop) [∀ x s, Decidable (Pr x s)]
    (hP : ∀ s, Qd s = 1 → Pr (β (fun l => a l s)) s)
    (hX : ∀ c, β c ∉ X → av (fun s => Qd s * if Pr (β c) s then 1 else 0) ≤ ε / 2^k) :
    av (fun s => Qd s * if β (fun l => a l s) ∈ X then 0 else 1) ≤ ε := by
  have hpt : ∀ s, (Qd s * if β (fun l => a l s) ∈ X then 0 else 1) ≤
      ∑ c : Fin k → ZMod 2, (if β c ∈ X then 0 else Qd s * if Pr (β c) s then 1 else 0) := by
    intro s
    have hnn : ∀ c, 0 ≤ (if β c ∈ X then (0:ℝ) else Qd s * if Pr (β c) s then 1 else 0) := by
      intro c; split_ifs <;> simp [hQd.nn s]
    refine le_trans ?_ (Finset.single_le_sum (fun c _ => hnn c) (Finset.mem_univ (fun l => a l s)))
    rcases hQd s with h | h
    · simp [h]
    · by_cases hx : β (fun l => a l s) ∈ X
      · simp [hx]
      · simp [hx, h, hP s h]
  calc _ ≤ av (fun s => ∑ c : Fin k → ZMod 2,
          (if β c ∈ X then 0 else Qd s * if Pr (β c) s then 1 else 0)) := mono hpt
    _ = ∑ c : Fin k → ZMod 2, av (fun s =>
          if β c ∈ X then 0 else Qd s * if Pr (β c) s then 1 else 0) := av_sum _ _
    _ ≤ ∑ c : Fin k → ZMod 2, ε / 2^k := Finset.sum_le_sum fun c _ => by
        by_cases hx : β c ∈ X
        · simp only [hx, if_true]
          have : av (fun _ : Factors n => (0:ℝ)) = 0 := by simp [av]
          rw [this]; positivity
        · simpa [hx] using hX c hx
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp

lemma h3_two : (2 : Form n) = 0 := by
  funext u; exact (show (2 : ZMod 2) = 0 by decide)

lemma h3_dbl (f : Form n) : f + f = 0 := by
  funext u; exact (show ∀ a : ZMod 2, a + a = 0 by decide) (f u)

lemma h3_subsum {ι : Type} (t : Finset ι) (c : ι → ZMod 2) (f : ι → Form n) :
    ∑ x ∈ t, c x • f x = ∑ x ∈ t.filter (fun x => c x = 1), f x := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (c x) with h0 | h0 <;> simp [h0]

set_option maxHeartbeats 1000000 in
lemma h3_claim {I Q : Finset (Fin d)} {S D : Finset (Finset (Fin d))} {i : Fin d} (hi : i ∈ I)
    (hQ : Q ⊆ I.erase i) (hS : ∀ J ∈ S, J.Nonempty ∧ J ⊆ I.erase i)
    (hmin : ∀ J ∈ S, J ⊆ Q → J = Q)
    (hD : ∀ J, J ⊆ I \ Q → J.Nonempty → J ≠ I \ Q → J ∈ D)
    {k K1 : ℕ} {G V : Finset (Finset (Fin d) × Form n)} (hG : Valid I G) (hGc : G.card ≤ k)
    (hV : Valid (I \ Q) V) (hVc : V.card ≤ K1) (s : Factors n)
    (hW : ∀ g ∈ G, g.1 ⊆ Q → g.2 s = 0) {q : Form n} (hq : q ∈ idl I G)
    (a b : Fin k → Form n) (ha : ∀ l, a l ∈ ML Q) (hb : ∀ l, b l ∈ ML (I \ Q)) {r' : Form n}
    (hr' : r' ∈ Sums (Atom I (S.erase Q)) k)
    (hfix : fix Q s (q + ∑ l, a l * b l + r') ∈ idl (I \ Q) V) :
    ∃ t ∈ ((G.filter (fun g => I \ Q ⊆ g.1)).powerset ×ˢ
        (V.filter (fun v => v.1 = I \ Q)).powerset).image
        (fun Y => ∑ g ∈ Y.1, fix Q s g.2 + ∑ v ∈ Y.2, v.2),
      (∑ l, a l s • b l) + t ∈ Sums (Atom (I \ Q) D) (k + k + K1) := by
  have hQI : Q ⊆ I := hQ.trans (Finset.erase_subset _ _)
  have hiQ : i ∉ Q := fun h => by simpa using hQ h
  have hiQc : i ∈ I \ Q := Finset.mem_sdiff.mpr ⟨hi, hiQ⟩
  obtain ⟨h, hh, hqe⟩ := h3_idl_iff.mp hq
  obtain ⟨h', hh', hfe⟩ := h3_idl_iff.mp hfix
  have hq1 : fix Q s q + ∑ g ∈ G.filter (fun g => I \ Q ⊆ g.1), h g s • fix Q s g.2
      ∈ Sums (Atom (I \ Q) D) k := by
    have : fix Q s q + ∑ g ∈ G.filter (fun g => I \ Q ⊆ g.1), h g s • fix Q s g.2 =
        ∑ g ∈ G, (fix Q s g.2 * fix Q s (h g) +
          if I \ Q ⊆ g.1 then h g s • fix Q s g.2 else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hqe, h3_fix_sum]
      simp only [h3_fix_mul]
    rw [this]
    refine h3_sums_mono (Set.Subset.refl _) (by simpa using hGc) (h3_sums_sum (k := 1) G _ fun g hg => ?_)
    obtain ⟨hg1, hgI, hg2⟩ := hG g hg
    have hhg := hh g hg
    by_cases hc : I \ Q ⊆ g.1
    · have hc' : I \ g.1 ⊆ Q := fun x hx => by
        by_contra hxQ
        exact (Finset.mem_sdiff.mp hx).2 (hc (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxQ⟩))
      rw [if_pos hc, h3_fix_const hhg hc' s]
      have : fix Q s g.2 * (fun _ => h g s) = h g s • fix Q s g.2 := by
        funext u; rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [this, h3_dbl]; exact h3_sums_zero _ _
    · rw [if_neg hc, add_zero]
      by_cases hs : g.1 ⊆ Q
      · rw [h3_fix_const hg2 hs s, hW g hg hs]
        have : (fun _ => (0 : ZMod 2)) * fix Q s (h g) = 0 := by funext u; simp
        rw [this]; exact h3_sums_zero _ _
      · rw [← h3_fix_mul]
        exact h3_sums_single (h3_fix_atom hD hgI hs hc s hg2 hhg)
  have hf1 : fix Q s (q + ∑ l, a l * b l + r') + ∑ v ∈ V.filter (fun v => v.1 = I \ Q), h' v s • v.2
      ∈ Sums (Atom (I \ Q) D) K1 := by
    have : fix Q s (q + ∑ l, a l * b l + r') + ∑ v ∈ V.filter (fun v => v.1 = I \ Q), h' v s • v.2 =
        ∑ v ∈ V, (v.2 * h' v + if v.1 = I \ Q then h' v s • v.2 else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← hfe]
    rw [this]
    refine h3_sums_mono (Set.Subset.refl _) (by simpa using hVc) (h3_sums_sum (k := 1) V _ fun v hv => ?_)
    obtain ⟨hv1, hvI, hv2⟩ := hV v hv
    have hhv := hh' v hv
    by_cases hc : v.1 = I \ Q
    · rw [if_pos hc]
      have hc' : ∀ u, h' v u = h' v s := fun u => h3_ML_eq hhv (fun j hj => by
        rw [hc] at hj; simp at hj)
      have : v.2 * h' v = h' v s • v.2 := by
        funext u; rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hc' u, mul_comm]
      rw [this, h3_dbl]; exact h3_sums_zero _ _
    · rw [if_neg hc, add_zero]
      exact h3_sums_single ⟨v.1, hD _ hvI hv1 hc, hvI, v.2, hv2, h' v, hhv, rfl⟩
  have hab : fix Q s (∑ l, a l * b l) = ∑ l, a l s • b l := by
    rw [h3_fix_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h3_fix_mul, h3_fix_const (ha l) (Finset.Subset.refl Q) s,
      h3_fix_disj (hb l) Finset.sdiff_disjoint s]
    funext u; rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  have hr'' := h3_fix_sums hi hiQ hD hS hmin s hr'
  have hmem : (∑ g ∈ G.filter (fun g => I \ Q ⊆ g.1), h g s • fix Q s g.2) +
      ∑ v ∈ V.filter (fun v => v.1 = I \ Q), h' v s • v.2 ∈ ((G.filter (fun g => I \ Q ⊆ g.1)).powerset ×ˢ
        (V.filter (fun v => v.1 = I \ Q)).powerset).image
        (fun Y => ∑ g ∈ Y.1, fix Q s g.2 + ∑ v ∈ Y.2, v.2) := by
    have hprod : ((G.filter (fun g => I \ Q ⊆ g.1)).filter (fun g => h g s = 1),
        (V.filter (fun v => v.1 = I \ Q)).filter (fun v => h' v s = 1)) ∈
        (G.filter (fun g => I \ Q ⊆ g.1)).powerset ×ˢ (V.filter (fun v => v.1 = I \ Q)).powerset :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    have hfe := Finset.mem_image_of_mem (fun Y : Finset (Finset (Fin d) × Form n) ×
      Finset (Finset (Fin d) × Form n) => ∑ g ∈ Y.1, fix Q s g.2 + ∑ v ∈ Y.2, v.2) hprod
    simp only at hfe
    rw [h3_subsum, h3_subsum]
    exact hfe
  have e : (∑ l, a l s • b l) + ((∑ g ∈ G.filter (fun g => I \ Q ⊆ g.1), h g s • fix Q s g.2) +
      ∑ v ∈ V.filter (fun v => v.1 = I \ Q), h' v s • v.2) =
      (fix Q s q + ∑ g ∈ G.filter (fun g => I \ Q ⊆ g.1), h g s • fix Q s g.2) + fix Q s r' +
      (fix Q s (q + ∑ l, a l * b l + r') + ∑ v ∈ V.filter (fun v => v.1 = I \ Q), h' v s • v.2) := by
    rw [h3_fix_add, h3_fix_add, hab]
    linear_combination (-(fix Q s q + fix Q s r')) * h3_two
  have hsum := h3_sums_add (h3_sums_add hq1 hr'') hf1
  rw [← e] at hsum
  exact ⟨_, hmem, hsum⟩

lemma h3_rep_add {N : Submodule (ZMod 2) (Form n)} {A : Set (Form n)} {c c' : ℕ} {f g : Form n}
    (hf : ∃ q ∈ N, ∃ r ∈ Sums A c, f = q + r) (hg : ∃ q ∈ N, ∃ r ∈ Sums A c', g = q + r) :
    ∃ q ∈ N, ∃ r ∈ Sums A (c + c'), f + g = q + r := by
  obtain ⟨q, hq, r, hr, rfl⟩ := hf
  obtain ⟨q', hq', r', hr', rfl⟩ := hg
  exact ⟨q + q', N.add_mem hq hq', r + r', h3_sums_add hr hr', by abel⟩

lemma h3_rep_sum {N : Submodule (ZMod 2) (Form n)} {A : Set (Form n)} {c : ℕ} {ι : Type}
    (t : Finset ι) (f : ι → Form n) (hf : ∀ x ∈ t, ∃ q ∈ N, ∃ r ∈ Sums A c, f x = q + r) :
    ∃ q ∈ N, ∃ r ∈ Sums A (t.card * c), ∑ x ∈ t, f x = q + r := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, N.zero_mem, 0, h3_sums_zero _ _, by simp⟩
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, add_mul, one_mul,
      add_comm (t.card * c)]
    exact h3_rep_add (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

lemma h3_rep_mul {N : Submodule (ZMod 2) (Form n)} {A B : Set (Form n)} {c c0 : ℕ} (a : Form n)
    (hB : ∀ x ∈ B, ∃ q ∈ N, ∃ r ∈ Sums A c, a * x = q + r) {y : Form n} (hy : y ∈ Sums B c0) :
    ∃ q ∈ N, ∃ r ∈ Sums A (c0 * c), a * y = q + r := by
  obtain ⟨L, hL, hLB, rfl⟩ := hy
  induction L generalizing c0 with
  | nil => exact ⟨0, N.zero_mem, 0, h3_sums_zero _ _, by simp⟩
  | cons x L ih =>
    obtain ⟨c0, rfl⟩ : ∃ m, c0 = m + 1 := ⟨c0 - 1, by simp at hL; omega⟩
    have := h3_rep_add (hB x (hLB x (by simp)))
      (ih (c0 := c0) (by simp at hL; omega) (fun z hz => hLB z (List.mem_cons_of_mem _ hz)))
    rw [List.sum_cons, mul_add, add_one_mul, add_comm (c0 * c) c]
    exact this

open Classical in
set_option maxHeartbeats 1000000 in
/-- One step: remove the coordinate set `Q` from the list `S` of allowed left parts. -/
lemma peel {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) (S : Finset (Finset (Fin d)))
    {Q : Finset (Fin d)} (hQ : Q ∈ S) (hS : ∀ J ∈ S, J.Nonempty ∧ J ⊆ I.erase i)
    (hup : ∀ J ∈ S, ∀ K, J ⊆ K → K ⊆ I.erase i → K ∈ S) (hmin : ∀ J ∈ S, J ⊆ Q → J = Q)
    (hE : Exact (I \ Q)) (hR : Robust Q) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ k' : ℕ, ∀ {n : Fin d → ℕ} (F : Factors n → ℝ), Boolean F → δ ≤ av F →
      ∀ G : Finset (Finset (Fin d) × Form n), Valid I G → G.card ≤ k →
      (∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) → ∃ q ∈ idl I G, ∃ r ∈ Sums (Atom I S) k, R = q + r) →
      ∃ G' : Finset (Finset (Fin d) × Form n), Valid I G' ∧ G'.card ≤ k' ∧
        ∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) →
          ∃ q ∈ idl I G', ∃ r ∈ Sums (Atom I (S.erase Q)) k', R = q + r := by
  have hQI' : Q ⊆ I.erase i := (hS Q hQ).2
  have hQI : Q ⊆ I := hQI'.trans (Finset.erase_subset _ _)
  have hiQ : i ∉ Q := fun h => by simpa using hQI' h
  obtain ⟨k1, hk1⟩ := hE (δ/2) (half_pos hδ)
  obtain ⟨δ', hδ', hdv⟩ := dense_vanish (d := d) k (half_pos hδ)
  obtain ⟨ε, hε, k3, hk3⟩ := hR δ' hδ'
  obtain ⟨m, hm⟩ := popular (d := d) (div_pos hε (pow_pos two_pos k)) (2^k * 2^(2^k * k1))
  refine ⟨max (k + k3 + m) (k + k * (2^k * (2 * (k + k + 2^k * k1)))),
    fun {n} F hF hav G hG hGc hrep => ?_⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Finset (Fin d)),
      D = (I \ Q).powerset.filter (fun J => J.Nonempty ∧ J ≠ I \ Q) := ⟨_, rfl⟩
  have hD : ∀ J, J ⊆ I \ Q → J.Nonempty → J ≠ I \ Q → J ∈ D := fun J h1 h2 h3 => by
    rw [hDdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2, h3⟩
  have hD' : ∀ J ∈ D, J ⊆ I \ Q ∧ J.Nonempty ∧ J ≠ I \ Q := fun J hJ => by
    rw [hDdef] at hJ
    exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1, (Finset.mem_filter.mp hJ).2⟩
  let good : ℕ → Factors n → Prop := fun c s => ∃ V : Finset (Finset (Fin d) × Form n),
    Valid (I \ Q) V ∧ V.card ≤ c ∧
      ∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) → fix Q s R ∈ idl (I \ Q) V
  have hC := h3_C_av hF hδ hav Q
  have hCB : Boolean (fun s => if δ/2 ≤ av (fun u => F (splice Q s u)) then (1:ℝ) else 0) :=
    fun s => by dsimp only; split_ifs <;> simp
  have hCgood : ∀ s, (if δ/2 ≤ av (fun u => F (splice Q s u)) then (1:ℝ) else 0) = 1 →
      good k1 s := by
    intro s hs
    have hs' : δ/2 ≤ av (fun u => F (splice Q s u)) := by
      by_contra h; rw [if_neg h] at hs; exact zero_ne_one hs
    obtain ⟨V, hV, hVc, hVR⟩ := hk1 (fun u => F (splice Q s u)) (fun u => hF _) hs'
    exact ⟨V, hV, hVc, fun R hR hv => hVR _ (h3_fix_mem hR s) (fun u hu => hv _ hu)⟩
  have hmono : ∀ c c' s, c ≤ c' → good c s → good c' s :=
    fun c c' s h ⟨V, hV, hVc, hVR⟩ => ⟨V, hV, hVc.trans h, hVR⟩
  have hjoin : ∀ c j s v, good c s → good c (slot j s v) → good (2*c) (joinAt j s v) := by
    rintro c j s v ⟨V, hV, hVc, hVR⟩ ⟨V', hV', hVc', hVR'⟩
    by_cases hj : j ∈ Q
    · refine ⟨V ∪ V', fun p hp => ?_, (Finset.card_union_le _ _).trans (by omega),
        fun R hR hv => ?_⟩
      · rcases Finset.mem_union.mp hp with h | h
        · exact hV p h
        · exact hV' p h
      · have he : fix Q (joinAt j s v) R = fix Q s R + fix Q (slot j s v) R := by
          funext u
          have h1 : splice Q (joinAt j s v) u = joinAt j (splice Q s u) v := by
            funext x
            by_cases hx : x = j
            · subst hx; simp [splice, joinAt, hj]
            · by_cases hq : x ∈ Q <;> simp [splice, joinAt, hx, hq]
          have h2 : splice Q (slot j s v) u = slot j (splice Q s u) v := by
            funext x
            by_cases hx : x = j
            · subst hx; simp [splice, slot, hj]
            · by_cases hq : x ∈ Q <;> simp [splice, slot, hx, hq]
          simp only [fix, Pi.add_apply, h1, h2]
          exact (h3_mem_ML.mp hR).1 j (hQI hj) _ _
        rw [he]
        exact Submodule.add_mem _ (h3_idl_mono Finset.subset_union_left (hVR R hR hv))
          (h3_idl_mono Finset.subset_union_right (hVR' R hR hv))
    · refine ⟨V, hV, hVc.trans (by omega), fun R hR hv => ?_⟩
      have he : fix Q (joinAt j s v) R = fix Q s R := by
        funext u
        have h1 : splice Q (joinAt j s v) u = splice Q s u := by
          funext x
          by_cases hx : x = j
          · subst hx; simp [splice, joinAt, hj]
          · by_cases hq : x ∈ Q <;> simp [splice, joinAt, hx, hq]
        simp only [fix, h1]
      rw [he]; exact hVR R hR hv
  obtain ⟨Qd, hQdB, hQdav, hQd⟩ := hdv _ hCB hC good k1 hCgood hmono hjoin
    (G.filter (fun g => g.1 ⊆ Q)) ((Finset.card_filter_le _ _).trans hGc)
    (fun w hw => ⟨(hG w (Finset.mem_filter.mp hw).1).1, (hG w (Finset.mem_filter.mp hw).1).2.2⟩)
  obtain ⟨G2, hG2, hG2c, hG2R⟩ := hk3 Qd hQdB hQdav
  have hch : ∀ s, ∃ V : Finset (Finset (Fin d) × Form n), V.card ≤ 2^k * k1 ∧ (Qd s = 1 →
      Valid (I \ Q) V ∧ ∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) → fix Q s R ∈ idl (I \ Q) V) := by
    intro s
    by_cases hs : Qd s = 1
    · obtain ⟨V, hV, hVc, hVR⟩ := (hQd s hs).1
      exact ⟨V, hVc, fun _ => ⟨hV, hVR⟩⟩
    · exact ⟨∅, by simp, fun h => absurd h hs⟩
  choose V hVc hVs using hch
  let T : Factors n → Finset (Form n) := fun s =>
    ((G.filter (fun g => I \ Q ⊆ g.1)).powerset ×ˢ
      ((V s).filter (fun v => v.1 = I \ Q)).powerset).image
      (fun Y => ∑ g ∈ Y.1, fix Q s g.2 + ∑ v ∈ Y.2, v.2)
  have hT : ∀ s, (T s).card ≤ 2^k * 2^(2^k * k1) := by
    intro s
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ((Finset.card_filter_le _ _).trans hGc))
      (Nat.pow_le_pow_right two_pos ((Finset.card_filter_le _ _).trans (hVc s)))
  obtain ⟨Z, hZc, hZB, hZ⟩ := hm (Atom (I \ Q) D) (↑(ML (n := n) (I \ Q)) : Set (Form n))
    (k + k + 2^k * k1) Qd hQdB T hT
  obtain ⟨X, hXdef⟩ : ∃ X : Set (Form n), X = {x | x ∈ ML (I \ Q) ∧ ε / 2^k ≤ av (fun s =>
      Qd s * if ∃ t ∈ T s, x + t ∈ Sums (Atom (I \ Q) D) (k + k + 2^k * k1) then 1 else 0)} :=
    ⟨_, rfl⟩
  refine ⟨G ∪ G2 ∪ Z.image (fun z => (I \ Q, z)), ?_, ?_, fun R hR hv => ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hG p hp
      · obtain ⟨h1, h2, h3⟩ := hG2 p hp
        exact ⟨h1, h2.trans hQI, h3⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨hi, hiQ⟩⟩, Finset.sdiff_subset, hZB z hz⟩
  · refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hGc hG2c))
      (Finset.card_image_le.trans hZc)).trans ?_
    exact le_max_left _ _
  obtain ⟨q, hq, r, hr, rfl⟩ := hrep R hR hv
  obtain ⟨a, b, ha, hb, r', hr', hre⟩ := h3_sums_split Q hr
  have hcl : ∀ s, Qd s = 1 → ∃ t ∈ T s,
      (∑ l, a l s • b l) + t ∈ Sums (Atom (I \ Q) D) (k + k + 2^k * k1) := by
    intro s hs
    obtain ⟨hV1, hV3⟩ := hVs s hs
    refine h3_claim hi hQI' hS hmin hD hG hGc hV1 (hVc s) s ?_ hq a b ha hb hr' ?_
    · intro g hg hgQ; exact (hQd s hs).2 g (Finset.mem_filter.mpr ⟨hg, hgQ⟩)
    · rw [add_assoc, ← hre]; exact hV3 _ hR hv
  have hXc := h3_count2 hQdB hε.le a (fun c => ∑ l, c l • b l) X
    (fun x s => ∃ t ∈ T s, x + t ∈ Sums (Atom (I \ Q) D) (k + k + 2^k * k1)) hcl
    (fun c hc => by
      have hmem : (∑ l, c l • b l) ∈ ML (I \ Q) :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hb l)
      rw [hXdef] at hc
      exact (not_le.mp fun h => hc ⟨hmem, h⟩).le)
  obtain ⟨y, e, he, hy, hab⟩ := trim hQdB a b ha X (idl Q G2) hG2R hXc
  have hP : ∀ l, ∃ q' ∈ idl I (G ∪ G2 ∪ Z.image (fun z => (I \ Q, z))),
      ∃ r'' ∈ Sums (Atom I (S.erase Q)) (2^k * (2 * (k + k + 2^k * k1))), a l * y l = q' + r'' := by
    intro l
    refine h3_rep_mul (a l) (fun x hx => ?_) (hy l)
    obtain ⟨hxX, -⟩ := hx
    rw [hXdef] at hxX
    obtain ⟨hxML, hxav⟩ := hxX
    obtain ⟨z, hz, hxz⟩ := hZ x hxML hxav
    refine ⟨a l * z, ?_, a l * (x + z), h3_sums_map (AddMonoidHom.mulLeft (a l))
      (fun w hw => h3_atom_mul hQ hQI' hup hD' (ha l) hw) hxz, ?_⟩
    · rw [mul_comm]
      refine h3_idl_mono (G := {(I \ Q, z)}) ?_ (h3_idl_gen (Finset.mem_singleton_self _) ?_)
      · intro p hp
        rw [Finset.mem_singleton] at hp
        rw [hp]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
      · show a l ∈ ML (I \ (I \ Q))
        rw [Finset.sdiff_sdiff_eq_self hQI]; exact ha l
    · linear_combination (-(a l * z)) * h3_two
  obtain ⟨qy, hqy, ry, hry, hye⟩ := h3_rep_sum (N := idl I (G ∪ G2 ∪ Z.image (fun z => (I \ Q, z))))
    (A := Atom I (S.erase Q)) Finset.univ (fun l => a l * y l) (fun l _ => hP l)
  have hye' : ∑ l, a l * y l = qy + ry := hye
  have heb : ∑ l, e l * b l ∈ idl I (G ∪ G2 ∪ Z.image (fun z => (I \ Q, z))) :=
    Submodule.sum_mem _ fun l _ => h3_idl_mono
      (Finset.subset_union_right.trans Finset.subset_union_left)
      (h3_idl_mul_right hG2 hQI (he l) (hb l))
  refine ⟨q + qy + ∑ l, e l * b l, ?_, ry + r', ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.add_mem _
      (h3_idl_mono (Finset.subset_union_left.trans Finset.subset_union_left) hq) hqy) heb
  · refine h3_sums_mono (Set.Subset.refl _) ?_ (h3_sums_add hry hr')
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.add_comm _ _).le.trans (le_max_right _ _)
  · rw [hre, hab, hye']; abel

theorem exact_all (I : Finset (Fin d)) : Exact I := by
  classical
  induction I using Finset.strongInduction with
  | H I ih =>
  intro δ hδ
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · refine ⟨0, fun {n} F hF hav => ⟨∅, fun p hp => by simp at hp, le_rfl, fun R hR hv => ?_⟩⟩
    obtain ⟨u, hu⟩ : ∃ u, F u = 1 := by
      by_contra h
      push_neg at h
      have h0 : F = fun _ => 0 := funext fun u => (hF u).resolve_right (h u)
      have : av F = 0 := by rw [h0]; simp [av]
      linarith
    have : R = 0 := by
      funext v
      rw [h3_ML_eq hR (v := u) (fun j hj => by simp at hj)]
      exact hv u hu
    rw [this]; exact Submodule.zero_mem _
  · obtain ⟨k0, hk0⟩ := split_start hi (ih _ (Finset.erase_ssubset hi)) hδ
    have key : ∀ S : Finset (Finset (Fin d)), (∀ J ∈ S, J.Nonempty ∧ J ⊆ I.erase i) →
        (∀ J ∈ S, ∀ K, J ⊆ K → K ⊆ I.erase i → K ∈ S) → ∀ k : ℕ, ∃ k' : ℕ,
        ∀ {n : Fin d → ℕ} (F : Factors n → ℝ), Boolean F → δ ≤ av F →
        ∀ G : Finset (Finset (Fin d) × Form n), Valid I G → G.card ≤ k →
        (∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) →
          ∃ q ∈ idl I G, ∃ r ∈ Sums (Atom I S) k, R = q + r) →
        ∃ G' : Finset (Finset (Fin d) × Form n), Valid I G' ∧ G'.card ≤ k' ∧
          ∀ R ∈ ML I, (∀ u, F u = 1 → R u = 0) → R ∈ idl I G' := by
      intro S
      induction S using Finset.strongInduction with
      | H S ihS =>
      intro hS hup k
      rcases S.eq_empty_or_nonempty with rfl | hne
      · refine ⟨k, fun F hF hav G hG hc hrep => ⟨G, hG, hc, fun R hR hv => ?_⟩⟩
        obtain ⟨q, hq, r, hr, rfl⟩ := hrep R hR hv
        rw [h3_sums_empty hr, add_zero]; exact hq
      · obtain ⟨Q, hQ, hQmin⟩ := S.exists_min_image Finset.card hne
        have hmin : ∀ J ∈ S, J ⊆ Q → J = Q := fun J hJ hJQ =>
          Finset.eq_of_subset_of_card_le hJQ (hQmin J hJ)
        have hQI : Q ⊂ I := (hS Q hQ).2.trans_ssubset (Finset.erase_ssubset hi)
        have hIQ : I \ Q ⊂ I := Finset.sdiff_ssubset hQI.subset (hS Q hQ).1
        obtain ⟨k1, hk1⟩ := peel hi S hQ hS hup hmin (ih _ hIQ) (robust_of_exact (ih _ hQI)) hδ k
        obtain ⟨k2, hk2⟩ := ihS (S.erase Q) (Finset.erase_ssubset hQ)
          (fun J hJ => hS J (Finset.mem_of_mem_erase hJ))
          (fun J hJ K hJK hK => by
            refine Finset.mem_erase.mpr ⟨fun hKQ => ?_, hup J (Finset.mem_of_mem_erase hJ) K hJK hK⟩
            rw [hKQ] at hJK
            exact (Finset.mem_erase.mp hJ).1 (hmin J (Finset.mem_of_mem_erase hJ) hJK))
          k1
        refine ⟨k2, fun F hF hav G hG hc hrep => ?_⟩
        obtain ⟨G1, hG1, hc1, hrep1⟩ := hk1 F hF hav G hG hc hrep
        exact hk2 F hF hav G1 hG1 hc1 hrep1
    obtain ⟨k', hk'⟩ := key ((I.erase i).powerset.erase ∅)
      (fun J hJ => by
        rw [Finset.mem_erase, Finset.mem_powerset] at hJ
        exact ⟨Finset.nonempty_iff_ne_empty.mpr hJ.1, hJ.2⟩)
      (fun J hJ K hJK hK => by
        rw [Finset.mem_erase, Finset.mem_powerset] at hJ ⊢
        refine ⟨fun hK0 => hJ.1 ?_, hK⟩
        rw [hK0] at hJK
        exact Finset.subset_empty.mp hJK)
      k0
    refine ⟨k', fun F hF hav => ?_⟩
    obtain ⟨G, hG, hc, hrep⟩ := hk0 F hF hav
    exact hk' F hF hav G hG hc hrep

theorem conjecture : type_of% @OMA.S_arxiv_1809_10938.main :=
  from_exact fun _ _ => exactCase_of_exact (exact_all Finset.univ)

end
end OMA.Rect

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10938.main :=
  OMA.Rect.conjecture
