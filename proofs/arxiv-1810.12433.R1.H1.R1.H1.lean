import OMAReductions.R_arxiv_1810_12433_R1_H1_R1

/-!
# Lower tail of the minimum degree at logarithmic density

A Chernoff bound for each vertex degree, followed by a union bound over the
vertices. The product representation of the binomial graph weights follows the
proof of `arxiv-1810.12433.R1.H2`.
-/

namespace LowerTail
open SimpleGraph Finset
open scoped Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := (⊤ : Graph n).edgeSet
variable {n : ℕ}

def bit (G : Graph n) (e : Edge n) : Bool := decide (e.val ∈ G.edgeSet)
def weight (x : ℝ) (G : Graph n) : ℝ :=
  x ^ G.edgeSet.ncard * (1-x) ^ (n.choose 2 - G.edgeSet.ncard)

theorem complete (G : Graph n) : G.edgeSet ⊆ (⊤ : Graph n).edgeSet :=
  edgeSet_subset_edgeSet.mpr le_top

theorem bit_inj : Function.Injective (bit (n := n)) := by
  intro G K h
  apply edgeSet_injective
  ext e
  by_cases he : e ∈ (⊤ : Graph n).edgeSet
  · have a := congrFun h ⟨e,he⟩
    simpa [bit] using a
  · exact iff_of_false (fun a => he (complete G a)) (fun a => he (complete K a))

def encode : Graph n ≃ (Edge n → Bool) :=
  Equiv.ofBijective bit ⟨bit_inj, by
    intro x
    refine ⟨fromEdgeSet {e | ∃ h : e ∈ (⊤ : Graph n).edgeSet, x ⟨e,h⟩ = true}, ?_⟩
    funext e
    have nd := (⊤ : Graph n).edgeSet_subset_compl_diagSet e.property
    apply Bool.eq_iff_iff.mpr
    simp [bit,edgeSet_fromEdgeSet,show ¬ e.val.IsDiag from nd]⟩

theorem filter_card (S : Set (Sym2 (Fin n))) [DecidablePred (· ∈ S)] (h : S ⊆ (⊤ : Graph n).edgeSet) :
    (univ.filter fun e : Edge n => e.val ∈ S).card = S.ncard := by
  let f : S → Edge n := fun e => ⟨e.val,h e.property⟩
  let u : S ↪ Edge n := ⟨f,fun a b he => Subtype.ext (congrArg (fun z : Edge n => z.val) he)⟩
  have eq : (univ.filter fun e : Edge n => e.val ∈ S) = univ.map u := by
    ext e
    rw [mem_filter,mem_map]
    exact ⟨fun h => ⟨⟨e.val,h.2⟩,mem_univ _,Subtype.ext rfl⟩,
      by rintro ⟨y,_,rfl⟩; exact ⟨mem_univ _,y.property⟩⟩
  rw [eq,card_map,card_univ,Set.fintypeCard_eq_ncard]

theorem factor (x : ℝ) (G : Graph n) :
    weight x G = ∏ e : Edge n, if bit G e then x else 1-x := by
  simp only [bit,decide_eq_true_eq]
  rw [prod_ite,prod_const,prod_const]
  have h := card_filter_add_card_filter_not (s := univ) (fun e : Edge n => e.val ∈ G.edgeSet)
  have he : Fintype.card (Edge n) = n.choose 2 := by
    rw [← edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [card_univ,he] at h
  unfold weight
  rw [← h, ← filter_card G.edgeSet (complete G),Nat.add_sub_cancel_left]

theorem expectation (x : ℝ) (f : Edge n → Bool → ℝ) :
    (∑ G : Graph n, weight x G * ∏ e : Edge n, f e (bit G e)) =
      ∏ e : Edge n, (x * f e true + (1-x) * f e false) := by
  let g := fun (e : Edge n) (b : Bool) => (if b then x else 1-x) * f e b
  have a := Fintype.prod_sum (κ := fun _ : Edge n => Bool) g
  rw [← (encode (n := n)).sum_comp (fun y => ∏ e, g e (y e))] at a
  simp only [Fintype.sum_bool,g,↓reduceIte,Bool.false_eq_true] at a
  rw [a]
  apply sum_congr rfl
  intro G _
  rw [factor,← Finset.prod_mul_distrib]
  rfl

theorem normalized (n : ℕ) (x : ℝ) : ∑ G : Graph n, weight x G = 1 := by
  simpa using expectation x (fun (_ : Edge n) _ => 1)
open Filter Real

theorem deg_count (H : Graph n) (v : Fin n) :
    (univ.filter fun e : Edge n => e.val ∈ H.incidenceSet v).card =
      (H.neighborSet v).ncard := by
  rw [filter_card _ ((H.incidenceSet_subset v).trans (complete H))]
  exact Set.ncard_congr' (H.incidenceSetEquivNeighborSet v)

theorem deg_prod (H : Graph n) (v : Fin n) (x : ℝ) :
    (∏ e : Edge n, if e.val ∈ H.incidenceSet v then x else 1) = x ^ (H.neighborSet v).ncard := by
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one,deg_count]

theorem mgf (H : Graph n) (v : Fin n) (t a : ℝ) :
    (∑ K : Graph n, weight t K * exp ((((H ⊓ K).neighborSet v).ncard:ℝ) * a)) =
      (1 + t * (exp a - 1)) ^ (H.neighborSet v).ncard := by
  let f := fun (e : Edge n) (b : Bool) =>
    if e.val ∈ H.incidenceSet v ∧ b = true then exp a else 1
  calc
    _ = ∑ K : Graph n, weight t K * ∏ e : Edge n, f e (bit K e) := by
      apply sum_congr rfl
      intro K _
      rw [exp_nat_mul,← deg_prod]
      congr 1
      apply prod_congr rfl
      intro e _
      simp only [f,bit,decide_eq_true_eq]
      split <;> split <;> try rfl
      all_goals
        simp only [incidenceSet,Set.mem_ofPred,edgeSet_inf,Set.mem_inter_iff] at *
        tauto
    _ = _ := by
      rw [expectation,← deg_prod]
      apply prod_congr rfl
      intro e _
      by_cases h : e.val ∈ H.incidenceSet v <;> simp [f,h]
      ring

theorem nonneg (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (K : Graph n) :
    0 ≤ weight t K := mul_nonneg (pow_nonneg ht _) (pow_nonneg (sub_nonneg.mpr ht1) _)

theorem lower_tail (v : Fin n) (q a δ : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : δ = 2*a)
    (large : 3*log n ≤ a^2*((n:ℝ)*q)) (hlog : 1 ≤ log n) (hn : 1 ≤ n) :
    (∑ G ∈ (univ : Finset (Graph n)).filter (fun G =>
      ((G.neighborSet v).ncard:ℝ) < (1-δ)*n*q), weight q G) ≤ 1 / (n:ℝ)^2 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := ((⊤ : Graph n).neighborSet v).ncard
  have hd : (d:ℝ) = n - 1 := by
    have : d = n - 1 := by
      simp only [d]
      rw [neighborSet_top, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
        Set.ncard_singleton]
    rw [this, Nat.cast_sub hn, Nat.cast_one]
  let T := (1-δ)*(n:ℝ)*q
  let A := (d:ℝ) * (q * (exp (-a) - 1))
  let B := (univ : Finset (Graph n)).filter (fun G => ((G.neighborSet v).ncard:ℝ) < T)
  have hexp : exp (-a) - 1 ≤ -a + a^2 := by
    have h1 : 1 + a ≤ exp a := by linarith [add_one_le_exp a]
    have h2 : exp (-a) ≤ 1 / (1 + a) := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by linarith) h1
    have h3 : 1 / (1 + a) ≤ 1 - a + a^2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_pos ha 3]
    linarith
  have hneg : exp (-a) - 1 ≤ 0 := by
    have : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have gap : A + a*T + 2*log n ≤ 0 := by
    have hdq : 0 ≤ (d:ℝ)*q := by positivity
    have mul := mul_le_mul_of_nonneg_left hexp hdq
    have hA : A ≤ ((n:ℝ) - 1) * q * (-a + a^2) := by
      unfold A
      rw [← hd]
      linarith only [mul]
    have slack : q * (a - a^2) ≤ 1 := by
      have : a - a^2 ≤ 1 := by nlinarith
      nlinarith
    unfold T
    rw [hδ]
    nlinarith
  have major : (∑ G ∈ B, weight q G) * exp (-(a*T)) ≤ exp A := by
    calc
      _ ≤ ∑ G ∈ B, weight q G * exp (((((⊤ : Graph n) ⊓ G).neighborSet v).ncard:ℝ) * (-a)) := by
        rw [sum_mul]
        apply sum_le_sum
        intro G hG
        have hG' := (mem_filter.mp hG).2
        rw [top_inf_eq]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (nonneg q hq hq1 G)
        nlinarith
      _ ≤ ∑ G : Graph n, weight q G * exp (((((⊤ : Graph n) ⊓ G).neighborSet v).ncard:ℝ) * (-a)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B)
          (fun G _ _ => mul_nonneg (nonneg q hq hq1 G) (exp_pos _).le)
      _ ≤ _ := by
        rw [mgf]
        unfold A
        rw [exp_nat_mul]
        refine pow_le_pow_left₀ ?_ ?_ d
        · have : 0 < exp (-a) := exp_pos _
          nlinarith
        · rw [add_comm]
          exact Real.add_one_le_exp _
  have gap' : exp A * ((n:ℝ)*n) ≤ exp (-(a*T)) := by
    have h : A + (log n + log n) ≤ -(a*T) := by linarith
    have := exp_le_exp.mpr h
    rwa [exp_add, exp_add, exp_log hn0] at this
  have hB : 0 ≤ ∑ G ∈ B, weight q G := sum_nonneg fun G _ => nonneg q hq hq1 G
  apply (le_div_iff₀ (sq_pos_of_pos hn0)).mpr
  apply le_of_mul_le_mul_right _ (exp_pos A)
  change (∑ G ∈ B, weight q G) * (n:ℝ)^2 * exp A ≤ 1 * exp A
  rw [one_mul, pow_two]
  calc
    _ = (∑ G ∈ B, weight q G) * (exp A * ((n:ℝ)*n)) := by ring
    _ ≤ (∑ G ∈ B, weight q G) * exp (-(a*T)) := mul_le_mul_of_nonneg_left gap' hB
    _ ≤ _ := major

theorem union (P : Graph n → Fin n → Prop) [∀ G, DecidablePred (P G)]
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hn : 0 < (n:ℝ))
    (small : ∀ v, (∑ G ∈ univ.filter (fun G => P G v), weight q G) ≤ 1 / (n:ℝ)^2) :
    (∑ G ∈ univ.filter (fun G => ∃ v, P G v), weight q G) ≤ 1 / (n:ℝ) := by
  calc
    _ ≤ ∑ v : Fin n, ∑ G ∈ univ.filter (fun G => P G v), weight q G := by
      simp only [sum_filter]
      rw [sum_comm (s := (univ : Finset (Fin n)))]
      apply sum_le_sum
      intro G _
      have nn (v : Fin n) : 0 ≤ if P G v then weight q G else 0 := by
        split
        · exact nonneg q hq hq1 G
        · exact le_rfl
      split
      · rename_i h
        obtain ⟨v,hv⟩ := h
        have s := single_le_sum (f := fun v => if P G v then weight q G else 0)
          (fun v _ => nn v) (mem_univ v)
        rwa [if_pos hv] at s
      · exact sum_nonneg fun v _ => nn v
    _ ≤ ∑ _v : Fin n, 1 / (n:ℝ)^2 := sum_le_sum (fun v _ => small v)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

end
end LowerTail

open LowerTail Filter Real Finset
open scoped Topology Classical

theorem OMA.solution : OMA.R_arxiv_1810_12433_R1_H1_R1.H1 := by
  intro e he
  let δ := min e 1
  have hδ : 0 < δ := lt_min he one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : δ ≤ e := min_le_left _ _
  let a := δ / 2
  have ha : 0 < a := by positivity
  refine ⟨3 / a^2, ?_⟩
  intro C hC
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have ratio : Tendsto (fun n : ℕ => C * log n / n) atTop (𝓝 0) := by
    have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h' := h.const_mul C
    rw [mul_zero] at h'
    refine h'.congr fun n => ?_
    simp [mul_div_assoc]
  have hq : ∀ᶠ n : ℕ in atTop, C * log n / n ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ratio.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with n h1 hn
    have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
    exact ⟨by positivity, h1⟩
  refine ⟨hq, ?_⟩
  have inv : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inv ?_ ?_
  · filter_upwards [hq] with n hn
    exact sum_nonneg fun G _ => nonneg _ hn.1 hn.2 G
  filter_upwards [hq, eventually_ge_atTop 3] with n hqn hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog : 1 ≤ log (n:ℝ) := by
    rw [le_log_iff_exp_le hn0]
    linarith [exp_one_lt_d9]
  let q := C * log n / n
  have hnq : (n:ℝ) * q = C * log n := mul_div_cancel₀ _ hn0.ne'
  have large : 3*log n ≤ a^2*((n:ℝ)*q) := by
    rw [hnq]
    have u := (div_le_iff₀ (pow_pos ha 2)).mp hC
    nlinarith
  let P := fun (G : Graph n) (v : Fin n) => ((G.neighborSet v).ncard:ℝ) < (1-e)*n*q
  refine union P q hqn.1 hqn.2 hn0 fun v => ?_
  refine le_trans ?_ (lower_tail v q a δ hqn.1 hqn.2 ha (by simp only [a]; linarith)
    (by simp only [a]; ring) large hlog (by omega))
  apply sum_le_sum_of_subset_of_nonneg
  · intro G hG
    rw [mem_filter] at hG ⊢
    refine ⟨hG.1, lt_of_lt_of_le hG.2 ?_⟩
    have : 0 ≤ (n:ℝ) * q := mul_nonneg hn0.le hqn.1
    nlinarith
  · intro G _ _
    exact nonneg q hqn.1 hqn.2 G
