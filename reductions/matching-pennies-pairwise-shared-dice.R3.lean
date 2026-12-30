import OMAStatements.S_matching_pennies_pairwise_shared_dice
import Mathlib

/-!
# Signed pair deletion for all odd sizes

Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex assistance.
Game by Brice, Henzinger and Thejaswini. Refined question by @cole-dav.
Lean statement by @cenyejinxi. See also Wang's counterexample to the
earlier fair-pair formula, https://doi.org/10.5281/zenodo.25133650.

Pair removal and equalization also occur in @MonMothma1ABY's R1.
Here the survivor tables stay on their original input sets. The test
for a fixed pair
uses only signed first moments and the two players' disagreement, weighted
by unanimity on the remaining vertices. The test must be recomputed
after each deletion. No optimizer or regularity hypotheses are needed.

A terminal set fails this test at every pair. The two hypotheses ask
for finite upper bounds on small and larger terminal sets, respectively.
The players can still use the inputs they shared with deleted players.
Both hypotheses are open. This file is independent of R1 and of the
proposed R2. It includes the scalar benchmark and measurable compression
from the author's earlier work. The converse construction and a
counterexample to reusing a deletion test are in the companion package:
https://github.com/Magicalliuning/matching-pennies-five-player-exact/tree/d1e2e4bd42c1fe6e2abc165748bffe54937e9c04/increments/mp7/signed-pairs
-/

namespace OMA.R_matching_pennies_pairwise_shared_dice_R3
open OMA.S_matching_pennies_pairwise_shared_dice
open MeasureTheory
namespace Aux
/-! ## The scalar optimum of the proposed construction -/

private noncomputable def pairBias (r : ℝ) : ℝ := 2 * r^2 / (1+r)
private noncomputable def headScore (m : ℕ) (x p : ℝ) : ℝ := x^3 * p^m
private noncomputable def tailScore (m : ℕ) (x p : ℝ) : ℝ :=
  (1-x)^2 * (1+2*x) * (1-p)^m

lemma bias_range {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    pairBias r ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := hr
  unfold pairBias
  refine ⟨by positivity, (div_lt_one (by positivity : 0 < 1 + r)).2 ?_⟩
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+2*r by positivity)]

theorem balanced_root (m : ℕ) (hm : 0 < m) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1,
      headScore m r (pairBias r) = tailScore m r (pairBias r) := by
  let f : ℝ → ℝ := fun x => headScore m x (pairBias x) - tailScore m x (pairBias x)
  have hc : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    have hq : ContinuousOn pairBias (Set.Icc (0:ℝ) 1) := by
      unfold pairBias
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro x hx
      have hx0 := hx.1
      positivity
    unfold f headScore tailScore
    fun_prop
  have hz : f 0 = -1 := by norm_num [f, headScore, tailScore, pairBias, zero_pow hm.ne']
  have ho : f 1 = 1 := by norm_num [f, headScore, tailScore, pairBias, zero_pow hm.ne']
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) by rw [hz, ho]; constructor <;> norm_num)
  refine ⟨r, ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩, sub_eq_zero.mp he⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

private lemma log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

lemma balanced_dominates {m : ℕ} (hm : 0 < m)
    {r q : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hq : q = pairBias r)
    (hb : headScore m r q = tailScore m r q)
    {x p : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    min (headScore m x p) (tailScore m x p) ≤ headScore m r q := by
  have hqr : q ∈ Set.Ioo (0:ℝ) 1 := hq.symm ▸ bias_range hr
  obtain ⟨hr0,hr1⟩ := hr
  obtain ⟨hq0,hq1⟩ := hqr
  have hr' : 0 < 1-r := sub_pos.mpr hr1
  have hq' : 0 < 1-q := sub_pos.mpr hq1
  have hv : 0 < headScore m r q := by unfold headScore; positivity
  by_contra! h
  obtain ⟨hh,ht⟩ := lt_min_iff.mp h
  rw [hb] at ht
  have hv' := hv
  rw [hb] at hv'
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hp0,hp1⟩ := hp
  have hxpos : 0 < x := hx0.lt_of_ne (by
    rintro rfl
    norm_num [headScore] at hh
    exact (not_lt_of_ge hv.le) hh)
  have hppos : 0 < p := hp0.lt_of_ne (by
    rintro rfl
    simp [headScore, zero_pow hm.ne'] at hh
    exact (not_lt_of_ge hv.le) hh)
  have hx' : 0 < 1-x := sub_pos.mpr (hx1.lt_of_ne (by
    rintro rfl
    simp [tailScore] at ht
    exact (not_lt_of_ge hv'.le) ht))
  have hp' : 0 < 1-p := sub_pos.mpr (hp1.lt_of_ne (by
    rintro rfl
    simp [tailScore, zero_pow hm.ne'] at ht
    exact (not_lt_of_ge hv'.le) ht))
  have hha : 0 < 3*((x-r)/r) + m*((p-q)/q) := by
    have hlog := Real.log_lt_log hv hh
    unfold headScore at hlog
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, log_step hxpos hr0,
      mul_le_mul_of_nonneg_left (log_step hppos hq0) (Nat.cast_nonneg (α := ℝ) m)]
  have hta : 0 < 2*((r-x)/(1-r)) + (2*(x-r))/(1+2*r) + m*((q-p)/(1-q)) := by
    have hlog := Real.log_lt_log hv' ht
    unfold tailScore at hlog
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow] at hlog
    push_cast at hlog
    have hxstep := log_step hx' hr'
    have hxstep' := log_step (show 0 < 1 + 2*x by positivity)
      (show 0 < 1 + 2*r by positivity)
    have hpstep := log_step hp' hq'
    rw [show 1-x-(1-r) = r-x by ring] at hxstep
    rw [show 1+2*x-(1+2*r)=2*(x-r) by ring] at hxstep'
    rw [show 1-p-(1-q)=q-p by ring] at hpstep
    linarith only [hlog, hxstep, hxstep',
      mul_le_mul_of_nonneg_left hpstep (Nat.cast_nonneg (α := ℝ) m)]
  have z : q * (3*((x-r)/r) + m*((p-q)/q)) +
      (1-q) * (2*((r-x)/(1-r)) + (2*(x-r))/(1+2*r) + m*((q-p)/(1-q))) = 0 := by
    rw [mul_add q, mul_left_comm q (m:ℝ), mul_div_cancel₀ _ hq0.ne',
        mul_add (1-q), mul_left_comm (1-q) (m:ℝ), mul_div_cancel₀ _ hq'.ne']
    rw [hq]
    unfold pairBias
    field_simp
    ring
  exact (ne_of_gt (add_pos (mul_pos hq0 hha) (mul_pos hq' hta))) z

theorem benchmark_max (m : ℕ) (hm : 0 < m) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1,
      headScore m r (pairBias r) = tailScore m r (pairBias r) ∧
      IsGreatest (groupPairsValues m) (headScore m r (pairBias r)) := by
  obtain ⟨r,hr,hb⟩ := balanced_root m hm
  refine ⟨r,hr,hb,?_,?_⟩
  · refine ⟨1-r,⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩,
      pairBias r,Set.Ioo_subset_Icc_self (bias_range hr),?_⟩
    rw [show 1-(1-r) = r by ring, show 3*(1-r)^2-2*(1-r)^3 = (1-r)^2*(1+2*r) by ring]
    change headScore m r (pairBias r) =
      min (headScore m r (pairBias r)) (tailScore m r (pairBias r))
    rw [hb, min_self]
  · rintro _ ⟨a,ha,p,hp,rfl⟩
    have h := balanced_dominates hm hr rfl hb
      (x := 1-a) ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ hp
    unfold headScore tailScore at h
    rw [show (1-(1-a))^2*(1+2*(1-a))=3*a^2-2*a^3 by ring] at h
    exact h

/-! ## The triangle and the disjoint pairs as actual dice in the statement -/

variable {n m : ℕ}

/-- Three distinct dice, disjoint from the pair dice. The condition on vertices
lets each of the three exceptional players see at least two triangle dice. -/
private structure Blocks (n m : ℕ) where
  A : Die n
  B : Die n
  C : Die n
  P : Finset (Die n)
  hAB : A ≠ B
  hAC : A ≠ C
  hBC : B ≠ C
  hA : A ∉ P
  hB : B ∉ P
  hC : C ∉ P
  hcard : P.card = m
  cover : ∀ i : Fin n, (∃ d ∈ P, i ∈ d.val) ∨
    (i ∈ A.val ∧ i ∈ B.val) ∨ (i ∈ B.val ∧ i ∈ C.val) ∨ (i ∈ A.val ∧ i ∈ C.val)

private abbrev Player (m : ℕ) := Fin 3 ⊕ (Fin m × Bool)

private def link (e : Player m ≃ Fin n) (x y : Player m) (h : x ≠ y) : Die n :=
  ⟨{e x, e y}, Finset.card_pair (e.injective.ne h)⟩

private lemma mem_link (e : Player m ≃ Fin n) (z x y : Player m) (h : x ≠ y) :
    e z ∈ (link e x y h).val ↔ z = x ∨ z = y := by
  simp [link]

theorem blocks_exist (hn : n = 3 + 2*m) : Nonempty (Blocks n m) := by
  let e : Player m ≃ Fin n := Fintype.equivFinOfCardEq (by
    simp [Player, hn, Nat.mul_comm])
  let u : Player m := Sum.inl 0
  let v : Player m := Sum.inl 1
  let w : Player m := Sum.inl 2
  let A := link e u v (by simp [u,v])
  let B := link e v w (by simp [v,w])
  let C := link e w u (by simp [w,u])
  let D := fun k : Fin m => link e (Sum.inr (k,false)) (Sum.inr (k,true)) (by simp)
  have hD : Function.Injective D := by
    intro k l h
    have hmem : e (Sum.inr (k,false)) ∈ (D k).val := by simp [D, mem_link]
    rw [h] at hmem
    simpa [D, mem_link] using hmem
  let P := Finset.univ.image D
  have noLeft (a : Fin 3) (d : Die n) (hd : e (Sum.inl a) ∈ d.val) : d ∉ P := by
    intro hin
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hin
    simp [D,mem_link] at hd
  have hAB : A ≠ B := by
    intro h
    have t : e u ∈ A.val := by simp [A,mem_link]
    rw [h] at t
    simp [B,mem_link,u,v,w] at t
  have hAC : A ≠ C := by
    intro h
    have t : e v ∈ A.val := by simp [A,mem_link]
    rw [h] at t
    simp [C,mem_link,u,v,w] at t
  have hBC : B ≠ C := by
    intro h
    have t : e v ∈ B.val := by simp [B,mem_link]
    rw [h] at t
    simp [C,mem_link,u,v,w] at t
  refine ⟨⟨A,B,C,P,hAB,hAC,hBC,
    noLeft 0 A (by simp [A,mem_link,u]),
    noLeft 1 B (by simp [B,mem_link,v]),
    noLeft 2 C (by simp [C,mem_link,w]),
    by simp [P, Finset.card_image_of_injective _ hD], ?_⟩⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with z | ⟨k,b⟩
  · right
    fin_cases z <;> simp [A,B,C,mem_link,u,v,w]
  · left
    refine ⟨D k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,?_⟩
    cases b <;> simp [D,mem_link]

namespace Blocks

variable (b : Blocks n m)

private def box (X Y Z W : Set unitInterval) : Set (Die n → unitInterval) :=
  {u | u b.A ∈ X ∧ u b.B ∈ Y ∧ u b.C ∈ Z ∧ ∀ d ∈ b.P, u d ∈ W}

lemma box_meas {X Y Z W : Set unitInterval} (hx : MeasurableSet X)
    (hy : MeasurableSet Y) (hz : MeasurableSet Z) (hw : MeasurableSet W) :
    MeasurableSet (b.box X Y Z W) := by
  exact (hx.preimage (measurable_pi_apply b.A)).inter
    ((hy.preimage (measurable_pi_apply b.B)).inter
      ((hz.preimage (measurable_pi_apply b.C)).inter
        (MeasurableSet.pi b.P.countable_toSet (fun _ _ => hw))))

lemma box_prob (X Y Z W : Set unitInterval) :
    (diceLaw n).real (b.box X Y Z W) =
      volume.real X * (volume.real Y * (volume.real Z * volume.real W ^ m)) := by
  let s := insert b.A (insert b.B (insert b.C b.P))
  let f : Die n → Set unitInterval :=
    fun d => if d = b.A then X else if d = b.B then Y else if d = b.C then Z else W
  have h : ∀ d ∈ b.P, f d = W := by
    intro d hd
    have h1 : d ≠ b.A := by rintro rfl; exact b.hA hd
    have h2 : d ≠ b.B := by rintro rfl; exact b.hB hd
    have h3 : d ≠ b.C := by rintro rfl; exact b.hC hd
    simp [f,h1,h2,h3]
  have heq : b.box X Y Z W = (s : Set (Die n)).pi f := by
    ext u
    simp only [box,Set.mem_ofPred_eq,Set.mem_pi,Finset.mem_coe,s,Finset.forall_mem_insert]
    rw [show f b.A = X by simp [f],show f b.B = Y by simp [f,b.hAB.symm],
      show f b.C = Z by simp [f,b.hAC.symm,b.hBC.symm]]
    have he : (∀ d ∈ b.P, u d ∈ f d) ↔ (∀ d ∈ b.P, u d ∈ W) := by
      apply forall_congr'
      intro d
      apply forall_congr'
      intro hd
      rw [h d hd]
    rw [he]
  have hp : ∏ d ∈ b.P, (volume.real (f d)) = (volume.real W)^m := by
    calc
      _ = ∏ _d ∈ b.P, volume.real W := by
        apply Finset.prod_congr rfl
        intro d hd
        rw [h d hd]
      _ = _ := by rw [Finset.prod_const,b.hcard]
  rw [heq,measureReal_def]
  unfold diceLaw
  rw [Measure.pi_pi_finset, ENNReal.toReal_prod]
  change ∏ d ∈ s, volume.real (f d) = _
  rw [show s = insert b.A (insert b.B (insert b.C b.P)) from rfl,
      Finset.prod_insert (by simp [b.hAB,b.hAC,b.hA]),
      Finset.prod_insert (by simp [b.hBC,b.hB]),Finset.prod_insert b.hC,hp]
  simp [f,b.hAB.symm,b.hAC.symm,b.hBC.symm]

/-- Only restrictions to incident dice occur here. -/
private def accept (x p : unitInterval) (i : Fin n) (r : SeenDie n i → unitInterval) : Prop :=
  ∀ d, ((d.val = b.A ∨ d.val = b.B ∨ d.val = b.C) → r d ≤ x) ∧
    (d.val ∈ b.P → r d ≤ p)

private noncomputable def play (x p : unitInterval) : Profile n := by
  classical
  exact fun i r => if b.accept x p i r then 1 else 0

theorem play_meas (x p : unitInterval) (i : Fin n) : Measurable (b.play x p i) := by
  classical
  apply Measurable.ite _ measurable_const measurable_const
  unfold accept
  simp only [Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.iInter fun d => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun _ => (measurableSet_Iic (a := x)).preimage (measurable_pi_apply d)
  · exact MeasurableSet.iInter fun _ => (measurableSet_Iic (a := p)).preimage (measurable_pi_apply d)

lemma all_heads {x p : unitInterval} {u : Die n → unitInterval}
    (hu : u ∈ b.box (Set.Iic x) (Set.Iic x) (Set.Iic x) (Set.Iic p)) (i : Fin n) :
    b.play x p i (fun d => u d.val) = 1 := by
  classical
  rcases hu with ⟨hA,hB,hC,hP⟩
  change (if b.accept x p i (fun d => u d.val) then (1 : unitInterval) else 0) = 1
  apply if_pos
  intro d
  constructor
  · intro h
    change u d.val ≤ x
    rcases h with h | h | h
    · rw [h]; exact hA
    · rw [h]; exact hB
    · rw [h]; exact hC
  · exact hP d.val

lemma all_tails {x p : unitInterval} {u : Die n → unitInterval}
    (h : (x < u b.A ∧ x < u b.B) ∨ (x < u b.B ∧ x < u b.C) ∨
      (x < u b.A ∧ x < u b.C)) (hP : ∀ d ∈ b.P, p < u d) (i : Fin n) :
    b.play x p i (fun d => u d.val) = 0 := by
  classical
  change (if b.accept x p i (fun d => u d.val) then (1 : unitInterval) else 0) = 0
  apply if_neg
  intro ha
  have a (t : i ∈ b.A.val) : ¬x < u b.A := not_lt.mpr ((ha ⟨b.A,t⟩).1 (.inl rfl))
  have c (t : i ∈ b.B.val) : ¬x < u b.B := not_lt.mpr ((ha ⟨b.B,t⟩).1 (.inr (.inl rfl)))
  have d (t : i ∈ b.C.val) : ¬x < u b.C := not_lt.mpr ((ha ⟨b.C,t⟩).1 (.inr (.inr rfl)))
  rcases b.cover i with ⟨j,hj,hi⟩ | ⟨ha',hb'⟩ | ⟨hb',hc'⟩ | ⟨ha',hc'⟩
  · exact (not_lt.mpr ((ha ⟨j,hi⟩).2 hj)) (hP j hj)
  · exact h.elim (fun k => a ha' k.1) (fun k => k.elim (fun l => c hb' l.1) (fun l => a ha' l.1))
  · exact h.elim (fun k => c hb' k.2) (fun k => k.elim (fun l => c hb' l.1) (fun l => d hc' l.2))
  · exact h.elim (fun k => a ha' k.1) (fun k => k.elim (fun l => d hc' l.2) (fun l => a ha' l.1))

/-- A common probability estimate for the two colours. -/
lemma integral_lower {g : (Die n → unitInterval) → ℝ}
    (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u, g u ≤ 1)
    {s : Set (Die n → unitInterval)} (hs : MeasurableSet s)
    (h : ∀ u ∈ s, g u = 1) :
    (diceLaw n).real s ≤ ∫ u, g u ∂diceLaw n := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have hgi : Integrable g (diceLaw n) := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (hg0 u)]
    exact hg1 u
  rw [← integral_indicator_one hs]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_) hgi
    (Filter.Eventually.of_forall fun u => ?_)
  · by_cases hu : u ∈ s <;> simp [Set.indicator,hu]
  · by_cases hu : u ∈ s
    · simp [Set.indicator,hu,h u hu]
    · simpa [Set.indicator,hu] using hg0 u

lemma meas_eval (x p : unitInterval) (i : Fin n) :
    Measurable (fun u : Die n → unitInterval =>
      (b.play x p i (fun d => u d.val) : ℝ)) :=
  measurable_subtype_coe.comp ((b.play_meas x p i).comp
    (measurable_pi_lambda _ fun d => measurable_pi_apply d.val))

lemma heads_lower (x p : unitInterval) :
    (x:ℝ)^3 * (p:ℝ)^m ≤ probAllHeads (b.play x p) := by
  have h := b.box_meas (measurableSet_Iic (a := x)) (measurableSet_Iic (a := x))
    (measurableSet_Iic (a := x)) (measurableSet_Iic (a := p))
  have hh : (diceLaw n).real (b.box (Set.Iic x) (Set.Iic x) (Set.Iic x) (Set.Iic p))
      ≤ probAllHeads (b.play x p) := by
    unfold probAllHeads
    refine integral_lower (Finset.measurable_prod _ (fun i _ => b.meas_eval x p i)) ?_ ?_ h ?_
    · exact fun u => Finset.prod_nonneg (fun i _ => (b.play x p i (fun d => u d.val)).property.1)
    · exact fun u => Finset.prod_le_one
        (fun i _ => (b.play x p i (fun d => u d.val)).property.1)
        (fun i _ => (b.play x p i (fun d => u d.val)).property.2)
    · intro u hu
      apply Finset.prod_eq_one
      intro i _
      rw [b.all_heads hu i]
      rfl
  rw [b.box_prob] at hh
  simp only [measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal x.property.1,
    ENNReal.toReal_ofReal p.property.1] at hh
  convert hh using 1
  ring

lemma tails_lower (x p : unitInterval) :
    (1-(x:ℝ))^2 * (1+2*(x:ℝ)) * (1-(p:ℝ))^m ≤ probAllTails (b.play x p) := by
  let L := Set.Iic x
  let R := Set.Ioi x
  let Q := Set.Ioi p
  let S := b.box R R Set.univ Q
  let T := b.box L R R Q
  let U := b.box R L R Q
  have hL : MeasurableSet L := measurableSet_Iic
  have hR : MeasurableSet R := measurableSet_Ioi
  have hQ : MeasurableSet Q := measurableSet_Ioi
  have hS : MeasurableSet S := b.box_meas hR hR MeasurableSet.univ hQ
  have hT : MeasurableSet T := b.box_meas hL hR hR hQ
  have hU : MeasurableSet U := b.box_meas hR hL hR hQ
  have hd : Disjoint S (T ∪ U) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨ha,hb,_⟩ (ht | hu)
    · exact (not_lt.mpr (show u b.A ≤ x from ht.1)) ha
    · exact (not_lt.mpr (show u b.B ≤ x from hu.2.1)) hb
  have hd' : Disjoint T U := by
    apply Set.disjoint_left.mpr
    intro u ht hu
    exact (not_lt.mpr (show u b.A ≤ x from ht.1)) hu.1
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have ht : (diceLaw n).real (S ∪ (T ∪ U)) ≤ probAllTails (b.play x p) := by
    unfold probAllTails
    refine integral_lower (Finset.measurable_prod _
      (fun i _ => measurable_const.sub (b.meas_eval x p i))) ?_ ?_ (hS.union (hT.union hU)) ?_
    · exact fun u => Finset.prod_nonneg (fun i _ =>
        sub_nonneg.mpr (b.play x p i (fun d => u d.val)).property.2)
    · exact fun u => Finset.prod_le_one
        (fun i _ => sub_nonneg.mpr (b.play x p i (fun d => u d.val)).property.2)
        (fun i _ => sub_le_self 1 (b.play x p i (fun d => u d.val)).property.1)
    · intro u hu
      apply Finset.prod_eq_one
      intro i _
      have hzero : b.play x p i (fun d => u d.val) = 0 := by
        rcases hu with hs | ht | hu
        · exact b.all_tails (.inl ⟨hs.1,hs.2.1⟩) hs.2.2.2 i
        · exact b.all_tails (.inr (.inl ⟨ht.2.1,ht.2.2.1⟩)) ht.2.2.2 i
        · exact b.all_tails (.inr (.inr ⟨hu.1,hu.2.2.1⟩)) hu.2.2.2 i
      change 1-(b.play x p i (fun d => u d.val) : ℝ) = 1
      rw [hzero]
      change 1-(0:ℝ) = 1
      ring
  rw [measureReal_union hd (hT.union hU), measureReal_union hd' hU] at ht
  unfold S T U L R Q at ht
  rw [b.box_prob,b.box_prob,b.box_prob,probReal_univ] at ht
  simp only [measureReal_def,unitInterval.volume_Iic,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal x.property.1,ENNReal.toReal_ofReal (sub_nonneg.mpr x.property.2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)] at ht
  convert ht using 1
  ring

end Blocks

lemma payoffs_bounded (n : ℕ) :
    BddAbove {v | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      v = min (probAllHeads f) (probAllTails f)} := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  refine ⟨1,?_⟩
  rintro _ ⟨f,_,rfl⟩
  apply le_trans (min_le_left _ _)
  unfold probAllHeads
  calc
    _ ≤ ∫ _u, (1:ℝ) ∂diceLaw n := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
        (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
      · exact Finset.prod_nonneg (fun i _ => (f i (fun d => u d.val)).property.1)
      · exact Finset.prod_le_one (fun i _ => (f i (fun d => u d.val)).property.1)
          (fun i _ => (f i (fun d => u d.val)).property.2)
    _ = 1 := by rw [integral_const,probReal_univ,one_smul]

theorem group_pairs_lower (hn : n = 3 + 2*m) : value n ∈ upperBounds (groupPairsValues m) := by
  obtain ⟨b⟩ := blocks_exist hn
  rintro _ ⟨a,ha,p,hp,rfl⟩
  let x : unitInterval := ⟨1-a,sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  let q : unitInterval := ⟨p,hp⟩
  refine le_trans (b := min (probAllHeads (b.play x q)) (probAllTails (b.play x q)))
    (min_le_min (b.heads_lower x q) ?_)
    (le_csSup (payoffs_bounded n) ⟨b.play x q,b.play_meas x q,rfl⟩)
  have h := b.tails_lower x q
  change (1-(1-a))^2 * (1+2*(1-a)) * (1-p)^m ≤ _ at h
  rw [show (1-(1-a))^2 * (1+2*(1-a)) = 3*a^2-2*a^3 by ring] at h
  exact h

theorem main_lower : ∀ n : ℕ, Odd n → 5 ≤ n →
    value n ∈ upperBounds (groupPairsValues ((n-3)/2)) := by
  rintro n ⟨k,hk⟩ hn
  exact group_pairs_lower (by omega)

/-- The exact outstanding direction is a single universal inequality on profiles. -/
theorem remaining_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ f : Profile n, (∀ i, Measurable (f i)) →
      min (probAllHeads f) (probAllTails f) ≤ headScore ((n-3)/2) r (pairBias r) := by
  let m := (n-3)/2
  have hm : 0 < m := by unfold m; omega
  have hmax : IsGreatest (groupPairsValues m) (headScore m r (pairBias r)) := by
    refine ⟨?_,?_⟩
    · refine ⟨1-r,⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩,
        pairBias r,Set.Ioo_subset_Icc_self (bias_range hr),?_⟩
      rw [show 1-(1-r) = r by ring, show 3*(1-r)^2-2*(1-r)^3 = (1-r)^2*(1+2*r) by ring]
      change headScore ((n-3)/2) r (pairBias r) =
        min (headScore ((n-3)/2) r (pairBias r)) (tailScore ((n-3)/2) r (pairBias r))
      rw [hb,min_self]
    · rintro _ ⟨a,ha,p,hp,rfl⟩
      have h := balanced_dominates hm hr rfl hb
        (x := 1-a) ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ hp
      unfold headScore tailScore at h
      rw [show (1-(1-a))^2*(1+2*(1-a))=3*a^2-2*a^3 by ring] at h
      exact h
  constructor
  · intro hg f hf
    exact (le_csSup (payoffs_bounded n) ⟨f,hf,rfl⟩).trans (hmax.2 hg.1)
  · intro hall
    have hle : value n ≤ headScore m r (pairBias r) := by
      apply csSup_le
      · exact ⟨_,fun _ _ => (0 : unitInterval),fun _ => measurable_const,rfl⟩
      · rintro _ ⟨f,hf,rfl⟩
        exact hall f hf
    have he : value n = headScore m r (pairBias r) :=
      le_antisymm hle (main_lower n hn h5 hmax.1)
    rw [he]
    exact hmax

end Aux

open Aux
open MeasureTheory
namespace BinaryReduction

variable {n : ℕ}
private abbrev I := unitInterval

lemma rect_mix {a b c d : ℝ} (h :
    max (-c) 0 * max (-b) 0 < max a 0 * max d 0) :
    ∃ p : I, 0 < (p : ℝ) * a + (1 - (p : ℝ)) * c ∧
             0 < (p : ℝ) * b + (1 - (p : ℝ)) * d := by
  have hp := lt_of_le_of_lt
    (mul_nonneg (le_max_right (-c) (0:ℝ)) (le_max_right (-b) (0:ℝ))) h
  have ha : 0 < a := by
    by_contra! hn
    rw [max_eq_right hn, zero_mul] at hp
    exact lt_irrefl _ hp
  have hd : 0 < d := by
    by_contra! hn
    rw [max_eq_right hn, mul_zero] at hp
    exact lt_irrefl _ hp
  rw [max_eq_left ha.le,max_eq_left hd.le] at h
  let u := max (-c) 0
  let v := max (-b) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hx : 0 < a + u := by linarith
  have hy : 0 < d + v := by linarith
  have hgap : u / (a+u) < d / (d+v) := by
    rw [div_lt_div_iff₀ hx hy]
    change u * v < a * d at h
    nlinarith
  obtain ⟨p,hpl,hpr⟩ := exists_between hgap
  have hp0 := lt_of_le_of_lt (div_nonneg hu hx.le) hpl
  have hp1 : p < 1 := lt_of_lt_of_le hpr (by rw [div_le_iff₀ hy]; linarith)
  rw [div_lt_iff₀ hx] at hpl
  rw [lt_div_iff₀ hy] at hpr
  refine ⟨⟨p,hp0.le,hp1.le⟩,?_,?_⟩
  · change 0 < p * a + (1-p) * c
    have hm := mul_le_mul_of_nonneg_left (show -c ≤ u from le_max_left _ _) (sub_nonneg.mpr hp1.le)
    nlinarith
  · change 0 < p * b + (1-p) * d
    have hm := mul_le_mul_of_nonneg_left (show -b ≤ v from le_max_left _ _) hp0.le
    nlinarith

lemma max_zero_int {f : I → ℝ} (hf : Integrable f volume) :
    Integrable (fun x => max (f x) 0) volume := by
  have hi := (hf.add hf.norm).const_mul (1/2 : ℝ)
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1/2:ℝ) * (f x + ‖f x‖) = max (f x) 0
  rw [Real.norm_eq_abs]
  rcases le_total 0 (f x) with a|a
  · rw [abs_of_nonneg a,max_eq_left a]; ring
  · rw [abs_of_nonpos a,max_eq_right a]; ring

lemma pos_integrals {f : I → ℝ} (hf : Integrable f volume)
    (h : 0 < ∫ x, f x) :
    (∫ x, max (-f x) 0) < ∫ x, max (f x) 0 := by
  have hdiff : (fun x => max (f x) 0 - max (-f x) 0) = f := by
    funext x
    rcases le_total 0 (f x) with l|l
    · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),sub_zero]
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l),zero_sub,neg_neg]
  apply sub_pos.mp
  have hn : Integrable (fun x => max (-f x) 0) volume := max_zero_int hf.neg
  rw [← integral_sub (max_zero_int hf) hn]
  rwa [hdiff]

theorem two_atoms {f g : I → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {b : ℝ} (h₁ : b < ∫ x, f x) (h₂ : b < ∫ x, g x) :
    ∃ x y p : I, b < (p : ℝ) * f x + (1-(p : ℝ)) * f y ∧
                 b < (p : ℝ) * g x + (1-(p : ℝ)) * g y := by
  let F := fun x => f x - b
  let G := fun x => g x - b
  have hF : Integrable F volume := hf.sub (integrable_const b)
  have hG : Integrable G volume := hg.sub (integrable_const b)
  have pF := pos_integrals hF (by
    unfold F
    rw [integral_sub hf (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₁)
  have pG := pos_integrals hG (by
    unfold G
    rw [integral_sub hg (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₂)
  have negF : 0 ≤ ∫ x, max (-F x) 0 := integral_nonneg fun _ => le_max_right _ _
  have negG : 0 ≤ ∫ x, max (-G x) 0 := integral_nonneg fun _ => le_max_right _ _
  have hex : ∃ x y, max (-F y) 0 * max (-G x) 0 < max (F x) 0 * max (G y) 0 := by
    by_contra! hn
    have bound (x : I) :
        max (F x) 0 * (∫ y, max (G y) 0) ≤ (∫ y, max (-F y) 0) * max (-G x) 0 := by
      rw [← integral_const_mul,← integral_mul_const]
      exact integral_mono ((max_zero_int hG).const_mul _)
        ((max_zero_int hF.neg).mul_const _) (hn x)
    have opp : (∫ x, max (F x) 0) * (∫ x, max (G x) 0) ≤
        (∫ x, max (-F x) 0) * (∫ x, max (-G x) 0) := by
      rw [← integral_mul_const,← integral_const_mul]
      exact integral_mono ((max_zero_int hF).mul_const _)
        ((max_zero_int hG.neg).const_mul _) bound
    exact (not_lt.mpr opp) ((mul_le_mul_of_nonneg_right pF.le negG).trans_lt
      (mul_lt_mul_of_pos_left pG (negF.trans_lt pF)))
  obtain ⟨x,y,hxy⟩ := hex
  obtain ⟨p,hpx,hpy⟩ := rect_mix hxy
  unfold F at hpx
  unfold G at hpy
  exact ⟨x,y,p,by linarith,by linarith⟩

lemma ordered_atoms {f g : I → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {b : ℝ} (h₁ : b < ∫ x, f x) (h₂ : b < ∫ x, g x) :
    ∃ x y p : I, y ≤ x ∧ b < (p : ℝ) * f x + (1-(p : ℝ)) * f y ∧
                 b < (p : ℝ) * g x + (1-(p : ℝ)) * g y := by
  obtain ⟨x,y,p,hx,hy⟩ := two_atoms hf hg h₁ h₂
  rcases le_total y x with h|h
  · exact ⟨x,y,p,h,hx,hy⟩
  · refine ⟨y,x,⟨1-(p:ℝ),sub_nonneg.mpr p.property.2,sub_le_self _ p.property.1⟩,h,?_,?_⟩
    · change b < (1-(p:ℝ)) * f y + (1-(1-(p:ℝ))) * f x
      linarith
    · change b < (1-(p:ℝ)) * g y + (1-(1-(p:ℝ))) * g x
      linarith

private abbrev Ω (n : ℕ) := Die n → unitInterval

lemma prob_law (n : ℕ) : IsProbabilityMeasure (diceLaw n) := by
  unfold diceLaw
  infer_instance

lemma unit_integrable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ := by
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf x).1]
  exact (hf x).2

lemma unit_integral {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (hf x).1, ?_⟩
  calc
    _ ≤ ∫ _x, (1:ℝ) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (hf x).1)
        (integrable_const _) (Filter.Eventually.of_forall fun x => (hf x).2)
    _ = 1 := by rw [integral_const,probReal_univ,one_smul]

lemma unit_sq {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : a^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩

lemma unit_prod {a : Fin n → ℝ} (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, a i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (h i).1,
   Finset.prod_le_one (fun i _ => (h i).1) fun i _ => (h i).2⟩

private def fresh (d : Die n) (z : Ω n × unitInterval) : Ω n :=
  Function.update z.1 d z.2

lemma fresh_meas (d : Die n) : Measurable (fresh d) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e = d
  · subst e
    simpa only [fresh, Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : Ω n × unitInterval → unitInterval))
  · simp only [fresh, Function.update_of_ne he]
    exact (measurable_pi_apply _).comp measurable_fst

lemma fresh_law (d : Die n) :
    Measure.map (fresh d) ((diceLaw n).prod volume) = diceLaw n := by
  symm
  unfold diceLaw
  apply Measure.pi_eq
  intro s hs
  let a : Finset (Die n) := Finset.univ.erase d
  have he : fresh d ⁻¹' (Set.univ.pi s) = ((a : Set (Die n)).pi s) ×ˢ (s d) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies,
      Finset.mem_coe,a,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro h
      exact ⟨fun e hd => by simpa only [fresh,Function.update_of_ne hd] using h e,
        by simpa only [fresh,Function.update_self] using h d⟩
    · rintro ⟨h,hd⟩ e
      by_cases h' : e = d
      · subst e
        simpa only [fresh,Function.update_self] using hd
      · simpa only [fresh,Function.update_of_ne h'] using h e h'
  rw [Measure.map_apply (fresh_meas d) (MeasurableSet.pi (Set.to_countable _) fun i _ => hs i),
    he, Measure.prod_prod, Measure.pi_pi_finset]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ d)

private noncomputable def choose (p x y t : I) : I := if t ≤ p then x else y

lemma choose_meas (p x y : I) : Measurable (choose p x y) :=
  Measurable.ite (measurableSet_Iic (a := p)) measurable_const measurable_const

lemma choose_integral (p x y : I) (f : I → ℝ) :
    (∫ t, f (choose p x y t)) = (p : ℝ) * f x + (1-(p : ℝ)) * f y := by
  have ht : (fun t => f (choose p x y t)) =
      fun t => (Set.Iic p).indicator (fun _ => f x) t +
        (Set.Ioi p).indicator (fun _ => f y) t := by
    funext t
    by_cases h : t ≤ p
    · simp [choose,Set.indicator,h,not_lt.mpr h]
    · simp [choose,Set.indicator,h,lt_of_not_ge h]
  rw [ht, integral_add ((integrable_const _).indicator measurableSet_Iic)
        ((integrable_const _).indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      setIntegral_const, setIntegral_const]
  simp only [smul_eq_mul,measureReal_def,unitInterval.volume_Iic,
    unitInterval.volume_Ioi, ENNReal.toReal_ofReal p.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]

private noncomputable def slice (d : Die n) (f : Ω n → ℝ) (s : I) : ℝ :=
  ∫ u, f (fresh d (u,s)) ∂diceLaw n

lemma slice_int (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) : Integrable (slice d f) volume := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hi : Integrable (fun z => f (fresh d z)) ((diceLaw n).prod volume) :=
    unit_integrable (h.comp (fresh_meas d)) fun z => hf _
  exact hi.integral_prod_right

lemma slice_mean (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) :
    (∫ u, f u ∂diceLaw n) = ∫ s, slice d f s := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hi : Integrable (fun z => f (fresh d z)) ((diceLaw n).prod volume) :=
    unit_integrable (h.comp (fresh_meas d)) fun z => hf _
  have he := integral_map (μ := (diceLaw n).prod volume)
    (fresh_meas d).aemeasurable h.aestronglyMeasurable
  rw [fresh_law] at he
  exact he.trans (integral_prod_symm _ hi)

private def withDie (d : Die n) (r : I → I) (u : Ω n) : Ω n :=
  Function.update u d (r (u d))

lemma withDie_meas (d : Die n) {r : I → I} (hr : Measurable r) :
    Measurable (withDie d r) :=
  (fresh_meas d).comp (measurable_id.prodMk (hr.comp (measurable_pi_apply d)))

lemma slice_choose (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) (p x y : I) :
    (∫ u, f (withDie d (choose p x y) u) ∂diceLaw n) =
      (p : ℝ) * slice d f x + (1 - (p : ℝ)) * slice d f y := by
  have he := slice_mean d (h.comp (withDie_meas d (choose_meas p x y))) (fun _ => hf _)
  have hh (t : I) : slice d (f ∘ withDie d (choose p x y)) t =
      slice d f (choose p x y t) := by
    simp only [slice,Function.comp_apply,withDie,fresh,Function.update_self,Function.update_idem]
  exact he.trans ((integral_congr_ae (Filter.Eventually.of_forall hh)).trans
    (choose_integral p x y (slice d f)))

private abbrev Change (n : ℕ) := Die n → I → I
private def reindex (a : Change n) (u : Ω n) : Ω n := fun e => a e (u e)

lemma reindex_meas {a : Change n} (ha : ∀ d, Measurable (a d)) :
    Measurable (reindex a) :=
  measurable_pi_lambda _ fun e => (ha e).comp (measurable_pi_apply _)

lemma reindex_step (a : Change n) (d : Die n) (p x y : I) :
    reindex (Function.update a d (choose p (a d x) (a d y))) =
      reindex a ∘ withDie d (choose p x y) := by
  funext u e
  by_cases he : e = d
  · subst e
    by_cases h : u d ≤ p <;> simp [reindex,withDie,choose,h]
  · simp [reindex,withDie,Function.update_of_ne he]

theorem compress (S : Finset (Die n)) {f g : Ω n → ℝ} {b : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (rf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) (rg : ∀ u, g u ∈ Set.Icc (0:ℝ) 1)
    (h₁ : b < ∫ u, f u ∂diceLaw n) (h₂ : b < ∫ u, g u ∂diceLaw n) :
    ∃ a : Change n, (∀ d, Measurable (a d)) ∧
      (∀ d ∈ S, ∃ p x y, y ≤ x ∧ a d = choose p x y) ∧
      (∀ d ∉ S, a d = id) ∧
      (b < ∫ u, f (reindex a u) ∂diceLaw n) ∧
      (b < ∫ u, g (reindex a u) ∂diceLaw n) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => id,fun _ => measurable_id,by simp,fun _ _ => rfl,h₁,h₂⟩
  | @insert d S hd ih =>
    obtain ⟨a,ha,hs,hid,hf',hg'⟩ := ih
    have mf := hf.comp (reindex_meas ha)
    have mg := hg.comp (reindex_meas ha)
    have sf := slice_mean d mf (fun _ => rf _)
    have sg := slice_mean d mg (fun _ => rg _)
    obtain ⟨x,y,p,hord,hx,hy⟩ := ordered_atoms
      (slice_int d mf (fun _ => rf _)) (slice_int d mg (fun _ => rg _))
      (hf'.trans_eq sf) (hg'.trans_eq sg)
    refine ⟨Function.update a d (choose p (a d x) (a d y)),?_,?_,?_,?_,?_⟩
    · intro e
      by_cases he : e = d
      · subst e
        rw [Function.update_self]
        exact choose_meas _ _ _
      · rw [Function.update_of_ne he]
        exact ha e
    · intro e he
      rcases Finset.mem_insert.mp he with heq|hh
      · subst e
        refine ⟨p,a d x,a d y,?_,Function.update_self ..⟩
        rw [hid d hd]
        exact hord
      · have hne : e ≠ d := by rintro rfl; exact hd hh
        rw [Function.update_of_ne hne]
        exact hs e hh
    · intro e he
      rw [Finset.mem_insert,not_or] at he
      rw [Function.update_of_ne he.1]
      exact hid e he.2
    · rw [reindex_step]
      exact hx.trans_eq (slice_choose d mf (fun _ => rf _) p x y).symm
    · rw [reindex_step]
      exact hy.trans_eq (slice_choose d mg (fun _ => rg _) p x y).symm

private abbrev Table (n : ℕ) := (i : Fin n) → (SeenDie n i → Bool) → I

private noncomputable def bprofile (p : Die n → I) (t : Table n) : Profile n :=
  fun i z => t i (fun d => if z d ≤ p d.1 then true else false)

lemma bprofile_meas (p : Die n → I) (t : Table n) (i : Fin n) :
    Measurable (bprofile p t i) := by
  have hm : Measurable (t i) := measurable_of_finite _
  refine hm.comp (measurable_pi_lambda _ fun d => ?_)
  exact Measurable.ite ((measurableSet_Iic (a := p d.1)).preimage
    (measurable_pi_apply d)) measurable_const measurable_const

theorem binary_witness {b : ℝ} (f : Profile n) (hf : ∀ i, Measurable (f i))
    (h : b < min (probAllHeads f) (probAllTails f)) :
    ∃ (p : Die n → I) (t : Table n),
      b < min (probAllHeads (bprofile p t)) (probAllTails (bprofile p t)) := by
  let F := fun i (u : Ω n) => ((f i fun d => u d.1 : I) : ℝ)
  have hm (i) : Measurable (F i) := measurable_subtype_coe.comp
    ((hf i).comp (measurable_pi_lambda _ fun d => measurable_pi_apply d.val))
  have hr (i u) : F i u ∈ Set.Icc (0:ℝ) 1 := (f i _).property
  obtain ⟨a,_,hs,_,hH,hT⟩ := compress Finset.univ
    (f := fun u => ∏ i, F i u) (g := fun u => ∏ i, (1 - F i u))
    (Finset.measurable_prod _ (fun i _ => hm i))
    (Finset.measurable_prod _ (fun i _ => measurable_const.sub (hm i)))
    (fun u => unit_prod (fun i => hr i u))
    (fun u => unit_prod (fun i =>
      ⟨sub_nonneg.mpr (hr i u).2,sub_le_self _ (hr i u).1⟩))
    (lt_min_iff.mp h).1 (lt_min_iff.mp h).2
  choose p x y hxy hh using fun d => hs d (Finset.mem_univ d)
  let t : Table n := fun i z => f i (fun d => if z d then x d.1 else y d.1)
  have eq (i) (u : Ω n) :
      bprofile p t i (fun d => u d.1) = f i (fun d => reindex a u d.1) := by
    unfold bprofile t
    congr 1
    funext d
    by_cases hd : u d.val ≤ p d.val <;> simp [reindex,hh,choose,hd]
  refine ⟨p,t,lt_min_iff.mpr ⟨?_,?_⟩⟩
  · unfold probAllHeads
    simp only [eq]
    exact hH
  · unfold probAllTails
    simp only [eq]
    exact hT

theorem binary_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n),
      min (probAllHeads (bprofile p t)) (probAllTails (bprofile p t)) ≤
        headScore ((n-3)/2) r (pairBias r) := by
  rw [remaining_iff hn h5 hr hb]
  constructor
  · exact fun h p t => h _ (bprofile_meas p t)
  · intro h f hf
    by_contra! hg
    obtain ⟨p,t,hpt⟩ := binary_witness f hf hg
    exact (not_lt.mpr (h p t)) hpt

end BinaryReduction
namespace BinaryReduction
open MeasureTheory
variable {n : ℕ}

private abbrev Outcome (n : ℕ) := Die n → Bool

private noncomputable def bits (p : Die n → I) (u : Ω n) : Outcome n :=
  fun d => if u d ≤ p d then true else false

private noncomputable def mass (p : Die n → I) (z : Outcome n) : ℝ :=
  ∏ d, if z d then (p d : ℝ) else 1 - (p d : ℝ)

private def cells (p : Die n → I) (z : Outcome n) (d : Die n) : Set I :=
  if z d then Set.Iic (p d) else Set.Ioi (p d)

private lemma atom_eq (p : Die n → I) (z : Outcome n) :
    {u | bits p u = z} = Set.univ.pi (cells p z) := by
  ext u
  simp only [Set.mem_ofPred_eq,funext_iff,Set.mem_pi,Set.mem_univ,true_implies]
  apply forall_congr'
  intro d
  cases he : z d <;> simp [bits,cells,he]

private lemma atom_meas (p : Die n → I) (z : Outcome n) :
    MeasurableSet {u | bits p u = z} := by
  rw [atom_eq]
  apply MeasurableSet.pi (Set.to_countable _)
  intro d _
  unfold cells
  split
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

theorem atom_mass (p : Die n → I) (z : Outcome n) :
    (diceLaw n).real {u | bits p u = z} = mass p z := by
  rw [atom_eq,measureReal_def]
  unfold diceLaw mass
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun d _ => ?_
  cases h : z d <;> simp [cells,h,unitInterval.volume_Iic,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (p d).property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p d).property.2)]

lemma finite_integral (p : Die n → I) (F : Outcome n → ℝ) :
    (∫ u, F (bits p u) ∂diceLaw n) = ∑ z, mass p z * F z := by
  classical
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have eq : (fun u => F (bits p u)) = fun u =>
      ∑ z : Outcome n, {x | bits p x = z}.indicator (fun _ => F z) u := by
    funext u
    simp [Set.indicator]
  rw [eq,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [integral_indicator (atom_meas p z),setIntegral_const,smul_eq_mul,atom_mass]
  · intro z _
    exact (integrable_const _).indicator (atom_meas p z)

private noncomputable def headPoly (p : Die n → I) (t : Table n) : ℝ :=
  ∑ z : Outcome n, mass p z * ∏ i, (t i (fun d => z d.1) : ℝ)

private noncomputable def tailPoly (p : Die n → I) (t : Table n) : ℝ :=
  ∑ z : Outcome n, mass p z * ∏ i, (1 - (t i (fun d => z d.1) : ℝ))

lemma head_eq (p : Die n → I) (t : Table n) :
    probAllHeads (bprofile p t) = headPoly p t :=
  finite_integral p (fun z => ∏ i, (t i (fun d => z d.1) : ℝ))

lemma tail_eq (p : Die n → I) (t : Table n) :
    probAllTails (bprofile p t) = tailPoly p t :=
  finite_integral p (fun z => ∏ i, (1 - (t i (fun d => z d.1) : ℝ)))

theorem polynomial_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n), min (headPoly p t) (tailPoly p t) ≤
        headScore ((n-3)/2) r (pairBias r) := by
  simpa only [head_eq,tail_eq] using binary_iff hn h5 hr hb

private abbrev Param (n : ℕ) := (Die n → I) × Table n
private noncomputable def score (z : Param n) : ℝ := min (headPoly z.1 z.2) (tailPoly z.1 z.2)

lemma mass_cont (z : Outcome n) :
    Continuous (fun x : Param n => mass x.1 z) := by
  unfold mass
  refine continuous_finsetProd _ fun d _ => ?_
  have hc : Continuous (fun x : Param n => (x.1 d : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply d).comp continuous_fst)
  by_cases hz : z d = true
  · simp only [if_pos hz]
    exact hc
  · simp only [if_neg hz]
    exact continuous_const.sub hc

lemma response_cont (i : Fin n) (z : Outcome n) :
    Continuous (fun x : Param n => (x.2 i (fun d => z d.1) : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply _).comp
    ((continuous_apply i).comp continuous_snd))

lemma score_cont : Continuous (score (n:=n)) := by
  unfold score headPoly tailPoly
  apply Continuous.min
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => response_cont i z
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (response_cont i z)

theorem value_attained (n : ℕ) :
    IsGreatest (Set.range (score (n:=n))) (value n) := by
  have hn : (Set.univ : Set (Param n)).Nonempty :=
    ⟨(fun _ => 0,fun _ _ => 0),Set.mem_univ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn hn score_cont.continuousOn
  have top (y : Param n) : score y ≤ score x := hx (Set.mem_univ y)
  have hu : value n ≤ score x := by
    apply csSup_le
    · exact ⟨_,fun _ _ => (0 : I),fun _ => measurable_const,rfl⟩
    · rintro _ ⟨f,hf,rfl⟩
      by_contra! h
      obtain ⟨p,t,hpt⟩ := binary_witness f hf h
      rw [head_eq,tail_eq] at hpt
      exact (not_lt.mpr (top (p,t))) hpt
  have hl : score x ≤ value n := by
    apply le_csSup (payoffs_bounded n)
    exact ⟨bprofile x.1 x.2, bprofile_meas _ _,by rw [head_eq,tail_eq]; exact rfl⟩
  rw [le_antisymm hu hl]
  refine ⟨⟨x,rfl⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  exact top y

end BinaryReduction

namespace BinaryReduction
open MeasureTheory
variable {n : ℕ}

private abbrev Global (n : ℕ) := Fin n → Ω n → I
private def Visible (q : Global n) : Prop :=
  ∀ i u v, (∀ d : Die n, i ∈ d.val → u d = v d) → q i u = q i v

private def IncOn (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ i u v, u ≤ v → (∀ d ∉ S, u d = v d) → q i u ≤ q i v

private def PureOn (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ d ∈ S, ∀ i ∈ d.val, ∀ u, q i u = 0 ∨ q i u = 1

private noncomputable def ave (d : Die n) (q : Ω n → I) (u : Ω n) : ℝ :=
  ∫ t, (q (fresh d (u,t)) : ℝ)

private noncomputable def sorted (d : Die n) (q : Global n) : Global n :=
  fun i u => if i ∈ d.val then
    if 1 - ave d (q i) u < (u d : ℝ) then 1 else 0
  else q i u

lemma ave_meas (d : Die n) {q : Ω n → I} (h : Measurable q) :
    Measurable (ave d q) :=
  (measurable_subtype_coe.comp (h.comp (fresh_meas d))).stronglyMeasurable.integral_prod_right'.measurable

lemma ave_bounds (d : Die n) (q : Ω n → I) (u : Ω n) :
    ave d q u ∈ Set.Icc (0:ℝ) 1 :=
  unit_integral fun _ => (q _).property

lemma sorted_meas (d : Die n) {q : Global n} (h : ∀ i, Measurable (q i)) :
    ∀ i, Measurable (sorted d q i) := by
  intro i
  change Measurable (fun u : Ω n => if i ∈ d.val then
    if 1 - ave d (q i) u < (u d : ℝ) then (1 : I) else 0 else q i u)
  by_cases hi : i ∈ d.val
  · simp only [if_pos hi]
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (measurable_const.sub (ave_meas d (h i)))
      (measurable_subtype_coe.comp (measurable_pi_apply d))
  · simpa only [if_neg hi] using h i

lemma sorted_visible (d : Die n) {q : Global n} (h : Visible q) :
    Visible (sorted d q) := by
  intro i u v huv
  by_cases hi : i ∈ d.val
  · have he : ave d (q i) u = ave d (q i) v := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      refine congrArg Subtype.val (h i _ _ ?_)
      intro e he
      by_cases hh : e = d
      · subst e
        simp [fresh]
      · simp [fresh,Function.update_of_ne hh,huv e he]
    simp only [sorted,if_pos hi,he,huv d hi]
  · simpa only [sorted,if_neg hi] using h i u v huv

lemma sorted_pure {S : Finset (Die n)} (d : Die n) {q : Global n} (h : PureOn S q) :
    PureOn (insert d S) (sorted d q) := by
  intro e he i hi u
  by_cases h' : i ∈ d.val
  · simp only [sorted,if_pos h']
    split <;> simp
  · have he' : e ∈ S := (Finset.mem_insert.mp he).resolve_left (by rintro rfl; exact h' hi)
    simpa only [sorted,if_neg h'] using h e he' i hi u

lemma sorted_inc {S : Finset (Die n)} (d : Die n) {q : Global n}
    (hv : Visible q) (h : IncOn S q) (hm : ∀ i, Measurable (q i)) :
    IncOn (insert d S) (sorted d q) := by
  intro i u v huv hfix
  have hupdate (t : I) : q i (fresh d (u,t)) ≤ q i (fresh d (v,t)) := by
    apply h
    · intro e
      by_cases he : e = d
      · subst e; simp [fresh]
      · simpa only [fresh,Function.update_of_ne he] using huv e
    · intro e he
      by_cases hne : e = d
      · subst e; simp [fresh]
      · simpa only [fresh,Function.update_of_ne hne] using hfix e (by simp [hne,he])
  by_cases hi : i ∈ d.val
  · have hav : ave d (q i) u ≤ ave d (q i) v := by
      have hint (w : Ω n) :
          Integrable (fun t => (q i (fresh d (w,t)) : ℝ)) volume :=
        unit_integrable (measurable_subtype_coe.comp ((hm i).comp (measurable_update w)))
          (fun _ => (q i _).property)
      exact integral_mono (hint u) (hint v) (fun t => hupdate t)
    have hdu : (u d : ℝ) ≤ (v d : ℝ) := huv d
    simp only [sorted,if_pos hi]
    by_cases hh : 1 - ave d (q i) u < (u d : ℝ)
    · rw [if_pos hh,if_pos (show 1 - ave d (q i) v < (v d : ℝ) by linarith)]
    · rw [if_neg hh]
      split <;> simp
  · simp only [sorted,if_neg hi]
    have same (w : Ω n) : q i (fresh d (w,0)) = q i w := by
      apply hv
      intro e he
      have hne : e ≠ d := by rintro rfl; exact hi he
      simp [fresh,hne]
    simpa only [same] using hupdate 0

private noncomputable def face (s : Bool) (a : I) : ℝ := if s then (a:ℝ) else 1-(a:ℝ)

lemma face_range (s : Bool) (a : I) : face s a ∈ Set.Icc (0:ℝ) 1 := by
  cases s
  · exact ⟨sub_nonneg.mpr a.property.2,sub_le_self _ a.property.1⟩
  · exact a.property

lemma face_meas (s : Bool) : Measurable (face s) := by
  cases s
  · exact measurable_const.sub measurable_subtype_coe
  · exact measurable_subtype_coe

private noncomputable def stepAt (r t : I) : I := if r < t then 1 else 0

lemma step_mean (r : I) : (∫ t, (stepAt r t : ℝ)) = 1-(r:ℝ) := by
  have he : (fun t => (stepAt r t : ℝ)) = (Set.Ioi r).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases h : r < t <;> simp [stepAt,Set.indicator,h]
  rw [he, integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one]
  simp only [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr r.property.2)]

lemma step_meas (r : I) : Measurable (stepAt r) :=
  Measurable.ite (measurableSet_Ioi (a:=r)) measurable_const measurable_const

lemma faces_step (s : Bool) (r : I) (f : I → I) (hf : Measurable f)
    (he : (∫ t, (f t : ℝ)) = 1-(r:ℝ)) :
    (∫ t, face s (f t)) = ∫ t, face s (stepAt r t) := by
  cases s
  · change (∫ t, 1-(f t : ℝ)) = ∫ t, 1-(stepAt r t : ℝ)
    have i₁ : Integrable (fun t => (f t : ℝ)) volume :=
      unit_integrable (measurable_subtype_coe.comp hf) (fun t => (f t).property)
    have i₂ : Integrable (fun t => (stepAt r t : ℝ)) volume :=
      unit_integrable (measurable_subtype_coe.comp (step_meas r)) (fun t => (stepAt r t).property)
    rw [integral_sub (integrable_const 1) i₁,integral_sub (integrable_const 1) i₂,step_mean,he]
  · exact he.trans (step_mean r).symm

lemma step_pair (s : Bool) (r q : I) (f g : I → I) (hf : Measurable f) (hg : Measurable g)
    (he : (∫ t, (f t : ℝ)) = 1-(r:ℝ)) (hk : (∫ t, (g t : ℝ)) = 1-(q:ℝ)) :
    (∫ t, face s (f t) * face s (g t)) ≤
      ∫ t, face s (stepAt r t) * face s (stepAt q t) := by
  have hi : Integrable (fun t => face s (f t) * face s (g t)) volume :=
    unit_integrable (((face_meas s).comp hf).mul ((face_meas s).comp hg)) (fun t =>
      ⟨mul_nonneg (face_range _ _).1 (face_range _ _).1,
       mul_le_one₀ (face_range _ _).2 (face_range _ _).1 (face_range _ _).2⟩)
  have h1 : (∫ t, face s (f t) * face s (g t)) ≤ ∫ t, face s (stepAt r t) := by
    rw [← faces_step s r f hf he]
    exact integral_mono hi (unit_integrable ((face_meas s).comp hf) (fun _ => face_range _ _))
      fun t => mul_le_of_le_one_right (face_range s (f t)).1 (face_range s (g t)).2
  have h2 : (∫ t, face s (f t) * face s (g t)) ≤ ∫ t, face s (stepAt q t) := by
    rw [← faces_step s q g hg hk]
    exact integral_mono hi (unit_integrable ((face_meas s).comp hg) (fun _ => face_range _ _))
      fun t => mul_le_of_le_one_left (face_range s (g t)).1 (face_range s (f t)).2
  rcases le_total r q with hrq|hqr
  · have hh (t : I) : face s (stepAt r t) * face s (stepAt q t) =
        face s (stepAt (if s then q else r) t) := by
      by_cases h : q < t
      · cases s <;> simp [face,stepAt,h,hrq.trans_lt h]
      · cases s <;> by_cases u : r < t <;> simp [face,stepAt,h,u]
    simp_rw [hh]
    cases s
    · exact h1
    · exact h2
  · have hh (t : I) : face s (stepAt r t) * face s (stepAt q t) =
        face s (stepAt (if s then r else q) t) := by
      by_cases h : r < t
      · cases s <;> simp [face,stepAt,h,hqr.trans_lt h]
      · cases s <;> by_cases u : q < t <;> simp [face,stepAt,h,u]
    simp_rw [hh]
    cases s
    · exact h2
    · exact h1

private lemma resample (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂diceLaw n) = ∫ x, (∫ y, f (fresh d (x,y))) ∂diceLaw n := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hi : Integrable (fun z => f (fresh d z)) ((diceLaw n).prod volume) :=
    unit_integrable (h.comp (fresh_meas d)) fun z => hf _
  have he := integral_map (μ := (diceLaw n).prod volume)
    (fresh_meas d).aemeasurable h.aestronglyMeasurable
  rw [fresh_law] at he
  exact he.trans (integral_prod _ hi)

private lemma split_two {i j : Fin n} (hne : i ≠ j) (v : Fin n → ℝ) :
    (∏ a, v a) = (v i * v j) * ∏ a ∈ (Finset.univ.erase i).erase j, v a := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  rw [mul_assoc,Finset.mul_prod_erase _ _ hj,Finset.mul_prod_erase _ _ (Finset.mem_univ _)]

private noncomputable def cutoff (d : Die n) (q : Ω n → I) (u : Ω n) : I :=
  ⟨1 - ave d q u,sub_nonneg.mpr (ave_bounds d q u).2,sub_le_self _ (ave_bounds d q u).1⟩

lemma sorted_formula (d : Die n) (q : Global n) (u : Ω n) (a : Fin n)
    (ha : a ∈ d.val) (t : I) :
    sorted d q a (fresh d (u,t)) = stepAt (cutoff d (q a) u) t := by
  have he : ave d (q a) (fresh d (u,t)) = ave d (q a) u := by
    simp only [ave,fresh,Function.update_idem]
  simp only [sorted,if_pos ha,he,stepAt]
  simp only [fresh,Function.update_self]
  rfl

lemma sorted_comparison (d : Die n) {q : Global n}
    (hm : ∀ i, Measurable (q i)) (hv : Visible q) (s : Bool) (u : Ω n) :
    (∫ t, ∏ i, face s (q i (fresh d (u,t)))) ≤
      ∫ t, ∏ i, face s (sorted d q i (fresh d (u,t))) := by
  obtain ⟨i,j,hne,hd⟩ := Finset.card_eq_two.mp d.property
  have ide : i ∈ d.val := by simp [hd]
  have jde : j ∈ d.val := by simp [hd]
  let rest := (Finset.univ.erase i).erase j
  have hout (a : Fin n) (ha : a ∈ rest) : a ∉ d.val := by
    rw [hd]
    simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true] at ha
    simp [ha.1,ha.2]
  have hfix (a : Fin n) (ha : a ∈ rest) (t : I) :
      q a (fresh d (u,t)) = q a u := by
    apply hv
    intro e he
    have hh : e ≠ d := by rintro rfl; exact hout a ha he
    simp [fresh,hh]
  have hprod (t : I) : (∏ a, face s (q a (fresh d (u,t)))) =
      (face s (q i (fresh d (u,t))) * face s (q j (fresh d (u,t)))) *
        ∏ a ∈ rest, face s (q a u) := by
    rw [split_two hne]
    congr 1
    exact Finset.prod_congr rfl fun a ha => congrArg (face s) (hfix a ha t)
  have hnew (t : I) : (∏ a, face s (sorted d q a (fresh d (u,t)))) =
      (face s (stepAt (cutoff d (q i) u) t) * face s (stepAt (cutoff d (q j) u) t)) *
        ∏ a ∈ rest, face s (q a u) := by
    rw [split_two hne,sorted_formula d q u i ide,sorted_formula d q u j jde]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    simp only [sorted,if_neg (hout a ha),hfix a ha t]
  simp_rw [hprod,hnew]
  rw [integral_mul_const,integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun a _ => (face_range s (q a u)).1)
  exact step_pair s _ _ (fun t => q i (fresh d (u,t))) (fun t => q j (fresh d (u,t)))
    ((hm i).comp (measurable_update u)) ((hm j).comp (measurable_update u))
    (by simp only [cutoff,sub_sub_cancel]; rfl) (by simp only [cutoff,sub_sub_cancel]; rfl)

private noncomputable def eventValue (s : Bool) (q : Global n) : ℝ :=
  ∫ u, ∏ i, face s (q i u) ∂diceLaw n

lemma sorted_gain (d : Die n) {q : Global n}
    (hm : ∀ i, Measurable (q i)) (hv : Visible q) (s : Bool) :
    eventValue s q ≤ eventValue s (sorted d q) := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have aux (r : Global n) (h : ∀ i, Measurable (r i)) :
      eventValue s r = ∫ u, (∫ t, ∏ i, face s (r i (fresh d (u,t)))) ∂diceLaw n ∧
      Integrable (fun u => ∫ t, ∏ i, face s (r i (fresh d (u,t)))) (diceLaw n) := by
    have hfm : Measurable (fun u => ∏ i, face s (r i u)) :=
      Finset.measurable_prod _ fun i _ => (face_meas s).comp (h i)
    have hfb (u) : (∏ i, face s (r i u)) ∈ Set.Icc (0:ℝ) 1 :=
      unit_prod (fun i => face_range _ _)
    refine ⟨resample d hfm hfb,?_⟩
    exact unit_integrable
      ((hfm.comp (fresh_meas d)).stronglyMeasurable.integral_prod_right'.measurable)
      (fun u => unit_integral fun _ => hfb _)
  obtain ⟨e₁,i₁⟩ := aux q hm
  obtain ⟨e₂,i₂⟩ := aux _ (sorted_meas d hm)
  rw [e₁,e₂]
  exact integral_mono i₁ i₂ (sorted_comparison d hm hv s)

theorem sort_all (S : Finset (Die n)) (q : Global n)
    (hm : ∀ i, Measurable (q i)) (hv : Visible q) :
    ∃ r : Global n, (∀ i, Measurable (r i)) ∧ Visible r ∧ IncOn S r ∧
      PureOn S r ∧ (∀ s, eventValue s q ≤ eventValue s r) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨q,hm,hv,?_,by simp [PureOn],fun _ => le_rfl⟩
    intro i u v _ h
    have he : u = v := funext fun d => h d (Finset.notMem_empty _)
    rw [he]
  | @insert d S _ ih =>
    obtain ⟨r,hr,hv',hs,hp,hg⟩ := ih
    exact ⟨sorted d r,sorted_meas d hr,sorted_visible d hv',sorted_inc d hv' hs hr,
      sorted_pure d hp,fun s => (hg s).trans (sorted_gain d hr hv' s)⟩

end BinaryReduction

namespace BinaryReduction
open MeasureTheory
variable {n : ℕ}

private def Admissible (t : Table n) : Prop :=
  (∀ i, Monotone (t i)) ∧ (∀ i w, t i w = 0 ∨ t i w = 1)

private noncomputable def fill (i : Fin n) (x y : Ω n) (z : SeenDie n i → Bool) : Ω n :=
  fun d => if h : i ∈ d.val then if z ⟨d,h⟩ then x d else y d else 0

lemma fill_mono (i : Fin n) {x y : Ω n} (h : y ≤ x) :
    Monotone (fill i x y) := by
  intro z w hzw d
  by_cases h' : i ∈ d.val
  · simp only [fill,dif_pos h']
    have hu := hzw ⟨d,h'⟩
    cases hz : z ⟨d,h'⟩ <;> cases hw : w ⟨d,h'⟩ <;>
      simp [hz,hw,h d] at hu ⊢
    exact False.elim ((by decide : ¬ (true ≤ false)) hu)
  · simp [fill,h']

lemma pure_all (hn : 2 ≤ n) {q : Global n} (hp : PureOn Finset.univ q)
    (i : Fin n) (u : Ω n) : q i u = 0 ∨ q i u = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  let d : Die n := ⟨{i,j},by simp [hj.symm]⟩
  exact hp d (Finset.mem_univ d) i (by simp [d]) u

theorem pure_witness {b : ℝ} (hn : 2 ≤ n) (f : Profile n)
    (hf : ∀ i, Measurable (f i)) (h : b < min (probAllHeads f) (probAllTails f)) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ b < min (headPoly p t) (tailPoly p t) := by
  let q : Global n := fun i u => f i (fun d => u d.1)
  have hq (i) : Measurable (q i) :=
    (hf i).comp (measurable_pi_lambda _ fun d => measurable_pi_apply d.val)
  have hv : Visible q := by
    intro i u v huv
    have e : (fun d : SeenDie n i => u d.val) = (fun d => v d.val) :=
      funext fun d => huv d.val d.property
    exact congrArg (f i) e
  obtain ⟨r,hr,vr,ir,pr,gain⟩ := sort_all Finset.univ q hq hv
  have hH : b < eventValue true r := (lt_min_iff.mp h).1.trans_le (gain true)
  have hT : b < eventValue false r := (lt_min_iff.mp h).2.trans_le (gain false)
  obtain ⟨a,_,hs,_,hH',hT'⟩ := compress Finset.univ
    (f := fun u => ∏ i, face true (r i u)) (g := fun u => ∏ i, face false (r i u))
    (Finset.measurable_prod _ fun i _ => (face_meas true).comp (hr i))
    (Finset.measurable_prod _ fun i _ => (face_meas false).comp (hr i))
    (fun u => unit_prod fun i => face_range true (r i u))
    (fun u => unit_prod fun i => face_range false (r i u)) hH hT
  choose p x y hxy hh using fun d => hs d (Finset.mem_univ d)
  let t : Table n := fun i z => r i (fill i x y z)
  have had : Admissible t :=
    ⟨fun i _ _ hz => ir i _ _ (fill_mono i hxy hz) (by simp),
      fun i _ => pure_all hn pr i _⟩
  have eq (i) (u : Ω n) :
      bprofile p t i (fun d => u d.1) = r i (reindex a u) := by
    apply vr
    intro d hd
    by_cases he : u d ≤ p d <;> simp [fill,hd,reindex,hh,choose,he]
  refine ⟨p,t,had,?_⟩
  rw [← head_eq,← tail_eq]
  unfold probAllHeads probAllTails
  simp only [eq]
  exact lt_min_iff.mpr ⟨hH',hT'⟩

theorem monotone_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n), Admissible t → min (headPoly p t) (tailPoly p t) ≤
        headScore ((n-3)/2) r (pairBias r) := by
  constructor
  · intro h p t _
    exact (polynomial_iff hn h5 hr hb).mp h p t
  · intro h
    rw [remaining_iff hn h5 hr hb]
    intro f hf
    by_contra! hh
    obtain ⟨p,t,had,hpt⟩ := pure_witness (by omega) f hf hh
    exact (not_lt.mpr (h p t had)) hpt

end BinaryReduction
namespace BinaryReduction.Rigidity
variable {n : ℕ}
noncomputable section
private def prob (x : I) (b : Bool) : ℝ := if b then (x : ℝ) else 1 - (x : ℝ)
lemma prob_nonneg (x : I) (b : Bool) : 0 ≤ prob x b := by
  cases b
  · exact sub_nonneg.mpr x.property.2
  · exact x.property.1
lemma mass_good (p : Die n → I) (z : Outcome n) : 0 ≤ mass p z :=
  Finset.prod_nonneg fun _ _ => prob_nonneg _ _
private def avg (p : Die n → I) (g : Outcome n → ℝ) : ℝ :=
  ∑ z, mass p z * g z

lemma avg_nonneg {g : Outcome n → ℝ} (hg : ∀ z, 0 ≤ g z) (p : Die n → I) :
    0 ≤ avg p g := Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z) (hg z)

end
end BinaryReduction.Rigidity

/-! A signed test for removing two players. The two rows may randomize
privately, so disagreement is computed after conditional randomization. -/
namespace SignedPair
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}

private def row (t : Table n) (i : Fin n) (z : Outcome n) : ℝ :=
  (t i fun d => z d.val : I)

private def unanimous (t : Table n) (S : Finset (Fin n)) (b : Bool) (z : Outcome n) :=
  ∏ i ∈ S, face b (t i fun d => z d.val)

private def col (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :=
  avg p (unanimous t S b)

private def spin (x : ℝ) := 2*x-1
private def disagree (x y : ℝ) := x*(1-y)+(1-x)*y

private def drift (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool)
    (i j : Fin n) :=
  avg p (fun z => unanimous t S b z * (spin (row t i z)+spin (row t j z)))

private def mismatch (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool)
    (i j : Fin n) :=
  avg p (fun z => unanimous t S b z * disagree (row t i z) (row t j z))

lemma col_nn (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :
    0≤col p t S b :=
  avg_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) p

lemma col_mono (p : Die n → I) (t : Table n) {A : Finset (Fin n)}
    (hu : A ⊆ S) (b : Bool) : col p t S b ≤ col p t A b := by
  unfold col unanimous avg
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (mass_good _ _)
  dsimp only
  rw [←Finset.prod_sdiff hu]
  exact mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => (face_range _ _).1))
    (Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2))

lemma pair_row (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (b : Bool) (z : Outcome n) :
    unanimous t (insert i (insert j S)) b z =
      face b (t i fun d => z d.val) * face b (t j fun d => z d.val) * unanimous t S b z := by
  rw [unanimous,Finset.prod_insert (by simp [hij,hi]),Finset.prod_insert hj,←mul_assoc]
  rfl

lemma identity (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (b : Bool) :
    4*col p t (insert i (insert j S)) b =
      2*col p t S b-2*mismatch p t S b i j+
        (if b then (1:ℝ) else -1)*drift p t S b i j := by
  unfold col drift mismatch avg
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [pair_row t hij hi hj]
  cases b <;> simp only [row,spin,disagree,face,Bool.false_eq_true,↓reduceIte] <;> ring

/-- S is the remaining team. No quotients are needed. -/
private def passes (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  drift p t S true i j*col p t S false - drift p t S false i j*col p t S true ≤
    2*(mismatch p t S true i j*col p t S false + mismatch p t S false i j*col p t S true)

lemma ratio {H T U V : ℝ} (hh : H∈Set.Icc (0:ℝ) U) (ht : T∈Set.Icc (0:ℝ) V) :
    H*V+T*U≤U*V ↔ ∃ a : I, H≤(a:ℝ)*U ∧ T≤(1-(a:ℝ))*V := by
  constructor
  · intro h
    rcases (hh.1.trans hh.2).eq_or_lt with h0|h0
    · refine ⟨0,?_,?_⟩ <;> simp <;> linarith only [hh.2,h0,ht.2]
    let a : I := ⟨H/U,div_nonneg hh.1 h0.le,(div_le_one h0).mpr hh.2⟩
    have ha : (a:ℝ)*U=H := div_mul_cancel₀ _ h0.ne'
    refine ⟨a,ha.ge,?_⟩
    apply le_of_mul_le_mul_right _ h0
    linarith only [h,congrArg (fun x => x*V) ha]
  rintro ⟨a,h1,h2⟩
  linarith only [mul_le_mul_of_nonneg_right h1 (ht.1.trans ht.2),
    mul_le_mul_of_nonneg_right h2 (hh.1.trans hh.2)]

theorem passes_iff (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S) :
    passes p t S i j ↔ ∃ a : I, ∀ b : Bool,
      col p t (insert i (insert j S)) b ≤ prob a b*col p t S b := by
  have hu : S ⊆ insert i (insert j S) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have h (b : Bool) : col p t (insert i (insert j S)) b∈Set.Icc (0:ℝ) (col p t S b) :=
    ⟨col_nn _ _ _ _,col_mono p t hu b⟩
  have h1 := identity p t hij hi hj true
  have h2 := identity p t hij hi hj false
  simp only [Bool.false_eq_true,↓reduceIte] at h1 h2
  have h3 := congrArg (fun x => x*col p t S false) h1
  have h4 := congrArg (fun x => x*col p t S true) h2
  unfold passes
  rw [show (∃ a : I, ∀ b : Bool, col p t (insert i (insert j S)) b ≤ prob a b*col p t S b) ↔
    (∃ a : I, col p t (insert i (insert j S)) true≤(a:ℝ)*col p t S true ∧
      col p t (insert i (insert j S)) false≤(1-(a:ℝ))*col p t S false) from by
      exact exists_congr fun _ => ⟨fun h => ⟨h true,h false⟩,fun h b => by
        cases b;exact h.2;exact h.1⟩,←ratio (h true) (h false)]
  constructor <;> intro he <;> linarith only [he,h3,h4]

private def product (p : Die n → I) (t : Table n) (S : Finset (Fin n)) :=
  2^S.card*(col p t S true*col p t S false)

theorem product_step (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (hp : passes p t S i j) :
    product p t (insert i (insert j S)) ≤ product p t S := by
  obtain ⟨a,ha⟩ := (passes_iff p t hij hi hj).mp hp
  have hh := mul_le_mul (ha true) (ha false) (col_nn _ _ _ _)
    ((col_nn _ _ _ _).trans (ha true))
  change _≤(a:ℝ)*_ *((1-(a:ℝ))*_) at hh
  unfold product
  rw [Finset.card_insert_of_notMem (by simp [hij,hi]),Finset.card_insert_of_notMem hj,
    pow_succ,pow_succ]
  have hu : 4*(col p t (insert i (insert j S)) true*col p t (insert i (insert j S)) false)
      ≤ col p t S true*col p t S false := by
    linarith only [hh,mul_nonneg (sq_nonneg (2*(a:ℝ)-1))
      (mul_nonneg (col_nn p t S true) (col_nn p t S false))]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0≤(2:ℝ)^S.card by positivity)]

end
end SignedPair

/-! Repeated deletion with a single bias for all detached pairs. -/
namespace SignedPair
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
noncomputable section
variable {n : ℕ} {S : Finset (Fin n)}

lemma tangent (k : ℕ) {x z : ℝ} (hx : 0≤x) (hz : 0≤z) :
    x^k*(((k:ℝ)+1)*z-k*x)≤z^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ z (k+1),pow_succ x k]
    linarith only [mul_le_mul_of_nonneg_right ih hz,
      mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤k+1) (pow_nonneg hx k)) (sq_nonneg (z-x))]

theorem equalize (a c : I) (k : ℕ) :
    ∃ u : I, ∀ b : Bool, (prob a b)^k*prob c b ≤ (prob u b)^(k+1) := by
  let u : I := ⟨((k:ℝ)*a+c)/(k+1),
    div_nonneg (add_nonneg (mul_nonneg (by positivity) a.property.1) c.property.1) (by positivity),
    (div_le_one (by positivity : (0:ℝ)<k+1)).mpr (by
      linarith only [mul_le_of_le_one_right (by positivity : (0:ℝ)≤k) a.property.2,c.property.2])⟩
  have he : ((k:ℝ)+1)*u=k*a+c := mul_div_cancel₀ _ (by positivity)
  refine ⟨u,fun b => ?_⟩
  have hh : ((k:ℝ)+1)*prob u b-k*prob a b=prob c b := by
    cases b <;> simp only [prob,Bool.false_eq_true,↓reduceIte] <;> linarith only [he]
  exact hh ▸ tangent k (prob_nonneg a b) (prob_nonneg u b)

private def terminal (p : Die n → I) (t : Table n) (S : Finset (Fin n)) : Prop :=
  ∀ (i j : Fin n) (A : Finset (Fin n)), i≠j → i∉A → j∉A →
    S=insert i (insert j A) → ¬passes p t A i j

theorem peel (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (a : I) (k : ℕ)
    (hc : n=S.card+2*k) :
    ∃ (U : Finset (Fin n)) (r : I) (m : ℕ), U⊆S ∧ n=U.card+2*m ∧
      terminal p t U ∧ product p t S ≤ product p t U ∧
      ∀ b, prob a b ^ k*col p t S b ≤ prob r b ^ m*col p t U b := by
  by_cases h : terminal p t S
  · exact ⟨S,a,k,Finset.Subset.refl _,hc,h,le_rfl,fun _ => le_rfl⟩
  unfold terminal at h
  push Not at h
  obtain ⟨i,j,A,hij,hi,hj,hs,hp⟩ := h
  have hcard : S.card=A.card+1+1 := by
    rw [hs,Finset.card_insert_of_notMem (by simp [hij,hi]),Finset.card_insert_of_notMem hj]
  obtain ⟨c,hc'⟩ := (passes_iff p t hij hi hj).mp hp
  obtain ⟨u,hu⟩ := equalize a c k
  obtain ⟨U,r,m,hU,hsize,hT,hk,hdom⟩ := peel p t A u (k+1) (by omega)
  have hA : A⊆S := by rw [hs]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  refine ⟨U,r,m,hU.trans hA,hsize,hT,?_,?_⟩
  · rw [hs]; exact (product_step p t hij hi hj hp).trans hk
  intro b
  rw [hs]
  apply le_trans _ (hdom b)
  calc
    _ ≤ prob a b^k*(prob c b*col p t A b) :=
      mul_le_mul_of_nonneg_left (hc' b) (pow_nonneg (prob_nonneg a b) _)
    _ = prob a b^k*prob c b*col p t A b := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hu b) (col_nn _ _ _ _)
termination_by S.card
decreasing_by omega

end
end SignedPair

open BinaryReduction SignedPair

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 5≤n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n=S.card+2*k → S.card≤5 → terminal p t S →
    ∀ c, IsGreatest (groupPairsValues ((n-3)/2)) c →
      min ((r:ℝ)^k*col p t S true) ((1-(r:ℝ))^k*col p t S false) ≤ c

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 5≤n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n=S.card+2*k → 7≤S.card → terminal p t S →
    ∀ c, IsGreatest (groupPairsValues ((n-3)/2)) c →
      min ((r:ℝ)^k*col p t S true) ((1-(r:ℝ))^k*col p t S false) ≤ c

theorem main : H1 → H2 → type_of% @OMA.S_matching_pennies_pairwise_shared_dice.main := by
  intro h1 h2 n ho hn
  obtain ⟨x,hx,h,hm⟩ := benchmark_max ((n-3)/2) (by omega)
  apply (monotone_iff ho hn hx h).mpr
  intro p t ht
  obtain ⟨S,r,k,_,hc,hu,_,hh⟩ := SignedPair.peel p t Finset.univ 0 0 (by simp)
  have hH := hh true
  have hT := hh false
  rw [pow_zero,one_mul] at hH hT
  apply le_trans (min_le_min hH hT)
  by_cases hs : S.card≤5
  · exact h1 n ho hn p t S r k ht hc hs hu _ hm
  have h7 : 7≤S.card := by obtain ⟨_,_⟩ := ho; omega
  exact h2 n ho hn p t S r k ht hc h7 hu _ hm

end OMA.R_matching_pennies_pairwise_shared_dice_R3
