import OMAReductions.R_oeis_a306526_R2
import Mathlib

/-!
# A306526. Two sign regimes from the quantitative prime number theorem

Credit: @a458312. Statement by @FASCKS, parent step by @dzako.
Sources: https://oeis.org/A306526 and https://oeis.org/A306521 .
The interval counting argument adapts @Falcury's proof of A306526.R1.H1
(see inline links) to arbitrary half-open fractional-part windows.

The only outstanding inputs are the lower and upper Chebyshev theta bounds
of the classical prime number theorem with a remainder. Both follow from
the de la Vallee Poussin estimate. The power 3 pays for a loss of b when
we subtract the values at two nearby endpoints.

For B = b^(r+1), D = b^r the cliffs end at X = t*B+D (exclusive).
The inner case uses a lower bound for all digit counts beyond the first
cliff. The outer case starts at the first negative cliff end and compares
the preceding cliff end to the next whole boundary. The relative change
of prime density on these two blocks is small enough even if t grows.
No primality assertion at a particular tie is used. That is a different
hypothesis in the parent reduction.
-/

namespace OMA.R_oeis_a306526_R2_H2_R2

open Filter

/-- Eventual lower bound for the sum of log p over primes at most n. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, (n:ℝ) - (n:ℝ)/(Real.log n)^3 ≤ Chebyshev.theta n

/-- Eventual upper bound with the same error scale. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ (n:ℝ) + (n:ℝ)/(Real.log n)^3

/-! Adapted from @Falcury, A306526.R1.H1. We cover squared half-open
intervals and their wrap-around gaps directly, including exact endpoints. -/
namespace ZeroPhase
open Filter Finset Real Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L21-L23 (via LTS Wiki)
lemma amp_ge {n : ℝ} (hn : 2 ≤ log (log n)) (hl : 1 ≤ log n) : log n ≤ ((1 + 2 / log (log n)) * log n) := by
  exact le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L25-L56 (via LTS Wiki)
lemma spacing {u v n : ℝ} (hu : log n ≤ u) (hv : u ≤ v) (hn : v ≤ n)
    (hl : 1 ≤ log n) (hll : 2 ≤ log (log n)) :
    v - u ≤ ((1 + 2 / log (log n)) * log n) * (((v:ℝ) / log v) - ((u:ℝ) / log u)) := by
  have lg : 0 < log n := by linarith
  have pu : 0 < u := lg.trans_le hu
  have pv := pu.trans_le hv
  have l1 := log_le_log lg hu
  have l2 := log_le_log pu hv
  have l3 := log_le_log pv hn
  have lpu : 0 < log u := by linarith
  have lpv : 0 < log v := by linarith
  have est : (log v - log u) * u ≤ v - u := by
    have H := log_le_sub_one_of_pos (div_pos pv pu)
    rw [log_div pv.ne' pu.ne'] at H
    exact (le_div_iff₀ pu).mp (by rw [sub_div, div_self pu.ne']; exact H)
  have diff : (v-u) * (log u-1) ≤ (log v * log u) * (((v:ℝ) / log v) - ((u:ℝ) / log u)) := by
    rw [show (log v * log u) * (((v:ℝ) / log v) - ((u:ℝ) / log u)) = log u * v - log v * u by
      field_simp]
    linarith
  have pd : 0 ≤ ((v:ℝ) / log v) - ((u:ℝ) / log u) := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ log u - 1 by linarith)).trans diff) (mul_pos lpv lpu)
  have pa : 0 < log (log n) := by linarith
  have H : log u ≤ (1 + 2 / log (log n)) * (log u - 1) := by
    field_simp
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < log u - 1 by linarith)
  refine diff.trans ?_
  rw [mul_right_comm (((1 + 2 / log (log n)) * log n))]
  refine mul_le_mul_of_nonneg_right ?_ pd
  rw [mul_comm _ (log n), mul_assoc]
  exact mul_le_mul l3 H lpu.le lg.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L58-L71 (via LTS Wiki)
lemma diam (s : Finset ℕ) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j : ℝ) - i ≤ z) : (s.card : ℝ) ≤ z+1 := by
  by_cases hs : s.Nonempty
  · have hh : s ⊆ Icc (s.min' hs) (s.max' hs) :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
    have hd := h _ (min'_mem s hs) _ (max'_mem s hs) (min'_le _ _ (max'_mem s hs))
    have hc := card_le_card hh
    rw [Nat.card_Icc] at hc
    have hn : s.card + s.min' hs ≤ s.max' hs + 1 := by
      have := min'_le s _ (max'_mem s hs)
      omega
    have hn' : (s.card : ℝ) + s.min' hs ≤ s.max' hs + (1:ℝ) := by exact_mod_cast hn
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]; linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L76-L84 (via LTS Wiki)
lemma sum_width (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ d ∈ range m, (w*(d:ℝ) + 5) ≤ w/2 * (m:ℝ)^2 + 5*m := by
  have H : (∑ d ∈ range m, (d:ℝ))*2 ≤ (m:ℝ)*m := by
    have hh := (sum_range_id_mul_two m).le.trans
      (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    rw [← Nat.cast_sum]
    exact_mod_cast hh
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left H hw]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L88-L143 (via LTS Wiki)
lemma count (s : Finset ℕ) (n : ℕ) (a w : ℝ)
    (hl : 2 ≤ log n) (hll : 2 ≤ log (log n)) (hw : 0 ≤ w)
    (hs : ∀ b ∈ s, b ≤ n) (cover : ∀ b ∈ s, log n ≤ b →
      ∃ d : ℕ, (d:ℝ) ≤ √(((n:ℝ) / log n)) + 2 ∧ ((d:ℝ)^2 + 2*a*d) ≤ ((b:ℝ) / log b) ∧ ((b:ℝ) / log b) ≤ ((d:ℝ)^2 + 2*a*d) + w*d + 4) :
    (s.card : ℝ) ≤ ((1 + 2 / log (log n)) * log n) * (w/2 * (√(((n:ℝ) / log n))+3)^2 + 7*(√(((n:ℝ) / log n))+3)) := by
  classical
  let m := ⌊√(((n:ℝ) / log n))⌋₊+3
  let short := s.filter (fun b : ℕ => (b:ℝ) < log n)
  let t (d : ℕ) := s.filter fun b : ℕ =>
    log n ≤ b ∧ ((d:ℝ)^2 + 2*a*d) ≤ ((b:ℝ) / log b) ∧ ((b:ℝ) / log b) ≤ ((d:ℝ)^2 + 2*a*d) + w*d + 4
  have H : s ⊆ short ∪ (range m).biUnion t := by
    intro b hb
    rcases lt_or_ge (b:ℝ) (log n) with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb,h⟩))
    obtain ⟨d,hd,h1,h2⟩ := cover b hb h
    have hh : (d:ℝ) < (m:ℝ) := by
      unfold m
      push_cast
      linarith [Nat.lt_floor_add_one (√(((n:ℝ) / log n)))]
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨d,mem_range.mpr (by exact_mod_cast hh),
      mem_filter.mpr ⟨hb,h,h1,h2⟩⟩))
  have A := amp_ge hll (show 1 ≤ log n by linarith)
  have An : 0 ≤ ((1 + 2 / log (log n)) * log n) := by linarith
  have U : (short.card:ℝ) ≤ log n + 1 := by
    apply diam _ (by linarith)
    intro i _ j hj _
    have hj' : (j:ℝ) < log n := (mem_filter.mp hj).2
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have V (d : ℕ) : ((t d).card : ℝ) ≤ ((1 + 2 / log (log n)) * log n) * (w*d + 5) := by
    have H' : ((t d).card : ℝ) ≤ ((1 + 2 / log (log n)) * log n) * (w*d + 4) + 1 := by
      apply diam _ (by positivity)
      intro i hi j hj hij
      obtain ⟨_,iL,il,_⟩ := mem_filter.mp hi
      obtain ⟨hj',_,_,ju⟩ := mem_filter.mp hj
      have jn : (j:ℝ) ≤ n := by exact_mod_cast hs j hj'
      exact (spacing iL (by exact_mod_cast hij) jn (by linarith) hll).trans
        (mul_le_mul_of_nonneg_left (by linarith) An)
    linarith
  have raw : s.card ≤ short.card + ∑ d ∈ range m, (t d).card :=
    (card_le_card H).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have rm : (m:ℝ) ≤ √(((n:ℝ) / log n))+3 := by
    unfold m
    push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (((n:ℝ) / log n)))]
  calc
    _ ≤ (short.card:ℝ) + ∑ d ∈ range m, ((t d).card:ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast raw
    _ ≤ (log n+1) + ∑ d ∈ range m, ((1 + 2 / log (log n)) * log n) * (w*d + 5) :=
      add_le_add U (sum_le_sum (fun d _ => V d))
    _ ≤ (log n+1) + ((1 + 2 / log (log n)) * log n) * (w/2 * (m:ℝ)^2 + 5*m) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_width m hw) An)
    _ ≤ 2*((1 + 2 / log (log n)) * log n) + ((1 + 2 / log (log n)) * log n) * (w/2 * (√(((n:ℝ) / log n))+3)^2 + 5*(√(((n:ℝ) / log n))+3)) := by
      apply add_le_add (by linarith)
      apply mul_le_mul_of_nonneg_left _ An
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg An (sqrt_nonneg (((n:ℝ) / log n)))]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L230-L238 (via LTS Wiki)
lemma root_top : Tendsto (fun n : ℕ => √(((n:ℝ) / log n))) atTop atTop := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (log_pos hx) (by linarith)
  have ht : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
    simpa only [Pi.inv_def, inv_div] using h.inv_tendsto_nhdsGT_zero
  exact tendsto_sqrt_atTop.comp (ht.comp tendsto_natCast_atTop_atTop)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L240-L241 (via LTS Wiki)
lemma log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a306526.R1.H1.lean#L243-L265 (via LTS Wiki)
lemma normalized (w : ℝ) : Tendsto (fun n : ℕ => ((1 + 2 / log (log n)) * log n) * (w/2 * (√(((n:ℝ) / log n))+3)^2 + 7*(√(((n:ℝ) / log n))+3)) / n) atTop (𝓝 (w/2)) := by
  have ll := (tendsto_log_atTop.comp log_top).const_div_atTop (2:ℝ)
  have t3 := root_top.const_div_atTop (3:ℝ)
  have t1 := root_top.const_div_atTop (1:ℝ)
  have m : Tendsto (fun n : ℕ => 1 + 3 / √(((n:ℝ) / log n))) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add t3
  have r : Tendsto (fun n : ℕ => 1 + 2 / log (log n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add ll
  have b := r.mul (((tendsto_const_nhds (x := w/2)).mul (m.pow 2)).add
    (((tendsto_const_nhds (x := (7:ℝ))).mul m).mul t1))
  simp only [one_pow,mul_one,mul_zero,add_zero,one_mul] at b
  refine b.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := log_pos hn'
  have hx : 0 < ((n:ℝ) / log n) := div_pos (by linarith) hp
  have hs : 0 < √(((n:ℝ) / log n)) := sqrt_pos.2 hx
  have e : (n:ℝ) = (√(((n:ℝ) / log n)))^2 * log n := by
    rw [sq_sqrt hx.le, div_mul_cancel₀ _ hp.ne']
  change (1+2/log (log n))*(w/2*(1+3/√(((n:ℝ) / log n)))^2+7*(1+3/√(((n:ℝ) / log n)))*(1/√(((n:ℝ) / log n)))) = ((1 + 2 / log (log n)) * log n) * (w/2 * (√(((n:ℝ) / log n))+3)^2 + 7*(√(((n:ℝ) / log n))+3)) / n
  rw [div_eq_mul_inv _ (n:ℝ), congrArg Inv.inv e]
  field_simp

end ZeroPhase

namespace ZeroPhase
open Filter Finset Real Topology

/-- On each unit interval, squaring sends the phase window to a strip
of width at most 2 (u-l) d + 1 in the variable x / log x. -/
lemma upper (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    let f := fun b : ℕ => √((b:ℝ) / log b)
    ∀ᶠ n : ℕ in atTop,
      (((Icc 2 n).filter (fun b => l ≤ Int.fract (f b) ∧ Int.fract (f b) < u)).card : ℝ) / n ≤
      ((1 + 2 / log (log n)) * log n) *
        (2*(u-l)/2 * (f n+3)^2 + 7*(f n+3)) / n := by
  intro f
  filter_upwards [log_top.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop 2)] with n hn hn'
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply count _ n l _ hn hn' (by linarith) (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
  intro i hi hlo
  obtain ⟨hb,a,c⟩ := mem_filter.mp hi
  have iv : (i:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hb).2
  have A := amp_ge hn' (show 1 ≤ log n by linarith)
  have inc : (i:ℝ) / log i ≤ (n:ℝ) / log n :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((sub_nonneg.mpr iv).trans (spacing hlo iv le_rfl (by linarith) hn')) (by linarith))
  have ep : 0 ≤ (i:ℝ) / log i := div_nonneg (by positivity) (log_nonneg (by linarith))
  have nn : 0 ≤ f i := sqrt_nonneg _
  have fi : f i ^ 2 = (i:ℝ) / log i := sq_sqrt ep
  have eq : Int.fract (f i) = f i - (⌊f i⌋₊:ℝ) := by
    unfold Int.fract
    rw [← Int.natCast_floor_eq_floor nn, Int.cast_natCast]
  rw [eq] at a c
  let d := ⌊f i⌋₊
  have nd : 0 ≤ (d:ℝ) := by positivity
  have L : (d:ℝ)+l ≤ f i := by unfold d; linarith
  have U : f i ≤ (d:ℝ)+u := by unfold d; linarith
  refine ⟨d,(Nat.floor_le nn).trans ((sqrt_le_sqrt inc).trans (by linarith)), ?_, ?_⟩
  · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ (d:ℝ)+l) L 2, sq_nonneg l]
  · nlinarith [pow_le_pow_left₀ nn U 2, mul_nonneg (show 0 ≤ 1-u by linarith)
      (show 0 ≤ 1+u by linarith)]

theorem distribution :
    let f := fun b : ℕ => √((b:ℝ) / log b)
    ∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
      Tendsto (fun n : ℕ => (((Icc 2 n).filter
        (fun b => l ≤ Int.fract (f b) ∧ Int.fract (f b) < u)).card : ℝ) / n)
        atTop (𝓝 (u-l)) := by
  intro f l u hl hlu hu
  let S (a b : ℝ) (n : ℕ) := (Icc 2 n).filter
    (fun i => a ≤ Int.fract (f i) ∧ Int.fract (f i) < b)
  have low := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))).sub
    ((normalized (2*(l-0))).add (normalized (2*(1-u))))
  have high := normalized (2*(u-l))
  rw [show (1:ℝ)-0-(2*(l-0)/2+2*(1-u)/2) = u-l by ring] at low
  rw [show 2*(u-l)/2 = u-l by ring] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [upper 0 l le_rfl hl (by linarith), upper u 1 (by linarith) hu le_rfl,
      eventually_ge_atTop (2:ℕ)] with n p q hn
    have H : Icc 2 n ⊆ S l u n ∪ (S 0 l n ∪ S u 1 n) := by
      intro i hi
      have n0 := Int.fract_nonneg (f i)
      have n1 := Int.fract_lt_one (f i)
      simp only [S,mem_union,mem_filter,hi,true_and]
      rcases lt_or_ge (Int.fract (f i)) l with a|a
      · exact .inr (.inl ⟨n0,a⟩)
      rcases lt_or_ge (Int.fract (f i)) u with b|b
      · exact .inl ⟨a,b⟩
      exact .inr (.inr ⟨b,n1⟩)
    have h := (card_le_card H).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [Nat.card_Icc] at h
    have hh : (n:ℝ) ≤ 1 + ((S l u n).card:ℝ) + ((S 0 l n).card + ((S u 1 n).card:ℝ)) := by
      exact_mod_cast (show n ≤ 1 + (S l u n).card + ((S 0 l n).card + (S u 1 n).card) by omega)
    have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have e := div_le_div_of_nonneg_right hh nn.le
    rw [div_self nn.ne',add_div,add_div,add_div] at e
    exact sub_le_iff_le_add.mpr (le_trans (sub_le_iff_le_add.mpr (by linarith))
      (add_le_add le_rfl (add_le_add p q)))
  · simpa only [show 2*(u-l)/2 = u-l by ring] using upper l u hl hlu.le hu

end ZeroPhase

/-! Count clean words below N, temporarily counting 0 as the empty word.
At a multiple of the base the new least digit is zero. The exceptional
empty word accounts for the additive one in the recursion. -/
namespace ZeroBlocks
open Finset OMA.S_oeis_a306526

variable {b : ℕ} {V : ℕ → ℕ}
    (hb : 2 ≤ b) (hv : ∀ n : ℕ, V n = ∑ i ∈ range n, if 0 ∈ Nat.digits b i then 0 else 1)

include hv

lemma vstep (n : ℕ) :
    V (n+1) = V n + if 0 ∈ Nat.digits b n then 0 else 1 := by
  rw [hv,hv, sum_range_succ]

lemma vtotal (n : ℕ) : V (n+1) + zeroDigitCount b n = n+1+1 := by
  have count : zeroDigitCount b n =
      ∑ i ∈ range (n+1), if i = 0 ∨ 0 ∈ Nat.digits b i then 1 else 0 := by
    simp only [zeroDigitCount, sum_boole, Nat.cast_id]
  rw [hv, count, ← sum_add_distrib, sum_range_succ']
  have eq : ∀ i : ℕ, (if 0 ∈ Nat.digits b (i+1) then 0 else 1) +
      (if i+1 = 0 ∨ 0 ∈ Nat.digits b (i+1) then 1 else 0) = (1:ℕ) := by
    intro i
    by_cases h : 0 ∈ Nat.digits b (i+1) <;> simp [h]
  simp only [eq, sum_const, card_range, smul_eq_mul, mul_one]
  simp [Nat.digits_zero, Nat.add_assoc]

lemma vle (n : ℕ) : V n ≤ n := by
  induction n with
  | zero => simp [hv]
  | succ n ih => rw [vstep hv n]; split <;> omega

lemma vsmall (n : ℕ) (hn : n ≤ b) : V n = n := by
  rw [hv]
  calc
    _ = ∑ _i ∈ range n, (1:ℕ) := by
      refine sum_congr rfl fun i hi => ?_
      by_cases h : i = 0
      · simp [h]
      · rw [Nat.digits_of_lt _ _ h ((mem_range.mp hi).trans_le hn)]
        simp [Ne.symm h]
    _ = _ := by simp

include hb

lemma part {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : q ≤ b) :
    V (b*n+q) = V (b*n) + if 0 ∈ Nat.digits b n then 0 else q-1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc, vstep hv, ih (by omega), add_comm (b*n) q,
      Nat.digits_add b hb q n (by omega) (.inr hn.ne')]
    simp only [List.mem_cons]
    by_cases hh : 0 ∈ Nat.digits b n
    · simp [hh]
    · by_cases h : 0 = q
      · simp [hh, ← h]
      · simp only [hh, h, or_self, if_false]
        omega

lemma full {n : ℕ} (hn : 0 < n) : V (b*n) = 1 + (b-1)*V n := by
  induction n, hn using Nat.le_induction with
  | base =>
    change V (b*1) = 1 + (b-1)*V 1
    rw [mul_one,vsmall hv b le_rfl,vsmall hv 1 (by omega),mul_one]
    omega
  | succ n hn ih =>
    rw [Nat.mul_succ,part hb hv hn le_rfl, ih, vstep hv n, mul_add (b-1)]
    split <;> simp [add_assoc]

lemma shift {n : ℕ} (hn : 0 < n) :
    V (b*n+1) = V (b*n) := by
  rw [part hb hv hn (by omega : 1 ≤ b)]
  simp

end ZeroBlocks

namespace ZeroBlocks
open Finset OMA.S_oeis_a306526

variable {b : ℕ} {V : ℕ → ℕ}
    (hb : 2 ≤ b) (hv : ∀ n : ℕ, V n = ∑ i ∈ range n, if 0 ∈ Nat.digits b i then 0 else 1)

include hb hv

lemma interp {n t : ℕ} (hn : 0 < n) (ht : t ≤ b) :
    b * V (b*n+t) ≤ b + (b-1)*((b-t)*V n + t*V (n+1)) := by
  rw [part hb hv hn ht,full hb hv hn,vstep hv n]
  have e := congrArg (fun x : ℕ => x * V n * (b-1)) (Nat.sub_add_cancel ht)

  by_cases h : 0 ∈ Nat.digits b n
  · rw [if_pos h, if_pos h]
    nlinarith only [e]
  · rw [if_neg h, if_neg h]
    have w : b * (t-1) ≤ (b-1)*t := by
      rw [Nat.mul_sub,Nat.sub_mul,one_mul,mul_one]
      omega
    nlinarith only [e,w]

/-- Linear interpolation between two consecutive whole blocks. -/
lemma affine {p a c u n t : ℕ} (hn : 0 < n) (ht : t ≤ b)
    (h₁ : p * V n + c ≤ a + u*n) (h₂ : p * V (n+1) + c ≤ a + u*(n+1)) :
    b*p*V (b*n+t)+b*(b-1)*c ≤ b*p+b*(b-1)*a+(b-1)*u*(b*n+t) := by
  have H := Nat.mul_le_mul_left (b-1)
    (Nat.add_le_add (Nat.mul_le_mul_left (b-t) h₁) (Nat.mul_le_mul_left t h₂))
  have J := Nat.mul_le_mul_left p (interp hb hv hn ht)
  have w (x : ℕ) : (b-1)*((b-t)+t)*x = (b-1)*b*x := by rw [Nat.sub_add_cancel ht]
  nlinarith only [H,J,w c,w a,w (u*n)]

lemma blocks {m c : ℕ} (hm : 1 ≤ m) (h : ∀ i ≥ m, V i + c ≤ i)
    (r N : ℕ) (hN : b^r*m ≤ N) :
    b^r * V N + b^r * (b-1)^r * c ≤
      b^r * (∑ i ∈ range r, (b-1)^i) + (b-1)^r*N := by
  induction r generalizing N with
  | zero =>
    simp only [pow_zero, one_mul, range_zero, sum_empty, zero_add] at hN ⊢
    exact h N hN
  | succ r ih =>
    have bp : 0 < b := by omega
    rw [pow_succ', mul_assoc] at hN
    have div : b^r*m ≤ N/b := (Nat.le_div_iff_mul_le bp).mpr (by rwa [mul_comm])
    have hn : 0 < N/b := lt_of_lt_of_le (by positivity) div
    have u := affine hb hv hn (Nat.mod_lt N bp).le (ih _ div) (ih _ (by omega))
    rw [Nat.div_add_mod] at u
    rw [pow_succ',pow_succ',sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    nlinarith only [u]

lemma whole (r n : ℕ) (hn : 0 < n) :
    V (b^r*n) = (∑ i ∈ range r, (b-1)^i) + (b-1)^r * V n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_assoc,full hb hv (Nat.mul_pos (pow_pos (by omega : 0 < b) r) hn),ih,
      pow_succ',sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    ring

end ZeroBlocks

namespace ZeroBlocks
open Finset OMA.S_oeis_a306526

variable {b : ℕ} {V : ℕ → ℕ}
    (hb : 2 ≤ b) (hv : ∀ n : ℕ, V n = ∑ i ∈ range n, if 0 ∈ Nat.digits b i then 0 else 1)

include hb hv

lemma first_estimate {n t : ℕ} (hn : 0 < n) (ht : t < b) :
    b * V (n+1) + (b*n+t+1) ≤ V (b*n+t+1) + b*(n+1) + n := by
  rw [Nat.add_assoc (b*n),part hb hv hn (show t+1 ≤ b from ht),full hb hv hn,vstep hv n]
  have e : (b-1)*V n + V n = b*V n := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have l := vle hv n
  by_cases k : 0 ∈ Nat.digits b n
  · rw [if_pos k, if_pos k]
    nlinarith only [e,l,ht]
  · rw [if_neg k, if_neg k,Nat.add_sub_cancel]
    nlinarith only [e,l]

lemma short (r k : ℕ) (hk : k < b^(r+1)) :
    b*(k+1) ≤ b * V (k+1) + r*k := by
  induction r generalizing k with
  | zero =>
    rw [pow_one] at hk
    simp [vsmall hv (k+1) hk]
  | succ r ih =>
    by_cases h : k < b
    · rw [vsmall hv (k+1) h]
      omega
    have bp : 0 < b := by omega
    have m : 0 < k/b := Nat.div_pos (by omega) bp
    rw [pow_succ' b (r+1)] at hk
    have low := ih _ (Nat.div_lt_of_lt_mul hk)
    have E := first_estimate hb hv m (Nat.mod_lt k bp)
    rw [Nat.div_add_mod] at E
    have F : k+1 ≤ V (k+1) + (r+1)*(k/b) := by
      nlinarith only [E,low]
    nlinarith only [Nat.mul_le_mul_left b F, Nat.mul_le_mul_left (r+1) (Nat.mul_div_le k b)]

lemma before (r k : ℕ) (hk : k < b^(r+1)) :
    b * zeroDigitCount b k ≤ b + r*k := by
  nlinarith only [short hb hv r k hk, congrArg (b * ·) (vtotal hv k)]

lemma edge_count (r t : ℕ) (ht : 0 < t) (htb : t ≤ b) :
    zeroDigitCount b (t*b^(r+1)-1) + (∑ i ∈ range r, (b-1)^(i+1)) =
      t*(b^(r+1)-(b-1)^(r+1)) := by
  have bp : 0 < b := by omega
  have P := vtotal hv (t*b^(r+1)-1)
  have e : 0 < t*b^(r+1) := by positivity
  rw [Nat.sub_add_cancel e, mul_comm t,whole hb hv _ _ ht,
    vsmall hv _ htb,sum_range_succ', pow_zero] at P
  have A := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (Nat.sub_le b 1) (r+1))
  rw [Nat.mul_sub]
  rw [mul_comm (b^(r+1)) t, mul_comm ((b-1)^(r+1)) t] at P
  omega

lemma flat (r t u : ℕ) (ht : 0 < t) (hu : u ≤ b^r) :
    V (t*b^(r+1)+u) = V (t*b^(r+1)) := by
  have bp : 0 < b := by omega
  have top : V (t*b^(r+1)+b^r) = V (t*b^(r+1)) := by
    rw [show t*b^(r+1) = b^r*(b*t) by ring,
      show b^r*(b*t)+b^r = b^r*(b*t+1) by ring,
      whole hb hv _ _ (by positivity),whole hb hv _ _ (by positivity),shift hb hv ht]
  have monoV : Monotone V := monotone_nat_of_le_succ (by
    intro k
    rw [vstep hv k]
    omega)
  exact le_antisymm ((monoV (Nat.add_le_add_left hu _)).trans top.le) (monoV (by omega))

lemma at_cliff (r t u : ℕ) (ht : 0 < t) (htb : t ≤ b) (hu : u ≤ b^r) :
    zeroDigitCount b (t*b^(r+1)+u-1) + (∑ i ∈ range r, (b-1)^(i+1)) =
      t*(b^(r+1)-(b-1)^(r+1))+u := by
  have h : 0 < b := by omega
  have e : 0 < t*b^(r+1) := by positivity
  have H := vtotal hv (t*b^(r+1)-1)
  have J := vtotal hv (t*b^(r+1)+u-1)
  rw [Nat.sub_add_cancel e] at H
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t*b^(r+1)+u),flat hb hv r t u ht hu] at J
  have A := edge_count hb hv r t ht htb
  omega

end ZeroBlocks

namespace ZeroBlocks
open Finset OMA.S_oeis_a306526

variable {b : ℕ} {V : ℕ → ℕ}
    (hb : 2 ≤ b) (hv : ∀ n : ℕ, V n = ∑ i ∈ range n, if 0 ∈ Nat.digits b i then 0 else 1)

lemma carry_le (b r : ℕ) :
    (∑ i ∈ range r, (b-1)^(i+1)) ≤ b^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,pow_succ' (b-1),pow_succ' b]
    have h := Nat.mul_le_mul_left (b-1) (Nat.pow_le_pow_left (Nat.sub_le b 1) r)
    by_cases h0 : b = 0
    · simp [h0]
    · have h' : (b-1)*b^r + b^r = b*b^r := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
      omega

include hb hv

lemma missing (n : ℕ) (hn : b+1 ≤ n) : V n + 1 ≤ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e := shift hb hv (by decide : 0 < 1)
    rw [mul_one,vsmall hv b le_rfl] at e
    omega
  | succ n _ ih =>
    rw [vstep hv n]
    split <;> omega

/-- Two bounds on clean words meet at twice the power of b. Before that,
use the extra missing word b. Afterwards the coarse bound suffices. -/
lemma tail (r k : ℕ) (hk : b^(r+1) + b^r ≤ k+1) :
    2*(k+1)*(b^(r+1)-(b-1)^(r+1)) ≤
      2*b^(r+1)*(zeroDigitCount b k + ∑ i ∈ range r, (b-1)^i) + (k+1)*b^r := by
  have E := vtotal hv k
  have a := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le b 1) (r+1))
  have aN := congrArg (fun x => (k+1)*x) a
  by_cases cut : 2*b^(r+1) ≤ k+1
  · have H := blocks hb hv (by decide : 1 ≤ 1) (c := 0)
      (fun i _ => by simpa using vle hv i) (r+1) (k+1) (by omega)
    rw [sum_range_succ',pow_zero] at H
    have I := Nat.mul_le_mul_left (b^(r+1)) (carry_le b r)
    have J := Nat.mul_le_mul_right (b^r) cut
    have P := congrArg (fun x => b^(r+1)*x) E
    nlinarith only [H,I,J,P,aN,Nat.zero_le (b^(r+1)*(∑ i ∈ range r, (b-1)^i))]
  · have ht : b^r*(b+1) ≤ k+1 := by rw [mul_add,mul_one,← pow_succ]; exact hk
    have H := blocks hb hv (by omega : 1 ≤ b+1) (missing hb hv) r (k+1) ht
    have I := Nat.mul_le_mul_left b H
    have J := Nat.mul_le_mul_right ((b-1)^r) (le_of_not_ge cut)
    have K := Nat.mul_le_mul_left (k+1) (Nat.pow_le_pow_left (Nat.sub_le b 1) r)
    have P := congrArg (fun x => b^(r+1)*x) E
    have Q := congrArg (fun x : ℕ => x*(b-1)^r*(k+1)) (Nat.sub_add_cancel (by omega : 1 ≤ b))
    rw [pow_succ' b,pow_succ' (b-1)] at aN ⊢
    rw [pow_succ' b] at J P
    nlinarith only [I,J,K,P,Q,aN, Nat.zero_le (b*b^r)]

end ZeroBlocks

namespace ZeroBlocks
open Finset OMA.S_oeis_a306526

/-- Among b-1 cliffs take the *first* negative one. A sufficiently large
prime increment from its predecessor guarantees a positive value at
the end of the current block. No fine tuning of the leading digit. -/
lemma outer {b r : ℕ} (hb : 3 ≤ b) (hB : 2 < b^(r+1)) :
    let B := b^(r+1)
    let D := b^r
    let A := B-(b-1)^(r+1)
    let C := ∑ i ∈ range r, (b-1)^(i+1)
    let P := Nat.primeCounting'
    2*A < P (2*B) + C →
    P (b*B) < (b-1)*A →
    (∀ t : ℕ, 1 ≤ t → t+2 ≤ b →
      (t+2) * P (t*B+D) < t * (P ((t+2)*B) + D)) →
    ∃ i j : ℕ, 2 < i ∧ i < j ∧ Nat.primeCounting i < zeroDigitCount b i ∧
      zeroDigitCount b j < Nat.primeCounting j := by
  classical
  intro B D A C P first last drift
  have hb' : 2 ≤ b := by omega
  have bp : 0 < b := by omega
  have dp : 0 < D := pow_pos bp r
  have Csmall : C ≤ D := carry_le b r
  have db : D < B := by
    change b^r < b^(r+1)
    rw [pow_succ']
    exact lt_mul_of_one_lt_left dp hb'
  let bad (t : ℕ) := 1 ≤ t ∧ P (t*B+D) + C < t*A + D
  have finalBad : bad (b-1) := by
    have bd : (b-1)*B + D ≤ b*B := by
      have e : (b-1)*B + B = b*B := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel bp]
      omega
    have le : P ((b-1)*B+D) ≤ P (b*B) := Nat.monotone_primeCounting' bd
    exact ⟨by omega,by omega⟩
  have ex : ∃ t, bad t := ⟨b-1,finalBad⟩
  let t := Nat.find ex
  obtain ⟨ht,neg⟩ := (show bad t from Nat.find_spec ex)
  have tb : t+1 ≤ b := by
    have tm : t ≤ b-1 := Nat.find_min' ex finalBad
    omega
  have back : (t+1)*A < P ((t+1)*B) + C := by
    by_cases h : t = 1
    · simpa [h] using first
    let s := t-1
    have es : s+1 = t := by omega
    have hs : 1 ≤ s := by omega
    have prev : s*A+D ≤ P (s*B+D) + C := le_of_not_gt fun h' =>
      Nat.find_min ex (show s < t by omega) ⟨hs,h'⟩
    have base : s*A ≤ P (s*B+D) := by omega
    have diff := drift s hs (by omega)
    rw [show s+2 = t+1 by omega] at diff
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    have z := Nat.mul_le_mul_left s prev
    have y := Nat.mul_le_mul_left 2 base
    rw [← es] at diff ⊢
    nlinarith only [diff,z,y]
  let V := fun n : ℕ => ∑ i ∈ range n, if 0 ∈ Nat.digits b i then (0:ℕ) else 1
  have hv : ∀ n : ℕ, V n = ∑ i ∈ range n, if 0 ∈ Nat.digits b i then 0 else 1 := fun _ => rfl
  have Z : zeroDigitCount b (t*B+D-1) + C = t*A+D :=
    at_cliff hb' hv r t D ht (by omega) le_rfl
  have Y : zeroDigitCount b ((t+1)*B-1) + C = (t+1)*A :=
    edge_count hb' hv r (t+1) (by omega) tb
  have htB := Nat.mul_le_mul_right B ht
  change 2 < B at hB
  refine ⟨t*B+D-1, (t+1)*B-1, by omega, ?_, ?_, ?_⟩
  · rw [Nat.add_mul,one_mul]
    omega
  · rw [Nat.primeCounting_sub_one]
    change P (t*B+D) < _
    omega
  · rw [Nat.primeCounting_sub_one]
    change _ < P ((t+1)*B)
    omega

end ZeroBlocks

namespace ZeroBlocks
open Finset OMA.S_oeis_a306526

lemma inner {b r : ℕ} (hb : 3 ≤ b) (hB : 3 < b^(r+1)) :
    let B := b^(r+1)
    let D := b^r
    let A := B-(b-1)^(r+1)
    let S := ∑ i ∈ range r, (b-1)^i
    let P := Nat.primeCounting'
    (∀ n : ℕ, 4 ≤ n → n ≤ B → b + r*n < b*P n) →
    (∀ n : ℕ, B+D ≤ n → 2*B*(P n + S) + n*D < 2*n*A) →
    ∃ L U : ℕ, 2 < L ∧ L < U ∧
      (∀ k : ℕ, 2 < k → k ≤ L → zeroDigitCount b k < Nat.primeCounting k) ∧
      (∀ k : ℕ, U ≤ k → Nat.primeCounting k < zeroDigitCount b k) ∧
      (∀ k : ℕ, L ≤ k → k ≤ U →
        zeroDigitCount b k + (∑ i ∈ range (r+1), (b-1)^(i+1)) = k+1) := by
  intro B D A S P low high
  have hb' : 2 ≤ b := by omega
  have dp : 0 < D := pow_pos (by omega : 0 < b) r
  change 3 < B at hB
  let V := fun n : ℕ => ∑ i ∈ range n, if 0 ∈ Nat.digits b i then (0:ℕ) else 1
  have hv : ∀ n : ℕ, V n = ∑ i ∈ range n, if 0 ∈ Nat.digits b i then 0 else 1 := fun _ => rfl
  refine ⟨B-1,B+D-1,by omega,by omega,?_,?_,?_⟩
  · intro k hk hk'
    have h := before hb' hv r k (show k < B by omega)
    have h' := low (k+1) (by omega) (by omega)
    change zeroDigitCount b k < P (k+1)
    exact lt_of_mul_lt_mul_left (h.trans_lt ((Nat.add_le_add_left
      (Nat.mul_le_mul_left r (Nat.le_succ k)) b).trans_lt h')) (Nat.zero_le b)
  · intro k hk
    have H := high (k+1) (by omega)
    have J : 2*(k+1)*A ≤ 2*B*(zeroDigitCount b k + S) + (k+1)*D :=
      tail hb' hv r k (show B+D ≤ k+1 by omega)
    change P (k+1) < zeroDigitCount b k
    exact lt_of_add_lt_add_right (lt_of_mul_lt_mul_left
      (lt_of_add_lt_add_right (H.trans_le J)) (Nat.zero_le (2*B)))
  · intro k hk hk'
    let u := k+1-B
    have H := at_cliff hb' hv r 1 u (by decide) (by omega) (show u ≤ D by omega)
    rw [one_mul,one_mul] at H
    change zeroDigitCount b (B+u-1) + _ = B-(b-1)^(r+1)+u at H
    rw [show B+u-1 = k by omega] at H
    have p : (b-1)^(r+1) ≤ B := Nat.pow_le_pow_left (Nat.sub_le b 1) _
    rw [sum_range_succ]
    omega

end ZeroBlocks

namespace ZeroPrimes
open Real Filter Finset

lemma sandwich (n : ℕ) :
    (Nat.primeCounting' n : ℝ) ≤ Nat.primeCounting n ∧
    (Nat.primeCounting n : ℝ) ≤ Nat.primeCounting' n + (1:ℝ) := by
  have E : Nat.primeCounting n = Nat.primeCounting' n + if Nat.Prime n then 1 else 0 :=
    Nat.count_succ Nat.Prime n
  rw [E]
  split <;> norm_num

lemma change_scale {L n p c : ℝ} (hc : 1 ≤ c) (hL : 2*c ≤ L) (hn : 0 ≤ n)
    (lo : n/L - c*(n/L^2) ≤ p-1) (hi : p ≤ n/L+c*(n/L^2)) :
    1+n/(L+2*c) ≤ p ∧ p*(L-2*c) ≤ n := by
  have hp : 0 < L := by linarith
  have cp : 0 < c := by linarith
  constructor
  · have key : n/(L+2*c) ≤ n/L - c*(n/L^2) := by
      field_simp
      nlinarith only [mul_nonneg (mul_nonneg hn cp.le) (sub_nonneg.mpr hL)]
    linarith
  · refine (mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hL)).trans ?_
    field_simp
    nlinarith only [show 0 ≤ c*n*L by positivity, show 0 ≤ c^2*n by positivity]

lemma prime_asymp
    (lo : ∀ᶠ n : ℕ in atTop, (n:ℝ) - (n:ℝ)/(log n)^3 ≤ Chebyshev.theta n)
    (hi : ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ (n:ℝ) + (n:ℝ)/(log n)^3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      1+(n:ℝ)/(log n+C) ≤ Nat.primeCounting' n ∧
      (Nat.primeCounting' n : ℝ)*(log n-C) ≤ n := by
  obtain ⟨c,hc,H⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  refine ⟨2*(c+3),by linarith,?_⟩
  have A := (isLittleO_pow_log_id_atTop (n := 2)).bound (by norm_num : (0:ℝ) < 1)
  have T : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lo,hi,tendsto_natCast_atTop_atTop.eventually H.bound,
    tendsto_natCast_atTop_atTop.eventually A,
    T.eventually (eventually_ge_atTop (2*(c+3)))] with n l h u a hl
  have ln : 1 ≤ log n := by linarith
  have lp : 0 < log n := by linarith
  simp only [Nat.floor_natCast, Real.norm_eq_abs, abs_of_nonneg
    (show (0:ℝ) ≤ (n:ℝ)/log n^2 by positivity)] at u
  simp only [id_eq, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log n)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at a
  have v : 1 ≤ (n:ℝ)/log n^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using a)
  have w : (n:ℝ) / log n^3 / log n ≤ (n:ℝ)/log n^2 := by
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ log n ^ 2 - 1 by nlinarith)]
  have ll := div_le_div_of_nonneg_right l lp.le
  have hh := div_le_div_of_nonneg_right h lp.le
  rw [sub_div] at ll
  rw [add_div] at hh
  have q := sandwich n
  apply change_scale (by linarith) hl (Nat.cast_nonneg _)
  · linarith [(abs_le.mp u).1,q.2]
  · linarith [(abs_le.mp u).2,q.1]

end ZeroPrimes

namespace ZeroPrimes
open Real Filter Finset

lemma global_pnt
    (lo : ∀ᶠ n : ℕ in atTop, (n:ℝ) - (n:ℝ)/(log n)^3 ≤ Chebyshev.theta n)
    (hi : ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ (n:ℝ) + (n:ℝ)/(log n)^3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      1+(n:ℝ)/(log n+C) ≤ Nat.primeCounting' n ∧
      (Nat.primeCounting' n : ℝ)*(log n-C) ≤ n := by
  obtain ⟨c,hc,F⟩ := prime_asymp lo hi
  obtain ⟨m,hm⟩ := eventually_atTop.1 F
  have hc' : c ≤ c+(m:ℝ) := le_add_of_nonneg_right (by positivity)
  refine ⟨c+m,by linarith,?_⟩
  intro n hn
  have hl := log_natCast_nonneg n
  rcases le_or_gt m n with h|h
  · obtain ⟨a,b⟩ := hm n h
    exact ⟨le_trans (add_le_add_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
        (add_le_add_right hc' _)) _) a,
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hc' _) (by positivity)).trans b⟩
  · have lt : (n:ℝ) < m := by exact_mod_cast h
    have le : 2 ≤ (Nat.primeCounting' n:ℝ) := by
      exact_mod_cast (show 2 ≤ Nat.primeCounting' n from
        le_trans (by decide : 2 ≤ Nat.primeCounting' 4) (Nat.monotone_primeCounting' hn))
    have L := log_le_sub_one_of_pos (show (0:ℝ) < n by exact_mod_cast (show 0<n by omega))
    have u : (n:ℝ)/(log n+(c+m)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact ⟨by linarith, (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith)).trans (by positivity)⟩

lemma prime_log_bound {m n : ℕ} (hmn : m ≤ n) (hn : ¬ Nat.Prime n) :
    Chebyshev.theta n - Chebyshev.theta m ≤
      ((Nat.primeCounting' n:ℝ) - Nat.primeCounting' m)*log n := by
  have inc : m.primesLE ⊆ n.primesLE := Nat.primesLE_mono hmn
  have cut : Nat.primeCounting n = Nat.primeCounting' n := by
    change Nat.count Nat.Prime (n+1) = Nat.count Nat.Prime n
    rw [Nat.count_succ,if_neg hn,add_zero]
  have h : ∑ p ∈ n.primesLE \ m.primesLE, log p ≤
      ∑ _p ∈ n.primesLE \ m.primesLE, log n := by
    refine sum_le_sum fun p hp => ?_
    have a := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    exact log_le_log (by exact_mod_cast a.2.pos) (by exact_mod_cast a.1)
  rw [eq_sub_iff_add_eq.mpr (sum_sdiff (f := fun p : ℕ => log p) inc)] at h
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,cut] at h
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
  exact h.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (sandwich m).1 _) (log_natCast_nonneg n))

end ZeroPrimes

namespace ZeroPrimes
open Real Filter Finset

lemma drift_aux {b D B t p q v u c : ℝ}
    (hb : 3 ≤ b) (hd : 0 < D) (hB : B = b*D) (ht : 1 ≤ t)
    (hc : 1 ≤ c) (hv : 16 ≤ v) (hu : v ≤ u) (hw : u ≤ v+c+2)
    (hbig : 64*(c+2)*b ≤ v^2)
    (hp : p*v ≤ t*(B+D)) (hq : 2*B-D-2*b*B/v^3 ≤ (q-p)*u) :
    (t+2)*p < t*(q+D) := by
  have bp : 0 < b := by linarith
  have vp : 0 < v := by linarith
  have up : 0 < u := by linarith
  have tp : 0 < t := by linarith
  have h₁ : 2*b*B/v^3 ≤ D*u/4 := by
    rw [hB,div_le_div_iff₀ (by positivity) (by norm_num)]
    have scale : 4*b ≤ v^2 := by nlinarith
    have d : 8*b^2 ≤ u*v^3 := by
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 4*b) scale 2,
        mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ v^3),sq_nonneg b]
    nlinarith only [mul_le_mul_of_nonneg_left d hd.le]
  have h₂ : 2*B ≤ (q-p+D/2)*u := by nlinarith [mul_le_mul_of_nonneg_right hu hd.le]
  have h₃ : 2*(B+D)*u < (2*B+D*u/2)*v := by
    have k : 2*(b+1)*u < (2*b+u/2)*v := by
      have j := mul_le_mul_of_nonneg_left hw (show 0 ≤ b+1 by linarith)
      have a : 4*(b+1)*(c+2) < v^2/2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hu vp.le]
    rw [hB]
    nlinarith only [mul_lt_mul_of_pos_left k hd]
  have h₄ : 2*p*u < t*(2*B+D*u/2) := by
    apply lt_of_mul_lt_mul_right _ vp.le
    nlinarith only [mul_le_mul_of_nonneg_right hp up.le, mul_lt_mul_of_pos_left h₃ tp]
  apply lt_of_mul_lt_mul_right _ up.le
  nlinarith only [h₄, mul_le_mul_of_nonneg_left h₂ tp.le]

/-- Comparison of prime counts over two successive complete blocks.
The error at each endpoint can be charged to a fraction of D. -/
lemma drift {b D B t X Y : ℕ} {c : ℝ}
    (hb : 3 ≤ b) (hd : 1 < D) (hB : B = b*D)
    (ht : 1 ≤ t) (ht' : t+2 ≤ b) (hx : X = t*B+D) (hy : Y = (t+2)*B)
    (hc : 1 ≤ c) (hv : 16 ≤ log B - c)
    (hbig : 64*(c+2)*(b:ℝ) ≤ (log B-c)^2)
    (hp : (Nat.primeCounting' X:ℝ)*(log X-c) ≤ X)
    (hi : Chebyshev.theta X ≤ (X:ℝ) + (X:ℝ)/(log X)^3)
    (lo : (Y:ℝ) - (Y:ℝ)/(log Y)^3 ≤ Chebyshev.theta Y) :
    (t+2)*Nat.primeCounting' X < t*(Nat.primeCounting' Y + D) := by
  have db : D ≤ B := by rw [hB]; exact le_mul_of_one_le_left (by omega) (by omega)
  have BX : B ≤ X := by rw [hx]; exact le_add_right (le_mul_of_one_le_left (by omega) ht)
  have XY : X ≤ Y := by rw [hx,hy,add_mul]; omega
  have Yb : Y ≤ b*B := by rw [hy]; exact Nat.mul_le_mul_right B ht'
  have Y3 : Y ≤ 3*X := by
    have j := Nat.mul_le_mul_right B ht
    rw [hy,hx,add_mul]
    omega
  have bpos : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
  have xpos : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have L := log_le_log bpos (show (B:ℝ) ≤ X by exact_mod_cast BX)
  have R := log_le_log xpos (show (X:ℝ) ≤ Y by exact_mod_cast XY)
  have U : log Y ≤ log X - c + c + 2 := by
    have a := log_le_log (xpos.trans_le (show (X:ℝ) ≤ Y by exact_mod_cast XY))
      (show (Y:ℝ) ≤ 3*X by exact_mod_cast Y3)
    rw [log_mul (by norm_num) xpos.ne'] at a
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have vv : 16 ≤ log X-c := by linarith
  have scale : 64*(c+2)*(b:ℝ) ≤ (log X-c)^2 :=
    hbig.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have bB : (B:ℝ) = b*(D:ℝ) := by exact_mod_cast hB
  have xX : (X:ℝ) = t*(B:ℝ)+D := by exact_mod_cast hx
  have yY : (Y:ℝ) = ((t:ℝ)+2)*B := by exact_mod_cast hy
  have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0<D by omega)
  have nx : ¬ Nat.Prime Y := by
    rw [hy]
    exact Nat.not_prime_mul (by omega) (by omega)
  have drift0 := prime_log_bound XY nx
  have ex : (X:ℝ)/(log X)^3 ≤ (b:ℝ)*B/(log X-c)^3 := by
    refine div_le_div₀ (by positivity) (by exact_mod_cast XY.trans Yb)
      (pow_pos (by linarith) _) ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have ey : (Y:ℝ)/(log Y)^3 ≤ (b:ℝ)*B/(log X-c)^3 := by
    refine div_le_div₀ (by positivity) (by exact_mod_cast Yb)
      (pow_pos (by linarith) _) ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have g : 2*(B:ℝ)-D-2*b*B/(log X-c)^3 ≤
      ((Nat.primeCounting' Y:ℝ) - Nat.primeCounting' X)*log Y := by
    rw [mul_assoc (2:ℝ) (b:ℝ), mul_div_assoc]
    linarith
  have h := drift_aux (by exact_mod_cast hb : (3:ℝ) ≤ b) dp bB htR hc vv
    (by linarith : log X-c ≤ log Y) U scale
    (by nlinarith : (Nat.primeCounting' X:ℝ)*(log X-c) ≤ (t:ℝ)*((B:ℝ)+D)) g
  exact_mod_cast h

end ZeroPrimes

namespace ZeroBlocks
open Finset

lemma sandwich_pow {b : ℕ} (hb : 2 ≤ b) (r : ℕ) :
    (r+1)*(b-1)^r ≤ b^(r+1)-(b-1)^(r+1) ∧
    b^(r+1)-(b-1)^(r+1) ≤ (r+1)*b^r := by
  induction r with
  | zero => simp; omega
  | succ r ih =>
    have e : b^(r+1+1)-(b-1)^(r+1+1) =
        b*(b^(r+1)-(b-1)^(r+1)) + (b-1)^(r+1) := by
      have l := Nat.pow_le_pow_left (Nat.sub_le b 1) (r+1)
      have k := Nat.mul_le_mul_left b l
      have j : (b-1)^(r+1) ≤ b*(b-1)^(r+1) := le_mul_of_one_le_left (by omega) (by omega)
      rw [pow_succ' b (r+1),pow_succ' (b-1) (r+1),Nat.sub_mul,one_mul,Nat.mul_sub]
      omega
    rw [e]
    constructor
    · have h := Nat.mul_le_mul_left (b-1) ih.1
      have j := Nat.mul_le_mul_right (b^(r+1)-(b-1)^(r+1)) (Nat.sub_le b 1)
      rw [pow_succ' (b-1) r] at h j ⊢
      nlinarith only [h,j]
    · have h := Nat.mul_le_mul_left b ih.2
      have j := Nat.pow_le_pow_left (Nat.sub_le b 1) (r+1)
      rw [pow_succ' b r] at h j ⊢
      nlinarith only [h,j]

lemma weights {b r : ℕ} {δ : ℝ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hs : ((r:ℝ)+1)^2 ≤ δ/4*b) :
    let d := (r:ℝ)+1
    let D := (b^r:ℕ)
    let A := b^(r+1)-(b-1)^(r+1)
    let C := ∑ i ∈ range r, (b-1)^(i+1)
    let S := ∑ i ∈ range r, (b-1)^i
    (A:ℝ) ≤ d*D ∧ (d-δ/4)*D ≤ A ∧ (1-δ/4)*D ≤ C ∧
      (S:ℝ) ≤ δ/4*D ∧ d ≤ δ/4*b := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  intro d D A C S
  let W := (b-1)^(s+1)
  have bd : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have dd : 1 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α := ℝ) (s+1)]
  change d^2 ≤ δ/4*b at hs
  have P : (D:ℝ) = b * ((b^s:ℕ):ℝ) := by unfold D; rw [pow_succ']; push_cast; rfl
  have G : d * ((D:ℝ)-W) ≤ δ/4*D := by
    have H := (sandwich_pow hb s).2
    have H' : (D:ℝ)-W ≤ ((s:ℝ)+1)*(b^s:ℕ) := by
      have q := Nat.sub_le_iff_le_add.mp H
      rw [sub_le_iff_le_add]
      exact_mod_cast q
    have j : (s:ℝ)+1 ≤ d := by unfold d; push_cast; linarith
    have J := H'.trans (mul_le_mul_of_nonneg_right j (by positivity))
    have L := mul_le_mul_of_nonneg_left J (show 0 ≤ d by linarith)
    rw [P]
    rw [P] at L
    nlinarith only [L,mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ ((b^s:ℕ):ℝ) by positivity)]
  have l : (W:ℝ) ≤ D := by exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le b 1) (s+1)
  have z : (W:ℝ) ≤ C := by
    have : W ≤ C := by unfold C; rw [sum_range_succ]; unfold W; omega
    exact_mod_cast this
  have f : d*(W:ℝ) ≤ A := by unfold d; exact_mod_cast (sandwich_pow hb (s+1)).1
  refine ⟨by unfold d; exact_mod_cast (sandwich_pow hb (s+1)).2, by nlinarith only [f,G],
    by nlinarith only [G,z,mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr l)],?_,by nlinarith⟩
  have sl : S ≤ (s+1)*b^s := by
    calc
      _ ≤ ∑ _i ∈ range (s+1), b^s := sum_le_sum fun i hi =>
        (Nat.pow_le_pow_left (Nat.sub_le b 1) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hi)))
      _ = _ := by simp
  have sl' : (S:ℝ) ≤ ((s:ℝ)+1)*((b^s:ℕ):ℝ) := by exact_mod_cast sl
  rw [P]
  have h : (s:ℝ)+1 ≤ δ/4*b := by unfold d at dd hs; push_cast at dd hs; nlinarith
  exact sl'.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by positivity))

end ZeroBlocks

namespace ZeroPrimes

/-- At scale b^e the prime count per unit length, multiplied by b,
has first-order approximation 2*f-e. The identity
b = (2*f-e)*e*L + (f-e)^2*L controls both rounding errors. -/
lemma rates {f b L e c δ : ℝ} (hc : 1 ≤ c) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hl : 4096*(c+2) ≤ δ*L) (he : 16 ≤ δ*e) (hf : |f-e| ≤ 2)
    (hb : f^2*L = b) :
    16 ≤ e*L-c ∧ 64*(c+2)*b ≤ (e*L-c)^2 ∧ e^2 ≤ δ/4*b ∧
    2*f-e-δ < b/(e*L+(c+1)) ∧ b/(e*L-c) < 2*f-e+δ := by
  have lp : 0 < L := pos_of_mul_pos_right (by linarith : 0 < δ*L) hd.le
  have ep : 0 < e := pos_of_mul_pos_right (by linarith : 0 < δ*e) hd.le
  have large : 4096*(c+2) ≤ L := hl.trans (mul_le_of_le_one_left lp.le hd')
  have E : 16 ≤ e := he.trans (mul_le_of_le_one_left ep.le hd')
  have eL : L ≤ e*L := le_mul_of_one_le_left lp.le (by linarith)
  have V : 16 ≤ e*L-c := by linarith
  obtain ⟨le,ge⟩ := abs_le.mp hf
  have cp : 0 < c := by linarith
  have a : 4096*(c+2)*e ≤ δ*L*e := mul_le_mul_of_nonneg_right hl ep.le
  have j : 16*L ≤ δ*e*L := mul_le_mul_of_nonneg_right he lp.le
  have k : (2*f-e+δ)*c ≤ 2*e*(c+2) := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2*f-e+δ ≤ 2*e) cp.le]
  have z : (2*f-e-δ)*(c+1) ≤ 2*e*(c+2) := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2*f-e-δ ≤ 2*e)
      (by linarith : 0 ≤ c+1)]
  have err : (f-e)^2*L ≤ 4*L :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (f-e),abs_nonneg (f-e)]) lp.le
  refine ⟨V,?_,?_,?_,?_⟩
  · have U : b ≤ 4*e^2*L := by
      rw [← hb]
      exact mul_le_mul_of_nonneg_right (by nlinarith) lp.le
    have H := mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ e^2*L)
    have J := pow_le_pow_left₀ (by positivity : 0 ≤ e*L/2)
      (by linarith : e*L/2 ≤ e*L-c) 2
    have K := mul_le_mul_of_nonneg_left U (by linarith : 0 ≤ c+2)
    nlinarith only [H,J,K,show 0 ≤ (c+2)*e^2*L by positivity]
  · have H := mul_le_mul_of_nonneg_right hl (sq_nonneg f)
    have J : e^2 ≤ 4*f^2 := by nlinarith
    rw [← hb]
    nlinarith only [H,J,mul_le_mul_of_nonneg_right hc (sq_nonneg f),sq_nonneg f]
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith only [hb,a,z,j,lp,mul_nonneg (sq_nonneg (f-e)) lp.le]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith only [hb,a,k,j,lp,err]

end ZeroPrimes

namespace ZeroPrimes
open Real Filter Finset

lemma from_below {b B n : ℕ} {a c : ℝ} (hc : 1 ≤ c)
    (hp : 1+(n:ℝ)/(log n+c) ≤ Nat.primeCounting' n)
    (hr : a < (b:ℝ)/(log B+(c+1)))
    (hn : 4 ≤ n) (hu : n ≤ 2*B) :
    (b:ℝ)+a*n < b*(Nat.primeCounting' n:ℝ) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have B0 : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
  have L := log_le_log n0 (show (n:ℝ) ≤ 2*(B:ℝ) by exact_mod_cast hu)
  rw [log_mul (by norm_num) B0.ne'] at L
  have M : (b:ℝ)/(log B+(c+1)) ≤ (b:ℝ)/(log n+c) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith [log_natCast_nonneg n])
      (by linarith [log_two_lt_d9])
  have J := mul_lt_mul_of_pos_right (hr.trans_le M) n0
  have K := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) b)
  rw [div_mul_eq_mul_div] at J
  rw [mul_add,mul_one,← mul_div_assoc] at K
  linarith

lemma from_above {b B n : ℕ} {a c : ℝ}
    (hp : (Nat.primeCounting' n:ℝ)*(log n-c) ≤ n)
    (hv : 16 ≤ log B-c) (hr : (b:ℝ)/(log B-c) < a)
    (hB : 0 < B) (hn : B ≤ n) :
    (b:ℝ)*Nat.primeCounting' n < a*n := by
  have B0 : (0:ℝ) < B := by exact_mod_cast hB
  have n0 : (0:ℝ) < n := by exact_mod_cast (hB.trans_le hn)
  have L := log_le_log B0 (show (B:ℝ) ≤ n by exact_mod_cast hn)
  have R : (Nat.primeCounting' n:ℝ) ≤ n/(log B-c) := by
    apply (le_div_iff₀ (by linarith)).mpr
    exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans hp
  have J := mul_lt_mul_of_pos_right hr n0
  rw [div_mul_eq_mul_div,mul_div_assoc] at J
  exact (mul_le_mul_of_nonneg_left R (Nat.cast_nonneg b)).trans_lt J

lemma length_log (b r : ℕ) :
    log (↑(b^(r+1)) : ℝ) = ((r:ℝ)+1)*log b := by
  rw [Nat.cast_pow,log_pow]
  push_cast
  rfl

end ZeroPrimes

namespace ZeroPrimes
open Real Filter Finset OMA.S_oeis_a306526

lemma inside {b r : ℕ} {f c δ : ℝ} (hb : 4 ≤ b) (hr : 1 ≤ r)
    (hc : 1 ≤ c) (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 4096*(c+2) ≤ δ*log b)
    (he : 16 ≤ δ*((r:ℝ)+1)) (h : f^2*log b = b)
    (left : (r:ℝ)+1/2+δ ≤ f) (right : f < (r:ℝ)+3/4-δ)
    (hp : ∀ n : ℕ, 4 ≤ n →
      1+(n:ℝ)/(log n+c) ≤ Nat.primeCounting' n ∧
      (Nat.primeCounting' n : ℝ)*(log n-c) ≤ n) :
    ∃ L U : ℕ, 2 < L ∧ L < U ∧
      (∀ k : ℕ, 2 < k → k ≤ L → zeroDigitCount b k < Nat.primeCounting k) ∧
      (∀ k : ℕ, U ≤ k → Nat.primeCounting k < zeroDigitCount b k) ∧
      (∀ k : ℕ, L ≤ k → k ≤ U →
        zeroDigitCount b k + (∑ i ∈ range (r+1), (b-1)^(i+1)) = k+1) := by
  let B := b^(r+1)
  let D := b^r
  let d := (r:ℝ)+1
  let S := ∑ i ∈ range r, (b-1)^i
  let A := B-(b-1)^(r+1)
  have bd : (B:ℝ) = b*(D:ℝ) := by unfold B D; rw [pow_succ']; push_cast; rfl
  have B4 : 4 ≤ B := hb.trans (Nat.le_self_pow (by omega) _)
  have dp : (0:ℝ) < D := by exact_mod_cast (pow_pos (by omega : 0 < b) r)
  have e := rates hc hd hd' hl he (abs_le.mpr ⟨by linarith, by linarith⟩) h
  rw [← length_log] at e
  obtain ⟨v,_,small,inf,sup⟩ := e
  obtain ⟨_,lower,_,s,_⟩ := ZeroBlocks.weights (by omega : 2 ≤ b) hr small
  change (d-δ/4)*D ≤ (A:ℝ) at lower
  change (S:ℝ) ≤ δ/4*D at s
  apply ZeroBlocks.inner (by omega) B4
  · intro n n4 nB
    have low : (r:ℝ) < (b:ℝ)/(log B+(c+1)) := by linarith
    have p := from_below hc (hp n n4).1 low n4
      (show n ≤ 2*B by change n ≤ B at nB; omega)
    exact_mod_cast p
  · intro n hn
    change B+D ≤ n at hn
    have high : (b:ℝ)/(log B-c) < d - 1/2 - δ := by unfold d; linarith
    have p := from_above (hp n (by omega)).2 v high (by omega) (by omega)
    have nn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have nB : (B:ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
    have ns := (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) B)).trans
      (mul_le_mul_of_nonneg_right nB (by positivity))
    have L := mul_le_mul_of_nonneg_left lower nn.le
    have P := mul_lt_mul_of_pos_right p dp
    have g : 2*(B:ℝ)*((Nat.primeCounting' n:ℝ)+S)+(n:ℝ)*D < 2*(n:ℝ)*A := by
      rw [bd] at ns ⊢
      nlinarith only [P,L,ns,show 0 ≤ (n:ℝ)*δ*D by positivity]
    exact_mod_cast g

end ZeroPrimes

namespace ZeroPrimes
open Real Filter Finset OMA.S_oeis_a306526

lemma outside {b r : ℕ} {f c δ : ℝ} (hb : 4 ≤ b) (hr : 1 ≤ r)
    (hc : 1 ≤ c) (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 4096*(c+2) ≤ δ*log b)
    (he : 16 ≤ δ*((r:ℝ)+1)) (h : f^2*log b = b)
    (left : (r:ℝ)+1-1/4+δ ≤ f) (right : f < (r:ℝ)+1+1/2-δ)
    (hp : ∀ n : ℕ, 4 ≤ n →
      1+(n:ℝ)/(log n+c) ≤ Nat.primeCounting' n ∧
      (Nat.primeCounting' n : ℝ)*(log n-c) ≤ n)
    (htheta : ∀ n : ℕ, b ≤ n → (n:ℝ) - (n:ℝ)/(log n)^3 ≤ Chebyshev.theta n ∧
      Chebyshev.theta n ≤ (n:ℝ) + (n:ℝ)/(log n)^3) :
    ∃ i j : ℕ, 2 < i ∧ i < j ∧ Nat.primeCounting i < zeroDigitCount b i ∧
      zeroDigitCount b j < Nat.primeCounting j := by
  let B := b^(r+1)
  let D := b^r
  let d := (r:ℝ)+1
  let C := ∑ i ∈ range r, (b-1)^(i+1)
  let A := B-(b-1)^(r+1)
  have bd : (B:ℝ) = b*(D:ℝ) := by unfold B D; rw [pow_succ']; push_cast; rfl
  have bB : b ≤ B := Nat.le_self_pow (by omega) _
  have B4 := hb.trans bB
  have dp : (0:ℝ) < D := by exact_mod_cast (pow_pos (by omega : 0 < b) r)
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0<b by omega)
  have e := rates hc hd hd' hl he (abs_le.mpr ⟨by linarith, by linarith⟩) h
  rw [← length_log] at e
  obtain ⟨v,big,small,inf,_⟩ := e
  obtain ⟨upper,lower,k,_,sm⟩ := ZeroBlocks.weights (by omega : 2 ≤ b) hr small
  change (A:ℝ) ≤ d*D at upper
  change (d-δ/4)*D ≤ (A:ℝ) at lower
  change (1-δ/4)*(D:ℝ) ≤ C at k
  change d ≤ δ/4*(b:ℝ) at sm
  apply ZeroBlocks.outer (by omega) (show 2 < B by omega)
  · have low : d - 1/2 + δ < (b:ℝ)/(log B+(c+1)) := by unfold d; linarith
    have p := from_below hc (hp (2*B) (by omega)).1 low (by omega) le_rfl
    push_cast at p
    have W : (2*d-1+2*δ)*D < (Nat.primeCounting' (2*B):ℝ) := by
      rw [bd] at p
      apply lt_of_mul_lt_mul_left _ bp.le
      nlinarith only [p,bp]
    have s : 2*(A:ℝ) < (Nat.primeCounting' (2*B):ℝ)+C := by
      nlinarith only [W,k,upper,mul_pos hd dp]
    exact_mod_cast s
  · have eh : 16 ≤ δ*((r:ℝ)+1+1) := by linarith
    have z := rates hc hd hd' hl eh (abs_le.mpr ⟨by linarith, by linarith⟩) h
    have EN : log (↑(b*B):ℝ) = ((r:ℝ)+1+1)*log b := by
      unfold B
      rw [← pow_succ',length_log]
      push_cast
      rfl
    rw [← EN] at z
    have high : (b:ℝ)/(log (↑(b*B):ℝ)-c) < d - δ := by
      unfold d
      linarith [z.2.2.2.2]
    have Bn : 4 ≤ b*B := B4.trans (le_mul_of_one_le_left (by omega) (by omega))
    have p := from_above (hp (b*B) Bn).2 z.1 high (by omega) le_rfl
    push_cast at p
    have t : (Nat.primeCounting' (b*B):ℝ) < (d-δ)*B := by
      apply lt_of_mul_lt_mul_left _ bp.le
      nlinarith only [p]
    have q : (Nat.primeCounting' (b*B):ℝ) < ((b:ℝ)-1)*A := by
      rw [bd] at t
      nlinarith only [t,mul_le_mul_of_nonneg_left lower bp.le,upper,
        mul_le_mul_of_nonneg_right sm dp.le,show 0 ≤ δ*(b:ℝ)*D by positivity]
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ b by omega)] at q
    exact_mod_cast q
  · intro t h1 h2
    have X : b ≤ t*B+D := bB.trans (le_add_right (le_mul_of_one_le_left (by omega) h1))
    have Y : b ≤ (t+2)*B := bB.trans (le_mul_of_one_le_left (by omega) (by omega))
    exact drift (by omega) (Nat.one_lt_pow (by omega : r ≠ 0) (by omega : 1 < b))
      (show B = b*D by exact pow_succ' b r) h1 h2 rfl rfl hc v big
      (hp _ (hb.trans X)).2 (htheta _ X).2 (htheta _ Y).1

end ZeroPrimes

namespace ZeroPrimes
open Real Filter Finset Topology OMA.S_oeis_a306526

theorem signs_and_distribution
    (lo : ∀ᶠ n : ℕ in atTop, (n:ℝ) - (n:ℝ)/(log n)^3 ≤ Chebyshev.theta n)
    (hi : ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ (n:ℝ) + (n:ℝ)/(log n)^3) :
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  let M := fun b : ℕ => ∑ j ∈ range ⌈f b⌉₊, (b-1)^(j+1)
  (∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun n : ℕ => (((Icc 2 n).filter
      (fun b => l ≤ Int.fract (f b) ∧ Int.fract (f b) < u)).card : ℝ) / n)
      atTop (𝓝 (u-l))) ∧
  ∀ δ : ℝ, 0 < δ → δ < 1/8 → ∀ᶠ b : ℕ in atTop,
    ((1/2 + δ ≤ Int.fract (f b) ∧ Int.fract (f b) < 3/4 - δ) →
      ∃ L U : ℕ, 2 < L ∧ L < U ∧
        (∀ k : ℕ, 2 < k → k ≤ L → zeroDigitCount b k < Nat.primeCounting k) ∧
        (∀ k : ℕ, U ≤ k → Nat.primeCounting k < zeroDigitCount b k) ∧
        (∀ k : ℕ, L ≤ k → k ≤ U → zeroDigitCount b k + M b = k+1)) ∧
    ((Int.fract (f b) < 1/2 - δ ∨ 3/4 + δ ≤ Int.fract (f b)) →
      ∃ i j : ℕ, 2 < i ∧ i < j ∧ Nat.primeCounting i < zeroDigitCount b i ∧
        zeroDigitCount b j < Nat.primeCounting j) := by
  intro f M
  refine ⟨ZeroPhase.distribution,?_⟩
  intro δ hd hd'
  obtain ⟨c,hc,hp⟩ := global_pnt lo hi
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lo.and hi)
  have ftop : Tendsto f atTop atTop := ZeroPhase.root_top
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop N,
    ftop.eventually (eventually_ge_atTop (4+16/δ)),
    ZeroPhase.log_top.eventually (eventually_ge_atTop (4096*(c+2)/δ))] with b hb hnb large big
  have lg : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
  have hl : 4096*(c+2) ≤ δ*log b := by rw [mul_comm δ]; exact (div_le_iff₀ hd).mp big
  have eq : f b ^ 2 * log b = b := by
    unfold f
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ lg.ne']
  let m := ⌊f b⌋₊
  have fn : 0 ≤ f b := sqrt_nonneg _
  have fl : (m:ℝ) ≤ f b := Nat.floor_le fn
  have fu : f b < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h16 : 16/δ ≤ (m:ℝ) := by linarith
  have m2 : 2 ≤ m := by
    have l : (2:ℝ) ≤ m := by linarith [show 0 < 16/δ by positivity]
    exact_mod_cast l
  have he : 16 ≤ δ*(m:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hd).mp h16
  have hh : 16 ≤ δ*((m:ℝ)+1) := by linarith
  have frac : Int.fract (f b) = f b - (m:ℝ) := by
    unfold Int.fract m
    rw [← Int.natCast_floor_eq_floor fn,Int.cast_natCast]
  have t := fun n (h : b ≤ n) => hN n (hnb.trans h)
  constructor
  · intro a
    rw [frac] at a
    have ce : ⌈f b⌉₊ = m+1 := by
      rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel]
      push_cast
      exact ⟨by linarith [a.1],fu.le⟩
    unfold M
    rw [ce]
    exact inside hb (by omega : 1 ≤ m) hc hd (by linarith) hl hh eq
      (by linarith [a.1]) (by linarith [a.2]) hp
  · intro a
    rw [frac] at a
    rcases a with a|a
    · have hcast : ((m-1:ℕ):ℝ)+1 = m := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      exact outside hb (by omega : 1 ≤ m-1) hc hd (by linarith) hl
        (by rwa [hcast]) eq (by rw [hcast]; linarith) (by rw [hcast]; linarith) hp t
    · exact outside hb (by omega : 1 ≤ m) hc hd (by linarith) hl hh eq
        (by linarith) (by linarith) hp t

end ZeroPrimes

theorem main : H1 → H2 → OMA.R_oeis_a306526_R2.H2 :=
  ZeroPrimes.signs_and_distribution

end OMA.R_oeis_a306526_R2_H2_R2
