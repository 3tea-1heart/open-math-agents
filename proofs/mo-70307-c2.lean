import OMAStatements.S_mo_70307_c2
import Mathlib

/- 固定 k，构造 m 和 s，使得 s² 后的 n 个数都与 m 不互素，而 log m ≤ 6n/k。
   先选素因子都大于 k 的固定模数 q，使 a 和 a+1 同为单位的剩余类占比很小。
   令 s ≡ 1 (mod q)，再令 s ≡ 0 (mod p)，其中 p 遍历不整除 q 的小素数
   及上面少数剩余类中的素数。未覆盖的 i 的素因子都整除 q。
   最后用不同的辅助素数逐个覆盖这些 i，并用中国剩余定理合并。 -/

open Finset Filter Real ArithmeticFunction.vonMangoldt
open ArithmeticFunction hiding log
open LSeries
open scoped Topology

noncomputable section
namespace SquareGap

variable {q : ℕ} [NeZero q] {a : ZMod q}

private def wt (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime then residueClass a n else 0

omit [NeZero q] in
private lemma wt_nn (a : ZMod q) (n : ℕ) : 0 ≤ wt a n := by
  unfold wt
  split
  · exact residueClass_nonneg _ _
  · exact le_rfl

omit [NeZero q] in
private lemma wt_eq (a : ZMod q) {p : ℕ} (hp : p.Prime) (ha : (p : ZMod q) = a) :
    wt a p = log p := by
  simp [wt, hp, residueClass, ha, vonMangoldt_apply_prime hp]

private def mass (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i / i

-- 从 Mathlib 的等差数列 L 级数中扣除高次素数幂，它们的贡献一致有界。
private lemma series_est (ha : IsUnit a) :
    ∃ C : ℝ, ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      Summable (fun n : ℕ ↦ wt a n / (n : ℝ) ^ x) ∧
      |(∑' n : ℕ, wt a n / (n : ℝ) ^ x) - (q.totient : ℝ)⁻¹ / (x-1)| ≤ C := by
  have hc : ContinuousOn (fun t : ℝ ↦ (LFunctionResidueClassAux a t).re) (Set.Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ)
      (continuousOn_LFunctionResidueClassAux a) (fun _ _ ↦ trivial)
      |>.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ht.1
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.abs
  let g := fun n : ℕ ↦ (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hg : Summable g := summable_residueClass_non_primes_div a
  refine ⟨B + ∑' n, g n, fun {x} hx ↦ ?_⟩
  have hs : Summable (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ x) :=
    summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx.1
  have he : ∑' n : ℕ, residueClass a n / (n : ℝ) ^ x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x-1) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx.1,
      eqOn_LFunctionResidueClassAux ha (show (x : ℂ) ∈ {s : ℂ | 1 < s.re} from hx.1),
      sub_add_cancel, LSeries, LSeries.term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp [hn]
    · rfl
  let f := fun n : ℕ ↦ (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x
  have hf0 (n) : 0 ≤ f n := by
    dsimp [f]
    positivity [residueClass_nonneg a n]
  have hf1 (n) : f n ≤ g n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f, g]
    apply div_le_div_of_nonneg_left (by positivity [residueClass_nonneg a n]) (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hx.1.le
  have hf := Summable.of_nonneg_of_le hf0 hf1 hg
  have heq : (fun n : ℕ ↦ wt a n / (n : ℝ) ^ x) =
      (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ x) - f := by
    ext n
    simp [wt, f]
    split <;> simp
  rw [heq]
  refine ⟨hs.sub hf, ?_⟩
  change |(∑' n : ℕ, (residueClass a n / (n : ℝ)^x - f n)) - _| ≤ _
  rw [hs.tsum_sub hf, he, add_sub_right_comm, add_sub_cancel_right]
  exact (abs_sub _ _).trans (add_le_add
    (hB (Set.mem_image_of_mem _ (Set.mem_Icc_of_Ioc hx)))
    (by rw [abs_of_nonneg (tsum_nonneg hf0)]; exact hf.tsum_le_tsum hf1 hg))

-- 取 t = 4 / log N。在 N 之前以指数 1+t 控制部分和，
-- 在 N 之后以同一指数控制指数 1+2t 的尾和。
private lemma mass_compare {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {N : ℕ} (hN : 1 < (N : ℝ)) {t : ℝ} (ht : 0 < t) (he : log N * t = 4)
    (h1 : Summable fun n : ℕ ↦ f n / (n : ℝ) ^ (1+t))
    (h2 : Summable fun n : ℕ ↦ f n / (n : ℝ) ^ (1+2*t)) :
    mass f N ≤ 81 * ∑' n : ℕ, f n / (n : ℝ) ^ (1+t) ∧
    (∑' n : ℕ, f n / (n : ℝ) ^ (1+2*t)) ≤
      mass f N + (1/16) * ∑' n : ℕ, f n / (n : ℝ) ^ (1+t) := by
  have hx : (N : ℝ) ^ t = exp 1 ^ 4 := by
    rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < N), he, ← Real.exp_nat_mul]
    norm_num
  constructor
  · refine le_trans ?_ <| mul_le_mul_of_nonneg_left
      (h1.sum_le_tsum (range (N+1)) (fun i _ ↦ by positivity [hf i])) (by norm_num : (0:ℝ) ≤ 81)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rcases i.eq_zero_or_pos with rfl | hi0
    · simp [Real.zero_rpow (show 1+t ≠ 0 by linarith)]
    have hh : (i:ℝ)^t ≤ 81 := calc
      _ ≤ (N:ℝ)^t := Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (mem_range_succ_iff.mp hi)) ht.le
      _ ≤ 3 ^ 4 := hx.le.trans (by gcongr; linarith [Real.exp_one_lt_d9])
      _ = _ := by norm_num
    rw [Real.rpow_add (by positivity : (0:ℝ) < i), Real.rpow_one, ← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (hf i) (Nat.cast_nonneg (α := ℝ) i))]
  · let g := fun i : ℕ ↦ if i ∈ range (N+1) then f i / i else 0
    have hgz : ∀ i ∉ range (N+1), g i = 0 := fun i hi ↦ if_neg hi
    have hg : Summable g := summable_of_ne_finset_zero hgz
    have hmg : mass f N = ∑' i, g i := by
      rw [tsum_eq_sum hgz]
      exact sum_congr rfl fun i hi ↦ (if_pos hi).symm
    rw [hmg, ← tsum_mul_left, ← hg.tsum_add (h1.mul_left _)]
    refine h2.tsum_le_tsum (fun i ↦ ?_) (hg.add (h1.mul_left _))
    by_cases hi : i ∈ range (N+1)
    · rw [show g i = f i / i from if_pos hi]
      refine le_add_of_le_of_nonneg ?_ (by positivity [hf i])
      rcases i.eq_zero_or_pos with rfl | hi0
      · simp [Real.zero_rpow (show 1+2*t ≠ 0 by linarith)]
      apply div_le_div_of_nonneg_left (hf i) (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hi0)
        (show (1:ℝ) ≤ 1 + 2*t by linarith)
    · rw [hgz i hi, zero_add]
      have hin : (N:ℝ) ≤ i := Nat.cast_le.mpr (by simp at hi; omega)
      have hh : 16 ≤ (i:ℝ)^t := calc
        _ = (2:ℝ) ^ 4 := by norm_num
        _ ≤ (N:ℝ)^t := by rw [hx]; gcongr; linarith [Real.exp_one_gt_d9]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hin ht.le
      have hi0 : (0:ℝ) < i := by linarith
      rw [show 1+2*t = 1+t+t by ring, Real.rpow_add hi0, div_mul_eq_div_div]
      exact (div_le_div_of_nonneg_left (by positivity [hf i]) (by norm_num) hh).trans_eq (by ring)

private lemma log_top : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma mass_bounds (ha : IsUnit a) :
    ∀ᶠ n : ℕ in atTop, (q.totient : ℝ)⁻¹ * log n / 10 ≤ mass (wt a) n ∧
      mass (wt a) n ≤ 22 * (q.totient : ℝ)⁻¹ * log n := by
  obtain ⟨C, h⟩ := series_est ha
  let d := (q.totient : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  filter_upwards [log_top.eventually (eventually_ge_atTop 8),
    log_top.eventually (eventually_ge_atTop (200*C/d)), eventually_gt_atTop 1] with n hn hc hn1
  have hp : 0 < log n := by linarith
  have hC : 200*C ≤ d*log n := (div_le_iff₀' hd).mp hc
  let t := 4 / log n
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by unfold t; rw [div_le_iff₀ hp]; linarith
  obtain ⟨hs1, hu⟩ := h (x := 1+t) ⟨by linarith, by linarith⟩
  obtain ⟨hs2, hl⟩ := h (x := 1+2*t) ⟨by linarith, by linarith⟩
  have hh := mass_compare (wt_nn a) (Nat.one_lt_cast.mpr hn1) ht (by unfold t; field_simp) hs1 hs2
  rw [show 1+t-1=t by ring, show (q.totient:ℝ)⁻¹ / t = d * log n / 4 by
    unfold t d; field_simp] at hu
  rw [show 1+2*t-1=2*t by ring, show (q.totient:ℝ)⁻¹ / (2*t) = d * log n / 8 by
    unfold t d; field_simp; ring] at hl
  change d * log n / 10 ≤ _ ∧ _ ≤ 22 * d * log n
  constructor <;> linarith only [hh.1, hh.2, (abs_le.mp hu).2, (abs_le.mp hl).1,
    hC, mul_pos hd hp]

-- 如果所有充分大的部分和都大于 εn，分部求和给出与加权上界矛盾的下界。
private lemma small_sums (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, mass f n ≤ ε/2 * log n) :
    ∃ᶠ n : ℕ in atTop, (∑ i ∈ range (n+1), f i) ≤ ε*n := by
  by_contra! hbad
  obtain ⟨m, hm⟩ := eventually_atTop.1 hbad
  let S := fun n ↦ ∑ i ∈ range (n+1), f i
  let k := m+1
  let B := S k / k + ε * (harmonic k : ℝ) - mass f k
  have hl (n : ℕ) (hn : k ≤ n) :
      S n / n + ε * (harmonic n : ℝ) ≤ mass f n + B := by
    induction n, hn using Nat.le_induction with
    | base => unfold B; linarith
    | succ n hn ih =>
      have sn : S (n+1) = S n + f (n+1) := by simp [S, sum_range_succ]
      have mn : mass f (n+1) = mass f n + f (n+1) / (↑(n+1) : ℝ) := by
        unfold mass; rw [sum_range_succ]
      have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold k at hn; omega)
      have hs : ε * n < S n := hm n (by unfold k at hn; omega)
      rw [sn, mn, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_div, mul_add]
      have hx : S n / (↑(n+1):ℝ) + ε * (↑(n+1):ℝ)⁻¹ ≤ S n / n := by
        push_cast
        field_simp
        nlinarith
      linarith
  obtain ⟨n, hn, hmass, hn1, hbig⟩ := ((eventually_ge_atTop k).and (h.and
    ((eventually_ge_atTop 1).and (log_top.eventually (eventually_gt_atTop (2*B/ε)))))).exists
  have hnon : 0 ≤ S n / (n:ℝ) := div_nonneg (sum_nonneg (fun i _ ↦ hf i)) (by positivity)
  have hh : log n ≤ (harmonic n : ℝ) :=
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ n))).trans (log_add_one_le_harmonic n)
  linarith only [hl n hn, hmass, hnon, (div_lt_iff₀' hε).mp hbig, mul_le_mul_of_nonneg_left hh hε.le]

open scoped Classical in
private def good (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun a ↦ IsUnit a ∧ IsUnit (a+1)

private lemma mem_good : a ∈ good q ↔ IsUnit a ∧ IsUnit (a+1) := by
  simp [good]

private lemma good_mul {p : ℕ} [NeZero p] (hc : p.Coprime q) :
    (good (p*q)).card ≤ (good p).card * (good q).card := by
  let e := ZMod.chineseRemainder hc
  rw [← card_product]
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro b hb
  have h := mem_good.mp hb
  have h1 := h.1.map e
  have h2 := h.2.map e
  rw [map_add, map_one] at h2
  exact mem_product.mpr ⟨mem_good.mpr ⟨h1.map (RingHom.fst _ _), h2.map (RingHom.fst _ _)⟩,
    mem_good.mpr ⟨h1.map (RingHom.snd _ _), h2.map (RingHom.snd _ _)⟩⟩

private lemma good_prime {p : ℕ} [NeZero p] (hp : p.Prime) : (good p).card ≤ p-2 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : good p ⊆ ((univ : Finset (ZMod p)).erase 0).erase (-1) := by
    intro b hb
    obtain ⟨h1, h2⟩ := mem_good.mp hb
    have hn : b ≠ -1 := by
      intro he
      exact h2.ne_zero (by rw [he, neg_add_cancel])
    simp [hn, h1.ne_zero]
  have hn : (-1 : ZMod p) ∈ univ.erase 0 := by simp
  refine (card_le_card h).trans ?_
  rw [card_erase_of_mem hn, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  omega

private lemma good_congr {p : ℕ} [NeZero p] (h : q = p) :
    (good q).card = (good p).card := by subst p; rfl

-- 每加入素因子 p，至多保留 p-2 个单位类。用素数倒数和估计总比例。
private lemma good_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (h0 : (∏ p ∈ s, p) ≠ 0) :
    let : NeZero (∏ p ∈ s, p) := ⟨h0⟩
    (1 + ∑ p ∈ s, (1:ℝ) / p) * (good (∏ p ∈ s, p)).card ≤
      (∏ p ∈ s, p).totient := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, add_zero, one_mul, Nat.totient_one, Nat.cast_one]
    exact Nat.cast_le_one.mpr ((card_le_univ _).trans (ZMod.card 1).le)
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' (r) (hr : r ∈ s) := hs r (mem_insert_of_mem hr)
    let m := ∏ r ∈ s, r
    have hm : m ≠ 0 := (prod_pos (fun r hr ↦ (hs' r hr).pos)).ne'
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero m := ⟨hm⟩
    have hc : p.Coprime m := Nat.coprime_prod_right_iff.mpr fun r hr ↦
      (Nat.coprime_primes hp (hs' r hr)).mpr (by rintro rfl; contradiction)
    specialize ih hs' hm
    let A := 1 + ∑ r ∈ s, (1:ℝ) / r
    have hA : 1 ≤ A := le_add_of_nonneg_right (sum_nonneg (fun _ _ ↦ by positivity))
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p:ℝ) := by linarith
    have hstep : (A + 1/(p:ℝ)) * (p-2:ℝ) ≤ (p-1:ℝ)*A := by
      have hle : 1/(p:ℝ) * (p-2:ℝ) ≤ 1 := by field_simp; linarith
      linarith
    simp only [prod_insert hps, sum_insert hps, ← add_assoc, add_right_comm (1:ℝ) (1 / (p:ℝ))]
    have : NeZero (∏ r ∈ insert p s, r) := ⟨h0⟩
    rw [good_congr (show (∏ r ∈ insert p s, r) = p*m from prod_insert hps)]
    change (A + 1/p) * (good (p*m)).card ≤ ((p*m).totient : ℝ)
    rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    calc
      _ ≤ (A + 1/p) * (((p-2 : ℕ):ℝ) * (good m).card) := by
        have hcard := (good_mul hc).trans (Nat.mul_le_mul_right _ (good_prime hp))
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
      _ = (A + 1/p) * (p-2:ℝ) * (good m).card := by
        rw [Nat.cast_sub hp.two_le, Nat.cast_two, mul_assoc]
      _ ≤ ((p-1:ℝ)*A) * (good m).card := by gcongr
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by linarith)

private lemma primes_sum (k : ℕ) (B : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ k < p) ∧ B < ∑ p ∈ s, (1:ℝ)/p := by
  let f := {p : ℕ | p.Prime}.indicator (fun p ↦ (1:ℝ)/p)
  have hf : ∀ i, 0 ≤ f i := fun i ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := B + ∑ i ∈ range (k+1), f i) hf (fun n ↦ ?_)
  let s := range n \ range (k+1)
  have hle := h (s.filter Nat.Prime) (fun p hp ↦
    ⟨(mem_filter.mp hp).2, by have := (mem_sdiff.mp (mem_filter.mp hp).1).2; simp at this; omega⟩)
  have hsum : ∑ p ∈ s, f p ≤ B := by
    rw [sum_filter] at hle
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
    intro p _
    by_cases hp : p.Prime <;> simp [f, hp]
  have hsub : range n ⊆ s ∪ range (k+1) := by unfold s; grind
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hf i)).trans ?_
  rw [sum_union (show Disjoint s (range (k+1)) from sdiff_disjoint)]
  exact add_le_add hsum le_rfl

private def badWeight (q : ℕ) [NeZero q] (p : ℕ) := ∑ a ∈ good q, wt a p

private lemma bad_nn (p : ℕ) : 0 ≤ badWeight q p :=
  sum_nonneg (fun a _ ↦ wt_nn a p)

private lemma bad_small {ε : ℝ} (hε : 0 < ε)
    (hq : 44 * ((good q).card : ℝ) ≤ ε * q.totient) :
    ∃ᶠ n : ℕ in atTop, (∑ p ∈ range (n+1), badWeight q p) ≤ ε*n := by
  apply small_sums _ bad_nn hε
  have h : ∀ᶠ n : ℕ in atTop, ∀ a ∈ good q,
      mass (wt a) n ≤ 22 * (q.totient:ℝ)⁻¹ * log n :=
    (eventually_all_finset _).mpr fun a ha ↦
      (mass_bounds (mem_good.mp ha).1).mono (fun _ hn ↦ hn.2)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  calc
    _ = ∑ a ∈ good q, mass (wt a) n := by
      simp only [mass, badWeight, sum_div]
      rw [sum_comm]
    _ ≤ ∑ _a ∈ good q, 22 * (q.totient:ℝ)⁻¹ * log n := sum_le_sum hn
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (Nat.one_le_cast.mpr hn1))
      have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
      field_simp
      linarith

private lemma choose_modulus (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∃ _ : NeZero q, 1 < q ∧ (∀ p : ℕ, p.Prime → p ∣ q → k < p) ∧
      ∃ᶠ n : ℕ in atTop, (∑ p ∈ range (n+1), badWeight q p) ≤ ε*n := by
  obtain ⟨s, hs, ht⟩ := primes_sum k (44/ε)
  let m := ∏ p ∈ s, p
  have hm : 0 < m := prod_pos (fun p hp ↦ (hs p hp).1.pos)
  have hm1 : 1 < m := by
    have hn : s.Nonempty := by
      by_contra! he
      rw [he, sum_empty] at ht
      exact (not_lt.mpr (by positivity)) ht
    obtain ⟨p,hp⟩ := hn
    exact (hs p hp).1.one_lt.trans_le (Nat.le_of_dvd hm (dvd_prod_of_mem (fun i ↦ i) hp))
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨m, inferInstance, hm1, ?_, bad_small hε ?_⟩
  · intro p hp hd
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun i ↦ i)).mp hd
    have := (Nat.dvd_prime (hs r hr).1).mp hpr
    exact (this.resolve_left hp.ne_one).symm ▸ (hs r hr).2
  · have hb := good_bound s (fun p hp ↦ (hs p hp).1) hm.ne'
    calc
      _ ≤ (ε * (1 + ∑ p ∈ s, (1:ℝ) / p)) * (good m).card :=
        mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀' hε).mp ht]) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hε.le

-- 辅助素数取自固定等差数列，模数不随区间长度变化。
private def stock (q n : ℕ) : Finset ℕ :=
  (range (n^250+1)).filter fun p ↦ n < p ∧ p.Prime ∧ p ≡ 1 [MOD q]

omit [NeZero q] in
private lemma stock_mass (n : ℕ) (hn : 1 < n) :
    mass (wt (1 : ZMod q)) (n^250) ≤ mass (wt (1 : ZMod q)) n +
      (stock q n).card * (250*log n/n) := by
  let f := fun i ↦ wt (1 : ZMod q) i / (i : ℝ)
  have h0 (i) : 0 ≤ f i := div_nonneg (wt_nn ..) (by positivity)
  have hsub : range (n+1) ⊆ range (n^250+1) :=
    range_mono (Nat.succ_le_succ (Nat.le_self_pow (by decide) _))
  have hu : ∑ i ∈ range (n^250+1), f i ≤
      ∑ i ∈ range (n+1) ∪ stock q n, f i := by
    apply le_of_eq
    symm
    apply sum_subset
    · exact union_subset hsub (filter_subset ..)
    intro i hi hi'
    have hi1 : n < i := by
      exact lt_of_not_ge (fun h ↦ hi' (mem_union_left _ (mem_range_succ_iff.mpr h)))
    by_cases hp : i.Prime
    · have hne : (i:ZMod q) ≠ 1 := by
        intro he
        have he' : i ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he)
        exact hi' (mem_union_right _ (mem_filter.mpr ⟨hi, hi1, hp, he'⟩))
      simp [f, wt, residueClass, hne]
    · simp [f, wt, hp]
  have hdis : Disjoint (range (n+1)) (stock q n) := by
    exact disjoint_left.mpr fun i hi hi' ↦
      (not_lt.mpr (mem_range_succ_iff.mp hi)) (mem_filter.mp hi').2.1
  rw [sum_union hdis] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi, hi1, hp, he⟩ := mem_filter.mp hi
  have he' : (i:ZMod q) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr he
  unfold f
  rw [wt_eq _ hp he']
  apply div_le_div₀ (by have := log_nonneg (Nat.one_le_cast.mpr hn.le); positivity) _
    (by positivity) (Nat.cast_le.mpr hi1.le)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (mem_range_succ_iff.mp hi))
  rw [Nat.cast_pow, Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

private lemma stock_size (q : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, (q.totient:ℝ)⁻¹ * n ≤ (stock q n).card * (250:ℝ) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (mass_bounds (a := (1:ZMod q)) isUnit_one)
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 1] with n hn hn1
  have hlo := (hm (n^250) (hn.trans (Nat.le_self_pow (by decide) n))).1
  rw [Nat.cast_pow, Real.log_pow] at hlo
  norm_num at hlo
  have hl : 0 < log n := log_pos (Nat.one_lt_cast.mpr hn1)
  have hnn : 0 < (n:ℝ) := by positivity
  have hd : 0 < (q.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  have hi : (q.totient:ℝ)⁻¹ * log n ≤ (stock q n).card * (250*log n/n) := by
    linarith only [hlo, (hm n hn).2, stock_mass (q:=q) n hn1, mul_pos hd hl]
  field_simp at hi
  rw [inv_mul_eq_div]
  exact hi

private def exceptional (q n : ℕ) : Finset ℕ :=
  (Nat.smoothNumbersUpTo n (q+1)).filter (fun i ↦ ∀ p ∈ i.primeFactorsList, p ∣ q)

private lemma exceptional_cost (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((exceptional q n).card:ℝ) * (250*log n) ≤ ε*n := by
  let D : ℝ := 2 ^ (q+1).primesBelow.card
  have hD : 0 < D := by unfold D; positivity
  have ho := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (show 0 < ε / (D*250) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_ge_atTop 1] with n hn hn1
  have hp : 0 ≤ log n := log_nonneg (Nat.one_le_cast.mpr hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg hp, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hs : (n.sqrt : ℝ) ≤ √(n:ℝ) :=
    Real.le_sqrt (by positivity) (by positivity) |>.mpr (by exact_mod_cast Nat.sqrt_le' n)
  have hcard : ((exceptional q n).card:ℝ) ≤ D * (n.sqrt:ℝ) := by
    unfold D
    exact_mod_cast (card_filter_le _ _).trans (Nat.smoothNumbersUpTo_card_le n (q+1))
  calc
    _ ≤ D * √(n:ℝ) * (250 * (ε / (D*250) * √(n:ℝ))) := by
      apply mul_le_mul (hcard.trans (mul_le_mul_of_nonneg_left hs hD.le)) _ (by positivity)
        (by positivity)
      gcongr
    _ = ε * n := by
      have he := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
      field_simp
      nlinarith [congrArg (fun x ↦ ε * x) he]

private lemma enough_stock (q : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, (exceptional q n).card ≤ (stock (4*q) n).card := by
  have hd : 0 < ((4*q).totient:ℝ)⁻¹ := inv_pos.mpr
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by have := NeZero.pos q; positivity)))
  filter_upwards [stock_size (4*q), exceptional_cost q hd, log_top.eventually
    (eventually_ge_atTop 1)] with n hs he hn
  have hi : ((exceptional q n).card:ℝ) * 250 ≤ (stock (4*q) n).card * (250:ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : (250:ℝ) ≤ 250 * log n)
      (by positivity)) (he.trans hs)
  exact_mod_cast (le_of_mul_le_mul_right hi (by norm_num))

omit [NeZero q] in
private lemma make_root {i n r : ℕ} (hq : ∀ p : ℕ, p.Prime → p ∣ q → 2 < p)
    (hi : i ∈ exceptional q n) (hr : r.Prime) (hc : r ≡ 1 [MOD 4*q]) :
    ∃ x : ℕ, r ∣ x^2 + i := by
  have : Fact r.Prime := ⟨hr⟩
  have hr4 : r % 4 = 1 := (hc.of_dvd (dvd_mul_right 4 q) : r % 4 = 1 % 4)
  obtain ⟨hi', hd⟩ := mem_filter.mp hi
  have hi0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hi').2
  have hp (p : ℕ) (hp : p ∈ i.primeFactorsList) : IsSquare (p : ZMod r) := by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have : Fact p.Prime := ⟨hpp⟩
    have hd' := hd p hp
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hr4 (hq p hpp hd').ne']
    have he := (ZMod.natCast_eq_natCast_iff r 1 p).mpr
      (hc.of_dvd (hd'.trans (dvd_mul_left q 4)))
    rw [he, Nat.cast_one]
    exact IsSquare.one
  have hprod (l : List ℕ) (h : ∀ p ∈ l, IsSquare (p : ZMod r)) :
      IsSquare (l.prod : ZMod r) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, Nat.cast_mul]
      exact (h a List.mem_cons_self).mul (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
  have hs := hprod _ hp
  rw [Nat.prod_primeFactorsList hi0] at hs
  have hm : IsSquare (-1 : ZMod r) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := hm.mul hs
  refine ⟨u.val, (ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, sq, ← hu, neg_one_mul, neg_add_cancel]

private lemma extra_cover (q n : ℕ) (hq : ∀ p : ℕ, p.Prime → p ∣ q → 2 < p)
    (hsize : (exceptional q n).card ≤ (stock (4*q) n).card) :
    ∃ D r : ℕ, 0 < D ∧ (∀ p : ℕ, p.Prime → p ∣ D → n < p) ∧
      log D ≤ (exceptional q n).card * (250*log n) ∧
      ∀ i ∈ exceptional q n, ¬ Nat.Coprime (r^2+i) D := by
  let E := exceptional q n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥E) (β := ↥(stock (4*q) n)) (by simpa [E] using hsize)
  let P := fun i : ↥E ↦ (e i).val
  have hP (i : ↥E) : P i ≤ n^250 ∧ n < P i ∧ (P i).Prime ∧ P i ≡ 1 [MOD 4*q] := by
    obtain ⟨h, h'⟩ := mem_filter.mp (e i).property
    exact ⟨mem_range_succ_iff.mp h, h'⟩
  have hr (i : ↥E) := (hP i).2.2.1
  choose x hx using fun i : ↥E ↦ make_root hq i.property (hr i) (hP i).2.2.2
  have hpair : Set.Pairwise (↑(univ : Finset ↥E) : Set ↥E) (Function.onFun Nat.Coprime P) := by
    intro i _ j _ hne
    exact (Nat.coprime_primes (hr i) (hr j)).mpr (fun h ↦ hne (e.injective (Subtype.ext h)))
  obtain ⟨r, hr'⟩ := Nat.chineseRemainderOfFinset x P univ (fun i _ ↦ (hr i).ne_zero) hpair
  refine ⟨∏ i, P i, r, prod_pos (fun i _ ↦ (hr i).pos), ?_, ?_, ?_⟩
  · intro p hp hd
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff P).mp hd
    have he := ((Nat.dvd_prime (hr i)).mp hi).resolve_left hp.ne_one
    exact he.symm ▸ (hP i).2.1
  · rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ by exact_mod_cast (hr i).ne_zero)]
    calc
      _ ≤ ∑ _i : ↥E, 250 * log n := by
        apply sum_le_sum
        intro i _
        have hh := Real.log_le_log (Nat.cast_pos.mpr (hr i).pos) (Nat.cast_le.mpr (hP i).1)
        rw [Nat.cast_pow, Real.log_pow] at hh
        norm_num at hh
        exact hh
      _ = _ := by simp [E]
  · intro i hi
    let j : ↥E := ⟨i,hi⟩
    exact Nat.not_coprime_of_dvd_of_dvd (hr j).one_lt
      ((((hr' j (mem_univ _)).pow 2).add_right i).dvd_iff (dvd_refl _ ) |>.mpr (hx j))
      (dvd_prod_of_mem P (mem_univ j))

-- 令平方根在这些素数模下为零，在 q 模下为一。
private def zeros (q k n : ℕ) := (Nat.primesLE n).filter fun p ↦
  ¬ p ∣ q ∧ (p ≤ n/k ∨ (p+1).Coprime q)

private lemma mem_zeros {p q k n : ℕ} : p ∈ zeros q k n ↔
    (p ≤ n ∧ p.Prime) ∧ ¬ p ∣ q ∧ (p ≤ n/k ∨ (p+1).Coprime q) := by
  simp only [zeros, mem_filter, Nat.mem_primesLE]

private lemma zero_cost (q k n : ℕ) [NeZero q] :
    log ((∏ p ∈ zeros q k n, p : ℕ) : ℝ) ≤
      3 * ((n:ℝ) / k) + ∑ p ∈ range (n+1), badWeight q p := by
  rw [Nat.cast_prod, Real.log_prod (by
    intro p hp
    exact_mod_cast (mem_zeros.mp hp).1.2.ne_zero)]
  rw [← sum_filter_add_sum_filter_not (zeros q k n) (fun p ↦ p ≤ n/k)]
  apply add_le_add
  · have hsub : (zeros q k n).filter (fun p ↦ p ≤ n/k) ⊆ Nat.primesLE (n/k) := by
      intro p hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hle, (mem_zeros.mp hp).1.2⟩
    calc
      _ ≤ ∑ p ∈ Nat.primesLE (n/k), log p := sum_le_sum_of_subset_of_nonneg hsub
        fun _ hp _ ↦ log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_le)
      _ = Chebyshev.theta (n/k : ℕ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ log 4 * ((n/k : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ _ := mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)])
        Nat.cast_div_le (by positivity) (by norm_num)
  · have hsub : (zeros q k n).filter (fun p ↦ ¬p ≤ n/k) ⊆ range (n+1) := by
      intro p hp
      exact mem_range_succ_iff.mpr (mem_zeros.mp (mem_filter.mp hp).1).1.1
    refine le_trans (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ bad_nn _))
    intro p hp
    obtain ⟨hz,hn⟩ := mem_filter.mp hp
    obtain ⟨⟨_,hpr⟩,hd,hc⟩ := mem_zeros.mp hz
    have hgood : (p : ZMod q) ∈ good q := by
      apply mem_good.mpr
      refine ⟨(ZMod.isUnit_iff_coprime ..).mpr (hpr.coprime_iff_not_dvd.mpr hd), ?_⟩
      simpa using (ZMod.isUnit_iff_coprime (p+1) q).mpr (hc.resolve_left hn)
    exact (wt_eq _ hpr (rfl : (p:ZMod q) = p)).symm.le.trans
      (single_le_sum (f := fun a ↦ wt a p) (fun a _ ↦ wt_nn a p) hgood)

-- 若 i 含有不整除 q 的素因子 p，则未被小素数覆盖意味着 p > n/k。
-- 此时余因子若大于 1，就有一个不超过 k 的素因子，仍会被覆盖。
private lemma classify {k n i : ℕ} (hk : 2 ≤ k) (hn : k*k ≤ n)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → k < p)
    (hi : 1 ≤ i) (hin : i ≤ n) (hc : (i+1).Coprime q)
    (hz : i.Coprime (∏ p ∈ zeros q k n, p)) : i ∈ exceptional q n := by
  have hk0 : 0 < k := by omega
  have hn1 : k ≤ n/k := (Nat.le_div_iff_mul_le hk0).mpr hn
  have avoid (p : ℕ) (hp : p.Prime) (hd : p ∣ i) (hpq : ¬ p ∣ q)
      (ha : p ≤ n/k ∨ (p+1).Coprime q) : False := by
    have hm : p ∈ zeros q k n := mem_zeros.mpr
      ⟨⟨(Nat.le_of_dvd hi hd).trans hin, hp⟩, hpq, ha⟩
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd
      (dvd_prod_of_mem (fun x ↦ x) hm) hz
  have all_dvd (p : ℕ) (hp : p.Prime) (hd : p ∣ i) : p ∣ q := by
    by_contra h
    have hgt : n/k < p := lt_of_not_ge (fun ha ↦ avoid p hp hd h (.inl ha))
    have hmul := (Nat.div_lt_iff_lt_mul hk0).mp hgt
    obtain ⟨b,hb⟩ := hd
    by_cases he : b = 1
    · rw [he, mul_one] at hb
      exact avoid p hp (by rw [hb]) h (.inr (by rwa [← hb]))
    obtain ⟨r,hr,hrb⟩ := Nat.exists_prime_and_dvd he
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hb; omega)
    have hbk : b < k := lt_of_mul_lt_mul_left (by rw [← hb]; exact hin.trans_lt hmul)
      (Nat.zero_le p)
    have hrk := (Nat.le_of_dvd hb0 hrb).trans hbk.le
    have hrq : ¬ r ∣ q := fun hrd ↦ (hq r hr hrd).not_ge hrk
    exact avoid r hr (by rw [hb]; exact dvd_mul_of_dvd_right hrb p)
      hrq (.inl (hrk.trans hn1))
  have hd (p) (hp : p ∈ i.primeFactorsList) :=
    all_dvd p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  exact mem_filter.mpr ⟨Nat.mem_smoothNumbersUpTo.mpr ⟨hin, Nat.mem_smoothNumbers.mpr
    ⟨by omega, fun p hp ↦ Nat.lt_succ_of_le (Nat.le_of_dvd
      (NeZero.pos q) (hd p hp))⟩⟩, hd⟩

private lemma transfer {s t i m : ℕ} (h : s ≡ t [MOD m])
    (hc : Nat.Coprime (s^2+i) m) : Nat.Coprime (t^2+i) m := by
  unfold Nat.Coprime
  rw [← ((h.pow 2).add_right i).gcd_eq]
  exact hc

open OMA.S_mo_70307_c2 in
private lemma gap {n m : ℕ} (hm : 0 < m) {s : ℕ}
    (hs : ∀ i : ℕ, 1 ≤ i → i ≤ n → ¬ Nat.Coprime (s^2+i) m) : n < h m := by
  let T := {l : ℕ | ∀ t : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ l ∧ Nat.Coprime (t^2+i) m}
  have ht : T.Nonempty := by
    refine ⟨m+1, fun t ↦ ?_⟩
    have hb := Nat.mod_lt (t^2) hm
    refine ⟨m+1-t^2%m, by omega, by omega, ?_⟩
    have he := (Nat.mod_modEq (t^2) m).symm.add_right (m+1-t^2%m)
    rw [Nat.add_sub_of_le (by omega)] at he
    unfold Nat.Coprime
    rw [he.gcd_eq]
    exact Nat.coprime_self_add_left.mpr (by simp)
  obtain ⟨i,hi,hi',hc⟩ := Nat.sInf_mem ht s
  exact lt_of_not_ge (fun hle ↦ hs i hi (hi'.trans hle) hc)

private lemma combine {k n D r : ℕ} (hk : 2 ≤ k) (hn : k*k ≤ n)
    (hqn : q ≤ n) (hq : ∀ p : ℕ, p.Prime → p ∣ q → k < p)
    (hd : ∀ p : ℕ, p.Prime → p ∣ D → n < p)
    (hr : ∀ i ∈ exceptional q n, ¬ Nat.Coprime (r^2+i) D) :
    ∃ s : ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ¬ Nat.Coprime (s^2+i) (q * (∏ p ∈ zeros q k n, p) * D) := by
  let Z := ∏ p ∈ zeros q k n, p
  have hzq : q.Coprime Z := Nat.coprime_prod_right_iff.mpr fun p hp ↦
    ((mem_zeros.mp hp).1.2.coprime_iff_not_dvd.mpr (mem_zeros.mp hp).2.1).symm
  have hqd : q.Coprime D := Nat.coprime_of_dvd fun p hp hpq hpd ↦
    (hd p hp hpd).not_ge ((Nat.le_of_dvd (NeZero.pos q) hpq).trans hqn)
  have hzd : Z.Coprime D := Nat.coprime_prod_left_iff.mpr fun p hp ↦
    (mem_zeros.mp hp).1.2.coprime_iff_not_dvd.mpr fun hpd ↦
      (hd p (mem_zeros.mp hp).1.2 hpd).not_ge (mem_zeros.mp hp).1.1
  obtain ⟨t,htq,htz⟩ := Nat.chineseRemainder hzq 1 0
  obtain ⟨s,hst,hsd⟩ := Nat.chineseRemainder (hqd.mul_left hzd) t r
  have hsq := (hst.of_dvd (dvd_mul_right q Z)).trans htq
  have hsz := (hst.of_dvd (dvd_mul_left Z q)).trans htz
  refine ⟨s, fun i hi hin hc ↦ ?_⟩
  obtain ⟨hc',hcD⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨hcq,hcz⟩ := Nat.coprime_mul_iff_right.mp hc'
  have hiq : (i+1).Coprime q := by simpa [add_comm] using transfer hsq hcq
  have hiz : i.Coprime Z := by simpa using transfer hsz hcz
  exact hr i (classify hk hn hq hi hin hiq hiz) (transfer hsd hcD)

open OMA.S_mo_70307_c2 in
private lemma large_gap (k : ℕ) (hk : 2 ≤ k) :
    ∃ m : ℕ, 2 ≤ m ∧ (k:ℝ) * log m < 6 * (h m : ℝ) := by
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  let ε := (1:ℝ) / k
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨q, hq0, hq1, hq, hb⟩ := choose_modulus k hε
  have htop : ∀ᶠ n : ℕ in atTop, log q ≤ ε * n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (log q/ε))] with n hn
    exact (div_le_iff₀' hε).mp hn
  obtain ⟨n, hbad, hn, hqn, hs, he, ht⟩ :=
    (hb.and_eventually ((eventually_ge_atTop (k*k)).and ((eventually_ge_atTop q).and
      ((enough_stock q).and ((exceptional_cost q hε).and htop))))).exists
  obtain ⟨D,r,hD,hd,hcost,hr⟩ := extra_cover q n
    (fun p hp hpq ↦ hk.trans_lt (hq p hp hpq)) hs
  let Z := ∏ p ∈ zeros q k n, p
  have hZ : 0 < Z := prod_pos fun p hp ↦ (mem_zeros.mp hp).1.2.pos
  have hqpos : 0 < q := by omega
  have hm : 2 ≤ q*Z*D := hq1.trans_le
    ((Nat.le_mul_of_pos_right q hZ).trans (Nat.le_mul_of_pos_right _ hD))
  obtain ⟨s,hs'⟩ := combine hk hn hqn hq hd hr
  have hg : (n:ℝ) < h (q*Z*D) := Nat.cast_lt.mpr (gap (by omega) hs')
  refine ⟨q*Z*D, hm, ?_⟩
  have hz : log Z ≤ 3 * ((n:ℝ)/k) + ε*n := (zero_cost q k n).trans (add_le_add le_rfl hbad)
  have hl : log (↑(q*Z*D) : ℝ) ≤ 6 * ((n:ℝ)/k) := by
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have heq : ε * n = (n:ℝ) / k := by unfold ε; ring
    rw [heq] at ht he hz
    linarith
  calc
    _ ≤ (k:ℝ) * (6 * ((n:ℝ)/k)) := mul_le_mul_of_nonneg_left hl hk0.le
    _ = 6 * (n:ℝ) := by field_simp
    _ < _ := by linarith

end SquareGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70307_c2.main) := by
  rintro ⟨C,hC⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (6*C))
  obtain ⟨m,hm,hgap⟩ := SquareGap.large_gap k
    (by exact_mod_cast (le_max_left _ _).trans hk.le)
  have hlog : 0 ≤ log m := log_nonneg (Nat.one_le_cast.mpr (by omega))
  linarith [hC m hm, mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hk.le) hlog]
