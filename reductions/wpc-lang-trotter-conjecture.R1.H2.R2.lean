import OMAReductions.R_wpc_lang_trotter_conjecture_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

-- Reduction wpc-lang-trotter-conjecture.R1.H2.R2 of step wpc-lang-trotter-conjecture.R1.H2
-- Credit: @MonMothma1ABY

/-!
Nonzero Lang–Trotter traces from nested arithmetic progressions

Write m = n! and F(u,x) for the number of good places of trace u up to x,
multiplied by log x / sqrt x. Let A(n,L,x) average F on L consecutive
terms of the progression r mod m, starting at r - (floor(L/2) + 1)m.
The blocks of lengths 2 and 3 have the same left endpoint. Therefore

    F(r,x) = 3 A(n,3,x) - 2 A(n,2,x).

H1 asks for torsion bases and two one-sided facts in the infinite case.
The multiplier n(n+2)/(n+1)^2 allows finitely many exceptional levels.
H2 concerns primes in a single congruence class of traces at fixed level.
If some class contains only finitely many good places, so do all later
classes. The two limits then equal zero without using H3 or H4.

For the remaining case we take x = (t 2^k)^2. The quantifier order matters.
Fix a nonempty interval of positive t. H3 asks for recurrence of two block
means at arbitrarily large fixed depths j. Only after fixing j do we let
n grow and then k grow. H4 asks for a bounded sum of squared differences
on the middle scales from j to k-j. The two estimates may hold at
different samples t in the interval. Neither specifies a fixed-trace
asymptotic or a limiting constant.

The shape factor in H4 is suggested by the semicircle law averaged over
prime sizes. For width mL write s = mL/(4 sqrt x). Integrating the model
over the centered interval gives mass
(2/pi)(arcsin s + 3s sqrt(1-s^2) - 2s^2 arccos s) for 0 < s < 1.
Dividing by 8s/pi gives shape(s). The proof checks that shape tends to
one at zero. At s at least one the statistic uses the entire congruence
class by definition. No distribution for a shrinking interval is assumed
from ordinary Sato–Tate equidistribution.

For any positive summable edge weights, the reflected weight on the
middle scales has vanishing total mass as j grows. Cauchy–Schwarz turns
the bounded sum in H4 into an arbitrarily small change of mean. For
large n, the last retained window already uses the congruence count.
Two such samples bracket an H3 sample by monotonicity. Overlap gives
boundedness and convergence of the factorial densities. A finite mesh
then gives the sharp real cutoff, including places exactly at x.

The estimates H3 and H4 remain conjectural. This proof supplies the
transfer from those estimates, including the zero-constant clause.
-/

open Filter Finset
open scoped Topology

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H2_R2

open OMA.S_wpc_lang_trotter_conjecture

/-- Torsion bases, cofinal trace witnesses in the infinite case and
a one-sided adjacent estimate after finitely many exceptional levels. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∃ c : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      ∀ r : ℤ, r ≠ 0 → (goodPlacesWithTrace E r).Infinite →
        let u := fun n => traceDensity (c n) r
        (∃ᶠ n in atTop, 0 < u n) ∧
          ∀ᶠ n : ℕ in atTop, (n:ℝ)*(n+2:ℝ)*u n ≤ (n+1:ℝ)^2*u (n+1)

/-- Prime counting for one fixed congruence class of traces. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
      let V (n : ℕ) : Set FinitePlace :=
        {v | ∃ j : ℤ, v ∈ goodPlacesWithTrace E (r + j * (n.factorial:ℤ))}
      let B (n : ℕ) (x : ℝ) :=
        (2 / Real.pi) * ((n.factorial:ℝ) *
          ({v ∈ V n | (residueSize v : ℝ) ≤ x}.ncard:ℝ) * Real.log x / x)
      ∀ n : ℕ, ∀ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
        Tendsto (B n) atTop (𝓝 ((2 / Real.pi) * traceDensity c r))

/-- Compare fixed blocks at a common cutoff, without a prescribed density. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
      let V (n : ℕ) : Set FinitePlace :=
        {v | ∃ j : ℤ, v ∈ goodPlacesWithTrace E (r + j * (n.factorial:ℤ))}
      let raw (u : ℤ) (x : ℝ) :=
        ({v ∈ goodPlacesWithTrace E u | (residueSize v : ℝ) ≤ x}.ncard : ℝ) * Real.log x
      let A (n L : ℕ) (x : ℝ) :=
        (∑ j ∈ range L, raw (r + ((j:ℤ) - ((L / 2 : ℕ):ℤ) - 1) * (n.factorial:ℤ)) x /
          Real.sqrt x) / L
      (∀ n, (V n).Infinite) →
        ∀ a b : ℝ, 0 < a → a < b → ∀ e : ℝ, 0 < e → ∃ᶠ j : ℕ in atTop,
          ∀ᶠ n in atTop, ∀ᶠ k : ℕ in atTop, ∃ t ∈ Set.Icc a b,
            ∀ L ∈ ({2,3} : Finset ℕ),
              |A n L ((t*2^k)^2) - A n (L*2^j) ((t*2^k)^2)| < e

/-- A bounded weighted sum in the middle range of widths, at just one
common sample per interval. Only the case without a finite congruence
obstruction is needed. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
      let V (n : ℕ) : Set FinitePlace :=
        {v | ∃ j : ℤ, v ∈ goodPlacesWithTrace E (r + j * (n.factorial:ℤ))}
      let raw (u : ℤ) (x : ℝ) :=
        ({v ∈ goodPlacesWithTrace E u | (residueSize v : ℝ) ≤ x}.ncard : ℝ) * Real.log x
      let A (n L : ℕ) (x : ℝ) :=
        (∑ j ∈ range L, raw (r + ((j:ℤ) - ((L / 2 : ℕ):ℤ) - 1) * (n.factorial:ℤ)) x /
          Real.sqrt x) / L
      let B (n : ℕ) (x : ℝ) :=
        (2 / Real.pi) * ((n.factorial:ℝ) *
          ({v ∈ V n | (residueSize v : ℝ) ≤ x}.ncard:ℝ) * Real.log x / x)
      (∀ n, (V n).Infinite) →
        let frame (t : ℝ) (k : ℕ) : ℝ := (t * 2^k)^2
        ∃ edge : ℕ → ℝ, (∀ i, 0 < edge i) ∧ Summable edge ∧
        let weight (k i : ℕ) := edge i + edge (k - 1 - i)
        let middle (j k : ℕ) (a : ℕ → ℝ) :=
          ∑ i ∈ Ico j (k-j), (a (i+1) - a i)^2 / weight k i
        let shape (s : ℝ) :=
          (slope Real.arcsin 0 s + 3 * Real.sqrt (1 - s^2) - 2 * s * Real.arccos s) / 4
        let arc (n L : ℕ) (x : ℝ) :=
          ((n.factorial:ℝ) * L) / (4 * Real.sqrt x)
        let window (n L : ℕ) (x : ℝ) :=
          if 1 ≤ arc n L x then B n x else A n L x / shape (arc n L x)
        ∀ a b : ℝ, 0 < a → a < b → ∃ D : ℝ, 0 < D ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
          ∀ᶠ k in atTop, ∃ t ∈ Set.Icc a b, ∀ L ∈ ({2,3} : Finset ℕ),
            middle j k (fun i => window n (L*2^i) (frame t k)) ≤ D

/-- The adjacent one-sided loss telescopes after multiplying by n/(n+1).
There is no restriction on the exceptional initial levels. -/
lemma lower_tail {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (live : ∃ᶠ n in atTop, 0 < u n)
    (step : ∀ᶠ n : ℕ in atTop, (n:ℝ)*(n+2:ℝ)*u n ≤ (n+1:ℝ)^2*u (n+1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ u n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp step
  obtain ⟨k,hk,km,kp⟩ := (live.and_eventually
    ((eventually_ge_atTop m).and (eventually_gt_atTop 0))).exists
  let v := fun n : ℕ => (n:ℝ)*u n / (n+1:ℝ)
  refine ⟨v k, by unfold v; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  have bound : v k ≤ v n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply ih.trans
      unfold v
      rw [Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hm n (km.trans hn)]
  apply bound.trans
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr (by linarith [hu n])

/-- Even without local finiteness, the weighted numerator is eventually monotone.
Once an infinite sublevel occurs, all later ncard values are zero. -/
lemma count_mono {α : Type*} (S : Set α) (q : α → ℕ) :
    ∃ B : ℝ, MonotoneOn
      (fun x : ℝ => ({v ∈ S | (q v : ℝ) ≤ x}.ncard : ℝ) * Real.log x) (Set.Ici B) := by
  let U := fun x : ℝ => {v ∈ S | (q v : ℝ) ≤ x}
  have sub {x y : ℝ} (h : x ≤ y) : U x ⊆ U y := fun _ hv => ⟨hv.1,hv.2.trans h⟩
  by_cases h : ∀ x, (U x).Finite
  · refine ⟨1, ?_⟩
    intro x hx y hy hxy
    change 1 ≤ x at hx
    exact mul_le_mul (Nat.cast_le.mpr (Set.ncard_le_ncard (sub hxy) (h y)))
      (Real.log_le_log (zero_lt_one.trans_le hx) hxy)
      (Real.log_nonneg hx) (Nat.cast_nonneg _)
  · push Not at h
    obtain ⟨B,hB⟩ := h
    have hz (x) (hx : B ≤ x) : (U x).ncard = 0 :=
      Set.Infinite.ncard (Set.Infinite.mono (sub hx) hB)
    refine ⟨B, ?_⟩
    intro x hx y hy hxy
    change ((U x).ncard:ℝ) * _ ≤ ((U y).ncard:ℝ) * _
    simp [hz x hx, hz y hy]

/-- The inclusive cutoff eventually sees every point of a finite set. -/
lemma finite_sublevels {α : Type*} {S : Set α} (h : S.Finite) (q : α → ℕ) :
    ∀ᶠ x : ℝ in atTop, {v ∈ S | (q v:ℝ) ≤ x} = S := by
  have ev : ∀ᶠ x : ℝ in atTop, ∀ v ∈ S, (q v:ℝ) ≤ x :=
    (eventually_all_finite h).mpr fun v _ => eventually_ge_atTop _
  filter_upwards [ev] with x hx
  exact Set.Subset.antisymm (fun _ hv => hv.1) (fun v hv => ⟨hv,hx v hv⟩)

/-- A finite mesh upgrades pointwise convergence to a linear function on [1,2].
Only eventual monotonicity in the spatial variable is needed. -/
lemma mesh {G : ℕ → ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (mono : ∀ᶠ k in atTop, MonotoneOn (G k) (Set.Ici 1))
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun k => G k t) atTop (𝓝 (C*t)))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (1:ℝ) 2, |G k t - C*t| < e := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C / (e/2))
  have me := (div_lt_iff₀ (half_pos he)).mp hm
  have mp : 0 < (m:ℝ) := lt_of_le_of_lt (div_nonneg hc (half_pos he).le) hm
  have step : C / m < e / 2 := (div_lt_iff₀ mp).mpr (by linarith)
  let r := fun j : ℕ => (j:ℝ) / m
  have grid : ∀ᶠ k in atTop, ∀ j ∈ Finset.Icc m (2*m+1),
      |G k (r j) - C * r j| < e/2 := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have jp := mp.trans_le (Nat.cast_le.mpr (mem_Icc.mp hj).1)
    have rp : 0 < r j := div_pos jp mp
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h _ rp) (e/2) (half_pos he)
  filter_upwards [mono,grid] with k hk gk
  rintro t ⟨ht,ht'⟩
  let j := ⌊t*m⌋₊
  have jl : m ≤ j := Nat.le_floor (le_mul_of_one_le_left mp.le ht)
  have ju : (j:ℝ) ≤ t*m := Nat.floor_le (mul_nonneg (zero_le_one.trans ht) mp.le)
  have j2 : j ≤ 2*m := by
    have hh : (j:ℝ) ≤ 2*m := ju.trans (mul_le_mul_of_nonneg_right ht' mp.le)
    exact_mod_cast hh
  have ha : 1 ≤ r j := (one_le_div mp).mpr (Nat.cast_le.mpr jl)
  have a : r j ≤ t := (div_le_iff₀ mp).mpr ju
  have b : t < r (j+1) := by
    apply (lt_div_iff₀ mp).mpr
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t*m)
  have low := hk ha ht a
  have high := hk ht (ht.trans b.le) b.le
  have ga := (abs_lt.mp (gk j (mem_Icc.mpr ⟨jl,by omega⟩))).1
  have gb := (abs_lt.mp (gk (j+1) (mem_Icc.mpr ⟨by omega,by omega⟩))).2
  have delta : C*r (j+1) = C*r j + C/m := by
    unfold r
    push_cast
    ring
  exact abs_lt.mpr ⟨by linarith [mul_le_mul_of_nonneg_left b.le hc],
    by linarith [mul_le_mul_of_nonneg_left a hc]⟩

/-- Interpolation from a single movable sample in each interval.
Comparing two levels on one ray also proves convergence of the coefficients. -/
lemma recover_limits {raw : ℝ → ℝ} {d : ℕ → ℝ}
    (hm : ∃ B, MonotoneOn raw (Set.Ici B)) (hd : ∀ n, 0 ≤ d n)
    (hv : ∀ a b : ℝ, 0 < a → a < b → ∀ e : ℝ, 0 < e →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∃ t ∈ Set.Icc a b,
        d n*a-e < raw ((t*2^k)^2) / 2^k ∧ raw ((t*2^k)^2) / 2^k < d n*b+e) :
    ∃ C : ℝ, Tendsto d atTop (𝓝 C) ∧
      Tendsto (fun x => raw x / Real.sqrt x) atTop (𝓝 C) := by
  let frame (t : ℝ) (k : ℕ) : ℝ := (t * 2^k)^2

  /- One accurate sample in each fixed interval. The sample may move with
  both indices, and the thresholds may depend on the interval. -/
  let Visits (G : ℕ → ℝ → ℝ) (d : ℕ → ℝ) : Prop :=
    ∀ a b : ℝ, 0 < a → a < b → ∀ e : ℝ, 0 < e →
      ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∃ t ∈ Set.Icc a b, d n*a-e < G k t ∧ G k t < d n*b+e

  let LaterMono (G : ℕ → ℝ → ℝ) : Prop :=
    ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, MonotoneOn (G k) (Set.Ici a)

  have bracket {G : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
      (mono : LaterMono G) (h : Visits G d)
      {a s b e : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (he : 0 < e) :
      ∀ᶠ n in atTop, ∀ᶠ k in atTop, d n * a - e < G k s ∧ G k s < d n * b + e := by
    filter_upwards [h a s ha has e he,h s b (ha.trans has) hsb e he] with n nl nr
    filter_upwards [mono a ha,nl,nr] with k hk left right
    obtain ⟨u,⟨hu,hu'⟩,lu⟩ := left
    obtain ⟨v,⟨hv,hv'⟩,rv⟩ := right
    have l := hk hu has.le hu'
    have r := hk has.le (has.le.trans hv) hv
    exact ⟨lu.1.trans_le l,r.trans_lt rv.2⟩

  have levels_bounded {G : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
      (mono : LaterMono G) (dp : ∀ n, 0 ≤ d n) (h : Visits G d) :
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, d n ≤ B := by
    have v := bracket mono h (a := 1/2) (s := 1) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    obtain ⟨N,hN⟩ := v.exists
    refine ⟨4*d N+5, by linarith [dp N], ?_⟩
    filter_upwards [v] with n hn
    obtain ⟨k,hk,hk'⟩ := (hn.and hN).exists
    linarith [hk.1,hk'.2]

  have follow_ray {G : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
      (mono : LaterMono G) (dp : ∀ n, 0 ≤ d n) (h : Visits G d)
      {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
      ∀ᶠ n in atTop, ∀ᶠ k in atTop, |G k s - d n * s| < e := by
    obtain ⟨B,hB,hb⟩ := levels_bounded mono dp h
    let u := min (s/2) (e/2/B)
    have hp : 0 < u := lt_min (half_pos hs) (div_pos (half_pos he) hB)
    have ha : 0 < s-u := sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs))
    have hu : u * B ≤ e / 2 := (le_div_iff₀ hB).mp (min_le_right _ _)
    filter_upwards [hb, bracket mono h ha (show s-u < s by linarith)
      (show s < s+u by linarith) (half_pos he)] with n hn cn
    filter_upwards [cn] with k hk
    have hd := (mul_le_mul_of_nonneg_left hn hp.le).trans hu
    exact abs_lt.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩

  /- Compare two different factorial levels on the same ray. -/
  have simultaneous {G : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
      (mono : LaterMono G) (dp : ∀ n, 0 ≤ d n) (h : Visits G d) :
      ∃ C : ℝ, Tendsto d atTop (𝓝 C) ∧
        ∀ t : ℝ, 0 < t → Tendsto (fun k => G k t) atTop (𝓝 (C*t)) := by
    have hd : CauchySeq d := by
      apply Metric.cauchySeq_iff.mpr
      intro e he
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (follow_ray mono dp h zero_lt_one (half_pos he))
      refine ⟨N,fun m hm n hn => ?_⟩
      obtain ⟨k,hk,h'k⟩ := ((hN m hm).and (hN n hn)).exists
      rw [mul_one] at hk h'k
      rw [Real.dist_eq]
      refine (abs_sub_le (d m) (G k 1) (d n)).trans_lt ?_
      rw [abs_sub_comm (d m)]
      linarith
    obtain ⟨C,hC⟩ := cauchySeq_tendsto_of_complete hd
    refine ⟨C,hC,fun s hs => Metric.tendsto_nhds.mpr ?_⟩
    intro e he
    have h' := Metric.tendsto_nhds.mp (hC.mul_const s) (e/2) (half_pos he)
    obtain ⟨n,hn,hc⟩ := ((follow_ray mono dp h hs (half_pos he)).and h').exists
    filter_upwards [hn] with k hk
    rw [Real.dist_eq] at hc ⊢
    exact (abs_sub_le _ (d n * s) _).trans_lt (by linarith)

  let scaled (raw : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
    raw (frame t k) / 2^k

  have frame_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
      frame s k ≤ frame t k :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hst (by positivity)) 2

  have frame_top {a : ℝ} (ha : 0 < a) : Tendsto (frame a) atTop atTop := by
    have H : Tendsto (fun k : ℕ => a * 2^k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).const_mul_atTop ha
    change Tendsto (fun k : ℕ => (a * 2^k)^2) atTop atTop
    simpa only [pow_two] using H.atTop_mul_atTop₀ H

  have scale_mono {raw : ℝ → ℝ} (h : ∃ B, MonotoneOn raw (Set.Ici B)) :
      LaterMono (scaled raw) := by
    obtain ⟨B,hB⟩ := h
    intro a ha
    filter_upwards [(frame_top ha).eventually (eventually_ge_atTop B)] with k hk
    intro s hs t ht hst
    have x := hk.trans (frame_mono ha hs k)
    have y := hk.trans (frame_mono ha ht k)
    exact div_le_div_of_nonneg_right (hB x y (frame_mono (ha.trans_le hs) hst k)) (by positivity)

  /- Every sufficiently large real number lies in a suitable dyadic frame. -/
  have large_frames (N : ℕ) :
      ∀ᶠ x : ℝ in atTop, ∃ k ≥ N, ∃ t ∈ Set.Icc (1:ℝ) 2, x = frame t k := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop ((2:ℝ)^N))] with x hx hs
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near
      ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hs) (by norm_num : (1:ℝ) < 2)
    have kn : N ≤ k := by
      by_contra! h
      have hl : (2:ℝ)^(k+1) ≤ 2^N :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact (not_lt_of_ge (hl.trans hs)) hk'
    have p : (0:ℝ) < 2^k := by positivity
    refine ⟨k,kn, Real.sqrt x / 2^k, ⟨(one_le_div p).mpr hk, (div_le_iff₀ p).mpr ?_⟩, ?_⟩
    · rw [pow_succ'] at hk'
      exact hk'.le
    · unfold frame
      rw [div_mul_cancel₀ _ p.ne', Real.sq_sqrt hx]

  have interpolate {raw : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
      (mg : LaterMono (scaled raw))
      (test : ∀ t : ℝ, 0 < t → Tendsto (fun k => scaled raw k t) atTop (𝓝 (C*t))) :
      Tendsto (fun x => raw x / Real.sqrt x) atTop (𝓝 C) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (mesh hc (mg 1 zero_lt_one) test he)
    filter_upwards [large_frames N] with x hx
    obtain ⟨k,hk,t,ht,rfl⟩ := hx
    have hp : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hs : Real.sqrt (frame t k) = t * 2^k := Real.sqrt_sq (by positivity)
    have eq : raw (frame t k) / Real.sqrt (frame t k) - C = (scaled raw k t - C*t)/t := by
      unfold scaled
      rw [hs]
      field_simp
    rw [Real.dist_eq, eq, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    exact (hN k hk t ht).trans_le (le_mul_of_one_le_right he.le ht.1)
  have hmono := scale_mono hm
  obtain ⟨C,hl,ht⟩ := simultaneous hmono hd hv
  exact ⟨C,hl,interpolate (ge_of_tendsto' hl hd) hmono ht⟩

/-- Positivity permits weighted Cauchy–Schwarz. Summability makes the
constant in the resulting estimate arbitrarily small. -/
lemma weighted_tail {edge : ℕ → ℝ} (ep : ∀ i, 0 < edge i) (es : Summable edge) :
    ∀ e : ℝ, 0 < e → ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 2*j ≤ k →
      ∀ a : ℕ → ℝ, (a (k-j) - a j)^2 ≤
        e * ∑ i ∈ Ico j (k-j), (a (i+1) - a i)^2 / (edge i + edge (k - 1 - i)) := by
  let weight (k i : ℕ) := edge i + edge (k - 1 - i)
  have weight_pos (k i) : 0 < weight k i := add_pos (ep _) (ep _)
  let tail := fun j : ℕ => 2*((∑' i, edge i) - ∑ i ∈ range j, edge i)
  have small : Tendsto tail atTop (𝓝 0) := by
    have lim := es.hasSum.tendsto_sum_nat
    simpa only [tail,sub_self,mul_zero] using
      ((tendsto_const_nhds (x := ∑' i, edge i)).sub lim).const_mul 2
  intro e he
  filter_upwards [small.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with j hj hp
  intro k hk a
  have bound : ∑ i ∈ Ico j (k-j), weight k i ≤ e := by
    have heq : k-1+1 = k := by omega
    have hf : k-(k-j) = j := by omega
    unfold weight
    rw [sum_add_distrib, sum_Ico_reflect edge j (m := k-j) (n := k-1) (by omega),
      heq,hf,sum_Ico_eq_sub edge (by omega : j ≤ k-j)]
    have h := es.sum_le_tsum (range (k-j)) (fun i _ => (ep i).le)
    unfold tail at hj
    linarith
  let f := fun i => Real.sqrt (weight k i)
  let g := fun i => (a (i+1) - a i) / f i
  have f₂ (i) : (f i)^2 = weight k i := Real.sq_sqrt (weight_pos k i).le
  have fg (i) : f i * g i = a (i+1) - a i := by
    have h : 0 < f i := Real.sqrt_pos.2 (weight_pos k i)
    exact mul_div_cancel₀ _ h.ne'
  have g₂ (i) : (g i)^2 = (a (i+1) - a i)^2 / weight k i := by
    unfold g
    rw [div_pow, f₂]
  have h := sum_mul_sq_le_sq_mul_sq (Ico j (k-j)) f g
  simp_rw [fg, f₂, g₂, sum_Ico_sub a (by omega : j ≤ k-j)] at h
  exact h.trans (mul_le_mul_of_nonneg_right bound
    (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (weight_pos k i).le))

/-- Estimates at increasing widths. The index j is chosen before the
factorial level n and the prime scale k. -/
lemma wide_samples {A : ℕ → ℕ → ℝ → ℝ} {B : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
    (hlim : ∀ n, Tendsto (B n) atTop (𝓝 (d n)))
    (hmoving :
      let frame (t : ℝ) (k : ℕ) : ℝ := (t * 2^k)^2
      ∃ edge : ℕ → ℝ, (∀ i, 0 < edge i) ∧ Summable edge ∧
      let weight (k i : ℕ) := edge i + edge (k - 1 - i)
      let middle (j k : ℕ) (a : ℕ → ℝ) :=
        ∑ i ∈ Ico j (k-j), (a (i+1) - a i)^2 / weight k i
      let shape (s : ℝ) :=
        (slope Real.arcsin 0 s + 3 * Real.sqrt (1 - s^2) - 2 * s * Real.arccos s) / 4
      let arc (n L : ℕ) (x : ℝ) :=
        ((n.factorial:ℝ) * L) / (4 * Real.sqrt x)
      let window (n L : ℕ) (x : ℝ) :=
        if 1 ≤ arc n L x then B n x else A n L x / shape (arc n L x)
      ∀ a b : ℝ, 0 < a → a < b → ∃ D : ℝ, 0 < D ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        ∀ᶠ k in atTop, ∃ t ∈ Set.Icc a b, ∀ L ∈ ({2,3} : Finset ℕ),
          middle j k (fun i => window n (L*2^i) (frame t k)) ≤ D) :
    ∀ a b : ℝ, 0 < a → a < b → ∀ e : ℝ, 0 < e → ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n in atTop, ∀ᶠ k : ℕ in atTop, ∃ t ∈ Set.Icc a b,
        ∀ L ∈ ({2,3} : Finset ℕ), |A n (L*2^j) ((t*2^k)^2) - d n| < 6*e := by
  let frame (t : ℝ) (k : ℕ) := (t * 2^k)^2
  have frame_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
      frame s k ≤ frame t k :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hst (by positivity)) 2

  have frame_top {a : ℝ} (ha : 0 < a) : Tendsto (frame a) atTop atTop := by
    have H : Tendsto (fun k : ℕ => a * 2^k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).const_mul_atTop ha
    change Tendsto (fun k : ℕ => (a * 2^k)^2) atTop atTop
    simpa only [pow_two] using H.atTop_mul_atTop₀ H

  obtain ⟨edge,positiveEdge,sumEdge,hmoving'⟩ := hmoving
  let weight (k i : ℕ) := edge i + edge (k - 1 - i)
  let middle (j k : ℕ) (a : ℕ → ℝ) :=
    ∑ i ∈ Ico j (k-j), (a (i+1) - a i)^2 / weight k i
  /- s is the width of the progression divided by four times the square root
  of the cutoff. For 0 < s < 1, this is the expected mean relative to the
  central density, obtained from a semicircle and a uniform prime-size variable. -/
  let shape (s : ℝ) :=
    (slope Real.arcsin 0 s + 3 * Real.sqrt (1 - s^2) - 2 * s * Real.arccos s) / 4

  have shape_zero : Tendsto shape (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    have ha : Tendsto (slope Real.arcsin 0) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      apply hasDerivAt_iff_tendsto_slope.mp
      simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hb : Continuous (fun s : ℝ => 3 * Real.sqrt (1 - s^2)) := by fun_prop
    have hc : Continuous (fun s : ℝ => 2 * s * Real.arccos s) := by fun_prop
    have h := ((ha.add (hb.continuousWithinAt (x := 0) (s := {(0:ℝ)}ᶜ))).sub
      (hc.continuousWithinAt (x := 0) (s := {(0:ℝ)}ᶜ))).div_const 4
    norm_num at h
    exact h

  let arc (n L : ℕ) (x : ℝ) :=
    ((n.factorial:ℝ) * L) / (4 * Real.sqrt x)

  have arc_zero (n : ℕ) {L : ℕ} (hl : 0 < L) :
      Tendsto (arc n L) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop
      (by norm_num : (0:ℝ) < 4)), ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change arc n L x ≠ 0
    have p := Nat.factorial_pos n
    unfold arc
    positivity

  have level_top : Tendsto (fun n : ℕ => (n.factorial:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => Nat.self_le_factorial n) tendsto_id)

  /- L counts traces in the progression.
  When the nominal interval covers the full Hasse width, use the
  whole congruence class as the terminal statistic. -/
  let window (A : ℕ → ℕ → ℝ → ℝ) (B : ℕ → ℝ → ℝ) (n L : ℕ) (x : ℝ) :=
    if 1 ≤ arc n L x then B n x else A n L x / shape (arc n L x)

  have fine {A : ℕ → ℕ → ℝ → ℝ} {B : ℕ → ℝ → ℝ}
      (n : ℕ) {L : ℕ} (hl : 0 < L) (d : ℝ) {e : ℝ} (he : 0 < e) :
      ∀ᶠ x in atTop, |window A B n L x - d| < e →
        |A n L x - d| < 3*e := by
    have hz := arc_zero n hl
    have hs := shape_zero.comp hz
    have hd := hs.mul_const d
    rw [one_mul] at hd
    filter_upwards [(hz.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one),
      hs.eventually (lt_mem_nhds zero_lt_one), hs.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
      Metric.tendsto_nhds.mp hd e he] with x hx h0 h2 hδ
    let s := shape (arc n L x)
    change 0 < s at h0
    change s < 2 at h2
    rw [Real.dist_eq] at hδ
    intro hw
    have eq : A n L x = s * (window A B n L x - d) + d*s := by
      unfold window
      rw [if_neg (not_le.mpr hx)]
      change A n L x = s * (A n L x / s - d) + d*s
      field_simp
      ring
    calc
      _ = |s * (window A B n L x - d) + (s*d - d)| := by
            congr 1
            linarith
      _ ≤ _ := abs_add_le _ _
      _ < 3 * e := by
        rw [abs_mul, abs_of_pos h0]
        have h := mul_lt_mul_of_pos_left hw h0
        change |s*d-d| < e at hδ
        linarith [mul_lt_mul_of_pos_right h2 he]

  have full {n L k : ℕ} {t : ℝ} (ht : 0 < t) (hn : 2*t ≤ (n.factorial:ℝ))
      (hl : 2 ≤ L) (A : ℕ → ℕ → ℝ → ℝ) (B : ℕ → ℝ → ℝ) :
      window A B n (L*2^k) (frame t k) = B n (frame t k) := by
    unfold window
    rw [if_pos]
    unfold arc frame
    rw [Real.sqrt_sq (by positivity)]
    apply (one_le_div (by positivity)).mpr
    push_cast
    have hl' : (2:ℝ) ≤ L := by exact_mod_cast hl
    have h := mul_le_mul hn hl' (by norm_num) (by positivity)
    linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^k by positivity)]

  have middle_bridge {A : ℕ → ℕ → ℝ → ℝ} {B : ℕ → ℝ → ℝ}
      {n j k L : ℕ} {t e d D : ℝ} (ht : 0 < t)
      (hn : 2*(t * 2^j) ≤ (n.factorial:ℝ)) (hl : 2 ≤ L) (he : 0 < e)
      (hp : 0 < D) (hk : 2*j ≤ k)
      (hd : ∀ a : ℕ → ℝ, (a (k-j) - a j)^2 ≤ (e^2/2/D) * middle j k a)
      (h : middle j k (fun i => window A B n (L*2^i) (frame t k)) ≤ D)
      (hB : |B n (frame t k) - d| < e) :
      |window A B n (L*2^j) (frame t k) - d| < 2*e := by
    have heq : frame (t * 2^j) (k-j) = frame t k := by
      unfold frame
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ k)]
    have htop := full (k := k-j) (by positivity : 0 < t * 2^j) hn hl A B
    rw [heq] at htop
    have small : e^2/2/D * D < e^2 := by
      rw [div_mul_cancel₀ _ hp.ne']
      exact half_lt_self (by positivity)
    have hfl := (hd (fun i => window A B n (L*2^i) (frame t k))).trans_lt
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans_lt small)
    rw [htop] at hfl
    have hδ : |window A B n (L*2^j) (frame t k) - B n (frame t k)| < e := by
      rw [abs_sub_comm]
      nlinarith [sq_abs (B n (frame t k) - window A B n (L*2^j) (frame t k))]
    exact (abs_sub_le _ (B n (frame t k)) _).trans_lt (by linarith)

  intro a b ha hab e he
  obtain ⟨D,hpos,hD⟩ := hmoving' a b ha hab
  have ws := weighted_tail positiveEdge sumEdge (e^2/2/D) (by positivity)
  filter_upwards [ws,hD] with j hsmall hjD
  filter_upwards [level_top.eventually (eventually_ge_atTop (2*(b*2^j))),
    hjD] with n hn hon
  have f₂ := fine (A := A) (B := B) n (by positivity : 0 < 2*2^j) (d n)
    (show 0 < 2*e by positivity)
  have f₃ := fine (A := A) (B := B) n (by positivity : 0 < 3*2^j) (d n)
    (show 0 < 2*e by positivity)
  have f := Metric.tendsto_nhds.mp (hlim n) e he
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((f₂.and f₃).and f)
  filter_upwards [hon,(frame_top ha).eventually (eventually_ge_atTop X),
    eventually_ge_atTop (2*j)] with k hk hk' hk2
  obtain ⟨t,⟨l,r⟩,ht⟩ := hk
  have tp := ha.trans_le l
  have hit : 2*(t*2^j) ≤ (n.factorial:ℝ) := by
    apply le_trans _ hn
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right r (by positivity)) (by norm_num)
  obtain ⟨⟨p,q⟩,u⟩ := hX (frame t k) (hk'.trans (frame_mono ha l k))
  rw [Real.dist_eq] at u
  have h2 := p (middle_bridge tp hit (by decide) he hpos hk2 (hsmall k hk2) (ht 2 (by simp)) u)
  have h3 := q (middle_bridge tp hit (by decide) he hpos hk2 (hsmall k hk2) (ht 3 (by simp)) u)
  refine ⟨t,⟨l,r⟩,?_⟩
  intro L hL
  simp at hL
  rcases hL with rfl | rfl
  · convert h2 using 1
    ring
  · convert h3 using 1
    ring

/-- Two coarse observations bracket a separate fine observation. -/
lemma bracket_value {d a b p s u t v δ U V T W : ℝ}
    (hd : 0 ≤ d) (ha : 0 < a) (hap : a ≤ p) (hsb : s ≤ b)
    (hu : p ≤ u) (hu' : u ≤ t) (hv : t ≤ v) (hv' : v ≤ s)
    (hδ : 0 < δ) (hU : |U-d| < 6*δ) (hV : |V-d| < 6*δ)
    (hl : U*u ≤ W*t) (hr : W*t ≤ V*v) (hT : |T-W| < δ) :
    d*p-7*δ*b < T*t ∧ T*t < d*s+7*δ*b := by
  have up := (ha.trans_le hap).trans_le hu
  have tp := up.trans_le hu'
  have vp := tp.trans_le hv
  have tb := hv.trans (hv'.trans hsb)
  have eb := mul_le_mul_of_nonneg_left tb hδ.le
  obtain ⟨f,g⟩ := abs_lt.mp hT
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu hd,
      mul_lt_mul_of_pos_right (abs_lt.mp hU).1 up,
      mul_lt_mul_of_pos_right f tp, mul_le_mul_of_nonneg_left (hu'.trans tb) hδ.le]
  · linarith [mul_le_mul_of_nonneg_left hv' hd,
      mul_lt_mul_of_pos_right (abs_lt.mp hV).2 vp,
      mul_lt_mul_of_pos_right g tp, mul_le_mul_of_nonneg_left (hv'.trans hsb) hδ.le]

/-- Each fixed group of traces has an eventually monotone numerator.
The threshold is allowed to depend on the block. -/
lemma block_order (raw : ℤ → ℝ → ℝ)
    (hm : ∀ z, ∃ B, MonotoneOn (raw z) (Set.Ici B)) (r : ℤ) (n L : ℕ)
    {a : ℝ} (ha : 0 < a) :
    let A (x : ℝ) := (∑ j ∈ range L,
      raw (r + ((j:ℤ) - ((L / 2 : ℕ):ℤ) - 1) * (n.factorial:ℤ)) x / Real.sqrt x) / L
    ∀ᶠ k : ℕ in atTop, MonotoneOn (fun t => A ((t * 2^k)^2) * t) (Set.Ici a) := by
  intro A
  let z := fun j : ℕ => r + ((j:ℤ) - ((L / 2 : ℕ):ℤ) - 1) * (n.factorial:ℤ)
  have H : Tendsto (fun k : ℕ => a * 2^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).const_mul_atTop ha
  have lim : Tendsto (fun k : ℕ => (a * 2^k)^2) atTop atTop := by
    simpa only [pow_two] using H.atTop_mul_atTop₀ H
  have ev : ∀ᶠ k : ℕ in atTop, ∀ j ∈ range L,
      MonotoneOn (raw (z j)) (Set.Ici ((a*2^k)^2)) := by
    apply (eventually_all_finset _).mpr
    intro j _
    obtain ⟨B,hB⟩ := hm (z j)
    filter_upwards [lim.eventually (eventually_ge_atTop B)] with k hk
    exact hB.mono (Set.Ici_subset_Ici.mpr hk)
  filter_upwards [ev] with k hk
  have eq (t : ℝ) (tp : 0 < t) : A ((t * 2^k)^2) * t =
      (∑ j ∈ range L, raw (z j) ((t*2^k)^2)) / 2^k / L := by
    unfold A z
    rw [← sum_div, Real.sqrt_sq (by positivity)]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    congr 1
    field_simp
  intro s hs t ht hst
  dsimp only
  rw [eq s (ha.trans_le hs),eq t (ha.trans_le ht)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j hj
  have m {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : (x*2^k)^2 ≤ (y*2^k)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hxy (by positivity)) 2
  exact hk j hj (m ha hs) (m ha ht) (m (ha.trans_le hs) hst)

/-- Bracket one narrow observation by two wide observations. In
particular the three aspect ratios need not agree. -/
lemma combine_samples {A : ℕ → ℕ → ℝ → ℝ} {d : ℕ → ℝ} {raw : ℝ → ℝ}
    (base : ∀ n x, 3*A n 3 x - 2*A n 2 x = raw x / Real.sqrt x)
    (mono : ∀ n L, ∀ a : ℝ, 0 < a → ∀ᶠ k : ℕ in atTop,
      MonotoneOn (fun t => A n L ((t*2^k)^2) * t) (Set.Ici a))
    (dp : ∀ n, 0 ≤ d n)
    (tiny : ∀ a b : ℝ, 0 < a → a < b → ∀ e : ℝ, 0 < e → ∃ᶠ j : ℕ in atTop,
      ∀ᶠ n in atTop, ∀ᶠ k : ℕ in atTop, ∃ t ∈ Set.Icc a b,
        ∀ L ∈ ({2,3} : Finset ℕ),
          |A n L ((t*2^k)^2) - A n (L*2^j) ((t*2^k)^2)| < e)
    (big : ∀ a b : ℝ, 0 < a → a < b → ∀ e : ℝ, 0 < e → ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n in atTop, ∀ᶠ k : ℕ in atTop, ∃ t ∈ Set.Icc a b,
        ∀ L ∈ ({2,3} : Finset ℕ), |A n (L*2^j) ((t*2^k)^2) - d n| < 6*e) :
    ∀ a b : ℝ, 0 < a → a < b → ∀ e : ℝ, 0 < e →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∃ t ∈ Set.Icc a b,
        d n*a-e < raw ((t*2^k)^2) / 2^k ∧ raw ((t*2^k)^2) / 2^k < d n*b+e := by
  intro a b ha hab e he
  let p := a+3*(b-a)/7
  let q := a+10*(b-a)/21
  let r := a+11*(b-a)/21
  let s := a+4*(b-a)/7
  have ap : a < p := by unfold p; linarith
  have pq : p < q := by unfold p q; linarith
  have qr : q < r := by unfold q r; linarith
  have rs : r < s := by unfold r s; linarith
  have sb : s < b := by unfold s; linarith
  have bp := ha.trans hab
  let δ := e/(35*b)
  have dpos : 0 < δ := by unfold δ; positivity
  have de : 35*δ*b = e := by unfold δ; field_simp
  have left := big p q (ha.trans ap) pq δ dpos
  have right := big r s (((ha.trans ap).trans pq).trans qr) rs δ dpos
  obtain ⟨j,hj,l,rh⟩ :=
    ((tiny q r ((ha.trans ap).trans pq) qr δ dpos).and_eventually (left.and right)).exists
  filter_upwards [hj,l,rh] with n hn ln rn
  filter_upwards [hn,ln,rn,mono n (2*2^j) a ha,mono n (3*2^j) a ha] with k hk lk rk m₂ m₃
  obtain ⟨t,⟨qt,tr⟩,ht⟩ := hk
  obtain ⟨u,⟨pu,uq⟩,hu⟩ := lk
  obtain ⟨v,⟨rv,vs⟩,hv⟩ := rk
  have au := ap.le.trans pu
  have ut := uq.trans qt
  have tv := tr.trans rv
  have at' := au.trans ut
  have av := at'.trans tv
  have bt := (tv.trans vs).trans sb.le
  let x := (t*2^k)^2
  have box (L : ℕ) (hL : L ∈ ({2,3} : Finset ℕ))
      (m : MonotoneOn (fun z => A n (L*2^j) ((z*2^k)^2) * z) (Set.Ici a)) :
      d n*p-7*δ*b < A n L x*t ∧ A n L x*t < d n*s+7*δ*b :=
    bracket_value (dp n) ha ap.le sb.le pu ut tv vs dpos
      (hu L hL) (hv L hL) (m au at' ut) (m at' av tv) (ht L hL)
  obtain ⟨l₂,u₂⟩ := box 2 (by simp) m₂
  obtain ⟨l₃,u₃⟩ := box 3 (by simp) m₃
  have tp := ha.trans_le at'
  have eq : raw x / 2^k = (3*A n 3 x - 2*A n 2 x)*t := by
    rw [base, show Real.sqrt x = t*2^k from Real.sqrt_sq (by positivity)]
    field_simp
  have lo : a ≤ 3*p-2*s := by unfold p s; linarith
  have hi : 3*s-2*p ≤ b := by unfold p s; linarith
  refine ⟨t,⟨at',bt⟩,?_⟩
  change d n*a-e < raw x / 2^k ∧ raw x / 2^k < d n*b+e
  rw [eq]
  constructor
  · linarith only [l₃,u₂,de,mul_le_mul_of_nonneg_left lo (dp n)]
  · linarith only [u₃,l₂,de,mul_le_mul_of_nonneg_left hi (dp n)]

/-- The two prime-counting estimates imply both limits with the same constant. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_lang_trotter_conjecture_R1.H2 := by
  intro hp hb hs ht E _ hj r hr hu
  obtain ⟨c,hc⟩ := hp E hj
  let V (n : ℕ) : Set FinitePlace :=
    {v | ∃ j : ℤ, v ∈ goodPlacesWithTrace E (r + j * (n.factorial:ℤ))}
  let B (n : ℕ) (x : ℝ) :=
    (2 / Real.pi) * ((n.factorial:ℝ) *
      ({v ∈ V n | (residueSize v : ℝ) ≤ x}.ncard:ℝ) * Real.log x / x)
  let raw (u : ℤ) (x : ℝ) :=
    ({v ∈ goodPlacesWithTrace E u | (residueSize v : ℝ) ≤ x}.ncard : ℝ) * Real.log x
  let A (n L : ℕ) (x : ℝ) :=
    (∑ j ∈ range L, raw (r + ((j:ℤ) - ((L / 2 : ℕ):ℤ) - 1) * (n.factorial:ℤ)) x /
      Real.sqrt x) / L
  let u := fun n => traceDensity (c n) r
  let d := fun n => (2 / Real.pi) * u n
  have hB (n) : Tendsto (B n) atTop (𝓝 (d n)) := hb E hj r hr n (c n)
  have pi : 0 < 2 / Real.pi := by positivity
  have up (n) : 0 ≤ u n := ((hu c).2.2 n).2.1
  have dp (n) : 0 ≤ d n := mul_nonneg pi.le (up n)
  by_cases live : ∀ n, (V n).Infinite
  · have third (n : ℕ) (x : ℝ) :
        3 * A n 3 x - 2 * A n 2 x = raw r x / Real.sqrt x := by
      unfold A
      norm_num [sum_range_succ]
      ring
    have broad := wide_samples (A := A) (B := B) (d := d) hB (ht E hj r hr live)
    have hit := combine_samples (A := A) (raw := raw r) (d := d) third
      (fun n L _ ha => block_order raw
        (fun z => count_mono (goodPlacesWithTrace E z) residueSize) r n L ha)
      dp (hs E hj r hr live) broad
    obtain ⟨C,dlim,flim⟩ := recover_limits (raw := raw r) (d := d)
      (count_mono (goodPlacesWithTrace E r) residueSize) dp hit
    refine ⟨c,C,dlim,flim,?_⟩
    intro zero
    by_contra h
    obtain ⟨pos,step⟩ := hc r hr h
    obtain ⟨b,bp,tail⟩ := lower_tail up pos step
    have ev := dlim.eventually (gt_mem_nhds (show C < 2 / Real.pi * b by
      rw [zero]; exact mul_pos pi bp))
    obtain ⟨n,hn,hlt⟩ := (tail.and ev).exists
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn pi.le)) hlt
  · push Not at live
    obtain ⟨m,hm⟩ := live
    have hf : (goodPlacesWithTrace E r).Finite := by
      apply hm.subset
      intro v hv
      exact ⟨0,by simpa using hv⟩
    have smaller {n : ℕ} (hn : m ≤ n) : V n ⊆ V m := by
      obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial hn
      rintro v ⟨j,hv⟩
      refine ⟨j*k, ?_⟩
      rw [hk,Nat.cast_mul] at hv
      convert hv using 3
      ring
    refine ⟨c,0,?_,?_,fun _ => hf⟩
    · change Tendsto d atTop (𝓝 0)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      have hq : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa only [Real.rpow_one] using
          (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
      have hz := (hq.const_mul ((n.factorial:ℝ) * ((V n).ncard:ℝ))).const_mul
        (2 / Real.pi)
      rw [mul_zero, mul_zero] at hz
      refine tendsto_nhds_unique (hz.congr' ?_) (hB n)
      filter_upwards [finite_sublevels (hm.subset (smaller hn)) residueSize] with x hx
      simp only [B,hx,mul_div_assoc]
    · have hq : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
        simpa only [Real.sqrt_eq_rpow] using
          (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
      have hz := hq.const_mul ((goodPlacesWithTrace E r).ncard:ℝ)
      rw [mul_zero] at hz
      refine hz.congr' ?_
      filter_upwards [finite_sublevels hf residueSize] with x hx
      simp only [hx,mul_div_assoc]

end OMA.R_wpc_lang_trotter_conjecture_R1_H2_R2
