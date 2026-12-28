import OMAStatements.S_arxiv_2002_06221
-- Earlier partial proof by: claude-opus-5-6

/-!
# Divergent simultaneous approximation on affine subspaces

On a line t ↦ a t + b, let K be the compact set of parameters in a bounded
closed interval missing every denominator from N onwards. Write A = max |a j|.
For m = 2^i and 2/m ≤ ψ(Q), we bound the length of K times Q/m^d.

* A shifted pigeonhole grid either gives Q/m^d ≤ (N+1)/m or places each
  point of K near a center y with error < 1/m at some denominator q ≤ Q.
  The distance times Q/m^d is then less than (N+1)/(A m q).
* Group the centers with error < ψ(q)/2 by their cuts in K. Take the least
  eligible denominator q_c in each group over all scales. The intervals of
  radius ψ(q_c)/(2 A q_c) about these representatives have constant cut,
  so they are disjoint and the sum of their lengths is finite.
* On K each group needs only two covering balls, about the endpoints of the
  cut. Monotonicity gives ψ(q_c) ≥ 2/m for any contributing group. Thus
  the contribution of the group after weighting is bounded by a constant
  times 1/(m q_c), summable over these m with sum at most a constant times
  ψ(q_c)/q_c. The resulting bound is summable in i uniformly over Q.

Grouping any finite set of denominators by the scale of ψ now forces
the series of ψ(q)^d to converge if K has positive length. Finally slice
the affine subspace along a nonzero vector in its direction.
-/

open OMA.S_arxiv_2002_06221
open MeasureTheory Metric Filter Finset
open scoped ENNReal Topology

namespace OMA.Alvey
noncomputable section

private def closeAt {d : ℕ} (a b : Fin d → ℝ) (q : ℕ+) (y ε : ℝ) : Prop :=
  ∃ p : Fin d → ℤ, ∀ i, |((q : ℕ) : ℝ) * (a i * y + b i) - (p i : ℝ)| < ε

private def hit {d : ℕ} (a b : Fin d → ℝ) (ψ : ℕ+ → ℝ) (N : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℕ+, N ≤ (q : ℕ) ∧ closeAt a b q x (ψ q)

private def cut (K : Set ℝ) (y : ℝ) := {x ∈ K | x < y}

private def scale (i : ℕ) : ℝ := 1 / (2:ℝ)^i

private def cost (u : ℝ) (q : ℕ+) (i : ℕ) :=
  if 2 * scale i ≤ u then scale i / ((q : ℕ) : ℝ) else 0

private theorem scale_pos (i : ℕ) : 0 < scale i := by
  unfold scale
  positivity

private theorem scale_next (i : ℕ) : 2 * scale (i+1) = scale i := by
  simp only [scale, pow_succ]
  ring

private theorem scale_summable : Summable scale := by
  exact summable_geometric_two.congr fun i => by simp [scale]

private theorem cost_nonneg (u : ℝ) (q : ℕ+) (i : ℕ) : 0 ≤ cost u q i := by
  have hx := scale_pos i
  unfold cost
  split <;> positivity

private theorem cost_one (u : ℝ) (hu : 0 < u) (q : ℕ+) :
    Summable (cost u q) ∧ ∑' i, cost u q i ≤ u / ((q : ℕ) : ℝ) := by
  have hq : (0:ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.mpr q.pos
  let f := fun i => min u (2 * scale i) / ((q : ℕ) : ℝ)
  have step : ∀ i, cost u q i ≤ f i - f (i+1) := by
    intro i
    have sp := scale_pos i
    simp only [f, scale_next, ← sub_div, cost]
    split
    · rename_i h
      rw [min_eq_right h, min_eq_right (by linarith : scale i ≤ u)]
      apply le_of_eq
      ring
    · exact div_nonneg (sub_nonneg.mpr (min_le_min le_rfl (by linarith))) hq.le
  have bound : ∀ n, ∑ i ∈ range n, cost u q i ≤ u / ((q : ℕ) : ℝ) := by
    intro n
    calc
      _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := sum_le_sum fun i _ => step i
      _ = f 0 - f n := by rw [sum_range_sub']
      _ ≤ f 0 := sub_le_self _ (div_nonneg (le_min hu.le (by have := scale_pos n; linarith)) hq.le)
      _ ≤ _ := div_le_div_of_nonneg_right (min_le_left _ _) hq.le
  exact ⟨summable_of_sum_range_le (cost_nonneg u q) bound,
    Real.tsum_le_of_sum_range_le (cost_nonneg u q) bound⟩

private theorem sumCosts {C : Type} (q : C → ℕ+) (ψ : ℕ+ → ℝ) (hp : ∀ r, 0 < ψ r)
    (hs : Summable (fun c => ψ (q c) / ((q c : ℕ) : ℝ))) :
    (∀ i, Summable fun c => cost (ψ (q c)) (q c) i) ∧
    Summable (fun i => ∑' c, cost (ψ (q c)) (q c) i) := by
  let f : C × ℕ → ℝ := fun p => cost (ψ (q p.1)) (q p.1) p.2
  have nn : 0 ≤ f := fun p => cost_nonneg _ _ _
  have h : Summable f := by
    refine (summable_prod_of_nonneg nn).mpr ⟨fun c => (cost_one (ψ (q c)) (hp (q c)) (q c)).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun c => tsum_nonneg fun i => nn (c,i))
      (fun c => (cost_one _ (hp (q c)) (q c)).2) hs
  exact ⟨h.prod_symm.prod_factor, h.prod_symm.prod⟩

private theorem pickScale (u : ℝ) (hu : 0 < u) (B : ℝ) (hb : u ≤ B) :
    ∃ i, 2 * scale i ≤ u ∧ u ≤ (4+B) * scale i := by
  have ex : ∃ i, 2 * scale i ≤ u := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (2 / u) (by norm_num : (1:ℝ) < 2)
    refine ⟨i, ?_⟩
    simp only [scale, ← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hu).mp hi])
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases h : Nat.find ex with
  | zero => simp [scale]; linarith
  | succ i =>
    have hi : u < 2 * scale i := lt_of_not_ge (Nat.find_min ex (by omega : i < Nat.find ex))
    have hs := scale_next i
    have pos := scale_pos (i+1)
    nlinarith

private theorem dyadicBound {d : ℕ} {ψ : ℕ+ → ℝ}
    (hp : ∀ q, 0 < ψ q) (hm : Antitone ψ) {μ : ℝ} (hμ : 0 < μ)
    {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ i, 0 ≤ f i)
    (bound : ∀ i (Q : ℕ+), 2 * scale i ≤ ψ Q →
      μ * ((Q : ℕ) : ℝ) * scale i ^ d ≤ f i) :
    Summable (fun q => (ψ q)^d) := by
  classical
  let B := (4+ψ 1)^d
  have bp : 0 < B := by have := hp 1; unfold B; positivity
  choose k lo hi using fun q => pickScale (ψ q) (hp q) (ψ 1) (hm (show (1 : ℕ+) ≤ q from q.pos))
  refine summable_of_sum_le (c := B * (∑' i, f i) / μ) (fun q => (pow_nonneg (hp q).le d)) ?_
  intro s
  rw [le_div_iff₀ hμ, mul_comm _ μ]
  let I := s.image k
  have mem : ∀ q ∈ s, k q ∈ I := fun q hq => mem_image_of_mem k hq
  rw [← sum_fiberwise_of_maps_to mem, mul_sum]
  refine le_trans (b := ∑ i ∈ I, B * f i) (sum_le_sum ?_) ?_
  · intro i hiI
    let t := s.filter (fun q => k q = i)
    obtain ⟨r,hr,eq⟩ := mem_image.mp hiI
    obtain ⟨Q,hQ,hmax⟩ := t.exists_max_image id ⟨r,mem_filter.mpr ⟨hr,eq⟩⟩
    have size : t.card ≤ (Q : ℕ) := by
      have aux : t.card ≤ (Icc 1 (Q : ℕ)).card :=
        card_le_card_of_injOn PNat.val (fun q hq => mem_Icc.mpr ⟨q.pos,hmax q hq⟩)
          PNat.coe_injective.injOn
      simpa [Nat.card_Icc] using aux
    have qi : k Q = i := (mem_filter.mp hQ).2
    have h := bound i Q (qi ▸ lo Q)
    have sp := scale_pos i
    have small : ∑ q ∈ t, ψ q ^ d ≤ ∑ _q ∈ t, B * scale i ^ d := by
      refine sum_le_sum fun q hq => ?_
      have hh := hi q
      rw [(mem_filter.mp hq).2] at hh
      simpa only [mul_pow,B] using pow_le_pow_left₀ (hp q).le hh d
    rw [sum_const, nsmul_eq_mul] at small
    calc
      _ ≤ μ * ((t.card : ℝ) * (B * scale i ^ d)) := mul_le_mul_of_nonneg_left small hμ.le
      _ ≤ μ * (((Q : ℕ) : ℝ) * (B * scale i ^ d)) := by gcongr
      _ = B * (μ * ((Q : ℕ) : ℝ) * scale i ^ d) := by ring
      _ ≤ B * f i := mul_le_mul_of_nonneg_left h bp.le
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum I fun i _ => hn i) bp.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2002.06221.R1.lean (via LTS Wiki)
-- The equal-box argument with an arbitrary finite index set.
private theorem collide {d m : ℕ} (hm : 0 < m) {ι : Type} [Fintype ι]
    (v : ι → Fin d → ℝ) (hcard : m^d < Fintype.card ι) :
    ∃ s t : ι, s ≠ t ∧ ∃ p : Fin d → ℤ, ∀ i,
      |(m : ℝ) * (v t i - v s i - (p i : ℝ))| < 1 := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  let box : ι → Fin d → Fin m := fun s i =>
    ⟨⌊(m:ℝ) * Int.fract (v s i)⌋₊, by
      rw [Nat.floor_lt (by positivity)]
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (v s i)) mp⟩
  have size : Fintype.card (Fin d → Fin m) < Fintype.card ι := by simpa using hcard
  obtain ⟨s,t,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box size
  refine ⟨s,t,hne,fun i => ⌊v t i⌋ - ⌊v s i⌋, fun i => ?_⟩
  have eq : ⌊(m:ℝ) * Int.fract (v s i)⌋₊ = ⌊(m:ℝ) * Int.fract (v t i)⌋₊ :=
    congrArg Fin.val (congrFun heq i)
  let k := ⌊(m:ℝ) * Int.fract (v s i)⌋₊
  have a : (k:ℝ) ≤ m * Int.fract (v s i) :=
    Nat.floor_le (mul_nonneg mp.le (Int.fract_nonneg _))
  have b : (m:ℝ) * Int.fract (v s i) < k + 1 := Nat.lt_floor_add_one _
  have c : (k:ℝ) ≤ m * Int.fract (v t i) := by
    unfold k
    rw [eq]
    exact Nat.floor_le (mul_nonneg mp.le (Int.fract_nonneg _))
  have e : (m:ℝ) * Int.fract (v t i) < k + 1 := by
    unfold k
    rw [eq]
    exact Nat.lt_floor_add_one _
  rw [Int.cast_sub, show v t i - v s i - ((⌊v t i⌋:ℝ) - (⌊v s i⌋:ℝ)) =
    Int.fract (v t i) - Int.fract (v s i) by unfold Int.fract; ring, mul_sub, abs_lt]
  constructor <;> linarith

private theorem grid_unique {m u v : ℕ} (hu : u < m) (hv : v < m) (p : ℤ)
    (h : |(u:ℝ) - (v:ℝ) - (m:ℝ) * (p:ℝ)| < 1) : u = v := by
  have hi : |(u:ℤ) - (v:ℤ) - (m:ℤ) * p| < 1 := by exact_mod_cast h
  rw [abs_lt] at hi
  have eq : (u:ℤ) - (v:ℤ) = (m:ℤ) * p := by omega
  rcases lt_trichotomy p 0 with hneg|hz|hpos
  · have hle : (m:ℤ) * p ≤ (m:ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · rw [hz,mul_zero] at eq
    omega
  · have hle : (m:ℤ) * 1 ≤ (m:ℤ) * p :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

set_option maxHeartbeats 800000 in
/-- Pigeonhole along the denominator and along a grid of shifts parallel to the line.
The coordinate j separates the shifts with an identical denominator. -/
private theorem shifted_grid {d m H k J : ℕ} (hm : 0 < m) (hH : 0 < H)
    (hj : J < m) (hsize : m^d < (k+1)*(J+1))
    (a b : Fin d → ℝ) (j : Fin d) (ha : 0 < |a j|) (x : ℝ) :
    ∃ (q : ℕ+) (y : ℝ), H ≤ (q : ℕ) ∧ (q : ℕ) ≤ k * H ∧
      closeAt a b q y (1 / (m:ℝ)) ∧
      |x-y| * ((m:ℝ) * |a j| * ((q : ℕ) : ℝ)) ≤ (J:ℝ) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have an : a j ≠ 0 := abs_pos.mp ha
  let I := Fin (k+1) × Fin (J+1)
  let v : I → Fin d → ℝ := fun s i =>
    (s.1.val:ℝ) * H * (a i * x + b i) + (s.2.val:ℝ) * a i / ((m:ℝ) * a j)
  have many : m^d < Fintype.card I := by simpa [I] using hsize
  obtain ⟨s,t,ne,p,hp⟩ := collide hm v many
  have diff : s.1.val ≠ t.1.val := by
    intro h
    have same : t.2.val = s.2.val := by
      apply grid_unique (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ t.2.isLt) hj)
        (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2.isLt) hj) (p j)
      have idj : (m:ℝ) * (v t j - v s j - (p j:ℝ)) =
          (t.2.val:ℝ) - (s.2.val:ℝ) - (m:ℝ)*(p j:ℝ) := by
        dsimp only [v]
        rw [h]
        field_simp
        ring
      rw [← idj]
      exact hp j
    exact ne (Prod.ext (Fin.ext h) (Fin.ext same.symm))
  obtain ⟨s,t,p,lt,hp⟩ : ∃ (s t : I) (p : Fin d → ℤ), s.1.val < t.1.val ∧
      ∀ i, |(m:ℝ) * (v t i - v s i - (p i:ℝ))| < 1 := by
    rcases lt_or_gt_of_ne diff with lt|gt
    · exact ⟨s,t,p,lt,hp⟩
    · refine ⟨t,s,fun i => -p i,gt,fun i => ?_⟩
      rw [Int.cast_neg, show (m:ℝ) * (v s i - v t i - -(p i:ℝ)) =
        -((m:ℝ) * (v t i - v s i - (p i:ℝ))) by ring, abs_neg]
      exact hp i
  let q : ℕ+ := ⟨(t.1.val - s.1.val) * H, Nat.mul_pos (by omega) hH⟩
  let z := (t.2.val:ℝ) - (s.2.val:ℝ)
  let y := x + z / ((m:ℝ) * a j * ((q : ℕ) : ℝ))
  have qp : (0:ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.mpr q.pos
  have qlo : H ≤ (q : ℕ) := Nat.le_mul_of_pos_left H (by omega)
  have qhi : (q : ℕ) ≤ k*H := Nat.mul_le_mul_right H
    ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ t.1.isLt))
  refine ⟨q,y,qlo,qhi,⟨p,fun i => ?_⟩,?_⟩
  · have cast : ((q : ℕ) : ℝ) = ((t.1.val:ℝ) - (s.1.val:ℝ)) * (H:ℝ) := by
      change (((t.1.val - s.1.val) * H : ℕ) : ℝ) = _
      rw [Nat.cast_mul,Nat.cast_sub lt.le]
    have shift : ((q : ℕ) : ℝ) * (a i * y + b i) = v t i - v s i := by
      calc
        _ = ((q : ℕ) : ℝ) * (a i * x + b i) + z * a i / ((m:ℝ) * a j) := by
          unfold y
          field_simp
          ring
        _ = _ := by
          rw [cast]
          dsimp only [v,z]
          ring
    rw [shift,lt_div_iff₀ mp,mul_comm]
    have h := hp i
    rw [abs_mul,abs_of_pos mp] at h
    exact h
  · have tz : (t.2.val:ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ t.2.isLt
    have sz : (s.2.val:ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ s.2.isLt
    have zn : |z| ≤ (J:ℝ) := by
      unfold z
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t.2.val, Nat.cast_nonneg (α := ℝ) s.2.val]
    unfold y
    rw [show x - (x + z / ((m:ℝ) * a j * ((q : ℕ) : ℝ))) =
      -(z / ((m:ℝ) * a j * ((q : ℕ) : ℝ))) by ring, abs_neg, abs_div,
      abs_mul, abs_mul, abs_of_pos mp, abs_of_pos qp, div_mul_cancel₀ _ (by positivity)]
    exact zn

/-- Either the weighted size of the level is already small, or every parameter
is close to the center of a simultaneous approximation with controlled denominator. -/
private theorem expanded {d m H : ℕ} (hm : 0 < m) (hH : 0 < H)
    (a b : Fin d → ℝ) (j : Fin d) (ha : 0 < |a j|) (Q : ℕ+) :
    ((Q:ℕ):ℝ) * (1 / (m:ℝ))^d ≤ H * (1 / (m:ℝ)) ∨
    ∀ x : ℝ, ∃ (q : ℕ+) (y : ℝ), H ≤ (q : ℕ) ∧ q ≤ Q ∧
      closeAt a b q y (1 / (m:ℝ)) ∧ |x-y| ≤ 1 / |a j| ∧
      |x-y| * (((Q:ℕ):ℝ) * (1 / (m:ℝ))^d) <
        ((H:ℝ) / |a j|) * ((1 / (m:ℝ)) / ((q:ℕ):ℝ)) := by
  let k := (Q:ℕ) / H
  let J := m^d / (k+1)
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have Qk : (Q:ℕ) < H * (k+1) := Nat.lt_mul_div_succ _ hH
  have Jk : J * (k+1) ≤ m^d := Nat.div_mul_le_self _ _
  rcases le_or_gt m J with big|small
  · left
    have h : (Q:ℕ) * m ≤ H * m^d := by
      calc
        _ ≤ H * (k+1) * m := Nat.mul_le_mul_right _ Qk.le
        _ = H * (m * (k+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ big).trans Jk)
    have h' : ((Q:ℕ):ℝ) * m ≤ H * (m:ℝ)^d := by exact_mod_cast h
    rw [one_div_pow, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one]
    exact (div_le_div_iff₀ (by positivity) mp).mpr h'
  right
  intro x
  obtain ⟨q,y,lo,hi,ok,err⟩ := shifted_grid hm hH small (Nat.lt_mul_div_succ (m^d)
    (Nat.succ_pos k)) a b j ha x
  have qp : (0:ℝ) < ((q:ℕ):ℝ) := Nat.cast_pos.mpr q.pos
  have q1 : (1:ℝ) ≤ ((q:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (q:ℕ) from q.pos)
  refine ⟨q,y,lo,hi.trans (Nat.div_mul_le_self _ _),ok,?_,?_⟩
  · apply (le_div_iff₀ ha).mpr
    apply le_of_mul_le_mul_right _ mp
    calc
      _ ≤ |x-y| * ((m:ℝ) * |a j| * ((q:ℕ):ℝ)) := by
        rw [← mul_assoc, show |x-y| * ((m:ℝ) * |a j|) = |x-y| * |a j| * m by ring]
        exact le_mul_of_one_le_right (by positivity) q1
      _ ≤ J := err
      _ ≤ 1 * (m:ℝ) := by rw [one_mul]; exact_mod_cast small.le
  · have aux : J * (Q:ℕ) < H * m^d := by
      by_cases h : J = 0
      · rw [h,zero_mul]
        positivity
      calc
        _ < J * (H * (k+1)) := Nat.mul_lt_mul_of_pos_left Qk (Nat.pos_of_ne_zero h)
        _ = H * (J * (k+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ Jk
    have aux' : (J:ℝ) * ((Q:ℕ):ℝ) < H * (m:ℝ)^d := by exact_mod_cast aux
    have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_right err
      (Nat.cast_nonneg (α := ℝ) (Q:ℕ))) aux'
    rw [one_div_pow]
    field_simp
    linarith

/-- Group centers by the cut they induce in K. Use the least eligible
denominator of each group, even when smaller scales introduce new centers. -/
private theorem selectCuts (K : Set ℝ) (P : ℕ+ → ℝ → Prop) :
    ∃ (C : Type) (q : C → ℕ+) (y : C → ℝ),
      (∀ c, P (q c) (y c)) ∧ Function.Injective (fun c => cut K (y c)) ∧
      ∀ (r : ℕ+) (z : ℝ), P r z → ∃ c, q c ≤ r ∧ cut K z = cut K (y c) := by
  let S := fun t : Set ℝ => {r : ℕ+ | ∃ z, P r z ∧ cut K z = t}
  let C := {t : Set ℝ // (S t).Nonempty}
  let q : C → ℕ+ := fun c => wellFounded_lt.min (S c.val) c.property
  have spec : ∀ c : C, ∃ z, P (q c) z ∧ cut K z = c.val :=
    fun c => wellFounded_lt.min_mem (S c.val) c.property
  choose y py eq using spec
  refine ⟨C,q,y,py,?_,?_⟩
  · intro c c' h
    exact Subtype.ext ((eq c).symm.trans (h.trans (eq c')))
  · intro r z h
    have mem : r ∈ S (cut K z) := ⟨z,h,rfl⟩
    let c : C := ⟨cut K z, r, mem⟩
    exact ⟨c,le_of_not_gt (wellFounded_lt.not_lt_min (S (cut K z)) mem),(eq c).symm⟩

private theorem cut_ball {d : ℕ} {a b : Fin d → ℝ} {ψ : ℕ+ → ℝ} {N : ℕ}
    {A : ℝ} (hA : 0 < A) (ha : ∀ i, |a i| ≤ A)
    {K : Set ℝ} (bad : ∀ x ∈ K, ¬ hit a b ψ N x)
    {q : ℕ+} {y : ℝ} (hq : N ≤ (q : ℕ)) (hy : closeAt a b q y (ψ q / 2))
    {z : ℝ} (hz : z ∈ ball y (ψ q / ((q:ℕ):ℝ) / (2*A))) :
    cut K z = cut K y := by
  have qp : (0:ℝ) < ((q:ℕ):ℝ) := Nat.cast_pos.mpr q.pos
  have far : ∀ x ∈ K, ψ q / ((q:ℕ):ℝ) / (2*A) ≤ |x-y| := by
    intro x hx
    by_contra! h
    apply bad x hx
    obtain ⟨p,hp⟩ := hy
    refine ⟨q,hq,p,fun i => ?_⟩
    have small : ((q:ℕ):ℝ) * A * |x-y| < ψ q / 2 := by
      rw [lt_div_iff₀ (by positivity : 0 < 2*A),lt_div_iff₀ qp] at h
      linarith
    calc
      _ = |((q:ℕ):ℝ) * a i * (x-y) +
          (((q:ℕ):ℝ) * (a i * y + b i) - (p i:ℝ))| := by congr 1; ring
      _ ≤ |((q:ℕ):ℝ) * a i * (x-y)| +
          |((q:ℕ):ℝ) * (a i * y + b i) - (p i:ℝ)| := abs_add_le _ _
      _ < ψ q / 2 + ψ q / 2 := by
        refine add_lt_add ?_ (hp i)
        rw [abs_mul,abs_mul,abs_of_pos qp]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ha i) qp.le) (abs_nonneg _)) small
      _ = ψ q := by ring
  rw [mem_ball,Real.dist_eq,abs_lt] at hz
  ext x
  change (x ∈ K ∧ x < z) ↔ (x ∈ K ∧ x < y)
  refine and_congr_right fun hx => ?_
  have h := far x hx
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    constructor <;> intro <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h
    constructor <;> intro <;> linarith

private def eligible {d : ℕ} (a b : Fin d → ℝ) (ψ : ℕ+ → ℝ) (N : ℕ)
    (B : ℝ) (q : ℕ+) (y : ℝ) : Prop :=
  N ≤ (q:ℕ) ∧ |y| ≤ B ∧ closeAt a b q y (ψ q / 2)

/-- The approximation at each representative provides a disjoint open
interval of length proportional to ψ(q)/q. -/
private theorem packCuts {d : ℕ} {a b : Fin d → ℝ} {ψ : ℕ+ → ℝ} {N : ℕ}
    (hp : ∀ q, 0 < ψ q) (hm : Antitone ψ)
    {A : ℝ} (hA : 0 < A) (ha : ∀ i, |a i| ≤ A)
    {K : Set ℝ} (bad : ∀ x ∈ K, ¬ hit a b ψ N x)
    {B : ℝ} {C : Type} {q : C → ℕ+} {y : C → ℝ}
    (good : ∀ c, eligible a b ψ N B (q c) (y c))
    (inj : Function.Injective (fun c => cut K (y c))) :
    Summable (fun c => ψ (q c) / ((q c : ℕ) : ℝ)) := by
  let r := fun c => ψ (q c) / ((q c : ℕ) : ℝ) / (2*A)
  let U := fun c => ball (y c) (r c)
  let R := B + ψ 1 / (2*A)
  have rp : ∀ c, 0 < r c := by
    intro c
    unfold r
    have := hp (q c)
    have : (0:ℝ) < ((q c:ℕ):ℝ) := Nat.cast_pos.mpr (q c).pos
    positivity
  have sub : ∀ c, U c ⊆ Set.Icc (-R) R := by
    intro c z hz
    have q1 : (1:ℝ) ≤ ((q c:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (q c:ℕ) from (q c).pos)
    have rle : r c ≤ ψ 1 / (2*A) := by
      exact div_le_div_of_nonneg_right
        ((div_le_self (hp (q c)).le q1).trans (hm (show (1:ℕ+) ≤ q c from (q c).pos))) (by positivity)
    rw [Set.mem_Icc,← abs_le]
    have h : |z-y c| < r c := by simpa [U,mem_ball,Real.dist_eq] using hz
    calc
      _ = |z-y c + y c| := by rw [sub_add_cancel]
      _ ≤ |z-y c| + |y c| := abs_add_le _ _
      _ ≤ R := by unfold R; linarith [(good c).2.1]
  have sep : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun z hi hj => ne (inj ?_)
    exact (cut_ball hA ha bad (good i).1 (good i).2.2 hi).symm.trans
      (cut_ball hA ha bad (good j).1 (good j).2.2 hj)
  have v : Summable fun c => volume.real (U c) := by
    refine summable_of_sum_le (c := volume.real (Set.Icc (-R) R))
      (fun c => measureReal_nonneg) fun s => ?_
    have dis : (↑s : Set C).PairwiseDisjoint U := fun i _ j _ ne => sep ne
    rw [← measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
      (fun c _ => measure_ne_top_of_subset (sub c) measure_Icc_lt_top.ne)]
    apply measureReal_mono _ measure_Icc_lt_top.ne
    exact Set.iUnion₂_subset fun c _ => sub c
  apply (v.mul_left A).congr
  intro c
  dsimp only [U]
  rw [Real.volume_real_ball (rp c).le]
  unfold r
  field_simp

/-- All points of K within r of any center realizing the same cut are
within r of one of just two fixed endpoints. -/
private theorem near_cut {K : Set ℝ} {x y r : ℝ} (hx : x ∈ K) (h : |x-y| < r) :
    x ∈ ball (sSup (cut K y)) r ∪ ball (sInf (K \ cut K y)) r := by
  rcases lt_or_ge x y with left|right
  · left
    have mem : x ∈ cut K y := ⟨hx,left⟩
    have ub : ∀ z ∈ cut K y, z ≤ y := fun _ hz => hz.2.le
    have le := le_csSup (s := cut K y) ⟨y,ub⟩ mem
    have hi := csSup_le (s := cut K y) ⟨x,mem⟩ ub
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr le)]
    rw [abs_of_nonpos (sub_nonpos.mpr left.le)] at h
    linarith
  · right
    have mem : x ∈ K \ cut K y := ⟨hx,fun h => (not_lt.mpr right) h.2⟩
    have lb : ∀ z ∈ K \ cut K y, y ≤ z :=
      fun _ hz => le_of_not_gt fun lt => hz.2 ⟨hz.1,lt⟩
    have le := csInf_le (s := K \ cut K y) ⟨y,lb⟩ mem
    have lo := le_csInf (s := K \ cut K y) ⟨x,mem⟩ lb
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    rw [abs_of_nonneg (sub_nonneg.mpr right)] at h
    linarith

private theorem chargeCover {K : Set ℝ} (kc : IsCompact K) {C : Type} (t : C → Set ℝ)
    (f : C → ℝ) (fnn : ∀ c, 0 ≤ f c) (fs : Summable f)
    {W L : ℝ} (wp : 0 < W) (lp : 0 < L)
    (cover : ∀ x ∈ K, ∃ (y : ℝ) (c : C), cut K y = t c ∧ |x-y| * W < L * f c) :
    volume.real K * W ≤ 4 * L * ∑' c, f c := by
  let r := fun c => L * f c / W
  let U := fun c => ball (sSup (t c)) (r c) ∪ ball (sInf (K \ t c)) (r c)
  have rn : ∀ c, 0 ≤ r c := fun c => div_nonneg (mul_nonneg lp.le (fnn c)) wp.le
  have sub : K ⊆ ⋃ c, U c := by
    intro x hx
    obtain ⟨y,c,eq,h⟩ := cover x hx
    apply Set.mem_iUnion.mpr
    refine ⟨c,?_⟩
    have h' : |x-y| < r c := (lt_div_iff₀ wp).mpr h
    have near := near_cut hx h'
    rw [eq] at near
    exact near
  obtain ⟨s,hs⟩ := kc.elim_finite_subcover U
    (fun c => isOpen_ball.union isOpen_ball) sub
  have fin : volume (⋃ c ∈ s, U c) ≠ ∞ :=
    (measure_biUnion_lt_top s.finite_toSet
      (fun c _ => (measure_union_ne_top measure_ball_ne_top measure_ball_ne_top).lt_top)).ne
  have size : volume.real K ≤ ∑ c ∈ s, volume.real (U c) :=
    (measureReal_mono hs fin).trans (measureReal_biUnion_finset_le s U)
  calc
    _ ≤ (∑ c ∈ s, volume.real (U c)) * W := mul_le_mul_of_nonneg_right size wp.le
    _ = ∑ c ∈ s, volume.real (U c) * W := sum_mul _ _ _
    _ ≤ ∑ c ∈ s, 4 * L * f c := by
      apply sum_le_sum
      intro c _
      have bnd : volume.real (U c) ≤ 2 * r c + 2 * r c := by
        unfold U
        refine (measureReal_union_le _ _).trans ?_
        rw [Real.volume_real_ball (rn c),Real.volume_real_ball (rn c)]
      apply (mul_le_mul_of_nonneg_right bnd wp.le).trans
      unfold r
      apply le_of_eq
      field_simp
      ring
    _ = 4 * L * ∑ c ∈ s, f c := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (fs.sum_le_tsum s (fun c _ => fnn c)) (by positivity)

private theorem oneScale {d : ℕ} {a b : Fin d → ℝ} {ψ : ℕ+ → ℝ}
    (hm : Antitone ψ) (N : ℕ) {j : Fin d} (ha : 0 < |a j|)
    {K : Set ℝ} (kc : IsCompact K) {D : ℝ} (kb : ∀ x ∈ K, |x| ≤ D)
    {C : Type} (q : C → ℕ+) (y : C → ℝ)
    (rep : ∀ (r : ℕ+) (z : ℝ), eligible a b ψ N (D + 1 / |a j|) r z →
      ∃ c, q c ≤ r ∧ cut K z = cut K (y c))
    (i : ℕ) (fs : Summable fun c => cost (ψ (q c)) (q c) i)
    (Q : ℕ+) (hQ : 2 * scale i ≤ ψ Q) :
    volume.real K * ((Q:ℕ):ℝ) * scale i ^ d ≤
      volume.real K * ((N+1:ℕ):ℝ) * scale i +
        4 * (((N+1:ℕ):ℝ) / |a j|) * ∑' c, cost (ψ (q c)) (q c) i := by
  let m : ℕ := 2^i
  have em : 1 / (m:ℝ) = scale i := by simp [m,scale]
  have h := expanded (m := m) (by unfold m; positivity) (Nat.succ_pos N) a b j ha Q
  rw [em] at h
  have vp : 0 ≤ volume.real K := measureReal_nonneg
  have sp := scale_pos i
  have qp : 0 < ((Q:ℕ):ℝ) := Nat.cast_pos.mpr Q.pos
  have lp : 0 < ((N+1:ℕ):ℝ) / |a j| := by positivity
  rw [mul_assoc (volume.real K) ((Q:ℕ):ℝ)]
  rcases h with small|large
  · have total : 0 ≤ ∑' c, cost (ψ (q c)) (q c) i := tsum_nonneg fun c => cost_nonneg _ _ _
    rw [mul_assoc (volume.real K) ((N+1:ℕ):ℝ)]
    exact (mul_le_mul_of_nonneg_left small vp).trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine chargeCover kc (fun c => cut K (y c)) _ (fun c => cost_nonneg _ _ _) fs
      (by positivity) lp ?_
    intro x hx
    obtain ⟨r,z,lo,hi,⟨p,ok⟩,dist,prod⟩ := large x
    have zb : |z| ≤ D + 1 / |a j| := by
      calc
        _ = |x - (x-z)| := by rw [sub_sub_cancel]
        _ ≤ |x| + |x-z| := abs_sub _ _
        _ ≤ _ := add_le_add (kb x hx) dist
    have thr : 2 * scale i ≤ ψ r := hQ.trans (hm hi)
    have e : eligible a b ψ N (D + 1 / |a j|) r z :=
      ⟨(Nat.le_succ _).trans lo,zb,p,fun l => (ok l).trans_le (by linarith)⟩
    obtain ⟨c,le,eq⟩ := rep r z e
    refine ⟨z,c,eq,prod.trans_le ?_⟩
    rw [cost, if_pos (thr.trans (hm le))]
    apply mul_le_mul_of_nonneg_left _ lp.le
    exact div_le_div_of_nonneg_left sp.le (Nat.cast_pos.mpr (q c).pos)
      (Nat.cast_le.mpr le)

private theorem boundedZero {d : ℕ} {a b : Fin d → ℝ} {ψ : ℕ+ → ℝ}
    (hp : ∀ q, 0 < ψ q) (hm : Antitone ψ)
    (hd : ¬ Summable (fun q => (ψ q)^d))
    (N : ℕ) {j : Fin d} (ha : 0 < |a j|) (hmax : ∀ i, |a i| ≤ |a j|)
    {K : Set ℝ} (kc : IsCompact K) {D : ℝ} (kb : ∀ x ∈ K, |x| ≤ D)
    (bad : ∀ x ∈ K, ¬ hit a b ψ N x) : volume K = 0 := by
  by_contra hn
  have pos : 0 < volume.real K := ENNReal.toReal_pos hn kc.measure_lt_top.ne
  obtain ⟨C,q,y,good,inj,rep⟩ := selectCuts K (eligible a b ψ N (D + 1 / |a j|))
  have packed := packCuts hp hm ha hmax bad good inj
  obtain ⟨each,total⟩ := sumCosts q ψ hp packed
  have all := (scale_summable.mul_left (volume.real K * ((N+1:ℕ):ℝ))).add
    (total.mul_left (4 * (((N+1:ℕ):ℝ) / |a j|)))
  apply hd
  refine dyadicBound hp hm pos all ?_ ?_
  · intro i
    have sp := scale_pos i
    have vp : 0 ≤ ∑' c, cost (ψ (q c)) (q c) i := tsum_nonneg fun c => cost_nonneg _ _ _
    positivity
  · exact fun i => oneScale hm N ha kc kb q y rep i (each i)

private theorem onLine {d : ℕ} (a b : Fin d → ℝ) (ha : a ≠ 0)
    (ψ : ℕ+ → ℝ) (hp : ∀ q, 0 < ψ q) (hm : Antitone ψ)
    (hd : ¬ Summable (fun q => (ψ q)^d)) (N : ℕ) :
    ∀ᵐ t : ℝ, hit a b ψ N t := by
  have nz : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨l,hl⟩ := nz
  obtain ⟨j,_,best⟩ := exists_max_image univ (fun i => |a i|) ⟨l,mem_univ l⟩
  have hmax : ∀ i, |a i| ≤ |a j| := fun i => best i (mem_univ _)
  have hj : 0 < |a j| := (abs_pos.mpr hl).trans_le (hmax l)
  have op : IsOpen {x : ℝ | hit a b ψ N x} := by
    simp only [hit,closeAt,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
    refine isOpen_iUnion fun q => IsOpen.inter ?_ (isOpen_iUnion fun p => ?_)
    · by_cases h : N ≤ (q : ℕ) <;> simp [h]
    · exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have bounded : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ Set.Icc (-(n:ℝ)) n → hit a b ψ N t := by
    intro n
    let K := Set.Icc (-(n:ℝ)) (n:ℝ) ∩ {x : ℝ | hit a b ψ N x}ᶜ
    have kc : IsCompact K := isCompact_Icc.inter_right op.isClosed_compl
    have kb : ∀ x ∈ K, |x| ≤ (n:ℝ) := fun _ hx => abs_le.mpr hx.1
    have z : volume K = 0 := boundedZero hp hm hd N hj hmax kc kb fun _ hx => hx.2
    rw [ae_iff]
    refine measure_mono_null ?_ z
    intro t ht
    exact Classical.not_imp.mp ht
  filter_upwards [ae_all_iff.mpr bounded] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  exact ht n (abs_le.mp hn.le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2002.06221.R2.H3.lean (via LTS Wiki)
-- Slice along one nonzero direction, using the line result directly.
private def hits {d : ℕ} (ψ : ℕ+ → ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ q : ℕ+, N ≤ (q : ℕ) ∧ ∃ p : Fin d → ℤ, ∀ i, |((q : ℕ) : ℝ) * x i - (p i : ℝ)| < ψ q

private theorem hitsOpen {d : ℕ} (ψ : ℕ+ → ℝ) (N : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | hits ψ N x} := by
  simp only [hits,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine isOpen_iUnion fun q => IsOpen.inter ?_ (isOpen_iUnion fun p => ?_)
  · by_cases h : N ≤ (q : ℕ) <;> simp [h]
  · exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

private theorem sliceHits {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (pos : 0 < Module.finrank ℝ L.direction) (ψ : ℕ+ → ℝ)
    (line : ∀ a b : Fin d → ℝ, a ≠ 0 → ∀ N : ℕ, ∀ᵐ t : ℝ, hit a b ψ N t)
    (y : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    ∀ᵐ z : L.direction ∂Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ),
      hits ψ N ((z : EuclideanSpace ℝ (Fin d)) + y) := by
  let μ : Measure L.direction := Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
  let : Nontrivial L.direction := Module.finrank_pos_iff.mp pos
  obtain ⟨v,hv⟩ := exists_ne (0 : L.direction)
  let a := fun i => (v : EuclideanSpace ℝ (Fin d)) i
  have ha : a ≠ 0 := by
    intro eq
    exact hv (Subtype.ext (PiLp.ext fun i => congrFun eq i))
  let p := fun (z : L.direction) (t : ℝ) => hits ψ N ((↑(z + t • v) : EuclideanSpace ℝ (Fin d)) + y)
  have lines : ∀ᵐ z ∂μ, ∀ᵐ t : ℝ, p z t := by
    apply ae_of_all
    intro z
    have along := line a (fun i => (z : EuclideanSpace ℝ (Fin d)) i + y i) ha N
    filter_upwards [along] with t ht
    obtain ⟨q,hq,w,hw⟩ := ht
    refine ⟨q,hq,w,fun i => ?_⟩
    simpa only [a,Submodule.coe_add,Submodule.coe_smul_of_tower,PiLp.add_apply,
      PiLp.smul_apply,smul_eq_mul,mul_comm t,add_comm,add_left_comm,add_assoc] using hw i
  have meas : MeasurableSet {zt : L.direction × ℝ | p zt.1 zt.2} :=
    (hitsOpen ψ N).measurableSet.preimage
      (show Measurable (fun zt : L.direction × ℝ =>
        (↑(zt.1 + zt.2 • v) : EuclideanSpace ℝ (Fin d)) + y) by fun_prop)
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (p := p) meas).mp lines).exists
  rw [ae_iff] at ht ⊢
  exact (measure_preimage_add_right μ (t • v)
    {z : L.direction | ¬ hits ψ N ((z : EuclideanSpace ℝ (Fin d)) + y)}).symm.trans ht

private theorem slice {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (pos : 0 < Module.finrank ℝ L.direction) (ψ : ℕ+ → ℝ)
    (line : ∀ a b : Fin d → ℝ, a ≠ 0 → ∀ N : ℕ, ∀ᵐ t : ℝ, hit a b ψ N t) :
    MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ OMA.S_arxiv_2002_06221.Approximable ψ x} = 0 := by
  by_cases empty : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨y,hy⟩ := empty
    let f := fun z : L.direction => (z : EuclideanSpace ℝ (Fin d)) + y
    have iso : Isometry f := by
      intro z w
      exact edist_add_right _ _ _
    have all : ∀ᵐ z : L.direction ∂Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ),
        ∀ N, hits ψ N (f z) := ae_all_iff.mpr (sliceHits L pos ψ line y)
    rw [ae_iff] at all
    rw [← iso.hausdorffMeasure_image (.inl (by positivity))] at all
    refine measure_mono_null ?_ all
    intro x hx
    let z : L.direction := ⟨x - y,AffineSubspace.vsub_mem_direction hx.1 hy⟩
    have hz : f z = x := sub_add_cancel x y
    refine ⟨z,?_,hz⟩
    change ¬ ∀ N, hits ψ N (f z)
    intro good
    have fin := Set.not_infinite.mp hx.2
    obtain ⟨q,hq⟩ := fin.bddAbove
    obtain ⟨r,hr,p,hp⟩ := good ((q : ℕ)+1)
    rw [hz] at hp
    have le : (r : ℕ) ≤ (q : ℕ) := hq (show r ∈ _ from ⟨p,hp⟩)
    omega
  · apply measure_mono_null _ (measure_empty (μ := Measure.hausdorffMeasure
      (Module.finrank ℝ L.direction : ℝ)))
    intro x hx
    exact (empty ⟨x,hx.1⟩).elim

end
end OMA.Alvey

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06221.main := by
  intro d L hdim ψ hp hm hd
  apply OMA.Alvey.slice L hdim ψ
  exact fun a b ha => OMA.Alvey.onLine a b ha ψ hp hm hd
