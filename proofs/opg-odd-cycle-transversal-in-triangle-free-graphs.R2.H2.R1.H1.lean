import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H1

open Finset SimpleGraph Filter Topology
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

-- Each edge contributes in both directions.
private def entry (G : SimpleGraph V) (c : V → Bool) (i j : V) : ℝ :=
  if G.Adj i j ∧ c i = c j then 1 else 0

private def row (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, entry G c i j * w j

private def cost (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) : ℝ :=
  ∑ i, w i * row G c w i

private def best (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun c => cost G c w)

private lemma best_le (G : SimpleGraph V) (w : V → ℝ) (c : V → Bool) :
    best G w ≤ cost G c w :=
  inf'_le _ (mem_univ c)

private lemma attained (G : SimpleGraph V) (w : V → ℝ) :
    ∃ c, cost G c w = best G w := by
  obtain ⟨c, _, hc⟩ := exists_mem_eq_inf' univ_nonempty
    (fun c => cost G c w)
  exact ⟨c, hc.symm⟩

private def balanced (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (fun _ : V => best G w) ∈ convexHull ℝ
    ((fun c => row G c w) '' {c | cost G c w = best G w})

private def rigid (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∀ d : V → ℝ, d ≠ 0 → ∑ i, d i = 0 → 0 ≤ ∑ i, w i * d i →
    ∃ c, cost G c w = best G w ∧
      ((∑ i, d i * row G c w i) < 0 ∨
       (∑ i, d i * row G c w i) = 0 ∧ cost G c d < 0)

-- The first condition gives the weighted Hall inequality. Take f equal to
-- one on an independent set, minus one on its neighbors and zero elsewhere.
-- The other conditions bound density and the second moment of the degrees.
private def narrow (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ f : V → ℝ, (∀ i j, G.Adj i j → f i + f j ≤ 0) → ∑ i, w i * f i ≤ 0) ∧
  cost G (fun _ => false) w < 2 / 5 ∧
  2 * (∑ i, w i * (row G (fun _ => false) w i) ^ 2) + 2 / 25 <
    cost G (fun _ => false) w

private def energy (w : V → ℝ) : ℝ := ∑ i, w i ^ 2

private def topWeight (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  w ∈ stdSimplex ℝ V ∧ ∀ x ∈ stdSimplex ℝ V,
    best G x ≤ best G w ∧ (best G w ≤ best G x → energy x ≤ energy w)

private lemma continuousCost (G : SimpleGraph V) (c : V → Bool) :
    Continuous (cost G c) := by
  unfold cost row
  fun_prop

private lemma winner (G : SimpleGraph V) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) :
    ∃ x, topWeight G x := by
  have hc : Continuous (best G) := by
    unfold best
    exact Continuous.finset_inf'_apply (f := cost G) univ_nonempty (fun i _ => continuousCost G i)
  have hk := isCompact_stdSimplex ℝ V
  obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn ⟨w,hw⟩ hc.continuousOn
  have he : Continuous (energy (V := V)) := by unfold energy; fun_prop
  obtain ⟨b,⟨hb,hb'⟩,hn⟩ := (hk.inter_right (isClosed_le
    (continuous_const (y := best G a)) hc)).exists_isMaxOn ⟨a,ha,show best G a ≤ best G a from le_rfl⟩ he.continuousOn
  change best G a ≤ best G b at hb'
  refine ⟨b,hb,?_⟩
  intro x hx
  have hxa : best G x ≤ best G a := hm hx
  refine ⟨hxa.trans hb', fun h => ?_⟩
  exact hn (show x ∈ stdSimplex ℝ V ∩ {z | best G a ≤ best G z} from ⟨hx,hb'.trans h⟩)

private def shift (w d : V → ℝ) (t : ℝ) : V → ℝ := fun i => w i + t * d i

private lemma expandCost (G : SimpleGraph V) (c : V → Bool) (w d : V → ℝ) (t : ℝ) :
    cost G c (shift w d t) =
      cost G c w + t * (2 * (∑ i, d i * row G c w i) + t * cost G c d) := by
  have swap : (∑ i, w i * row G c d i) = ∑ i, d i * row G c w i := by
    unfold row
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have he : entry G c j i = entry G c i j := by
      simp only [entry, G.adj_comm j i, eq_comm (a := c j) (b := c i)]
    rw [he]
    ring
  have hs (i : V) : row G c (shift w d t) i = row G c w i + t * row G c d i := by
    unfold row shift
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  calc
    _ = cost G c w + t * ((∑ i, w i * row G c d i) +
          (∑ i, d i * row G c w i) + t * cost G c d) := by
      unfold cost
      simp_rw [hs, mul_sum, ← sum_add_distrib]
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold shift; ring
    _ = _ := by rw [swap]; ring

private lemma gain (w d : V → ℝ) (hd : d ≠ 0) (hwd : 0 ≤ ∑ i, w i * d i)
    (t : ℝ) (ht : 0 < t) : energy w < energy (shift w d t) := by
  have hp : 0 < energy d := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
    exact sum_pos' (fun j _ => sq_nonneg (d j)) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
  have he : energy (shift w d t) =
      energy w + 2 * t * (∑ i, w i * d i) + t ^ 2 * energy d := by
    unfold energy shift
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (lt_add_of_pos_right _ (by positivity))

-- A direction which raises every active cost, or preserves them while
-- raising the secondary objective, contradicts maximality for small t.
private lemma noGain {G : SimpleGraph V} {w : V → ℝ} (hm : topWeight G w)
    (hp : ∀ i, 0 < w i) (d : V → ℝ) (hd : ∑ i, d i = 0) (Q : Prop)
    (hq : ¬ Q → d ≠ 0 ∧ 0 ≤ ∑ i, w i * d i)
    (hc : ∀ c, cost G c w = best G w →
      0 < (∑ i, d i * row G c w i) ∨ (¬ Q ∧ 0 ≤ (∑ i, d i * row G c w i) ∧ 0 ≤ cost G c d)) : False := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), shift w d t ∈ stdSimplex ℝ V := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < w i + t * d i := by
      apply eventually_all.mpr
      intro i
      have hcont : Continuous (fun t : ℝ => w i + t * d i) := by fun_prop
      exact (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.eventually_const_lt
        (by simpa using hp i)
    filter_upwards [h] with t ht
    refine ⟨fun i => (ht i).le, ?_⟩
    simp [shift, sum_add_distrib, ← mul_sum, hd, hm.1.2]
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c, best G w < cost G c (shift w d t) ∨
      (¬ Q ∧ best G w ≤ cost G c (shift w d t)) := by
    apply eventually_all.mpr
    intro c
    rcases (best_le G w c).eq_or_lt with h|h
    · simp only [expandCost, ← h]
      rcases hc c h.symm with hl|⟨hn,hk⟩
      · have hcont : Continuous (fun t : ℝ =>
            2 * (∑ i, d i * row G c w i) + t * cost G c d) := by fun_prop
        have he' := (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.eventually_const_lt
          (u := 0) (by simp; linarith)
        filter_upwards [he', self_mem_nhdsWithin] with t hpos ht
        exact Or.inl (lt_add_of_pos_right _ (mul_pos ht hpos))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        exact Or.inr ⟨hn, le_add_of_nonneg_right (mul_nonneg ht'.le
          (add_nonneg (mul_nonneg (by norm_num) hk.1) (mul_nonneg ht'.le hk.2)))⟩
    · have hcont : Continuous (fun t => cost G c (shift w d t)) :=
        (continuousCost G c).comp (show Continuous (shift w d) by unfold shift; fun_prop)
      have h0 : shift w d 0 = w := by ext; simp [shift]
      have he' := (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.eventually_const_lt
        (u := best G w) (by simpa [h0] using h)
      exact he'.mono fun t ht => Or.inl ht
  have htp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hts,hte⟩ := (htp.and (hs.and he)).exists
  obtain ⟨c,heq⟩ := attained G (shift w d t)
  have hx := hm.2 _ hts
  rcases hte c with h|⟨hn,h⟩
  · exact (heq.le.trans hx.1).not_gt h
  · exact (gain w d (hq hn).1 (hq hn).2 t ht).not_ge (hx.2 (h.trans heq.le))

private lemma isRigid {G : SimpleGraph V} {w : V → ℝ} (hm : topWeight G w)
    (hp : ∀ i, 0 < w i) : rigid G w := by
  intro d hne hd hwd
  by_contra h
  apply noGain hm hp d hd False (fun _ => ⟨hne,hwd⟩)
  intro c hc
  have hk : 0 ≤ ∑ i, d i * row G c w i :=
    le_of_not_gt fun hl => h ⟨c,hc,Or.inl hl⟩
  rcases hk.eq_or_lt with he|hl
  · exact Or.inr ⟨id,hk,le_of_not_gt fun hq => h ⟨c,hc,Or.inr ⟨he.symm,hq⟩⟩⟩
  exact Or.inl hl

private lemma isBalanced {G : SimpleGraph V} {w : V → ℝ} (hm : topWeight G w)
    (hp : ∀ i, 0 < w i) : balanced G w := by
  let A := (fun c => row G c w) '' {c | cost G c w = best G w}
  have hf : A.Finite := (Set.toFinite _).image _
  by_contra h
  obtain ⟨f,u,hu,hu'⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ A)
    (hf.isCompact_convexHull ℝ).isClosed (show (fun _ : V => best G w) ∉ convexHull ℝ A from h)
  let a : V → ℝ := fun i => f (Pi.single i 1)
  have rep (x : V → ℝ) : f x = ∑ i, a i * x i := by
    have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : V → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [hx, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let d := fun i => a i - (∑ j, a j) * w i
  have hd : ∑ i, d i = 0 := by simp [d, sum_sub_distrib, ← mul_sum, hm.1.2]
  apply noGain hm hp d hd True (fun hh => (hh trivial).elim)
  intro c hc
  have hc' : row G c w ∈ A := ⟨c,hc,rfl⟩
  have ht := hu.trans (hu' _ (subset_convexHull ℝ A hc'))
  rw [rep, rep, ← sum_mul] at ht
  left
  simp only [d, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [← cost, hc]
  exact sub_pos.mpr ht

private lemma monotoneBest {G H : SimpleGraph V} (h : G ≤ H)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : best G w ≤ best H w := by
  obtain ⟨c,hc⟩ := attained H w
  rw [← hc]
  refine (best_le G w c).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw.1 j)) (hw.1 i))
  unfold entry
  split_ifs with a b
  · exact le_rfl
  · exact (b ⟨h a.1,a.2⟩).elim
  · norm_num
  · exact le_rfl

private lemma omitZero (w f : V → ℝ) (hf : ∀ i, w i = 0 → f i = 0) :
    (∑ i : {j // w j ≠ 0}, f i) = ∑ i, f i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => w i ≠ 0) f
  have hz : (∑ i : {j // ¬ w j ≠ 0}, f i) = 0 :=
    sum_eq_zero fun i _ => hf i (not_not.mp i.property)
  rw [hz, add_zero] at h
  exact h

private lemma restrictBest (G : SimpleGraph V) (w : V → ℝ) :
    best G w ≤ best (G.induce {i | w i ≠ 0}) (fun i => w i) := by
  let S : Set V := {i | w i ≠ 0}
  obtain ⟨c,hc⟩ := attained (G.induce S) (fun i => w i)
  let b := fun i => if h : i ∈ S then c ⟨i,h⟩ else false
  rw [← hc]
  refine (best_le G w b).trans (le_of_eq ?_)
  unfold cost
  rw [← omitZero w (fun i => w i * row G b w i) (by intro i hi; simp [hi])]
  refine sum_congr rfl fun i _ => congrArg (fun z => w i * z) ?_
  unfold row
  rw [← omitZero w (fun j => entry G b i j * w j) (by intro j hj; simp [hj])]
  refine sum_congr rfl fun j _ => ?_
  have hb (x : S) : b x = c x := by simp [b, x.property]
  simp only [entry, hb, SimpleGraph.induce_adj]

-- The two possible contributions of a vertex, before multiplying by its mass.
private def side (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (i : V) (b : Bool) : ℝ :=
  ∑ j, if G.Adj i j ∧ b = c j then w j else 0

private lemma rowSide (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (i : V) :
    row G c w i = side G c w i (c i) := by
  simp [row, entry, side, ite_mul]

private lemma cheap {G : SimpleGraph V} {w : V → ℝ} (hp : ∀ i, 0 < w i)
    {c : V → Bool} (hc : cost G c w = best G w) (i : V) (b : Bool) :
    row G c w i ≤ side G c w i b := by
  let a := Function.update c i b
  let Δ := fun x y => w x * ((entry G a x y - entry G c x y) * w y)
  have hd (x y : V) : Δ x y =
      (if x = i then Δ i y else 0) + (if y = i then Δ i x else 0) := by
    by_cases hx : x = i
    · subst x
      by_cases hy : y = i
      · subst y
        simp [Δ, entry]
      simp [hy]
    by_cases hy : y = i
    · subst y
      simp only [hx, if_false, if_true, zero_add]
      unfold Δ
      have hs (k : V → Bool) : entry G k x i = entry G k i x := by
        simp only [entry, G.adj_comm x i, eq_comm (a := k x) (b := k i)]
      rw [hs,hs c]
      ring
    simp [Δ, entry, a, hx, hy]
  have ha : row G a w i = side G c w i b := by
    rw [rowSide]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; simp
    simp [a,h]
  have he : cost G a w - cost G c w = 2 * (w i * (side G c w i b - row G c w i)) := by
    calc
      _ = ∑ x, ∑ y, Δ x y := by
        simp only [cost, row, Δ, sub_mul, mul_sub, mul_sum, sum_sub_distrib]
      _ = 2 * ∑ y, Δ i y := by
        rw [show (∑ x, ∑ y, Δ x y) = ∑ x, ∑ y, ((if x = i then Δ i y else 0) + (if y = i then Δ i x else 0)) from sum_congr rfl fun x _ => sum_congr rfl fun y _ => hd x y]
        simp_rw [sum_add_distrib]
        rw [sum_comm (s := univ) (t := univ)]
        simp [two_mul]
      _ = _ := by
        rw [← ha]
        simp only [row, Δ, sub_mul, mul_sub, mul_sum, sum_sub_distrib]
  have hle := hc.le.trans (best_le G w a)
  have hn : 0 ≤ 2 * (w i * (side G c w i b - row G c w i)) := he ▸ sub_nonneg.mpr hle
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hn
    (by norm_num : (0 : ℝ) < 2)) (hp i))

private lemma degreeBound {G : SimpleGraph V} {w : V → ℝ} (hp : ∀ i, 0 < w i)
    (hb : balanced G w) (i : V) : 2 * best G w ≤ row G (fun _ => false) w i := by
  let D := row G (fun _ => false) w i
  have hl : IsLinearMap ℝ (fun x : V → ℝ => x i) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hh : (fun _ : V => best G w) ∈ {x : V → ℝ | x i ≤ D / 2} := by
    refine convexHull_min ?_ (convex_halfSpace_le hl (D / 2)) hb
    rintro _ ⟨c,hc,rfl⟩
    change row G c w i ≤ D / 2
    have hsum : side G c w i false + side G c w i true = D := by
      unfold D side
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      cases c j <;> simp [entry, ite_mul]
    linarith [cheap hp (c := c) hc i true, cheap hp (c := c) hc i false]
  change best G w ≤ row G (fun _ => false) w i / 2 at hh
  linarith

private lemma distinctRows {G : SimpleGraph V} {w : V → ℝ} (hp : ∀ i, 0 < w i)
    (hr : rigid G w) (i j : V) (hij : i ≠ j) (hijw : w j ≤ w i)
    (he : G.neighborSet i = G.neighborSet j) : False := by
  have same (k : V) : G.Adj i k ↔ G.Adj j k := by
    rw [← mem_neighborSet, ← mem_neighborSet, he]
  have hn : ¬ G.Adj i j := by rw [same]; simp
  let d : V → ℝ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hd : d ≠ 0 := by
    intro h
    have hx := congrFun h i
    simp [d,hij] at hx
  have h0 : ∑ k, d k = 0 := by simp [d,sum_sub_distrib]
  have hdot (x : V → ℝ) : (∑ k, d k * x k) = x i - x j := by
    simp [d,sub_mul,ite_mul,sum_sub_distrib]
  have hw : 0 ≤ ∑ k, w k * d k := by
    simp_rw [mul_comm (w _) (d _)]
    rw [hdot]
    exact sub_nonneg.mpr hijw
  obtain ⟨c,hc,hc'⟩ := hr d hd h0 hw
  have hz : cost G c d = 0 := by
    unfold cost
    rw [hdot]
    have hrow (x : V) : row G c d x = entry G c x i - entry G c x j := by
      simp [row,d,mul_sub,mul_ite,sum_sub_distrib]
    have hn' : ¬ G.Adj j i := fun h => hn h.symm
    simp [hrow,entry,hn,hn']
  have hk : row G c w j ≤ row G c w i := by
    have hs : side G c w j (c i) = side G c w i (c i) := by
      simp only [side,same]
    exact (cheap hp hc j (c i)).trans (hs.trans (rowSide G c w i).symm).le
  rw [hdot, hz] at hc'
  exact hc'.elim (fun h => (sub_nonneg.mpr hk).not_gt h) (fun h => lt_irrefl _ h.2)

private lemma noTwins {G : SimpleGraph V} {w : V → ℝ} (hp : ∀ i, 0 < w i)
    (hr : rigid G w) : Function.Injective G.neighborSet := by
  intro i j h
  by_contra hne
  rcases le_total (w j) (w i) with hle|hle
  · exact distinctRows hp hr i j hne hle h
  exact distinctRows hp hr j i (Ne.symm hne) hle h.symm

-- Symmetrize a linear statistic over the two endpoints of each edge.
private lemma endpoints (G : SimpleGraph V) (c : V → Bool) (w f : V → ℝ) :
    2 * (∑ i, w i * f i * row G c w i) =
      ∑ i, ∑ j, w i * (entry G c i j * w j) * (f i + f j) := by
  have he : (∑ i, ∑ j, w i * (entry G c i j * w j) * f j) =
      ∑ i, ∑ j, w i * (entry G c i j * w j) * f i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h : entry G c j i = entry G c i j := by
      simp only [entry,G.adj_comm j i,eq_comm (a := c j) (b := c i)]
    rw [h]
    ring
  simp only [mul_add,sum_add_distrib]
  rw [he, two_mul]
  have hx : (∑ i, w i * f i * row G c w i) =
      ∑ i, ∑ j, w i * (entry G c i j * w j) * f i := by
    unfold row
    simp_rw [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hx]

private lemma hall {G : SimpleGraph V} {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V)
    (hb : balanced G w) (hr : 0 < best G w) (f : V → ℝ)
    (hf : ∀ i j, G.Adj i j → f i + f j ≤ 0) : ∑ i, w i * f i ≤ 0 := by
  let L := fun x : V → ℝ => ∑ i, w i * f i * x i
  have hl : IsLinearMap ℝ L := by
    constructor
    · intro x y
      simp [L,mul_add,sum_add_distrib]
    · intro a x
      simp only [L,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => by ring
  have hx : (fun _ : V => best G w) ∈ {x | L x ≤ 0} := by
    refine convexHull_min ?_ (convex_halfSpace_le hl 0) hb
    rintro _ ⟨c,_,rfl⟩
    change L (row G c w) ≤ 0
    have hk : 2 * L (row G c w) ≤ 0 := by
      unfold L
      rw [endpoints]
      refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
      unfold entry
      split_ifs with h
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (hw.1 i) (mul_nonneg zero_le_one (hw.1 j))) (hf i j h.1)
      · simp
    linarith
  change (∑ i, w i * f i * best G w) ≤ 0 at hx
  rw [← sum_mul] at hx
  exact nonpos_of_mul_nonpos_left hx hr

private lemma neighborhood {G : SimpleGraph V} (hg : G.CliqueFree 3)
    (w : V → ℝ) (v : V) :
    best G w + 2 * (∑ i, w i * entry G (fun _ => false) i v *
      row G (fun _ => false) w i) ≤ cost G (fun _ => false) w := by
  let c := fun i => decide (G.Adj i v)
  let z := fun _ : V => false
  have ht (i j : V) (hi : G.Adj i v) (hj : G.Adj j v) (h : G.Adj i j) : False := by
    apply hg {i,j,v}
    rw [isNClique_iff]
    constructor
    · intro a ha b hb hab
      simp only [mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
        first | exact (hab rfl).elim | exact hi | exact hj | exact h |
          exact hi.symm | exact hj.symm | exact h.symm
    · simp [hi.ne,hj.ne,h.ne]
  refine (add_le_add_left (best_le G w c) _).trans (le_of_eq ?_)
  rw [endpoints G z w (fun i => entry G z i v)]
  unfold cost row
  simp_rw [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j
  · by_cases hi : G.Adj i v
    · have hj : ¬ G.Adj j v := fun a => ht i j hi a h
      simp [entry,c,z,h,hi,hj]
    by_cases hj : G.Adj j v <;> simp [entry,c,z,h,hi,hj]
  simp [entry,h]

private lemma window {G : SimpleGraph V} (hg : G.CliqueFree 3) {w : V → ℝ}
    (hw : w ∈ stdSimplex ℝ V) (hb : balanced G w) (hr : 2 / 25 < best G w) :
    narrow G w := by
  let z := fun _ : V => false
  let D := row G z w
  let p := cost G z w
  let q := ∑ i, w i * D i ^ 2
  have he : (∑ v, w v * (∑ i, w i * entry G z i v * D i)) = q := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = w i * D i * (∑ v, entry G z i v * w v) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = w i * D i ^ 2 := by change w i * D i * D i = _; ring
  have hk : best G w + 2 * q ≤ p := by
    have h := sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_left (neighborhood hg w v) (hw.1 v)
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw.2, one_mul] at h
    rw [← he, mul_sum]
    simp_rw [mul_left_comm (2 : ℝ)]
    exact h
  have hv : 0 ≤ q - 4 / 5 * p + 4 / 25 := by
    have heq : q - 4 / 5 * p + 4 / 25 = ∑ i, w i * (D i - 2 / 5) ^ 2 := by
      calc
        _ = q - 4 / 5 * p + (∑ i, w i) * (4 / 25) := by rw [hw.2,one_mul]
        _ = _ := by
          change (∑ i, w i * D i ^ 2) - 4 / 5 * (∑ i, w i * D i) + _ = _
          rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
    rw [heq]
    exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) (sq_nonneg _)
  refine ⟨hall hw hb (by linarith), ?_, ?_⟩
  · change p < 2 / 5
    linarith
  · change 2 * q + 2 / 25 < p
    linarith

private lemma select (n : ℕ) : ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ w ∈ stdSimplex ℝ V,
    ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U) (p : U → ℝ),
      Maximal (fun K : SimpleGraph U => K.CliqueFree 3) H ∧
      p ∈ stdSimplex ℝ U ∧ (∀ i, 0 < p i) ∧
      balanced H p ∧ rigid H p ∧ Function.Injective H.neighborSet ∧
      (∀ i, 2 * best H p ≤ row H (fun _ => false) p i) ∧
      (2 / 25 < best H p → narrow H p) ∧ best G w ≤ best H p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst hcard G hg w hw
    obtain ⟨H,hle,hmax⟩ := Finite.exists_le_maximal
      (p := fun K : SimpleGraph V => K.CliqueFree 3) hg
    obtain ⟨p,hp⟩ := winner H w hw
    have hb := (monotoneBest hle w hw).trans (hp.2 w hw).1
    by_cases hpos : ∀ i, 0 < p i
    · exact ⟨V,inst,H,p,hmax,hp.1,hpos,isBalanced hp hpos,isRigid hp hpos,
        noTwins hpos (isRigid hp hpos),degreeBound hpos (isBalanced hp hpos),
        window hmax.1 hp.1 (isBalanced hp hpos),hb⟩
    push Not at hpos
    obtain ⟨i,hi⟩ := hpos
    let S : Set V := {j | p j ≠ 0}
    have hlt : Fintype.card S < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (p := fun j => p j ≠ 0) (x := i)
        (fun h => h (hi.antisymm (hp.1.1 i)))
    have hc : (H.induce S).CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.induce S).isContained hmax.1
    have hs : (fun j : S => p j) ∈ stdSimplex ℝ S :=
      ⟨fun j => hp.1.1 j, (omitZero p p (fun _ h => h)).trans hp.1.2⟩
    obtain ⟨U,f,K,q,hk,hq,hq',hb',hr,ht,hd,hwnd,he⟩ := ih _ hlt S rfl _ hc _ hs
    exact ⟨U,f,K,q,hk,hq,hq',hb',hr,ht,hd,hwnd,hb.trans ((restrictBest H p).trans he)⟩

end
end OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1.H1 := by
  intro V inst G hg w hw
  exact OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H1.select _ V rfl G hg w hw
