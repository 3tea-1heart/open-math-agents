import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1

-- Reduction Erdos23.erdos_23.R2.H1.R1.H2.R1 of step Erdos23.erdos_23.R2.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1_H2_R1

-- Credit: @aptimass

open SimpleGraph Finset Filter
open scoped Classical Topology

/-!
# A weighted optimality reduction for Erdős 23 in the dense band

Use ordered pairs, so each uncut edge is counted twice. Index constraints
by optional cuts. Besides the monochromatic costs we include one third
of the total edge weight (the index none). This keeps the lower density
constraint throughout optimization on the simplex.

At an optimum there is a probability distribution on tight constraints
whose expected local costs are constant on the support. Among optima
choose one maximizing the sum of squared masses. Tight cost vectors must
then distinguish every nonzero zero-sum perturbation within each independent
set in the support. Their restrictions to such a set, together with the
constant vector, span all functions on the set.

Flipping one vertex gives the extra condition that each positive-mass
vertex has weighted degree strictly above 4/25 of the total mass in a
counterexample. H1 asks for the weighted bound under these conditions. H2 is a
finite-dimensional theorem of alternatives independent of graphs.
-/

/-- Rule out a dense stationary weighted obstruction with full rank on
each independent set. The local costs are the rows b at weight w. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (q : ℝ),
    let A (t : Option (V → Bool)) (i j : V) : ℝ :=
      if G.Adj i j then match t with
        | none => 1/3
        | some c => if c i = c j then 1 else 0
      else 0
    let b t i := ∑ j, w j * A t i j
    let f t := ∑ i, w i * b t i
    G.CliqueFree 3 → (∀ i, 0 ≤ w i) → (∀ t, q ≤ f t) →
    (∀ i, w i ≠ 0 → 2*q ≤ (∑ i, w i) * (∑ j, if G.Adj i j then w j else 0)) →
    (∃ p : Option (V → Bool) → ℝ,
      (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1 ∧ (∀ t, p t ≠ 0 → f t = q) ∧
      ∀ i, w i ≠ 0 → (∑ i, w i) * (∑ t, p t * b t i) = q) →
    (∀ z : V → ℝ, ∑ i, z i = 0 → (∀ i, w i = 0 → z i = 0) →
      (∀ i j, G.Adj i j → z i = 0 ∨ z j = 0) →
      (∀ t, f t = q → ∑ i, z i * b t i = 0) → ∀ i, z i = 0) →
    25*q ≤ 2*(∑ i, w i)^2

/-- If no supported, mass-preserving direction strictly increases every
active coordinate then a convex combination of the active rows is
constant on the support. -/
def H2 : Prop :=
  ∀ (V T : Type) [Fintype V] [Fintype T] (w : V → ℝ) (b : T → V → ℝ)
    (s : Finset T),
    (∀ z : V → ℝ, ∑ i, z i = 0 → (∀ i, w i = 0 → z i = 0) →
      ∃ t ∈ s, (∑ i, z i * b t i) ≤ 0) →
    ∃ (p : T → ℝ) (r : ℝ), (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1 ∧
      (∀ t, p t ≠ 0 → t ∈ s) ∧ ∀ i, w i ≠ 0 → ∑ t, p t * b t i = r

variable {V T : Type} [Fintype V] [Fintype T]

/-- Choose a maximin point and break ties by the squared Euclidean norm. -/
lemma choose_opt [Nonempty T] (F : T → (V → ℝ) → ℝ) (hc : ∀ t, Continuous (F t))
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) (m : ℝ) (hm : ∀ t, m < F t a) :
    ∃ (w : V → ℝ) (q : ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = ∑ i, a i ∧
      m < q ∧ (∀ t, q ≤ F t w) ∧
      (∀ u : V → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = ∑ i, w i → ¬ ∀ t, q < F t u) ∧
      ∀ u : V → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = ∑ i, w i → (∀ t, q ≤ F t u) →
        ∑ i, u i ^ 2 ≤ ∑ i, w i ^ 2 := by
  let K := {w : V → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = ∑ i, a i}
  have compact : IsCompact K := by
    apply (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => ∑ i, a i)).of_isClosed_subset
    · exact (isClosed_Ici (a := (0 : V → ℝ))).inter (isClosed_eq (by fun_prop) continuous_const)
    · intro w hw
      exact ⟨hw.1, fun i => (single_le_sum (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2⟩
  let L := fun u => univ.inf' univ_nonempty (fun t => F t u)
  have cont : Continuous L := Continuous.finset_inf'_apply univ_nonempty fun t _ => hc t
  obtain ⟨x,hx,max⟩ := compact.exists_isMaxOn ⟨a,ha,rfl⟩ cont.continuousOn
  have ck := compact.inter_right (isClosed_le continuous_const cont : IsClosed {u | L x ≤ L u})
  obtain ⟨w,hw,sec⟩ := ck.exists_isMaxOn ⟨x,hx,le_refl (L x)⟩
    (f := fun u => ∑ i, u i ^ 2) (by fun_prop)
  refine ⟨w, L x, hw.1.1, hw.1.2, lt_of_lt_of_le ?_ (max (show a ∈ K from ⟨ha,rfl⟩)),
    fun t => hw.2.trans (inf'_le _ (mem_univ t)), ?_, ?_⟩
  · simpa [L] using hm
  · intro u hu hsum hlt
    have hmu : L u ≤ L x := max (show u ∈ K from ⟨hu,hsum.trans hw.1.2⟩)
    exact (not_lt_of_ge hmu) (by simpa [L] using hlt)
  · intro u hu hsum hq
    have huq : L x ≤ L u := by simpa [L] using hq
    exact sec (show u ∈ K ∩ {v | L x ≤ L v} from ⟨⟨hu,hsum.trans hw.1.2⟩, huq⟩)

lemma possible_shift (w z : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w i = 0 → z i = 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, 0 ≤ w i + ε * z i := by
  apply eventually_all.mpr
  intro i
  rcases (hw i).eq_or_lt with h | h
  · exact Eventually.of_forall fun ε => by simp [hs i h.symm,h.symm]
  have hc : Continuous (fun ε : ℝ => w i + ε * z i) := by fun_prop
  exact (hc.continuousAt.eventually (eventually_gt_nhds (by simpa using h))).mono
    fun _ ht => ht.le

lemma expand (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i) (w z : V → ℝ) (ε : ℝ) :
    let B (x y : V → ℝ) := ∑ i, x i * ∑ j, y j * A i j
    let u := fun i => w i + ε * z i
    B u u = B w w + ε * (2 * B z w + ε * B z z) := by
  intro B u
  have eq : B z w = B w z := by
    dsimp [B]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hs i j]
    ring
  have two : 2 * B z w = B z w + B w z := by rw [eq]; ring
  rw [two]
  dsimp [B,u]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma sum_shift (w z : V → ℝ) (hz : ∑ i, z i = 0) (ε : ℝ) :
    (∑ i, (w i + ε * z i)) = ∑ i, w i := by
  rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

lemma first_order (A : T → V → V → ℝ) (hs : ∀ t i j, A t i j = A t j i)
    (w : V → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i) :
    let B (t : T) (x y : V → ℝ) := ∑ i, x i * ∑ j, y j * A t i j
    (∀ t, q ≤ B t w w) →
    (∀ u : V → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = ∑ i, w i → ¬ ∀ t, q < B t u u) →
    ∀ z : V → ℝ, ∑ i, z i = 0 → (∀ i, w i = 0 → z i = 0) →
      ∃ t, B t w w = q ∧ B t z w ≤ 0 := by
  intro B hb hm z hz hz0
  by_contra! bad
  have inc : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t, 0 < ε →
      q < B t w w + ε * (2 * B t z w + ε * B t z z) := by
    apply eventually_all.mpr
    intro t
    rcases (hb t).eq_or_lt with h | h
    · have hc : Continuous (fun ε : ℝ => 2 * B t z w + ε * B t z z) := by fun_prop
      have h0 : 0 < 2 * B t z w + 0 * B t z z := by linarith [bad t h.symm]
      filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h0)] with ε he hε
      exact h.trans_lt (lt_add_of_pos_right _ (mul_pos hε he))
    · have hc : Continuous (fun ε : ℝ => B t w w + ε * (2 * B t z w + ε * B t z z)) := by fun_prop
      have h0 : q < B t w w + 0 * (2 * B t z w + 0 * B t z z) := by simpa using h
      filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h0)] with ε he _
      exact he
  obtain ⟨ε,hpos,hg,hinc⟩ := (eventually_mem_nhdsWithin.and
    ((possible_shift w z hw hz0).and inc |>.filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).exists
  apply hm (fun i => w i + ε * z i) hg (sum_shift w z hz ε)
  intro t
  exact (hinc t hpos).trans_eq (expand (A t) (hs t) w z ε).symm

lemma no_flat (A : T → V → V → ℝ) (hs : ∀ t i j, A t i j = A t j i)
    (w : V → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i) :
    let B (t : T) (x y : V → ℝ) := ∑ i, x i * ∑ j, y j * A t i j
    (∀ t, q ≤ B t w w) →
    (∀ u : V → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = ∑ i, w i → (∀ t, q ≤ B t u u) →
      ∑ i, u i ^ 2 ≤ ∑ i, w i ^ 2) →
    ∀ z : V → ℝ, ∑ i, z i = 0 → (∀ i, w i = 0 → z i = 0) →
      (∀ t, B t z z = 0) → (∀ t, B t w w = q → B t z w = 0) → ∀ i, z i = 0 := by
  intro B hb hm z hz hz0 hzz hzw i
  have le : ∀ᶠ ε : ℝ in 𝓝 0, ∑ i, (w i + ε * z i)^2 ≤ ∑ i, w i ^ 2 := by
    have good : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t, q ≤ B t w w + ε * (2 * B t z w + ε * B t z z) := by
      apply eventually_all.mpr
      intro t
      rcases (hb t).eq_or_lt with h | h
      · exact Eventually.of_forall fun ε => by simp [hzz t, hzw t h.symm, h]
      · have hc : Continuous (fun ε : ℝ => B t w w + ε * (2 * B t z w + ε * B t z z)) := by fun_prop
        have h0 : q < B t w w + 0 * (2 * B t z w + 0 * B t z z) := by simpa using h
        filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h0)] with ε he
        exact he.le
    filter_upwards [possible_shift w z hw hz0, good] with ε hg he
    exact hm (fun i => w i + ε * z i) hg (sum_shift w z hz ε)
      fun t => (he t).trans_eq (expand (A t) (hs t) w z ε).symm
  have neg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  obtain ⟨ε,hpos,hp,hn⟩ := (eventually_mem_nhdsWithin.and
    ((le.and (neg.eventually le)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).exists
  change 0 < ε at hpos
  change ∑ i, (w i + -ε * z i)^2 ≤ ∑ i, w i ^ 2 at hn
  have eq : (∑ i, (w i + ε*z i)^2) + (∑ i, (w i + -ε*z i)^2) =
      2*(∑ i, w i ^ 2) + 2*ε^2*(∑ i, z i ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  by_contra ne
  have hpos' := (sq_pos_of_ne_zero ne).trans_le
    (single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
  linarith [mul_pos (show 0 < 2*ε^2 by positivity) hpos']

lemma average_rows (w : V → ℝ) (b : T → V → ℝ) (p : T → ℝ) (q r : ℝ)
    (hp : ∑ t, p t = 1) (hs : ∀ t, p t ≠ 0 → ∑ i, w i * b t i = q)
    (hc : ∀ i, w i ≠ 0 → ∑ t, p t * b t i = r) :
    ∀ i, w i ≠ 0 → (∑ i, w i) * (∑ t, p t * b t i) = q := by
  intro i hi
  rw [hc i hi, sum_mul]
  calc
    _ = ∑ j, w j * (∑ t, p t * b t j) := by
      apply sum_congr rfl
      intro j _
      by_cases h : w j = 0
      · simp [h]
      rw [hc j h]
    _ = ∑ t, p t * (∑ j, w j * b t j) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = ∑ t, p t * q := by
      apply sum_congr rfl
      intro t _
      by_cases h : p t = 0
      · simp [h]
      rw [hs t h]
    _ = q := by rw [← sum_mul, hp, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/Erdos23.erdos_23.R3.lean#L121-L127 (via LTS Wiki)
lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/Erdos23.erdos_23.R3.lean#L129-L176 (via LTS Wiki)
lemma loss_eq {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    let S := univ.filter (fun u => c u = true)
    (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0) =
      2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
  intro S
  let M : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have eq : M.edgeFinset = G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_filter,mem_edgeFinset,mem_edgeSet,OMA.R_Erdos23_erdos_23_R2.same_mk]
      change (G.Adj x y ∧ c x = c y) ↔ G.Adj x y ∧ (x ∈ S ↔ y ∈ S)
      cases hx : c x <;> cases hy : c y <;> simp [S,hx,hy]
  rw [←eq, ← edge_sum M]

/-- Flipping a single vertex cannot improve a tight cut. This bounds the
cost incident with that vertex by half its weighted degree. -/
lemma flip_bound (G : SimpleGraph V) (w : V → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i) :
    let A (t : Option (V → Bool)) (i j : V) : ℝ :=
      if G.Adj i j then match t with
        | none => 1/3
        | some c => if c i = c j then 1 else 0
      else 0
    let b t i := ∑ j, w j * A t i j
    let f t := ∑ i, w i * b t i
    (∀ t, q ≤ f t) → ∀ i, w i ≠ 0 → ∀ t, f t = q →
      2*b t i ≤ ∑ j, if G.Adj i j then w j else 0 := by
  intro A b f hb i hi t ht
  cases t with
  | none =>
    rw [show b none i = ∑ j, w j * A none i j from rfl, mul_sum]
    apply sum_le_sum
    intro j _
    by_cases h : G.Adj i j
    · simp only [A,h,if_true]
      linarith [hw j]
    · simp [A,h]
  | some c =>
    let d := fun x => if x = i then !(c x) else c x
    let g j := (if G.Adj i j then w j else 0) - 2*(w j * A (some c) i j)
    have term (j k : V) :
        w j * (w k * A (some d) j k) - w j * (w k * A (some c) j k) =
        (if j=i then w i*g k else 0) + (if k=i then w i*g j else 0) := by
      by_cases hj : j=i
      · subst j
        by_cases hk : k=i
        · subst k
          simp [A,g]
        by_cases e : G.Adj i k
        · cases h₁ : c i <;> cases h₂ : c k <;> simp [A,d,g,hk,h₁,h₂,e] <;> ring
        · simp [A,g,hk,e]
      by_cases hk : k=i
      · subst k
        by_cases e : G.Adj i j
        · cases h₁ : c i <;> cases h₂ : c j <;> simp [A,d,g,hj,h₁,h₂,e,e.symm] <;> ring
        · have e' : ¬ G.Adj j i := fun h => e h.symm
          simp [A,g,hj,e,e']
      simp [A,d,hj,hk]
    have delta : f (some d) - f (some c) = 2*w i * ∑ j, g j := by
      dsimp only [f,b]
      simp only [mul_sum, ← sum_sub_distrib, term, sum_add_distrib]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, if_true, ← mul_sum]
      ring
    have hpos : 0 < 2*w i := mul_pos (by norm_num) (lt_of_le_of_ne (hw i) (Ne.symm hi))
    have h0 : 0 ≤ ∑ j, g j :=
      nonneg_of_mul_nonneg_right (delta ▸ sub_nonneg.mpr (ht.trans_le (hb (some d)))) hpos
    dsimp [g] at h0
    rw [sum_sub_distrib, ← mul_sum] at h0
    exact sub_nonneg.mp h0

lemma local_degree (w : V → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (h1 : ∑ t, p t = 1)
    (b : T → ℝ) (d : ℝ) (havg : (∑ i, w i) * (∑ t, p t * b t) = q)
    (hcost : ∀ t, p t ≠ 0 → 2*b t ≤ d) : 2*q ≤ (∑ i, w i) * d := by
  rw [← havg, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => hw i)
  rw [mul_sum]
  calc
    _ ≤ ∑ t, p t*d := by
      apply sum_le_sum
      intro t _
      by_cases h : p t = 0
      · simp [h]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hcost t h) (hp t)
    _ = d := by rw [← sum_mul,h1,one_mul]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2_H1_R1.H2 := by
  intro hgraph hdual n V _ hcard G ht _ hdense _ _ _
  by_contra! bad
  let A (t : Option (V → Bool)) (i j : V) : ℝ :=
    if G.Adj i j then match t with
      | none => 1/3
      | some c => if c i = c j then 1 else 0
    else 0
  let F (t : Option (V → Bool)) (x : V → ℝ) := ∑ i, x i * ∑ j, x j * A t i j
  have hc (t) : Continuous (F t) := by unfold F; fun_prop
  have hs (t) (i j : V) : A t i j = A t j i := by
    cases t <;> simp [A, adj_comm (u := i) (v := j), eq_comm]
  have init (t) : 2*(n : ℝ)^2 < F t (fun _ => 1) := by
    cases t with
    | none =>
      have count : (∑ i, ∑ j, if G.Adj i j then (1 : ℝ) else 0) =
          2 * G.edgeFinset.card := by exact_mod_cast edge_sum G
      have heq : F none (fun _ => 1) = 2 * G.edgeFinset.card / 3 := by
        rw [← count]
        simp only [F,A,one_mul,sum_div,ite_div,zero_div]
      have low : 3*(n:ℝ)^2 + 3 ≤ G.edgeFinset.card := by exact_mod_cast hdense
      linarith
    | some c =>
      have count := loss_eq G c
      have hh : 2*n^2 < ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 := by
        rw [count]
        exact Nat.mul_lt_mul_of_pos_left (bad _) (by decide)
      simp only [F, A, one_mul, ← ite_and]
      exact_mod_cast hh
  obtain ⟨w,q,hw,mass,gap,hb,hm,htie⟩ :=
    choose_opt F hc (fun _ => 1) (fun _ => zero_le_one) _ init
  let b (t : Option (V → Bool)) (i : V) := ∑ j, w j * A t i j
  let s := univ.filter (fun t => F t w = q)
  have no_dir (z : V → ℝ) (hz : ∑ i, z i = 0) (h0 : ∀ i, w i = 0 → z i = 0) :
      ∃ t ∈ s, (∑ i, z i * b t i) ≤ 0 := by
    obtain ⟨t,he,hl⟩ := first_order A hs w q hw hb hm z hz h0
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,he⟩,hl⟩
  obtain ⟨p,r,hp,hp1,hact,hbal⟩ := hdual V _ w b s no_dir
  have active (t) (h : p t ≠ 0) : F t w = q := (mem_filter.mp (hact t h)).2
  have avg := average_rows w b p q r hp1 active hbal
  have rank (z : V → ℝ) (hz : ∑ i, z i = 0) (h0 : ∀ i, w i = 0 → z i = 0)
      (hind : ∀ i j, G.Adj i j → z i = 0 ∨ z j = 0)
      (hzw : ∀ t, F t w = q → ∑ i, z i * b t i = 0) : ∀ i, z i = 0 := by
    refine no_flat A hs w q hw hb htie z hz h0 ?_ hzw
    intro t
    apply sum_eq_zero
    intro i _
    rw [mul_sum]
    apply sum_eq_zero
    intro j _
    by_cases e : G.Adj i j
    · rcases hind i j e with h | h <;> simp [h]
    · simp [A,e]
  have deg (i) (hi : w i ≠ 0) : 2*q ≤ (∑ i, w i) * (∑ j, if G.Adj i j then w j else 0) :=
    local_degree w q hw p hp hp1 (fun t => b t i) _ (avg i hi)
      (fun t h => flip_bound G w q hw hb i hi t (active t h))
  have upper := hgraph V G w q ht hw hb deg ⟨p,hp,hp1,active,avg⟩ rank
  simp [hcard] at mass
  rw [mass] at upper
  linarith

end OMA.R_Erdos23_erdos_23_R2_H1_R1_H2_R1
