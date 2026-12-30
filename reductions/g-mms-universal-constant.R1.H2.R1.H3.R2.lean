import OMAReductions.R_g_mms_universal_constant_R1_H2_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

-- Reduction g-mms-universal-constant.R1.H2.R1.H3.R2 of step g-mms-universal-constant.R1.H2.R1.H3
-- Credit: @minimumnz

/-!
Four fifths for five and six agents, and two exchange problems for larger teams.

Here A is the set of agents still waiting, k is its size and S is the
remaining supply. Everyone outside A holds an acceptable bundle. Everyone in
A values each award below c. A new matching may revise any previous award.

Theorems five and six settle the two smallest open sizes in this step.
The theorem after_one works at all sizes n at least four. It keeps n-1
personal labels after a loss of at most four fifths. In the six-agent case
we also protect the prefix of the common order against two different
kinds of large overshoot, by a choice of the first and second dividers.

For arbitrary n there are two independent restrictions on a failed instance.
The priority_assignment algorithm only charges overshoots to agents with
smaller or equal tail bounds. Thus dense_or_solved forces a large group B
of agents who all put high value on original rank n+1. Separately, maximizing
the number served gives stalled_match. Every unserved agent fails to cut k
acceptable bundles and has a large value at surviving rank k+1. No newly
served team can be left unenvied at the threshold by all others still waiting.
When k is small, all first k+1 survivors must come from the original top n.

A narrow choice of c above seven ninths rounds the two size restrictions
up to 7 times the size of B at least 4n+7 and 7k at least 2n+7.
The remaining goals only ask to increase the number served at such a
configuration. The hypotheses allow a separate upper endpoint for each n
and either exchange problem. Both hypotheses follow from the parent target
itself by applying its allocation at that endpoint and serving everyone.
There is no claim here to have proved either exchange problem.

The normalized ordered formulation and preceding reductions are due to
@andreafulcheri. The three-agent greedy lemma and the earlier four-agent
matching argument are credited at the point of reuse.
-/

open Finset
open OMA.S_g_mms_universal_constant

namespace OMA.R_g_mms_universal_constant_R1_H2_R1_H3_R2

/-- Small teams. The first k+1 surviving goods are all among the
original top n and worth more than two fifths each to every member.
Increase the number served, allowing reassignment of earlier awards. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∃ b : ℝ, 7/9 < b ∧
    ∀ c : ℝ, 7/9 < c → c ≤ b → c ≤ 4/5 → (9*c-7)*(3*n) < 1 →
    ∀ (m : ℕ) (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n),
    (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) →
    (∀ i k, bundle (w i) (P i) k = 1) →
    (∀ i g, w i g < c) →
    (∀ (hm : n+1 ≤ m) (i : Fin n), w i ⟨n-1, by omega⟩ + w i ⟨n, by omega⟩ < c) →
    (∃ (x : Fin m) (B : Finset (Fin n)), x.val = n ∧ 4*n+7 ≤ 7*B.card ∧
       ∀ i ∈ B, (n:ℝ)*(1-c) < ((B.card:ℝ)-1)*w i x) →
    ∀ (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) (S : Finset (Fin m)),
    S = univ \ (univ \ A).biUnion X →
    ((∀ i ∉ A, ∀ j ∉ A, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i ∉ A, c ≤ ∑ g ∈ X i, w i g) ∧
        (∀ i ∈ A, ∀ j ∉ A, ∑ g ∈ X j, w i g < c)) →
    2*n+7 ≤ 7*A.card → A.card+2 ≤ n → 2*A.card ≤ n+2 →
    (∀ d ∈ A, (¬ ∃ W : Fin A.card → Finset (Fin m), (∀ i, W i ⊆ S) ∧
       (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, c ≤ ∑ x ∈ W i, w d x)) →
    (∀ M ⊆ A, M.Nonempty → ∀ Y : Fin n → Finset (Fin m),
       (∀ i ∈ M, Y i ⊆ S) →
       (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (Y i) (Y j)) →
       (∀ i ∈ M, c ≤ ∑ g ∈ Y i, w i g) →
       ∃ i ∈ A \ M, ∃ j ∈ M, c ≤ ∑ g ∈ Y j, w i g) →
    (∀ i ∈ A, ∀ g ∈ S,
       c ≤ 2*w i g → (S.filter (· < g)).card+1 < 2*A.card) →
    ∀ t ∈ S, (S.filter (· < t)).card = A.card →
    (∀ i ∈ A,
       (n:ℝ)*(1-c)+A.card*c ≤ ∑ x ∈ S, w i x ∧
       (∑ x ∈ S, w i x) < A.card*c+((A.card:ℝ)-1)*w i t) →
    t.val < n → (∀ i ∈ A, 2/5 < w i t) →
    ∃ (A' : Finset (Fin n)) (Y : Fin n → Finset (Fin m)),
        A'.card < A.card ∧ (∀ i ∉ A', ∀ j ∉ A', i ≠ j → Disjoint (Y i) (Y j)) ∧
        (∀ i ∉ A', c ≤ ∑ g ∈ Y i, w i g) ∧
        (∀ i ∈ A', ∀ j ∉ A', ∑ g ∈ Y j, w i g < c)

/-- Large teams. At least two previous awards exist, and the
same surviving rank accounts for more than an equal share of every
member's excess. Again only an increase in the number served is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∃ b : ℝ, 7/9 < b ∧
    ∀ c : ℝ, 7/9 < c → c ≤ b → c ≤ 4/5 → (9*c-7)*(3*n) < 1 →
    ∀ (m : ℕ) (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n),
    (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) →
    (∀ i k, bundle (w i) (P i) k = 1) →
    (∀ i g, w i g < c) →
    (∀ (hm : n+1 ≤ m) (i : Fin n), w i ⟨n-1, by omega⟩ + w i ⟨n, by omega⟩ < c) →
    (∃ (x : Fin m) (B : Finset (Fin n)), x.val = n ∧ 4*n+7 ≤ 7*B.card ∧
       ∀ i ∈ B, (n:ℝ)*(1-c) < ((B.card:ℝ)-1)*w i x) →
    ∀ (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) (S : Finset (Fin m)),
    S = univ \ (univ \ A).biUnion X →
    ((∀ i ∉ A, ∀ j ∉ A, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i ∉ A, c ≤ ∑ g ∈ X i, w i g) ∧
        (∀ i ∈ A, ∀ j ∉ A, ∑ g ∈ X j, w i g < c)) →
    2*n+7 ≤ 7*A.card → A.card+2 ≤ n → n+2 < 2*A.card →
    (∀ d ∈ A, (¬ ∃ W : Fin A.card → Finset (Fin m), (∀ i, W i ⊆ S) ∧
       (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, c ≤ ∑ x ∈ W i, w d x)) →
    (∀ M ⊆ A, M.Nonempty → ∀ Y : Fin n → Finset (Fin m),
       (∀ i ∈ M, Y i ⊆ S) →
       (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (Y i) (Y j)) →
       (∀ i ∈ M, c ≤ ∑ g ∈ Y i, w i g) →
       ∃ i ∈ A \ M, ∃ j ∈ M, c ≤ ∑ g ∈ Y j, w i g) →
    (∀ i ∈ A, ∀ g ∈ S,
       c ≤ 2*w i g → (S.filter (· < g)).card+1 < 2*A.card) →
    ∀ t ∈ S, (S.filter (· < t)).card = A.card →
    (∀ i ∈ A,
       (n:ℝ)*(1-c)+A.card*c ≤ ∑ x ∈ S, w i x ∧
       (∑ x ∈ S, w i x) < A.card*c+((A.card:ℝ)-1)*w i t) →
    ∃ (A' : Finset (Fin n)) (Y : Fin n → Finset (Fin m)),
        A'.card < A.card ∧ (∀ i ∉ A', ∀ j ∉ A', i ≠ j → Disjoint (Y i) (Y j)) ∧
        (∀ i ∉ A', c ≤ ∑ g ∈ Y i, w i g) ∧
        (∀ i ∈ A', ∀ j ∉ A', ∑ g ∈ Y j, w i g < c)

/- Trimming and redistribution after a single loss. -/

/-- Greedy trimming with a cap. A singleton already reaching the target
can be used, otherwise all individual values are below the target. -/
theorem trim {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) (a b : ℝ)
    (ha : 0 < a) (hab : 2*a ≤ b) (ht : a ≤ ∑ x ∈ S, v x)
    (hs : ∀ x ∈ S, v x ≤ b) :
    ∃ X ⊆ S, a ≤ ∑ g ∈ X, v g ∧ ∑ g ∈ X, v g ≤ b := by
  by_cases h : ∃ x ∈ S, a ≤ v x
  · obtain ⟨x,hx,hh⟩ := h
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simpa using hh, by simpa using hs x hx⟩
  let W := S.powerset.filter fun T => a ≤ ∑ g ∈ T, v g
  obtain ⟨X,hX,hm⟩ := exists_min_image W Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ht⟩⟩
  obtain ⟨hsub,hv⟩ := mem_filter.mp hX
  have hh := mem_powerset.mp hsub
  refine ⟨X, hh, hv, ?_⟩
  obtain he | ⟨x,hx⟩ := X.eq_empty_or_nonempty
  · rw [he,sum_empty]; linarith
  have hle : ∑ g ∈ X.erase x, v g < a := by
    by_contra! ge
    exact (card_erase_lt_of_mem hx).not_ge (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hh),ge⟩))
  linarith [sum_erase_add X v hx, lt_of_not_ge (show ¬ a ≤ v x from fun e => h ⟨x,hh hx,e⟩)]

/-- A long bundle can top up three short ones. -/
private theorem topup {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) (a b c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (ht : a+b+c ≤ 1/5)
    (hS : 4/5+a+b+c ≤ ∑ g ∈ S, v g)
    (hcap : ∀ g, v g < 4/5)
    (h : (∀ g ∈ S, v g ≤ 2/5) ∨
      (∃ g ∈ S, 2/5 ≤ v g ∧ ∀ x ∈ S, x ≠ g → v x ≤ max (4/5-v g) (a+c))) :
    ∃ X ⊆ S, ∃ Y ⊆ S, ∃ Z ⊆ S, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      a ≤ ∑ g ∈ X, v g ∧ b ≤ ∑ g ∈ Y, v g ∧ c ≤ ∑ g ∈ Z, v g := by
  rcases h with h | ⟨g,hg,hv,hrest⟩
  · obtain ⟨X,hx,hxl,hxu⟩ := trim v S a (2/5) ha (by linarith) (by linarith) h
    have h1 := sum_sdiff hx (f := v)
    obtain ⟨Y,hy,hyl,hyu⟩ := trim v (S \ X) b (2/5) (by linarith) (by linarith)
      (by linarith) (fun x hh => h x (mem_sdiff.mp hh).1)
    exact ⟨X,hx,Y,hy.trans sdiff_subset,(S \ X) \ Y,sdiff_subset.trans sdiff_subset,
      disjoint_sdiff.mono_right hy, disjoint_sdiff.mono_right sdiff_subset, disjoint_sdiff,
      hxl,hyl,by linarith [sum_sdiff hy (f := v)]⟩
  · have h1 := sum_erase_add S v hg
    obtain ⟨X,hx,hxl,hxu⟩ := trim v (S.erase g) a (max (4/5-v g) (a+c)) ha
      ((show 2*a ≤ a+c by linarith).trans (le_max_right _ _))
      (by linarith [hcap g]) (fun x hh => hrest x (mem_erase.mp hh).2 (mem_erase.mp hh).1)
    have h2 : max (4/5-v g) (a+c) ≤ 4/5-v g+a+c :=
      max_le (by linarith) (by linarith [hcap g])
    refine ⟨X,hx.trans (erase_subset _ _), (S.erase g) \ X, sdiff_subset.trans (erase_subset _ _),
      {g}, singleton_subset_iff.mpr hg, disjoint_sdiff, ?_, ?_, hxl, ?_, ?_⟩
    · exact disjoint_singleton_right.mpr (fun e => notMem_erase g S (hx e))
    · exact disjoint_singleton_right.mpr (fun e => notMem_erase g S (mem_sdiff.mp e).1)
    · linarith [sum_sdiff hx (f := v)]
    · rw [sum_singleton]; linarith

private theorem distribute {m n : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (W : Fin n → Finset (Fin m)) (hs : ∀ i, W i ⊆ S)
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (d : Fin n) (F : Fin n → Finset (Fin m))
    (hf : ∀ i, F i ⊆ W d) (hfd : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcost : ∀ i, i ≠ d → 4/5 ≤ (∑ x ∈ W i, v x) + ∑ x ∈ F i, v x) :
    ∃ d : Fin n, ∃ U : Fin n → Finset (Fin m),
      (∀ i, i ≠ d → W i ⊆ U i ∧ U i ⊆ S ∧ 4/5 ≤ ∑ x ∈ U i, v x) ∧
      ∀ i j, i ≠ d → j ≠ d → i ≠ j → Disjoint (U i) (U j) := by
  refine ⟨d,fun i => W i ∪ F i,?_,?_⟩
  · intro i hi
    refine ⟨subset_union_left,union_subset (hs _) ((hf _).trans (hs d)),?_⟩
    rw [sum_union ((hd i d hi).mono_right (hf i))]
    exact hcost i hi
  · intro i j hi hj hij
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hd i j hij,(hd i d hi).mono_right (hf j)⟩,
        disjoint_union_right.mpr ⟨(hd j d hj).symm.mono_left (hf i),hfd i j hij⟩⟩

private theorem give_two {m n : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (W : Fin n → Finset (Fin m)) (hs : ∀ i, W i ⊆ S)
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (i j k : Fin n) (_hjk : j ≠ k)
    (X : Finset (Fin m)) (hx : X ⊆ W i)
    (hj : 4/5 ≤ (∑ x ∈ W j, v x) + ∑ x ∈ X, v x)
    (hk : 4/5 ≤ (∑ x ∈ W k, v x) + ∑ x ∈ (W i) \ X, v x)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ k → 4/5 ≤ ∑ x ∈ W l, v x) :
    ∃ d : Fin n, ∃ U : Fin n → Finset (Fin m),
      (∀ i, i ≠ d → W i ⊆ U i ∧ U i ⊆ S ∧ 4/5 ≤ ∑ x ∈ U i, v x) ∧
      ∀ i j, i ≠ d → j ≠ d → i ≠ j → Disjoint (U i) (U j) := by
  let F (l) := if l = j then X else if l = k then (W i) \ X else ∅
  refine distribute v S W hs hd i F ?_ ?_ ?_
  · intro l
    unfold F
    split
    · exact hx
    split
    · exact sdiff_subset
    · exact empty_subset _
  · intro l r ne
    have dis : Disjoint X ((W i) \ X) := disjoint_sdiff
    have dis' := dis.symm
    unfold F
    split_ifs <;> first | exact dis | exact dis' | simp
    all_goals grind
  · intro l hl'
    by_cases e : l = j
    · subst l; simpa [F] using hj
    by_cases f : l = k
    · subst l; simpa [F,e] using hk
    simpa [F,e,f] using hl l hl' e f

private theorem give_three {m n : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (W : Fin n → Finset (Fin m)) (hs : ∀ i, W i ⊆ S)
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (i j k d : Fin n) (_hij : i ≠ j) (_hik : i ≠ k) (_hjk : j ≠ k)
    (a b c : ℝ)
    (ha : (∑ g ∈ W i, v g) = 4/5-a) (hb : (∑ g ∈ W j, v g) = 4/5-b)
    (hc : (∑ g ∈ W k, v g) = 4/5-c)
    (hD : 4/5+a+b+c ≤ ∑ g ∈ W d, v g)
    (hp : 0 < a) (hq : a ≤ b) (hr : b ≤ c) (ht : a+b+c ≤ 1/5)
    (hcap : ∀ g, v g < 4/5)
    (h : (∀ g ∈ W d, v g ≤ 2/5) ∨
      (∃ g ∈ W d, 2/5 ≤ v g ∧ ∀ x ∈ W d, x ≠ g → v x ≤ max (4/5-v g) (a+c)))
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ k → 4/5 ≤ ∑ x ∈ W l, v x) :
    ∃ d : Fin n, ∃ U : Fin n → Finset (Fin m),
      (∀ i, i ≠ d → W i ⊆ U i ∧ U i ⊆ S ∧ 4/5 ≤ ∑ x ∈ U i, v x) ∧
      ∀ i j, i ≠ d → j ≠ d → i ≠ j → Disjoint (U i) (U j) := by
  obtain ⟨X,hx,Y,hy,Z,hz,xy,xz,yz,lx,ly,lz⟩ := topup v (W d) a b c hp hq hr ht hD hcap h
  let F (l) := if l = i then X else if l = j then Y else if l = k then Z else ∅
  refine distribute v S W hs hd d F ?_ ?_ ?_
  · intro l
    unfold F
    split_ifs <;> first | assumption | exact empty_subset _
  · intro l r ne
    have yx := xy.symm
    have zx := xz.symm
    have zy := yz.symm
    unfold F
    split_ifs <;> first | assumption | simp
    all_goals grind
  · intro l _
    unfold F
    split_ifs with e f g
    · subst l; linarith
    · subst l; linarith
    · subst l; linarith
    · rw [sum_empty,add_zero]; exact hl _ e f g

private theorem long_donor {m n : ℕ} (v : Fin m → ℝ) (W : Fin n → Finset (Fin m))
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (hanti : Antitone v)
    (hpair : ∀ hm : n+1 ≤ m, v ⟨n-1, by omega⟩ + v ⟨n, by omega⟩ < 4/5)
    (T : Finset (Fin n)) (j : Fin n) (hj : j ∉ T)
    (t : ℝ) (ht : t ≤ 1/5) (hb : ∀ i ∈ T, ∃ g ∈ W i, 4/5-t < v g) :
    ∃ d ∉ T, (∀ g ∈ W d, v g ≤ 2/5) ∨
      (∃ g ∈ W d, 2/5 ≤ v g ∧ ∀ x ∈ W d, x ≠ g → v x ≤ max (4/5-v g) t) := by
  by_cases h : ∃ i ∉ T, ∀ g ∈ W i, v g ≤ 2/5
  · obtain ⟨i,hi,hi'⟩ := h; exact ⟨i,hi,Or.inl hi'⟩
  push Not at h
  have pick (i : Fin n) : ∃ g ∈ W i, 2/5 < v g ∧ (i ∈ T → 4/5-t < v g) := by
    by_cases hi : i ∈ T
    · obtain ⟨g,hg,hu⟩ := hb i hi
      exact ⟨g,hg,by linarith,fun _ => hu⟩
    obtain ⟨x,hx,hu⟩ := h i hi
    exact ⟨x,hx,hu,fun hc => (hi hc).elim⟩
  choose g hg hv using pick
  have top (i) : (g i).val < n := by
    by_contra! hge
    have hm : n+1 ≤ m := by omega
    have h1 := hanti (show (⟨n-1, by omega⟩ : Fin m) ≤ g i by simp only [Fin.le_def]; omega)
    have h2 := hanti (show (⟨n, by omega⟩ : Fin m) ≤ g i by simp only [Fin.le_def]; omega)
    linarith [(hv i).1, hpair hm]
  let f (i) : Fin n := ⟨(g i).val,top i⟩
  have hinj : Function.Injective f := by
    intro i k hij
    have eq : g i = g k := Fin.ext (congrArg (@Fin.val n) hij)
    by_contra ne
    exact disjoint_left.mp (hd i k ne) (hg i) (eq.symm ▸ hg k)
  have sur := Finite.surjective_of_injective hinj
  have ext (i) (x : Fin m) (hx : x ∈ W i) (hneq : x ≠ g i) : n ≤ x.val := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := sur ⟨x.val,hlt⟩
    have eq : g k = x := Fin.ext (congrArg (@Fin.val n) hk)
    have ne : i ≠ k := by intro e; subst k; exact hneq eq.symm
    exact disjoint_left.mp (hd i k ne) hx (eq ▸ hg k)
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  obtain ⟨i,hi⟩ := sur ⟨n-1,by omega⟩
  have gi : (g i).val = n-1 := congrArg (@Fin.val n) hi
  have cap (l) (x : Fin m) (hx : x ∈ W l) (hne : x ≠ g l) : v x ≤ 4/5-v (g i) := by
    have hx' := ext l x hx hne
    have hm : n+1 ≤ m := by omega
    have h0 : g i = (⟨n-1, by omega⟩ : Fin m) := Fin.ext gi
    rw [h0]
    linarith [hpair hm,hanti (show (⟨n, by omega⟩ : Fin m) ≤ x from hx')]
  by_cases hi' : i ∈ T
  · exact ⟨j,hj,Or.inr ⟨g j,hg j,(hv j).1.le,fun x hx e =>
      (cap j x hx e).trans ((show 4/5-v (g i) ≤ t by linarith [(hv i).2 hi']).trans
        (le_max_right _ _))⟩⟩
  · exact ⟨i,hi',Or.inr ⟨g i,hg i,(hv i).1.le,fun x hx e =>
      (cap i x hx e).trans (le_max_left _ _)⟩⟩

set_option maxHeartbeats 1200000 in
private theorem distribute_sorted {m n : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (W : Fin n → Finset (Fin m)) (hs : ∀ i, W i ⊆ S)
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hn : 4 ≤ n) (hanti : Antitone v) (hcap : ∀ g, v g < 4/5)
    (hpair : ∀ hm : n+1 ≤ m, v ⟨n-1, by omega⟩ + v ⟨n, by omega⟩ < 4/5)
    (hup : ∀ i, ∑ g ∈ W i, v g ≤ 1)
    (htot : (n:ℝ)-4/5 ≤ ∑ i, ∑ g ∈ W i, v g)
    (hmono : Monotone (fun i => ∑ g ∈ W i, v g)) :
    ∃ d : Fin n, ∃ U : Fin n → Finset (Fin m),
      (∀ i, i ≠ d → W i ⊆ U i ∧ U i ⊆ S ∧ 4/5 ≤ ∑ x ∈ U i, v x) ∧
      ∀ i j, i ≠ d → j ≠ d → i ≠ j → Disjoint (U i) (U j) := by
  let A : Fin n := ⟨2,by omega⟩
  let B : Fin n := ⟨1,by omega⟩
  let C : Fin n := ⟨0,by omega⟩
  have AB : A ≠ B := by simp [A,B]
  have AC : A ≠ C := by simp [A,C]
  have BC : B ≠ C := by simp [B,C]
  have hCB := hmono (show C ≤ B from Nat.zero_le _)
  have hBA := hmono (show B ≤ A from by exact (by decide : 1 ≤ (2:ℕ)))
  have loss (T : Finset (Fin n)) : ∑ i ∈ T, (1 - ∑ g ∈ W i, v g) ≤ 4/5 := by
    have le := sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (f := fun i => (1 - ∑ g ∈ W i, v g)) (fun i _ _ => sub_nonneg.mpr (hup i))
    refine le.trans ?_
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith
  by_cases h : 4/5 ≤ ∑ g ∈ W A, v g
  · have le := loss {B,C}
    rw [sum_pair BC] at le
    refine give_two v S W hs hd C B A AB.symm (W C) Subset.rfl
      (by linarith) (by simpa using h) ?_
    intro l hlc hlb _
    exact h.trans (hmono (show A ≤ l by
      simp [B,C,Fin.ext_iff] at hlb hlc
      change 2 ≤ l.val; omega))
  let a := 4/5 - ∑ g ∈ W A, v g
  let b := 4/5 - ∑ g ∈ W B, v g
  let c := 4/5 - ∑ g ∈ W C, v g
  have ha : (∑ g ∈ W A, v g) = 4/5-a := by unfold a;ring
  have hb : (∑ g ∈ W B, v g) = 4/5-b := by unfold b;ring
  have hc : (∑ g ∈ W C, v g) = 4/5-c := by unfold c;ring
  have hp : 0 < a := by linarith
  have hq : a ≤ b := by linarith
  have hr : b ≤ c := by linarith
  let T : Finset (Fin n) := {A,B,C}
  have cost : (∑ i ∈ T, (1 - ∑ g ∈ W i, v g)) = 3/5+a+b+c := by
    unfold T
    rw [sum_insert (by simp [AB,AC]),sum_pair BC];linarith
  have ht : a+b+c ≤ 1/5 := by linarith [loss T]
  have long (l) (hl : l ∉ T) : 4/5+a+b+c ≤ ∑ x ∈ W l, v x := by
    have le := loss (insert l T)
    rw [sum_insert hl,cost] at le
    linarith
  have safe (l) (hl : l ∉ T) : 4/5 ≤ ∑ x ∈ W l, v x := by linarith [long l hl]
  by_cases ok : ∀ i ∈ T, ∃ g ∈ W i, 4/5-(a+c) < v g
  · let J : Fin n := ⟨3,by omega⟩
    have hj : J ∉ T := by simp [J,T,A,B,C]
    obtain ⟨d,dd,hw⟩ := long_donor v W hd hanti hpair T J hj (a+c) (by linarith) ok
    exact give_three v S W hs hd A B C d AB AC BC a b c ha hb hc (long d dd)
      hp hq hr ht hcap hw (fun l la lb lc => safe l (by simp [T,la,lb,lc]))
  push Not at ok
  obtain ⟨i,hi,hv⟩ := ok
  have attempt (i j k : Fin n) (jk : j ≠ k)
      (large : ∀ l, l ≠ i → l ≠ j → l ≠ k → 4/5 ≤ ∑ x ∈ W l, v x)
      (hxi : ∀ g ∈ W i, v g ≤ 4/5-(a+c))
      (hj : 0 < 4/5 - ∑ x ∈ W j, v x) (hj' : 4/5 - ∑ x ∈ W j, v x ≤ 1/5)
      (hi : 3/5 ≤ ∑ x ∈ W i, v x)
      (ht' : 4/5 + (4/5-(a+c)) ≤ (∑ x ∈ W i, v x) + ∑ x ∈ W k, v x) :
      ∃ d : Fin n, ∃ U : Fin n → Finset (Fin m),
      (∀ i, i ≠ d → W i ⊆ U i ∧ U i ⊆ S ∧ 4/5 ≤ ∑ x ∈ U i, v x) ∧
      ∀ i j, i ≠ d → j ≠ d → i ≠ j → Disjoint (U i) (U j) := by
    obtain ⟨X,hx,hl,hu⟩ := trim v (W i) _ (4/5-(a+c)) hj (by linarith) (by linarith) hxi
    exact give_two v S W hs hd i j k jk X hx (by linarith)
      (by linarith [sum_sdiff hx (f := v)]) large
  simp only [T,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact attempt A C B BC.symm (fun l la lc lb => safe l (by simp [T,la,lb,lc]))
      hv (by linarith) (by linarith) (by linarith) (by linarith)
  · exact attempt B C A AC.symm (fun l lb lc la => safe l (by simp [T,la,lb,lc]))
      hv (by linarith) (by linarith) (by linarith) (by linarith)
  · exact attempt C B A AB.symm (fun l lc lb la => safe l (by simp [T,la,lb,lc]))
      hv (by linarith) (by linarith) (by linarith) (by linarith)

/-- A loss of at most 4/5 leaves n-1 disjoint bundles of value at least 4/5.
Each contains all survivors from a distinct part of the original partition. -/
theorem after_one {m n : ℕ} (hn : 4 ≤ n) (v : Fin m → ℝ) (P : Fin m → Fin n)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ i, bundle v P i = 1)
    (hcap : ∀ g, v g < 4/5)
    (hpair : ∀ hm : n+1 ≤ m, v ⟨n-1, by omega⟩ + v ⟨n, by omega⟩ < 4/5)
    (S : Finset (Fin m)) (hval : (n:ℝ)-4/5 ≤ ∑ g ∈ S, v g) :
    ∃ U : Fin (n-1) → Finset (Fin m), (∀ i, U i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, 4/5 ≤ ∑ x ∈ U i, v x) ∧
      ∃ r : Fin (n-1) → Fin n, Function.Injective r ∧
        ∀ i, S.filter (fun g => P g = r i) ⊆ U i := by
  let W (i) := S.filter (fun g => P g = i)
  let p := fun i => ∑ g ∈ W i, v g
  let e := Tuple.sort p
  have dis (i j) (hij : i ≠ j) : Disjoint (W (e i)) (W (e j)) :=
    disjoint_left.mpr fun _ hi hj =>
      hij (e.injective ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have hup : ∀ i, ∑ x ∈ W (e i), v x ≤ 1 := by
    intro i
    rw [← hp (e i)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ S)) (fun g _ _ => hnn g)
  have ht : (n:ℝ)-4/5 ≤ ∑ i, p (e i) := by
    rw [Equiv.sum_comp e p]
    simpa only [p,W,sum_fiberwise] using hval
  obtain ⟨d,U,hU,dU⟩ := distribute_sorted v S (W ∘ e) (fun i => filter_subset _ _) dis
    hn hanti hcap hpair hup ht (Tuple.monotone_sort p)
  let A := univ.erase d
  have ha : A.card = n-1 := by simp [A]
  let f := A.orderEmbOfFin ha
  have hne (i) : f i ≠ d := (mem_erase.mp (A.orderEmbOfFin_mem ha i)).1
  exact ⟨U ∘ f,fun i => (hU _ (hne i)).2.1,
    fun i j ne => dU _ _ (hne i) (hne j) (fun h => ne (f.injective h)),
    fun i => (hU _ (hne i)).2.2,e ∘ f,e.injective.comp f.injective,
    fun i => (hU _ (hne i)).1⟩

/- Hall matching and the value retained by all waiting agents. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/g-mms-universal-constant.R1.H2.R1.H2.lean
-- Credit: @minimumnz
-- The matching and joining lemmas are generalized here to arbitrary n.

private theorem select_team {n : ℕ} (A : Finset (Fin n)) (r : Fin n → Fin n → Prop) (d : Fin n)
    (hd : d ∈ A) (hall : ∀ j ∈ A, r d j) :
    ∃ M : Finset (Fin n), M ⊆ A ∧ M.Nonempty ∧
      ∃ f : Fin n → Fin n, Set.InjOn f M ∧
        (∀ i ∈ M, f i ∈ A ∧ r i (f i)) ∧
        ∀ i ∈ A \ M, ∀ j ∈ M, ¬ r i (f j) := by
  classical
  let R (i : Fin n) := A.filter (r i)
  let N (S : Finset (Fin n)) := S.biUnion R
  let gap (S : Finset (Fin n)) : ℤ := (S.card : ℤ) - (N S).card
  obtain ⟨D, hDA, hdD, hmax⟩ :
      ∃ D : Finset (Fin n), D ⊆ A ∧ d ∉ D ∧ ∀ S ⊆ A, gap S ≤ gap D := by
    obtain ⟨D, hD, h⟩ := exists_max_image A.powerset gap
      ⟨∅, mem_powerset.mpr (empty_subset A)⟩
    by_cases hmem : d ∈ D
    · have hN : A ⊆ N D := by
        intro j hj
        exact mem_biUnion.mpr ⟨d, hmem, mem_filter.mpr ⟨hj, hall j hj⟩⟩
      have hsize := (card_le_card (mem_powerset.mp hD)).trans (card_le_card hN)
      refine ⟨∅, empty_subset _, notMem_empty _, fun S hS => ?_⟩
      apply (h S (mem_powerset.mpr hS)).trans
      have hz : gap ∅ = 0 := by simp [gap, N]
      rw [hz]
      exact sub_nonpos.mpr (Int.ofNat_le.mpr hsize)
    · exact ⟨D, mem_powerset.mp hD, hmem, fun S hS => h S (mem_powerset.mpr hS)⟩
  let M := A \ D
  let jobs (i : M) := R i.val \ N D
  have hHall (S : Finset M) : S.card ≤ (S.biUnion jobs).card := by
    let T := S.image (fun i : M => i.val)
    have hT : T ⊆ A \ D := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact j.property
    have hdis : Disjoint T D := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hT hi)).2
    have hcard : T.card = S.card := card_image_of_injective S Subtype.val_injective
    have hgap := hmax (T ∪ D) (union_subset (hT.trans sdiff_subset) hDA)
    have hsub : N (T ∪ D) ⊆ S.biUnion jobs ∪ N D := by
      intro j hj
      by_cases hjD : j ∈ N D
      · exact mem_union_right _ hjD
      obtain ⟨i, hi, hij⟩ := mem_biUnion.mp hj
      rcases mem_union.mp hi with hiT | hiD
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hiT
        exact mem_union_left _ (mem_biUnion.mpr ⟨k, hk, mem_sdiff.mpr ⟨hij, hjD⟩⟩)
      · exact (hjD (mem_biUnion.mpr ⟨i, hiD, hij⟩)).elim
    have hsize := (card_le_card hsub).trans (card_union_le _ _)
    unfold gap at hgap
    rw [card_union_of_disjoint hdis, hcard] at hgap
    omega
  obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' jobs).mp hHall
  let f (i : Fin n) := if h : i ∈ M then g ⟨i, h⟩ else d
  have hf (i : Fin n) (hi : i ∈ M) : f i = g ⟨i, hi⟩ := dif_pos hi
  refine ⟨M, sdiff_subset, ⟨d, mem_sdiff.mpr ⟨hd, hdD⟩⟩, f, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [hf i hi, hf j hj] at h
    exact congrArg Subtype.val (hg h)
  · intro i hi
    rw [hf i hi]
    exact mem_filter.mp (mem_sdiff.mp (hmem ⟨i, hi⟩)).1
  · intro i hi j hj hij
    obtain ⟨hiA, hiM⟩ := mem_sdiff.mp hi
    have hiD : i ∈ D := by
      by_contra h
      exact hiM (mem_sdiff.mpr ⟨hiA, h⟩)
    rw [hf j hj] at hij
    obtain ⟨hjob, havoid⟩ := mem_sdiff.mp (hmem ⟨j, hj⟩)
    exact havoid (mem_biUnion.mpr ⟨i, hiD, mem_filter.mpr ⟨(mem_filter.mp hjob).1, hij⟩⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/g-mms-universal-constant.R1.H2.R1.H1.lean
-- Credit: @andreafulcheri
private theorem two_partition_greedy {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (_hnn : ∀ g ∈ S, 0 ≤ v g) (hlt : ∀ g ∈ S, v g < 4 / 5)
    (hsum : (12 / 5 : ℝ) ≤ ∑ g ∈ S, v g) :
    ∃ X ⊆ S, (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g ∧ (4 / 5 : ℝ) ≤ ∑ g ∈ S \ X, v g := by
  let P : Finset (Finset (Fin m)) := S.powerset.filter (fun X => (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g)
  have hS : S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by linarith⟩
  obtain ⟨X, hXP, hmin⟩ := exists_min_image P Finset.card ⟨S, hS⟩
  have hXS : X ⊆ S := mem_powerset.mp (mem_filter.mp hXP).1
  have hXge : (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g := (mem_filter.mp hXP).2
  have hXne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hXge
    norm_num at hXge
  obtain ⟨g, hg⟩ := hXne
  have herase_lt : ∑ x ∈ X.erase g, v x < 4 / 5 := by
    by_contra hge
    push Not at hge
    have hm : X.erase g ∈ P := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset g X).trans hXS), hge⟩
    have hc := hmin _ hm
    have hltc : (X.erase g).card < X.card := card_erase_lt_of_mem hg
    omega
  have hXlt : ∑ x ∈ X, v x < 8 / 5 := by
    have heq : ∑ x ∈ X, v x = ∑ x ∈ X.erase g, v x + v g := (sum_erase_add X v hg).symm
    have hvg := hlt g (hXS hg)
    linarith
  have hsplit : ∑ x ∈ S \ X, v x + ∑ x ∈ X, v x = ∑ x ∈ S, v x := sum_sdiff hXS
  exact ⟨X, hXS, hXge, by linarith⟩

/-- A remaining agent loses at most 4/5 per allocated piece. -/
private theorem remaining_value {m n : ℕ} (A M : Finset (Fin n)) (hM : M ⊆ A)
    (S : Finset (Fin m)) (X : Fin n → Finset (Fin m)) (v : Fin m → ℝ)
    (hsub : ∀ i ∈ M, X i ⊆ S)
    (hdis : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j))
    (hsmall : ∀ i ∈ M, ∑ g ∈ X i, v g < 4/5)
    (hval : (A.card:ℝ)*(4/5)+n/5 ≤ ∑ g ∈ S, v g) :
    ((A \ M).card:ℝ)*(4/5)+n/5 ≤ ∑ g ∈ S \ M.biUnion X, v g := by
  have sub : M.biUnion X ⊆ S := by
    intro g hg
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hg
    exact hsub i hi hx
  have bound : (∑ g ∈ M.biUnion X, v g) ≤ (M.card:ℝ)*(4/5) := by
    rw [sum_biUnion (show (M : Set (Fin n)).PairwiseDisjoint X from
      fun i hi j hj hn => hdis i hi j hj hn)]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (fun i hi => (hsmall i hi).le))
  have eq : ((A \ M).card:ℝ) + M.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hM
  linarith only [hval, eq, bound, sum_sdiff sub (f := v)]

/-- Allocate the chosen disjoint pieces, keeping the recursive allocation
unchanged on the remaining goods. -/
private theorem join_alloc {m n : ℕ} (A M : Finset (Fin n))
    (S : Finset (Fin m)) (X : Fin n → Finset (Fin m)) (w : Fin n → Fin m → ℝ)
    (hnn : ∀ i g, 0 ≤ w i g)
    (hsub : ∀ i ∈ M, X i ⊆ S)
    (hdis : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j))
    (hok : ∀ i ∈ M, (4/5:ℝ) ≤ ∑ g ∈ X i, w i g)
    (a : Fin m → Fin n)
    (ha : ∀ i ∈ A \ M, (4/5:ℝ) ≤ ∑ g ∈ (S \ M.biUnion X).filter (fun g => a g = i), w i g) :
    ∃ b : Fin m → Fin n, ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (fun g => b g = i), w i g := by
  classical
  have assign (g : Fin m) : ∃ i : Fin n, (∀ j ∈ M, g ∈ X j → i = j) ∧
      (g ∉ M.biUnion X → i = a g) := by
    by_cases hg : g ∈ M.biUnion X
    · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hg
      refine ⟨i, ?_, fun h => (h hg).elim⟩
      intro j hj hy
      by_contra ne
      exact disjoint_left.mp (hdis i hi j hj ne) hx hy
    · exact ⟨a g, fun j hj hy => (hg (mem_biUnion.mpr ⟨j, hj, hy⟩)).elim, fun _ => rfl⟩
  choose b hb using assign
  refine ⟨b, ?_⟩
  intro i hi
  by_cases h : i ∈ M
  · refine (hok i h).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hnn i g))
    exact fun g hg => mem_filter.mpr ⟨hsub i h hg, (hb g).1 i h hg⟩
  · refine (ha i (mem_sdiff.mpr ⟨hi,h⟩)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hnn i g))
    intro g hg
    obtain ⟨hgb, hga⟩ := mem_filter.mp hg
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hgb
    exact mem_filter.mpr ⟨hs, ((hb g).2 hn).trans hga⟩

/- Ranks within a set of surviving goods. The code uses zero-based indices. -/

private theorem prefix_order {m k : ℕ} (S : Finset (Fin m)) (hlen : k ≤ S.card) :
    ∃ e : Fin k → Fin m, StrictMono e ∧ (∀ i, e i ∈ S) ∧
      ∀ i, (S.filter (· < e i)).card = i.val := by
  let E := S.orderEmbOfFin rfl
  let j (i : Fin k) : Fin S.card := ⟨i.val,by omega⟩
  let e (i : Fin k) := E (j i)
  have hmem z : E z ∈ S := S.orderEmbOfFin_mem rfl z
  refine ⟨e,fun x y h => E.strictMono (show j x < j y from h),fun i => hmem _,?_⟩
  intro i
  have he : S.filter (· < e i) = (Iio (j i)).map E.toEmbedding := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,lt⟩ := mem_filter.mp hx
      have hm : x ∈ univ.map E.toEmbedding := by
        simpa only [E,map_orderEmbOfFin_univ] using hx
      obtain ⟨l,_,rfl⟩ := mem_map.mp hm
      exact mem_map.mpr ⟨l,mem_Iio.mpr (E.lt_iff_lt.mp lt),rfl⟩
    · intro hx
      obtain ⟨l,hl,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨hmem _, E.strictMono (mem_Iio.mp hl)⟩
  rw [he,card_map,Fin.card_Iio]

private theorem rank_le {m : ℕ} {S T : Finset (Fin m)} (h : S ⊆ T) {x y : Fin m} (he : x ≤ y) :
    (S.filter (· < x)).card ≤ (T.filter (· < y)).card :=
  card_le_card (fun _ hz => mem_filter.mpr ⟨h (mem_filter.mp hz).1,lt_of_lt_of_le (mem_filter.mp hz).2 he⟩)

private theorem rank_value {m : ℕ} {S : Finset (Fin m)} (x : Fin m) :
    (S.filter (· < x)).card ≤ x.val := by
  rw [← Fin.card_Iio x]
  exact card_le_card fun _ hz => mem_Iio.mpr (mem_filter.mp hz).2

private theorem rank_strict {m : ℕ} {S T : Finset (Fin m)} (h : S ⊆ T) {x y : Fin m}
    (hx : x ∈ T) (hn : x ∉ S) (hy : y ∈ S)
    (hlo : (T.filter (· < x)).card ≤ (S.filter (· < y)).card) :
    (S.filter (· < y)).card < (T.filter (· < y)).card := by
  have hxy : x < y := by
    by_contra! hxy
    have ne : y ≠ x := by intro heq; exact hn (heq ▸ hy)
    have hlt : y < x := lt_of_le_of_ne hxy ne
    have ss : S.filter (· < y) ⊂ T.filter (· < x) := by
      refine ⟨fun z hz => mem_filter.mpr ⟨h (mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 hlt⟩,?_⟩
      intro bad
      exact (lt_irrefl y) (mem_filter.mp (bad (mem_filter.mpr ⟨h hy,hlt⟩))).2
    exact (card_lt_card ss).not_ge hlo
  exact card_lt_card ⟨filter_subset_filter _ h,
    fun bad => hn (mem_filter.mp (bad (mem_filter.mpr ⟨hx,hxy⟩))).1⟩

private theorem early_value {m : ℕ} {S : Finset (Fin m)} {x y : Fin m}
    (_hx : x ∈ S) (h : (S.filter (· < x)).card ≤ (S.filter (· < y)).card)
    (hy : y ∈ S) : x ≤ y := by
  by_contra! hlt
  have ss : S.filter (· < y) ⊂ S.filter (· < x) := by
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 hlt⟩,?_⟩
    intro bad
    exact (lt_irrefl y) (mem_filter.mp (bad (mem_filter.mpr ⟨hy,hlt⟩))).2
  exact (card_lt_card ss).not_ge h

private theorem tail_position {m k : ℕ} {S : Finset (Fin m)} {e : Fin k → Fin m}
    (hm : ∀ i, e i ∈ S) (hr : ∀ i, (S.filter (· < e i)).card = i.val)
    {g : Fin m} (hg : g ∈ S) (hn : ∀ i, g ≠ e i) :
    k ≤ (S.filter (· < g)).card := by
  by_contra! lt
  let i : Fin k := ⟨_,lt⟩
  have eq : (S.filter (· < e i)).card = (S.filter (· < g)).card := hr i
  exact hn i (le_antisymm (early_value hg eq.ge (hm i)) (early_value (hm i) eq.le hg))

private theorem total_size {m : ℕ} {S : Finset (Fin m)} (v : Fin m → ℝ)
    (h : ∀ g, v g < 4/5) (k : ℕ) (ht : k * (4/5:ℝ) < ∑ g ∈ S, v g) : k+1 ≤ S.card := by
  have hle := sum_le_sum (s := S) (fun g _ => (h g).le)
  rw [sum_const,nsmul_eq_mul] at hle
  have hlt : (k:ℝ) < S.card := by linarith
  exact_mod_cast hlt

/- Filling a family of seeded bags with unequal overshoot limits. -/

/-- Fill only short bags. With one unfinished bag the other bags can have
at most their declared caps, giving a contradiction to the sum bound. -/
theorem fill_with_caps {G I : Type} [DecidableEq G] [Fintype I]
    (v : G → ℝ) (S : Finset G) (c : ℝ) (L : I → ℝ) (B : I → Finset G)
    (ht : ∀ i, (∑ j, L j) - L i + c ≤ ∑ g ∈ S, v g)
    (W : I → Finset G) (R : Finset G)
    (hsub : ∀ i, W i ⊆ S) (hbase : ∀ i, B i ⊆ W i)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hcap : ∀ i, (∑ g ∈ W i, v g) ≤ L i)
    (hR : ∀ x ∈ R, x ∈ S ∧ (∀ i, c + v x ≤ L i) ∧ ∀ i, x ∉ W i)
    (hcov : ∀ x ∈ S, x ∈ R ∨ ∃ i, x ∈ W i) :
    ∃ A : I → Finset G, (∀ i, A i ⊆ S) ∧ (∀ i, B i ⊆ A i) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ∀ i, c ≤ ∑ g ∈ A i, v g := by
  classical
  induction R using Finset.induction_on generalizing W with
  | empty =>
    refine ⟨W,hsub,hbase,hdis,?_⟩
    have he : S = univ.biUnion W := by
      ext x
      simp only [mem_biUnion,mem_univ,true_and]
      exact ⟨fun hx => (hcov x hx).resolve_left (notMem_empty x),
        fun ⟨i,hi⟩ => hsub i hi⟩
    intro i
    have bound := ht i
    rw [he,sum_biUnion (fun i _ j _ hij => hdis i j hij),
        ← sum_erase_add univ (fun j => ∑ g ∈ W j, v g) (mem_univ i),← sum_erase_add univ L (mem_univ i)] at bound
    have h := sum_le_sum (s := univ.erase i) (fun j _ => hcap j)
    linarith only [bound,h]
  | @insert x R hx ih =>
    by_cases hf : ∀ i, c ≤ ∑ g ∈ W i, v g
    · exact ⟨W,hsub,hbase,hdis,hf⟩
    push Not at hf
    obtain ⟨k,hk⟩ := hf
    obtain ⟨hxs,hxd,hxw⟩ := hR x (mem_insert_self _ _)
    let U := fun i => if i = k then insert x (W i) else W i
    refine ih U ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      unfold U
      split
      · exact insert_subset hxs (hsub i)
      · exact hsub i
    · intro i
      unfold U
      split
      · exact (hbase i).trans (subset_insert _ _)
      · exact hbase i
    · intro i j hij
      have h := hdis i j hij
      by_cases hi : i = k
      · have hj : j ≠ k := by exact fun h' => hij (hi.trans h'.symm)
        simp only [U, if_pos hi, if_neg hj]
        exact disjoint_insert_left.mpr ⟨hxw j,h⟩
      · by_cases hj : j = k
        · simp only [U, if_neg hi, if_pos hj]
          exact disjoint_insert_right.mpr ⟨hxw i,h⟩
        · simpa only [U, if_neg hi, if_neg hj] using h
    · intro i
      by_cases hi : i = k
      · subst i
        simp only [U, if_pos rfl, sum_insert (hxw k)]
        linarith [hxd k]
      · simpa only [U, if_neg hi] using hcap i
    · intro y hy
      obtain ⟨hys, hyd, hyw⟩ := hR y (mem_insert_of_mem hy)
      have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
      refine ⟨hys, hyd, fun i => ?_⟩
      unfold U
      split <;> simp [hyx, hyw]
    · intro y hy
      rcases hcov y hy with hy' | ⟨i, hi⟩
      · rcases mem_insert.mp hy' with rfl | h
        · exact Or.inr ⟨k, by simp [U]⟩
        · exact Or.inl h
      · right
        exact ⟨i, by unfold U; split <;> simp [hi]⟩

/- With four left from six, seed 1, 2, (3,6), (4,5) in one-based ranks. -/

private theorem six_four {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v)
    (hcap : ∀ g, v g < 4/5)
    (hm : 7 ≤ m) (hpair : v ⟨5, by omega⟩ + v ⟨6, by omega⟩ < 4/5)
    (h46 : ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 5 ≤ (S.filter (· < y)).card → v x + v y ≤ 6/5)
    (h47 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a ∈ S,
      3 ≤ (S.filter (· < x)).card → x < y → y < z → z < a → v x + v y + v z + v a ≤ 2)
    (htot : (22/5:ℝ) ≤ ∑ g ∈ S, v g) :
    ∃ W : Fin 4 → Finset (Fin m), (∀ i, W i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ (∀ i, (4/5:ℝ) ≤ ∑ g ∈ W i, v g) ∧
      ∀ i, ∃ g ∈ W i, (S.filter (· < g)).card < 5 := by
  have hl : 6 ≤ S.card := total_size v hcap 5 (by norm_num;linarith)
  obtain ⟨e,mono,mem,pos⟩ := prefix_order S hl
  have q := h46 (e 3) (mem _) (e 5) (mem _) (by rw [pos];decide) (by rw [pos];decide)
  have s := hcap (e 4)
  have r5 : 5 ≤ (e 5).val := (pos 5).symm.le.trans (rank_value _)
  have u := hanti (show (⟨5,by omega⟩:Fin m) ≤ e 5 from r5)
  let t := min (v (e 5)) (min (v ⟨6,by omega⟩) (2-v (e 3)-v (e 4)-v (e 5)))
  have nt : 0 ≤ t := le_min (hnn _) (le_min (hnn _) (by linarith))
  have tq : t ≤ v (e 5) := min_le_left _ _
  have tr : t ≤ v ⟨6,by omega⟩ := (min_le_right _ _).trans (min_le_left _ _)
  have tt : t ≤ 2-v (e 3)-v (e 4)-v (e 5) := (min_le_right _ _).trans (min_le_right _ _)
  let b := max (4/5+t) (v (e 3)+v (e 4))
  have b1 : 4/5+t ≤ b := le_max_left _ _
  have b2 : b+v (e 5)+t ≤ 2 := by
    unfold b
    rcases le_total (4/5+t) (v (e 3)+v (e 4)) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  let L : Fin 4 → ℝ := ![4/5+t,4/5+t,4/5+v (e 5),b]
  let B : Fin 4 → Finset (Fin m) := ![{e 0},{e 1},{e 2,e 5},{e 3,e 4}]
  let R := S.filter fun g => ∀ i, g ≠ e i
  have bound (i) : (∑ j, L j) - L i + 4/5 ≤ ∑ g ∈ S, v g := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_three]
    change (4/5+t) + ((4/5+t) + (4/5+v (e 5)) + b) - L i + 4/5 ≤ ∑ g ∈ S, v g
    fin_cases i <;> simp [L] <;> linarith only [tq,b1,b2,htot]
  have sub : ∀ i, B i ⊆ S := by
    intro i
    fin_cases i <;> simp [B,insert_subset_iff,mem]
  have dis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [B,disjoint_left,mono.injective.eq_iff] at hij ⊢
  have cap (i) : (∑ g ∈ B i, v g) ≤ L i := by
    have h0 := hcap (e 0)
    have h1 := hcap (e 1)
    have h2 := hcap (e 2)
    have hb : v (e 3)+v (e 4) ≤ b := le_max_right _ _
    fin_cases i <;> simp [B,L,mono.injective.eq_iff] <;> linarith
  have rest (x) (hx : x ∈ R) : x ∈ S ∧ (∀ i, 4/5+v x ≤ L i) ∧ ∀ i, x ∉ B i := by
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    have hu := tail_position mem pos hx hn
    have h6 : (e 5) < x := by
      have le : e 5 ≤ x := early_value (mem _) (by rw [pos];omega) hx
      exact lt_of_le_of_ne le (hn 5).symm
    have he := hanti (show (⟨6,by omega⟩:Fin m) ≤ x from hu.trans (rank_value x))
    have hf := h47 (e 3) (mem _) (e 4) (mem _) (e 5) (mem _) x hx
      (by rw [pos];decide) (mono (by decide)) (mono (by decide)) h6
    have vt : v x ≤ t := le_min (hanti h6.le) (le_min he (by linarith))
    refine ⟨hx,?_,?_⟩
    · intro i; fin_cases i <;> simp [L] <;> linarith only [vt,tq,b1]
    · intro i; fin_cases i <;> simp [B,hn]
  have cov (x) (hx : x ∈ S) : x ∈ R ∨ ∃ i, x ∈ B i := by
    by_cases h : ∀ i, x ≠ e i
    · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨j,rfl⟩ := h
    right
    fin_cases j
    · exact ⟨0,by simp [B]⟩
    · exact ⟨1,by simp [B]⟩
    · exact ⟨2,by simp [B]⟩
    · exact ⟨3,by simp [B]⟩
    · exact ⟨3,by simp [B]⟩
    · exact ⟨2,by simp [B]⟩
  obtain ⟨W,hs,hb,hd,hv⟩ := fill_with_caps v S (4/5) L B bound B R sub (fun _ => Subset.rfl)
    dis cap rest cov
  refine ⟨W,hs,hd,hv,?_⟩
  intro i
  fin_cases i
  · exact ⟨e 0,hb 0 (by simp [B]),by rw [pos];decide⟩
  · exact ⟨e 1,hb 1 (by simp [B]),by rw [pos];decide⟩
  · exact ⟨e 2,hb 2 (by simp [B]),by rw [pos];decide⟩
  · exact ⟨e 3,hb 3 (by simp [B]),by rw [pos];decide⟩

/- With three left from six, seed 1, (2,5), (3,4). -/

private theorem six_three {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v)
    (hcap : ∀ g, v g < 4/5)
    (h45 : ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → v x + v y ≤ 6/5)
    (htot : (18/5:ℝ) ≤ ∑ g ∈ S, v g) :
    ∃ W : Fin 3 → Finset (Fin m), (∀ i, W i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, (4/5:ℝ) ≤ ∑ g ∈ W i, v g := by
  have hl : 5 ≤ S.card := total_size v hcap 4 (by norm_num;linarith)
  obtain ⟨e,mono,mem,pos⟩ := prefix_order S hl
  have q := h45 (e 3) (mem _) (e 4) (mem _) (by rw [pos];decide) (by rw [pos];decide)
  have n := hnn (e 4)
  have nq := hanti (mono (show (3:Fin 5) < 4 by decide)).le
  let L : Fin 3 → ℝ := ![4/5+v (e 4),4/5+v (e 4),4/5+v (e 3)]
  let B : Fin 3 → Finset (Fin m) := ![{e 0},{e 1,e 4},{e 2,e 3}]
  let R := S.filter fun g => ∀ i, g ≠ e i
  have bound (i) : (∑ j, L j) - L i + 4/5 ≤ ∑ g ∈ S, v g := by
    rw [Fin.sum_univ_three]
    change (4/5+v (e 4)) + (4/5+v (e 4)) + (4/5+v (e 3)) - L i + 4/5 ≤ ∑ g ∈ S, v g
    fin_cases i <;> simp [L] <;> linarith only [q,nq,htot]
  have sub : ∀ i, B i ⊆ S := by
    intro i
    fin_cases i <;> simp [B,insert_subset_iff,mem]
  have dis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [B,disjoint_left,mono.injective.eq_iff] at hij ⊢
  have cap (i) : (∑ g ∈ B i, v g) ≤ L i := by
    have h0 := hcap (e 0)
    have h1 := hcap (e 1)
    have h2 := hcap (e 2)
    fin_cases i <;> simp [B,L,mono.injective.eq_iff] <;> linarith
  have rest (x) (hx : x ∈ R) : x ∈ S ∧ (∀ i, 4/5+v x ≤ L i) ∧ ∀ i, x ∉ B i := by
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    have hu := tail_position mem pos hx hn
    have vt := hanti (early_value (mem 4) (by rw [pos];omega) hx)
    refine ⟨hx,?_,?_⟩
    · intro i; fin_cases i <;> simp [L] <;> linarith
    · intro i; fin_cases i <;> simp [B,hn]
  have cov (x) (hx : x ∈ S) : x ∈ R ∨ ∃ i, x ∈ B i := by
    by_cases h : ∀ i, x ≠ e i
    · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨j,rfl⟩ := h
    right
    fin_cases j
    · exact ⟨0,by simp [B]⟩
    · exact ⟨1,by simp [B]⟩
    · exact ⟨2,by simp [B]⟩
    · exact ⟨2,by simp [B]⟩
    · exact ⟨1,by simp [B]⟩
  obtain ⟨W,hs,_,hd,hv⟩ := fill_with_caps v S (4/5) L B bound B R sub (fun _ => Subset.rfl)
    dis cap rest cov
  exact ⟨W,hs,hd,hv⟩

private theorem take_early {m : ℕ} (v : Fin m → ℝ) (S T : Finset (Fin m)) (sub : T ⊆ S)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 5 ≤ (S.filter (· < y)).card → v x + v y ≤ 6/5)
    (g : Fin m) (hg : g ∈ S) (hn : g ∉ T) (hr : (S.filter (· < g)).card < 5) :
    ∀ x ∈ T, ∀ y ∈ T,
      3 ≤ (T.filter (· < x)).card → 4 ≤ (T.filter (· < y)).card → v x + v y ≤ 6/5 := by
  intro x hx y hy rx ry
  have ry' := rank_strict sub hg hn hy (by omega)
  exact h x (sub hx) y (sub hy) (rx.trans (rank_le sub le_rfl)) (by omega)

private theorem clash {m n : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin n)
    (hnn : ∀ g, 0 ≤ v g) (hp : ∀ i, bundle v P i = 1)
    {x y : Fin m} (hxy : x ≠ y) (hv : 1 < v x + v y) : P x ≠ P y := by
  intro e
  have sub : ({x,y} : Finset (Fin m)) ⊆ univ.filter (fun g => P g = P y) := by
    intro z hz; simp at hz ⊢; rcases hz with rfl|rfl <;> simp [e]
  have h := sum_le_sum_of_subset_of_nonneg sub (f := v) (fun g _ _ => hnn g)
  rw [sum_pair hxy] at h
  have q := hp (P y)
  unfold bundle at q
  linarith

private theorem hit_image (p : Fin 5 → Fin 6) (hinj : Function.Injective p)
    {a b : Fin 6} (ne : a ≠ b) : ∃ i, p i = a ∨ p i = b := by
  by_contra! h
  have sub : (univ.image p) ⊆ (univ : Finset (Fin 6)) \ {a,b} := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [(h i).1,(h i).2]
  have hcard := card_le_card sub
  rw [card_image_of_injective _ hinj,card_sdiff_of_subset (subset_univ _)] at hcard
  simp [ne] at hcard

private theorem top_five_distinct {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 6)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ i, bundle v P i = 1)
    (S : Finset (Fin m)) (hl : 5 ≤ S.card)
    (high : ¬ (∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → v x + v y ≤ 6/5)) :
    ∃ e : Fin 5 → Fin m, Function.Injective (P ∘ e) ∧
      ∀ i, e i ∈ S ∧ (S.filter (· < e i)).card < 5 := by
  push Not at high
  obtain ⟨x,hx,y,hy,rx,ry,hgt⟩ := high
  obtain ⟨e,hm,mem,pos⟩ := prefix_order S hl
  have one (i j : Fin 5) (hij : i < j) : P (e i) ≠ P (e j) := by
    have hi : e i ≤ x := early_value (mem _) (by rw [pos]; omega) hx
    have hj : e j ≤ y := early_value (mem _) (by rw [pos]; omega) hy
    exact clash v P hnn hp (hm hij).ne (by linarith [hanti hi,hanti hj])
  refine ⟨e,?_,fun i => ⟨mem _,by rw [pos];omega⟩⟩
  intro i j eq
  rcases lt_trichotomy i j with l|l|l
  · exact (one i j l eq).elim
  · exact l
  · exact (one j i l eq.symm).elim

/- With five left from six, any critical two awards hit a top-five survivor. -/

private theorem six_five {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 6)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ i, bundle v P i = 1)
    (hcap : ∀ g, v g < 4/5)
    (hpair : ∀ hm : 7 ≤ m, v ⟨5, by omega⟩ + v ⟨6, by omega⟩ < 4/5)
    (S : Finset (Fin m)) (htot : 26/5 ≤ ∑ g ∈ S, v g) :
    ∃ W : Fin 5 → Finset (Fin m), (∀ i, W i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ (∀ i, 4/5 ≤ ∑ g ∈ W i, v g) ∧
      ((∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → v x + v y ≤ 6/5) ∨ (∀ i j, i ≠ j →
        ∃ g, (g ∈ W i ∨ g ∈ W j) ∧ (S.filter (· < g)).card < 5)) := by
  obtain ⟨W,sub,dis,good,r,hr,hsub⟩ := after_one (by decide) v P hnn hanti hp hcap hpair S
    (by norm_num;linarith)
  refine ⟨W,sub,dis,good,?_⟩
  apply or_iff_not_imp_left.mpr
  intro h
  have hl : 5 ≤ S.card := total_size v hcap 4 (by norm_num;linarith)
  obtain ⟨e,inj,he⟩ := top_five_distinct v P hnn hanti hp S hl h
  intro i j ne
  obtain ⟨k,hi|hj⟩ := hit_image (P ∘ e) inj (hr.ne ne)
  · exact ⟨e k,Or.inl (hsub i (mem_filter.mpr ⟨(he k).1,hi⟩)),(he k).2⟩
  · exact ⟨e k,Or.inr (hsub j (mem_filter.mpr ⟨(he k).1,hj⟩)),(he k).2⟩

private theorem local_six_cut {m : ℕ} (w : Fin 6 → Fin m → ℝ) (P : Fin 6 → Fin m → Fin 6)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 7 ≤ m) (i : Fin 6), w i ⟨5, by omega⟩ + w i ⟨6, by omega⟩ < 4/5)
    (hm : 7 ≤ m) (A : Finset (Fin 6)) (S : Finset (Fin m)) (hne : A.Nonempty) (hd : A.card ≤ 5)
    (htot : ∀ i ∈ A, (A.card:ℝ)*(4/5)+6/5 ≤ ∑ g ∈ S, w i g)
    (h46 : (∀ i, ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 5 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5))
    (h47 : (∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a ∈ S,
      3 ≤ (S.filter (· < x)).card → x < y → y < z → z < a → w i x + w i y + w i z + w i a ≤ 2))
    (weak : A.card = 3 → (∀ i ∈ A, ∀ x ∈ S, ∀ y ∈ S,
       3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5)) :
    ∃ d ∈ A, ∃ W : Fin 6 → Finset (Fin m), (∀ i ∈ A, W i ⊆ S) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ W i, w d g) ∧
      (A.card = 4 → ∀ i ∈ A, ∃ g ∈ W i, (S.filter (· < g)).card < 5) ∧
      (A.card = 5 → (∀ i ∈ A, ∀ x ∈ S, ∀ y ∈ S,
       3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5) ∨
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ g, (g ∈ W i ∨ g ∈ W j) ∧
          (S.filter (· < g)).card < 5)) := by
  classical
  let safe (i : Fin 6) : Prop := ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5
  obtain ⟨d,da,all⟩ : ∃ d ∈ A, safe d → ∀ i ∈ A, safe i := by
    by_cases h : ∀ i ∈ A, safe i
    · obtain ⟨d,da⟩ := hne
      exact ⟨d,da,fun _ => h⟩
    · push Not at h
      obtain ⟨d,da,bad⟩ := h
      exact ⟨d,da,fun h => (bad h).elim⟩
  refine ⟨d,da,?_⟩
  have relabel {k : ℕ} (hk : A.card = k) (C : Fin k → Finset (Fin m))
      (hs : ∀ i, C i ⊆ S) (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
      (hv : ∀ i, (4/5:ℝ) ≤ ∑ g ∈ C i, w d g)
      (h4 : k = 4 → ∀ i, ∃ g ∈ C i, (S.filter (· < g)).card < 5)
      (h5 : k = 5 → safe d ∨ ∀ i j, i ≠ j → ∃ g, (g ∈ C i ∨ g ∈ C j) ∧
        (S.filter (· < g)).card < 5) :
      ∃ W : Fin 6 → Finset (Fin m), (∀ i ∈ A, W i ⊆ S) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ W i, w d g) ∧
      (A.card = 4 → ∀ i ∈ A, ∃ g ∈ W i, (S.filter (· < g)).card < 5) ∧
      (A.card = 5 → (∀ i ∈ A, ∀ x ∈ S, ∀ y ∈ S,
       3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5) ∨
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ g, (g ∈ W i ∨ g ∈ W j) ∧
          (S.filter (· < g)).card < 5)) := by
    let e := Finset.equivFinOfCardEq hk
    let f (i : Fin 6) := if h : i ∈ A then e ⟨i,h⟩ else e ⟨d,da⟩
    have inj : Set.InjOn f A := by
      intro i hi j hj eq
      simp only [f,dif_pos (show i ∈ A from hi),dif_pos (show j ∈ A from hj)] at eq
      exact congrArg Subtype.val (e.injective eq)
    refine ⟨fun i => C (f i),fun _ _ => hs _,?_,fun _ _ => hv _,
      fun h _ _ => h4 (hk.symm.trans h) _,?_⟩
    · exact fun i hi j hj ij => hdis _ _ (fun eq => ij (inj hi hj eq))
    · intro h
      rcases h5 (hk.symm.trans h) with hh|hh
      · exact Or.inl (all hh)
      · exact Or.inr fun i hi j hj ij => hh _ _ (fun eq => ij (inj hi hj eq))
  have hp' := card_pos.mpr hne
  have ht := htot d da
  rcases (show A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega)
    with h|h|h|h|h <;> rw [h] at ht <;> norm_num at ht
  · exact relabel h (fun _ => S) (fun _ => Subset.rfl)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun _ => by linarith) (by omega) (by omega)
  · obtain ⟨X,hxs,hx,hy⟩ := two_partition_greedy (w d) S (fun g _ => hnn d g)
      (fun g _ => hlt d g) (by linarith)
    refine relabel h (fun i => if i = 0 then X else S \ X) ?_ ?_ ?_ (by omega) (by omega)
    · intro i
      split
      · exact hxs
      · exact sdiff_subset
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact disjoint_sdiff
      · exact sdiff_disjoint
    · intro i
      split
      · exact hx
      · exact hy
  · obtain ⟨C,sub,dis,val⟩ := six_three (w d) S (hnn d) (hanti d) (hlt d)
      (weak h d da) (by linarith)
    exact relabel h C sub dis val (by omega) (by omega)
  · obtain ⟨C,sub,dis,val,prop⟩ := six_four (w d) S (hnn d) (hanti d) (hlt d)
      hm (hpair hm d) (h46 d) (h47 d) (by linarith)
    exact relabel h C sub dis val (fun _ => prop) (by omega)
  · obtain ⟨C,sub,dis,val,prop⟩ := six_five (w d) (P d) (hnn d) (hanti d) (hp d)
      (hlt d) (fun h => hpair h d) S (by linarith)
    exact relabel h C sub dis val (by omega) (fun _ => prop)

private theorem divide_six {m : ℕ} (w : Fin 6 → Fin m → ℝ) (P : Fin 6 → Fin m → Fin 6)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 7 ≤ m) (i : Fin 6), w i ⟨5, by omega⟩ + w i ⟨6, by omega⟩ < 4/5)
    (hm : 7 ≤ m) (A : Finset (Fin 6)) (S : Finset (Fin m)) :
    ∀ (_hd : A.card ≤ 5)
    (_htot : ∀ i ∈ A, (A.card:ℝ)*(4/5)+6/5 ≤ ∑ g ∈ S, w i g)
    (_h46 : (∀ i, ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 5 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5))
    (_h47 : (∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a ∈ S,
      3 ≤ (S.filter (· < x)).card → x < y → y < z → z < a → w i x + w i y + w i z + w i a ≤ 2))
    (_weak : A.card = 3 → (∀ i ∈ A, ∀ x ∈ S, ∀ y ∈ S,
       3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5)),
    ∃ b : Fin m → Fin 6, ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (fun g => b g = i), w i g := by
  classical
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    intro hd htot h46 h47 weak
    by_cases hA : A.Nonempty
    · obtain ⟨d,da,B,sub,dis,good,h4,h5⟩ := local_six_cut w P hnn hanti hp hlt hpair hm A S
        hA hd htot h46 h47 weak
      let r := fun i j : Fin 6 => (4/5:ℝ) ≤ ∑ g ∈ B j, w i g
      obtain ⟨M, hM, hne, f, inj, ok, cheap⟩ := select_team A r d da good
      let X := fun i => B (f i)
      have xs : ∀ i ∈ M, X i ⊆ S := fun i hi => sub _ (ok i hi).1
      have xd : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j) := by
        intro i hi j hj hij
        exact dis _ (ok i hi).1 _ (ok j hj).1 (fun h => hij (inj hi hj h))
      obtain ⟨j,hj⟩ := hne
      have lt : A \ M ⊂ A :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hM hj))).2 hj⟩
      let T := S \ M.biUnion X
      have ts : T ⊆ S := sdiff_subset
      have guard : (A \ M).card = 3 → (∀ i ∈ A \ M, ∀ x ∈ T, ∀ y ∈ T,
       3 ≤ (T.filter (· < x)).card → 4 ≤ (T.filter (· < y)).card → w i x + w i y ≤ 6/5) := by
        intro heq i hi
        have e := card_sdiff_add_card_eq_card hM
        have lt' := card_lt_card lt
        have via (g) (hg : g ∈ M.biUnion X) (lo : (S.filter (· < g)).card < 5) :
            ∀ x ∈ T, ∀ y ∈ T,
      3 ≤ (T.filter (· < x)).card → 4 ≤ (T.filter (· < y)).card → w i x + w i y ≤ 6/5 := by
          obtain ⟨l,hl,gl⟩ := mem_biUnion.mp hg
          exact take_early (w i) S T ts (h46 i) g (xs l hl gl)
            (fun h => (mem_sdiff.mp h).2 hg) lo
        rcases (show A.card = 4 ∨ A.card = 5 by omega) with ha|ha
        · obtain ⟨g,hg,lo⟩ := h4 ha _ (ok j hj).1
          exact via g (mem_biUnion.mpr ⟨j,hj,hg⟩) lo
        · rcases h5 ha with safe|some
          · intro x hx y hy rx ry
            exact safe i (mem_sdiff.mp hi).1 x (ts hx) y (ts hy)
              (rx.trans (rank_le ts le_rfl)) (ry.trans (rank_le ts le_rfl))
          · obtain ⟨l,hl,ne⟩ := exists_mem_ne (show 1 < M.card by omega) j
            obtain ⟨g,hg,lo⟩ := some _ (ok l hl).1 _ (ok j hj).1 (fun eq => ne (inj hl hj eq))
            rcases hg with gl|gj
            · exact via g (mem_biUnion.mpr ⟨l,hl,gl⟩) lo
            · exact via g (mem_biUnion.mpr ⟨j,hj,gj⟩) lo
      obtain ⟨a, ha⟩ := ih (A \ M) lt T ((card_le_card sdiff_subset).trans hd) (fun i hi =>
        remaining_value A M hM S X (w i) xs xd
          (fun j hj => lt_of_not_ge (cheap i hi j hj)) (htot i (mem_sdiff.mp hi).1))
        (fun i x hx y hy rx ry => h46 i x (ts hx) y (ts hy)
          (rx.trans (rank_le ts le_rfl)) (ry.trans (rank_le ts le_rfl)))
        (fun i x hx y hy z hz t ht rx => h47 i x (ts hx) y (ts hy) z (ts hz) t (ts ht)
          (rx.trans (rank_le ts le_rfl))) guard
      exact join_alloc A M S X w hnn xs xd (fun i hi => (ok i hi).2) a ha
    · exact ⟨fun _ => 0, fun i hi => (hA ⟨i,hi⟩).elim⟩

/- To protect a dangerous prefix at six agents, move at most one item
out of the fifth reference piece and trim a compensating amount. -/

private theorem swap_one {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 6)
    (hp : ∀ i, bundle v P i = 1) (x : Fin m) (b : Fin 6) (hne : P x ≠ b)
    (T : Finset (Fin m)) (ht : ∀ t ∈ T, P t = b)
    (hlo : v x - 1/5 ≤ ∑ g ∈ T, v g) (hhi : ∑ g ∈ T, v g ≤ v x + 1/5) :
    ∃ W : Fin 6 → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i, 4/5 ≤ ∑ g ∈ W i, v g) ∧ x ∈ W b ∧
      ∀ g, g ≠ x → g ∉ T → g ∈ W (P g) := by
  let B (i) := univ.filter (fun g => P g = i)
  let W (i) := if i = P x then (B i).erase x ∪ T
    else if i = b then insert x (B i \ T) else B i
  have hb (i) : ∑ g ∈ B i, v g = 1 := hp i
  have sub : T ⊆ B b := fun t ht' => mem_filter.mpr ⟨mem_univ _,ht t ht'⟩
  have hx : x ∈ B (P x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have xfree : x ∉ B b := by simp [B,hne]
  refine ⟨W,?_,?_,?_,?_⟩
  · intro i j ne
    refine disjoint_left.mpr ?_
    intro y hi hj
    have hy : y ∈ T → P y = b := ht y
    unfold W at hi hj
    split_ifs at hi hj <;> simp [B] at hi hj <;> grind
  · intro i
    by_cases hi : i = P x
    · subst i
      have dis : Disjoint ((B (P x)).erase x) T := by
        refine disjoint_left.mpr ?_
        intro z hz hzt
        exact hne (((mem_filter.mp (mem_erase.mp hz).2).2).symm.trans (ht z hzt))
      simp only [W,if_pos rfl,sum_union dis]
      linarith [sum_erase_add (B (P x)) v hx,hb (P x)]
    by_cases hi' : i = b
    · subst i
      have nf : x ∉ B b \ T := fun h => xfree (mem_sdiff.mp h).1
      simp only [W,if_neg hi,if_true,sum_insert nf]
      linarith [sum_sdiff sub (f := v),hb b]
    simp only [W,if_neg hi,if_neg hi',hb]
    norm_num
  · simp [W,hne.symm]
  · intro g hg hf
    unfold W
    split_ifs <;> simp [B,hg,hf]

private theorem triple_clash {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 6)
    (hnn : ∀ g, 0 ≤ v g) (hp : ∀ i, bundle v P i = 1)
    {a x y : Fin m} (ha : a ≠ x) (hb : a ≠ y) (ne : x ≠ y)
    (px : P x = P a) (py : P y = P a) (large : 1 < v a + v x + v y) : False := by
  have sub : ({a,x,y} : Finset (Fin m)) ⊆ univ.filter (fun g => P g = P a) := by
    intro z hz; simp at hz ⊢; rcases hz with rfl|rfl|rfl <;> first | rfl | assumption
  have h := sum_le_sum_of_subset_of_nonneg sub (f := v) (fun g _ _ => hnn g)
  rw [sum_insert (by simp [ha,hb]),sum_pair ne] at h
  have q := hp (P a)
  unfold bundle at q
  linarith

private theorem first_five {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 6)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ i, bundle v P i = 1)
    (hm : 7 ≤ m) (high : 6/5 < v ⟨3,by omega⟩+v ⟨4,by omega⟩) :
    let e := fun i : Fin 5 => (⟨i.val,by omega⟩ : Fin m)
    Function.Injective (P ∘ e) := by
  intro e
  have one (i j : Fin 5) (hij : i < j) : P (e i) ≠ P (e j) := by
    have hi : e i ≤ (⟨3,by omega⟩:Fin m) := by change i.val ≤ 3;omega
    have hj : e j ≤ (⟨4,by omega⟩:Fin m) := by change j.val ≤ 4;omega
    exact clash v P hnn hp (show e i < e j from hij).ne (by linarith [hanti hi,hanti hj])
  intro i j eq
  rcases lt_trichotomy i j with l|l|l
  · exact (one i j l eq).elim
  · exact l
  · exact (one j i l eq.symm).elim

private theorem reserve_piece {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 6)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ i, bundle v P i = 1)
    (hcap : ∀ x, v x < 4/5) (hm : 7 ≤ m)
    (hpair : v ⟨5,by omega⟩+v ⟨6,by omega⟩ < 4/5)
    (q : Fin m) (hq : 5 ≤ q.val)
    (hs : 5 < q.val → ∃ y, q < y ∧ 2 < v ⟨3,by omega⟩+v ⟨4,by omega⟩+v q+v y)
    (b : Fin 6) (hb : ∀ t : Fin m, t.val < 5 → P t ≠ b)
    (last : ∀ y : Fin m, 4 < y.val → 1 < v ⟨3,by omega⟩ + v y →
      P y ≠ P ⟨4,by omega⟩ → P y = b)
    (x : Fin m) (hx : 5 ≤ x.val) (hxq : x ≤ q) (px : P x = P ⟨4,by omega⟩) :
    ∃ T : Finset (Fin m), (∀ t ∈ T, P t = b) ∧ (∀ t ∈ T, q < t) ∧
      v x-1/5 ≤ ∑ g ∈ T, v g ∧ ∑ g ∈ T, v g ≤ v x+1/5 := by
  let a : Fin m := ⟨4,by omega⟩
  let d : Fin m := ⟨3,by omega⟩
  have ax : a < x := by change 4 < x.val;omega
  have cup : v a+v x ≤ 1 := le_of_not_gt fun h =>
    clash v P hnn hp ax.ne h px.symm
  have small : v x ≤ 1/2 := by linarith [hanti ax.le]
  by_cases q5 : 5 < q.val
  · obtain ⟨y,hy,hval⟩ := hs q5
    change 2 < v d+v a+v q+v y at hval
    have ly : 1 < v d+v y := by linarith [hanti hxq]
    have xy : x < y := lt_of_le_of_lt hxq hy
    have ny : P y ≠ P a := by
      intro py
      exact triple_clash v P hnn hp ax.ne (lt_trans ax xy).ne xy.ne px py
        (by linarith [hanti hxq,hcap d])
    have py := last y (by omega) ly ny
    have le1 := hanti (show (⟨5,by omega⟩:Fin m) ≤ x from hx)
    have le2 := hanti (show (⟨6,by omega⟩:Fin m) ≤ q from q5)
    have hdiff : v x-v y ≤ 1/5 := by linarith [hcap d]
    exact ⟨{y},by simpa using py,by simpa using hy,
      by rw [sum_singleton];linarith,by rw [sum_singleton];linarith [hanti xy.le]⟩
  have gq : q.val = 5 := by omega
  have xb : P x ≠ b := px ▸ hb a (by simp [a])
  have qx : q = x := by omega
  let S := univ.filter (fun t => P t = b)
  have past (y) (hy : y ∈ S) : q < y := by
    have he := (mem_filter.mp hy).2
    by_contra! hle
    by_cases h : y.val < 5
    · exact hb y h he
    · have ye : y = x := by omega
      exact xb (ye ▸ he)
  by_cases lo : v x ≤ 1/5
  · exact ⟨∅,by simp,by simp,by rw [sum_empty];linarith,by rw [sum_empty];linarith [hnn x]⟩
  have tot : ∑ t ∈ S, v t = 1 := hp b
  obtain ⟨T,hT,hl,hu⟩ := trim v S (v x-1/5) (v x+1/5) (by linarith) (by linarith)
    (by linarith) (fun t ht => by linarith [hanti (le_trans hxq (past t ht).le)])
  exact ⟨T,fun t ht => (mem_filter.mp (hT ht)).2,fun t ht => past t (hT ht),hl,hu⟩

private theorem protect_prefix {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 6)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ i, bundle v P i = 1)
    (hcap : ∀ x, v x < 4/5) (hm : 7 ≤ m)
    (hpair : v ⟨5,by omega⟩+v ⟨6,by omega⟩ < 4/5)
    (q : Fin m) (hq : 5 ≤ q.val)
    (high : 6/5 < v ⟨3,by omega⟩+v ⟨4,by omega⟩)
    (long : 1 < v ⟨3,by omega⟩+v q)
    (two : 1 < v ⟨4,by omega⟩+2*v q)
    (hs : 5 < q.val → ∃ y, q < y ∧ 2 < v ⟨3,by omega⟩+v ⟨4,by omega⟩+v q+v y) :
    ∃ W : Fin 6 → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i, 4/5 ≤ ∑ g ∈ W i, v g) ∧
      ∃ b, (∀ j, j ≠ b → ∃ g ∈ W j, g.val < 5) ∧
        ∀ x : Fin m, 5 ≤ x.val → x ≤ q → x ∈ W b := by
  let e := fun i : Fin 5 => (⟨i.val,by omega⟩ : Fin m)
  let a : Fin m := ⟨4,by omega⟩
  let d : Fin m := ⟨3,by omega⟩
  have hinj : Function.Injective (P ∘ e) := first_five v P hnn hanti hp hm high
  obtain ⟨b,_,hnb⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image (P ∘ e)).card < (univ : Finset (Fin 6)).card by
      rw [card_image_of_injective _ hinj];simp)
  have hb (t : Fin m) (ht : t.val < 5) : P t ≠ b :=
    fun eq => hnb (mem_image.mpr ⟨⟨t.val,ht⟩,mem_univ _,eq⟩)
  have meet (j : Fin 6) (hj : j ≠ b) : ∃ t : Fin m, t.val < 5 ∧ P t = j := by
    obtain ⟨i,hi|hi⟩ := hit_image (P ∘ e) hinj hj
    · exact ⟨e i,i.isLt,hi⟩
    · exact (hb (e i) i.isLt hi).elim
  have last (y : Fin m) (hy : 4 < y.val) (hdy : 1 < v d+v y) (ne : P y ≠ P a) : P y = b := by
    by_contra nb
    obtain ⟨t,ht,eq⟩ := meet _ nb
    by_cases ta : t = a
    · exact ne (ta ▸ eq.symm)
    have td : t ≤ d := by simp [a,Fin.ext_iff] at ta;change t.val ≤ 3;omega
    exact clash v P hnn hp (show t ≠ y by omega) (by linarith [hanti td]) eq
  have tail (x : Fin m) (hx : 5 ≤ x.val) (hxq : x ≤ q) (ne : P x ≠ P a) : P x = b :=
    last x hx (lt_of_lt_of_le long (add_le_add le_rfl (hanti hxq))) ne
  by_cases h : ∃ x : Fin m, 5 ≤ x.val ∧ x ≤ q ∧ P x = P a
  · obtain ⟨x,hx,hxq,px⟩ := h
    obtain ⟨T,ht,past,lo,hi⟩ := reserve_piece v P hnn hanti hp hcap hm hpair q hq hs b hb last x hx hxq px
    have nb : P x ≠ b := px ▸ hb a (by simp [a])
    obtain ⟨W,dis,val,xb,keep⟩ := swap_one v P hp x b nb T ht lo hi
    refine ⟨W,dis,val,b,?_,?_⟩
    · intro j hj
      obtain ⟨t,htt,rfl⟩ := meet j hj
      exact ⟨t,keep t (by omega) (fun h => hj (ht t h)),htt⟩
    · intro y hy hyq
      by_cases yx : y = x
      · exact yx.symm ▸ xb
      have ny : P y ≠ P a := by
        intro py
        have ax : a < x := by change 4 < x.val;omega
        have ay : a < y := by change 4 < y.val;omega
        exact triple_clash v P hnn hp ax.ne ay.ne (Ne.symm yx) px py
          (by change 1 < v a + 2*v q at two; linarith [hanti hxq,hanti hyq])
      have py := tail y hy hyq ny
      rw [← py]
      exact keep y yx (fun h => (past y h).not_ge hyq)
  · push Not at h
    refine ⟨fun i => univ.filter (fun g => P g = i),?_,?_,b,?_,?_⟩
    · intro i j ne
      exact disjoint_left.mpr fun _ hi hj =>
        ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    · intro i
      change 4/5 ≤ bundle v P i
      rw [hp];norm_num
    · intro j hj
      obtain ⟨t,ht,eq⟩ := meet j hj
      exact ⟨t,mem_filter.mpr ⟨mem_univ _,eq⟩,ht⟩
    · intro x hx hxq
      exact mem_filter.mpr ⟨mem_univ _,tail x hx hxq (h x hx hxq)⟩

/- In one-based ranks, danger at j at least six means that 4, 5, j and
some later good together exceed two. Choose the latest such danger across
all agents. The extra fallback at rank six controls the separate two-item
bound. The resulting inequalities hold for every agent at the same time. -/

private theorem first_six {m : ℕ} (w : Fin 6 → Fin m → ℝ) (P : Fin 6 → Fin m → Fin 6)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 7 ≤ m) (i : Fin 6), w i ⟨5, by omega⟩ + w i ⟨6, by omega⟩ < 4/5)
    (hm : 7 ≤ m) :
    ∃ (d : Fin 6) (W : Fin 6 → Finset (Fin m)),
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i, 4/5 ≤ ∑ g ∈ W i, w d g) ∧
      (∀ S : Finset (Fin m), (∃ j, Disjoint S (W j)) →
        (∀ i, ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 5 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5) ∧
        (∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a ∈ S,
      3 ≤ (S.filter (· < x)).card → x < y → y < z → z < a → w i x + w i y + w i z + w i a ≤ 2) ∧
        ((∃ j k, j ≠ k ∧ Disjoint S (W j) ∧ Disjoint S (W k)) →
        (∀ i, ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5))) := by
  classical
  let a : Fin m := ⟨3,by omega⟩
  let b : Fin m := ⟨4,by omega⟩
  let c : Fin m := ⟨5,by omega⟩
  let e : Fin m := ⟨6,by omega⟩
  have pair (i) : w i c + w i e < 4/5 := hpair hm i
  have small (i) : w i e < 2/5 := by
    linarith [pair i,hanti i (show c ≤ e by simp [c,e])]
  have shift (S : Finset (Fin m)) (x : Fin m) (_hx : x ∈ S)
      (r : 3 ≤ (S.filter (· < x)).card) : a ≤ x := r.trans (rank_value _)
  have after (S : Finset (Fin m)) (g : Fin m) (ng : g ∉ S) (lg : g.val < 6) :
      (∀ i, ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 5 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5) := by
    intro i x _ y hy _ ry
    have t := (rank_strict (subset_univ S) (mem_univ g) ng hy
      ((rank_value g).trans (show g.val ≤ (S.filter (· < y)).card by omega))).trans_le (rank_value y)
    have ey : e ≤ y := by change 6 ≤ y.val; omega
    linarith [hlt i x,small i,hanti i ey]
  let hazard (i : Fin 6) (q : Fin m) : Prop :=
    5 ≤ q.val ∧ ((q = c ∧ 6/5 < w i a + w i b ∧ 2/5 < w i c) ∨
      ∃ y, q < y ∧ 2 < w i a + w i b + w i q + w i y)
  let T := univ.filter fun q => ∃ i, hazard i q
  by_cases ht : T.Nonempty
  · obtain ⟨q,hq,maxi⟩ := exists_max_image T Fin.val ht
    obtain ⟨d,hq5,hq'⟩ := (mem_filter.mp hq).2
    have trig : 6/5 < w d a + w d b ∧ 1 < w d a + w d q ∧ 1 < w d b + 2*w d q ∧
        (5 < q.val → ∃ y, q < y ∧ 2 < w d a + w d b + w d q + w d y) := by
      have ab := hanti d (show a ≤ b by simp [a,b])
      rcases hq' with ⟨rfl,ra,rb⟩|⟨y,hy,hh⟩
      · have hb := hlt d b
        have ha := hlt d a
        refine ⟨ra,by linarith,by linarith,?_⟩
        simp [c]
      · have cq : c ≤ q := hq5
        have ey : e ≤ y := by change 6 ≤ y.val;omega
        have lo := hanti d cq
        have up := hanti d ey
        have pq := pair d
        have qy := hanti d hy.le
        exact ⟨by linarith,by linarith,by linarith [hlt d a],fun _ => ⟨y,hy,hh⟩⟩
    obtain ⟨W,dis,good,B,early,all⟩ := protect_prefix (w d) (P d) (hnn d) (hanti d)
      (hp d) (hlt d) hm (hpair hm d) q hq5 trig.1 trig.2.1 trig.2.2.1 trig.2.2.2
    have any (j) : ∃ g ∈ W j, g.val < 6 := by
      by_cases jb : j = B
      · exact ⟨c,jb.symm ▸ all c le_rfl hq5,by simp [c]⟩
      obtain ⟨g,hg,lg⟩ := early j jb
      exact ⟨g,hg,by omega⟩
    refine ⟨d,W,dis,good,?_⟩
    intro S gone
    obtain ⟨j,hj⟩ := gone
    obtain ⟨g,hg,lg⟩ := any j
    refine ⟨after S g (disjoint_right.mp hj hg) lg,?_,?_⟩
    · intro i x hx y hy z hz t _ rx xy yz zt
      have ax := shift S x hx rx
      have by' : b ≤ y := by change 4 ≤ y.val; change 3 ≤ x.val at ax; omega
      have sz : 5 ≤ z.val := by change 4 ≤ y.val at by';omega
      by_cases jb : j = B
      · by_contra! high
        have bad : z ∈ T := mem_filter.mpr ⟨mem_univ _,i,sz,Or.inr
          ⟨t,zt,by linarith [hanti i ax,hanti i by']⟩⟩
        exact disjoint_left.mp hj hz (jb.symm ▸ all z sz (maxi z bad))
      · obtain ⟨u,hu,lu⟩ := early j jb
        have ry : 4 ≤ (S.filter (· < y)).card := by
          have ss : S.filter (· < x) ⊂ S.filter (· < y) := by
            refine ⟨fun v h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 xy⟩,
              fun fail => (lt_irrefl x) (mem_filter.mp (fail (mem_filter.mpr ⟨hx,xy⟩))).2⟩
          have hh := card_lt_card ss
          omega
        have ls := (rank_strict (subset_univ S) (mem_univ u) (disjoint_right.mp hj hu) hy
          ((rank_value u).trans (show u.val ≤ (S.filter (· < y)).card by omega))).trans_le (rank_value y)
        have cy : c ≤ y := by change 5 ≤ y.val;omega
        have ez : e ≤ z := by change 6 ≤ z.val;omega
        linarith [hlt i x, pair i, small i,hanti i cy,hanti i ez,hanti i (le_trans ez zt.le)]
    · rintro ⟨k,l,ne,hk,hl⟩
      have finish (s t : Fin 6) (nst : s ≠ t) (nt : t ≠ B)
          (ds : Disjoint S (W s)) (dt : Disjoint S (W t)) :
          (∀ i, ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 4 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5) := by
        obtain ⟨u,hu,lu⟩ := any s
        obtain ⟨v,hv,lv⟩ := early t nt
        have uv : v ≠ u := fun eq => disjoint_left.mp (dis s t nst) hu (eq ▸ hv)
        have sub : S ⊆ univ.erase u := fun _ h =>
          mem_erase.mpr ⟨fun eq => disjoint_left.mp ds h (eq.symm ▸ hu),mem_univ _⟩
        intro i
        exact take_early (w i) _ S sub (after (univ.erase u) u (notMem_erase _ _) lu i)
          v (mem_erase.mpr ⟨uv,mem_univ _⟩) (disjoint_right.mp dt hv)
          (lt_of_le_of_lt (rank_value v) lv)
      by_cases lb : l = B
      · exact finish l k ne.symm (by simpa [lb] using ne) hl hk
      · exact finish k l ne lb hk hl

  · have safe (i) (q) (h : hazard i q) : False :=
      ht ⟨q,mem_filter.mpr ⟨mem_univ _,i,h⟩⟩
    have guard (S : Finset (Fin m)) :
        (∀ i, ∀ x ∈ S, ∀ y ∈ S,
      3 ≤ (S.filter (· < x)).card → 5 ≤ (S.filter (· < y)).card → w i x + w i y ≤ 6/5) := by
      intro i x hx y _ rx ry
      have ax := shift S x hx rx
      have cy : c ≤ y := ry.trans (rank_value y)
      have by' : b ≤ y := le_trans (show b ≤ c by simp [b,c]) cy
      by_contra! high
      exact safe i c ⟨le_rfl,Or.inl ⟨rfl,by linarith [hanti i ax,hanti i by'],
        by linarith [hlt i x,hanti i cy]⟩⟩
    have guard' (S : Finset (Fin m)) :
        (∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a ∈ S,
      3 ≤ (S.filter (· < x)).card → x < y → y < z → z < a → w i x + w i y + w i z + w i a ≤ 2) := by
      intro i x hx y _ z _ t _ rx xy yz zt
      have ax := shift S x hx rx
      have by' : b ≤ y := by change 4 ≤ y.val;change 3 ≤ x.val at ax;omega
      have sz : 5 ≤ z.val := by change 4 ≤ y.val at by';omega
      by_contra! high
      exact safe i z ⟨sz,Or.inr ⟨t,zt,by linarith [hanti i ax,hanti i by']⟩⟩
    obtain ⟨d,hd⟩ : ∃ d : Fin 6, (∃ i, 6/5 < w i a + w i b) → 6/5 < w d a + w d b := by
      by_cases h : ∃ i, 6/5 < w i a + w i b
      · obtain ⟨d,hd⟩ := h
        exact ⟨d,fun _ => hd⟩
      · exact ⟨0,fun bad => (h bad).elim⟩
    let W := fun j => univ.filter fun g => P d g = j
    refine ⟨d,W,?_,?_,fun S _ => ⟨guard S,guard' S,?_⟩⟩
    · intro i j ne
      exact disjoint_left.mpr fun _ hi hj =>
        ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    · intro i
      change 4/5 ≤ bundle (w d) (P d) i
      rw [hp];norm_num
    · rintro ⟨j,k,ne,hj,hk⟩ i x hx y hy rx ry
      by_contra! high
      have ax := shift S x hx rx
      have by' : b ≤ y := ry.trans (rank_value y)
      have h := hd ⟨i,by linarith [hanti i ax,hanti i by']⟩
      let f := fun r : Fin 5 => (⟨r.val,by omega⟩ : Fin m)
      have inj : Function.Injective (P d ∘ f) :=
        first_five _ _ (hnn d) (hanti d) (hp d) hm h
      obtain ⟨r,hr⟩ := hit_image (P d ∘ f) inj ne
      have nr : f r ∉ S := by
        intro rs
        rcases hr with he|he
        · exact disjoint_left.mp hj rs (mem_filter.mpr ⟨mem_univ _,he⟩)
        · exact disjoint_left.mp hk rs (mem_filter.mpr ⟨mem_univ _,he⟩)
      have lo := take_early (w i) univ S (subset_univ S) (guard univ i)
        (f r) (mem_univ _) nr (lt_of_le_of_lt (rank_value _) r.isLt)
      exact high.not_ge (lo x hx y hy rx ry)

/- The six-agent allocation. -/

theorem six {m : ℕ} (w : Fin 6 → Fin m → ℝ) (P : Fin 6 → Fin m → Fin 6)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 7 ≤ m) (i : Fin 6), w i ⟨5, by omega⟩ + w i ⟨6, by omega⟩ < 4/5) :
    ∃ a : Fin m → Fin 6, ∀ i, 4/5 ≤ bundle (w i) a i := by
  classical
  have total (i : Fin 6) : (∑ g, w i g) = 6 := by
    rw [← sum_fiberwise univ (P i) (w i)]
    change (∑ j, bundle (w i) (P i) j) = 6
    simp [hp]
  have hm : 7 ≤ m := by
    simpa using total_size (S := univ) (w 0) (hlt 0) 6 (by rw [total];norm_num)
  obtain ⟨d,B,dis,good,guards⟩ := first_six w P hnn hanti hp hlt hpair hm
  let r := fun i j : Fin 6 => (4/5:ℝ) ≤ ∑ g ∈ B j, w i g
  obtain ⟨M,hM,hne,f,inj,ok,cheap⟩ :=
    select_team univ r d (mem_univ _) (fun j _ => good j)
  let X := fun i => B (f i)
  have xs : ∀ i ∈ M, X i ⊆ univ := fun i _ => subset_univ _
  have xd : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j) :=
    fun i hi j hj ne => dis _ _ (fun eq => ne (inj hi hj eq))
  let T := univ \ M.biUnion X
  have absent (j) (hj : j ∈ M) : Disjoint T (B (f j)) :=
    disjoint_left.mpr fun _ hg ht => (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨j,hj,ht⟩)
  have card := card_sdiff_add_card_eq_card hM
  rw [card_univ,Fintype.card_fin] at card
  have hm' := card_pos.mpr hne
  obtain ⟨j,hj⟩ := hne
  obtain ⟨h46,h47,h45⟩ := guards T ⟨f j,absent j hj⟩
  have weak : (univ \ M).card = 3 → (∀ i ∈ univ \ M, ∀ x ∈ T, ∀ y ∈ T,
       3 ≤ (T.filter (· < x)).card → 4 ≤ (T.filter (· < y)).card → w i x + w i y ≤ 6/5) := by
    intro heq i _
    obtain ⟨l,hl,ne⟩ := exists_mem_ne (show 1 < M.card by omega) j
    exact h45 ⟨f l,f j,fun eq => ne (inj hl hj eq),absent l hl,absent j hj⟩ i
  obtain ⟨a,ha⟩ := divide_six w P hnn hanti hp hlt hpair hm (univ \ M) T (by omega)
    (fun i hi => remaining_value univ M hM univ X (w i) xs xd
      (fun k hk => lt_of_not_ge (cheap i hi k hk)) (by rw [total]; norm_num))
    h46 h47 weak
  obtain ⟨a',ha'⟩ := join_alloc univ M univ X w hnn xs xd
    (fun i hi => (ok i hi).2) a ha
  exact ⟨a',fun i => ha' i (mem_univ i)⟩

/- At five agents a simpler protected prefix suffices. -/

private theorem vulnerable_cover {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Fin 5)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ i, bundle v P i = 1)
    (hm : 6 ≤ m) (x : Fin m) (hx : 4 ≤ x.val) (hhigh : 1 < v ⟨3, by omega⟩ + v x)
    (j : Fin 5) : ∃ g, P g = j ∧ (g.val < 4 ∨ g = x) := by
  let G (i : Fin 5) : Fin m := if i.val < 4 then ⟨i.val,by omega⟩ else x
  have inj : Function.Injective (P ∘ G) := by
    have lt (i j : Fin 5) (hij : i < j) : P (G i) ≠ P (G j) := by
      have hi : i.val < 4 := by omega
      have vi : (G i).val = i.val := by simp [G, hi]
      have vij : G i ≠ G j := by
        by_cases hj : j.val < 4
        · have vj : (G j).val = j.val := by simp [G,hj]
          omega
        · have vj : G j = x := by simp [G,hj]
          omega
      have jx : G j ≤ x := by
        by_cases hj : j.val < 4
        · have vj : (G j).val = j.val := by simp [G,hj]
          omega
        · simp [G,hj]
      intro e
      have sub : ({G i,G j} : Finset (Fin m)) ⊆ univ.filter (fun g => P g = P (G j)) := by
        intro z hz; simp at hz ⊢; rcases hz with rfl|rfl <;> simp [e]
      have h := sum_le_sum_of_subset_of_nonneg sub (f := v) (fun g _ _ => hnn g)
      rw [sum_pair vij] at h
      have q := hp (P (G j))
      unfold bundle at q
      have p := hanti (show G i ≤ (⟨3,by omega⟩ : Fin m) by change (G i).val ≤ 3; omega)
      linarith [hanti jx]
    intro i j eq
    rcases lt_trichotomy i j with l|e|l
    · exact (lt i j l eq).elim
    · exact e
    · exact (lt j i l eq.symm).elim
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj j
  refine ⟨G i,hi,?_⟩
  by_cases h : i.val < 4 <;> simp [G,h]

private theorem first_divider {m : ℕ} (w : Fin 5 → Fin m → ℝ) (P : Fin 5 → Fin m → Fin 5)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1) (hm : 6 ≤ m) :
    ∃ d, ∀ (j : Fin 5) (i : Fin 5) (x : Fin m), 4 ≤ x.val → P d x ≠ j →
      (∀ g : Fin m, g.val < 4 → P d g ≠ j) → w i ⟨3, by omega⟩ + w i x ≤ 1 := by
  classical
  let T := univ.filter fun x : Fin m => 4 ≤ x.val ∧ ∃ i, 1 < w i ⟨3,by omega⟩ + w i x
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨0,?_⟩
    intro j i x hx _ _
    by_contra! ge
    have hxx : x ∈ T := mem_filter.mpr ⟨mem_univ _, hx, i, ge⟩
    simp [h] at hxx
  obtain ⟨y,hy,hymax⟩ := exists_max_image T Fin.val h
  obtain ⟨_,_,d,hd⟩ := mem_filter.mp hy
  refine ⟨d,?_⟩
  intro j i x hx hnot hprot
  by_contra! ge
  have hxx : x ∈ T := mem_filter.mpr ⟨mem_univ _,hx,i,ge⟩
  have gx := hanti d (show x ≤ y from hymax x hxx)
  obtain ⟨g,hg,hsmall|rfl⟩ := vulnerable_cover (w d) (P d) (hnn d) (hanti d) (hp d)
    hm x hx (by linarith) j
  · exact hprot g hsmall hg
  · exact hnot hg

private theorem cut_three_fill {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (htot : (17/5:ℝ) ≤ ∑ g ∈ S, v g) (d e : ℝ)
    (_hd : 0 ≤ d) (he : e + d ≤ 9/5) (hde : 4/5 + d ≤ e)
    (R : Finset (Fin m)) (W : Fin 3 → Finset (Fin m))
    (hsub : ∀ i, W i ⊆ S)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hcap : ∀ i, (∑ g ∈ W i, v g) ≤ if i = 2 then e else 4/5+d)
    (hR : ∀ x ∈ R, x ∈ S ∧ v x ≤ d ∧ ∀ i, x ∉ W i)
    (hcov : ∀ x ∈ S, x ∈ R ∨ ∃ i, x ∈ W i) :
    ∃ B : Fin 3 → Finset (Fin m), (∀ i, B i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
  classical
  induction R using Finset.induction_on generalizing W with
  | empty =>
    refine ⟨W, hsub, hdis, ?_⟩
    have hS : S = univ.biUnion W := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun hx => (hcov x hx).resolve_left (notMem_empty x),
        fun ⟨i, hi⟩ => hsub i hi⟩
    rw [hS, sum_biUnion (fun i _ j _ hij => hdis i j hij)] at htot
    rw [Fin.sum_univ_three] at htot
    have h0 := hcap 0
    have h1 := hcap 1
    have h2 := hcap 2
    rw [if_neg (by decide : (0 : Fin 3) ≠ 2)] at h0
    rw [if_neg (by decide : (1 : Fin 3) ≠ 2)] at h1
    rw [if_pos rfl] at h2
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> linarith
  | @insert x R hx ih =>
    by_cases hf : ∀ i, (4/5:ℝ) ≤ ∑ g ∈ W i, v g
    · exact ⟨W, hsub, hdis, hf⟩
    push Not at hf
    obtain ⟨k, hk⟩ := hf
    obtain ⟨hxs, hxd, hxw⟩ := hR x (mem_insert_self _ _)
    let U := fun i => if i = k then insert x (W i) else W i
    refine ih U ?_ ?_ ?_ ?_ ?_
    · intro i
      unfold U
      split
      · exact insert_subset hxs (hsub i)
      · exact hsub i
    · intro i j hij
      have h := hdis i j hij
      by_cases hi : i = k
      · have hj : j ≠ k := by exact fun h' => hij (hi.trans h'.symm)
        simp only [U, if_pos hi, if_neg hj]
        exact disjoint_insert_left.mpr ⟨hxw j, h⟩
      · by_cases hj : j = k
        · simp only [U, if_neg hi, if_pos hj]
          exact disjoint_insert_right.mpr ⟨hxw i, h⟩
        · simpa only [U, if_neg hi, if_neg hj] using h
    · intro i
      by_cases hi : i = k
      · subst i
        simp only [U, if_pos rfl, sum_insert (hxw k)]
        split <;> linarith
      · simpa only [U, if_neg hi] using hcap i
    · intro y hy
      obtain ⟨hys, hyd, hyw⟩ := hR y (mem_insert_of_mem hy)
      have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
      refine ⟨hys, hyd, fun i => ?_⟩
      unfold U
      split <;> simp [hyx, hyw]
    · intro y hy
      rcases hcov y hy with hy' | ⟨i, hi⟩
      · rcases mem_insert.mp hy' with rfl | h
        · exact Or.inr ⟨k, by simp [U]⟩
        · exact Or.inl h
      · right
        exact ⟨i, by unfold U; split <;> simp [hi]⟩

private theorem seed3 {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (hnn : ∀ g, 0 ≤ v g) (hcap : ∀ g, v g < 4/5)
    (htot : (17/5:ℝ) ≤ ∑ g ∈ S, v g)
    (a b c e f : Fin m)
    (ab : a ≠ b) (ac : a ≠ c) (ae : a ≠ e) (af : a ≠ f) (bc : b ≠ c)
    (be : b ≠ e) (bf : b ≠ f) (ce : c ≠ e) (cf : c ≠ f) (ef : e ≠ f)
    (d r : ℝ) (hd : 0 ≤ d) (hdr : d ≤ r) (hlim : r+d ≤ 1)
    (he : e ∈ S → v e ≤ d) (hf : f ∈ S → v f ≤ r)
    (htail : ∀ x ∈ S, x ≠ a → x ≠ b → x ≠ c → x ≠ e → x ≠ f → v x ≤ d) :
    ∃ B : Fin 3 → Finset (Fin m), (∀ i, B i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
  let P : Fin 3 → Finset (Fin m) := ![{a},{b,e},{c,f}]
  let R := S \ ({a,b,c,e,f} : Finset (Fin m))
  refine cut_three_fill v S htot d (4/5+r) hd (by linarith) (by linarith) R
    (fun i => S ∩ P i) (fun _ => inter_subset_left) ?_ ?_ ?_ ?_
  · intro i j hij
    apply Disjoint.mono (inter_subset_right : S ∩ P i ⊆ P i) inter_subset_right
    fin_cases i <;> fin_cases j <;>
      simp [P, Finset.disjoint_left] at hij ⊢ <;> grind
  · have cap (x y : Fin m) (ne : x ≠ y) (k : ℝ) (hk : 0 ≤ k)
        (hy : y ∈ S → v y ≤ k) : ∑ g ∈ S ∩ {x,y}, v g ≤ 4/5+k := by
      by_cases h : y ∈ S
      · have q := sum_le_sum_of_subset_of_nonneg
          (inter_subset_right : S ∩ {x,y} ⊆ ({x,y}:Finset (Fin m))) (f := v)
          (fun g _ _ => hnn g)
        rw [sum_pair ne] at q
        linarith [hy h, hcap x]
      · have sub : S ∩ {x,y} ⊆ ({x}:Finset (Fin m)) := by
          intro g hg; simp at hg ⊢; grind
        have q := sum_le_sum_of_subset_of_nonneg sub (f := v) (fun g _ _ => hnn g)
        rw [sum_singleton] at q
        linarith [hcap x]
    intro i
    fin_cases i <;> simp [P]
    · have q := sum_le_sum_of_subset_of_nonneg
        (inter_subset_right : S ∩ {a} ⊆ ({a}:Finset (Fin m))) (f := v)
        (fun g _ _ => hnn g)
      rw [sum_singleton] at q
      linarith [hcap a]
    · exact cap b e be d hd he
    · exact cap c f cf r (hd.trans hdr) hf
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    simp at hn
    refine ⟨hx,htail x hx hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2,?_⟩
    intro i
    fin_cases i <;> simp [P] <;> grind
  · intro x hx
    by_cases h : x ∈ ({a,b,c,e,f} : Finset (Fin m))
    · right
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,by simp [P,hx]⟩
      · exact ⟨1,by simp [P,hx]⟩
      · exact ⟨2,by simp [P,hx]⟩
      · exact ⟨1,by simp [P,hx]⟩
      · exact ⟨2,by simp [P,hx]⟩
    · exact Or.inl (mem_sdiff.mpr ⟨hx,h⟩)

private theorem cut_three {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v)
    (hcap : ∀ g, v g < 4/5)
    (hpair : ∀ hm : 6 ≤ m, v ⟨4, by omega⟩ + v ⟨5, by omega⟩ < 4/5)
    (hm : 6 ≤ m)
    (protect : ∀ (_hm : 6 ≤ m) (x : Fin m), 4 ≤ x.val → x ∈ S →
      (∀ g : Fin m, g.val < 4 → g ∈ S) → v ⟨3, by omega⟩ + v x ≤ 1)
    (htot : (17/5:ℝ) ≤ ∑ g ∈ S, v g) :
    ∃ B : Fin 3 → Finset (Fin m), (∀ i, B i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  let e : Fin m := ⟨3,by omega⟩
  let f : Fin m := ⟨4,by omega⟩
  let z : Fin m := ⟨5,by omega⟩
  have nab : a ≠ b := by simp [a,b,Fin.ext_iff]
  have nac : a ≠ c := by simp [a,c,Fin.ext_iff]
  have nae : a ≠ e := by simp [a,e,Fin.ext_iff]
  have naf : a ≠ f := by simp [a,f,Fin.ext_iff]
  have nbc : b ≠ c := by simp [b,c,Fin.ext_iff]
  have nbe : b ≠ e := by simp [b,e,Fin.ext_iff]
  have nbf : b ≠ f := by simp [b,f,Fin.ext_iff]
  have nce : c ≠ e := by simp [c,e,Fin.ext_iff]
  have ncf : c ≠ f := by simp [c,f,Fin.ext_iff]
  have nef : e ≠ f := by simp [e,f,Fin.ext_iff]
  have hv : v f + v z < 4/5 := hpair hm
  by_cases full : ∀ g : Fin m, g.val < 4 → g ∈ S
  · have bound : ∀ x : Fin m, 4 ≤ x.val → x ∈ S → v e + v x ≤ 1 :=
      fun x hx hy => protect hm x hx hy full
    refine seed3 v S hnn hcap htot a b c f e
      nab nac naf nae nbc nbf nbe ncf nce nef.symm
      (min (v f) (1-v e)) (v e)
      (le_min (hnn f) (by linarith [hcap e]))
      ((min_le_left _ _).trans (hanti (show e ≤ f by simp [e,f,Fin.le_def])))
      (by linarith [min_le_right (v f) (1-v e)])
      (fun h => le_min le_rfl (by linarith [bound f (by simp [f]) h])) (fun _ => le_rfl) ?_
    intro x hx xa xb xc xf xe
    have hi : 5 ≤ x.val := by
      simp [a,b,c,e,f,Fin.ext_iff] at xa xb xc xf xe
      omega
    exact le_min (hanti (show f ≤ x from Nat.le_trans (by decide : 4 ≤ 5) hi))
      (by linarith [bound x (by omega) hx])

  · push Not at full
    obtain ⟨g,hg,hmss⟩ := full
    have hg' : a = g ∨ b = g ∨ c = g ∨ e = g := by
      simp [a,b,c,e,Fin.ext_iff]
      omega
    rcases hg' with rfl|rfl|rfl|rfl
    · refine seed3 v S hnn hcap htot b c e a f
        nbc nbe nab.symm nbf nce nac.symm ncf nae.symm nef naf
        (v z) (v f) (hnn z) (hanti (show f ≤ z by simp [f,z,Fin.le_def])) (by linarith)
        (fun h => (hmss h).elim) (fun _ => le_rfl) ?_
      intro x _ n₁ n₂ n₃ n₄ n₅
      apply hanti
      simp [a,b,c,e,f,Fin.ext_iff] at n₁ n₂ n₃ n₄ n₅
      change 5 ≤ x.val
      omega
    · refine seed3 v S hnn hcap htot a c e b f
        nac nae nab naf nce nbc.symm ncf nbe.symm nef nbf
        (v z) (v f) (hnn z) (hanti (show f ≤ z by simp [f,z,Fin.le_def])) (by linarith)
        (fun h => (hmss h).elim) (fun _ => le_rfl) ?_
      intro x _ n₁ n₂ n₃ n₄ n₅
      apply hanti
      simp [a,b,c,e,f,Fin.ext_iff] at n₁ n₂ n₃ n₄ n₅
      change 5 ≤ x.val
      omega
    · refine seed3 v S hnn hcap htot a b e c f
        nab nae nac naf nbe nbc nbf nce.symm nef ncf
        (v z) (v f) (hnn z) (hanti (show f ≤ z by simp [f,z,Fin.le_def])) (by linarith)
        (fun h => (hmss h).elim) (fun _ => le_rfl) ?_
      intro x _ n₁ n₂ n₃ n₄ n₅
      apply hanti
      simp [a,b,c,e,f,Fin.ext_iff] at n₁ n₂ n₃ n₄ n₅
      change 5 ≤ x.val
      omega
    · refine seed3 v S hnn hcap htot a b c e f
        nab nac nae naf nbc nbe nbf nce ncf nef
        (v z) (v f) (hnn z) (hanti (show f ≤ z by simp [f,z,Fin.le_def])) (by linarith)
        (fun h => (hmss h).elim) (fun _ => le_rfl) ?_
      intro x _ n₁ n₂ n₃ n₄ n₅
      apply hanti
      simp [a,b,c,e,f,Fin.ext_iff] at n₁ n₂ n₃ n₄ n₅
      change 5 ≤ x.val
      omega

private theorem divider_cut {m : ℕ} (A : Finset (Fin 5)) (hne : A.Nonempty)
    (S : Finset (Fin m)) (v : Fin m → ℝ) (P : Fin m → Fin 5)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ k, bundle v P k = 1)
    (hlt : ∀ g, v g < 4/5)
    (hpair : ∀ hm : 6 ≤ m, v ⟨4, by omega⟩ + v ⟨5, by omega⟩ < 4/5)
    (hm : 6 ≤ m) (hhi : A.card ≤ 4)
    (protect : ∀ (_h : 6 ≤ m) (x : Fin m), 4 ≤ x.val → x ∈ S →
      (∀ g : Fin m, g.val < 4 → g ∈ S) → v ⟨3, by omega⟩ + v x ≤ 1)
    (htot : (A.card:ℝ)*(4/5)+5/5 ≤ ∑ g ∈ S, v g) :
    ∃ B : Fin 5 → Finset (Fin m), (∀ i ∈ A, B i ⊆ S) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
  have relabel {k : ℕ} (hk : A.card = k) (C : Fin k → Finset (Fin m))
      (hs : ∀ i, C i ⊆ S) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
      (hv : ∀ i, (4/5:ℝ) ≤ ∑ g ∈ C i, v g) :
      ∃ B : Fin 5 → Finset (Fin m), (∀ i ∈ A, B i ⊆ S) ∧
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)) ∧
        ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
    let e := Finset.equivFinOfCardEq hk
    refine ⟨fun i => if h : i ∈ A then C (e ⟨i, h⟩) else ∅, ?_, ?_, ?_⟩
    · intro i hi
      simp only [dif_pos hi]
      exact hs _
    · intro i hi j hj hij
      simp only [dif_pos hi, dif_pos hj]
      exact hd _ _ (fun h => hij (congrArg Subtype.val (e.injective h)))
    · intro i hi
      simp only [dif_pos hi]
      exact hv _
  have hlo := Finset.card_pos.mpr hne
  rcases (show A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 by omega) with h|h|h|h
  · rw [h] at htot
    exact relabel h (fun _ => S) (fun _ => Subset.rfl)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun _ => by norm_num at htot; linarith)
  · rw [h] at htot
    obtain ⟨X, hXS, hX, hrest⟩ := two_partition_greedy v S (fun g _ => hnn g)
      (fun g _ => hlt g) (by norm_num at htot; linarith)
    refine relabel h (fun i => if i = 0 then X else S \ X) ?_ ?_ ?_
    · intro i
      split
      · exact hXS
      · exact sdiff_subset
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact disjoint_sdiff
      · exact sdiff_disjoint
    · intro i
      split
      · exact hX
      · exact hrest
  · rw [h] at htot
    obtain ⟨C, hs, hd, hv⟩ := cut_three v S hnn hanti hlt hpair hm protect
      (by norm_num at htot; linarith)
    exact relabel h C hs hd hv
  · rw [h] at htot

    obtain ⟨C,hs,hd,hv,_⟩ := after_one (by decide) v P hnn hanti hp hlt hpair S (by norm_num at htot ⊢; linarith)
    exact relabel h C hs hd hv

/-- Each active agent still values the remaining goods at (4k+5)/5 or more. -/
private theorem divide {m : ℕ} (w : Fin 5 → Fin m → ℝ) (P : Fin 5 → Fin m → Fin 5)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 6 ≤ m) (i : Fin 5), w i ⟨4, by omega⟩ + w i ⟨5, by omega⟩ < 4/5)
    (A : Finset (Fin 5)) (S : Finset (Fin m))
    (htot : ∀ i ∈ A, (A.card:ℝ)*(4/5)+5/5 ≤ ∑ g ∈ S, w i g) :
    (hm : 6 ≤ m) → (hhi : A.card ≤ 4) →
    (protect : ∀ i (_h : 6 ≤ m) (x : Fin m), 4 ≤ x.val → x ∈ S →
      (∀ g : Fin m, g.val < 4 → g ∈ S) → w i ⟨3, by omega⟩ + w i x ≤ 1) →
    ∃ b : Fin m → Fin 5, ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (fun g => b g = i), w i g := by
  classical
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    intro hm hhi protect
    by_cases hA : A.Nonempty
    · obtain ⟨d, hd⟩ := hA
      obtain ⟨B, sub, dis, good⟩ := divider_cut A ⟨d,hd⟩ S (w d) (P d)
        (hnn d) (hanti d) (hp d) (hlt d) (fun h => hpair h d) hm hhi (protect d) (htot d hd)
      let r := fun i j : Fin 5 => (4/5:ℝ) ≤ ∑ g ∈ B j, w i g
      obtain ⟨M, hM, hne, f, inj, ok, cheap⟩ := select_team A r d hd good
      let X := fun i => B (f i)
      have xs : ∀ i ∈ M, X i ⊆ S := fun i hi => sub _ (ok i hi).1
      have xd : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j) := by
        intro i hi j hj hij
        exact dis _ (ok i hi).1 _ (ok j hj).1 (fun h => hij (inj hi hj h))
      have lt : A \ M ⊂ A := by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨j,hj⟩ := hne
        exact fun h => (mem_sdiff.mp (h (hM hj))).2 hj
      obtain ⟨a, ha⟩ := ih (A \ M) lt (S \ M.biUnion X) (fun i hi =>
        remaining_value A M hM S X (w i) xs xd
          (fun j hj => lt_of_not_ge (cheap i hi j hj)) (htot i (mem_sdiff.mp hi).1))
        hm ((card_le_card sdiff_subset).trans hhi)
        (fun i h x hx hmem hsmall => protect i h x hx (mem_sdiff.mp hmem).1
          (fun g hg => (mem_sdiff.mp (hsmall g hg)).1))
      exact join_alloc A M S X w hnn xs xd (fun i hi => (ok i hi).2) a ha
    · exact ⟨fun _ => 0, fun i hi => (hA ⟨i,hi⟩).elim⟩

theorem five {m : ℕ} (w : Fin 5 → Fin m → ℝ) (P : Fin 5 → Fin m → Fin 5)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 6 ≤ m) (i : Fin 5), w i ⟨4, by omega⟩ + w i ⟨5, by omega⟩ < 4/5) :
    ∃ a : Fin m → Fin 5, ∀ i, 4/5 ≤ bundle (w i) a i := by
  classical
  have total (i : Fin 5) : (∑ g, w i g) = 5 := by
    rw [← sum_fiberwise univ (P i) (w i)]
    change (∑ j, bundle (w i) (P i) j) = 5
    simp [hp]
  have hm : 6 ≤ m := by
    have h := sum_le_sum (s := univ) (fun g _ => (hlt 0 g).le)
    rw [total 0, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    by_contra! hlt'
    have le : (m:ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
    linarith
  obtain ⟨d,hd⟩ := first_divider w P hnn hanti hp hm
  let B (i : Fin 5) := univ.filter (fun g => P d g = i)
  let r (i j : Fin 5) := 4/5 ≤ ∑ g ∈ B j, w i g
  have good (j) (_ : j ∈ (univ : Finset (Fin 5))) : r d j := by
    change 4/5 ≤ bundle (w d) (P d) j
    rw [hp]; norm_num
  obtain ⟨M,hM,hne,f,inj,ok,cheap⟩ := select_team univ r d (mem_univ _) good
  let X := fun i => B (f i)
  have xs : ∀ i ∈ M, X i ⊆ univ := fun i _ => subset_univ _
  have xd : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ hg hk =>
      ne (inj hi hj ((mem_filter.mp hg).2.symm.trans (mem_filter.mp hk).2))
  have h4 : (univ \ M).card ≤ 4 := by
    have hpos := card_pos.mpr hne
    simp only [card_sdiff_of_subset hM,card_univ,Fintype.card_fin]; omega
  have hs (x : Fin m) (hx : x ∈ univ \ M.biUnion X) (j) (hj : j ∈ M) : P d x ≠ f j :=
    fun eq => (mem_sdiff.mp hx).2
      (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
  obtain ⟨j,hj⟩ := hne
  obtain ⟨a,ha⟩ := divide w P hnn hanti hp hlt hpair (univ \ M) (univ \ M.biUnion X)
    (fun i hi => remaining_value univ M hM univ X (w i) xs xd
      (fun k hk => lt_of_not_ge (cheap i hi k hk)) (by rw [total]; norm_num))
    hm h4 (fun i _ x hx hx' htop => hd (f j) i x hx (hs x hx' j hj)
      (fun g hg => hs g (htop g hg) j hj))
  obtain ⟨a',ha'⟩ := join_alloc univ M univ X w hnn xs xd
    (fun i hi => (ok i hi).2) a ha
  exact ⟨a',fun i => ha' i (mem_univ i)⟩

/- Necessary conditions for a stalled matching in any population. -/

/-- The first item beyond the seeded positions must carry more
than one equal share of the entire excess in a failed cut. -/
theorem tail_overload {m k : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (c : ℝ) (hc : 0 < c) (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v)
    (hlt : ∀ g, v g < c) (ht : (k:ℝ)*c < ∑ g ∈ S, v g)
    (bad : (¬ ∃ W : Fin k → Finset (Fin m), (∀ i, W i ⊆ S) ∧
       (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, c ≤ ∑ x ∈ W i, v x)) :
    ∃ x ∈ S, (S.filter (· < x)).card = k ∧
      (∑ g ∈ S, v g) < (k:ℝ)*c+((k:ℝ)-1)*v x := by
  have hl : k+1 ≤ S.card := by
    have h := sum_le_sum (s := S) (fun g _ => (hlt g).le)
    rw [sum_const,nsmul_eq_mul] at h
    have lt := lt_of_mul_lt_mul_right (lt_of_lt_of_le ht h) hc.le
    exact_mod_cast lt
  obtain ⟨e,mono,mem,pos⟩ := prefix_order S hl
  let x := e (Fin.last k)
  let f := fun i : Fin k => e i.castSucc
  have fm (i) : f i ∈ S := mem _
  have fr (i) : (S.filter (· < f i)).card = i.val := pos _
  have xm : x ∈ S := mem _
  have xr : (S.filter (· < x)).card = k := pos _
  refine ⟨x,xm,xr,?_⟩
  by_contra! le
  let B := fun i => ({f i} : Finset (Fin m))
  let R := S.filter fun g => ∀ i, g ≠ f i
  let L := fun _ : Fin k => c + v x
  have bound (i) : (∑ j, L j)-L i+c ≤ ∑ g ∈ S, v g := by
    simp only [L,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [le]
  have sub (i) : B i ⊆ S := singleton_subset_iff.mpr (fm i)
  have dis (i j) (ij : i ≠ j) : Disjoint (B i) (B j) :=
    disjoint_left.mpr fun _ hi hj => ij (Fin.castSucc_injective k
      (mono.injective ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj))))
  have cap (i) : (∑ g ∈ B i, v g) ≤ L i := by
    simp only [B,sum_singleton,L]
    linarith [hlt (f i), hnn x]
  have back (g) (hg : g ∈ R) : g ∈ S ∧ (∀ i, c+v g ≤ L i) ∧ ∀ i, g ∉ B i := by
    obtain ⟨hg,ne⟩ := mem_filter.mp hg
    have xg := early_value xm (xr.le.trans (tail_position fm fr hg ne)) hg
    exact ⟨hg,fun i => add_le_add le_rfl (hanti xg),fun i h => ne i (mem_singleton.mp h)⟩
  have cov (g) (hg : g ∈ S) : g ∈ R ∨ ∃ i, g ∈ B i := by
    by_cases h : ∃ i, g = f i
    · obtain ⟨i,hi⟩ := h
      exact Or.inr ⟨i,mem_singleton.mpr hi⟩
    · exact Or.inl (mem_filter.mpr ⟨hg,fun i hi => h ⟨i,hi⟩⟩)
  obtain ⟨W,ws,_,wd,wv⟩ := fill_with_caps v S c L B bound B R sub (fun _ => Subset.rfl)
    dis cap back cov
  exact bad ⟨W,ws,wd,wv⟩

private theorem pair_impossible {m k : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (c : ℝ) (hanti : Antitone v)
    (bad : (¬ ∃ W : Fin k → Finset (Fin m), (∀ i, W i ⊆ S) ∧
       (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, c ≤ ∑ x ∈ W i, v x)) (g : Fin m) (hg : g ∈ S) (lo : c ≤ 2*v g) :
    (S.filter (· < g)).card+1 < 2*k := by
  by_contra! le
  have proper : S.filter (· < g) ⊂ S :=
    ⟨filter_subset _ _,fun fail => (lt_irrefl g) (mem_filter.mp (fail hg)).2⟩
  have lt := card_lt_card proper
  obtain ⟨e,mono,mem,pos⟩ := prefix_order S (show 2*k ≤ S.card by omega)
  let p := fun i : Fin k => (⟨i.val,by omega⟩ : Fin (2*k))
  let q := fun i : Fin k => (⟨k+i.val,by omega⟩ : Fin (2*k))
  have big (a : Fin (2*k)) : v g ≤ v (e a) :=
    hanti (early_value (mem _) (by rw [pos];omega) hg)
  refine bad ⟨fun i => {e (p i),e (q i)},?_,?_,?_⟩
  · intro i
    simp [insert_subset_iff,mem]
  · intro i j ne
    refine disjoint_left.mpr ?_
    intro x hi hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with h|h <;>
      have := mono.injective h <;> simp only [p,q,Fin.ext_iff] at this <;> omega
  · intro i
    rw [sum_pair (mono (show p i < q i by change i.val < k+i.val;omega)).ne]
    linarith [big (p i),big (q i)]

private theorem augment_matching {m n : ℕ} (w : Fin n → Fin m → ℝ) (c : ℝ)
    (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) (S : Finset (Fin m))
    (hs : S = univ \ (univ \ A).biUnion X) (h : (∀ i ∉ A, ∀ j ∉ A, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i ∉ A, c ≤ ∑ g ∈ X i, w i g) ∧
        (∀ i ∈ A, ∀ j ∉ A, ∑ g ∈ X j, w i g < c))
    (M : Finset (Fin n)) (hm : M ⊆ A) (hne : M.Nonempty) (Y : Fin n → Finset (Fin m))
    (sub : ∀ i ∈ M, Y i ⊆ S)
    (dis : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (Y i) (Y j))
    (good : ∀ i ∈ M, c ≤ ∑ g ∈ Y i, w i g)
    (cheap : ∀ i ∈ A \ M, ∀ j ∈ M, ∑ g ∈ Y j, w i g < c) :
    ∃ (A' : Finset (Fin n)) (Y : Fin n → Finset (Fin m)),
        A'.card < A.card ∧ (∀ i ∉ A', ∀ j ∉ A', i ≠ j → Disjoint (Y i) (Y j)) ∧
        (∀ i ∉ A', c ≤ ∑ g ∈ Y i, w i g) ∧
        (∀ i ∈ A', ∀ j ∉ A', ∑ g ∈ Y j, w i g < c) := by
  classical
  let Z := fun i => if i ∈ M then Y i else X i
  have drop : A \ M ⊂ A := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨sdiff_subset,fun fail => (mem_sdiff.mp (fail (hm hi))).2 hi⟩
  have across (i j) (hi : i ∈ M) (hj : j ∉ A) : Disjoint (Y i) (X j) := by
    refine disjoint_left.mpr fun g hg hk => ?_
    have hg' := sub i hi hg
    rw [hs] at hg'
    exact (mem_sdiff.mp hg').2 (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,hk⟩)
  have old (i) (hi : i ∉ A \ M) (ni : i ∉ M) : i ∉ A :=
    fun ha => hi (mem_sdiff.mpr ⟨ha,ni⟩)
  refine ⟨A \ M,Z,card_lt_card drop,?_,?_,?_⟩
  · intro i hi j hj ne
    unfold Z
    split <;> split
    · exact dis i ‹_› j ‹_› ne
    · exact across i j ‹_› (old j hj ‹_›)
    · exact (across j i ‹_› (old i hi ‹_›)).symm
    · exact h.1 i (old i hi ‹_›) j (old j hj ‹_›) ne
  · intro i hi
    unfold Z
    split
    · exact good i ‹_›
    · exact h.2.1 i (old i hi ‹_›)
  · intro i hi j hj
    unfold Z
    split
    · exact cheap i hi j ‹_›
    · exact h.2.2 i (mem_sdiff.mp hi).1 j (old j hj ‹_›)

/-- A single remaining divider can advance any such matching. -/
theorem divider_progress {m n : ℕ} (w : Fin n → Fin m → ℝ) (c : ℝ)
    (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) (S : Finset (Fin m))
    (hs : S = univ \ (univ \ A).biUnion X) (h : (∀ i ∉ A, ∀ j ∉ A, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i ∉ A, c ≤ ∑ g ∈ X i, w i g) ∧
        (∀ i ∈ A, ∀ j ∉ A, ∑ g ∈ X j, w i g < c))
    (d : Fin n) (hd : d ∈ A)
    (W : Fin A.card → Finset (Fin m)) (sub : ∀ i, W i ⊆ S)
    (dis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (good : ∀ i, c ≤ ∑ g ∈ W i, w d g) :
    ∃ (A' : Finset (Fin n)) (Y : Fin n → Finset (Fin m)),
        A'.card < A.card ∧ (∀ i ∉ A', ∀ j ∉ A', i ≠ j → Disjoint (Y i) (Y j)) ∧
        (∀ i ∉ A', c ≤ ∑ g ∈ Y i, w i g) ∧
        (∀ i ∈ A', ∀ j ∉ A', ∑ g ∈ Y j, w i g < c) := by
  classical
  let e := A.equivFin
  let f (i : Fin n) := if h : i ∈ A then e ⟨i,h⟩ else e ⟨d,hd⟩
  have inj : Set.InjOn f A := by
    intro i hi j hj eq
    simp only [f,dif_pos (show i ∈ A from hi),dif_pos (show j ∈ A from hj)] at eq
    exact congrArg Subtype.val (e.injective eq)
  let r := fun i j => c ≤ ∑ g ∈ W (f j), w i g
  obtain ⟨M,hm,hne,k,ik,ok,cheap⟩ := select_team A r d hd (fun j _ => good _)
  refine augment_matching w c A X S hs h M hm hne (fun i => W (f (k i)))
    (fun _ _ => sub _) ?_ (fun i hi => (ok i hi).2)
    (fun i hi j hj => lt_of_not_ge (cheap i hi j hj))
  exact fun i hi j hj ij => dis _ _
    (fun eq => ij (ik hi hj (inj (ok i hi).1 (ok j hj).1 eq)))

private theorem residual_value {m n : ℕ} (w : Fin n → Fin m → ℝ) (c : ℝ)
    (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) (S : Finset (Fin m))
    (hs : S = univ \ (univ \ A).biUnion X) (h : (∀ i ∉ A, ∀ j ∉ A, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i ∉ A, c ≤ ∑ g ∈ X i, w i g) ∧
        (∀ i ∈ A, ∀ j ∉ A, ∑ g ∈ X j, w i g < c))
    (i) (hi : i ∈ A) (htot : (∑ g, w i g) = n) :
    (n:ℝ)*(1-c)+A.card*c ≤ ∑ x ∈ S, w i x := by
  let D := univ \ A
  have da : ∀ j ∈ D, j ∉ A := fun _ hj => (mem_sdiff.mp hj).2
  have dis : (D : Set (Fin n)).PairwiseDisjoint X :=
    fun j hj k hk ne => h.1 j (da j hj) k (da k hk) ne
  have bound : (∑ g ∈ D.biUnion X, w i g) ≤ (D.card:ℝ)*c := by
    rw [sum_biUnion dis]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := D) (fun j hj => (h.2.2 i hi j (da j hj)).le)
  have card : (D.card : ℝ)+A.card=n := by
    have e := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ,Fintype.card_fin] at e
    exact_mod_cast e
  rw [hs]
  change (n:ℝ)*(1-c)+A.card*c ≤ ∑ x ∈ univ \ D.biUnion X, w i x
  linarith only [htot,congrArg (fun x : ℝ => x*c) card,bound,
    sum_sdiff (subset_univ (D.biUnion X)) (f := w i)]

private theorem outside_two {n m : ℕ} (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n)
    (c : ℝ) (_hc : 0 < c) (hmax : c ≤ 4/5)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1) (hlt : ∀ i g, w i g < c)
    (hpair : ∀ (hm : n+1 ≤ m) (i : Fin n), w i ⟨n-1, by omega⟩ + w i ⟨n, by omega⟩ < c)
    (hn : 4 ≤ n)
    (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) (S : Finset (Fin m))
    (hs : S = univ \ (univ \ A).biUnion X)  (hne : A.Nonempty)
    (low : ∀ i ∈ A, (n:ℝ)*(1-c)+A.card*c ≤ ∑ x ∈ S, w i x)
    (bad : (∀ d ∈ A, (¬ ∃ W : Fin A.card → Finset (Fin m), (∀ i, W i ⊆ S) ∧
       (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, c ≤ ∑ x ∈ W i, w d x))) :
    A.card+2 ≤ n := by
  obtain ⟨d,hd⟩ := hne
  have le : A.card ≤ n := by simpa using card_le_card (subset_univ A)
  by_contra! lt
  rcases (show A.card = n ∨ A.card = n-1 by omega) with k|k
  · have whole : A = univ := eq_of_subset_of_card_le (subset_univ A) (by simp [k])
    have ss : S = univ := by rw [hs,whole];simp
    have bad' := bad d hd
    rw [k] at bad'
    refine bad' ⟨fun i => univ.filter fun g => P d g = i,?_,?_,?_⟩
    · intro i;rw [ss];exact subset_univ _
    · exact fun i j ne => disjoint_left.mpr fun _ hi hj =>
        ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    · intro j
      change c ≤ bundle (w d) (P d) j
      rw [hp]; linarith
  · have card : (A.card:ℝ)+1=n := by exact_mod_cast (show A.card+1=n by omega)
    obtain ⟨B,sub,dis,good,_⟩ := after_one hn (w d) (P d) (hnn d) (hanti d) (hp d)
      (fun g => (hlt d g).trans_le hmax) (fun h => (hpair h d).trans_le hmax) S
      (by linarith only [low d hd,congrArg (fun x : ℝ => x*c) card,hmax])
    have bad' := bad d hd
    rw [k] at bad'
    exact bad' ⟨B,sub,dis,fun i => hmax.trans (good i)⟩

/-- Any noncomplete matching with the maximum possible number of
recipients gives a simultaneous excess obstruction on the same rank.
The narrow range of remaining team sizes is independent of the values. -/
theorem stalled_match {n m : ℕ} (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n)
    (c : ℝ) (hc : 0 < c) (hmax : c ≤ 4/5)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1) (hlt : ∀ i g, w i g < c)
    (hpair : ∀ (hm : n+1 ≤ m) (i : Fin n), w i ⟨n-1, by omega⟩ + w i ⟨n, by omega⟩ < c)
    (hn : 4 ≤ n) (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) (S : Finset (Fin m))
    (hs : S = univ \ (univ \ A).biUnion X) (h : (∀ i ∉ A, ∀ j ∉ A, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i ∉ A, c ≤ ∑ g ∈ X i, w i g) ∧
        (∀ i ∈ A, ∀ j ∉ A, ∑ g ∈ X j, w i g < c)) (hne : A.Nonempty)
    (minimal : ¬ (∃ (A' : Finset (Fin n)) (Y : Fin n → Finset (Fin m)),
        A'.card < A.card ∧ (∀ i ∉ A', ∀ j ∉ A', i ≠ j → Disjoint (Y i) (Y j)) ∧
        (∀ i ∉ A', c ≤ ∑ g ∈ Y i, w i g) ∧
        (∀ i ∈ A', ∀ j ∉ A', ∑ g ∈ Y j, w i g < c))) :
    n+4 < 4*A.card ∧ A.card+2 ≤ n ∧
    (∀ d ∈ A, (¬ ∃ W : Fin A.card → Finset (Fin m), (∀ i, W i ⊆ S) ∧
       (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, c ≤ ∑ x ∈ W i, w d x)) ∧
    (∀ M ⊆ A, M.Nonempty → ∀ Y : Fin n → Finset (Fin m),
       (∀ i ∈ M, Y i ⊆ S) →
       (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (Y i) (Y j)) →
       (∀ i ∈ M, c ≤ ∑ g ∈ Y i, w i g) →
       ∃ i ∈ A \ M, ∃ j ∈ M, c ≤ ∑ g ∈ Y j, w i g) ∧
    (∀ i ∈ A, ∀ g ∈ S,
       c ≤ 2*w i g → (S.filter (· < g)).card+1 < 2*A.card) ∧
    ∃ t ∈ S, (S.filter (· < t)).card = A.card ∧
      (∀ i ∈ A,
       (n:ℝ)*(1-c)+A.card*c ≤ ∑ x ∈ S, w i x ∧
       (∑ x ∈ S, w i x) < A.card*c+((A.card:ℝ)-1)*w i t) ∧
      (2*A.card ≤ n+2 → t.val < n ∧ ∀ i ∈ A, 2/5 < w i t) := by
  classical
  have total (i) : (∑ g, w i g) = n := by
    rw [← sum_fiberwise univ (P i) (w i)]
    change (∑ j, bundle (w i) (P i) j) = n
    simp [hp]
  have low (i) (hi : i ∈ A) := residual_value w c A X S hs h i hi (total i)
  have bad : (∀ d ∈ A, (¬ ∃ W : Fin A.card → Finset (Fin m), (∀ i, W i ⊆ S) ∧
       (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i, c ≤ ∑ x ∈ W i, w d x)) := by
    rintro d hd ⟨W,sub,dis,good⟩
    exact minimal (divider_progress w c A X S hs h d hd W sub dis good)
  have stuck : (∀ M ⊆ A, M.Nonempty → ∀ Y : Fin n → Finset (Fin m),
       (∀ i ∈ M, Y i ⊆ S) →
       (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (Y i) (Y j)) →
       (∀ i ∈ M, c ≤ ∑ g ∈ Y i, w i g) →
       ∃ i ∈ A \ M, ∃ j ∈ M, c ≤ ∑ g ∈ Y j, w i g) := by
    intro M hm hm' Y sub dis good
    by_contra! cheap
    exact minimal (augment_matching w c A X S hs h M hm hm' Y sub dis good cheap)
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pos : 0 < (n:ℝ)*(1-c) := mul_pos nn (by linarith)
  have upper (i) (hi : i ∈ A) := tail_overload (w i) S c hc (hnn i) (hanti i) (hlt i)
    (show A.card*c < ∑ g ∈ S, w i g by linarith only [pos,low i hi]) (bad i hi)
  have lower : A.card+2 ≤ n :=
    outside_two w P c hc hmax hnn hanti hp hlt hpair hn A X S hs hne low bad
  obtain ⟨d,hd⟩ := hne
  obtain ⟨t,ht,tr,_⟩ := upper d hd
  have data : (∀ i ∈ A,
       (n:ℝ)*(1-c)+A.card*c ≤ ∑ x ∈ S, w i x ∧
       (∑ x ∈ S, w i x) < A.card*c+((A.card:ℝ)-1)*w i t) := by
    intro i hi
    obtain ⟨y,hy,yr,lt⟩ := upper i hi
    have e := le_antisymm (early_value ht (tr.trans yr.symm).le hy)
      (early_value hy (yr.trans tr.symm).le ht)
    exact ⟨low i hi,e.symm ▸ lt⟩
  have slack (i) (hi : i ∈ A) : (n:ℝ)/5 < ((A.card:ℝ)-1)*w i t := by
    have bound := mul_le_mul_of_nonneg_left hmax nn.le
    linarith only [bound,(data i hi).1,(data i hi).2]
  have pos' : (0:ℝ) ≤ A.card-1 := sub_nonneg.mpr (by
    exact_mod_cast (show 1 ≤ A.card from card_pos.mpr ⟨d,hd⟩))
  have size : n+4 < 4*A.card := by
    have bound := mul_le_mul_of_nonneg_left ((hlt d t).le.trans hmax) pos'
    have l : (n:ℝ)+4 < 4*A.card := by linarith only [slack d hd,bound]
    exact_mod_cast l
  refine ⟨size,lower,bad,stuck,fun i hi => pair_impossible _ _ _ (hanti i) (bad i hi),
    t,ht,tr,data,?_⟩
  intro small
  have sm : 2*(A.card:ℝ) ≤ n+2 := by exact_mod_cast small
  have high (i) (hi : i ∈ A) : 2/5 < w i t := by
    by_contra! le
    linarith only [sm,slack i hi,mul_le_mul_of_nonneg_left le pos']
  refine ⟨?_,high⟩
  by_contra! large
  have hm : n+1 ≤ m := by omega
  have t1 := hanti d (show (⟨n-1,by omega⟩:Fin m) ≤ t from Nat.le_trans (Nat.sub_le _ _) large)
  have t2 := hanti d (show (⟨n,by omega⟩:Fin m) ≤ t from large)
  linarith only [t1,t2,hpair hm d,hmax,high d hd]

/- A separate priority rule for filling bags with common exceptional goods. -/

private theorem seed_slice {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (c : ℝ) (δ : Fin n → ℝ) (A : Finset (Fin n)) (S : Finset (Fin m))
    (x : Fin m) (small : ∀ i ∈ A, ∀ y ∈ S, w i y ≤ δ i)
    (cap : ∀ i ∈ A, w i x < c) (enough : ∃ i ∈ A, c ≤ w i x+∑ y ∈ S, w i y) :
    ∃ d ∈ A, ∃ U ⊆ S, c ≤ w d x+∑ y ∈ U, w d y ∧
      ∀ i ∈ A, w i x + (∑ y ∈ U, w i y) ≤ c+δ i ∧
        (c ≤ w i x + ∑ y ∈ U, w i y → δ i ≤ δ d) := by
  classical
  let T := S.powerset.filter fun U => ∃ i ∈ A, c ≤ w i x+∑ y ∈ U, w i y
  have h : S ∈ T := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,enough⟩
  obtain ⟨U,hu,least⟩ := exists_min_image T Finset.card ⟨S,h⟩
  obtain ⟨sub,d,hd,good⟩ := mem_filter.mp hu
  have us := mem_powerset.mp sub
  let R := A.filter (fun i => c ≤ w i x+∑ y ∈ U, w i y)
  obtain ⟨a,ha,mx⟩ := exists_max_image R δ ⟨d,mem_filter.mpr ⟨hd,good⟩⟩
  refine ⟨a,(mem_filter.mp ha).1,U,us,(mem_filter.mp ha).2,?_⟩
  intro i hi
  refine ⟨?_, fun high => mx i (mem_filter.mpr ⟨hi,high⟩)⟩
  obtain rfl|⟨y,hy⟩ := U.eq_empty_or_nonempty
  · rw [sum_empty,add_zero] at good
    exact ((cap d hd).not_ge good).elim
  have below : w i x + (∑ g ∈ U.erase y, w i g) < c := by
    by_contra! ge
    exact (card_erase_lt_of_mem hy).not_ge (least _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans us),i,hi,ge⟩))
  linarith only [below,small i hi y (us hy),sum_erase_add U (w i) hy]

/-- A common reserve of one exceptional good per agent is enough if the
other goods are small enough. Prioritizing agents by their largest possible
overshoot means they only need to budget for agents at least as high in
the priority order. No common ranking of goods is assumed here. -/
theorem priority_assignment {m n : ℕ} (hn : 0 < n)
    (w : Fin n → Fin m → ℝ) (hnn : ∀ i g, 0 ≤ w i g)
    (c : ℝ) (δ : Fin n → ℝ) (pos : ∀ i, 0 ≤ δ i)
    (A : Finset (Fin n)) (E S : Finset (Fin m))
    (card : E.card = A.card) (dis : Disjoint E S)
    (cap : ∀ i ∈ A, ∀ x ∈ E, w i x < c)
    (small : ∀ i ∈ A, ∀ y ∈ S, w i y ≤ δ i)
    (total : ∀ i ∈ A, (A.card:ℝ)*c+(((A.filter (fun j => δ i ≤ δ j)).card:ℝ)-1)*δ i ≤
       (∑ g ∈ E, w i g) + ∑ g ∈ S, w i g) :
    ∃ a : Fin m → Fin n, ∀ i ∈ A, c ≤ ∑ g ∈ (E ∪ S).filter (fun g => a g = i), w i g := by
  classical
  induction A using Finset.strongInductionOn generalizing E S with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨j,hj⟩ := h
      have hA := card_pos.mpr (show A.Nonempty from ⟨j,hj⟩)
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
      have ne : ((E.erase x).card:ℝ)+1=A.card := by
        exact_mod_cast (show (E.erase x).card+1=A.card by rw [card_erase_of_mem hx]; omega)
      have rest := sum_le_sum (s := E.erase x) (fun g hg => (cap j hj g (mem_erase.mp hg).2).le)
      rw [sum_const,nsmul_eq_mul] at rest
      have rj : 0 < (A.filter (fun i => δ j ≤ δ i)).card :=
        card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩
      have slack := mul_nonneg (show 0 ≤ ((A.filter (fun i => δ j ≤ δ i)).card:ℝ)-1 from
        sub_nonneg.mpr (by exact_mod_cast rj)) (pos j)
      have enough : c ≤ w j x+∑ y ∈ S, w j y := by
        linarith only [total j hj,rest,congrArg (fun r : ℝ => r*c) ne,sum_erase_add E (w j) hx,slack]
      obtain ⟨d,hd,U,us,good,cheap⟩ := seed_slice w c δ A S x small
        (fun i hi => cap i hi x hx) ⟨j,hj,enough⟩
      have drop : A.erase d ⊂ A :=
        ⟨erase_subset _ _,fun fail => notMem_erase d _ (fail hd)⟩
      have cd : ((A.erase d).card:ℝ)+1=A.card := by
        exact_mod_cast (show (A.erase d).card+1=A.card by rw [card_erase_of_mem hd];omega)
      obtain ⟨a,ha⟩ := ih _ drop (E.erase x) (S \ U)
        (by rw [card_erase_of_mem hx,card_erase_of_mem hd,card])
        ((dis.mono_left (erase_subset _ _)).mono_right sdiff_subset)
        (fun i hi g hg => cap i (mem_erase.mp hi).2 g (mem_erase.mp hg).2)
        (fun i hi g hg => small i (mem_erase.mp hi).2 g (mem_sdiff.mp hg).1)
        (fun i hi => by
          have hi' := (mem_erase.mp hi).2
          let R := A.filter (fun j => δ i ≤ δ j)
          let T := (A.erase d).filter (fun j => δ i ≤ δ j)
          have td : T ⊆ R := filter_subset_filter _ (erase_subset _ _)
          have fee : w i x + (∑ y ∈ U, w i y) + (T.card:ℝ)*δ i ≤ c + (R.card:ℝ)*δ i := by
            by_cases high : c ≤ w i x + ∑ y ∈ U, w i y
            · have sub : T ⊂ R := ⟨td, fun fail => notMem_erase d A
                (mem_filter.mp (fail (mem_filter.mpr ⟨hd,(cheap i hi').2 high⟩))).1⟩
              have drop : (T.card:ℝ)+1 ≤ R.card := by exact_mod_cast card_lt_card sub
              linarith only [(cheap i hi').1,mul_le_mul_of_nonneg_right drop (pos i)]
            · have le : (T.card:ℝ) ≤ R.card := by exact_mod_cast card_le_card td
              linarith only [high,mul_le_mul_of_nonneg_right le (pos i)]
          dsimp only [T,R] at fee
          linarith only [total i hi',fee,sum_sdiff us (f := w i),sum_erase_add E (w i) hx,
            congrArg (fun r : ℝ => r*c) cd])
      let Y := insert x U
      let b := fun g => if g ∈ Y then d else a g
      refine ⟨b,?_⟩
      intro i hi
      by_cases id : i = d
      · subst i
        have nx : x ∉ U := fun h => disjoint_left.mp dis hx (us h)
        have gy : c ≤ ∑ g ∈ Y, w d g := by rw [show Y = insert x U from rfl,sum_insert nx]; exact good
        refine gy.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hnn d g))
        intro g hg
        refine mem_filter.mpr ⟨?_,if_pos hg⟩
        rcases mem_insert.mp hg with rfl|hu
        · exact mem_union_left _ hx
        · exact mem_union_right _ (us hu)
      · refine (ha i (mem_erase.mpr ⟨id,hi⟩)).trans
          (sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hnn i g))
        intro g hg
        obtain ⟨gm,ga⟩ := mem_filter.mp hg
        have gnot : g ∉ Y := by
          rcases mem_union.mp gm with ge|gs
          · obtain ⟨gx,ge⟩ := mem_erase.mp ge
            exact fun h => disjoint_left.mp dis ge (us ((mem_insert.mp h).resolve_left gx))
          · obtain ⟨gs,nu⟩ := mem_sdiff.mp gs
            have nx : g ≠ x := by intro h; exact disjoint_left.mp dis hx (h ▸ gs)
            exact fun h => nu ((mem_insert.mp h).resolve_left nx)
        exact mem_filter.mpr ⟨union_subset_union (erase_subset _ _) sdiff_subset gm,
          (if_neg gnot).trans ga⟩
    · exact ⟨fun _ => ⟨0,hn⟩,fun i hi => (h ⟨i,hi⟩).elim⟩

/-- A failed instance forces a simultaneous overload at rank n+1
for more than half the agents in the original instance. -/
theorem dense_or_solved {n m : ℕ} (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n)
    (c : ℝ) (_hc : 0 < c) (hmax : c ≤ 4/5)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1) (hlt : ∀ i g, w i g < c)
    (hpair : ∀ (hm : n+1 ≤ m) (i : Fin n), w i ⟨n-1, by omega⟩ + w i ⟨n, by omega⟩ < c)
    (hn : 0 < n) :
    (∃ (x : Fin m) (B : Finset (Fin n)), x.val = n ∧ n+2 < 2*B.card ∧
       ∀ i ∈ B, (n:ℝ)*(1-c) < ((B.card:ℝ)-1)*w i x) ∨
    (∃ a : Fin m → Fin n, ∀ i, c ≤ bundle (w i) a i) := by
  classical
  have total (i) : (∑ g, w i g) = n := by
    rw [← sum_fiberwise univ (P i) (w i)]
    change (∑ j, bundle (w i) (P i) j) = n
    simp [hp]
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  let d : Fin n := ⟨0,hn⟩
  have hm : n+1 ≤ m := by
    simpa using total_size (S := univ) (w d) (fun g => (hlt d g).trans_le hmax) n
      (by rw [total];linarith only [nn])
  let x : Fin m := ⟨n,hm⟩
  let E := Iio x
  let S := univ \ E
  let δ := fun i => w i x
  have small (i) : δ i < 2/5 := by
    have le := hanti i (show (⟨n-1,by omega⟩:Fin m) ≤ x from Nat.sub_le _ _)
    dsimp only [δ,x] at le ⊢
    linarith only [le,hpair hm i,hmax]
  let pop := fun i => univ.filter (fun j => δ i ≤ δ j)
  by_cases risk : ∃ i, (n:ℝ)*(1-c) < (((pop i).card:ℝ)-1)*δ i
  · obtain ⟨i,hi⟩ := risk
    have self : i ∈ pop i := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have pn : (0:ℝ) ≤ ((pop i).card:ℝ)-1 :=
      sub_nonneg.mpr (by exact_mod_cast card_pos.mpr (show (pop i).Nonempty from ⟨i,self⟩))
    refine Or.inl ⟨x,pop i,rfl,?_,?_⟩
    · have bound := mul_le_mul_of_nonneg_left (small i).le pn
      have l : (n:ℝ)+2 < 2*(pop i).card := by
        linarith only [bound,hi,mul_le_mul_of_nonneg_left hmax nn.le]
      exact_mod_cast l
    · intro j hj
      exact hi.trans_le (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 pn)
  · push Not at risk
    have card : E.card = (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin];exact Fin.card_Iio x
    obtain ⟨a,ha⟩ := priority_assignment hn w hnn c δ (fun i => hnn i x) univ E S
      card disjoint_sdiff (fun i _ g _ => hlt i g)
      (fun i _ g hg => hanti i (le_of_not_gt (fun lt => (mem_sdiff.mp hg).2 (mem_Iio.mpr lt))))
      (fun i _ => by
        rw [card_univ,Fintype.card_fin]
        have e : (∑ g ∈ S, w i g)+(∑ g ∈ E, w i g)=n :=
          (sum_sdiff (subset_univ E)).trans (total i)
        linarith only [risk i,e])
    have all : E ∪ S = univ := union_sdiff_of_subset (subset_univ E)
    rw [all] at ha
    exact Or.inr ⟨a,fun i => ha i (mem_univ _)⟩

/- Round both population bounds by choosing c close enough to seven ninths. -/

private theorem integral_bound {n h k : ℕ} {c : ℝ}
    (hk : k ≤ n) (hh : h ≤ 2*n) (hc : 7/9 < c)
    (tiny : (9*c-7)*(3*n) < 1)
    (ineq : (h:ℝ)*(1-c)<((k:ℝ)-1)*c) : 2*h+7 ≤ 7*k := by
  have lk : (k:ℝ) ≤ n := by exact_mod_cast hk
  have lh : (h:ℝ) ≤ 2*n := by exact_mod_cast hh
  have le := mul_le_mul_of_nonneg_left
    (show (h:ℝ)+k-1 ≤ 3*n by linarith) (show (0:ℝ) ≤ 9*c-7 by linarith)
  by_contra! lt
  have lt' : 7*(k:ℝ)+1 ≤ 2*h+7 := by exact_mod_cast lt
  linarith only [ineq,lt',tiny,le]

private theorem common_threshold (n : ℕ) (hn : 7 ≤ n) (b e : ℝ)
    (hb : 7/9 < b) (he : 7/9 < e) :
    ∃ c : ℝ, 7/9 < c ∧ c ≤ b ∧ c ≤ e ∧ c ≤ 4/5 ∧ (9*c-7)*(3*n) < 1 := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pos : 0 < 54*(n:ℝ) := by linarith
  let a : ℝ := (42*n+1)/(54*n)
  let c := min b (min e (min (4/5) a))
  have ha : 7/9 < a := (lt_div_iff₀ pos).mpr (by linarith)
  have cm : c ≤ min e (min (4/5) a) := min_le_right _ _
  have ca : c ≤ min (4/5) a := cm.trans (min_le_right _ _)
  refine ⟨c,lt_min hb (lt_min he (lt_min (by norm_num) ha)),min_le_left _ _,
    cm.trans (min_le_left _ _),ca.trans (min_le_left _ _),?_⟩
  have h : c ≤ a := ca.trans (min_le_right _ _)
  linarith only [(le_div_iff₀ pos).mp h]

private theorem remaining_case (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 7 ≤ n) :
    ∃ c : ℝ, 7/9 < c ∧
    ∀ (m : ℕ) (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n),
    (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) →
    (∀ i k, bundle (w i) (P i) k = 1) →
    (∀ i g, w i g < c) →
    (∀ (hm : n+1 ≤ m) (i : Fin n), w i ⟨n-1, by omega⟩ + w i ⟨n, by omega⟩ < c) →
    ∃ a : Fin m → Fin n, ∀ i, c ≤ bundle (w i) a i := by
  classical
  obtain ⟨b,hb,sm⟩ := h₁ n hn
  obtain ⟨e,he,bg⟩ := h₂ n hn
  obtain ⟨c,hmin,cb,ce,hmax,tiny⟩ := common_threshold n hn b e hb he
  have hc : 0 < c := lt_trans (by norm_num : (0:ℝ) < 7/9) hmin
  refine ⟨c,hmin,?_⟩
  intro m w P hnn hanti hp hlt hpair
  obtain dense|sol := dense_or_solved w P c hc hmax hnn hanti hp hlt hpair (by omega)
  case inr => exact sol
  obtain ⟨x,B,xn,many,high⟩ := dense
  have hm : n+1 ≤ m := by omega
  have bsize : 4*n+7 ≤ 7*B.card := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
    have le : B.card ≤ n := by simpa using card_le_card (subset_univ B)
    have lt : w i x < c/2 := by
      have l := hanti i (show (⟨n-1,by omega⟩:Fin m) ≤ x by change n-1 ≤ x.val;omega)
      have r := hanti i (show (⟨n,by omega⟩:Fin m) ≤ x by change n ≤ x.val;omega)
      linarith only [l,r,hpair hm i]
    have nn : 0 ≤ (B.card:ℝ)-1 :=
      sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ B.card by omega))
    have edge := integral_bound le (show 2*n ≤ 2*n from le_rfl) hmin tiny (by
      push_cast
      linarith only [high i hi,mul_le_mul_of_nonneg_left lt.le nn])
    omega
  have dense' : (∃ (x : Fin m) (B : Finset (Fin n)), x.val = n ∧ 4*n+7 ≤ 7*B.card ∧
       ∀ i ∈ B, (n:ℝ)*(1-c) < ((B.card:ℝ)-1)*w i x) :=
    ⟨x,B,xn,bsize,high⟩
  let valid (A : Finset (Fin n)) (X : Fin n → Finset (Fin m)) : Prop :=
    (∀ i ∉ A, ∀ j ∉ A, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i ∉ A, c ≤ ∑ g ∈ X i, w i g) ∧
        (∀ i ∈ A, ∀ j ∉ A, ∑ g ∈ X j, w i g < c)
  let T := univ.powerset.filter fun A => ∃ X, valid A X
  have top : univ ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun _ => ∅,?_⟩
    simp [valid]
  obtain ⟨A,ha,least⟩ := exists_min_image T Finset.card ⟨univ,top⟩
  obtain ⟨X,h⟩ := (mem_filter.mp ha).2
  have minimal : ¬ (∃ (A' : Finset (Fin n)) (Y : Fin n → Finset (Fin m)),
        A'.card < A.card ∧ (∀ i ∉ A', ∀ j ∉ A', i ≠ j → Disjoint (Y i) (Y j)) ∧
        (∀ i ∉ A', c ≤ ∑ g ∈ Y i, w i g) ∧
        (∀ i ∈ A', ∀ j ∉ A', ∑ g ∈ Y j, w i g < c)) := by
    rintro ⟨A',Y,lt,hy⟩
    exact lt.not_ge (least A' (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Y,hy⟩))
  have empty : ∀ i, i ∉ A := by
    intro j hj
    let S := univ \ (univ \ A).biUnion X
    obtain ⟨k,l,bad,stuck,pairs,t,ht,tr,stats,extra⟩ := stalled_match w P c hc hmax
      hnn hanti hp hlt hpair (by omega) A X S rfl h ⟨j,hj⟩ minimal
    have edge : 2*n+7 ≤ 7*A.card := by
      have nn : 0 ≤ (A.card:ℝ)-1 :=
        sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ A.card by omega))
      apply integral_bound (show A.card ≤ n by omega) (show n ≤ 2*n by omega) hmin tiny
      linarith only [(stats j hj).1,(stats j hj).2,mul_le_mul_of_nonneg_left (hlt j t).le nn]
    apply minimal
    rcases le_or_gt (2*A.card) (n+2) with small|large
    · exact sm c hmin cb hmax tiny m w P hnn hanti hp hlt hpair dense' A X S rfl h edge l
        small bad stuck pairs t ht tr stats (extra small).1 (extra small).2
    · exact bg c hmin ce hmax tiny
        m w P hnn hanti hp hlt hpair dense' A X S rfl h edge l large bad stuck pairs t ht tr stats
  let default : Fin n := ⟨0,by omega⟩
  have assign (g : Fin m) : ∃ i, ∀ j, g ∈ X j → i = j := by
    by_cases hg : ∃ j, g ∈ X j
    · obtain ⟨i,hi⟩ := hg
      refine ⟨i,fun j hj => ?_⟩
      by_contra ne
      exact disjoint_left.mp (h.1 i (empty i) j (empty j) ne) hi hj
    · exact ⟨default,fun j hj => (hg ⟨j,hj⟩).elim⟩
  choose a ha using assign
  refine ⟨a,?_⟩
  intro i
  exact (h.2.1 i (empty i)).trans (sum_le_sum_of_subset_of_nonneg
    (fun g hg => mem_filter.mpr ⟨mem_univ _,ha g i hg⟩) (fun g _ _ => hnn i g))

theorem main : H1 → H2 → OMA.R_g_mms_universal_constant_R1_H2_R1.H3 := by
  intro h₁ h₂ n hn
  rcases (show n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl|rfl|large
  · exact ⟨4/5,by norm_num,fun _ => five⟩
  · exact ⟨4/5,by norm_num,fun _ => six⟩
  · exact remaining_case h₁ h₂ n large

end OMA.R_g_mms_universal_constant_R1_H2_R1_H3_R2
