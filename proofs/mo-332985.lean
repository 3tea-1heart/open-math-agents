import OMAStatements.S_mo_332985
import Mathlib

/-!
# Hereditary two-coloring at three implies bounded polychromatic thresholds

Credit: @Valdemar1703 with Codex (GPT-6.3 Astra), 27 December 2026.
Source: Dömötör Pálvölgyi, https://mathoverflow.net/questions/332985.
The Lean statement and HasPolychromatic are credited to @jagraj28.

The proof works for every positive number k of colors. It first derives
a partition on a long band of sizes from a weighted assertion PartnerBound.
This part uses our earlier reduction in PR #389591. To pass to all sizes
we use a two-color choice in each cell, adapted from a Gemini Neon suggestion,
and induction backwards from more colors on the same vertex type.

The Records section proves PartnerBound. Two sparse samples encode a pair
of sets of retained vertices in the spirit of hypergraph containers
(Saxton and Thomason, arXiv:1204.6595). A direct exponential-moment count
limits what the two sets can miss. Ordered pair counts limit what they
can retain. The resulting contradiction gives a weighted partner map.
The constants here are chosen for the arithmetic in this file.

Paper version with different parameters and notation:
https://github.com/Valdemar1703/open-math-agents/tree/6ec651f85d4bd37ee93d94ad391ac8a31666552b/research/mo-332985/Polychromatic
-/

namespace PolyLarge

open Finset OMA.S_mo_332985

/-- For any weighting of large subsets of comparable traces, choosing
one partner per vertex captures a fixed fraction of their total size.
A vertex cannot capture itself. -/
def PartnerBound : Prop :=
  ∃ K N : ℕ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    HasPolychromatic 2 3 E → ∀ D : Finset V, ∀ t : ℕ, N ≤ t →
    ∀ F : Finset (Finset V), (∀ f ∈ F, t < 4*f.card ∧
      ∃ e ∈ E, f ⊆ e ∩ D ∧ t ≤ (e ∩ D).card ∧ (e ∩ D).card ≤ 2*t) →
    ∀ w : F → ℝ, (∀ f, 0 ≤ w f) → ∃ g : V → V,
      0 ≤ ∑ f : F, w f * ((K : ℝ) *
        (f.val.filter fun v => g v ∈ f.val ∧ g v ≠ v).card - 3 * (f.val.card : ℝ))

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem peel_vertex (P : V → V → ℝ) (s : Finset V) (hs : s.Nonempty)
    (bound : ∑ v ∈ s, ∑ u ∈ s, P v u ≤ (s.card : ℝ)) :
    ∃ v ∈ s, (∑ u ∈ s, (P v u + P u v)) ≤ 2 := by
  apply exists_le_of_sum_le (g := fun _ => (2 : ℝ)) hs
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  have rev : (∑ v ∈ s, ∑ u ∈ s, P u v) ≤ (s.card : ℝ) := by
    rw [sum_comm]
    exact bound
  linarith

omit [DecidableEq V] in
theorem cheap_color {q : ℕ} (hq : 0 < q) (p : V → Fin q)
    (s : Finset V) (w : V → ℝ) (hs : (∑ u ∈ s, w u) ≤ 2) :
    ∃ i : Fin q, (q : ℝ) * (∑ u ∈ s with p u = i, w u) ≤ 2 := by
  have hn : (univ : Finset (Fin q)).Nonempty := ⟨⟨0,hq⟩, mem_univ _⟩
  have h : (∑ i : Fin q, (q : ℝ) * (∑ u ∈ s with p u = i, w u)) ≤
      ∑ _ : Fin q, (2 : ℝ) := by
    rw [← mul_sum, sum_fiberwise, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le hn h
  exact ⟨i, hi⟩

theorem peel_sum (P : V → V → ℝ) (s : Finset V) {v : V} (hv : v ∈ s)
    (diag : P v v = 0) :
    (∑ x ∈ s, ∑ y ∈ s, P x y) =
      (∑ x ∈ s.erase v, ∑ y ∈ s.erase v, P x y) +
      (∑ u ∈ s.erase v, (P v u + P u v)) := by
  rw [← sum_erase_add s (fun x => ∑ y ∈ s, P x y) hv]
  have row (x : V) : (∑ y ∈ s, P x y) = (∑ y ∈ s.erase v, P x y) + P x v :=
    (sum_erase_add _ _ hv).symm
  simp_rw [row]
  rw [diag, add_zero, sum_add_distrib, sum_add_distrib]
  ring

/-- Color by reverse order of deletion. Internal weights are small
on every monochromatic subset simultaneously. -/
theorem reverse_color (P : V → V → ℝ)
    (nn : ∀ v u, 0 ≤ P v u) (diag : ∀ v, P v v = 0)
    (bound : ∀ s : Finset V, ∑ v ∈ s, ∑ u ∈ s, P v u ≤ (s.card : ℝ))
    {q : ℕ} (hq : 0 < q) (s : Finset V) :
    ∃ p : V → Fin q, ∀ f ⊆ s, ∀ i, (∀ v ∈ f, p v = i) →
      (q : ℝ) * (∑ x ∈ f, ∑ y ∈ f, P x y) ≤ 2 * f.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | hs
    · refine ⟨fun _ => ⟨0,hq⟩, ?_⟩
      subst s
      intro f hf i _
      have : f = ∅ := subset_empty.mp hf
      simp [this]
    obtain ⟨v, hv, cheap⟩ := peel_vertex P s hs (bound s)
    obtain ⟨p, hp⟩ := ih (s.erase v) (erase_ssubset hv)
    obtain ⟨j, hj⟩ := cheap_color hq p s (fun u => P v u + P u v) cheap
    refine ⟨Function.update p v j, ?_⟩
    intro f hf i mono
    have old (u : V) (hu : u ∈ f) (hn : u ≠ v) : p u = i := by
      simpa only [Function.update_of_ne hn] using mono u hu
    by_cases h : v ∈ f
    · have hji : j = i := by simpa only [Function.update_self] using mono v h
      have hold : ∀ u ∈ f.erase v, p u = i := by
        intro u hu
        exact old u (mem_erase.mp hu).2 (mem_erase.mp hu).1
      have sub : f.erase v ⊆ s.filter (fun u => p u = j) := by
        intro u hu
        exact mem_filter.mpr ⟨hf (mem_erase.mp hu).2, (hold u hu).trans hji.symm⟩
      have add : (q : ℝ) * (∑ u ∈ f.erase v, (P v u + P u v)) ≤ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub ?_)
          (Nat.cast_nonneg q)) hj
        exact fun u _ _ => add_nonneg (nn _ _) (nn _ _)
      rw [peel_sum P f h (diag v), mul_add, ← card_erase_add_one h,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact add_le_add (hp _ (erase_subset_erase v hf) i hold) add
    · apply hp f (subset_erase.mpr ⟨hf,h⟩) i
      exact fun u hu => old u hu (fun e => h (e ▸ hu))

theorem scale_sum [Fintype V] {b m : ℕ} (hb : 0 < b)
    (D : Fin m → Finset V) (P : Fin m → V → V → ℝ)
    (nn : ∀ i v u, 0 ≤ P i v u)
    (load : ∀ v, (univ.filter fun i => v ∈ D i).card ≤ b)
    (row : ∀ i v, (∑ u, P i v u) ≤ if v ∈ D i then 1 else 0)
    (s : Finset V) :
    (∑ v ∈ s, ∑ u ∈ s, (∑ i, P i v u) / (b : ℝ)) ≤ s.card := by
  classical
  have one (v : V) : (∑ u ∈ s, (∑ i, P i v u) / (b : ℝ)) ≤ 1 := by
    rw [← sum_div, div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b), one_mul, sum_comm]
    calc
      _ ≤ ∑ i, (if v ∈ D i then (1 : ℝ) else 0) := by
        apply sum_le_sum
        intro i _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ s)
          (fun u _ _ => nn i v u)).trans (row i v)
      _ = ((univ.filter fun i => v ∈ D i).card : ℝ) := by
        rw [← sum_filter]
        simp
      _ ≤ b := by exact_mod_cast load v
  exact le_trans (sum_le_sum fun v (_ : v ∈ s) => one v) (by simp)

omit [DecidableEq V] in
theorem one_scale {b m K : ℕ} (hb : 0 < b)
    (P : Fin m → V → V → ℝ) (nn : ∀ i v u, 0 ≤ P i v u)
    (f : Finset V) (j : Fin m) :
    (K : ℝ) * (∑ v ∈ f, ∑ u ∈ f, P j v u) ≤
      ((K*b : ℕ) : ℝ) * (∑ v ∈ f, ∑ u ∈ f, (∑ i, P i v u) / (b : ℝ)) := by
  have h (v u : V) : P j v u ≤ (∑ i, P i v u) :=
    single_le_sum (f := fun i => P i v u) (fun i _ => nn i v u) (mem_univ j)
  simp_rw [← sum_div]
  rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by positivity : (b : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun u _ => h v u)
    (Nat.cast_nonneg K)

/-- The finite minimax implication, obtained by separating the convex
hull of attainable score vectors from the nonnegative orthant. -/
theorem finite_game {I J : Type} [Fintype I] [Fintype J] (a : J → I → ℝ)
    (test : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∃ j, 0 ≤ ∑ i, w i * a j i) :
    ∃ (L : Type) (_ : Fintype L) (p : L → ℝ) (d : L → J),
      (∀ l, 0 ≤ p l) ∧ (∑ l, p l) = 1 ∧ ∀ i, 0 ≤ ∑ l, p l * a (d l) i := by
  classical
  have meet : ¬ Disjoint (convexHull ℝ (Set.range a)) (Set.Ici (0 : I → ℝ)) := by
    intro disj
    obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ (Set.range a)) ((Set.finite_range a).isCompact_convexHull ℝ)
      (convex_Ici _) isClosed_Ici disj
    have hv0 : v < 0 := by simpa using hv 0 (Set.mem_Ici.mpr le_rfl)
    let e (i : I) := (Pi.single i (1 : ℝ) : I → ℝ)
    have hw (i : I) : 0 ≤ f (e i) := by
      by_contra! h
      have ht : 0 ≤ v / f (e i) := div_nonneg_of_nonpos hv0.le h.le
      have he : 0 ≤ e i := Pi.single_nonneg.mpr zero_le_one
      have hh := hv ((v / f (e i)) • e i) (Set.mem_Ici.mpr (smul_nonneg ht he))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne] at hh
      exact lt_irrefl _ hh
    obtain ⟨j,hj⟩ := test (fun i => f (e i)) hw
    have ha : a j = ∑ i, a j i • e i := by
      ext k
      simp [Finset.sum_apply, e, Pi.single_apply]
    have neg := hu (a j) (subset_convexHull ℝ _ (Set.mem_range_self j))
    rw [ha, map_sum] at neg
    simp only [map_smul, smul_eq_mul] at neg
    simp_rw [mul_comm (f _)] at hj
    exact (not_lt_of_ge hj) (neg.trans (huv.trans hv0))
  obtain ⟨x,hx,h0⟩ := Set.not_disjoint_iff.mp meet
  obtain ⟨L,inst,p,z,nn,mass,hz,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose d hd using hz
  refine ⟨L,inst,p,d,nn,mass,?_⟩
  intro i
  have val : (∑ l, p l * a (d l) i) = x i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd] using congrFun eq i
  rw [val]
  exact (Set.mem_Ici.mp h0) i

theorem choices_mass (g : V → V) (D f : Finset V) (sub : f ⊆ D) :
    (∑ v ∈ f, ∑ u ∈ f, if v ∈ D ∧ g v ≠ v ∧ g v = u then (1:ℝ) else 0) =
    ((f.filter fun v => g v ∈ f ∧ g v ≠ v).card : ℝ) := by
  classical
  calc
    _ = ∑ v ∈ f, if g v ∈ f ∧ g v ≠ v then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro v hv
      by_cases h : g v = v
      · simp [h]
      · simp [sub hv, h]
    _ = _ := by
      rw [← sum_filter]
      simp

theorem choices_row [Fintype V] (g : V → V) (D : Finset V) (v : V) :
    (∑ u, if v ∈ D ∧ g v ≠ v ∧ g v = u then (1 : ℝ) else 0) ≤
      if v ∈ D then 1 else 0 := by
  by_cases hv : v ∈ D
  · by_cases h : g v = v <;> simp [hv, h]
  · simp [hv]

theorem choices_to_weights [Fintype V] (D : Finset V) (F : Finset (Finset V))
    {K : ℕ} (sub : ∀ f ∈ F, f ⊆ D) (pos : ∀ f ∈ F, 0 < f.card)
    (test : ∀ w : F → ℝ, (∀ f, 0 ≤ w f) → ∃ g : V → V,
      0 ≤ ∑ f : F, w f * ((K : ℝ) *
        (f.val.filter fun v => g v ∈ f.val ∧ g v ≠ v).card - 3 * (f.val.card : ℝ))) :
    ∃ P : V → V → ℝ, (∀ v u, 0 ≤ P v u) ∧ (∀ v, P v v = 0) ∧
      (∀ v, (∑ u, P v u) ≤ if v ∈ D then 1 else 0) ∧
      ∀ f ∈ F, 2 * (f.card : ℝ) < (K : ℝ) * (∑ v ∈ f, ∑ u ∈ f, P v u) := by
  classical
  let a (g : V → V) (f : F) := (K : ℝ) *
    (f.val.filter fun v => g v ∈ f.val ∧ g v ≠ v).card - 3 * (f.val.card : ℝ)
  obtain ⟨L,inst,p,d,nn,mass,score⟩ := finite_game a test
  let Q (l : L) (v u : V) := if v ∈ D ∧ d l v ≠ v ∧ d l v = u then (1:ℝ) else 0
  let P (v u : V) := ∑ l, p l * Q l v u
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro v u
    apply sum_nonneg
    intro l _
    apply mul_nonneg (nn l)
    unfold Q
    split <;> norm_num
  · intro v
    simp [P,Q]
  · intro v
    unfold P
    rw [sum_comm]
    calc
      _ ≤ ∑ l, p l * (if v ∈ D then 1 else 0) := by
        apply sum_le_sum
        intro l _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (choices_row (d l) D v) (nn l)
      _ = _ := by rw [← sum_mul, mass, one_mul]
  · intro f hf
    have hu := score ⟨f,hf⟩
    change 0 ≤ ∑ l, p l * ((K : ℝ) *
      (f.filter fun v => d l v ∈ f ∧ d l v ≠ v).card - 3 * (f.card : ℝ)) at hu
    have he : (∑ v ∈ f, ∑ u ∈ f, P v u) =
        ∑ l, p l * ((f.filter fun v => d l v ∈ f ∧ d l v ≠ v).card : ℝ) := by
      unfold P
      simp_rw [show ∀ v, (∑ u ∈ f, ∑ l, p l * Q l v u) =
        ∑ l, ∑ u ∈ f, p l * Q l v u from fun _ => sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      simp_rw [← mul_sum]
      exact congrArg (p l * ·) (choices_mass (d l) D f (sub f hf))
    rw [he, mul_sum]
    simp_rw [mul_sub, mul_left_comm (p _) (K:ℝ)] at hu
    rw [sum_sub_distrib, ← sum_mul, mass, one_mul] at hu
    have hf' : (0 : ℝ) < f.card := by exact_mod_cast pos f hf
    linarith

theorem scale_weights (h1 : PartnerBound) :
    ∃ K N : ℕ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    HasPolychromatic 2 3 E → ∀ D : Finset V, ∀ t : ℕ, N ≤ t →
    ∃ P : V → V → ℝ, (∀ v u, 0 ≤ P v u) ∧ (∀ v, P v v = 0) ∧
      (∀ v, (∑ u, P v u) ≤ if v ∈ D then 1 else 0) ∧
      ∀ e ∈ E, t ≤ (e ∩ D).card → (e ∩ D).card ≤ 2*t →
      ∀ f ⊆ e ∩ D, t < 4*f.card →
        2 * (f.card : ℝ) < (K : ℝ) * (∑ v ∈ f, ∑ u ∈ f, P v u) := by
  classical
  obtain ⟨K,N,hK,hs⟩ := h1
  refine ⟨K,N,hK,?_⟩
  intro V _ _ E h D t ht
  let F := D.powerset.filter fun f => t < 4*f.card ∧
    ∃ e ∈ E, f ⊆ e ∩ D ∧ t ≤ (e ∩ D).card ∧ (e ∩ D).card ≤ 2*t
  have sub (f) (hf : f ∈ F) : f ⊆ D := mem_powerset.mp (mem_filter.mp hf).1
  have pos (f) (hf : f ∈ F) : 0 < f.card := by
    have := (mem_filter.mp hf).2.1
    omega
  have test := hs V E h D t ht F fun _ hf => (mem_filter.mp hf).2
  obtain ⟨P,nn,diag,row,dense⟩ := choices_to_weights D F sub pos test
  refine ⟨P,nn,diag,row,?_⟩
  intro e he hlo hhi f hf big
  exact dense f (mem_filter.mpr ⟨mem_powerset.mpr (hf.trans inter_subset_right),
    big,e,he,hf,hlo,hhi⟩)


/-- Control every trace between two sizes with a common grouping. -/
def PartitionBound (E : Finset (Finset V)) (N U q : ℕ) : Prop :=
  ∀ X : Finset V, ∃ p : V → Fin q, ∀ e ∈ E,
    N ≤ (e ∩ X).card → (e ∩ X).card ≤ U →
    ∀ i, 4 * ((e ∩ X).filter fun v => p v = i).card ≤ (e ∩ X).card

theorem dyadic {n a m : ℕ} (hm : 0 < m) (ha : a ≤ n) (hu : n ≤ a * 2^m) :
    ∃ i : Fin m, a * 2^i.val ≤ n ∧ n ≤ 2*(a * 2^i.val) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, ← mul_assoc] at hu
    by_cases h : a * 2^m ≤ n
    · exact ⟨⟨m, by omega⟩, h, by change n ≤ 2*(a*2^m); omega⟩
    have hm' : 0 < m := by
      by_contra! hz
      have : m = 0 := by omega
      simp [this] at h
      omega
    obtain ⟨i,hi⟩ := ih hm' (le_of_not_ge h)
    exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

theorem partitions (h1 : PartnerBound) :
    ∃ K N : ℕ, 0 < K ∧ 0 < N ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
        HasPolychromatic 2 3 E → ∀ m : ℕ, 0 < m → PartitionBound E N (2^m) (K*m) := by
  classical
  obtain ⟨K,N,hK,hs⟩ := scale_weights h1
  refine ⟨K,N+1,hK,Nat.succ_pos _,?_⟩
  intro V _ _ E h m hm X
  let t (i : Fin m) := (N+1)*2^i.val
  have ht (i : Fin m) : N ≤ t i := le_trans (Nat.le_succ N)
    (Nat.le_mul_of_pos_right _ (by positivity))
  choose P nn diag row dense using fun i => hs V E h X (t i) (ht i)
  let W (v u : V) := (∑ i, P i v u) / (m : ℝ)
  have wnn (v u : V) : 0 ≤ W v u := div_nonneg
    (sum_nonneg fun i _ => nn i v u) (Nat.cast_nonneg m)
  have wd (v : V) : W v v = 0 := by simp [W, diag]
  have load (v : V) : (univ.filter fun _ : Fin m => v ∈ X).card ≤ m :=
    (card_filter_le _ _).trans (by simp)
  have budget := scale_sum hm (fun _ => X) P nn load row
  obtain ⟨p,hp⟩ := reverse_color W wnn wd budget (Nat.mul_pos hK hm) univ
  refine ⟨p, ?_⟩
  intro e he hlo hhi i
  have hu : (e ∩ X).card ≤ (N+1) * 2^m :=
    hhi.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨j,hj,hj'⟩ := dyadic hm hlo hu
  by_contra! hbig
  let f := (e ∩ X).filter fun v => p v = i
  have hd := dense j e he hj hj' f (filter_subset _ _) (lt_of_le_of_lt hj hbig)
  have mono := hp f (subset_univ f) i fun _ hv => (mem_filter.mp hv).2
  exact (not_lt_of_ge mono) (lt_of_lt_of_le hd (one_scale (K := K) hm P nn f j))

omit [DecidableEq V] in
theorem three_parts {t q : ℕ} (p : V → Fin q)
    (e : Finset V) (hne : 0 < e.card) (hq : 4*q*t ≤ e.card)
    (small : ∀ i, 4 * (e.filter fun v => p v = i).card ≤ e.card) :
    3 ≤ (univ.filter fun i => t ≤ (e.filter fun v => p v = i).card).card := by
  classical
  let a (i : Fin q) := (e.filter fun v => p v = i).card
  let G := univ.filter fun i => t ≤ a i
  change 3 ≤ G.card
  by_contra! h
  have hc : e.card = ∑ i, a i := card_eq_sum_card_fiberwise
    (f := p) (t := univ) (fun _ _ => mem_univ _)
  have he : 4 * e.card ≤ G.card * e.card + 4*q*t := by
    calc
      _ = ∑ i, 4 * a i := by rw [hc, mul_sum]
      _ ≤ ∑ i : Fin q, ((if t ≤ a i then e.card else 0) + 4*t) := by
        apply sum_le_sum
        intro i _
        have hi : 4 * a i ≤ e.card := small i
        split <;> omega
      _ = G.card * e.card + 4*q*t := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [G, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
        ring
  have hgr : G.card * e.card ≤ 2*e.card := Nat.mul_le_mul_right e.card (by omega)
  omega

/-- Rich colorings on a bounded interval of sizes. -/
theorem colors_in_band {N U q : ℕ} (hN : 0 < N) (hq : 0 < q)
    {E : Finset (Finset V)} (h : HasPolychromatic 2 3 E)
    (part : PartitionBound E N U q) (d : ℕ) (X : Finset V) :
    ∃ c : V → Fin (2^d), ∀ e ∈ E,
      N*(4*q)^d ≤ (e ∩ X).card → (e ∩ X).card ≤ U →
      ∀ j, ∃ v ∈ e ∩ X, c v = j := by
  classical
  induction d generalizing X with
  | zero =>
    simp only [pow_zero, mul_one]
    refine ⟨fun _ => 0, ?_⟩
    intro e _ he _ j
    obtain ⟨v,hv⟩ := card_pos.mp (hN.trans_le he)
    refine ⟨v,hv,?_⟩
    apply Fin.ext
    have bound := j.isLt
    norm_num at bound ⊢
  | succ d ih =>
    obtain ⟨p,hp⟩ := part X
    let A (i : Fin q) := X.filter fun v => p v = i
    choose b hb using fun i => ih (A i)
    let a (v : V) := b (p v) v
    let B (j : Fin (2^d)) := X.filter fun v => a v = j
    have count (e : Finset V) (he : e ∈ E)
        (hr : N*(4*q)^(d+1) ≤ (e ∩ X).card) (hu : (e ∩ X).card ≤ U)
        (j : Fin (2^d)) : 3 ≤ (e ∩ B j).card := by
      have lo : N ≤ (e ∩ X).card := (Nat.le_mul_of_pos_right _ (by positivity)).trans hr
      have big : 4*q*(N*(4*q)^d) ≤ (e ∩ X).card := by
        rw [pow_succ] at hr
        convert hr using 1
        ring
      have h3 := three_parts p (e ∩ X) (hN.trans_le lo) big (hp e he lo hu)
      refine h3.trans ((card_le_card ?_).trans (card_image_le (s := e ∩ B j) (f := p)))
      intro i hi
      have low : N*(4*q)^d ≤ (e ∩ A i).card := by
        unfold A
        rw [inter_filter]
        exact (mem_filter.mp hi).2
      have up : (e ∩ A i).card ≤ U := by
        unfold A
        rw [inter_filter]
        exact (card_filter_le _ _).trans hu
      obtain ⟨v, hv, hc⟩ := hb i e he low up j
      obtain ⟨hve, hva⟩ := mem_inter.mp hv
      have hvp : p v = i := (mem_filter.mp hva).2
      exact mem_image.mpr ⟨v, mem_inter.mpr ⟨hve, mem_filter.mpr
        ⟨(mem_filter.mp hva).1, show b (p v) v = j by rw [hvp,hc]⟩⟩, hvp⟩
    choose s hs using fun j => h (B j)
    let w : (Fin (2^d) × Fin 2) ≃ Fin (2^(d+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    refine ⟨fun v => w (a v, s (a v) v), ?_⟩
    intro e he hr hu z
    obtain ⟨⟨j,l⟩,rfl⟩ := w.surjective z
    obtain ⟨v,hv,hc⟩ := hs j e he (count e he hr hu j) l
    obtain ⟨hve,hvb⟩ := mem_inter.mp hv
    have hva : a v = j := (mem_filter.mp hvb).2
    exact ⟨v, mem_inter.mpr ⟨hve,(mem_filter.mp hvb).1⟩, by simp only [hva,hc]⟩

omit [DecidableEq V] in
/-- Bundle old colors into k groups with at least t witnesses per group. -/
theorem bundle {k t m : ℕ} (hk : 0 < k) (ht : 0 < t) (h : k*t ≤ m)
    (c : V → Fin m) :
    ∃ p : V → Fin k, ∀ e : Finset V, (∀ j, ∃ v ∈ e, c v = j) →
      ∀ i, t ≤ (e.filter fun v => p v = i).card := by
  classical
  let _ : Nonempty (Fin k × Fin t) := ⟨(⟨0,hk⟩,⟨0,ht⟩)⟩
  have hc : Fintype.card (Fin k × Fin t) ≤ Fintype.card (Fin m) := by simpa using h
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le hc
  let a := Function.invFun w
  refine ⟨fun v => (a (c v)).1, ?_⟩
  intro e he i
  have hu : (univ : Finset (Fin t)) ⊆
      (e.filter fun v => (a (c v)).1 = i).image fun v => (a (c v)).2 := by
    intro j _
    obtain ⟨v,hv,eq⟩ := he (w (i,j))
    have hpair : a (c v) = (i,j) := by
      rw [eq]
      exact Function.leftInverse_invFun w.injective _
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, congrArg Prod.fst hpair⟩,
      congrArg Prod.snd hpair⟩
  simpa only [card_univ, Fintype.card_fin] using (card_le_card hu).trans card_image_le

/-- Use a pair of final colors on each cell of a square array.
Small traces use every row. One row supplies all colors to a large trace. -/
theorem glue {k r R : ℕ} (hk : 0 < k) {E : Finset (Finset V)} (h : HasPolychromatic 2 3 E)
    (X : Finset V) (a : V → Fin k)
    (rows : ∀ e ∈ E, r ≤ (e ∩ X).card → (e ∩ X).card ≤ k*R →
      ∀ i, 2*k+1 ≤ ((e ∩ X).filter fun v => a v = i).card)
    (next : HasPolychromatic (3*k) R E) :
    ∃ c : V → Fin k, ∀ e ∈ E, r ≤ (e ∩ X).card → ∀ i, ∃ v ∈ e ∩ X, c v = i := by
  classical
  let A (i : Fin k) := X.filter fun v => a v = i
  choose d hd using fun i => next (A i)
  choose b hb using fun i =>
    bundle hk (t := 3) (by decide) (Nat.mul_comm k 3).le (d i)
  let B (i j : Fin k) := (A i).filter fun v => b i v = j
  choose s hs using fun i j => h (B i j)
  let c (v : V) := if s (a v) (b (a v) v) v = 0 then a v else b (a v) v
  have cell (e : Finset V) (he : e ∈ E) (i j : Fin k) (hm : 3 ≤ (e ∩ B i j).card) :
      (∃ v ∈ e ∩ X, c v = i) ∧ (∃ v ∈ e ∩ X, c v = j) := by
    have occurs (l : Fin 2) : ∃ v ∈ e ∩ X, c v = if l = 0 then i else j := by
      obtain ⟨v,hv,hc⟩ := hs i j e he hm l
      obtain ⟨hve,hvb⟩ := mem_inter.mp hv
      obtain ⟨hva,hvj⟩ := mem_filter.mp hvb
      obtain ⟨hvx,hvi⟩ := mem_filter.mp hva
      exact ⟨v,mem_inter.mpr ⟨hve,hvx⟩,by simp only [c,hvi,hvj,hc]⟩
    exact ⟨by simpa using occurs 0, by simpa using occurs 1⟩
  refine ⟨c, ?_⟩
  intro e he hr z
  by_cases hu : (e ∩ X).card ≤ k*R
  · have hh : (univ : Finset (Fin k)).card * 2 < (e ∩ A z).card := by
      unfold A
      rw [inter_filter, card_univ, Fintype.card_fin, mul_comm]
      exact rows e he hr hu z
    obtain ⟨j,_,hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := b z) (fun _ _ => mem_univ _) hh
    exact (cell e he z j (by unfold B; rw [inter_filter]; exact hj)).1
  · have hh : (univ : Finset (Fin k)).card * R < (e ∩ X).card := by simpa using not_le.mp hu
    obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := a) (fun _ _ => mem_univ _) hh
    have hR : R ≤ (e ∩ A i).card := by
      unfold A
      rw [inter_filter]
      exact hi.le
    have h3 := hb i (e ∩ A i) (hd i e he hR) z
    exact (cell e he i z (by unfold B; rw [inter_filter]; exact h3)).2

theorem enough_colors {k : ℕ} (hk : 0 < k) : k * (2*k+1) ≤ 2^(2*k) := by
  have two : 2*k ≤ 2^k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [pow_succ]
      by_cases h : k = 0
      · subst k
        decide
      · have := ih (by omega)
        omega
  rw [Nat.mul_comm 2 k, Nat.pow_mul]
  exact le_trans (b := (2*k)^2) (by nlinarith) (Nat.pow_le_pow_left two 2)

theorem sizes {K N k : ℕ} (hk : 0 < k) :
    let C := 256*(K+N+1)
    let m := 10*C*k^2
    k * 2^(C*(3*k)^2) ≤ 2^m ∧
    N*(4*(K*m))^(2*k) ≤ 2^(C*k^2) := by
  let A := K+N+1
  let C := 256*A
  let m := 10*C*k^2
  have hA : 1 ≤ A := Nat.succ_pos _
  have kp : k ≤ k^2 := by nlinarith
  have ck : k^2 ≤ C*k^2 := Nat.le_mul_of_pos_left _ (by unfold C; omega)
  have ex (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le
  constructor
  · calc
      _ ≤ 2^k * 2^(C*(3*k)^2) := Nat.mul_le_mul_right _ (ex k)
      _ = 2^(k + C*(3*k)^2) := (pow_add _ _ _).symm
      _ ≤ 2^m := by
        apply Nat.pow_le_pow_right (by decide)
        unfold m
        nlinarith only [kp, ck]
  · have aK : K ≤ A := by unfold A; omega
    have aN : N ≤ A := by unfold A; omega
    have hq : 4*(K*m) ≤ 2^(14 + A + A + k + k) := by
      calc
        _ = 10240*K*A*k*k := by unfold m C; ring
        _ ≤ 2^14 * 2^A * 2^A * 2^k * 2^k :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by decide) (aK.trans (ex A))) (ex A)) (ex k)) (ex k)
        _ = _ := by simp only [pow_add]
    have hak : A ≤ A*k := Nat.le_mul_of_pos_right _ hk
    have hak' : A*k ≤ A*k^2 := Nat.mul_le_mul_left A kp
    have hk' : k^2 ≤ A*k^2 := Nat.le_mul_of_pos_left _ hA
    calc
      _ ≤ 2^A * (2^(14 + A + A + k + k))^(2*k) :=
        Nat.mul_le_mul (aN.trans (ex A)) (Nat.pow_le_pow_left hq _)
      _ = 2^(A + (14+A+A+k+k)*(2*k)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^(C*k^2) := by
        apply Nat.pow_le_pow_right (by decide)
        unfold C
        nlinarith only [kp, hak, hak', hk']

/-- Work backwards in the number of colors on a fixed vertex type.
The large-trace case uses the statement with three times as many colors. -/
theorem descent (hp : PartnerBound) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
        HasPolychromatic 2 3 E → HasPolychromatic k (2^(C*k^2)) E := by
  obtain ⟨K,N,hK,hN,hpart⟩ := partitions hp
  let C := 256*(K+N+1)
  refine ⟨C,?_⟩
  intro k hk V _ _ E h
  suffices goal : ∀ n l : ℕ, 0 < l → Fintype.card V ≤ l+n →
      HasPolychromatic l (2^(C*l^2)) E from
    goal (Fintype.card V) k hk (by omega)
  intro n
  induction n with
  | zero =>
    intro l hl small X
    refine ⟨fun _ => ⟨0,hl⟩, ?_⟩
    intro e _ he
    have hc : l^2 ≤ C*l^2 := Nat.le_mul_of_pos_left _ (by unfold C; positivity)
    have hl' : l ≤ l^2 := by nlinarith
    have ht : C*l^2 < 2^(C*l^2) := Nat.lt_two_pow_self
    have hu := card_le_univ (e ∩ X)
    omega
  | succ n ih =>
    intro l hl small X
    let m := 10*C*l^2
    have hm : 0 < m := by unfold m C; positivity
    obtain ⟨hhi,hlo⟩ := sizes (K := K) (N := N) hl
    have hi := hpart V E h m hm
    obtain ⟨c,hc⟩ := colors_in_band hN (Nat.mul_pos hK hm) h hi (2*l) X
    obtain ⟨a,ha⟩ := bundle hl (Nat.succ_pos _) (enough_colors hl) c
    have next : HasPolychromatic (3*l) (2^(C*(3*l)^2)) E :=
      ih (3*l) (by omega) (by omega)
    apply glue hl h X a _ next
    intro e he low high
    exact ha _ (hc e he (hlo.trans low) (high.trans hhi))

theorem from_partners (hp : PartnerBound) : type_of% @OMA.S_mo_332985.main := by
  obtain ⟨C,h⟩ := descent hp
  exact ⟨2^(C*3^2), h 3 (by decide)⟩

namespace Records
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype I]

/-- Number of marked points of a row strictly before a vertex. -/
def hits (r : V → ℕ) (S A : Finset V) (v : V) : ℕ :=
  (A.filter fun u => u ∈ S ∧ r u < r v).card

theorem hits_mono (r : V → ℕ) (S A : Finset V) {v u : V} (h : r v ≤ r u) :
    hits r S A v ≤ hits r S A u := by
  apply card_le_card
  intro z hz
  obtain ⟨e,hs,hr⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨e,hs,hr.trans_le h⟩

theorem hits_strict (r : V → ℕ) (S A : Finset V) {v u : V} (h : r v < r u)
    (hs : v ∈ S) (ha : v ∈ A) :
    hits r S A v < hits r S A u := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨e,hm,hr⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨e,hm,hr.trans h⟩
  · intro sub
    have := sub (show v ∈ A.filter fun z => z ∈ S ∧ r z < r u from
      mem_filter.mpr ⟨ha,hs,h⟩)
    exact lt_irrefl _ (mem_filter.mp this).2.2

def deg (A : I → Finset V) (w : I → ℝ) (v : V) : ℝ :=
  ∑ i, if v ∈ A i then w i else 0

def co (A : I → Finset V) (w : I → ℝ) (v u : V) : ℝ :=
  ∑ i, if v ∈ A i ∧ u ∈ A i then w i else 0

/-- Weight at u of the rows already hit more than j times before v. -/
def seen (A : I → Finset V) (w : I → ℝ) (r : V → ℕ) (S : Finset V)
    (j : ℕ) (v u : V) : ℝ :=
  ∑ i, if u ∈ A i ∧ j < hits r S (A i) v then w i else 0

/-- Weight of links to u created if v is marked. -/
def link (A : I → Finset V) (w : I → ℝ) (r : V → ℕ) (S : Finset V)
    (j : ℕ) (v u : V) : ℝ :=
  ∑ i, if v ∈ A i ∧ u ∈ A i ∧ hits r S (A i) v = j then w i else 0

variable (A : I → Finset V) (w : I → ℝ) (r : V → ℕ) (S : Finset V)

theorem seen_nonneg (hw : ∀ i, 0 ≤ w i) (j : ℕ) (v u : V) : 0 ≤ seen A w r S j v u := by
  exact sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl

theorem seen_mono (hw : ∀ i, 0 ≤ w i) (j : ℕ) {v z : V} (hz : r v ≤ r z) (u : V) :
    seen A w r S j v u ≤ seen A w r S j z u := by
  apply sum_le_sum
  intro i _
  split
  next h => rw [if_pos ⟨h.1,h.2.trans_le (hits_mono r S _ hz)⟩]
  next => exact ite_nonneg (hw i) le_rfl

theorem link_le (hw : ∀ i, 0 ≤ w i) (j : ℕ) (v u : V) :
    link A w r S j v u ≤ co A w u v := by
  apply sum_le_sum
  intro i _
  split
  next h => rw [if_pos ⟨h.2.1,h.1⟩]
  next => exact ite_nonneg (hw i) le_rfl

theorem link_charged (hw : ∀ i, 0 ≤ w i) (j : ℕ) {v z : V}
    (hv : v ∈ S) (hz : r v < r z) (u : V) :
    seen A w r S j v u + link A w r S j v u ≤ seen A w r S j z u := by
  unfold seen link
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next h =>
    rw [if_neg (fun l => (ne_of_lt h.2) l.2.2.symm), add_zero,
      if_pos ⟨h.1,h.2.trans_le (hits_mono r S _ hz.le)⟩]
  next =>
    rw [zero_add]
    split
    next h =>
      have hhit := hits_strict r S (A i) hz hv h.1
      rw [if_pos ⟨h.2.1,h.2.2 ▸ hhit⟩]
    next => exact ite_nonneg (hw i) le_rfl

theorem links_before (hw : ∀ i, 0 ≤ w i) (hr : Function.Injective r)
    (j : ℕ) (u : V) (T : Finset V) (hT : T ⊆ S) (z : V) (hz : ∀ v ∈ T, r v < r z) :
    (∑ v ∈ T, link A w r S j v u) ≤ seen A w r S j z u := by
  classical
  induction T using Finset.strongInductionOn generalizing z with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      exact seen_nonneg A w r S hw j z u
    obtain ⟨v,hv,hm⟩ := exists_max_image T r h
    have low (x) (hx : x ∈ T.erase v) : r x < r v :=
      lt_of_le_of_ne (hm _ (mem_erase.mp hx).2) (hr.ne (mem_erase.mp hx).1)
    rw [← sum_erase_add _ _ hv]
    exact (add_le_add_left (ih _ (erase_ssubset hv) ((erase_subset _ _).trans hT) v low)
      _).trans (link_charged A w r S hw j (hT hv) (hz v hv) u)

def ask [Fintype V] (c : V → ℝ) (j : ℕ) (b : ℝ) (v : V) : ℝ :=
  ∑ u, if r v < r u ∧ seen A w r S j v u ≤ b * c u then link A w r S j v u else 0

variable (c : V → ℝ)

theorem links_cut (hw : ∀ i, 0 ≤ w i) (hr : Function.Injective r)
    (hc : ∀ u, 0 ≤ c u) (pair : ∀ u v, u ≠ v → co A w u v ≤ c u)
    (j : ℕ) {b : ℝ} (hb : 0 ≤ b) (u : V) :
    (∑ v ∈ S, if r v < r u ∧ seen A w r S j v u ≤ b*c u
      then link A w r S j v u else 0) ≤ (b+1)*c u := by
  classical
  rw [← sum_filter]
  let T := S.filter fun v => r v < r u ∧ seen A w r S j v u ≤ b*c u
  change (∑ v ∈ T, link A w r S j v u) ≤ _
  rcases T.eq_empty_or_nonempty with ht | ht
  · rw [ht, sum_empty]
    exact mul_nonneg (by positivity) (hc u)
  obtain ⟨v,hv,hm⟩ := exists_max_image T r ht
  obtain ⟨hvu,hcut⟩ := (mem_filter.mp hv).2
  have hne : u ≠ v := fun e => (ne_of_lt hvu) (congrArg r e.symm)
  have low (x) (hx : x ∈ T.erase v) : r x < r v :=
    lt_of_le_of_ne (hm _ (mem_erase.mp hx).2) (hr.ne (mem_erase.mp hx).1)
  have hT : T.erase v ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  rw [← sum_erase_add _ _ hv, add_mul, one_mul]
  exact add_le_add ((links_before A w r S hw hr j u _ hT v low).trans hcut)
    ((link_le A w r S hw j v u).trans (pair u v hne))

variable [Fintype V]

theorem ask_nonneg (hw : ∀ i, 0 ≤ w i) (j : ℕ) (b : ℝ) (v : V) :
    0 ≤ ask A w r S c j b v := by
  apply sum_nonneg
  intro u _
  apply ite_nonneg _ le_rfl
  exact sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl

theorem ask_budget (hw : ∀ i, 0 ≤ w i) (hr : Function.Injective r)
    (hc : ∀ u, 0 ≤ c u) (pair : ∀ u v, u ≠ v → co A w u v ≤ c u)
    (j : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∑ v ∈ S, ask A w r S c j b v) ≤ (b+1)*(∑ u, c u) := by
  unfold ask
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun u _ => links_cut A w r S c hw hr hc pair j hb u

omit [DecidableEq V] [Fintype V] in
theorem pair_count (hr : Function.Injective r) (Z : Finset V) :
    2 * (∑ v ∈ Z, ∑ u ∈ Z, if r v < r u then (1:ℝ) else 0)
      = (Z.card : ℝ)^2 - Z.card := by
  classical
  let L (v u : V) : ℝ := if r v < r u then 1 else 0
  have one (v u : V) : L v u + L u v = 1 - (if v = u then 1 else 0) := by
    rcases lt_trichotomy (r v) (r u) with h | h | h
    · simp [L,h,not_lt_of_ge h.le,show v ≠ u from fun e => (ne_of_lt h) (congrArg r e)]
    · rw [hr h]
      simp [L]
    · simp [L,h,not_lt_of_ge h.le,show v ≠ u from fun e => (ne_of_gt h) (congrArg r e)]
  have row (v : V) (hv : v ∈ Z) : (∑ u ∈ Z, (L v u + L u v)) = (Z.card : ℝ) - 1 := by
    simp_rw [one, sum_sub_distrib]
    simp [hv]
  have tot := sum_congr (s₁ := Z) (s₂ := Z) rfl row
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at tot
  have sym : (∑ v ∈ Z, ∑ u ∈ Z, L u v) = ∑ v ∈ Z, ∑ u ∈ Z, L v u := sum_comm
  rw [sym] at tot
  change 2 * (∑ v ∈ Z, ∑ u ∈ Z, L v u) = _
  linarith

omit [DecidableEq V] [Fintype V] in
theorem cut_pairs (hr : Function.Injective r) (Z : Finset V) {l : ℝ} (hl : 1 ≤ l) :
    (Z.card : ℝ) ≤ l + 2/l * (∑ v ∈ Z, ∑ u ∈ Z, if r v < r u then (1:ℝ) else 0) := by
  rw [div_mul_eq_mul_div, pair_count r hr, ← sub_le_iff_le_add',
    le_div_iff₀ (by linarith : 0 < l)]
  have := sq_nonneg ((Z.card : ℝ) - l)
  have := mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (α := ℝ) Z.card)
  nlinarith

def slab (T : Finset V) (j : ℕ) (i : I) : Finset V :=
  T.filter fun v => v ∈ A i ∧ hits r S (A i) v = j

def started (j : ℕ) : ℝ :=
  ∑ i, if j ≤ ((A i) ∩ S).card then w i else 0

def beforeMass (j : ℕ) (v : V) : ℝ :=
  ∑ i, if v ∈ A i ∧ j ≤ hits r S (A i) v then w i else 0

omit [Fintype V] in
theorem split_mass (T : Finset V) (j : ℕ) :
    (∑ v ∈ T, beforeMass A w r S j v) =
    (∑ v ∈ T, seen A w r S j v v) +
      (∑ i, w i * ((slab A r S T j i).card : ℝ)) := by
  have one (v : V) :
      beforeMass A w r S j v = seen A w r S j v v +
        ∑ i, if v ∈ A i ∧ hits r S (A i) v = j then w i else 0 := by
    unfold beforeMass seen
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : v ∈ A i
    · rcases lt_trichotomy j (hits r S (A i) v) with e | e | e
      · simp [h,e,e.le,e.ne']
      · simp [h,e]
      · simp [h, e.ne,not_le.mpr e,not_lt.mpr e.le]
    · simp [h]
  simp_rw [one]
  rw [sum_add_distrib, sum_comm (s := T) (t := univ)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

omit [Fintype V] in
theorem slab_pairs (T : Finset V) (j : ℕ) :
    (∑ i, w i * (∑ v ∈ slab A r S T j i, ∑ u ∈ slab A r S T j i,
      if r v < r u then (1:ℝ) else 0)) =
    ∑ v ∈ T, ∑ u ∈ T, ∑ i, if v ∈ A i ∧ hits r S (A i) v = j ∧
        u ∈ A i ∧ hits r S (A i) u = j ∧ r v < r u then w i else 0 := by
  conv_rhs =>
    arg 2
    ext v
    rw [sum_comm]
  rw [sum_comm (s := T) (t := univ)]
  apply sum_congr rfl
  intro i _
  unfold slab
  simp_rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ A i ∧ hits r S (A i) v = j
  · rw [if_pos hv]
    apply sum_congr rfl
    intro u _
    simp [hv.1,hv.2, mul_ite, ite_and]
  · have hh (u : V) : ¬(v ∈ A i ∧ hits r S (A i) v = j ∧
        u ∈ A i ∧ hits r S (A i) u = j ∧ r v < r u) :=
      fun h => hv ⟨h.1,h.2.1⟩
    simp [hv,hh]

theorem slab_budget (hw : ∀ i, 0 ≤ w i) (hc : ∀ u, 0 ≤ c u)
    (T : Finset V) (j : ℕ) {b H : ℝ} (hH : 0 ≤ H)
    (cut : ∀ u ∈ T, seen A w r S j u u ≤ b*c u)
    (cap : ∀ v ∈ T, ask A w r S c j b v ≤ H*c v) :
    (∑ i, w i * (∑ v ∈ slab A r S T j i, ∑ u ∈ slab A r S T j i,
      if r v < r u then (1:ℝ) else 0)) ≤ H * ∑ u, c u := by
  rw [slab_pairs]
  calc
    _ ≤ ∑ v ∈ T, ask A w r S c j b v := by
      apply sum_le_sum
      intro v _
      unfold ask
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T) ?_)
      · apply sum_le_sum
        intro u hu
        by_cases h : r v < r u
        · have hs := (seen_mono A w r S hw j h.le u).trans (cut u hu)
          rw [if_pos ⟨h,hs⟩]
          unfold link
          apply sum_le_sum
          intro i _
          split
          next e => rw [if_pos ⟨e.1,e.2.2.1,e.2.1⟩]
          next => exact ite_nonneg (hw i) le_rfl
        · simp [h]
      · intro u _ _
        exact ite_nonneg (sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl) le_rfl
    _ ≤ H * ∑ v ∈ T, c v := by rw [mul_sum]; exact sum_le_sum cap
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun v _ _ => hc v) hH

omit [Fintype V] [Fintype I] in
theorem slab_started (T : Finset V) (j : ℕ) (i : I) (h : (slab A r S T j i).Nonempty) :
    j ≤ (A i ∩ S).card := by
  obtain ⟨v,hv⟩ := h
  have he : hits r S (A i) v = j := (mem_filter.mp hv).2.2
  rw [← he]
  exact card_le_card fun _ h => mem_inter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem mass_budget (hw : ∀ i, 0 ≤ w i) (hr : Function.Injective r) (hc : ∀ u, 0 ≤ c u)
    (T : Finset V) (j : ℕ) {b H l : ℝ} (hb : 0 ≤ b) (hH : 0 ≤ H) (hl : 1 ≤ l)
    (cut : ∀ u ∈ T, seen A w r S j u u ≤ b*c u)
    (cap : ∀ v ∈ T, ask A w r S c j b v ≤ H*c v) :
    (∑ v ∈ T, beforeMass A w r S j v) ≤
      b * (∑ u, c u) + (l * started A w S j + 2/l * (H * ∑ u, c u)) := by
  rw [split_mass]
  apply add_le_add
  · have hs := sum_le_sum cut
    rw [← mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun v _ _ => hc v) hb)
  · have hn : 0 ≤ 2/l := by
      have : 0 ≤ l := by linarith
      positivity
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (slab_budget A w r S c hw hc T j hH cut cap) hn))
    unfold started
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rcases (slab A r S T j i).eq_empty_or_nonempty with h | h
    · simp only [h,card_empty,Nat.cast_zero,mul_zero,sum_empty,add_zero]
      exact mul_nonneg (by linarith) (ite_nonneg (hw i) le_rfl)
    rw [if_pos (slab_started A r S T j i h)]
    refine (mul_le_mul_of_nonneg_left (cut_pairs r hr (slab A r S T j i) hl) (hw i)).trans ?_
    exact le_of_eq (by ring)

/-- The two exclusion tests and the test for an earlier monochromatic pair. -/
def keep (b H G : ℝ) : Finset V :=
  univ.filter fun v => seen A w r S 1 v v ≤ c v ∧
    ask A w r S c 0 b v ≤ H*c v ∧ ask A w r S c 1 1 v ≤ G*c v

omit [Fintype V] in
theorem deg_nonneg (hw : ∀ i, 0 ≤ w i) (v : V) : 0 ≤ deg A w v := by
  exact sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl

theorem keep_bound (hw : ∀ i, 0 ≤ w i) (hr : Function.Injective r)
    (hc : ∀ u, 0 ≤ c u)
    {b H G l L d : ℝ} (hb : 0 ≤ b) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hl : 1 ≤ l) (hL : 1 ≤ L) (hd : 0 ≤ d)
    (dom : ∀ v, deg A w v ≤ d*(b*c v)) :
    (∑ v ∈ keep A w r S c b H G, deg A w v) ≤
      (b * (∑ v, c v) + (l * (∑ i, w i) + 2/l * (H * ∑ v, c v))) +
      d * ((∑ v, c v) + (L * started A w S 1 + 2/L * (G * ∑ v, c v))) := by
  classical
  let T := keep A w r S c b H G
  let T' := T.filter fun v => seen A w r S 0 v v ≤ b * c v
  have cap (v) (hv : v ∈ T) := (mem_filter.mp hv).2
  have h0 := mass_budget A w r S c hw hr hc T' 0 hb hH hl
    (fun v hv => (mem_filter.mp hv).2)
    (fun v hv => (cap v (mem_filter.mp hv).1).2.1)
  have h1 := mass_budget A w r S c hw hr hc T 1 (b := 1) zero_le_one hG hL
    (fun v hv => by rw [one_mul]; exact (cap v hv).1)
    (fun v hv => (cap v hv).2.2)
  have zeroMass (v : V) : beforeMass A w r S 0 v = deg A w v := by
    simp [beforeMass,deg]
  have zeroStart : started A w S 0 = ∑ i, w i := by simp [started]
  simp_rw [zeroMass,zeroStart] at h0
  rw [one_mul] at h1
  refine le_trans ?_ (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hd))
  unfold T'
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  change deg A w v ≤ _ + d * seen A w r S 0 v v
  split
  · exact le_add_of_nonneg_right (mul_nonneg hd (seen_nonneg A w r S hw _ _ _))
  next h =>
    rw [zero_add]
    exact (dom v).trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) hd)

theorem predictable {T : Finset V} {v : V}
    (ht : ∀ u, r u < r v → (u ∈ S ↔ u ∈ T)) (j : ℕ) (b : ℝ) :
    (∀ u, seen A w r S j v u = seen A w r T j v u) ∧
    ask A w r S c j b v = ask A w r T c j b v := by
  have hh (i : I) : hits r S (A i) v = hits r T (A i) v := by
    unfold hits
    congr 1
    apply filter_congr
    intro u _
    by_cases h : r u < r v
    · simp [ht u h]
    · simp [h]
  unfold ask seen link
  simp only [hh]
  exact ⟨fun _ => trivial, trivial⟩

theorem keep_agree {T : Finset V} {v : V}
    (ht : ∀ u, r u < r v → (u ∈ S ↔ u ∈ T)) (b H G : ℝ) :
    v ∈ keep A w r S c b H G ↔ v ∈ keep A w r T c b H G := by
  obtain ⟨_,h0⟩ := predictable A w r S c ht 0 b
  obtain ⟨hs,h1⟩ := predictable A w r S c ht 1 1
  simp only [keep, mem_filter, h0, h1, hs]

/- Finite Bernoulli averages. -/
def prob (p : ℝ) (X : Finset V) : ℝ :=
  ∏ v, if v ∈ X then p else 1-p

def avg (p : ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ X, prob p X * f X

section Averages

variable {p : ℝ} {a : ℝ} {f g : Finset V → ℝ}

theorem prob_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (X : Finset V) : 0 ≤ prob p X :=
  prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp')

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ X, f X ≤ g X) :
    avg p f ≤ avg p g :=
  sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hf X) (prob_nonneg hp hp' X)

theorem avg_congr (hf : ∀ X, f X = g X) : avg p f = avg p g := by
  rw [funext hf]

theorem avg_mul (a : ℝ) (f : Finset V → ℝ) :
    avg p (fun X => a * f X) = a * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_add (f g : Finset V → ℝ) :
    avg p (fun X => f X + g X) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : Finset V → ℝ) :
    avg p (fun X => f X - g X) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_sum {J : Type} (s : Finset J) (f : Finset V → J → ℝ) :
    avg p (fun X => ∑ i ∈ s, f X i) = ∑ i ∈ s, avg p (fun X => f X i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_prod (p : ℝ) (a b : V → ℝ) :
    avg p (fun X => ∏ v, if v ∈ X then a v else b v) =
      ∏ v, (p*a v + (1-p)*b v) := by
  rw [prod_add, powerset_univ]
  unfold avg
  apply sum_congr rfl
  intro X _
  unfold prob
  rw [← prod_mul_distrib]
  have e (v : V) : (if v ∈ X then p else 1-p) * (if v ∈ X then a v else b v) =
      if v ∈ X then p*a v else (1-p)*b v := by
    split <;> rfl
  simp_rw [e]
  rw [prod_ite]
  have eq : univ.filter (fun v => v ∈ X) = X := by ext; simp
  have eq' : univ.filter (fun v => v ∉ X) = univ \ X := by ext; simp
  rw [eq,eq']

theorem avg_const (p a : ℝ) :
    avg p (fun _ : Finset V => a) = a := by
  have h := avg_prod p (fun _ : V => (1:ℝ)) (fun _ => 1)
  have he : p*1 + (1-p)*1 = 1 := by ring
  simp only [ite_self,prod_const_one,he] at h
  simpa only [mul_one,h] using (avg_mul (p := p) a (fun _ : Finset V => 1))

end Averages

theorem coin (p : ℝ) (v : V) (f : Finset V → ℝ)
    (same : ∀ X, f (insert v X) = f X) :
    avg p (fun X => if v ∈ X then f X else 0) = p * avg p f := by
  classical
  let T := univ.erase v
  have hn : v ∉ T := notMem_erase _ _
  have split (g : Finset V → ℝ) :
      avg p g = ∑ Y ∈ T.powerset, (prob p Y * g Y + prob p (insert v Y) * g (insert v Y)) := by
    unfold avg
    rw [sum_add_distrib, ← sum_powerset_insert hn (fun Z => prob p Z * g Z)]
    unfold T
    rw [insert_erase (mem_univ _), powerset_univ]
  rw [split,split,mul_sum]
  apply sum_congr rfl
  intro Y hY
  have hy : v ∉ Y := fun hv => hn (mem_powerset.mp hY hv)
  have rel : (1-p)*prob p (insert v Y) = p*prob p Y := by
    unfold prob
    rw [← prod_erase_mul _ _ (mem_univ v), ← prod_erase_mul (univ : Finset V)
      (fun z => if z ∈ Y then p else 1-p) (mem_univ v)]
    have eq : (∏ z ∈ T, if z ∈ insert v Y then p else 1-p) =
        ∏ z ∈ T, if z ∈ Y then p else 1-p :=
      prod_congr rfl fun z hz => by simp [(mem_erase.mp hz).1]
    unfold T at eq
    rw [eq, if_pos (mem_insert_self _ _),if_neg hy]
    ring
  simp only [hy, if_false,mem_insert_self,if_true,same,mul_zero,zero_add]
  linear_combination f Y * rel

theorem coin_one (p : ℝ) (v : V) :
    avg p (fun X => if v ∈ X then (1:ℝ) else 0) = p := by
  simpa only [avg_const,mul_one] using coin p v (fun _ => 1) (fun _ => rfl)

theorem ask_average (hw : ∀ i, 0 ≤ w i) (hr : Function.Injective r)
    (hc : ∀ u, 0 ≤ c u) (pair : ∀ u v, u ≠ v → co A w u v ≤ c u)
    (j : ℕ) {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1) (J : Finset V) :
    p * avg p (fun Y => ∑ v ∈ J, ask A w r (J ∩ Y) c j b v) ≤ (b+1)*(∑ u, c u) := by
  let f (v : V) (Y : Finset V) := ask A w r (J ∩ Y) c j b v
  have inv (v : V) (Y : Finset V) : f v (insert v Y) = f v Y := by
    refine (predictable A w r (J ∩ insert v Y) c
      (T := J ∩ Y) (v := v) ?_ j b).2
    intro u hu
    have ne : u ≠ v := fun e => hu.ne (congrArg r e)
    simp [ne]
  have h : p * avg p (fun Y => ∑ v ∈ J, f v Y) =
      avg p (fun Y => ∑ v ∈ J ∩ Y, f v Y) := by
    simp_rw [← sum_ite_mem J _ (fun v => f v _)]
    rw [avg_sum, avg_sum, mul_sum]
    exact sum_congr rfl fun v _ => (coin p v (f v) (inv v)).symm
  change p * avg p (fun Y => ∑ v ∈ J, f v Y) ≤ _
  rw [h, ← avg_const (V := V) p ((b+1)*(∑ u, c u))]
  exact avg_mono hp hp' fun Y => ask_budget A w r (J ∩ Y) c hw hr hc pair j hb

theorem excluded (hw : ∀ i, 0 ≤ w i)
    {b H G : ℝ} (hH : 0 < H) (hG : 0 < G) (J : Finset V) :
    (∑ v ∈ J \ keep A w r S c b H G, c v) ≤
      (∑ v ∈ J, seen A w r S 1 v v) +
      (H⁻¹ * (∑ v ∈ J, ask A w r S c 0 b v) +
        G⁻¹ * (∑ v ∈ J, ask A w r S c 1 1 v)) := by
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  let q (v : V) := seen A w r S 1 v v + (H⁻¹ * ask A w r S c 0 b v +
      G⁻¹ * ask A w r S c 1 1 v)
  have nonneg (v : V) : 0 ≤ q v :=
    add_nonneg (seen_nonneg A w r S hw _ _ _) (add_nonneg
      (mul_nonneg (by positivity) (ask_nonneg A w r S c hw _ _ _))
      (mul_nonneg (by positivity) (ask_nonneg A w r S c hw _ _ _)))
  refine le_trans (sum_le_sum (g := q) ?_)
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun v _ _ => nonneg v))
  intro v hv
  have hs := seen_nonneg A w r S hw 1 v v
  have ha := mul_nonneg (inv_nonneg.mpr hH.le) (ask_nonneg A w r S c hw 0 b v)
  have hd := mul_nonneg (inv_nonneg.mpr hG.le) (ask_nonneg A w r S c hw 1 1 v)
  have bad := (mem_sdiff.mp hv).2
  simp only [keep,mem_filter,mem_univ,true_and] at bad
  unfold q
  by_cases e : seen A w r S 1 v v ≤ c v
  · by_cases a : ask A w r S c 0 b v ≤ H*c v
    · have h : c v ≤ G⁻¹ * ask A w r S c 1 1 v :=
        (le_inv_mul_iff₀ hG).mpr (le_of_not_ge (fun d => bad ⟨e,a,d⟩))
      linarith
    · have h := (le_inv_mul_iff₀ hH).mpr (le_of_not_ge a)
      linarith
  · linarith

/-- Conditioning on the inclusion of a fixed set, without a division. -/
theorem avg_inclusion (p : ℝ) (U : Finset V) (a : V → ℝ) :
    avg p (fun X => if U ⊆ X then ∏ v ∈ X, a v else 0) =
      ∏ v, (p*a v + (1-p)*(if v ∈ U then 0 else 1)) := by
  rw [← avg_prod]
  apply avg_congr
  intro X
  rw [prod_ite,filter_mem_eq_inter,univ_inter]
  by_cases h : U ⊆ X
  · rw [if_pos h]
    have h1 : (∏ v ∈ univ with v ∉ X, if v ∈ U then (0 : ℝ) else 1) = 1 :=
      prod_eq_one fun v hv => if_neg (fun e => (mem_filter.mp hv).2 (h e))
    rw [h1,mul_one]
  · obtain ⟨v,hv,hx⟩ := not_subset.mp h
    rw [if_neg h, prod_eq_zero (f := fun z => if z ∈ U then (0:ℝ) else 1)
      (mem_filter.mpr ⟨mem_univ v,hx⟩) (if_pos hv),mul_zero]

theorem prob_subset (p : ℝ) (U : Finset V) :
    avg p (fun X => if U ⊆ X then (1:ℝ) else 0) = p^U.card := by
  have he (v : V) : p*1 + (1-p)*(if v ∈ U then (0:ℝ) else 1) = if v ∈ U then p else 1 := by
    split <;> ring
  have h := avg_inclusion p U (fun _ => 1)
  simp_rw [prod_const_one, he] at h
  rw [prod_ite_mem,univ_inter,prod_const] at h
  exact h

theorem exp_coin {p : ℝ} (hp : 0 ≤ p) (_hu : p ≤ 1) :
    Real.exp (p/2) * (p*Real.exp (-1) + (1-p)) ≤ 1 := by
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have he : p*Real.exp (-1) + (1-p) ≤ Real.exp (-(p/2)) := by
    nlinarith [Real.add_one_le_exp (-(p/2))]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem mgf_subset {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (U B : Finset V) :
    avg p (fun X => if U ⊆ X then
      Real.exp (p/2 * B.card - (X ∩ B).card) else 0) ≤ p^U.card := by
  let d (v : V) : ℝ := if v ∈ B then 1 else 0
  let a (v : V) := Real.exp (-d v)
  have he (X : Finset V) :
      Real.exp (p/2 * B.card - (X ∩ B).card) =
      (∏ v, Real.exp (p/2 * d v)) * ∏ v ∈ X, a v := by
    unfold a d
    rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add,← mul_sum,
      sum_neg_distrib,sum_ite_mem,sum_ite_mem,univ_inter]
    simp [sub_eq_add_neg]
  have hit (X : Finset V) : (if U ⊆ X then Real.exp (p/2 * B.card - (X ∩ B).card) else 0) =
      (∏ v, Real.exp (p/2 * d v)) * (if U ⊆ X then ∏ v ∈ X, a v else 0) := by
    rw [he,mul_ite,mul_zero]
  simp_rw [hit]
  rw [avg_mul, avg_inclusion, ← prod_mul_distrib]
  have rhs : p^U.card = ∏ v, if v ∈ U then p else 1 := by
    rw [prod_ite_mem,univ_inter,prod_const]
  rw [rhs]
  apply prod_le_prod
  · intro v _
    unfold a
    have := sub_nonneg.mpr hu
    split <;> positivity
  intro v _
  unfold a d
  by_cases h : v ∈ B
  · by_cases g : v ∈ U
    · simp only [if_pos h,if_pos g,mul_one,mul_zero,add_zero]
      rw [mul_left_comm,← Real.exp_add]
      exact mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr (by linarith))
    · simpa [h,g] using exp_coin hp hu
  · by_cases g : v ∈ U <;> simp [h,g]

def ev (p ρ : ℝ) (f : Finset V → Finset V → ℝ) : ℝ :=
  avg p (fun X => avg ρ (f X))

section Joint

variable {p ρ : ℝ}

theorem ev_const (a : ℝ) :
    ev p ρ (fun _ _ : Finset V => a) = a := by
  simp only [ev,avg_const]

theorem ev_mono (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    {f g : Finset V → Finset V → ℝ} (h : ∀ X Y, f X Y ≤ g X Y) :
    ev p ρ f ≤ ev p ρ g :=
  avg_mono hp hu fun X => avg_mono hr hr' (h X)

theorem ev_add (f g : Finset V → Finset V → ℝ) :
    ev p ρ (fun X Y => f X Y + g X Y) = ev p ρ f + ev p ρ g := by
  simp only [ev,avg_add]

theorem ev_sub (f g : Finset V → Finset V → ℝ) :
    ev p ρ (fun X Y => f X Y - g X Y) = ev p ρ f - ev p ρ g := by
  simp only [ev,avg_sub]

theorem ev_mul (a : ℝ) (f : Finset V → Finset V → ℝ) :
    ev p ρ (fun X Y => a * f X Y) = a * ev p ρ f := by
  simp only [ev,avg_mul]

theorem ev_sum {J : Type} (s : Finset J) (f : Finset V → Finset V → J → ℝ) :
    ev p ρ (fun X Y => ∑ i ∈ s, f X Y i) = ∑ i ∈ s, ev p ρ (fun X Y => f X Y i) := by
  simp only [ev,avg_sum]

theorem exp_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (f : Finset V → Finset V → ℝ) (m : ℝ)
    (h : ev p ρ (fun X Y => Real.exp (f X Y)) ≤ Real.exp m) : ev p ρ f ≤ m := by
  have h1 (X Y : Finset V) :
      f X Y - m + 1 ≤ (Real.exp m)⁻¹ * Real.exp (f X Y) := by
    rw [mul_comm,← div_eq_mul_inv,← Real.exp_sub]
    exact Real.add_one_le_exp _
  have h2 := ev_mono hp hu hr hr' h1
  rw [ev_add,ev_sub,ev_const,ev_const,ev_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.exp_pos m).le)
  rw [inv_mul_cancel₀ (Real.exp_pos m).ne'] at h3
  linarith

def fee (p : ℝ) (B X : Finset V) : ℝ :=
  p/2 * B.card - (X ∩ B).card

def ticket (p : ℝ) (U B X Y : Finset V) : ℝ :=
  (if U ⊆ Y then (1:ℝ) else 0) * (if U ⊆ X then Real.exp (fee p B X) else 0)

theorem ticket_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 0 ≤ ρ) (U B : Finset V) :
    ev p ρ (ticket p U B) ≤ (ρ*p)^U.card := by
  have hX (X : Finset V) : avg ρ (ticket p U B X) =
      ρ^U.card * (if U ⊆ X then Real.exp (fee p B X) else 0) := by
    rw [← prob_subset, mul_comm, ← avg_mul]
    exact avg_congr fun _ => mul_comm _ _
  unfold ev
  simp only [hX,avg_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (mgf_subset hp hu U B) (by positivity)

omit [Fintype V] in
theorem ticket_total (hp : 0 ≤ p) (hr : 0 ≤ ρ) (J : Finset V) :
    (∑ U ∈ J.powerset, ∑ _ ∈ U.powerset, (ρ*p)^U.card) ≤
      Real.exp (2*ρ*p*J.card) := by
  have he (U : Finset V) :
      (∑ _ ∈ U.powerset, (ρ*p)^U.card) =
      (∏ _ ∈ U, 2*ρ*p) * ∏ _ ∈ J \ U, (1:ℝ) := by
    rw [sum_const,card_powerset,nsmul_eq_mul,prod_const,prod_const_one,mul_one]
    push_cast
    rw [← mul_pow,← mul_assoc]
  simp_rw [he]
  rw [← prod_add,prod_const,mul_comm (2*ρ*p) _,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

/-- Each active mark has two possible labels. Even adaptive labels
are allowed provided a prefix can be reconstructed from its record. -/
theorem record_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (J : Finset V) (B : Finset V → Finset V → Finset V)
    (R : Finset V → Finset V → Finset V)
    (dec : ∀ X Y, ∃ U ∈ J.powerset, ∃ S ∈ U.powerset,
      U ⊆ X ∧ U ⊆ Y ∧ J ∩ B X Y = R U S) :
    ev p ρ (fun X Y => fee p (J ∩ B X Y) X) ≤ 2*ρ*p*J.card := by
  apply exp_bound hp hu hr hr'
  have maj (X Y : Finset V) : Real.exp (fee p (J ∩ B X Y) X) ≤
      ∑ U ∈ J.powerset, ∑ S ∈ U.powerset, ticket p U (R U S) X Y := by
    obtain ⟨U,hU,S,hS,hX,hY,hB⟩ := dec X Y
    have nonneg (A T : Finset V) : 0 ≤ ticket p A (R A T) X Y := by
      unfold ticket
      split_ifs <;> positivity
    have eq : Real.exp (fee p (J ∩ B X Y) X) = ticket p U (R U S) X Y := by
      simp only [ticket,hB,if_pos hX,if_pos hY,one_mul]
    rw [eq]
    exact (single_le_sum (f := fun T => ticket p U (R U T) X Y)
      (fun T _ => nonneg U T) hS).trans (single_le_sum
        (fun A _ => sum_nonneg fun T _ => nonneg A T) hU)
  apply (ev_mono hp hu hr hr' maj).trans
  simp only [ev_sum]
  exact le_trans (sum_le_sum fun U _ => sum_le_sum fun T _ =>
    ticket_bound hp hu hr U (R U T)) (ticket_total hp hr J)

end Joint

def initial (r : V → ℕ) (T : Finset V) : Prop :=
  ∀ ⦃u v⦄, v ∈ T → r u < r v → u ∈ T

omit [Fintype V] in
theorem partial_weight (hr : Function.Injective r)
    (ord : ∀ u v, r u < r v → c v ≤ c u)
    (z : V → ℝ) (hz : ∀ T, initial r T → ∑ v ∈ T, z v ≤ 0)
    (T : Finset V) (ht : initial r T) (a : ℝ) (ha : ∀ v ∈ T, a ≤ c v) :
    ∑ v ∈ T, (c v - a) * z v ≤ 0 := by
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨v,hv,hm⟩ := exists_max_image T r h
    have low (x) (hx : x ∈ T.erase v) : r x < r v :=
      lt_of_le_of_ne (hm _ (mem_erase.mp hx).2) (hr.ne (mem_erase.mp hx).1)
    have ht' : initial r (T.erase v) := by
      intro u x hx hux
      exact mem_erase.mpr ⟨fun e => (hux.trans (low x hx)).ne (congrArg r e),
        ht (mem_erase.mp hx).2 hux⟩
    have h1 := ih _ (erase_ssubset hv) ht' (c v) (fun u hu => ord u v (low u hu))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ha v hv)) (hz T ht)
    have he : ∑ u ∈ T, (c u - a) * z u =
        (∑ u ∈ T.erase v, (c u - c v) * z u) + (c v - a) * (∑ u ∈ T, z u) := by
      have hzv : ∑ u ∈ T.erase v, (c u - c v) * z u = ∑ u ∈ T, (c u - c v) * z u := by
        rw [← sum_erase_add T _ hv,sub_self,zero_mul,add_zero]
      rw [hzv,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    exact he.le.trans (add_nonpos h1 h2)

def entry (p : ℝ) (B X : Finset V) (v : V) : ℝ :=
  (if v ∈ B then p/2 else 0) - (if v ∈ X ∩ B then 1 else 0)

omit [Fintype V] in
theorem sum_entry (p : ℝ) (J B X : Finset V) :
    ∑ v ∈ J, entry p B X v = fee p (J ∩ B) X := by
  have he : J ∩ (X ∩ B) = X ∩ (J ∩ B) := by ext; simp [and_left_comm]
  simp only [entry,sum_sub_distrib,sum_ite_mem,he,sum_const,nsmul_eq_mul,mul_one,fee]
  rw [mul_comm]

theorem weighted_entry (p : ℝ) (B X : Finset V) :
    ∑ v, c v * entry p B X v =
      p/2 * (∑ v ∈ B, c v) - ∑ v ∈ X ∩ B, c v := by
  simp only [entry,mul_sub,sum_sub_distrib,mul_ite,mul_zero,mul_one,
    sum_ite_mem,univ_inter,← sum_mul]
  rw [mul_comm]

theorem weighted_info (hr : Function.Injective r) (hc : ∀ u, 0 ≤ c u)
    (ord : ∀ u v, r u < r v → c v ≤ c u)
    {p ρ : ℝ} (B : Finset V → Finset V → Finset V)
    (h : ∀ T, initial r T →
      ev p ρ (fun X Y => fee p (T ∩ B X Y) X) ≤ 2*ρ*p*T.card) :
    p/2 * ev p ρ (fun X Y => ∑ v ∈ B X Y, c v) ≤
      ev p ρ (fun X Y => ∑ v ∈ X ∩ B X Y, c v) + 2*ρ*p*(∑ v, c v) := by
  let z (v : V) := ev p ρ (fun X Y => entry p (B X Y) X v) - 2*ρ*p
  have hz (T : Finset V) (ht : initial r T) : ∑ v ∈ T, z v ≤ 0 := by
    unfold z
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (T.card : ℝ),
      ← ev_sum T (fun X Y v => entry p (B X Y) X v)]
    simp_rw [sum_entry]
    exact sub_nonpos.mpr (h T ht)
  have he := partial_weight r c hr ord z hz univ (fun _ _ _ _ => mem_univ _) 0
    (fun u _ => hc u)
  unfold z at he
  simp only [sub_zero,mul_sub,sum_sub_distrib,← sum_mul] at he
  have h1 := ev_sum (p := p) (ρ := ρ) univ
    (fun X Y v => c v * entry p (B X Y) X v)
  simp only [weighted_entry,ev_sub,ev_mul] at h1
  rw [← h1,mul_comm (∑ v, c v)] at he
  linarith

def missed (b H G : ℝ) (P Q : Finset V) : Finset V :=
  (keep A w r P c b H G ∪ keep A w r Q c b H G)ᶜ

theorem missed_info (hr : Function.Injective r) (hc : ∀ u, 0 ≤ c u)
    (ord : ∀ u v, r u < r v → c v ≤ c u)
    {p ρ : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 0 ≤ ρ) (hm' : ρ ≤ 1)
    (b H G : ℝ) (J K : Finset V → Finset V)
    (cover : ∀ X, J X ∪ K X = X) (sep : ∀ X, Disjoint (J X) (K X)) :
    let B := fun X Y => missed A w r c b H G (J X ∩ Y) (K X ∩ Y)
    p/2 * ev p ρ (fun X Y => ∑ v ∈ B X Y, c v) ≤
      ev p ρ (fun X Y => ∑ v ∈ X ∩ B X Y, c v) + 2*ρ*p*(∑ v, c v) := by
  intro B
  apply weighted_info r c hr hc ord B
  intro T ht
  apply record_bound hp hu hm hm' T B
    (fun U S => T ∩ missed A w r c b H G S (U \ S))
  intro X Y
  let U := (X ∩ Y) ∩ T
  let S := (J X ∩ Y) ∩ T
  have eq : U = S ∪ ((K X ∩ Y) ∩ T) := by
    unfold U S
    rw [← union_inter_distrib_right,← union_inter_distrib_right,cover]
  have eq' : U \ S = (K X ∩ Y) ∩ T := by
    rw [eq]
    ext v
    have ne : v ∈ K X → v ∉ J X := fun k j => disjoint_left.mp (sep X) j k
    simp only [mem_sdiff,mem_union,S,mem_inter]
    tauto
  refine ⟨U,mem_powerset.mpr inter_subset_right,S,mem_powerset.mpr ?_,
    inter_subset_left.trans inter_subset_left, inter_subset_left.trans inter_subset_right,?_⟩
  · rw [eq]
    exact subset_union_left
  rw [eq']
  ext v
  by_cases hv : v ∈ T
  · have same (Z : Finset V) : v ∈ keep A w r Z c b H G ↔
        v ∈ keep A w r (Z ∩ T) c b H G :=
      keep_agree A w r Z c (fun u hu => by simp [ht hv hu]) b H G
    simp only [B,missed,S,mem_inter,mem_compl,mem_union,same (J X ∩ Y),same (K X ∩ Y)]
  · simp [hv]

theorem avg_choose (p : ℝ) (W : Finset V) (k : ℕ) :
    avg p (fun X => (((W ∩ X).card.choose k : ℕ) : ℝ)) =
      (W.card.choose k : ℝ) * p^k := by
  have he (X : Finset V) : ((W ∩ X).card.choose k : ℝ) =
      ∑ U ∈ powersetCard k W, if U ⊆ X then (1:ℝ) else 0 := by
    have eq : powersetCard k (W ∩ X) = (powersetCard k W).filter fun U => U ⊆ X := by
      ext U
      simp only [mem_powersetCard,mem_filter,subset_inter_iff]
      tauto
    rw [← card_powersetCard,eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [he,avg_sum,prob_subset]
  have hU (U : Finset V) (hu : U ∈ powersetCard k W) : p^U.card = p^k := by
    rw [(mem_powersetCard.mp hu).2]
  rw [sum_congr rfl hU,sum_const,card_powersetCard,nsmul_eq_mul]

theorem four_choose {n : ℕ} (hn : 4 ≤ n) : n ≤ n.choose 4 * 4 := by
  obtain _ | m := n
  · omega
  rw [← Nat.add_one_mul_choose_eq m 3]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

omit [Fintype V] in
theorem thirdpoint (Y J T : Finset V) {v : V} (hv : v ∈ J) (ht : v ∈ T)
    (hh : 1 < hits r (J ∩ Y) T v) : 3 ≤ (T ∩ J).card := by
  have he : hits r (J ∩ Y) T v < (T ∩ J).card := by
    apply card_lt_card
    constructor
    · intro u hu
      obtain ⟨hu,hy,_⟩ := mem_filter.mp hu
      exact mem_inter.mpr ⟨hu,(mem_inter.mp hy).1⟩
    · intro h
      exact lt_irrefl _ (mem_filter.mp (h (mem_inter.mpr ⟨ht,hv⟩))).2.2
  omega

variable (W : I → Finset V)

def spill (X : Finset V) : ℝ :=
  ∑ i, w i * (((W i ∩ X).card.choose 4 : ℝ) * 4)

omit [Fintype V] in
theorem third_cost (hw : ∀ i, 0 ≤ w i) (sub : ∀ i, A i ⊆ W i)
    (X Y J : Finset V) (hJ : J ⊆ X)
    (h : ∀ i, 3 ≤ (A i ∩ J).card → 4 ≤ (W i ∩ X).card) :
    ∑ v ∈ J, seen A w r (J ∩ Y) 1 v v ≤ spill w W X := by
  unfold seen spill
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (w i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  norm_cast
  let T := J.filter fun v => v ∈ A i ∧ 1 < hits r (J ∩ Y) (A i) v
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with h0 | ⟨v,hv⟩
  · simp [h0]
  obtain ⟨hj,ha,hh⟩ := mem_filter.mp hv
  refine le_trans (card_le_card ?_) (four_choose (h i (thirdpoint r Y J _ hj ha hh)))
  intro u hu
  obtain ⟨hj,ha,_⟩ := mem_filter.mp hu
  exact mem_inter.mpr ⟨sub i ha,hJ hj⟩

theorem spill_avg (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : ∀ i, ((W i).card : ℝ) ≤ 2*t)
    (p : ℝ) : avg p (spill w W) ≤ 4*((2*t)*p)^4 * (∑ i, w i) := by
  unfold spill
  rw [avg_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [avg_mul,mul_comm _ (w i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have he (X : Finset V) : ((W i ∩ X).card.choose 4 : ℝ) * 4 =
      4 * ((W i ∩ X).card.choose 4 : ℝ) := mul_comm _ _
  simp_rw [he]
  rw [avg_mul,avg_choose,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have e : ((W i).card.choose 4 : ℝ) ≤ ((W i).card : ℝ)^4 := by
    exact_mod_cast Nat.choose_le_pow _ _
  exact e.trans (pow_le_pow_left₀ (by positivity) (ht i) _)

/-- Per-class cost of both score tests. -/
def overhead (b H G ρ C : ℝ) : ℝ :=
  H⁻¹ * (((b+1)*C)/ρ) + G⁻¹ * (((1+1)*C)/ρ)

theorem one_color (hw : ∀ i, 0 ≤ w i) (sub : ∀ i, A i ⊆ W i)
    (hr : Function.Injective r) (hc : ∀ u, 0 ≤ c u)
    (pair : ∀ u v, u ≠ v → co A w u v ≤ c u)
    {b H G ρ : ℝ} (hb : 0 ≤ b) (hH : 0 < H) (hG : 0 < G)
    (hm : 0 < ρ) (hm' : ρ ≤ 1) (X J : Finset V) (hJ : J ⊆ X)
    (h : ∀ i, 3 ≤ (A i ∩ J).card → 4 ≤ (W i ∩ X).card) :
    avg ρ (fun Y => ∑ v ∈ J \ keep A w r (J ∩ Y) c b H G, c v) ≤
      spill w W X + overhead b H G ρ (∑ v, c v) := by
  have he (Y : Finset V) := excluded A w r (J ∩ Y) c hw (b := b) hH hG J
  apply (avg_mono hm.le hm' he).trans
  simp only [avg_add,avg_mul]
  apply add_le_add
  · rw [← avg_const (V := V) ρ (spill w W X)]
    exact avg_mono hm.le hm' fun Y => third_cost A w r W hw sub X Y J hJ h
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ hm,mul_comm]
      exact ask_average A w r c hw hr hc pair 0 hb hm.le hm' J
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ hm,mul_comm]
      exact ask_average A w r c hw hr hc pair 1 zero_le_one hm.le hm' J

def valid (J : Finset V → Finset V) : Prop :=
  ∀ X, J X ⊆ X ∧ ∀ i, 3 ≤ (A i ∩ J X).card → 4 ≤ (W i ∩ X).card

theorem missed_cost (hw : ∀ i, 0 ≤ w i) (sub : ∀ i, A i ⊆ W i)
    {t : ℝ} (ht : ∀ i, ((W i).card : ℝ) ≤ 2*t)
    (hr : Function.Injective r) (hc : ∀ u, 0 ≤ c u)
    (pair : ∀ u v, u ≠ v → co A w u v ≤ c u)
    (ord : ∀ u v, r u < r v → c v ≤ c u)
    {b H G p ρ : ℝ} (hb : 0 ≤ b) (hH : 0 < H) (hG : 0 < G)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 0 < ρ) (hm' : ρ ≤ 1)
    (J K : Finset V → Finset V)
    (cover : ∀ X, J X ∪ K X = X) (sep : ∀ X, Disjoint (J X) (K X))
    (hJ : valid A W J) (hK : valid A W K) :
    let B := fun X Y => missed A w r c b H G (J X ∩ Y) (K X ∩ Y)
    p/2 * ev p ρ (fun X Y => ∑ v ∈ B X Y, c v) ≤
      2 * (4*((2*t)*p)^4 * (∑ i, w i) + overhead b H G ρ (∑ v, c v)) +
      2*ρ*p*(∑ v, c v) := by
  intro B
  apply (missed_info A w r c hr hc ord hp hu hm.le hm' b H G J K cover sep).trans
  refine add_le_add ?_ le_rfl
  have he (X : Finset V) : avg ρ (fun Y => ∑ v ∈ X ∩ B X Y, c v) ≤
      2 * (spill w W X + overhead b H G ρ (∑ v, c v)) := by
    have major (Y : Finset V) : (∑ v ∈ X ∩ B X Y, c v) ≤
        (∑ v ∈ J X \ keep A w r (J X ∩ Y) c b H G, c v) +
        (∑ v ∈ K X \ keep A w r (K X ∩ Y) c b H G, c v) := by
      rw [← sum_union (Disjoint.mono sdiff_subset sdiff_subset (sep X))]
      apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hc v)
      intro v hv
      have hv' := (mem_inter.mp hv).1
      rw [← cover X] at hv'
      have hn := mem_compl.mp (mem_inter.mp hv).2
      rcases mem_union.mp hv' with hj | hk
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,fun e => hn (mem_union_left _ e)⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hk,fun e => hn (mem_union_right _ e)⟩)
    apply (avg_mono hm.le hm' major).trans
    rw [avg_add,two_mul]
    exact add_le_add
      (one_color A w r c W hw sub hr hc pair hb hH hG hm hm' X _ (hJ X).1 (hJ X).2)
      (one_color A w r c W hw sub hr hc pair hb hH hG hm hm' X _ (hK X).1 (hK X).2)
  apply (avg_mono hp hu he).trans
  rw [avg_mul,avg_add,avg_const]
  exact mul_le_mul_of_nonneg_left (add_le_add (spill_avg w W hw ht p) le_rfl) (by norm_num)

theorem avg_size (p : ℝ) (T : Finset V) :
    avg p (fun X => ((T ∩ X).card : ℝ)) = p * T.card := by
  simpa only [Nat.choose_one_right,pow_one,mul_comm] using avg_choose p T 1

theorem ev_size (p ρ : ℝ) (T : Finset V) :
    ev p ρ (fun X Y => ((T ∩ (X ∩ Y)).card : ℝ)) = ρ * (p * T.card) := by
  simp only [ev,← inter_assoc,avg_size,avg_mul]

theorem started_avg (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : ∀ i, ((A i).card : ℝ) ≤ 2*t)
    {p ρ : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 0 ≤ ρ) (hm' : ρ ≤ 1)
    (J : Finset V → Finset V) (sub : ∀ X, J X ⊆ X) :
    ev p ρ (fun X Y => started A w (J X ∩ Y) 1) ≤ ρ * (p * (2*t)) * (∑ i, w i) := by
  have he (X Y : Finset V) : started A w (J X ∩ Y) 1 ≤
      ∑ i, w i * ((A i ∩ (X ∩ Y)).card : ℝ) := by
    apply sum_le_sum
    intro i _
    split
    next h =>
      apply le_mul_of_one_le_right (hw i)
      exact_mod_cast h.trans (card_le_card (inter_subset_inter (Subset.refl _) <|
        inter_subset_inter (sub X) (Subset.refl _)))
    next => exact mul_nonneg (hw i) (by positivity)
  apply (ev_mono hp hu hm hm' he).trans
  rw [ev_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [ev_mul,ev_size,mul_comm (w i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ht i) hp) hm) (hw i)

def allowance (b H G l L d t p ρ C M : ℝ) : ℝ :=
  (b*C + (l*M + 2/l*(H*C))) +
  d * (C + (L * (ρ * (p * (2*t)) * M) + 2/L * (G*C)))

theorem keep_avg (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : ∀ i, ((A i).card : ℝ) ≤ 2*t)
    (hr : Function.Injective r) (hc : ∀ u, 0 ≤ c u)
    {p ρ b H G l L d : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 0 ≤ ρ) (hm' : ρ ≤ 1)
    (hb : 0 ≤ b) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hl : 1 ≤ l) (hL : 1 ≤ L) (hd : 0 ≤ d)
    (dom : ∀ v, deg A w v ≤ d*(b*c v))
    (J : Finset V → Finset V) (sub : ∀ X, J X ⊆ X) :
    ev p ρ (fun X Y => ∑ v ∈ keep A w r (J X ∩ Y) c b H G, deg A w v) ≤
      allowance b H G l L d t p ρ (∑ v, c v) (∑ i, w i) := by
  apply (ev_mono hp hu hm hm' fun X Y =>
    keep_bound A w r (J X ∩ Y) c hw hr hc hb hH hG hl hL hd dom).trans
  simp only [ev_add,ev_const,ev_mul,allowance]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl)) hd)
  exact started_avg A w hw ht hp hu hm hm' J sub

theorem cover_weight (hw : ∀ i, 0 ≤ w i) {D : ℝ} (dom : ∀ v, deg A w v ≤ D*c v)
    (P Q : Finset V) :
    (∑ v, deg A w v) ≤ (∑ v ∈ P, deg A w v) + (∑ v ∈ Q, deg A w v) +
      D*(∑ v ∈ (P ∪ Q)ᶜ, c v) := by
  rw [← sum_add_sum_compl (P ∪ Q),mul_sum]
  apply add_le_add
  · rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun v _ => deg_nonneg A w hw v)
  · exact sum_le_sum fun v _ => dom v

theorem total_degree : (∑ v, deg A w v) = ∑ i, w i * ((A i).card : ℝ) := by
  unfold deg
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

def budget (b H G l L d t p ρ C M : ℝ) : ℝ :=
  2 * allowance b H G l L d t p ρ C M +
    (d*b) * ((2 * (4*((2*t)*p)^4 * M + overhead b H G ρ C) + 2*ρ*p*C) / (p/2))

theorem main_budget (hw : ∀ i, 0 ≤ w i) (sub : ∀ i, A i ⊆ W i)
    {t : ℝ} (ht : ∀ i, ((W i).card : ℝ) ≤ 2*t)
    (hr : Function.Injective r) (hc : ∀ u, 0 ≤ c u)
    (pair : ∀ u v, u ≠ v → co A w u v ≤ c u)
    (ord : ∀ u v, r u < r v → c v ≤ c u)
    {p ρ b H G l L d : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hm : 0 < ρ) (hm' : ρ ≤ 1)
    (hb : 0 ≤ b) (hH : 0 < H) (hG : 0 < G)
    (hl : 1 ≤ l) (hL : 1 ≤ L) (hd : 0 ≤ d)
    (dom : ∀ v, deg A w v ≤ d*(b*c v))
    (J K : Finset V → Finset V)
    (cover : ∀ X, J X ∪ K X = X) (sep : ∀ X, Disjoint (J X) (K X))
    (hJ : valid A W J) (hK : valid A W K) :
    (∑ v, deg A w v) ≤ budget b H G l L d t p ρ (∑ v, c v) (∑ i, w i) := by
  have ha (i : I) : ((A i).card : ℝ) ≤ 2*t :=
    le_trans (Nat.cast_le.mpr (card_le_card (sub i))) (ht i)
  have he (v : V) : deg A w v ≤ (d*b)*c v := by rw [mul_assoc]; exact dom v
  have hcov := ev_mono hp.le hu hm.le hm' fun X Y =>
    cover_weight A w c hw he (keep A w r (J X ∩ Y) c b H G) (keep A w r (K X ∩ Y) c b H G)
  rw [ev_const,ev_add,ev_add,ev_mul] at hcov
  apply hcov.trans
  rw [budget,two_mul]
  have hk := keep_avg A w r c hw ha hr hc hp.le hu hm.le hm' hb hH.le hG.le hl hL hd dom
  refine add_le_add (add_le_add (hk J fun X => (hJ X).1)
    (hk K fun X => (hK X).1)) (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd hb))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact missed_cost A w r c W hw sub ht hr hc pair ord hb hH hG hp.le hu hm hm'
    J K cover sep hJ hK

/-- Slack constants for the two sampling levels. -/
theorem numerical {C M t : ℝ} (ht : 0 < t) (hm : 0 < M)
    (hc : C ≤ 3*t*M/1000^96) :
    budget (1000^54) (t*1000^93) (t*1000^39) (t/1000) (t/1000^10)
      (1000^42) t (1/(t*1000^33)) (1/1000^4) C M < t*M/4 := by
  unfold budget allowance overhead
  field_simp
  linarith only [mul_pos ht hm,hc]

omit [DecidableEq V] in
theorem sorted_cost : ∃ r : V → ℕ, Function.Injective r ∧
    ∀ u v, r u < r v → c v ≤ c u := by
  let e := Fintype.equivFin V
  let T (v : V) := univ.filter fun u => c v < c u
  let pos (v : V) := (T v).card * Fintype.card V + (e v).val
  have cmp (v u : V) (h : (T v).card < (T u).card) : pos v < pos u := by
    have d := Nat.mul_le_mul_right (Fintype.card V) h
    rw [Nat.succ_mul] at d
    have a := (e v).isLt
    unfold pos
    omega
  refine ⟨pos,?_,?_⟩
  · intro u v huv
    have he : (T u).card = (T v).card := by
      rcases lt_trichotomy (T u).card (T v).card with h|h|h
      · exact ((cmp u v h).ne huv).elim
      · exact h
      · exact ((cmp v u h).ne huv.symm).elim
    unfold pos at huv
    rw [he] at huv
    exact e.injective (Fin.ext (Nat.add_left_cancel huv))
  · intro u v huv
    by_contra! h
    have hh : T v ⊂ T u := by
      refine ⟨?_,?_⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hx).2⟩
      · intro he
        exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ v,h⟩))).2
    exact (cmp v u (card_lt_card hh)).not_ge huv.le

theorem expensive (hw : ∀ i, 0 ≤ w i) (hm : 0 < ∑ i, w i)
    (sub : ∀ i, A i ⊆ W i)
    {t : ℝ} (ht : 1000^10 ≤ t)
    (hs : ∀ i, t ≤ 4*((A i).card : ℝ)) (hl : ∀ i, ((W i).card : ℝ) ≤ 2*t)
    (hc : ∀ u, 0 ≤ c u)
    (pair : ∀ u v, u ≠ v → co A w u v ≤ c u)
    (dom : ∀ v, deg A w v ≤ 1000^96*c v)
    (J K : Finset V → Finset V)
    (cover : ∀ X, J X ∪ K X = X) (sep : ∀ X, Disjoint (J X) (K X))
    (hJ : valid A W J) (hK : valid A W K) :
    3*t*(∑ i, w i)/1000^96 < ∑ v, c v := by
  by_contra! h
  obtain ⟨r,hr,ord⟩ := sorted_cost c
  have ht' : 0 < t := by linarith
  have h1 : 1/(t*1000^33) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd (v) : deg A w v ≤ 1000^42 * (1000^54 * c v) := by
    rw [← mul_assoc,← pow_add]
    exact dom v
  have bound := main_budget A w r c W hw sub hl hr hc pair ord
    (by positivity) h1 (by positivity) (show (1:ℝ)/1000^4 ≤ 1 by norm_num)
    (by positivity) (show 0 < t*1000^93 by positivity)
    (show 0 < t*1000^39 by positivity) (show 1 ≤ t/1000 by linarith)
    (show 1 ≤ t/1000^10 by linarith) (by positivity) hd J K cover sep hJ hK
  have hh := bound.trans_lt (numerical ht' hm h)
  rw [total_degree] at hh
  apply hh.not_ge
  rw [mul_comm t,mul_div_assoc,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hs i]) (hw i)

omit [Fintype V] [Fintype I] in
theorem classes (sub : ∀ i, A i ⊆ W i)
    {E : Finset (Finset V)} (h : HasPolychromatic 2 3 E) (D : Finset V)
    (trace : ∀ i, ∃ e ∈ E, W i = e ∩ D) :
    ∃ J K : Finset V → Finset V, (∀ X, J X ∪ K X = X) ∧
      (∀ X, Disjoint (J X) (K X)) ∧ valid A W J ∧ valid A W K := by
  choose f hf using fun X => h (D ∩ X)
  let side (a : Fin 2) (X : Finset V) := X.filter fun v => f X v = a
  have good (a b : Fin 2) (hab : a ≠ b) : valid A W (side a) := by
    intro X
    refine ⟨filter_subset _ _,?_⟩
    intro i hi
    have le : A i ∩ side a X ⊆ W i ∩ X :=
      inter_subset_inter (sub i) (filter_subset _ _)
    obtain ⟨e,he,hW⟩ := trace i
    have eq : W i ∩ X = e ∩ (D ∩ X) := by rw [hW,inter_assoc]
    have big := hi.trans (card_le_card le)
    rw [eq] at big
    obtain ⟨v,hv,hb⟩ := hf X e he big b
    rw [← eq] at hv
    have ne : ¬ W i ∩ X ⊆ A i ∩ side a X :=
      fun H => hab (((mem_filter.mp (mem_inter.mp (H hv)).2).2).symm.trans hb)
    exact hi.trans_lt (card_lt_card ⟨le,ne⟩)
  refine ⟨side 0,side 1,?_,?_,good 0 1 (by decide),good 1 0 (by decide)⟩
  · intro X
    ext v
    have e : f X v = 0 ∨ f X v = 1 := by omega
    simp only [side,mem_union,mem_filter]
    tauto
  · intro X
    exact disjoint_left.mpr fun v h0 h1 => zero_ne_one
      ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)

def score (v u : V) : ℝ :=
  if u = v then 0 else co A w v u

theorem best_partners : ∃ g : V → V, ∀ v u, score A w v u ≤ score A w v (g v) := by
  have he (v : V) : ∃ z, ∀ u, score A w v u ≤ score A w v z := by
    obtain ⟨z,_,hz⟩ := exists_max_image univ (score A w v) ⟨v,mem_univ _⟩
    exact ⟨z,fun u => hz u (mem_univ _)⟩
  exact Classical.axiomOfChoice he

theorem captured (g : V → V) :
    (∑ v, score A w v (g v)) =
      ∑ i, w i * ((A i).filter fun v => g v ∈ A i ∧ g v ≠ v).card := by
  have he (v : V) : score A w v (g v) =
      ∑ i, if v ∈ A i ∧ g v ∈ A i ∧ g v ≠ v then w i else 0 := by
    by_cases h : g v = v <;> simp [score,h,co]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq : univ.filter (fun v => v ∈ A i ∧ g v ∈ A i ∧ g v ≠ v) =
      (A i).filter fun v => g v ∈ A i ∧ g v ≠ v := by ext; simp
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]

theorem capture_bound (hw : ∀ i, 0 ≤ w i) (sub : ∀ i, A i ⊆ W i)
    {t : ℝ} (ht : 1000^10 ≤ t)
    (hs : ∀ i, t ≤ 4*((A i).card : ℝ)) (hl : ∀ i, ((W i).card : ℝ) ≤ 2*t)
    {E : Finset (Finset V)} (h : HasPolychromatic 2 3 E) (D : Finset V)
    (trace : ∀ i, ∃ e ∈ E, W i = e ∩ D) :
    ∃ g : V → V, 0 ≤ ∑ i, w i * ((6*1000^96 : ℝ) *
      ((A i).filter fun v => g v ∈ A i ∧ g v ≠ v).card - 3 * ((A i).card : ℝ)) := by
  by_cases hz : ∀ i, w i = 0
  · exact ⟨id,by simp [hz]⟩
  obtain ⟨i,hi⟩ := not_forall.mp hz
  have hm : 0 < ∑ i, w i := sum_pos' (fun j _ => hw j)
    ⟨i,mem_univ _,lt_of_le_of_ne (hw i) (Ne.symm hi)⟩
  obtain ⟨g,hg⟩ := best_partners A w
  let c (v) := score A w v (g v) + deg A w v / 1000^96
  have hn (v) : 0 ≤ score A w v (g v) := by
    simpa [score] using hg v v
  have hdeg := deg_nonneg A w hw
  have hc (v) : 0 ≤ c v := add_nonneg (hn v) (div_nonneg (hdeg v) (by positivity))
  have pair (v u) (hne : v ≠ u) : co A w v u ≤ c v := by
    have hu : co A w v u ≤ score A w v (g v) := by
      simpa only [score,if_neg (Ne.symm hne)] using hg v u
    exact hu.trans (le_add_of_nonneg_right (div_nonneg (hdeg v) (by positivity)))
  have dom (v) : deg A w v ≤ 1000^96*c v := by
    unfold c
    linarith only [hn v]
  obtain ⟨J,K,cover,sep,hJ,hK⟩ := classes A W sub h D trace
  have big := expensive A w c W hw hm sub ht hs hl hc pair dom J K cover sep hJ hK
  unfold c at big
  rw [sum_add_distrib,← sum_div] at big
  have small : (∑ v, deg A w v) ≤ 2*t*(∑ i, w i) := by
    rw [total_degree,mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_comm (w j)]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (sub j))).trans (hl j)) (hw j)
  refine ⟨g,?_⟩
  have he : 0 ≤ 6*1000^96*(∑ v, score A w v (g v)) - 3*(∑ v, deg A w v) := by
    linarith only [big,small]
  rw [captured,total_degree,mul_sum,mul_sum,← sum_sub_distrib] at he
  refine he.trans (le_of_eq (sum_congr rfl ?_))
  intro j _
  ring

theorem partner_bound : PartnerBound := by
  refine ⟨6*1000^96,1000^10,by positivity,?_⟩
  intro V _ _ E h D t ht F hf w hw
  let A (i : F) := i.val
  choose e he hsub hsize using fun i : F => (hf i.val i.property).2
  let W (i : F) := e i ∩ D
  have high (i : F) : ((W i).card : ℝ) ≤ 2*(t : ℝ) := by
    exact_mod_cast (hsize i).2
  have low (i : F) : (t : ℝ) ≤ 4*((A i).card : ℝ) := by
    exact_mod_cast (hf i.val i.property).1.le
  have hn : (1000:ℝ)^10 ≤ t := by exact_mod_cast ht
  have H := capture_bound A w W hw hsub hn low high h D (fun i => ⟨e i,he i,rfl⟩)
  have castK : ((6*1000^96 : ℕ) : ℝ) = 6*1000^96 := by norm_num
  rw [castK]
  exact H

end
end Records

/-- Uniformly in all positive numbers of colors. -/
theorem all_colors :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
        HasPolychromatic 2 3 E → HasPolychromatic k (2^(C*k^2)) E :=
  descent Records.partner_bound

end PolyLarge

theorem OMA.solution : type_of% @OMA.S_mo_332985.main :=
  PolyLarge.from_partners PolyLarge.Records.partner_bound
