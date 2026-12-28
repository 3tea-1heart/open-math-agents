import OMAStatements.S_mo_332985
import Mathlib

/-!
# Weighted pairs and overlapping restrictions for polychromatic coloring
Credit: @Valdemar1703

The question is due to Dömötör Pálvölgyi at https://mathoverflow.net/questions/332985.
The Lean statement and HasPolychromatic are credited to @jagraj28.

H1 asks for a weighted incidence bound on subsets of traces of comparable size.
H2 asks for sets D_i with membership at most b per vertex such that every large
edge meets some D_i between t_i and 2t_i times, for t_i at least A times b.

Finite minimax turns H1 into one sparse weighted graph per restriction.
Sum those graphs, divide by b, and delete vertices of low incident weight.
Reinsert in reverse order using K*b colors. Every monochromatic set induces
little total weight. Thus each edge has a restriction in which no color
occurs on more than a quarter of the lower size threshold. Three groups
have at least three points each, so two rounds of hereditary binary splitting
give four colors. The final step merges two colors.

The argument covers arbitrary restrictions and does not assume the edges
of the original hypergraph have comparable sizes.
-/

namespace OMA.R_mo_332985_R2

open Finset OMA.S_mo_332985

/-- For any weighting of large subsets of comparable traces, choosing
one partner per vertex captures a fixed fraction of their total size.
A vertex cannot capture itself. -/
def H1 : Prop :=
  ∃ K N : ℕ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    HasPolychromatic 2 3 E → ∀ D : Finset V, ∀ t : ℕ, N ≤ t →
    ∀ F : Finset (Finset V), (∀ f ∈ F, t < 4*f.card ∧
      ∃ e ∈ E, f ⊆ e ∩ D ∧ t ≤ (e ∩ D).card ∧ (e ∩ D).card ≤ 2*t) →
    ∀ w : F → ℝ, (∀ f, 0 ≤ w f) → ∃ g : V → V,
      0 ≤ ∑ f : F, w f * ((K : ℝ) *
        (f.val.filter fun v => g v ∈ f.val ∧ g v ≠ v).card - 3 * (f.val.card : ℝ))

/-- Find a restriction of the right size for each edge. Each point can
participate in at most b restrictions and the desired size is at least A*b. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ r : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    HasPolychromatic 2 3 E → (∀ e ∈ E, r ≤ e.card) →
    ∃ b m : ℕ, 0 < b ∧ ∃ (D : Fin m → Finset V) (t : Fin m → ℕ),
      (∀ v, (univ.filter fun i => v ∈ D i).card ≤ b) ∧
      (∀ i, A*b ≤ t i) ∧
      ∀ e ∈ E, ∃ i, t i ≤ (e ∩ D i).card ∧ (e ∩ D i).card ≤ 2*t i

variable {V : Type} [DecidableEq V]

/-- Three groups with three witnesses per edge suffice for four colors. -/
theorem four_of_groups [Fintype V] {E : Finset (Finset V)} {r q : ℕ}
    (h : HasPolychromatic 2 3 E) (p : V → Fin q)
    (wide : ∀ e ∈ E, r ≤ e.card →
      3 ≤ (univ.filter fun i => 3 ≤ (e ∩ (univ.filter fun v => p v = i)).card).card) :
    ∃ c : V → Fin 2 × Fin 2,
      ∀ e ∈ E, r ≤ e.card → ∀ i, ∃ v ∈ e, c v = i := by
  classical
  let A (i : Fin q) := univ.filter fun v => p v = i
  choose b hb using fun i => h (A i)
  let a (v : V) := b (p v) v
  let B (j : Fin 2) := univ.filter fun v => a v = j
  have count (e : Finset V) (he : e ∈ E) (hr : r ≤ e.card) (j : Fin 2) :
      3 ≤ (e ∩ B j).card := by
    refine (wide e he hr).trans ((card_le_card ?_).trans (card_image_le (s := e ∩ B j) (f := p)))
    intro i hi
    obtain ⟨v, hv, hc⟩ := hb i e he (mem_filter.mp hi).2 j
    obtain ⟨hve, hva⟩ := mem_inter.mp hv
    have hvp : p v = i := (mem_filter.mp hva).2
    exact mem_image.mpr ⟨v, mem_inter.mpr ⟨hve, mem_filter.mpr
      ⟨mem_univ _, show b (p v) v = j by rw [hvp, hc]⟩⟩, hvp⟩
  choose d hd using fun j => h (B j)
  refine ⟨fun v => (a v, d (a v) v), ?_⟩
  rintro e he hr ⟨i, j⟩
  obtain ⟨v, hv, hc⟩ := hd i e he (count e he hr i) j
  obtain ⟨hve, hvb⟩ := mem_inter.mp hv
  have hva : a v = i := (mem_filter.mp hvb).2
  exact ⟨v, hve, by simp only [hva, hc]⟩

theorem many_of_small [Fintype V] {r q : ℕ} (p : V → Fin q)
    (e : Finset V) (hr : r ≤ e.card) (hq : 8*q < r)
    (small : ∀ i, 4 * (e.filter fun v => p v = i).card ≤ r) :
    3 ≤ (univ.filter fun i => 3 ≤ (e ∩ (univ.filter fun v => p v = i)).card).card := by
  classical
  simp only [inter_filter, inter_univ]
  let a (i : Fin q) := (e.filter fun v => p v = i).card
  let G := univ.filter fun i => 3 ≤ a i
  change 3 ≤ G.card
  by_contra! h
  have hc : e.card = ∑ i, a i := card_eq_sum_card_fiberwise
    (f := p) (t := univ) (fun _ _ => mem_univ _)
  have he : 4 * e.card ≤ G.card * r + 8*q := by
    calc
      _ = ∑ i, 4 * a i := by rw [hc, mul_sum]
      _ ≤ ∑ i : Fin q, ((if 3 ≤ a i then r else 0) + 8) := by
        apply sum_le_sum
        intro i _
        have hi : 4 * a i ≤ r := small i
        split <;> omega
      _ = G.card * r + 8*q := by
        rw [sum_add_distrib, ← sum_filter]
        simp [G, mul_comm 8]
  have hgr : G.card * r ≤ 2*r := Nat.mul_le_mul_right r (by omega)
  omega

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

/-- Assemble all the restrictions with a budget of K*b colors, then
use the hereditary binary property twice. -/
theorem four_of_scales [Fintype V] {E : Finset (Finset V)} {b m K : ℕ}
    (h : HasPolychromatic 2 3 E) (hb : 0 < b) (hK : 0 < K)
    (D : Fin m → Finset V) (t : Fin m → ℕ)
    (load : ∀ v, (univ.filter fun i => v ∈ D i).card ≤ b)
    (ht : ∀ i, 8*(K*b) < t i)
    (cover : ∀ e ∈ E, ∃ i, t i ≤ (e ∩ D i).card ∧ (e ∩ D i).card ≤ 2*t i)
    (P : Fin m → V → V → ℝ)
    (nn : ∀ i v u, 0 ≤ P i v u) (diag : ∀ i v, P i v v = 0)
    (row : ∀ i v, (∑ u, P i v u) ≤ if v ∈ D i then 1 else 0)
    (dense : ∀ i, ∀ e ∈ E, t i ≤ (e ∩ D i).card → (e ∩ D i).card ≤ 2*t i →
      ∀ f ⊆ e ∩ D i, t i < 4*f.card →
        2 * (f.card : ℝ) < (K : ℝ) * (∑ v ∈ f, ∑ u ∈ f, P i v u)) :
    ∃ c : V → Fin 2 × Fin 2, ∀ e ∈ E, ∀ i, ∃ v ∈ e, c v = i := by
  classical
  let W (v u : V) := (∑ i, P i v u) / (b : ℝ)
  have wnn (v u : V) : 0 ≤ W v u := div_nonneg
    (sum_nonneg fun i _ => nn i v u) (Nat.cast_nonneg b)
  have wd (v : V) : W v v = 0 := by simp [W, diag]
  obtain ⟨p,hp⟩ := reverse_color W wnn wd (scale_sum hb D P nn load row) (Nat.mul_pos hK hb) univ
  suffices wide : ∀ e ∈ E, 0 ≤ e.card →
      3 ≤ (univ.filter fun i => 3 ≤ (e ∩ (univ.filter fun v => p v = i)).card).card by
    obtain ⟨c,hc⟩ := four_of_groups h p wide
    exact ⟨c, fun e he => hc e he (Nat.zero_le _)⟩
  intro e he _
  obtain ⟨j,hlo,hhi⟩ := cover e he
  have sm (i : Fin (K*b)) : 4 * ((e ∩ D j).filter fun v => p v = i).card ≤ t j := by
    by_contra! hbig
    let f := (e ∩ D j).filter fun v => p v = i
    have hu := dense j e he hlo hhi f (filter_subset _ _) hbig
    have hm := hp f (subset_univ f) i fun _ hv => (mem_filter.mp hv).2
    exact (not_lt_of_ge hm) (lt_of_lt_of_le hu (one_scale (K := K) hb P nn f j))
  refine (many_of_small p _ hlo (ht j) sm).trans (card_le_card ?_)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (card_le_card ?_)⟩
  intro v hv
  obtain ⟨ha,hb'⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨(mem_inter.mp ha).1, hb'⟩

theorem hereditary_trace {E : Finset (Finset V)} (h : HasPolychromatic 2 3 E)
    (X : Finset V) (r : ℕ) :
    HasPolychromatic 2 3 ((E.filter fun e => r ≤ (e ∩ X).card).image fun e => e ∩ X) := by
  intro Y
  obtain ⟨c,hc⟩ := h (X ∩ Y)
  refine ⟨c, ?_⟩
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  rw [inter_assoc]
  exact hc f (mem_filter.mp hf).1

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

theorem scale_weights (h1 : H1) :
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

theorem main : H1 → H2 → type_of% @OMA.S_mo_332985.main := by
  intro h1 hm
  obtain ⟨K,N,hK,hs⟩ := scale_weights h1
  obtain ⟨r, hr⟩ := hm (N + 8*K + 1)
  refine ⟨r, ?_⟩
  intro V _ _ E h X
  let F := (E.filter fun e => r ≤ (e ∩ X).card).image fun e => e ∩ X
  have large (f : Finset V) (hf : f ∈ F) : r ≤ f.card := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp he).2
  have hF : HasPolychromatic 2 3 F := hereditary_trace h X r
  obtain ⟨b, m, hb, D, t, load, ht, cover⟩ := hr V F hF large
  have ht' (i : Fin m) : N ≤ t i ∧ 8*(K*b) < t i := by
    have hu := ht i
    rw [add_mul, add_mul, one_mul, mul_assoc] at hu
    have hn : N ≤ N * b := Nat.le_mul_of_pos_right _ hb
    omega
  choose P nn diag row dense using fun i => hs V F hF (D i) (t i) (ht' i).1
  obtain ⟨c,hc⟩ := four_of_scales hF hb hK D t load (fun i => (ht' i).2) cover
    P nn diag row dense
  let g (z : Fin 2 × Fin 2) : Fin 3 := if z.1 = 0 then ⟨z.2.val, by omega⟩ else 2
  have onto : Function.Surjective g := by
    intro i
    fin_cases i
    · exact ⟨(0,0), rfl⟩
    · exact ⟨(0,1), rfl⟩
    · exact ⟨(1,0), rfl⟩
  refine ⟨fun v => g (c v), ?_⟩
  intro e he hsize i
  have hf : e ∩ X ∈ F := mem_image.mpr ⟨e, mem_filter.mpr ⟨he,hsize⟩, rfl⟩
  obtain ⟨z,rfl⟩ := onto i
  obtain ⟨v,hv,heq⟩ := hc _ hf z
  exact ⟨v,hv,congrArg g heq⟩

end OMA.R_mo_332985_R2
