import OMAReductions.R_opg_3_edge_coloring_conjecture_R1_H2_R1

-- Reduction opg-3-edge-coloring-conjecture.R1.H2.R1.H2.R1 of step opg-3-edge-coloring-conjecture.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R1

/-!
Here are three sufficient conditions for removing an edge.

* A bicolored circuit has a chord. Otherwise each edge lies on a cut of
  its own color. These cuts give independent interchanges on components
  of the other two colors.
* There is a closed walk without immediate reversal of length 5 to 10.
  We reason on its cyclic word of colors. Rotation, reversal, renaming
  and the interchanges above reduce every possible pattern to one with
  a singleton color, impossible for a monochromatic cut. See the finite
  certificates below. Related short-cycle and chord results appear in
  Luo, Hao and Zhang, Removable edges and stability of 4-flow,
  Discrete Mathematics 349 (2026), 115233, Lemma 1.3 and Theorem 4.1.
* The two colors other than zero run between the two sides of a partition
  with at most one color-zero edge internal to the first side. In particular
  this covers bipartite graphs. Use a signed modular orientation and a
  minimum set with at most one entering arc.

The remaining two steps ask for one even set A and one edge e outside A.
Every cut avoiding A must have even size after e is omitted. Equivalently,
contracting the components of A leaves even degrees after deletion.
The extension lemma constructs the second parity coordinate. The compression
lemma turns the resulting integer circulation into the required bounded flow.
The two subproblems distinguish the presence and absence of a two-edge cut.
-/

open OMA.S_opg_3_edge_coloring_conjecture
open Finset
open scoped Classical
namespace FlowShift

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {src tgt : E → V}

omit [Fintype V] in
lemma balance_iff (f : E → ℤ) : IsConservative src tgt f ↔
    ∀ v, (∑ d, ((if tgt d = v then (1 : ℤ) else 0) -
      (if src d = v then 1 else 0)) * f d) = 0 := by
  unfold IsConservative
  simp only [sum_filter, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sub_eq_zero]

omit [Fintype V] in
lemma add_arc {x y z : V} {c : E → ℤ} {a : E} {s : ℤ}
    (hc : ∀ v, (∑ d, ((if tgt d = v then (1 : ℤ) else 0) -
      (if src d = v then 1 else 0)) * c d) =
      (if y = v then 1 else 0) - (if x = v then 1 else 0))
    (ha : (src a = y ∧ tgt a = z ∧ s = 1) ∨ (src a = z ∧ tgt a = y ∧ s = -1)) :
    ∀ v, (∑ d, ((if tgt d = v then (1 : ℤ) else 0) -
      (if src d = v then 1 else 0)) * (c d + if d = a then s else 0)) =
      (if z = v then 1 else 0) - (if x = v then 1 else 0) := by
  intro v
  simp only [mul_add, sum_add_distrib, hc v, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    if_true]
  rcases ha with ⟨h, h', rfl⟩ | ⟨h, h', rfl⟩ <;> rw [h, h'] <;> ring

-- Grow a set of reachable vertices, each with a path supported inside the set.
lemma circuit_of_crossing (e : E) (A : E → ℤ → Prop)
    (h : ∀ S : Finset V, tgt e ∈ S → src e ∉ S →
      ∃ d, d ≠ e ∧ ((src d ∈ S ∧ tgt d ∉ S ∧ A d 1) ∨
        (tgt d ∈ S ∧ src d ∉ S ∧ A d (-1)))) :
    ∃ c : E → ℤ, IsConservative src tgt c ∧ c e = 1 ∧
      ∀ d, d ≠ e → c d = 0 ∨ (c d = 1 ∨ c d = -1) ∧ A d (c d) := by
  let good (S : Finset V) := tgt e ∈ S ∧ ∀ y ∈ S, ∃ c : E → ℤ,
    (∀ v, (∑ d, ((if tgt d = v then (1 : ℤ) else 0) -
      (if src d = v then 1 else 0)) * c d) =
      (if y = v then 1 else 0) - (if tgt e = v then 1 else 0)) ∧
    ∀ d, c d = 0 ∨ d ≠ e ∧ src d ∈ S ∧ tgt d ∈ S ∧
      (c d = 1 ∨ c d = -1) ∧ A d (c d)
  have hg : good {tgt e} := by
    refine ⟨by simp, fun y hy => ?_⟩
    rw [mem_singleton.mp hy]
    exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨S, hm, hmax⟩ := exists_max_image (univ.filter good) card
    ⟨_, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  obtain ⟨ht, paths⟩ := (mem_filter.mp hm).2
  by_cases hs : src e ∈ S
  · obtain ⟨c,hc,ha⟩ := paths _ hs
    refine ⟨fun d => c d + if d = e then 1 else 0, (balance_iff _).mpr ?_, ?_, ?_⟩
    · intro v
      simpa using add_arc (a := e) (s := 1) (z := tgt e) hc
        (Or.inl ⟨rfl, rfl, rfl⟩) v
    · have he := ha e
      simp at he
      simp [he]
    · intro d hd
      simp only [if_neg hd, add_zero]
      exact (ha d).imp_right fun hd' => hd'.2.2.2
  obtain ⟨a,ha,hor⟩ := h S ht hs
  have step : ∃ y ∈ S, ∃ z ∉ S, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ A a s ∧
      ((src a = y ∧ tgt a = z ∧ s = 1) ∨ (src a = z ∧ tgt a = y ∧ s = -1)) := by
    rcases hor with ⟨i,j,k⟩ | ⟨i,j,k⟩
    · exact ⟨_, i, _, j, 1, .inl rfl, k, .inl ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨_, i, _, j, -1, .inr rfl, k, .inr ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨y,hy,z,hz,s,hsg,hsA,hsd⟩ := step
  have better : good (insert z S) := by
    refine ⟨mem_insert_of_mem ht, fun v hv => ?_⟩
    rcases mem_insert.mp hv with rfl | hvs
    · obtain ⟨c, hc, hk⟩ := paths y hy
      refine ⟨fun d => c d + if d = a then s else 0, add_arc hc hsd, fun d => ?_⟩
      by_cases hda : d = a
      · subst d
        have h0 : c a = 0 := by
          rcases hk a with h0 | ⟨_,hl,hr,_⟩
          · exact h0
          rcases hsd with ⟨_, h', _⟩ | ⟨h', _, _⟩
          · exact (hz (h' ▸ hr)).elim
          · exact (hz (h' ▸ hl)).elim
        simp only [h0, if_true, zero_add]
        right
        refine ⟨ha, ?_, ?_, hsg, hsA⟩ <;>
          rcases hsd with ⟨hl,hr,_⟩ | ⟨hl,hr,_⟩ <;> simp [hl, hr, hy]
      simp only [if_neg hda, add_zero]
      exact (hk d).imp_right fun k =>
        ⟨k.1, mem_insert_of_mem k.2.1, mem_insert_of_mem k.2.2.1, k.2.2.2⟩
    · obtain ⟨c, hc, hk⟩ := paths v hvs
      exact ⟨c,hc,fun d => (hk d).imp_right fun k =>
        ⟨k.1, mem_insert_of_mem k.2.1, mem_insert_of_mem k.2.2.1, k.2.2.2⟩⟩
  have hle := hmax _ (mem_filter.mpr ⟨mem_univ _, better⟩)
  rw [card_insert_of_notMem hz] at hle
  omega

omit [Fintype V] in
lemma cut_zero {f : E → ℤ} (hf : IsConservative src tgt f) (S : Finset V) :
    (∑ d, ((if tgt d ∈ S then (1 : ℤ) else 0) -
      (if src d ∈ S then 1 else 0)) * f d) = 0 := by
  have h := sum_congr (s₁ := S) rfl fun v _ => (balance_iff _).mp hf v
  rw [sum_comm] at h
  simpa only [← sum_mul, sum_sub_distrib, sum_ite_eq, sum_const_zero] using h

omit [Fintype V] in
lemma scale {c : E → ℤ} (hc : IsConservative src tgt c) (k : ℤ) :
    IsConservative src tgt (fun d => k * c d) := by
  intro v
  simp only [← mul_sum, hc v]

omit [Fintype V] in
lemma shift {f c : E → ℤ} (hf : IsConservative src tgt f)
    (hc : IsConservative src tgt c) (k : ℤ) :
    IsConservative src tgt (fun d => f d - k * c d) := by
  intro v
  simp only [sum_sub_distrib, ← mul_sum, hf v, hc v]

lemma positive_circuit {f : E → ℤ} (hf : IsConservative src tgt f)
    (e : E) (he : 0 < f e) :
    ∃ c : E → ℤ, IsConservative src tgt c ∧ c e = 1 ∧
      ∀ d, c d = 0 ∨ (c d = 1 ∧ 0 < f d) ∨ (c d = -1 ∧ f d < 0) := by
  have cross : ∀ S : Finset V, tgt e ∈ S → src e ∉ S →
      ∃ d, d ≠ e ∧ ((src d ∈ S ∧ tgt d ∉ S ∧ 0 < (1 : ℤ) * f d) ∨
        (tgt d ∈ S ∧ src d ∉ S ∧ 0 < (-1 : ℤ) * f d)) := by
    intro S ht hs
    by_contra h
    apply absurd (cut_zero hf S)
    apply ne_of_gt
    conv_lhs => rw [← sum_const_zero (s := (univ : Finset E))]
    -- Compare with the identically zero summand.
    apply sum_lt_sum
    · intro d _
      by_cases hde : d = e
      · subst d
        simp [hs,ht,he.le]
      by_cases i : tgt d ∈ S <;> by_cases j : src d ∈ S
      · simp [i,j]
      · have hk : ¬ 0 < -1 * f d := fun k => h ⟨d,hde,.inr ⟨i,j,k⟩⟩
        simp [i,j] at hk ⊢
        omega
      · have hk : ¬ 0 < 1 * f d := fun k => h ⟨d,hde,.inl ⟨j,i,k⟩⟩
        simp [i,j] at hk ⊢
        omega
      · simp [i,j]
    · exact ⟨e, mem_univ _, by simp [ht,hs,he]⟩
  obtain ⟨c,hc,ce,hsg⟩ := circuit_of_crossing (src := src) (tgt := tgt)
    e (fun d s => 0 < s * f d) cross
  refine ⟨c,hc,ce,fun d => ?_⟩
  by_cases hde : d = e
  · exact .inr (.inl ⟨hde ▸ ce, hde ▸ he⟩)
  rcases hsg d hde with h0 | ⟨hp | hn,hk⟩
  · exact .inl h0
  · exact .inr (.inl ⟨hp, by simpa [hp] using hk⟩)
  · exact .inr (.inr ⟨hn, by simpa [hn] using hk⟩)

lemma aligned_circuit {f : E → ℤ} (hf : IsConservative src tgt f)
    (e : E) (he : f e ≠ 0) :
    ∃ c : E → ℤ, IsConservative src tgt c ∧ c e ≠ 0 ∧
      ∀ d, c d = 0 ∨ (c d = 1 ∧ 0 < f d) ∨ (c d = -1 ∧ f d < 0) := by
  rcases lt_or_gt_of_ne he with hn | hp
  · obtain ⟨c,hc,ce,hsg⟩ := positive_circuit (scale hf (-1)) e (by simpa using hn)
    refine ⟨_,scale hc (-1),by simp [ce],fun d => ?_⟩
    have h := hsg d
    simp only [neg_one_mul] at h ⊢
    omega
  obtain ⟨c,hc,ce,hsg⟩ := positive_circuit hf e hp
  exact ⟨c,hc,by simp [ce],hsg⟩

-- Minimize total excess above the desired bound among all conservative representatives.
lemma compress {f : E → ℤ} (hf : IsConservative src tgt f)
    (k : ℤ) (hk : 0 < k) :
    ∃ g : E → ℤ, IsConservative src tgt g ∧
      (∀ d, g d % k = f d % k) ∧ ∀ d, |g d| < k := by
  let weight (g : E → ℤ) := ∑ d, (|g d| - (k - 1)).toNat
  let P (n : ℕ) := ∃ g : E → ℤ, IsConservative src tgt g ∧
    (∀ d, g d % k = f d % k) ∧ weight g = n
  have hp : ∃ n, P n := ⟨weight f, f, hf, fun _ => rfl, rfl⟩
  obtain ⟨g,hg,hr,hw⟩ := Nat.find_spec hp
  refine ⟨g,hg,hr,fun e => ?_⟩
  by_contra he
  rw [abs_eq_max_neg] at he
  obtain ⟨c,hc,ce,hsg⟩ := aligned_circuit hg e (by omega)
  let g' (d : E) := g d - k * c d
  have hr' (d : E) : g' d % k = f d % k := by
    rw [← hr d]
    simp [g', Int.sub_emod]
  have hle : Nat.find hp ≤ weight g' :=
    Nat.find_min' hp ⟨g',shift hg hc k,hr',rfl⟩
  have hlt : weight g' < weight g := by
    unfold weight
    apply sum_lt_sum
    · intro d _
      have h := hsg d
      rcases h with h0 | ⟨h0,hp⟩ | ⟨h0,hn⟩ <;>
        simp only [g', h0, abs_eq_max_neg, mul_zero, mul_one, mul_neg] <;> omega
    · refine ⟨e,mem_univ _,?_⟩
      have h := hsg e
      rcases h with h0 | ⟨h0,hp⟩ | ⟨h0,hn⟩ <;>
        simp only [g', h0, abs_eq_max_neg, mul_zero, mul_one, mul_neg] <;> omega
  omega

-- Zero modulo four on a single edge suffices, even if the input is unbounded.
lemma unique_zero {f : E → ℤ} (hf : IsConservative src tgt f)
    (e : E) (he : f e % 4 = 0) (hn : ∀ d, d ≠ e → f d % 4 ≠ 0) :
    ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧ (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧
      IsConservative src tgt g := by
  obtain ⟨g,hg,hr,hb⟩ := compress hf 4 (by decide)
  refine ⟨e,g,?_,fun d hd => ⟨?_,hb d⟩,hg⟩
  · have h := hb e
    rw [abs_eq_max_neg] at h
    have h' := hr e
    omega
  · have h := hn d hd
    have h' := hr d
    rw [abs_eq_max_neg]
    omega

lemma single_residue {f c : E → ℤ} (hf : IsConservative src tgt f)
    (hc : IsConservative src tgt c) (e : E) (he : c e = 1)
    (hn : ∀ d, d ≠ e → f d % 4 ≠ (f e * c d) % 4) :
    ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧ (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧
      IsConservative src tgt g := by
  apply unique_zero (shift hf hc (f e)) e (by simp [he])
  intro d hd
  have h := hn d hd
  omega

-- Resolve a four-flow into two integer circulations with no common even edge.
lemma parity_pair {f : E → ℤ} (hf : IsConservative src tgt f)
    (hn : ∀ d, 0 < |f d| ∧ |f d| < 4) :
    ∃ u v : E → ℤ, IsConservative src tgt u ∧ IsConservative src tgt v ∧
      ∀ d, u d % 2 ≠ 0 ∨ v d % 2 ≠ 0 := by
  obtain ⟨u,hu,hr,hb⟩ := compress hf 2 (by decide)
  let v (d : E) := (f d - u d) / 2
  have hv : (fun d => 2 * v d) = (fun d => f d - 1 * u d) := by
    funext d
    have h := hr d
    unfold v
    omega
  refine ⟨u,v,hu,?_,fun d => ?_⟩
  · have h := shift hf hu 1
    rw [← hv] at h
    intro x
    have hh := h x
    rw [← mul_sum, ← mul_sum] at hh
    omega
  · have h := hn d
    have j := hb d
    rw [abs_eq_max_neg] at h j
    have k := hr d
    unfold v
    omega

omit [Fintype V] in
lemma make_colors {u v : E → ℤ} (hu : IsConservative src tgt u)
    (hv : IsConservative src tgt v) (h : ∀ d, u d % 2 ≠ 0 ∨ v d % 2 ≠ 0) :
    ∃ c : E → Fin 3, ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i := by
  refine ⟨fun d => if u d % 2 = 0 then 0 else if v d % 2 = 0 then 1 else 2, fun i => ?_⟩
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl
  · refine ⟨_,hu,fun d => ?_⟩
    dsimp only
    split_ifs <;> simp <;> omega
  · refine ⟨_,hv,fun d => ?_⟩
    have hd := h d
    dsimp only
    split_ifs <;> simp <;> omega
  · refine ⟨_,shift hu hv 1,fun d => ?_⟩
    have hd := h d
    dsimp only
    split_ifs <;> simp <;> omega

-- Under failure of deletion, each edge lies in a monochromatic cut.
lemma color_cut {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (hbad : ¬ ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g)
    (e : E) :
    ∃ b : V → Bool, b (src e) ≠ b (tgt e) ∧
      ∀ d, c d ≠ c e → b (src d) = b (tgt d) := by
  by_contra h
  have cross : ∀ S : Finset V, tgt e ∈ S → src e ∉ S →
      ∃ d, d ≠ e ∧ ((src d ∈ S ∧ tgt d ∉ S ∧ c d ≠ c e) ∨
        (tgt d ∈ S ∧ src d ∉ S ∧ c d ≠ c e)) := by
    intro S ht hs
    by_contra hn
    refine h ⟨fun x => decide (x ∈ S), by simp [ht,hs], fun d hd => ?_⟩
    have hde : d ≠ e := fun he => hd (congrArg c he)
    by_cases i : src d ∈ S <;> by_cases j : tgt d ∈ S
    · simp [i,j]
    · exact (hn ⟨d,hde,.inl ⟨i,j,hd⟩⟩).elim
    · exact (hn ⟨d,hde,.inr ⟨j,i,hd⟩⟩).elim
    · simp [i,j]
  obtain ⟨a,ha,ae,ad⟩ := circuit_of_crossing (src := src) (tgt := tgt)
    e (fun d _ => c d ≠ c e) cross
  obtain ⟨u',hu',pu'⟩ := hc (c e)
  obtain ⟨u,hu,hp,hb⟩ := compress hu' 2 (by decide)
  have pu (d : E) : u d % 2 = 0 ↔ c d = c e := by rw [hp, pu']
  obtain ⟨j,hj⟩ := exists_ne (c e)
  obtain ⟨v,hv,pv⟩ := hc j
  apply hbad
  apply unique_zero (shift hu (shift hv ha 1) 2) e
  · have x := (pu e).mpr rfl
    have y := mt (pv e).mp (Ne.symm hj)
    have z := hb e
    rw [abs_eq_max_neg] at z
    omega
  intro d hde
  by_cases hdc : c d = c e
  · have x := (pu d).mpr hdc
    have y := mt (pv d).mp (hdc ▸ Ne.symm hj)
    have z := hb d
    rw [abs_eq_max_neg] at z
    have w : a d = 0 := (ad d hde).resolve_right fun k => k.2 hdc
    omega
  · have x := mt (pu d).mp hdc
    omega

omit [Fintype V] in
lemma restrict_flow {u : E → ℤ} (hu : IsConservative src tgt u) (b : V → Bool)
    (h : ∀ d, u d ≠ 0 → b (src d) = b (tgt d)) :
    IsConservative src tgt (fun d => if b (src d) then u d else 0) := by
  intro x
  calc
    _ = ∑ d ∈ univ.filter (fun d => tgt d = x), (if b x then u d else 0) := by
      apply sum_congr rfl
      intro d hd
      by_cases hu0 : u d = 0
      · simp [hu0]
      dsimp only
      rw [h d hu0, (mem_filter.mp hd).2]
    _ = ∑ d ∈ univ.filter (fun d => src d = x), (if b x then u d else 0) := by
      cases hb : b x <;> simp [hu x]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      dsimp only
      rw [(mem_filter.mp hd).2]

lemma switch_colors {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (i : Fin 3) (b : V → Bool) (h : ∀ d, c d ≠ i → b (src d) = b (tgt d)) :
    ∀ j : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ (if b (src d) then -(i + c d) else c d) = j := by
  intro j
  obtain ⟨v,hv,pv⟩ := hc j
  by_cases hji : j = i
  · subst j
    have fixed : ∀ a x : Fin 3, -(a + x) = a ↔ x = a := by decide
    refine ⟨_,hv,fun d => ?_⟩
    rw [pv d]
    split
    · exact (fixed _ _).symm
    · rfl
  obtain ⟨u',hu',pu'⟩ := hc i
  obtain ⟨u,hu,hp,hb⟩ := compress hu' 2 (by decide)
  have pu (d : E) : u d % 2 = 0 ↔ c d = i := by rw [hp, pu']
  have hs : ∀ d, u d ≠ 0 → b (src d) = b (tgt d) := by
    intro d hn
    apply h d
    intro hi
    have hm := (pu d).mpr hi
    have hb' := hb d
    rw [abs_eq_max_neg] at hb'
    omega
  refine ⟨_,shift hv (restrict_flow hu b hs) 1,fun d => ?_⟩
  have swap : ∀ a x y : Fin 3, y ≠ a → (-(a + x) = y ↔ x ≠ a ∧ x ≠ y) := by decide
  by_cases hbd : b (src d) = true
  · simp only [hbd, if_true, one_mul, swap i (c d) j hji]
    have h1 := pv d
    have h2 := pu d
    omega
  · simp [hbd,pv]

omit [Fintype V] [Fintype E] in
lemma odd_sum (f : E → ℤ) (s : Finset E) (h : ∀ d ∈ s, f d % 2 ≠ 0) :
    (∑ d ∈ s, f d) = (s.card : ℤ) + 2 * ∑ d ∈ s, (f d / 2) := by
  calc
    _ = ∑ d ∈ s, (1 + 2 * (f d / 2)) := by
      refine sum_congr rfl fun d hd => ?_
      have hp := h d hd
      omega
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp

omit [Fintype V] in
lemma all_colors {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (deg : ∀ x : V, (univ.filter fun e => src e = x).card +
      (univ.filter fun e => tgt e = x).card = 3)
    (x : V) :
    ((univ.filter fun e => src e = x).disjSum
      (univ.filter fun e => tgt e = x)).image (Sum.elim c c) = univ := by
  let A := univ.filter fun e => src e = x
  let B := univ.filter fun e => tgt e = x
  let I := A.disjSum B
  let col := Sum.elim c c
  have hcard : A.card + B.card = 3 := deg x
  have hall : I.image col = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨u,hu,pu⟩ := hc i
    by_contra h
    have ha : ∀ d ∈ A, u d % 2 ≠ 0 := fun d hA h0 =>
      h (mem_image.mpr ⟨Sum.inl d,inl_mem_disjSum.mpr hA,(pu d).mp h0⟩)
    have hb : ∀ d ∈ B, u d % 2 ≠ 0 := fun d hB h0 =>
      h (mem_image.mpr ⟨Sum.inr d,inr_mem_disjSum.mpr hB,(pu d).mp h0⟩)
    have heq : ∑ d ∈ B, u d = ∑ d ∈ A, u d := hu x
    rw [odd_sum u A ha, odd_sum u B hb] at heq
    omega
  exact hall

omit [Fintype V] in
lemma proper_colors {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (deg : ∀ x : V, (univ.filter fun e => src e = x).card +
      (univ.filter fun e => tgt e = x).card = 3)
    {x : V} {e d : E} (he : src e = x ∨ tgt e = x) (hd : src d = x ∨ tgt d = x)
    (hne : e ≠ d) : c e ≠ c d := by
  let A := univ.filter fun e => src e = x
  let B := univ.filter fun e => tgt e = x
  let I := A.disjSum B
  let col := Sum.elim c c
  have hcard : A.card + B.card = 3 := deg x
  have hall : I.image col = univ := all_colors hc deg x
  have hinj : Set.InjOn col (↑I : Set (E ⊕ E)) := by
    apply card_image_iff.mp
    rw [hall]
    simp [I,hcard]
  have rep (a : E) (h : src a = x ∨ tgt a = x) :
      ∃ t ∈ I, col t = c a ∧ Sum.elim id id t = a := by
    rcases h with hs | ht
    · exact ⟨Sum.inl a,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,hs⟩),rfl,rfl⟩
    · exact ⟨Sum.inr a,inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,ht⟩),rfl,rfl⟩
  obtain ⟨m,hm,hm',hm''⟩ := rep e he
  obtain ⟨n,hn,hn',hn''⟩ := rep d hd
  intro heq
  have hmn := hinj hm hn (hm'.trans (heq.trans hn'.symm))
  exact hne (hm''.symm.trans ((congrArg (Sum.elim id id) hmn).trans hn''))

-- A function on a finite cycle cannot jump at a single position.
lemma two_jumps {n : ℕ} [NeZero n] (b : Fin n → Bool) (k : Fin n)
    (hk : b k ≠ b (k + 1)) :
    ∃ j, j ≠ k ∧ b j ≠ b (j + 1) := by
  by_contra! h
  let f (i : Fin n) : ℤ := (b i).toNat
  have heq : (∑ i, (f (i + 1) - f i)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f)
  rw [sum_eq_single k] at heq
  · unfold f at heq
    cases ha : b k <;> cases hb : b (k + 1) <;> simp_all
  · intro i _ hi
    simp [f,h i hi]
  · simp

lemma no_single_color {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (hbad : ¬ ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g)
    {n : ℕ} [NeZero n] (x : Fin n → V) (a : Fin n → E)
    (ha : ∀ i, (src (a i) = x i ∧ tgt (a i) = x (i+1)) ∨
      (tgt (a i) = x i ∧ src (a i) = x (i+1))) (k : Fin n) :
    ∃ j, j ≠ k ∧ c (a j) = c (a k) := by
  obtain ⟨b,hb,hs⟩ := color_cut hc hbad (a k)
  have hd : b (x k) ≠ b (x (k+1)) := by
    rcases ha k with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rwa [h1,h2] at hb
    · rw [h1,h2] at hb
      exact Ne.symm hb
  obtain ⟨j,hj,hj'⟩ := two_jumps (fun i => b (x i)) k hd
  refine ⟨j,hj,?_⟩
  by_contra hn
  have he := hs (a j) hn
  rcases ha j with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at he
  · exact hj' he
  · exact hj' he.symm

-- For each position i, a i is the next occurrence of the pivot color z.
-- Distances d certify that the indicated representatives can be reached.
-- Any two positions with different switch bits have neighboring representatives
-- in the cyclic order of the pivot edges, hence distinct component labels.
lemma reject_move {A : Type} {n : ℕ} [NeZero n] {W : (Fin n → Fin 3) → Prop}
    (sym : ∀ w, W w → ∀ (k : Fin n) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin n → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    {v : Fin n → Fin 3} (bad : ¬ W v) (w : Fin n → Fin 3) (z : Fin 3)
    (a : Fin n → Fin n) (d : Fin n → ℕ) (bits : Fin n → Bool)
    (k : Fin n) (r : Bool) (p : Fin 3 → Fin 3)
    (check : (∀ i, (w i = z ∧ a i = i) ∨
        (w i ≠ z ∧ a i = a (i+1) ∧ d (i+1) < d i)) ∧
      (∀ i j, bits i ≠ bits j → a (a i + 1) = a j ∨ a (a j + 1) = a i) ∧
      (∀ i j, p i = p j → i = j) ∧
      (∀ i, let t := if r then k-i else k+i
            v i = p (if bits t then -(z + w t) else w t))) :
    ¬ W w := by
  intro hw
  obtain ⟨ha,hsep,hp,heq⟩ := check
  obtain ⟨l,hl,hs⟩ := steps w hw z
  have rep (i : Fin n) : w (a i) = z ∧ l i = l (a i) := by
    induction i using WellFounded.induction (measure d).wf with
    | h i ih =>
      rcases ha i with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
      · rw [h₂]
        exact ⟨h₁,rfl⟩
      · rw [h₂,(hl i).mpr h₁]
        exact ih (i+1) h₃
  have diff (i j : Fin n) (h : a (a i + 1) = a j) : l i ≠ l j := by
    intro he
    have hb : l (a i) = l (a i + 1) := by
      rw [(rep (a i + 1)).2,h,← (rep i).2,← (rep j).2,he]
    exact (hl (a i)).mp hb (rep i).1
  have same (i j : Fin n) (he : l i = l j) : bits i = bits j := by
    by_contra h
    exact (hsep i j h).elim (fun t => diff i j t he) (fun t => diff j i t he.symm)
  let q (x : A) := decide (∃ i, l i = x ∧ bits i = true)
  have hq (i : Fin n) : q (l i) = bits i := by
    apply Bool.eq_iff_iff.mpr
    simp only [q,decide_eq_true_eq]
    exact ⟨fun ⟨j,hj,hb⟩ => (same i j hj.symm).trans hb,fun h => ⟨i,rfl,h⟩⟩
  apply bad
  have h := sym _ (hs q) k r p hp
  simp only [hq] at h
  rw [funext heq]
  exact h

-- Each row of classify gives the possible words up to cyclic rotation,
-- reversal and renaming after the first two colors have been fixed.
-- An alternating word of length ten is omitted because word_normal_form
-- supplies a third color. All the finite tests use kernel reduction.
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1200 in
set_option maxHeartbeats 1500000 in
lemma classify5 :
    ∀ x2 : Fin 3, 1 ≠ x2 →
    ∀ x3 : Fin 3, x2 ≠ x3 →
    ∀ x4 : Fin 3, x3 ≠ x4 →
    x4 ≠ 0 →
    let w : Fin 5 → Fin 3 := ![0,1,x2,x3,x4]
    ∃ k : Fin 5, ∃ r : Bool,
      let y (i : Fin 5) := w (if r then k-i else k+i)
      let z (i : Fin 5) : Fin 3 := if y i = y 0 then 0 else if y i = y 1 then 1 else 2
      (∀ j, z j = (![0,1,0,1,2] : Fin 5 → Fin 3) j) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1200 in
set_option maxHeartbeats 1500000 in
lemma classify6 :
    ∀ x2 : Fin 3, 1 ≠ x2 →
    ∀ x3 : Fin 3, x2 ≠ x3 →
    ∀ x4 : Fin 3, x3 ≠ x4 →
    ∀ x5 : Fin 3, x4 ≠ x5 →
    x5 ≠ 0 →
    let w : Fin 6 → Fin 3 := ![0,1,x2,x3,x4,x5]
    ∃ k : Fin 6, ∃ r : Bool,
      let y (i : Fin 6) := w (if r then k-i else k+i)
      let z (i : Fin 6) : Fin 3 := if y i = y 0 then 0 else if y i = y 1 then 1 else 2
      (∀ j, z j = (![0,1,0,1,0,2] : Fin 6 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,1] : Fin 6 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,1,2] : Fin 6 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,2,0,1,2] : Fin 6 → Fin 3) j) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1200 in
set_option maxHeartbeats 1500000 in
lemma classify7 :
    ∀ x2 : Fin 3, 1 ≠ x2 →
    ∀ x3 : Fin 3, x2 ≠ x3 →
    ∀ x4 : Fin 3, x3 ≠ x4 →
    ∀ x5 : Fin 3, x4 ≠ x5 →
    ∀ x6 : Fin 3, x5 ≠ x6 →
    x6 ≠ 0 →
    let w : Fin 7 → Fin 3 := ![0,1,x2,x3,x4,x5,x6]
    ∃ k : Fin 7, ∃ r : Bool,
      let y (i : Fin 7) := w (if r then k-i else k+i)
      let z (i : Fin 7) : Fin 3 := if y i = y 0 then 0 else if y i = y 1 then 1 else 2
      (∀ j, z j = (![0,1,0,1,0,1,2] : Fin 7 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,2] : Fin 7 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,0,1,2] : Fin 7 → Fin 3) j) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1200 in
set_option maxHeartbeats 1500000 in
lemma classify8 :
    ∀ x2 : Fin 3, 1 ≠ x2 →
    ∀ x3 : Fin 3, x2 ≠ x3 →
    ∀ x4 : Fin 3, x3 ≠ x4 →
    ∀ x5 : Fin 3, x4 ≠ x5 →
    ∀ x6 : Fin 3, x5 ≠ x6 →
    ∀ x7 : Fin 3, x6 ≠ x7 →
    x7 ≠ 0 →
    let w : Fin 8 → Fin 3 := ![0,1,x2,x3,x4,x5,x6,x7]
    ∃ k : Fin 8, ∃ r : Bool,
      let y (i : Fin 8) := w (if r then k-i else k+i)
      let z (i : Fin 8) : Fin 3 := if y i = y 0 then 0 else if y i = y 1 then 1 else 2
      (∀ j, z j = (![0,1,0,1,0,1,0,2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,2,1,2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,1,2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,1,0,2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,1,0,1,2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,2,0,2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,0,1,0,2] : Fin 8 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,1,0,1] : Fin 8 → Fin 3) j) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1200 in
set_option maxHeartbeats 1500000 in
lemma classify9 :
    ∀ x2 : Fin 3, 1 ≠ x2 →
    ∀ x3 : Fin 3, x2 ≠ x3 →
    ∀ x4 : Fin 3, x3 ≠ x4 →
    ∀ x5 : Fin 3, x4 ≠ x5 →
    ∀ x6 : Fin 3, x5 ≠ x6 →
    ∀ x7 : Fin 3, x6 ≠ x7 →
    ∀ x8 : Fin 3, x7 ≠ x8 →
    x8 ≠ 0 →
    let w : Fin 9 → Fin 3 := ![0,1,x2,x3,x4,x5,x6,x7,x8]
    ∃ k : Fin 9, ∃ r : Bool,
      let y (i : Fin 9) := w (if r then k-i else k+i)
      let z (i : Fin 9) : Fin 3 := if y i = y 0 then 0 else if y i = y 1 then 1 else 2
      (∀ j, z j = (![0,1,0,1,0,1,0,1,2] : Fin 9 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,1,0,2] : Fin 9 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,2,1,2] : Fin 9 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,1,2,0,2] : Fin 9 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,1,0,2,1,2] : Fin 9 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,2,0,1,2,0,1,2] : Fin 9 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,1,2,0,2] : Fin 9 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,2,0,1,2] : Fin 9 → Fin 3) j) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1200 in
set_option maxHeartbeats 1500000 in
lemma classify10 :
    ∀ x2 : Fin 3, 1 ≠ x2 →
    ∀ x3 : Fin 3, x2 ≠ x3 →
    ∀ x4 : Fin 3, x3 ≠ x4 →
    ∀ x5 : Fin 3, x4 ≠ x5 →
    ∀ x6 : Fin 3, x5 ≠ x6 →
    ∀ x7 : Fin 3, x6 ≠ x7 →
    ∀ x8 : Fin 3, x7 ≠ x8 →
    ∀ x9 : Fin 3, x8 ≠ x9 →
    x9 ≠ 0 →
    let w : Fin 10 → Fin 3 := ![0,1,x2,x3,x4,x5,x6,x7,x8,x9]
    (∃ i, w i = 2) →
    ∃ k : Fin 10, ∃ r : Bool,
      let y (i : Fin 10) := w (if r then k-i else k+i)
      let z (i : Fin 10) : Fin 3 := if y i = y 0 then 0 else if y i = y 1 then 1 else 2
      (∀ j, z j = (![0,1,0,1,0,1,0,1,0,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,0,1,0,2,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,0,1,2,0,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,2,1,0,2,0,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,1,0,2,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,2,0,1,0,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,2,1,0,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,2,1,2,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,1,2,0,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,1,2,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,2,1,0,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,1,0,1,0,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,1,0,2,0,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,1,2,0,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,1,2,1,0,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,0,2,0,2,1,2] : Fin 10 → Fin 3) j) ∨
      (∀ j, z j = (![0,1,0,1,2,0,1,0,1,2] : Fin 10 → Fin 3) j) := by
  decide +kernel

-- Each rejection cites an earlier row. Its data are the pivot color,
-- representatives, distances, switch bits, and the rotation, reversal
-- and color permutation identifying the result with that earlier row.
set_option maxHeartbeats 2000000 in
lemma orbits5 {A : Type} (W : (Fin 5 → Fin 3) → Prop)
    (_sym : ∀ w, W w → ∀ (k : Fin 5) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (_steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 5 → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i)
    (w : Fin 5 → Fin 3) (_hw : W w) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (_hw2 : w 2 = 2) (hp : ∀ i, w i ≠ w (i+1))
    (norm : ∀ k : Fin 5, ∀ r : Bool, let y (i : Fin 5) := w (if r then k-i else k+i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2)) :
    False := by
  have h0 : ¬ W ![0,1,0,1,2] := by
    intro h
    exact (by decide : ¬ ∃ j : Fin 5, j ≠ 4 ∧
      (![0,1,0,1,2] : Fin 5 → Fin 3) j = 2) (pairs _ h 4)
  have hw' : ![0,1,w 2,w 3,w 4] = w := by
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    all_goals rfl
  have h := classify5 (w 2) (by rw [← hw1]; exact hp 1) (w 3) (hp 2) (w 4) (hp 3)
    (by rw [← hw0]; exact hp 4)
  dsimp only at h
  rw [hw'] at h
  obtain ⟨k,r,hr⟩ := h
  have hh := norm k r
  exact h0 ((funext hr) ▸ hh)

set_option maxHeartbeats 2000000 in
lemma orbits6 {A : Type} (W : (Fin 6 → Fin 3) → Prop)
    (sym : ∀ w, W w → ∀ (k : Fin 6) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 6 → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i)
    (w : Fin 6 → Fin 3) (_hw : W w) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (_hw2 : w 2 = 2) (hp : ∀ i, w i ≠ w (i+1))
    (norm : ∀ k : Fin 6, ∀ r : Bool, let y (i : Fin 6) := w (if r then k-i else k+i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2)) :
    False := by
  have h0 : ¬ W ![0,1,0,1,0,2] := by
    intro h
    exact (by decide : ¬ ∃ j : Fin 6, j ≠ 5 ∧
      (![0,1,0,1,0,2] : Fin 6 → Fin 3) j = 2) (pairs _ h 5)
  have h1 : ¬ W ![0,1,0,1,0,1] :=
    reject_move sym steps h0 _ 0 ![0,2,2,4,4,0] ![0,1,0,1,0,1]
      ![false,false,false,true,true,false] 2 true ![0,1,2] (by decide +kernel)
  have h2 : ¬ W ![0,1,0,2,1,2] :=
    reject_move sym steps h0 _ 0 ![0,2,2,0,0,0] ![0,1,0,3,2,1]
      ![false,true,true,false,false,false] 3 true ![1,2,0] (by decide +kernel)
  have h3 : ¬ W ![0,1,2,0,1,2] :=
    reject_move sym steps h2 _ 0 ![0,3,3,3,0,0] ![0,2,1,0,2,1]
      ![false,true,true,true,false,false] 1 true ![1,2,0] (by decide +kernel)
  have hw' : ![0,1,w 2,w 3,w 4,w 5] = w := by
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    all_goals rfl
  have h := classify6 (w 2) (by rw [← hw1]; exact hp 1) (w 3) (hp 2) (w 4) (hp 3) (w 5) (hp 4)
    (by rw [← hw0]; exact hp 5)
  dsimp only at h
  rw [hw'] at h
  obtain ⟨k,r,hr⟩ := h
  have hh := norm k r
  rcases hr with t0 | t1 | t2 | t3
  · exact h0 ((funext t0) ▸ hh)
  · exact h1 ((funext t1) ▸ hh)
  · exact h2 ((funext t2) ▸ hh)
  · exact h3 ((funext t3) ▸ hh)

set_option maxHeartbeats 2000000 in
lemma orbits7 {A : Type} (W : (Fin 7 → Fin 3) → Prop)
    (sym : ∀ w, W w → ∀ (k : Fin 7) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 7 → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i)
    (w : Fin 7 → Fin 3) (_hw : W w) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (_hw2 : w 2 = 2) (hp : ∀ i, w i ≠ w (i+1))
    (norm : ∀ k : Fin 7, ∀ r : Bool, let y (i : Fin 7) := w (if r then k-i else k+i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2)) :
    False := by
  have h0 : ¬ W ![0,1,0,1,0,1,2] := by
    intro h
    exact (by decide : ¬ ∃ j : Fin 7, j ≠ 6 ∧
      (![0,1,0,1,0,1,2] : Fin 7 → Fin 3) j = 2) (pairs _ h 6)
  have h1 : ¬ W ![0,1,0,1,2,0,2] :=
    reject_move sym steps h0 _ 0 ![0,2,2,5,5,5,0] ![0,1,0,2,1,0,1]
      ![false,true,true,true,true,true,false] 3 true ![1,2,0] (by decide +kernel)
  have h2 : ¬ W ![0,1,0,2,0,1,2] :=
    reject_move sym steps h0 _ 0 ![0,2,2,4,4,0,0] ![0,1,0,1,0,2,1]
      ![false,false,false,true,true,false,false] 0 false ![0,1,2] (by decide +kernel)
  have hw' : ![0,1,w 2,w 3,w 4,w 5,w 6] = w := by
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    all_goals rfl
  have h := classify7 (w 2) (by rw [← hw1]; exact hp 1) (w 3) (hp 2) (w 4) (hp 3) (w 5) (hp 4) (w 6) (hp 5)
    (by rw [← hw0]; exact hp 6)
  dsimp only at h
  rw [hw'] at h
  obtain ⟨k,r,hr⟩ := h
  have hh := norm k r
  rcases hr with t0 | t1 | t2
  · exact h0 ((funext t0) ▸ hh)
  · exact h1 ((funext t1) ▸ hh)
  · exact h2 ((funext t2) ▸ hh)

set_option maxHeartbeats 2000000 in
lemma orbits8 {A : Type} (W : (Fin 8 → Fin 3) → Prop)
    (sym : ∀ w, W w → ∀ (k : Fin 8) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 8 → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i)
    (w : Fin 8 → Fin 3) (_hw : W w) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (_hw2 : w 2 = 2) (hp : ∀ i, w i ≠ w (i+1))
    (norm : ∀ k : Fin 8, ∀ r : Bool, let y (i : Fin 8) := w (if r then k-i else k+i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2)) :
    False := by
  have h0 : ¬ W ![0,1,0,1,0,1,0,2] := by
    intro h
    exact (by decide : ¬ ∃ j : Fin 8, j ≠ 7 ∧
      (![0,1,0,1,0,1,0,2] : Fin 8 → Fin 3) j = 2) (pairs _ h 7)
  have h1 : ¬ W ![0,1,0,1,0,2,1,2] :=
    reject_move sym steps h0 _ 0 ![0,2,2,4,4,0,0,0] ![0,1,0,1,0,3,2,1]
      ![false,true,true,true,true,false,false,false] 5 true ![1,2,0] (by decide +kernel)
  have h2 : ¬ W ![0,1,0,1,2,0,1,2] :=
    reject_move sym steps h1 _ 0 ![0,2,2,5,5,5,0,0] ![0,1,0,2,1,0,2,1]
      ![false,true,true,true,true,true,false,false] 3 true ![1,2,0] (by decide +kernel)
  have h3 : ¬ W ![0,1,0,1,2,1,0,2] :=
    reject_move sym steps h0 _ 0 ![0,2,2,6,6,6,6,0] ![0,1,0,3,2,1,0,1]
      ![false,true,true,true,true,true,true,false] 3 true ![1,2,0] (by decide +kernel)
  have h4 : ¬ W ![0,1,0,2,1,0,1,2] :=
    reject_move sym steps h2 _ 0 ![0,2,2,5,5,5,0,0] ![0,1,0,2,1,0,2,1]
      ![false,false,false,true,true,true,false,false] 0 false ![0,1,2] (by decide +kernel)
  have h5 : ¬ W ![0,1,0,1,0,2,0,2] :=
    reject_move sym steps h1 _ 1 ![1,1,3,3,1,1,1,1] ![1,0,1,0,5,4,3,2]
      ![false,false,true,true,false,false,false,false] 0 true ![0,2,1] (by decide +kernel)
  have h6 : ¬ W ![0,1,0,2,0,1,0,2] :=
    reject_move sym steps h4 _ 1 ![1,1,5,5,5,5,1,1] ![1,0,3,2,1,0,3,2]
      ![false,false,true,true,true,true,false,false] 0 true ![0,2,1] (by decide +kernel)
  have h7 : ¬ W ![0,1,0,1,0,1,0,1] :=
    reject_move sym steps h6 _ 0 ![0,2,2,4,4,6,6,0] ![0,1,0,1,0,1,0,1]
      ![false,true,true,false,false,true,true,false] 0 false ![0,2,1] (by decide +kernel)
  have hw' : ![0,1,w 2,w 3,w 4,w 5,w 6,w 7] = w := by
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    all_goals rfl
  have h := classify8 (w 2) (by rw [← hw1]; exact hp 1) (w 3) (hp 2) (w 4) (hp 3) (w 5) (hp 4) (w 6) (hp 5) (w 7) (hp 6)
    (by rw [← hw0]; exact hp 7)
  dsimp only at h
  rw [hw'] at h
  obtain ⟨k,r,hr⟩ := h
  have hh := norm k r
  rcases hr with t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7
  · exact h0 ((funext t0) ▸ hh)
  · exact h1 ((funext t1) ▸ hh)
  · exact h2 ((funext t2) ▸ hh)
  · exact h3 ((funext t3) ▸ hh)
  · exact h4 ((funext t4) ▸ hh)
  · exact h5 ((funext t5) ▸ hh)
  · exact h6 ((funext t6) ▸ hh)
  · exact h7 ((funext t7) ▸ hh)

set_option maxHeartbeats 2000000 in
lemma orbits9 {A : Type} (W : (Fin 9 → Fin 3) → Prop)
    (sym : ∀ w, W w → ∀ (k : Fin 9) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 9 → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i)
    (w : Fin 9 → Fin 3) (_hw : W w) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (_hw2 : w 2 = 2) (hp : ∀ i, w i ≠ w (i+1))
    (norm : ∀ k : Fin 9, ∀ r : Bool, let y (i : Fin 9) := w (if r then k-i else k+i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2)) :
    False := by
  have h0 : ¬ W ![0,1,0,1,0,1,0,1,2] := by
    intro h
    exact (by decide : ¬ ∃ j : Fin 9, j ≠ 8 ∧
      (![0,1,0,1,0,1,0,1,2] : Fin 9 → Fin 3) j = 2) (pairs _ h 8)
  have h1 : ¬ W ![0,1,0,1,2,0,1,0,2] :=
    reject_move sym steps h0 _ 0 ![0,2,2,5,5,5,7,7,0] ![0,1,0,2,1,0,1,0,1]
      ![false,true,true,false,false,false,true,true,false] 2 true ![0,2,1] (by decide +kernel)
  have h2 : ¬ W ![0,1,0,1,2,0,2,1,2] :=
    reject_move sym steps h1 _ 0 ![0,2,2,5,5,5,0,0,0] ![0,1,0,2,1,0,3,2,1]
      ![false,true,true,false,false,false,false,false,false] 8 false ![1,2,0] (by decide +kernel)
  have h3 : ¬ W ![0,1,0,1,2,1,2,0,2] :=
    reject_move sym steps h2 _ 0 ![0,2,2,7,7,7,7,7,0] ![0,1,0,4,3,2,1,0,1]
      ![false,false,false,true,true,true,true,true,false] 3 false ![2,1,0] (by decide +kernel)
  have h4 : ¬ W ![0,1,0,2,1,0,2,1,2] :=
    reject_move sym steps h2 _ 0 ![0,2,2,5,5,5,0,0,0] ![0,1,0,2,1,0,3,2,1]
      ![false,false,false,true,true,true,false,false,false] 0 false ![0,1,2] (by decide +kernel)
  have h5 : ¬ W ![0,1,2,0,1,2,0,1,2] :=
    reject_move sym steps h4 _ 0 ![0,3,3,3,6,6,6,0,0] ![0,2,1,0,2,1,0,2,1]
      ![false,false,false,false,true,true,true,false,false] 4 true ![1,2,0] (by decide +kernel)
  have h6 : ¬ W ![0,1,0,1,0,1,2,0,2] :=
    reject_move sym steps h3 _ 1 ![1,1,3,3,5,5,1,1,1] ![1,0,1,0,1,0,4,3,2]
      ![false,false,false,false,true,true,false,false,false] 0 false ![0,1,2] (by decide +kernel)
  have h7 : ¬ W ![0,1,0,1,0,2,0,1,2] :=
    reject_move sym steps h6 _ 0 ![0,2,2,4,4,6,6,0,0] ![0,1,0,1,0,1,0,2,1]
      ![false,true,true,false,false,true,true,false,false] 2 false ![0,1,2] (by decide +kernel)
  have hw' : ![0,1,w 2,w 3,w 4,w 5,w 6,w 7,w 8] = w := by
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    all_goals rfl
  have h := classify9 (w 2) (by rw [← hw1]; exact hp 1) (w 3) (hp 2) (w 4) (hp 3) (w 5) (hp 4) (w 6) (hp 5) (w 7) (hp 6) (w 8) (hp 7)
    (by rw [← hw0]; exact hp 8)
  dsimp only at h
  rw [hw'] at h
  obtain ⟨k,r,hr⟩ := h
  have hh := norm k r
  rcases hr with t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7
  · exact h0 ((funext t0) ▸ hh)
  · exact h1 ((funext t1) ▸ hh)
  · exact h2 ((funext t2) ▸ hh)
  · exact h3 ((funext t3) ▸ hh)
  · exact h4 ((funext t4) ▸ hh)
  · exact h5 ((funext t5) ▸ hh)
  · exact h6 ((funext t6) ▸ hh)
  · exact h7 ((funext t7) ▸ hh)

set_option maxHeartbeats 2000000 in
lemma orbits10 {A : Type} (W : (Fin 10 → Fin 3) → Prop)
    (sym : ∀ w, W w → ∀ (k : Fin 10) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin 10 → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (pairs : ∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i)
    (w : Fin 10 → Fin 3) (_hw : W w) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (hw2 : w 2 = 2) (hp : ∀ i, w i ≠ w (i+1))
    (norm : ∀ k : Fin 10, ∀ r : Bool, let y (i : Fin 10) := w (if r then k-i else k+i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2)) :
    False := by
  have h0 : ¬ W ![0,1,0,1,0,1,0,1,0,2] := by
    intro h
    exact (by decide : ¬ ∃ j : Fin 10, j ≠ 9 ∧
      (![0,1,0,1,0,1,0,1,0,2] : Fin 10 → Fin 3) j = 2) (pairs _ h 9)
  have h1 : ¬ W ![0,1,0,2,0,1,0,2,1,2] :=
    reject_move sym steps h0 _ 0 ![0,2,2,4,4,6,6,0,0,0] ![0,1,0,1,0,1,0,3,2,1]
      ![false,true,true,false,false,true,true,false,false,false] 7 true ![1,2,0] (by decide +kernel)
  have h2 : ¬ W ![0,1,0,2,0,1,2,0,1,2] :=
    reject_move sym steps h1 _ 1 ![1,1,5,5,5,5,8,8,8,1] ![1,0,3,2,1,0,2,1,0,2]
      ![false,false,false,false,false,false,true,true,true,false] 0 false ![0,1,2] (by decide +kernel)
  have h3 : ¬ W ![0,1,0,2,1,0,2,0,1,2] :=
    reject_move sym steps h1 _ 1 ![1,1,4,4,4,8,8,8,8,1] ![1,0,2,1,0,3,2,1,0,2]
      ![false,false,false,false,false,true,true,true,true,false] 3 false ![2,1,0] (by decide +kernel)
  have h4 : ¬ W ![0,1,0,1,0,1,0,2,1,2] :=
    reject_move sym steps h2 _ 1 ![1,1,3,3,5,5,8,8,8,1] ![1,0,1,0,1,0,2,1,0,2]
      ![false,false,true,true,false,false,true,true,true,false] 1 false ![2,0,1] (by decide +kernel)
  have h5 : ¬ W ![0,1,0,1,0,2,0,1,0,2] :=
    reject_move sym steps h1 _ 1 ![1,1,3,3,7,7,7,7,1,1] ![1,0,1,0,3,2,1,0,3,2]
      ![false,false,true,true,false,false,false,false,false,false] 0 true ![0,2,1] (by decide +kernel)
  have h6 : ¬ W ![0,1,0,1,0,2,1,0,1,2] :=
    reject_move sym steps h5 _ 2 ![5,5,5,5,5,5,9,9,9,9] ![5,4,3,2,1,0,3,2,1,0]
      ![false,false,false,false,false,false,true,true,true,true] 0 false ![0,1,2] (by decide +kernel)
  have h7 : ¬ W ![0,1,0,1,0,2,1,2,1,2] :=
    reject_move sym steps h3 _ 1 ![1,1,3,3,6,6,6,8,8,1] ![1,0,1,0,2,1,0,1,0,2]
      ![false,false,true,true,false,false,false,true,true,false] 1 false ![2,0,1] (by decide +kernel)
  have h8 : ¬ W ![0,1,0,1,2,0,1,2,0,2] :=
    reject_move sym steps h6 _ 0 ![0,2,2,5,5,5,8,8,8,0] ![0,1,0,2,1,0,2,1,0,1]
      ![false,true,true,false,false,false,true,true,true,false] 2 true ![0,2,1] (by decide +kernel)
  have h9 : ¬ W ![0,1,0,1,2,0,1,2,1,2] :=
    reject_move sym steps h8 _ 0 ![0,2,2,5,5,5,0,0,0,0] ![0,1,0,2,1,0,4,3,2,1]
      ![false,true,true,false,false,false,false,false,false,false] 9 false ![1,2,0] (by decide +kernel)
  have h10 : ¬ W ![0,1,0,1,2,0,2,1,0,2] :=
    reject_move sym steps h5 _ 1 ![1,1,3,3,7,7,7,7,1,1] ![1,0,1,0,3,2,1,0,3,2]
      ![false,false,false,false,true,true,true,true,false,false] 0 false ![0,1,2] (by decide +kernel)
  have h11 : ¬ W ![0,1,0,1,2,1,0,1,0,2] :=
    reject_move sym steps h4 _ 0 ![0,2,2,6,6,6,6,8,8,0] ![0,1,0,3,2,1,0,1,0,1]
      ![false,true,true,false,false,false,false,true,true,false] 2 true ![0,2,1] (by decide +kernel)
  have h12 : ¬ W ![0,1,0,1,0,1,0,2,0,2] :=
    reject_move sym steps h7 _ 1 ![1,1,3,3,5,5,1,1,1,1] ![1,0,1,0,1,0,5,4,3,2]
      ![false,false,true,true,true,true,false,false,false,false] 0 true ![0,2,1] (by decide +kernel)
  have h13 : ¬ W ![0,1,0,1,0,1,2,0,1,2] :=
    reject_move sym steps h10 _ 0 ![0,2,2,4,4,7,7,7,0,0] ![0,1,0,1,0,2,1,0,2,1]
      ![false,true,true,false,false,true,true,true,false,false] 2 true ![0,2,1] (by decide +kernel)
  have h14 : ¬ W ![0,1,0,1,0,1,2,1,0,2] :=
    reject_move sym steps h13 _ 2 ![6,6,6,6,6,6,6,9,9,9] ![6,5,4,3,2,1,0,2,1,0]
      ![false,false,false,false,false,false,false,true,true,true] 0 false ![0,1,2] (by decide +kernel)
  have h15 : ¬ W ![0,1,0,1,0,2,0,2,1,2] :=
    reject_move sym steps h9 _ 1 ![1,1,3,3,8,8,8,8,8,1] ![1,0,1,0,4,3,2,1,0,2]
      ![false,false,false,false,true,true,true,true,true,false] 3 true ![1,0,2] (by decide +kernel)
  have h16 : ¬ W ![0,1,0,1,2,0,1,0,1,2] :=
    reject_move sym steps h11 _ 2 ![4,4,4,4,4,9,9,9,9,9] ![4,3,2,1,0,4,3,2,1,0]
      ![false,false,false,false,false,true,true,true,true,true] 0 false ![0,1,2] (by decide +kernel)
  have hw' : ![0,1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9] = w := by
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    all_goals rfl
  have h := classify10 (w 2) (by rw [← hw1]; exact hp 1) (w 3) (hp 2) (w 4) (hp 3) (w 5) (hp 4) (w 6) (hp 5) (w 7) (hp 6) (w 8) (hp 7) (w 9) (hp 8)
    (by rw [← hw0]; exact hp 9)
  dsimp only at h
  rw [hw'] at h
  obtain ⟨k,r,hr⟩ := h ⟨2,hw2⟩
  have hh := norm k r
  rcases hr with t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 | t9 | t10 | t11 | t12 | t13 | t14 | t15 | t16
  · exact h0 ((funext t0) ▸ hh)
  · exact h1 ((funext t1) ▸ hh)
  · exact h2 ((funext t2) ▸ hh)
  · exact h3 ((funext t3) ▸ hh)
  · exact h4 ((funext t4) ▸ hh)
  · exact h5 ((funext t5) ▸ hh)
  · exact h6 ((funext t6) ▸ hh)
  · exact h7 ((funext t7) ▸ hh)
  · exact h8 ((funext t8) ▸ hh)
  · exact h9 ((funext t9) ▸ hh)
  · exact h10 ((funext t10) ▸ hh)
  · exact h11 ((funext t11) ▸ hh)
  · exact h12 ((funext t12) ▸ hh)
  · exact h13 ((funext t13) ▸ hh)
  · exact h14 ((funext t14) ▸ hh)
  · exact h15 ((funext t15) ▸ hh)
  · exact h16 ((funext t16) ▸ hh)

lemma switch_labels {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (hbad : ¬ ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g)
    (z : Fin 3) :
    ∃ L : V → Set (V → Bool), (∀ d, L (src d) = L (tgt d) ↔ c d ≠ z) ∧
      ∀ p : Set (V → Bool) → Bool, ∀ j : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
        ∀ d, f d % 2 = 0 ↔ (if p (L (src d)) then -(z + c d) else c d) = j := by
  let L (x : V) := {b : V → Bool | (∀ d, c d ≠ z → b (src d) = b (tgt d)) ∧ b x = true}
  have iffL (d : E) : L (src d) = L (tgt d) ↔ c d ≠ z := by
    constructor
    · intro he hz
      obtain ⟨b,hb,hm⟩ := color_cut hc hbad d
      rw [hz] at hm
      have hmem : b ∈ L (src d) ↔ b ∈ L (tgt d) := by rw [he]
      exact hb (Bool.eq_iff_iff.mpr ⟨fun h => (hmem.mp ⟨hm,h⟩).2,
        fun h => (hmem.mpr ⟨hm,h⟩).2⟩)
    · intro hn
      ext b
      exact ⟨fun h => ⟨h.1,(h.1 d hn).symm.trans h.2⟩,
        fun h => ⟨h.1,(h.1 d hn).trans h.2⟩⟩
  exact ⟨L,iffL,fun p =>
    switch_colors hc z (fun x => p (L x)) fun d hd => congrArg p ((iffL d).mpr hd)⟩

omit [Fintype V] in
lemma perm_colors {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (p : Fin 3 → Fin 3) (hp : ∀ i j, p i = p j → i = j) :
    ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ p (c d) = i := by
  intro i
  have h : Function.Injective p := fun _ _ => hp _ _
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective h i
  obtain ⟨f,hf,hg⟩ := hc j
  exact ⟨f,hf,fun d => (hg d).trans h.eq_iff.symm⟩

lemma word_normal_form {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {A : Type} (W : (Fin n → Fin 3) → Prop) (hex : ∃ w, W w)
    (sym : ∀ w, W w → ∀ (k : Fin n) (r : Bool) (p : Fin 3 → Fin 3),
      (∀ i j, p i = p j → i = j) →
      W (fun i => p (w (if r then k-i else k+i))))
    (steps : ∀ w, W w → ∀ z : Fin 3, ∃ l : Fin n → A,
      (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
      ∀ p : A → Bool, W (fun i => if p (l i) then -(z + w i) else w i))
    (proper : ∀ w, W w → ∀ i, w i ≠ w (i+1)) :
    ∃ w, W w ∧ w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 2 ∧
      ∀ k : Fin n, ∀ r : Bool, let y (i : Fin n) := w (if r then k-i else k+i)
        W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2) := by
  have norm (w) (hw : W w) (k : Fin n) (r : Bool) :
      let y (i : Fin n) := w (if r then k-i else k+i)
      W (fun i => if y i = y 0 then 0 else if y i = y 1 then 1 else 2) := by
    let y (i : Fin n) := w (if r then k-i else k+i)
    have hy : W y := sym w hw k r id (fun _ _ h => h)
    have hne : y 0 ≠ y 1 := by simpa only [zero_add] using proper y hy 0
    have inj : ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin 3,
        (if i = a then (0 : Fin 3) else if i = b then 1 else 2) =
          (if j = a then 0 else if j = b then 1 else 2) → i = j := by decide
    exact sym w hw k r (fun i => if i = y 0 then 0 else if i = y 1 then 1 else 2)
      (inj _ _ hne)
  obtain ⟨u,hu⟩ := hex
  have h01 : u 0 ≠ u 1 := by simpa only [zero_add] using proper u hu 0
  have e : (1 : Fin n) + 1 = 2 := by
    apply Fin.ext
    change (1 % n + 1 % n) % n = 2 % n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
  have tri : ∃ t, W t ∧ t 0 ≠ t 2 := by
    by_cases h02 : u 0 = u 2
    · obtain ⟨l,hl,hs⟩ := steps u hu (u 1)
      have h0 : l 0 = l 1 := by simpa only [zero_add] using (hl 0).mpr h01
      have h1 : l 1 ≠ l 2 := by rw [← e]; exact mt (hl 1).mp (by simp)
      have h2 : l 2 ≠ l 1 := Ne.symm h1
      have move : ∀ a b : Fin 3, a ≠ b → -(b+a) ≠ a := by decide
      refine ⟨_,hs (fun x => decide (x = l 1)),?_⟩
      simp only [h0,h2,decide_true,if_true,decide_eq_true_eq]
      rw [← h02]
      exact move _ _ h01
    · exact ⟨u,hu,h02⟩
  obtain ⟨t,ht,h02⟩ := tri
  let w (i : Fin n) : Fin 3 := if t i = t 0 then 0 else if t i = t 1 then 1 else 2
  have hw : W w := by simpa only [Bool.false_eq_true,if_false,zero_add] using norm t ht 0 false
  have ht1 : t 1 ≠ t 0 := Ne.symm (by simpa only [zero_add] using proper t ht 0)
  have ht2 : t 2 ≠ t 1 := Ne.symm (by simpa only [e] using proper t ht 1)
  exact ⟨w,hw,by simp [w],by simp [w,ht1],by simp [w,ht2,Ne.symm h02],norm w hw⟩

lemma graph_words {n : ℕ} [NeZero n] (x : Fin n → V) (a : Fin n → E)
    (ha : ∀ i, (src (a i) = x i ∧ tgt (a i) = x (i+1)) ∨
      (tgt (a i) = x i ∧ src (a i) = x (i+1))) (hd : ∀ i, a i ≠ a (i+1))
    (deg : ∀ x : V, (univ.filter fun e => src e = x).card +
      (univ.filter fun e => tgt e = x).card = 3)
    (hex : ∃ c : E → Fin 3, ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (hbad : ¬ ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g) :
    ∃ W : (Fin n → Fin 3) → Prop, (∃ w, W w) ∧
      (∀ w, W w → ∀ (k : Fin n) (r : Bool) (p : Fin 3 → Fin 3),
        (∀ i j, p i = p j → i = j) →
        W (fun i => p (w (if r then k-i else k+i)))) ∧
      (∀ w, W w → ∀ z : Fin 3, ∃ l : Fin n → Set (V → Bool),
        (∀ i, l i = l (i+1) ↔ w i ≠ z) ∧
        ∀ p : Set (V → Bool) → Bool, W (fun i => if p (l i) then -(z + w i) else w i)) ∧
      (∀ w, W w → ∀ i, ∃ j, j ≠ i ∧ w j = w i) ∧
      (∀ w, W w → ∀ i, w i ≠ w (i+1)) := by
  let ok (c : E → Fin 3) := ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
    ∀ d, f d % 2 = 0 ↔ c d = i
  let W (w : Fin n → Fin 3) := ∃ c, ok c ∧ ∃ y : Fin n → V, ∃ e : Fin n → E,
    (∀ i, (src (e i) = y i ∧ tgt (e i) = y (i+1)) ∨
      (tgt (e i) = y i ∧ src (e i) = y (i+1))) ∧ (∀ i, e i ≠ e (i+1)) ∧
      w = fun i => c (e i)
  obtain ⟨c0,hc0⟩ := hex
  refine ⟨W,⟨_,c0,hc0,x,a,ha,hd,rfl⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨c,hc,y,e,he,hne,rfl⟩ k r p hp
    cases r
    · refine ⟨_,perm_colors hc p hp,fun i => y (k+i),fun i => e (k+i),?_,?_,rfl⟩
      · intro i
        simpa only [add_assoc] using he (k+i)
      · intro i
        simpa only [add_assoc] using hne (k+i)
    · refine ⟨_,perm_colors hc p hp,fun i => y (k-i+1),fun i => e (k-i),?_,?_,rfl⟩
      · intro i
        have hki : k - (i+1) + 1 = k-i := by rw [← sub_sub,sub_add_cancel]
        dsimp only
        rw [hki]
        rcases he (k-i) with h | h
        · exact .inr ⟨h.2,h.1⟩
        · exact .inl ⟨h.2,h.1⟩
      · intro i
        have hki := hne (k - (i+1))
        rw [← sub_sub,sub_add_cancel] at hki
        simpa only [← sub_sub] using Ne.symm hki
  · rintro _ ⟨c,hc,y,e,he,hne,rfl⟩ z
    obtain ⟨L,hl,hs⟩ := switch_labels hc hbad z
    refine ⟨fun i => L (y i),fun i => ?_,fun p => ?_⟩
    · have hi := hl (e i)
      rcases he i with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hi
      · exact hi
      · exact eq_comm.trans hi
    · refine ⟨_,hs p,y,e,he,hne,?_⟩
      funext i
      dsimp only
      by_cases hzi : c (e i) = z
      · have fixe : ∀ z : Fin 3, -(z+z) = z := by decide
        rw [hzi,fixe]
        simp
      have hi := (hl (e i)).mpr hzi
      rcases he i with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [h1]
      · rw [hi,h1]
  · rintro _ ⟨c,hc,y,e,he,hne,rfl⟩
    exact no_single_color hc hbad y e he
  · rintro _ ⟨c,hc,y,e,he,hne,rfl⟩ i
    apply proper_colors hc deg (x := y (i+1)) _ _ (hne i)
    · exact (he i).elim (fun h => .inr h.2) (fun h => .inl h.2)
    · exact (he (i+1)).elim (fun h => .inl h.1) (fun h => .inr h.1)

-- The finite certificates exclude all closed walks without immediate reversal
-- of lengths five through ten. The graph may contain further, longer cycles.
lemma short_circuit {n : ℕ} [NeZero n] (hl : 5 ≤ n) (hu : n ≤ 10)
    (x : Fin n → V) (a : Fin n → E)
    (ha : ∀ i, (src (a i) = x i ∧ tgt (a i) = x (i+1)) ∨
      (tgt (a i) = x i ∧ src (a i) = x (i+1))) (hd : ∀ i, a i ≠ a (i+1))
    (deg : ∀ x : V, (univ.filter fun e => src e = x).card +
      (univ.filter fun e => tgt e = x).card = 3)
    (hex : ∃ c : E → Fin 3, ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i) :
    ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g := by
  by_contra hbad
  obtain ⟨W,hw,sym,steps,pairs,hp⟩ := graph_words x a ha hd deg hex hbad
  obtain ⟨w,hw',h0,h1,h2,hN⟩ := word_normal_form (by omega) W hw sym steps hp
  have proper := hp w hw'
  have hc : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact orbits5 W sym steps pairs w hw' h0 h1 h2 proper hN
  · exact orbits6 W sym steps pairs w hw' h0 h1 h2 proper hN
  · exact orbits7 W sym steps pairs w hw' h0 h1 h2 proper hN
  · exact orbits8 W sym steps pairs w hw' h0 h1 h2 proper hN
  · exact orbits9 W sym steps pairs w hw' h0 h1 h2 proper hN
  · exact orbits10 W sym steps pairs w hw' h0 h1 h2 proper hN

lemma blocked_cut {f : E → ℤ} (hf : IsConservative src tgt f)
    (hn : ∀ d, f d % 4 ≠ 0)
    (hbad : ¬ ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g)
    (e : E) :
    ∃ S : Finset V, tgt e ∈ S ∧ src e ∉ S ∧ ∀ d, d ≠ e →
      (src d ∈ S → tgt d ∉ S → f d % 4 = f e % 4) ∧
      (tgt d ∈ S → src d ∉ S → f d % 4 = (-f e) % 4) := by
  by_contra h
  have cross : ∀ S : Finset V, tgt e ∈ S → src e ∉ S →
      ∃ d, d ≠ e ∧ ((src d ∈ S ∧ tgt d ∉ S ∧ f d % 4 ≠ (f e * 1) % 4) ∨
        (tgt d ∈ S ∧ src d ∉ S ∧ f d % 4 ≠ (f e * (-1)) % 4)) := by
    intro S ht hs
    by_contra hno
    apply h
    refine ⟨S,ht,hs,fun d hd => ⟨?_,?_⟩⟩
    · intro hi hj
      by_contra hne
      exact hno ⟨d,hd,.inl ⟨hi,hj,by simpa using hne⟩⟩
    · intro hi hj
      by_contra hne
      exact hno ⟨d,hd,.inr ⟨hi,hj,by simpa using hne⟩⟩
  obtain ⟨a,ha,ae,ad⟩ := circuit_of_crossing (src := src) (tgt := tgt)
    e (fun d s => f d % 4 ≠ (f e * s) % 4) cross
  apply hbad
  refine single_residue hf ha e ae fun d hd => ?_
  rcases ad d hd with h0 | hgood
  · simpa [h0] using hn d
  exact hgood.2

-- A directed graph in which every arc is the sole entrance of a cut
-- cannot have minimum indegree two after contracting the free edges.
omit [Fintype E] [DecidableEq V] in
lemma no_sparse_entrances (s t : E → V) (D : E → Prop) (I : Finset V)
    (cl : ∀ U : Finset V, (U.Nonempty ∧ U ⊆ I ∧
      (∀ d, ¬ D d → (s d ∈ U ↔ t d ∈ U))) →
      ∃ a b : E, a ≠ b ∧ D a ∧ D b ∧ t a ∈ U ∧ t b ∈ U)
    (start : I.Nonempty ∧ (∀ d, ¬ D d → (s d ∈ I ↔ t d ∈ I)) ∧
      ∃ e : E, ∀ d, D d → t d ∈ I → s d ∉ I → d = e)
    (cuts : ∀ e : E, D e → ∃ T : Finset V, t e ∈ T ∧ s e ∉ T ∧
      (∀ d, ¬ D d → (s d ∈ T ↔ t d ∈ T)) ∧
      ∀ d, D d → t d ∈ T → s d ∉ T → d = e) : False := by
  let closed (S : Finset V) := ∀ d, ¬ D d → (s d ∈ S ↔ t d ∈ S)
  let good (S : Finset V) := S.Nonempty ∧ S ⊆ I ∧ closed S ∧
    ∃ e : E, ∀ d, D d → t d ∈ S → s d ∉ S → d = e
  have gi : good I := ⟨start.1,Subset.rfl,start.2⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image (univ.filter good) card
    ⟨_,mem_filter.mpr ⟨mem_univ _,gi⟩⟩
  obtain ⟨hne,sub,hc,e,he⟩ := (mem_filter.mp hs).2
  have forbid (U : Finset V) (hlt : U ⊂ S) (hu : good U) : False :=
    (not_le.mpr (card_lt_card hlt)) (hmin U (mem_filter.mpr ⟨mem_univ _,hu⟩))
  let inside (a : E) := D a ∧ t a ∈ S ∧ s a ∈ S
  have exists_arc : ∃ a, inside a := by
    obtain ⟨a,b,hab,da,db,ta,tb⟩ := cl S ⟨hne,sub,hc⟩
    by_cases sa : s a ∈ S
    · exact ⟨a,da,ta,sa⟩
    by_cases sb : s b ∈ S
    · exact ⟨b,db,tb,sb⟩
    exact (hab ((he a da ta sa).trans (he b db tb sb).symm)).elim
  have cut (a : E) : ∃ T : Finset V, inside a →
      t a ∈ T ∧ s a ∉ T ∧ closed T ∧ (∀ d, D d → t d ∈ T → s d ∉ T → d = a) := by
    by_cases ha : inside a
    · obtain ⟨T,hT⟩ := cuts a ha.1
      exact ⟨T,fun _ => hT⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose T hT using cut
  have anchor (a : E) (ha : inside a) : t e ∈ S ∩ T a := by
    by_contra hn
    obtain ⟨ta,sa,hcl,only⟩ := hT a ha
    apply forbid (S ∩ T a) ⟨inter_subset_left,fun h => sa (mem_inter.mp (h ha.2.2)).2⟩
    refine ⟨⟨_,mem_inter.mpr ⟨ha.2.1,ta⟩⟩,Subset.trans inter_subset_left sub,?_,a,?_⟩
    · intro d hd
      simp only [mem_inter,hc d hd,hcl d hd]
    · intro d hd td sd
      obtain ⟨td1,td2⟩ := mem_inter.mp td
      by_cases sd' : s d ∈ S
      · exact only d hd td2 (fun h => sd (mem_inter.mpr ⟨sd',h⟩))
      · exact (hn ((he d hd td1 sd') ▸ td)).elim
  let R := S.filter fun x => ∃ a, inside a ∧ x ∉ T a
  obtain ⟨a,ha⟩ := exists_arc
  have rs : R ⊆ S := filter_subset _ _
  have rlt : R ⊂ S := by
    refine ⟨rs,fun h => ?_⟩
    obtain ⟨b,hb,hn⟩ := (mem_filter.mp (h (mem_inter.mp (anchor a ha)).1)).2
    exact hn (mem_inter.mp (anchor b hb)).2
  apply forbid R rlt
  refine ⟨⟨s a,mem_filter.mpr ⟨ha.2.2,a,ha,(hT a ha).2.1⟩⟩,rs.trans sub,?_,e,?_⟩
  · intro d hd
    simp only [R,mem_filter,hc d hd]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨b,hb,hn⟩
      exact ⟨b,hb,fun h => hn (((hT b hb).2.2.1 d hd).mpr h)⟩
    · rintro ⟨b,hb,hn⟩
      exact ⟨b,hb,fun h => hn (((hT b hb).2.2.1 d hd).mp h)⟩
  · intro d hd td sd
    apply he d hd (rs td)
    intro h
    have hi : inside d := ⟨hd,rs td,h⟩
    exact sd (mem_filter.mpr ⟨h,d,hi,(hT d hi).2.1⟩)

-- Extension of prescribed residues. A free edge may take any residue.
-- Only cuts without free edges impose conditions.
lemma extend_mod (I : Finset E) (p : E → ℤ) (k : ℤ)
    (hcut : ∀ S : Finset V, (∀ d, d ∉ I → (src d ∈ S ↔ tgt d ∈ S)) →
      k ∣ ∑ d, ((if tgt d ∈ S then (1 : ℤ) else 0) - (if src d ∈ S then 1 else 0)) * p d) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧ ∀ d ∈ I, k ∣ p d - f d := by
  let good (B : Finset E) := B ⊆ I ∧ ∃ f : E → ℤ, IsConservative src tgt f ∧
    ∀ d ∈ B, k ∣ p d - f d
  have empty : good ∅ := ⟨empty_subset _,fun _ => 0,by intro v; simp,by simp⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image (univ.filter good) card
    ⟨_,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨hsub,f,hf,hp⟩ := (mem_filter.mp hB).2
  refine ⟨f,hf,fun e he => ?_⟩
  by_contra hne
  have heb : e ∉ B := fun h => hne (hp e h)
  have cross : ∀ S : Finset V, tgt e ∈ S → src e ∉ S →
      ∃ d, d ≠ e ∧ ((src d ∈ S ∧ tgt d ∉ S ∧ d ∉ B) ∨
        (tgt d ∈ S ∧ src d ∉ S ∧ d ∉ B)) := by
    intro S ht hs
    by_contra h
    have rest (d : E) (hd : d ≠ e) (hw : ¬ (src d ∈ S ↔ tgt d ∈ S)) : d ∈ B := by
      by_contra hn
      by_cases i : src d ∈ S
      · exact h ⟨d,hd,.inl ⟨i,fun j => hw (iff_of_true i j),hn⟩⟩
      · have j : tgt d ∈ S := by by_contra j; exact hw (iff_of_false i j)
        exact h ⟨d,hd,.inr ⟨j,i,hn⟩⟩
    have hdvd := hcut S (fun d hd => by
      by_contra hw
      have hde : d ≠ e := by rintro rfl; contradiction
      exact hd (hsub (rest d hde hw)))
    let delta (d : E) := ((if tgt d ∈ S then (1 : ℤ) else 0) -
      (if src d ∈ S then 1 else 0)) * (p d - f d)
    have hall : k ∣ ∑ d, delta d := by
      simp only [delta,mul_sub,sum_sub_distrib,cut_zero hf S,sub_zero]
      exact hdvd
    have ho : k ∣ ∑ d ∈ univ.erase e, delta d := by
      apply dvd_sum
      intro d hd
      by_cases i : src d ∈ S <;> by_cases j : tgt d ∈ S
      · simp [delta,i,j]
      · exact dvd_mul_of_dvd_right (hp d (rest d (mem_erase.mp hd).1 (by simp [i,j]))) _
      · exact dvd_mul_of_dvd_right (hp d (rest d (mem_erase.mp hd).1 (by simp [i,j]))) _
      · simp [delta,i,j]
    rw [← sum_erase_add _ _ (mem_univ e)] at hall
    have de := (dvd_add_right ho).mp hall
    exact hne (by simpa [delta,ht,hs] using de)
  obtain ⟨c,hc,ce,hstay⟩ := circuit_of_crossing (src := src) (tgt := tgt)
    e (fun d _ => d ∉ B) cross
  have better : good (insert e B) := by
    refine ⟨insert_subset he hsub,_,shift hf hc (f e - p e),fun d hd => ?_⟩
    rcases mem_insert.mp hd with rfl | hd
    · rw [ce, mul_one]
      have hh : ∀ x y : ℤ, y - (x - (x - y)) = 0 := by intros; ring
      rw [hh]
      exact dvd_zero _
    · have hde : d ≠ e := fun heq => heb (heq ▸ hd)
      have hz := (hstay d hde).resolve_right fun hh => hh.2 hd
      simpa [hz] using hp d hd
  have hh := hmax _ (mem_filter.mpr ⟨mem_univ _,better⟩)
  rw [card_insert_of_notMem heb] at hh
  omega

lemma residue_orientation {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (deg : ∀ x : V, (univ.filter fun e => src e = x).card +
      (univ.filter fun e => tgt e = x).card = 3)
    (b : V → Bool) (hb : ∀ d, c d ≠ 0 → b (src d) ≠ b (tgt d)) :
    ∃ g : E → ℤ, IsConservative src tgt g ∧
      ∀ d, g d % 4 = if c d = 0 then 2 else if b (src d) then 3 else 1 := by
  let w (i : Fin 3) : ℤ := if i = 0 then -2 else 1
  let s (x : V) : ℤ := if b x then -1 else 1
  let f (d : E) := s (src d) * w (c d)
  have local_balance (x : V) :
      (4 : ℤ) ∣ ∑ d, ((if tgt d = x then (1 : ℤ) else 0) -
        (if src d = x then 1 else 0)) * f d := by
    let A := univ.filter fun e => src e = x
    let B := univ.filter fun e => tgt e = x
    let I := A.disjSum B
    let col := Sum.elim c c
    have hall : I.image col = univ := all_colors hc deg x
    have hinj : Set.InjOn col (↑I : Set (E ⊕ E)) := by
      apply card_image_iff.mp
      rw [hall]
      simp [I,A,B,deg x]
    have hz : (∑ d ∈ A, w (c d)) + (∑ d ∈ B, w (c d)) = 0 := by
      have h : ∑ d ∈ I, w (col d) = 0 := by
        rw [← sum_image hinj, hall]
        unfold w
        decide
      simpa only [I,col,sum_disjSum,Sum.elim_inl,Sum.elim_inr] using h
    have hout : ∑ d ∈ A, f d = s x * ∑ d ∈ A, w (c d) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      simp [f,(mem_filter.mp hd).2]
    have hin : (4 : ℤ) ∣ (∑ d ∈ B, f d) + s x * ∑ d ∈ B, w (c d) := by
      rw [mul_sum,← sum_add_distrib]
      refine dvd_sum fun d hd => ?_
      have ht := (mem_filter.mp hd).2
      by_cases hc0 : c d = 0
      · dsimp only [f,s,w]
        rw [if_pos hc0]
        split_ifs <;> norm_num
      have he := hb d hc0
      rw [ht] at he
      cases h1 : b (src d) <;> cases h2 : b x <;> simp [f,w,s,h1,h2,hc0] at he ⊢
    simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← sum_filter]
    change (4 : ℤ) ∣ (∑ d ∈ B, f d) - ∑ d ∈ A, f d
    rw [hout,show (∑ d ∈ A, w (c d)) = -(∑ d ∈ B, w (c d)) from eq_neg_of_add_eq_zero_left hz,
      mul_neg,sub_neg_eq_add]
    exact hin
  have cuts (S : Finset V) (_ : ∀ d, d ∉ (univ : Finset E) → (src d ∈ S ↔ tgt d ∈ S)) :
      (4 : ℤ) ∣ ∑ d, ((if tgt d ∈ S then (1 : ℤ) else 0) -
        (if src d ∈ S then 1 else 0)) * f d := by
    have h := dvd_sum (s := S) fun v _ => local_balance v
    rw [sum_comm] at h
    simpa only [← sum_mul, sum_sub_distrib, sum_ite_eq] using h
  obtain ⟨g,hg,hmod⟩ := extend_mod (src := src) (tgt := tgt) univ f 4 cuts
  refine ⟨g,hg,fun d => ?_⟩
  have hh := hmod d (mem_univ _)
  dsimp only [f,s,w] at hh
  split_ifs at hh ⊢ <;> omega

lemma orientation_cuts {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (deg : ∀ x : V, (univ.filter fun e => src e = x).card +
      (univ.filter fun e => tgt e = x).card = 3)
    (b : V → Bool) (hb : ∀ d, c d ≠ 0 → b (src d) ≠ b (tgt d))
    (hbad : ¬ ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g) :
    let s (d : E) := if b (src d) then tgt d else src d
    let t (d : E) := if b (src d) then src d else tgt d
    ∀ e, c e ≠ 0 → ∃ T : Finset V, t e ∈ T ∧ s e ∉ T ∧
      (∀ d, ¬ c d ≠ 0 → (s d ∈ T ↔ t d ∈ T)) ∧
      ∀ d, c d ≠ 0 → t d ∈ T → s d ∉ T → d = e := by
  obtain ⟨g,hg,hm⟩ := residue_orientation hc deg b hb
  have hn (d : E) : g d % 4 ≠ 0 := by rw [hm]; split_ifs <;> decide
  dsimp only
  intro e he
  obtain ⟨U,hu,hu',hd⟩ := blocked_cut hg hn hbad e
  have md (d : E) (h : ¬ c d ≠ 0) : src d ∈ U ↔ tgt d ∈ U := by
    have hde : d ≠ e := by rintro rfl; contradiction
    have h1 := hm d
    have h2 := hm e
    rw [if_neg he] at h2
    rw [if_pos (not_not.mp h)] at h1
    constructor
    · intro i
      by_contra j
      have h3 := (hd d hde).1 i j
      split at h2 <;> omega
    · intro i
      by_contra j
      have h3 := (hd d hde).2 i j
      split at h2 <;> omega
  have ge := hm e
  rw [if_neg he] at ge
  cases hbe : b (src e)
  · simp only [hbe,Bool.false_eq_true,if_false] at ge ⊢
    refine ⟨U,hu,hu',?_,?_⟩
    · intro d h
      split <;> simp [md d h]
    · intro d h i j
      by_contra hde
      have gd := hm d
      rw [if_neg h] at gd
      split at gd
      · rename_i hd'
        rw [if_pos hd'] at i j
        have hh := (hd d hde).1 i j
        omega
      · rename_i hd'
        rw [if_neg hd'] at i j
        have hh := (hd d hde).2 i j
        omega
  · simp only [hbe,if_true] at ge ⊢
    refine ⟨Uᶜ,mem_compl.mpr hu',by simpa using hu,?_,?_⟩
    · intro d h
      split <;> simp [md d h]
    · intro d h i j
      by_contra hde
      have gd := hm d
      rw [if_neg h] at gd
      simp only [mem_compl,not_not] at i j
      split at gd
      · rename_i hd'
        rw [if_pos hd'] at i j
        have hh := (hd d hde).2 j i
        omega
      · rename_i hd'
        rw [if_neg hd'] at i j
        have hh := (hd d hde).1 j i
        omega

-- The two colors other than zero alternate across b. At most one matching edge
-- entirely on the false side is permitted. This includes the bipartite case.
lemma near_case {c : E → Fin 3}
    (hc : ∀ i : Fin 3, ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ d, f d % 2 = 0 ↔ c d = i)
    (deg : ∀ x : V, (univ.filter fun e => src e = x).card +
      (univ.filter fun e => tgt e = x).card = 3)
    (hv : 2 < Fintype.card V)
    (b : V → Bool) (hb : ∀ d, c d ≠ 0 → b (src d) ≠ b (tgt d))
    (one : ∀ d e, b (src d) = false → b (tgt d) = false →
      b (src e) = false → b (tgt e) = false → d = e) :
    ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g := by
  by_contra hbad
  have hall (x : V) (i : Fin 3) : ∃ e, (src e = x ∨ tgt e = x) ∧ c e = i := by
    have hi := mem_univ i
    rw [← all_colors hc deg x] at hi
    obtain ⟨e,he,heq⟩ := mem_image.mp hi
    rcases e with d | d
    · exact ⟨d,.inl (mem_filter.mp (inl_mem_disjSum.mp he)).2,heq⟩
    · exact ⟨d,.inr (mem_filter.mp (inr_mem_disjSum.mp he)).2,heq⟩
  let s (d : E) := if b (src d) then tgt d else src d
  let t (d : E) := if b (src d) then src d else tgt d
  let D (d : E) := c d ≠ 0
  let closed (S : Finset V) := ∀ d, ¬ D d → (s d ∈ S ↔ t d ∈ S)
  let small (S : Finset V) := ∃ e : E, ∀ d, D d → t d ∈ S → s d ∉ S → d = e
  have cuts : ∀ e : E, D e → ∃ U : Finset V, t e ∈ U ∧ s e ∉ U ∧ closed U ∧
      ∀ d, D d → t d ∈ U → s d ∉ U → d = e :=
    orientation_cuts hc deg b hb hbad
  have dir (d : E) (hd : D d) : b (s d) = false ∧ b (t d) = true := by
    have h := hb d hd
    cases i : b (src d) <;> cases j : b (tgt d) <;> simp [i,j,s,t] at h ⊢
  have inc (x : V) (d : E) (h : src d = x ∨ tgt d = x) : s d = x ∨ t d = x := by
    unfold s t
    split
    · exact h.symm
    · exact h
  have start : ∃ I : Finset V, (I.Nonempty ∧ closed I ∧ small I) ∧
      ∀ d, b (src d) = false → b (tgt d) = false → src d ∉ I := by
    by_cases h : ∃ d, b (src d) = false ∧ b (tgt d) = false
    · obtain ⟨d,ds,dt⟩ := h
      obtain ⟨a,ha,ha1⟩ := hall (src d) 1
      have da : D a := by unfold D; rw [ha1]; decide
      have sa : s a = src d := (inc _ _ ha).resolve_right fun h' => by
        have hh := (dir a da).2
        rw [h',ds] at hh
        contradiction
      obtain ⟨I,ti,si,ci,hi⟩ := cuts a da
      rw [sa] at si
      refine ⟨I,⟨⟨_,ti⟩,ci,a,hi⟩,fun e es et => ?_⟩
      rw [one e d es et ds dt]
      exact si
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      obtain ⟨e,_⟩ := hall x 0
      exact ⟨univ,⟨⟨x,mem_univ _⟩,by simp [closed],e,by simp⟩,
        fun d ds dt => (h ⟨d,ds,dt⟩).elim⟩
  obtain ⟨I,hI,no⟩ := start
  apply no_sparse_entrances s t D I _ hI cuts
  rintro U ⟨⟨x,hx⟩,sub,hU⟩
  obtain ⟨d,hd,hd0⟩ := hall x 0
  have hmt : src d ∈ U ↔ tgt d ∈ U := by
    have h := hU d (by simpa [D] using hd0)
    unfold s t at h
    split at h
    · exact h.symm
    · exact h
  have hs : src d ∈ U := hd.elim (fun h => by rw [h]; exact hx)
    (fun h => hmt.mpr (by rw [h]; exact hx))
  obtain ⟨y,hy,by'⟩ : ∃ y ∈ U, b y = true := by
    cases i : b (src d) <;> cases j : b (tgt d)
    · exact (no d i j (sub hs)).elim
    · exact ⟨_,hmt.mp hs,j⟩
    · exact ⟨_,hs,i⟩
    · exact ⟨_,hs,i⟩
  have enter (a : E) (ha : src a = y ∨ tgt a = y) (da : D a) : t a ∈ U := by
    have he : t a = y := (inc _ _ ha).resolve_left fun h => by
      have hh := (dir a da).1
      rw [h,by'] at hh
      contradiction
    rw [he]
    exact hy
  obtain ⟨a,ha,ha1⟩ := hall y 1
  obtain ⟨m,hm,hm2⟩ := hall y 2
  have da : D a := by unfold D; rw [ha1]; decide
  have dm : D m := by unfold D; rw [hm2]; decide
  exact ⟨a,m,by rintro rfl; omega,da,dm,enter a ha da,enter m hm dm⟩

lemma extend_parity (I : Finset E) (p : E → ℤ)
    (hcut : ∀ S : Finset V, (∀ d, d ∉ I → (src d ∈ S ↔ tgt d ∈ S)) →
      (2 : ℤ) ∣ ∑ d, if (src d ∈ S ↔ tgt d ∈ S) then (0 : ℤ) else p d) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧ ∀ d ∈ I, f d % 2 = p d % 2 := by
  have cuts (S : Finset V) (hs : ∀ d, d ∉ I → (src d ∈ S ↔ tgt d ∈ S)) :
      (2 : ℤ) ∣ ∑ d, ((if tgt d ∈ S then (1 : ℤ) else 0) -
        (if src d ∈ S then 1 else 0)) * p d := by
    have diff (d : E) : (2 : ℤ) ∣
        ((if tgt d ∈ S then 1 else 0) - (if src d ∈ S then 1 else 0)) * p d -
        (if (src d ∈ S ↔ tgt d ∈ S) then 0 else p d) := by
      by_cases i : src d ∈ S <;> by_cases j : tgt d ∈ S <;>
        simp [i,j]
      omega
    have h := dvd_sum (s := univ) fun d _ => diff d
    rw [sum_sub_distrib] at h
    exact (dvd_sub_left (hcut S hs)).mp h
  obtain ⟨f,hf,hp⟩ := extend_mod I p 2 cuts
  refine ⟨f,hf,fun d hd => ?_⟩
  have h := hp d hd
  omega

omit [Fintype V] in
lemma count_cross (src tgt : E → V) (S : Finset V) (P : E → Prop) [DecidablePred P] :
    (∑ d, if (src d ∈ S ↔ tgt d ∈ S) then (0 : ℤ) else if P d then 1 else 0) =
      (((univ.filter fun d => ¬ (src d ∈ S ↔ tgt d ∈ S)).filter P).card : ℤ) := by
  rw [filter_filter]
  have he : ∀ d, (if (src d ∈ S ↔ tgt d ∈ S) then (0 : ℤ) else if P d then 1 else 0)
      = (if ¬ (src d ∈ S ↔ tgt d ∈ S) ∧ P d then (1 : ℤ) else 0) := by
    intro d
    split_ifs <;> simp_all
  simp only [he, sum_boole]

lemma lift_cover (e : E) (A : Finset E) (he : e ∉ A)
    (hA : ∀ S : Finset V, let B := univ.filter fun d => ¬ (src d ∈ S ↔ tgt d ∈ S)
      Even (B.filter fun d => d ∈ A).card ∧
      ((∀ d ∈ B, d ∉ A) → Even (B.filter fun d => d ≠ e).card)) :
    ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧
      (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧ IsConservative src tgt g := by
  have h1 (S : Finset V) (_ : ∀ d, d ∉ (univ : Finset E) → (src d ∈ S ↔ tgt d ∈ S)) :
      (2 : ℤ) ∣ ∑ d, if (src d ∈ S ↔ tgt d ∈ S) then (0 : ℤ)
        else if d ∈ A then 1 else 0 := by
    rw [count_cross src tgt S (fun d => d ∈ A)]
    obtain ⟨k,hk⟩ := (hA S).1
    rw [hk]
    omega
  have h2 (S : Finset V) (h : ∀ d, d ∉ Aᶜ → (src d ∈ S ↔ tgt d ∈ S)) :
      (2 : ℤ) ∣ ∑ d, if (src d ∈ S ↔ tgt d ∈ S) then (0 : ℤ)
        else if d ≠ e then 1 else 0 := by
    rw [count_cross src tgt S (fun d => d ≠ e)]
    obtain ⟨k,hk⟩ := (hA S).2 (fun d hd hdA =>
      (mem_filter.mp hd).2 (h d (by simpa using hdA)))
    rw [hk]
    omega
  obtain ⟨u',hu',pu'⟩ := extend_parity (src := src) (tgt := tgt)
    univ (fun d => if d ∈ A then 1 else 0) h1
  obtain ⟨u,hu,pu,hb⟩ := compress hu' 2 (by decide)
  obtain ⟨v,hv,pv⟩ := extend_parity (src := src) (tgt := tgt)
    Aᶜ (fun d => if d ≠ e then 1 else 0) h2
  have u0 (d : E) (hd : d ∉ A) : u d = 0 := by
    have h := pu' d (mem_univ _)
    rw [if_neg hd] at h
    have h' := hb d
    rw [abs_eq_max_neg] at h'
    have hz := pu d
    omega
  apply unique_zero (shift hu hv 2) e
  · have h := pv e (mem_compl.mpr he)
    simp at h
    rw [u0 e he]
    omega
  intro d hd
  by_cases ha : d ∈ A
  · have h := pu' d (mem_univ _)
    rw [if_pos ha] at h
    have hz := pu d
    omega
  · have h := pv d (mem_compl.mpr ha)
    rw [if_pos hd] at h
    rw [u0 d ha]
    omega

end FlowShift

open FlowShift

/-- Remaining cut-parity problem for graphs with a two-edge cut. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (univ.filter fun e => src e = v).card +
      (univ.filter fun e => tgt e = v).card = 3) →
    (∀ n : ℕ, [NeZero n] → 5 ≤ n → n ≤ 10 → ∀ (x : Fin n → V) (a : Fin n → E),
      (∀ i, (src (a i) = x i ∧ tgt (a i) = x (i+1)) ∨
        (tgt (a i) = x i ∧ src (a i) = x (i+1))) → ¬ (∀ i, a i ≠ a (i+1))) →
    ∀ c : E → Fin 3, (∀ x : V, ∀ i : Fin 3, ∃ e, (src e = x ∨ tgt e = x) ∧ c e = i) →
    (∀ e, ∃ b : V → Bool, b (src e) ≠ b (tgt e) ∧
      ∀ d, c d ≠ c e → b (src d) = b (tgt d)) →
    (∀ b : V → Bool, (∀ d, c d ≠ 0 → b (src d) ≠ b (tgt d)) →
      ∃ d e, d ≠ e ∧ b (src d) = false ∧ b (tgt d) = false ∧
        b (src e) = false ∧ b (tgt e) = false) →
    (∃ S : Finset V, (univ.filter fun d => ¬ (src d ∈ S ↔ tgt d ∈ S)).card = 2) →
    ∃ e : E, ∃ A : Finset E, e ∉ A ∧
      ∀ S : Finset V, let B := univ.filter fun d => ¬ (src d ∈ S ↔ tgt d ∈ S)
        Even (B.filter fun d => d ∈ A).card ∧
        ((∀ d ∈ B, d ∉ A) → Even (B.filter fun d => d ≠ e).card)

/-- Remaining cut-parity problem for graphs without a two-edge cut. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (univ.filter fun e => src e = v).card +
      (univ.filter fun e => tgt e = v).card = 3) →
    (∀ n : ℕ, [NeZero n] → 5 ≤ n → n ≤ 10 → ∀ (x : Fin n → V) (a : Fin n → E),
      (∀ i, (src (a i) = x i ∧ tgt (a i) = x (i+1)) ∨
        (tgt (a i) = x i ∧ src (a i) = x (i+1))) → ¬ (∀ i, a i ≠ a (i+1))) →
    ∀ c : E → Fin 3, (∀ x : V, ∀ i : Fin 3, ∃ e, (src e = x ∨ tgt e = x) ∧ c e = i) →
    (∀ e, ∃ b : V → Bool, b (src e) ≠ b (tgt e) ∧
      ∀ d, c d ≠ c e → b (src d) = b (tgt d)) →
    (∀ b : V → Bool, (∀ d, c d ≠ 0 → b (src d) ≠ b (tgt d)) →
      ∃ d e, d ≠ e ∧ b (src d) = false ∧ b (tgt d) = false ∧
        b (src e) = false ∧ b (tgt e) = false) →
    ¬ (∃ S : Finset V, (univ.filter fun d => ¬ (src d ∈ S ↔ tgt d ∈ S)).card = 2) →
    ∃ e : E, ∃ A : Finset E, e ∉ A ∧
      ∀ S : Finset V, let B := univ.filter fun d => ¬ (src d ∈ S ↔ tgt d ∈ S)
        Even (B.filter fun d => d ∈ A).card ∧
        ((∀ d ∈ B, d ∉ A) → Even (B.filter fun d => d ≠ e).card)

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V E _ _ _ src tgt hconn hv deg _ _ _ hflow
  obtain ⟨f,hn,hf⟩ := hflow
  obtain ⟨u,v,hu,hv',pair⟩ := parity_pair hf hn
  obtain ⟨c,hc⟩ := make_colors hu hv' pair
  by_contra hbad
  have long : (∀ n : ℕ, [NeZero n] → 5 ≤ n → n ≤ 10 → ∀ (x : Fin n → V) (a : Fin n → E),
      (∀ i, (src (a i) = x i ∧ tgt (a i) = x (i+1)) ∨
        (tgt (a i) = x i ∧ src (a i) = x (i+1))) → ¬ (∀ i, a i ≠ a (i+1))) := by
    intro n _ hl hu' x a ha hd
    exact hbad (short_circuit hl hu' x a ha hd deg ⟨c,hc⟩)
  have many : (∀ b : V → Bool, (∀ d, c d ≠ 0 → b (src d) ≠ b (tgt d)) →
      ∃ d e, d ≠ e ∧ b (src d) = false ∧ b (tgt d) = false ∧
        b (src e) = false ∧ b (tgt e) = false) := by
    intro b hb
    by_contra hn'
    apply hbad
    apply near_case hc deg hv b hb
    intro d e ds dt es et
    by_contra hde
    exact hn' ⟨d,e,hde,ds,dt,es,et⟩
  have hall (x : V) (i : Fin 3) : ∃ e, (src e = x ∨ tgt e = x) ∧ c e = i := by
    have hi := mem_univ i
    rw [← all_colors hc deg x] at hi
    obtain ⟨e,he,heq⟩ := mem_image.mp hi
    rcases e with d | d
    · exact ⟨d,.inl (mem_filter.mp (inl_mem_disjSum.mp he)).2,heq⟩
    · exact ⟨d,.inr (mem_filter.mp (inr_mem_disjSum.mp he)).2,heq⟩
  by_cases hcut : ∃ S : Finset V, (univ.filter fun d => ¬ (src d ∈ S ↔ tgt d ∈ S)).card = 2
  · obtain ⟨e,A,he,hA⟩ := h1 V E src tgt hconn hv deg long c hall (color_cut hc hbad) many hcut
    exact hbad (lift_cover e A he hA)
  · obtain ⟨e,A,he,hA⟩ := h2 V E src tgt hconn hv deg long c hall (color_cut hc hbad) many hcut
    exact hbad (lift_cover e A he hA)

end OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R1
