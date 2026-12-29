import OMAReductions.R_opg_5_local_tensions_R1

/-!
# Integral periods for local tensions

For a sign choice s and an integer cochain w, charge each traversal three
units plus its signed contribution to 5s - 2w. Nonnegative costs on simple
cycles suffice to correct w by a vertex gradient. The shortest costs may
be odd, but rounding the potential down after halving preserves the closed
integer intervals [1,4] and [-4,-1].

This separates feasibility after scaling from the existence of integral
periods. The latter test allows the signs to change and places no size
bound on individual representatives of the periods.
-/

namespace OMA.R_opg_5_local_tensions_R1_H2_R1

open OMA.S_opg_5_local_tensions
open scoped Sym2

section
variable {V E : Type} {src dst : E → V} (a : E → ℤ)

private def cost {u v : V} (p : Walk src dst u v) : ℤ :=
  3 * (p.edges.length : ℤ) + p.height a

private lemma cost_step (e : E) (b : Bool) {v : V}
    (p : Walk src dst (endVertex src dst e b) v) :
    cost a (Walk.step e b p) = 3 + (if b then -a e else a e) + cost a p := by
  simp [cost, Walk.edges, Walk.height]
  ring

private lemma cut_at {u v x : V} (p : Walk src dst u v)
    (hn : p.verticesBeforeEnd.Nodup) (hx : x ∈ p.verticesBeforeEnd) :
    ∃ (q : Walk src dst u x) (r : Walk src dst x v),
      q.verticesBeforeEnd.Nodup ∧ x ∉ q.verticesBeforeEnd ∧
      q.verticesBeforeEnd ⊆ p.verticesBeforeEnd ∧ r.verticesBeforeEnd.Nodup ∧
      cost a p = cost a q + cost a r := by
  induction p with
  | nil => simp [Walk.verticesBeforeEnd] at hx
  | step e b p ih =>
    rw [Walk.verticesBeforeEnd, List.nodup_cons] at hn
    rw [Walk.verticesBeforeEnd, List.mem_cons] at hx
    rcases hx with h | h
    · subst x
      exact ⟨.nil _, .step e b p, by simp [Walk.verticesBeforeEnd, cost, Walk.edges,
        Walk.height, hn.1, hn.2]⟩
    · obtain ⟨q, r, hq, hnot, hsub, hr, he⟩ := ih hn.2 h
      have hne : x ≠ startVertex src dst e b := fun heq => hn.1 (heq ▸ h)
      refine ⟨.step e b q, r, ?_, ?_, ?_, hr, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun hmem => hn.1 (hsub hmem), hq⟩
      · simp [Walk.verticesBeforeEnd, hne, hnot]
      · exact List.cons_subset_cons _ hsub
      · rw [cost_step, cost_step, he, ← add_assoc]

/-- Erase a closed prefix whenever the first vertex recurs in the shortened tail. -/
private lemma shorten (hc : ∀ (u : V) (p : Walk src dst u u),
    p.verticesBeforeEnd.Nodup → 0 ≤ cost a p)
    {u v : V} (p : Walk src dst u v) :
    ∃ q : Walk src dst u v, q.verticesBeforeEnd.Nodup ∧ cost a q ≤ cost a p := by
  induction p with
  | nil u => exact ⟨.nil u, List.nodup_nil, le_rfl⟩
  | step e b p ih =>
    obtain ⟨q, hq, hle⟩ := ih
    have hstep : cost a (Walk.step e b q) ≤ cost a (Walk.step e b p) := by
      rw [cost_step, cost_step]
      exact add_le_add_right hle _
    by_cases hx : startVertex src dst e b ∈ q.verticesBeforeEnd
    · obtain ⟨t, r, ht, hx', _, hr, he⟩ := cut_at a q hq hx
      have hcycle := hc _ (.step e b t) (List.nodup_cons.mpr ⟨hx', ht⟩)
      refine ⟨r, hr, le_trans ?_ hstep⟩
      rw [cost_step] at hcycle ⊢
      rw [he, ← add_assoc]
      omega
    · exact ⟨.step e b q, List.nodup_cons.mpr ⟨hx, hq⟩, hstep⟩

private lemma cost_bound {M : ℤ} (hM : ∀ e, |a e| ≤ M)
    {u v : V} (p : Walk src dst u v) :
    -(M * (p.verticesBeforeEnd.length : ℤ)) ≤ cost a p := by
  induction p with
  | nil => simp [Walk.verticesBeforeEnd, cost, Walk.edges, Walk.height]
  | step e b p ih =>
    have h := abs_le.mp (hM e)
    rw [cost_step, Walk.verticesBeforeEnd, List.length_cons, Nat.cast_succ, mul_add, mul_one]
    split <;> omega

private lemma potentials [Finite V] [Finite E]
    (hc : ∀ (u : V) (p : Walk src dst u u), p.verticesBeforeEnd.Nodup → 0 ≤ cost a p) :
    ∃ d : V → ℤ, ∀ e, -3 ≤ a e + d (dst e) - d (src e) ∧
      a e + d (dst e) - d (src e) ≤ 3 := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨B, hB⟩ := (Set.finite_range (fun e => |a e|)).bddAbove
  let M := max B 0
  have hM : ∀ e, |a e| ≤ M := fun e => le_trans (hB (Set.mem_range_self e)) (le_max_left _ _)
  let P (u : V) (z : ℤ) := ∃ (v : V) (p : Walk src dst u v), cost a p = z
  have least (u : V) : ∃ z, P u z ∧ ∀ y, P u y → z ≤ y := by
    apply Int.exists_least_of_bdd
    · refine ⟨-(M * ↑(Fintype.card V)), ?_⟩
      rintro _ ⟨v, p, rfl⟩
      obtain ⟨q, hq, hl⟩ := shorten a hc p
      apply le_trans _ ((cost_bound a hM q).trans hl)
      exact neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hq.length_le_card)
        (le_max_right _ _))
    · exact ⟨_, u, .nil u, rfl⟩
  choose d hd hmin using least
  have step (e : E) (b : Bool) :
      d (startVertex src dst e b) ≤
      3 + (if b then -a e else a e) + d (endVertex src dst e b) := by
    obtain ⟨v, p, hp⟩ := hd (endVertex src dst e b)
    exact hmin _ _ ⟨v, .step e b p, by rw [cost_step, hp]⟩
  refine ⟨d, fun e => ?_⟩
  have hf := step e false
  have hr := step e true
  simp only [startVertex, endVertex, Bool.false_eq_true, ↓reduceIte] at hf hr
  omega

end

section
variable {V E S : Type} [TopologicalSpace S] {src dst : E → V}

private lemma height_corrected (w : E → ℤ) (d : V → ℤ) {u v : V}
    (p : Walk src dst u v) :
    p.height (fun e => w e + d (src e) - d (dst e)) = p.height w + d u - d v := by
  induction p with
  | nil => simp [Walk.height]
  | step e b p ih =>
    rw [Walk.height, Walk.height, ih]
    cases b <;> simp [startVertex, endVertex] <;> ring

private lemma nonnegative_cost (a : E → ℤ) (ha : ∀ e, |a e| ≤ 3)
    {u v : V} (p : Walk src dst u v) : 0 ≤ cost a p := by
  induction p with
  | nil => simp [cost, Walk.edges, Walk.height]
  | step e b p ih =>
    have h := abs_le.mp (ha e)
    rw [cost_step]
    split <;> omega

/-- Exact criterion. The only inequalities involving the cochain are on
closed walks with no repeated vertex before the final return. -/
theorem period_criterion [Finite V] [Finite E] (G : Embedding V E S) :
    HasFiveLocalTension G ↔
      ∃ s w : E → ℤ, (∀ e, |s e| = 1) ∧
        (∀ u (p : Walk G.src G.dst u u), IsContractible G p → p.height w = 0) ∧
        ∀ u (p : Walk G.src G.dst u u), p.verticesBeforeEnd.Nodup →
          0 ≤ 3 * (p.edges.length : ℤ) + p.height (fun e => 5 * s e - 2 * w e) := by
  constructor
  · rintro ⟨w, hw, hz⟩
    let s (e : E) : ℤ := if w e < 0 then -1 else 1
    refine ⟨s, w, fun e => ?_, hz, fun _ p _ => ?_⟩
    · unfold s
      split <;> norm_num
    · apply nonnegative_cost (fun e => 5 * s e - 2 * w e) _ p
      intro e
      have he := hw e
      rw [abs_lt] at he
      have hn := abs_pos.mp he.1
      dsimp only [s]
      rw [abs_le]
      split <;> omega
  · rintro ⟨s, w, hs, hz, hc⟩
    obtain ⟨d, hd⟩ := potentials (src := G.src) (dst := G.dst)
      (fun e => 5 * s e - 2 * w e) hc
    let f (v : V) := d v / 2
    refine ⟨fun e => w e + f (G.src e) - f (G.dst e), fun e => ?_, fun u p hp => ?_⟩
    · have h := hd e
      have he := hs e
      dsimp only [f]
      rw [abs_pos, abs_lt]
      rcases le_total 0 (s e) with hpos | hneg
      · rw [abs_of_nonneg hpos] at he
        omega
      · rw [abs_of_nonpos hneg] at he
        omega
    · rw [height_corrected w f, hz u p hp]
      ring

end

/-- Rational feasibility, with a common denominator chosen per embedding. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (S V E : Type)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace Plane S]
    [Finite V] [Finite E] (G : Embedding V E S),
    (∃ x : S, ∃ g : Abelianization (FundamentalGroup S x), g ≠ 1 ∧ IsOfFinOrder g) →
    Function.Injective (fun e => s(G.src e, G.dst e)) →
    HasEdgeWidthAtLeast G c →
    ¬ (∃ f : V → Fin 5, ∀ e, f (G.src e) ≠ f (G.dst e)) →
    ∃ (k : ℤ) (a : E → ℤ), 0 < k ∧ (∀ e, k ≤ |a e| ∧ |a e| ≤ 4 * k) ∧
      ∀ u (p : Walk G.src G.dst u u), IsContractible G p → p.height a = 0

/-- Upgrade rational feasibility to integral periods in a union of regions
indexed by signs. No agreement with the initial signs is required. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (S V E : Type)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace Plane S]
    [Finite V] [Finite E] (G : Embedding V E S),
    (∃ x : S, ∃ g : Abelianization (FundamentalGroup S x), g ≠ 1 ∧ IsOfFinOrder g) →
    Function.Injective (fun e => s(G.src e, G.dst e)) →
    HasEdgeWidthAtLeast G c →
    ¬ (∃ f : V → Fin 5, ∀ e, f (G.src e) ≠ f (G.dst e)) →
    (∃ (k : ℤ) (a : E → ℤ), 0 < k ∧ (∀ e, k ≤ |a e| ∧ |a e| ≤ 4 * k) ∧
      ∀ u (p : Walk G.src G.dst u u), IsContractible G p → p.height a = 0) →
    ∃ s w : E → ℤ, (∀ e, |s e| = 1) ∧
      (∀ u (p : Walk G.src G.dst u u), IsContractible G p → p.height w = 0) ∧
      ∀ u (p : Walk G.src G.dst u u), p.verticesBeforeEnd.Nodup →
        0 ≤ 3 * (p.edges.length : ℤ) + p.height (fun e => 5 * s e - 2 * w e)

theorem main : H1 → H2 → OMA.R_opg_5_local_tensions_R1.H2 := by
  rintro ⟨c, hc⟩ ⟨d, hd⟩
  refine ⟨max c d, ?_⟩
  intro S V E _ _ _ _ _ _ _ _ G ht hs hw hn
  have narrow (k : ℕ) (hk : k ≤ max c d) : HasEdgeWidthAtLeast G k :=
    fun u p hp hl he hv => hw u p hp (hl.trans_le hk) he hv
  have hr := hc S V E G ht hs (narrow c (le_max_left _ _)) hn
  have hi := hd S V E G ht hs (narrow d (le_max_right _ _)) hn hr
  obtain ⟨w, bound, zero⟩ := (period_criterion G).mpr hi
  intro m _ base test htest
  exact ⟨w, bound, fun i => zero (base i) (test i) (htest i)⟩

end OMA.R_opg_5_local_tensions_R1_H2_R1
