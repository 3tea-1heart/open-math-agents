import OMAReductions.R_mo_32785_R1

/-! Single-scale thinning on separated sets suffices for the sequential conclusion. -/

-- Credit: @qixingyiguan

namespace OMA.R_mo_32785_R1_H1_R1

open Filter Set Topology OMA.S_mo_32785
open scoped MeasureTheory

/-- A single positive precision, only on a separated set. No limit function is requested. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    IsGrothendieck E →
    (∃ S : Set (StrongDual ℝ E), S.Countable ∧
      Function.Injective (fun (x : E) (f : S) => f.1 x)) →
    (∀ (ε : ℝ), 0 < ε → ∀ d : Set E, d ⊆ Metric.closedBall 0 1 →
      d.Pairwise (fun x y => ε ≤ dist x y) → ∀ a : Set E, a ⊆ d →
      ∃ S : Set (StrongDual ℝ E), S.Countable ∧
        ∃ b : Set (S → ℝ), MeasurableSet[borel (S → ℝ)] b ∧
          a = d ∩ (fun (x : E) (f : S) => f.1 x) ⁻¹' b) →
    ∀ δ : ℝ, 0 < δ → ∀ d : Set E, d ⊆ Metric.closedBall 0 1 →
      d.Pairwise (fun x y => δ ≤ dist x y) →
    ∀ u : ℕ → StrongDual ℝ E, (∀ n, ‖u n‖ ≤ 1) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ x ∈ d, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      dist (u (k m) x) (u (k n) x) ≤ δ

/-- Pointwise completion of an already Cauchy sequence, with no thinning and no coding. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → StrongDual ℝ E), (∀ n, ‖u n‖ ≤ 1) →
    (∀ x ∈ Metric.closedBall (0 : E) 1, CauchySeq (fun n => u n x)) →
    ∃ v : StrongDual ℝ E, ‖v‖ ≤ 1 ∧ ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (v x))

private theorem net {E : Type} [MetricSpace E] (B : Set E) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d ⊆ B, d.Pairwise (fun x y => δ ≤ dist x y) ∧
      ∀ x ∈ B, ∃ y ∈ d, dist x y ≤ δ := by
  let S := {s : Set E | s ⊆ B ∧ s.Pairwise (fun x y => δ ≤ dist x y)}
  have upper : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ t ∈ S, ∀ s ∈ c, s ⊆ t := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
      fun _ hs => subset_sUnion_of_mem hs⟩
    intro x hx y hy hne
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
    obtain ⟨t, ht, hyt⟩ := mem_sUnion.mp hy
    obtain ⟨w, hw, hsw, htw⟩ := hchain.directedOn s hs t ht
    exact (hc hw).2 (hsw hxs) (htw hyt) hne
  obtain ⟨d, hd, hmax⟩ := zorn_subset S upper
  refine ⟨d, hd.1, hd.2, fun x hx => ?_⟩
  by_contra! bad
  have hn : x ∉ d := fun h => (bad x h).not_ge (by simpa using hδ.le)
  have hi : insert x d ∈ S := by
    refine ⟨insert_subset hx hd.1, hd.2.insert_of_notMem hn ?_⟩
    intro y hy
    exact ⟨(bad y hy).le, by rw [dist_comm]; exact (bad y hy).le⟩
  exact hn (hmax hi (subset_insert x d) (mem_insert x d))

theorem main : H1 → H2 → OMA.R_mo_32785_R1.H1 := by
  intro thin finish E _ _ _ hg ht hc u hu
  obtain ⟨δ, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let B := Metric.closedBall (0 : E) 1
  let I := {k : ℕ → ℕ // StrictMono k}
  have thinBall (r : ℕ) (a : I) : ∃ b : I, ∀ x ∈ B, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      dist (u (a.val (b.val m)) x) (u (a.val (b.val n)) x) ≤ 3 * δ r := by
    obtain ⟨d, hd, sep, cover⟩ := net B (δ r) (pos r)
    obtain ⟨k, hk, near⟩ := thin E hg ht hc (δ r) (pos r) d hd sep
      (fun n => u (a.val n)) (fun n => hu _)
    refine ⟨⟨k, hk⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := cover x hx
    obtain ⟨N, hN⟩ := near y hy
    refine ⟨N, fun m hm n hn => ?_⟩
    have lip (i : ℕ) : dist (u i x) (u i y) ≤ δ r :=
      ((u i).dist_le_opNorm x y).trans
        ((mul_le_mul_of_nonneg_right (hu i) dist_nonneg).trans (by rwa [one_mul]))
    let p := a.val (k m)
    let q := a.val (k n)
    have hmid : dist (u p y) (u q y) ≤ δ r := hN m hm n hn
    refine (dist_triangle4 (u p x) (u p y) (u q y) (u q x)).trans ?_
    rw [dist_comm (u q y)]
    linarith only [lip p, lip q, hmid]
  choose b hb using thinBall
  let K : ℕ → I := Nat.rec (motive := fun _ => I) ⟨id, strictMono_id⟩
    (fun r a => ⟨a.val ∘ (b r a).val, a.property.comp (b r a).property⟩)
  -- Later rows refine earlier ones, and the column index can only grow.
  have refineRows (r s : ℕ) (h : r ≤ s) (i : ℕ) :
      ∃ j ≥ i, (K s).val i = (K r).val j := by
    induction s, h using Nat.le_induction generalizing i with
    | base => exact ⟨i, le_rfl, rfl⟩
    | succ s _ ih =>
      obtain ⟨j, hj, he⟩ := ih ((b s (K s)).val i)
      exact ⟨j, (b s (K s)).property.le_apply.trans hj, he⟩
  let k (i : ℕ) := (K i).val i
  have hk : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (K i).property ((Nat.lt_succ_self i).trans_le (b i (K i)).property.le_apply)
  have cau (x : E) (hx : x ∈ B) : CauchySeq (fun i => u (k i) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
    obtain ⟨N, hN⟩ := hb r (K r) x hx
    refine ⟨max (r + 1) N, fun m hm n hn => ?_⟩
    obtain ⟨i, hi, hmi⟩ := refineRows (r + 1) m (le_of_max_le_left hm) m
    obtain ⟨j, hj, hnj⟩ := refineRows (r + 1) n (le_of_max_le_left hn) n
    change dist (u ((K m).val m) x) (u ((K n).val n) x) < ε
    rw [hmi, hnj]
    exact lt_of_le_of_lt (hN i ((le_of_max_le_right hm).trans hi)
      j ((le_of_max_le_right hn).trans hj)) (by linarith only [hr])
  obtain ⟨v, hv, hvx⟩ := finish E (fun n => u (k n)) (fun n => hu _) cau
  exact ⟨k, v, hk, hv, hvx⟩

end OMA.R_mo_32785_R1_H1_R1
