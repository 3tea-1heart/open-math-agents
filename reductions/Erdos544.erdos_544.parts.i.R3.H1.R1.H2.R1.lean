import OMAReductions.R_Erdos544_erdos_544_parts_i_R3_H1_R1

-- Reduction Erdos544.erdos_544.parts.i.R3.H1.R1.H2.R1 of step Erdos544.erdos_544.parts.i.R3.H1.R1.H2
-- Credit: @winsid96

/-!
# Matching and integer tests for the shared-neighborhood construction

An admissible family can always be replaced by disjoint pairs M and
a family L of larger witnesses avoiding all the matched vertices.
When a pair is selected, discard its supersets, then delete its endpoints
from every remaining witness. Losing one vertex costs a factor of two
but deleting the pair removes a dependency factor of at most one half.
Repeat, since a new pair may have appeared.

For L use integer weights q at resolutions m. The first inequality
keeps q/m at most 1 − 1/b. The second is the local lemma inequality
after clearing denominators, with one extra unit on the numerator of
the witness itself. Rounding down proves necessity. Precision four is
automatic since every remaining witness has size at least three.

For fixed k the numbers of vertices and indices are bounded. Thus one
host occurs at unbounded resolutions even when the graphs vary. A
compactness argument on that host recovers the real weights. These
steps prove both directions without a loss in the Ramsey order bound.
-/

namespace OMA.R_Erdos544_erdos_544_parts_i_R3_H1_R1_H2_R1

open Finset Filter SimpleGraph

/-- The geometric base case. A critical trace lacking a private hit
must contain a matched pair or at least three unmatched vertices.
There is no bound on how the sets of size at least three overlap. -/
def H1 : Prop :=
  ∀ d : ℕ, 300 < d → ∀ᶠ k : ℕ in atTop,
  let host := fun (o r : ℕ) (C : SimpleGraph (Fin o))
      (N : Fin r → Finset (Fin o)) (M L : Finset (Finset (Fin o))) =>
    classicalRamsey 3 k + d ≤ o + 2*r + 1 ∧ C.CliqueFree 3 ∧
    (∀ i, Cᶜ.IsClique ↑(N i)) ∧
    (∀ W ∈ M, W.card = 2 ∧ ∀ V ∈ M, W ≠ V → Disjoint W V) ∧
    (∀ W ∈ L, 3 ≤ W.card ∧ ∀ V ∈ M, Disjoint W V) ∧
    ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      T.card < k ∧
      (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i) ∧
      ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
        (∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ ∀ j, x ∈ N j → i = j) ∨
        ∃ W ∈ M ∪ L, ∀ x ∈ W, x ∈ T ∧ ∃ i ∈ B, x ∈ N i
  ∃ o r C N M L, host o r C N M L

/-- The refinement problem. Fix b for the given d and k. If some host
passes all tests through s, find one passing through s+1. It need not
have the same graph, matching, witnesses or numerator vectors. -/
def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∀ᶠ k : ℕ in atTop,
  let host := fun (o r : ℕ) (C : SimpleGraph (Fin o))
      (N : Fin r → Finset (Fin o)) (M L : Finset (Finset (Fin o))) =>
    classicalRamsey 3 k + d ≤ o + 2*r + 1 ∧ C.CliqueFree 3 ∧
    (∀ i, Cᶜ.IsClique ↑(N i)) ∧
    (∀ W ∈ M, W.card = 2 ∧ ∀ V ∈ M, W ≠ V → Disjoint W V) ∧
    (∀ W ∈ L, 3 ≤ W.card ∧ ∀ V ∈ M, Disjoint W V) ∧
    ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      T.card < k ∧
      (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i) ∧
      ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
        (∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ ∀ j, x ∈ N j → i = j) ∨
        ∃ W ∈ M ∪ L, ∀ x ∈ W, x ∈ T ∧ ∃ i ∈ B, x ∈ N i
  let test := fun (o : ℕ) => fun (L : Finset (Finset (Fin o))) (b s : ℕ) =>
      ∀ m : ℕ, 0 < m → m ≤ s → ∃ q : Finset (Fin o) → ℕ,
        (∀ W, q W ≤ m) ∧ ∀ W ∈ L,
          let D := (L.erase W).filter (fun V => ¬ Disjoint W V)
          q W * b + m ≤ m * b ∧
          2 * (m * m^D.card) ≤ 2^W.card * (q W + 1) * ∏ V ∈ D, (m - q V)
  ∃ b : ℕ, 1 ≤ b ∧
    let can := fun s => ∃ o r C N M L, host o r C N M L ∧ test o L b s
    ∀ s : ℕ, 4 ≤ s → can s → can (s+1)

section

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {F : Finset ι} {A : ι → Finset α} {p : ι → ℝ}

theorem fewer_factors (ok : (∀ i ∈ F, 0 ≤ p i ∧ p i < 1 ∧
      2 ≤ (2 : ℝ)^(A i).card * p i *
        ∏ j ∈ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)), (1 - p j)))
    {i : ι} (hi : i ∈ F) (D : Finset ι)
    (hd : D ⊆ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j))) :
    2 ≤ (2 : ℝ)^(A i).card * p i * ∏ j ∈ D, (1 - p j) := by
  refine (ok i hi).2.2.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (ok i hi).1))
  apply prod_le_prod_of_subset_of_le_one hd
  · intro j hj
    have := (ok j (mem_of_mem_erase (mem_filter.mp hj).1)).2.1
    linarith
  · intro j hj _
    have := (ok j (mem_of_mem_erase (mem_filter.mp hj).1)).1
    linarith

theorem small_weight (ok : (∀ i ∈ F, 0 ≤ p i ∧ p i < 1 ∧
      2 ≤ (2 : ℝ)^(A i).card * p i *
        ∏ j ∈ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)), (1 - p j)))
    {i : ι} (hi : i ∈ F) (h : (A i).card ≤ 2) :
    (A i).card = 2 ∧ 1 ≤ 2 * p i := by
  have bound := fewer_factors ok hi ∅ (empty_subset _)
  rw [prod_empty, mul_one] at bound
  have h₀ := (ok i hi).2.1
  rcases (show (A i).card = 0 ∨ (A i).card = 1 ∨ (A i).card = 2 by omega) with e|e|e
  · rw [e, pow_zero] at bound
    linarith
  · rw [e, pow_one] at bound
    linarith
  · rw [e] at bound
    exact ⟨e, by linarith⟩

/-- Distinct constraints of size two cannot overlap. -/
theorem small_disjoint (ok : (∀ i ∈ F, 0 ≤ p i ∧ p i < 1 ∧
      2 ≤ (2 : ℝ)^(A i).card * p i *
        ∏ j ∈ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)), (1 - p j)))
    {i j : ι} (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j)
    (ei : (A i).card = 2) (ej : (A j).card = 2) : Disjoint (A i) (A j) := by
  by_contra h
  have bound := fewer_factors ok hi {j}
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, hj⟩, h⟩))
  rw [prod_singleton, ei] at bound
  have hh := (small_weight ok hj ej.le).2
  nlinarith [(ok i hi).2.1, mul_nonneg (ok i hi).1 (sub_nonneg.mpr hh)]

end

section

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {F : Finset ι} {A : ι → Finset α} {p : ι → ℝ}

/-- Remove a two-element witness. Discard supersets, and delete its
vertices from every other witness. Each survivor loses at most one
vertex, compensated by dropping a factor of at most one half. -/
theorem peel (ok : (∀ i ∈ F, 0 ≤ p i ∧ p i < 1 ∧
      2 ≤ (2 : ℝ)^(A i).card * p i *
        ∏ j ∈ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)), (1 - p j)))
    {t : ι} (ht : t ∈ F) (et : (A t).card = 2) :
    let G := F.filter fun i => ¬ A t ⊆ A i
    let B := fun i => A i \ A t
    (∀ i ∈ G, 0 ≤ p i ∧ p i < 1 ∧
      2 ≤ (2 : ℝ)^(B i).card * p i *
        ∏ j ∈ (G.erase i).filter (fun j => ¬ Disjoint (B i) (B j)), (1 - p j)) := by
  intro G B i hi
  obtain ⟨hi', miss⟩ := mem_filter.mp hi
  have hit : i ≠ t := by rintro rfl; exact miss Subset.rfl
  refine ⟨(ok i hi').1, (ok i hi').2.1, ?_⟩
  let D := (G.erase i).filter (fun j => ¬ Disjoint (B i) (B j))
  have sub : D ⊆ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)) := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    obtain ⟨hne, hg⟩ := mem_erase.mp h₁
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, (mem_filter.mp hg).1⟩, ?_⟩
    exact fun h => h₂ (h.mono sdiff_subset sdiff_subset)
  by_cases dis : Disjoint (A i) (A t)
  · have eq : B i = A i := sdiff_eq_self_of_disjoint dis
    have base := fewer_factors ok hi' D sub
    rw [← eq] at base
    exact base
  have ht' : t ∉ D := by
    intro h
    have h' := mem_of_mem_erase (mem_filter.mp h).1
    exact (mem_filter.mp h').2 Subset.rfl
  have hsub : insert t D ⊆ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)) :=
    insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hit.symm, ht⟩, dis⟩) sub
  have bound := fewer_factors ok hi' _ hsub
  rw [prod_insert ht'] at bound
  have inter : A i ∩ A t ⊂ A t :=
    ⟨inter_subset_right, fun h => miss (h.trans inter_subset_left)⟩
  have card : (A i).card ≤ (B i).card + 1 := by
    have := card_lt_card inter
    have := card_sdiff_add_card_inter (A i) (A t)
    dsimp only [B]
    omega
  have fac : (2 : ℝ)^(A i).card * (1-p t) ≤ 2^(B i).card := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) card
    rw [pow_succ] at h
    have hh := (small_weight ok ht et.le).2
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2^(A i).card) (sub_nonneg.mpr hh)]
  have hn : 0 ≤ ∏ j ∈ D, (1-p j) := by
    apply prod_nonneg
    intro j hj
    exact sub_nonneg.mpr (ok j (mem_of_mem_erase (mem_filter.mp (sub hj)).1)).2.1.le
  refine bound.trans ?_
  change _ ≤ (2:ℝ)^(B i).card * p i * ∏ j ∈ D, (1-p j)
  calc
    _ = (2:ℝ)^(A i).card * (1-p t) * p i * ∏ j ∈ D, (1-p j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right fac (ok i hi').1) hn

end

section

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {F : Finset ι} {A : ι → Finset α} {p : ι → ℝ}

/-- Coalesce equal witnesses after deletion. Pick one representative
per image and drop the extra dependency factors. -/
theorem coalesce [Inhabited ι] (ok : (∀ i ∈ F, 0 ≤ p i ∧ p i < 1 ∧
      2 ≤ (2 : ℝ)^(A i).card * p i *
        ∏ j ∈ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)), (1 - p j))) :
    ∃ q : Finset α → ℝ, (∀ W ∈ F.image A, 0 ≤ q W ∧ q W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * q W *
        ∏ V ∈ ((F.image A).erase W).filter (fun V => ¬ Disjoint W V), (1 - q V)) := by
  classical
  let K := F.image A
  have pick (W : Finset α) : ∃ i, W ∈ K → i ∈ F ∧ A i = W := by
    by_cases h : W ∈ K
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact ⟨i, fun _ => ⟨hi, rfl⟩⟩
    · exact ⟨default, fun e => (h e).elim⟩
  choose f hf using pick
  refine ⟨fun W => p (f W), ?_⟩
  intro W hW
  obtain ⟨hi, eq⟩ := hf W hW
  refine ⟨(ok _ hi).1, (ok _ hi).2.1, ?_⟩
  let D := (K.erase W).filter (fun V => ¬ Disjoint W V)
  have mem (V : Finset α) (h : V ∈ D) : V ∈ K := mem_of_mem_erase (mem_filter.mp h).1
  have inj : Set.InjOn f (D : Set (Finset α)) := by
    intro V hv U hu he
    exact (hf V (mem V hv)).2.symm.trans ((congrArg A he).trans (hf U (mem U hu)).2)
  have sub : D.image f ⊆ (F.erase (f W)).filter (fun j => ¬ Disjoint (A (f W)) (A j)) := by
    intro j hj
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hj
    obtain ⟨hv', ev⟩ := hf V (mem V hv)
    obtain ⟨hne, hd⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hv'⟩, ?_⟩
    · intro e
      exact (mem_erase.mp hne).1 (ev.symm.trans ((congrArg A e).trans eq))
    · rwa [eq, ev]
  have bound := fewer_factors ok hi _ sub
  rw [prod_image inj, eq] at bound
  exact bound

/-- Iterate pair removal until the remaining family has minimum size
three. The two inclusions track the supports and the traces covered. -/
theorem separate [Inhabited ι] (ok : (∀ i ∈ F, 0 ≤ p i ∧ p i < 1 ∧
      2 ≤ (2 : ℝ)^(A i).card * p i *
        ∏ j ∈ (F.erase i).filter (fun j => ¬ Disjoint (A i) (A j)), (1 - p j))) :
    ∃ (M L : Finset (Finset α)) (q : Finset α → ℝ),
      (∀ W ∈ M, W.card = 2 ∧ ∀ V ∈ M, W ≠ V → Disjoint W V) ∧
      (∀ W ∈ L, 3 ≤ W.card ∧ ∀ V ∈ M, Disjoint W V) ∧
      (∀ W ∈ L, 0 ≤ q W ∧ q W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * q W *
        ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - q V)) ∧
      (∀ W ∈ M ∪ L, ∃ i ∈ F, W ⊆ A i) ∧ (∀ i ∈ F, ∃ W ∈ M ∪ L, W ⊆ A i) := by
  classical
  induction F using Finset.strongInductionOn generalizing A with
  | _ F ih =>
    by_cases small : ∃ t ∈ F, (A t).card ≤ 2
    · obtain ⟨t, ht, et⟩ := small
      have es := (small_weight ok ht et).1
      let G := F.filter fun i => ¬ A t ⊆ A i
      let B := fun i => A i \ A t
      have sub : G ⊂ F := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        exact (mem_filter.mp (h ht)).2 Subset.rfl
      obtain ⟨M, L, q, hm, hl, cert, src, dst⟩ :=
        ih G sub (A := B) (peel ok ht es)
      have away (W : Finset α) (hw : W ∈ M ∪ L) : Disjoint W (A t) := by
        obtain ⟨i, _, hi⟩ := src W hw
        exact sdiff_disjoint.mono_left hi
      refine ⟨insert (A t) M, L, q, ?_, ?_, cert, ?_, ?_⟩
      · intro W hw
        rcases mem_insert.mp hw with rfl | hin
        · refine ⟨es, ?_⟩
          intro V hv hne
          have hv' := (mem_insert.mp hv).resolve_left (Ne.symm hne)
          exact (away V (mem_union_left _ hv')).symm
        · refine ⟨(hm W hin).1, ?_⟩
          intro V hv hne
          rcases mem_insert.mp hv with rfl | hv'
          · exact away W (mem_union_left _ hin)
          · exact (hm W hin).2 V hv' hne
      · intro W hw
        refine ⟨(hl W hw).1, ?_⟩
        intro V hv
        rcases mem_insert.mp hv with rfl | hv'
        · exact away W (mem_union_right _ hw)
        · exact (hl W hw).2 V hv'
      · intro W hw
        rw [insert_union] at hw
        rcases mem_insert.mp hw with rfl | h
        · exact ⟨t, ht, Subset.rfl⟩
        obtain ⟨i, hi, hw'⟩ := src W h
        exact ⟨i, (mem_filter.mp hi).1, hw'.trans sdiff_subset⟩
      · intro i hi
        rw [insert_union]
        by_cases h : A t ⊆ A i
        · exact ⟨A t, mem_insert_self .., h⟩
        obtain ⟨W, hw, hs⟩ := dst i (mem_filter.mpr ⟨hi, h⟩)
        exact ⟨W, mem_insert_of_mem hw, hs.trans sdiff_subset⟩
    · obtain ⟨q, hq⟩ := coalesce ok
      refine ⟨∅, F.image A, q, by simp, ?_, hq, ?_, ?_⟩
      · intro W hw
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
        exact ⟨by by_contra! h; exact small ⟨i, hi, by omega⟩, by simp⟩
      · intro W hw
        rw [empty_union] at hw
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
        exact ⟨i, hi, Subset.rfl⟩
      · intro i hi
        exact ⟨A i, mem_union_right _ (mem_image_of_mem A hi), Subset.rfl⟩

end

section

/-- A matching disjoint from the remaining witnesses can be restored
with weight one half on each pair. -/
theorem restore_pairs {α : Type} [DecidableEq α] {M L : Finset (Finset α)}
    (hm : (∀ W ∈ M, W.card = 2 ∧ ∀ V ∈ M, W ≠ V → Disjoint W V))
    (hl : (∀ W ∈ L, 3 ≤ W.card ∧ ∀ V ∈ M, Disjoint W V))
    {q : Finset α → ℝ} (ok : (∀ W ∈ L, 0 ≤ q W ∧ q W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * q W *
        ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - q V))) :
    ∃ p : Finset α → ℝ, (∀ W ∈ M ∪ L, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * p W *
        ∏ V ∈ ((M ∪ L).erase W).filter (fun V => ¬ Disjoint W V), (1 - p V)) := by
  classical
  let p := fun W => if W ∈ M then (1/2 : ℝ) else q W
  have outside (W : Finset α) (h : W ∈ L) : W ∉ M := by
    intro hw
    have := (hm W hw).1
    have := (hl W h).1
    omega
  refine ⟨p, ?_⟩
  intro W hW
  rcases mem_union.mp hW with h | h
  · have no : ((M ∪ L).erase W).filter (fun V => ¬ Disjoint W V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro V hv
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hv
      obtain ⟨hne, hv'⟩ := mem_erase.mp h₁
      apply h₂
      rcases mem_union.mp hv' with v | v
      · exact (hm W h).2 V v hne.symm
      · exact ((hl V v).2 W h).symm
    rw [no, prod_empty, (hm W h).1, show p W = 1/2 by simp [p, h]]
    norm_num
  · have same : ((M ∪ L).erase W).filter (fun V => ¬ Disjoint W V) =
        (L.erase W).filter (fun V => ¬ Disjoint W V) := by
      ext V
      simp only [mem_filter, mem_erase, mem_union]
      exact ⟨fun ⟨⟨hne, hv⟩, hd⟩ =>
        ⟨⟨hne, hv.resolve_left (fun vm => hd ((hl W h).2 V vm))⟩, hd⟩,
        fun ⟨⟨hne, hv⟩, hd⟩ => ⟨⟨hne, Or.inr hv⟩, hd⟩⟩
    rw [same, show p W = q W by simp [p, outside W h]]
    refine ⟨(ok W h).1, (ok W h).2.1, ?_⟩
    have eq : ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V) =
        ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - q V) := by
      refine prod_congr rfl ?_
      intro V hv
      simp [p, outside V (mem_of_mem_erase (mem_filter.mp hv).1)]
    rw [eq]
    exact (ok W h).2.2

end

section

variable {α : Type}

theorem scale_test (W : Finset α) (D : Finset (Finset α)) {m : ℕ} (hm : 0 < m)
    (q : Finset α → ℕ) (hq : ∀ V, q V ≤ m) :
    (2 * (m * m^D.card) ≤ 2^W.card * (q W + 1) * ∏ V ∈ D, (m - q V)) ↔
      2 ≤ (2 : ℝ)^W.card * ((q W : ℝ)/m + 1/m) * ∏ V ∈ D, (1 - (q V : ℝ)/m) := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have eq : ∏ V ∈ D, (1 - (q V : ℝ)/m) =
      (↑(∏ V ∈ D, (m - q V)) : ℝ) / (m : ℝ)^D.card := by
    rw [Nat.cast_prod, ← prod_const, ← prod_div_distrib]
    refine prod_congr rfl ?_
    intro V _
    rw [Nat.cast_sub (hq V), sub_div, div_self mp.ne']
  rw [eq, ← add_div, ← mul_div_assoc ((2 : ℝ)^W.card), div_mul_div_comm, le_div_iff₀ (by positivity)]
  norm_cast

end

section

variable {α : Type} [DecidableEq α] {L : Finset (Finset α)}

/-- Rounding down helps every dependency factor. Only the weight of
the witness itself needs one unit of rounding slack. -/
theorem round_weights {p : Finset α → ℝ} (ok : (∀ W ∈ L, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * p W *
        ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V))) :
    (∃ b : Finset α → ℕ, ∀ m : ℕ, 0 < m → ∃ q : Finset α → ℕ,
      (∀ W, q W ≤ m) ∧ ∀ W ∈ L,
        let D := (L.erase W).filter (fun V => ¬ Disjoint W V)
        q W * b W + m ≤ m * b W ∧
        2 * (m * m^D.card) ≤ 2^W.card * (q W + 1) * ∏ V ∈ D, (m - q V)) := by
  classical
  let f := fun W => if W ∈ L then p W else 0
  have range (W : Finset α) : 0 ≤ f W ∧ f W < 1 := by
    by_cases h : W ∈ L
    · simpa [f, h] using And.intro (ok W h).1 (ok W h).2.1
    · simp [f, h]
  have caps (W : Finset α) : ∃ b : ℕ, f W * b + 1 ≤ (b : ℝ) := by
    obtain ⟨b, hb⟩ := exists_nat_ge (1 / (1 - f W))
    rw [div_le_iff₀ (sub_pos.mpr (range W).2)] at hb
    exact ⟨b, by linarith⟩
  choose b hb using caps
  refine ⟨b, ?_⟩
  intro m hm
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  let q := fun W => ⌊f W * (m : ℝ)⌋₊
  have lo (W : Finset α) : (q W : ℝ) ≤ f W * m :=
    Nat.floor_le (mul_nonneg (range W).1 mp.le)
  have bd (W : Finset α) : q W ≤ m := by
    have : (q W : ℝ) ≤ m := (lo W).trans (by nlinarith [(range W).2])
    exact_mod_cast this
  refine ⟨q, bd, ?_⟩
  intro W hw D
  constructor
  · have e : (q W : ℝ) * b W + m ≤ m * (b W : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right (hb W) mp.le,
        mul_le_mul_of_nonneg_right (lo W) (Nat.cast_nonneg (α := ℝ) (b W))]
    exact_mod_cast e
  · apply (scale_test W D hm q bd).mpr
    have hi : p W ≤ (q W : ℝ) / m + 1 / m := by
      rw [← add_div, le_div_iff₀ mp]
      have hh : f W * m < (q W : ℝ) + 1 := Nat.lt_floor_add_one _
      simpa [f, hw] using hh.le
    have inL (V : Finset α) (hv : V ∈ D) : V ∈ L :=
      mem_of_mem_erase (mem_filter.mp hv).1
    refine (ok W hw).2.2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hi (by positivity)) ?_ ?_
      (mul_nonneg (by positivity) ((ok W hw).1.trans hi)))
    · apply Finset.prod_le_prod
      · intro V hv
        exact sub_nonneg.mpr (ok V (inL V hv)).2.1.le
      · intro V hv
        exact sub_le_sub_left ((div_le_iff₀ mp).mpr (by simpa [f, inL V hv] using lo V)) _
    · apply prod_nonneg
      intro V hv
      exact sub_nonneg.mpr (ok V (inL V hv)).2.1.le

open Topology

/-- Conversely, one common slack bound and integer solutions at every
resolution give genuine weights. The integer vectors need not agree at
successive resolutions. -/
theorem limit_weights [Fintype α] (h : (∃ b : Finset α → ℕ, ∀ m : ℕ, 0 < m → ∃ q : Finset α → ℕ,
      (∀ W, q W ≤ m) ∧ ∀ W ∈ L,
        let D := (L.erase W).filter (fun V => ¬ Disjoint W V)
        q W * b W + m ≤ m * b W ∧
        2 * (m * m^D.card) ≤ 2^W.card * (q W + 1) * ∏ V ∈ D, (m - q V))) :
    ∃ q : Finset α → ℝ, (∀ W ∈ L, 0 ≤ q W ∧ q W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * q W *
        ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - q V)) := by
  classical
  obtain ⟨b, hb⟩ := h
  choose q hq using fun n : ℕ => hb (n+1) (by omega)
  let x := fun (n : ℕ) (W : Finset α) => (q n W : ℝ) / ((n+1 : ℕ) : ℝ)
  have box (n : ℕ) : x n ∈ Set.Icc (0 : Finset α → ℝ) 1 := by
    constructor
    · intro W
      change 0 ≤ (q n W : ℝ) / ((n+1 : ℕ) : ℝ)
      positivity
    · intro W
      change (q n W : ℝ) / ((n+1 : ℕ) : ℝ) ≤ 1
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (hq n).1 W
  obtain ⟨p, hp, φ, hφ, lim⟩ := isCompact_Icc.tendsto_subseq box
  have ev (W : Finset α) : Tendsto (fun n => x (φ n) W) atTop (𝓝 (p W)) :=
    tendsto_pi_nhds.mp lim W
  refine ⟨p, ?_⟩
  intro W hw
  have bound : p W * b W + 1 ≤ (b W : ℝ) := by
    apply le_of_tendsto (((ev W).mul_const (b W : ℝ)).add_const 1)
    filter_upwards with n
    let m := φ n + 1
    have mp : 0 < (m : ℝ) := by dsimp [m]; positivity
    have c : (q (φ n) W : ℝ) * b W + m ≤ m * (b W : ℝ) := by
      exact_mod_cast ((hq (φ n)).2 W hw).1
    change (q (φ n) W : ℝ) / m * b W + 1 ≤ (b W : ℝ)
    rw [div_mul_eq_mul_div, div_add_one mp.ne', div_le_iff₀ mp, mul_comm (b W : ℝ)]
    exact c
  refine ⟨hp.1 W, ?_, ?_⟩
  · by_contra! h
    nlinarith [Nat.cast_nonneg (α := ℝ) (b W)]
  · let D := (L.erase W).filter (fun V => ¬ Disjoint W V)
    have e : Tendsto (fun n => (1:ℝ) / ((φ n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have prod : Tendsto (fun n => ∏ V ∈ D, (1 - x (φ n) V)) atTop
        (𝓝 (∏ V ∈ D, (1 - p V))) :=
      tendsto_finsetProd D (fun V _ => tendsto_const_nhds.sub (ev V))
    have whole := (((ev W).add e).const_mul ((2:ℝ)^W.card)).mul prod
    rw [add_zero] at whole
    apply ge_of_tendsto whole
    filter_upwards with n
    exact (scale_test W D (Nat.succ_pos (φ n)) (q (φ n)) (hq (φ n)).1).mp
      (((hq (φ n)).2 W hw).2)

end

section

variable {α : Type} [DecidableEq α] {L : Finset (Finset α)}

/-- Precision four comes for free once pairs are separated. -/
theorem start_four (hl : ∀ W ∈ L, 3 ≤ W.card) {b : ℕ} (hb : 1 ≤ b) :
    let test := fun (L : Finset (Finset α)) (b s : ℕ) =>
      ∀ m : ℕ, 0 < m → m ≤ s → ∃ q : Finset α → ℕ,
        (∀ W, q W ≤ m) ∧ ∀ W ∈ L,
          let D := (L.erase W).filter (fun V => ¬ Disjoint W V)
          q W * b + m ≤ m * b ∧
          2 * (m * m^D.card) ≤ 2^W.card * (q W + 1) * ∏ V ∈ D, (m - q V)
    test L b 4 := by
  intro test m hm h4
  refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
  intro W hw D
  constructor
  · simpa using Nat.mul_le_mul_left m hb
  · have le : 2*m ≤ 2^W.card :=
      (show 2*m ≤ 2^3 by omega).trans (Nat.pow_le_pow_right (by decide) (hl W hw))
    simpa only [zero_add, mul_one, Nat.sub_zero, prod_const, ← mul_assoc] using
      Nat.mul_le_mul_right (m^D.card) le

/-- One cap works for every resolution and all witnesses in a given
finite family. -/
theorem all_tests {q : Finset α → ℝ} (ok : (∀ W ∈ L, 0 ≤ q W ∧ q W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * q W *
        ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - q V))) :
    let test := fun (L : Finset (Finset α)) (b s : ℕ) =>
      ∀ m : ℕ, 0 < m → m ≤ s → ∃ q : Finset α → ℕ,
        (∀ W, q W ≤ m) ∧ ∀ W ∈ L,
          let D := (L.erase W).filter (fun V => ¬ Disjoint W V)
          q W * b + m ≤ m * b ∧
          2 * (m * m^D.card) ≤ 2^W.card * (q W + 1) * ∏ V ∈ D, (m - q V)
    ∃ b : ℕ, 1 ≤ b ∧ ∀ s, test L b s := by
  intro test
  obtain ⟨c, hc⟩ := round_weights ok
  let b := L.sup c + 1
  refine ⟨b, by dsimp only [b]; omega, ?_⟩
  intro s m hm _
  obtain ⟨f, hf, hw⟩ := hc m hm
  refine ⟨f, hf, ?_⟩
  intro W hW
  have le : c W ≤ b := (le_sup hW).trans (Nat.le_succ _)
  have hh := (hw W hW).1
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le le
  refine ⟨?_, (hw W hW).2⟩
  rw [ha, mul_add, mul_add]
  have := Nat.mul_le_mul_right a (hf W)
  omega

end

section

theorem stabilize {K k b : ℕ}
    (P : (o r : ℕ) → SimpleGraph (Fin o) → (Fin r → Finset (Fin o)) →
      Finset (Finset (Fin o)) → Finset (Finset (Fin o)) → Prop)
    (bounds : ∀ o r C N M L, P o r C N M L → o < K ∧ r ≤ k) :
    let test := fun (o : ℕ) => fun (L : Finset (Finset (Fin o))) (b s : ℕ) =>
      ∀ m : ℕ, 0 < m → m ≤ s → ∃ q : Finset (Fin o) → ℕ,
        (∀ W, q W ≤ m) ∧ ∀ W ∈ L,
          let D := (L.erase W).filter (fun V => ¬ Disjoint W V)
          q W * b + m ≤ m * b ∧
          2 * (m * m^D.card) ≤ 2^W.card * (q W + 1) * ∏ V ∈ D, (m - q V)
    (∀ s : ℕ, 4 ≤ s → ∃ o r C N M L, P o r C N M L ∧ test o L b s) →
      ∃ o r C N M L, P o r C N M L ∧ ∃ q : Finset (Fin o) → ℝ,
        (∀ W ∈ L, 0 ≤ q W ∧ q W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * q W *
        ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - q V)) := by
  classical
  intro test all
  have infinitely : ∃ᶠ s : ℕ in atTop, ∃ o ∈ range K, ∃ r ∈ range (k+1),
      ∃ C N M L, P o r C N M L ∧ test o L b s := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4] with s hs
    obtain ⟨o, r, C, N, M, L, hp, h⟩ := all s hs
    obtain ⟨a, c⟩ := bounds o r C N M L hp
    exact ⟨o, mem_range.mpr a, r, mem_range.mpr (by omega), C, N, M, L, hp, h⟩
  obtain ⟨o, _, h₁⟩ := (Finset.frequently_exists (range K)).mp infinitely
  obtain ⟨r, _, h₂⟩ := (Finset.frequently_exists (range (k+1))).mp h₁
  obtain ⟨C, h₃⟩ := Filter.frequently_exists.mp h₂
  obtain ⟨N, h₄⟩ := Filter.frequently_exists.mp h₃
  obtain ⟨M, h₅⟩ := Filter.frequently_exists.mp h₄
  obtain ⟨L, h₆⟩ := Filter.frequently_exists.mp h₅
  obtain ⟨_, hp, _⟩ := h₆.exists
  refine ⟨o, r, C, N, M, L, hp, limit_weights ⟨fun _ => b, ?_⟩⟩
  intro m hm
  obtain ⟨s, hs, _, he⟩ := frequently_atTop.mp h₆ m
  exact he m hm hs

theorem host_bounds (d k : ℕ)
    (ram : ∀ {n : ℕ}, (∃ C : SimpleGraph (Fin n), C.CliqueFree 3 ∧ Cᶜ.CliqueFree k) →
      n < classicalRamsey 3 k) :
    let host := fun (o r : ℕ) (C : SimpleGraph (Fin o))
      (N : Fin r → Finset (Fin o)) (M L : Finset (Finset (Fin o))) =>
    classicalRamsey 3 k + d ≤ o + 2*r + 1 ∧ C.CliqueFree 3 ∧
    (∀ i, Cᶜ.IsClique ↑(N i)) ∧
    (∀ W ∈ M, W.card = 2 ∧ ∀ V ∈ M, W ≠ V → Disjoint W V) ∧
    (∀ W ∈ L, 3 ≤ W.card ∧ ∀ V ∈ M, Disjoint W V) ∧
    ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      T.card < k ∧
      (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i) ∧
      ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
        (∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ ∀ j, x ∈ N j → i = j) ∨
        ∃ W ∈ M ∪ L, ∀ x ∈ W, x ∈ T ∧ ∃ i ∈ B, x ∈ N i
    ∀ o r C N M L, host o r C N M L → o < classicalRamsey 3 k ∧ r ≤ k := by
  intro host o r C N M L valid
  obtain ⟨_, tri, _, hm, hl, ctrl⟩ := valid
  constructor
  · refine ram ⟨C, tri, ?_⟩
    intro T ht
    exact ((ctrl T ht.1).1).ne ht.2
  · by_contra! h
    obtain ⟨B, _, hb⟩ := exists_subset_card_eq
      (show k + 1 ≤ (univ : Finset (Fin r)).card by simpa using h)
    have hc := (ctrl ∅ (by simp)).2.2 B (by simpa using hb)
    rcases hc with ⟨x, hx, _⟩ | ⟨W, hw, hall⟩
    · exact notMem_empty x hx
    · have hw' : 0 < W.card := by
        rcases mem_union.mp hw with h | h
        · rw [(hm W h).1]
          decide
        · exact lt_of_lt_of_le (by decide : 0 < 3) (hl W h).1
      obtain ⟨x, hx⟩ := card_pos.mp hw'
      exact notMem_empty x (hall x hx).1

end

/-- Both requirements are necessary at the original order budget. -/
theorem converse (h : OMA.R_Erdos544_erdos_544_parts_i_R3_H1_R1.H2) : H1 ∧ H2 := by
  classical
  have both (d : ℕ) (hd : 300 < d) : ∀ᶠ k : ℕ in atTop,
      let host := fun (o r : ℕ) (C : SimpleGraph (Fin o))
          (N : Fin r → Finset (Fin o)) (M L : Finset (Finset (Fin o))) =>
        classicalRamsey 3 k + d ≤ o + 2*r + 1 ∧ C.CliqueFree 3 ∧
        (∀ i, Cᶜ.IsClique ↑(N i)) ∧
        (∀ W ∈ M, W.card = 2 ∧ ∀ V ∈ M, W ≠ V → Disjoint W V) ∧
        (∀ W ∈ L, 3 ≤ W.card ∧ ∀ V ∈ M, Disjoint W V) ∧
        ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
          T.card < k ∧
          (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i) ∧
          ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
            (∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ ∀ j, x ∈ N j → i = j) ∨
            ∃ W ∈ M ∪ L, ∀ x ∈ W, x ∈ T ∧ ∃ i ∈ B, x ∈ N i
      ∃ o r C N M L, host o r C N M L ∧ ∃ q : Finset (Fin o) → ℝ,
        (∀ W ∈ L, 0 ≤ q W ∧ q W < 1 ∧
          2 ≤ (2 : ℝ)^W.card * q W *
            ∏ V ∈ (L.erase W).filter (fun V => ¬ Disjoint W V), (1 - q V)) := by
    filter_upwards [h d hd] with k hk
    obtain ⟨o, r, C, N, F, p, room, tri, block, ok, ctrl⟩ := hk
    obtain ⟨M, L, q, hm, hl, test, _, dst⟩ :=
      separate (F := F) (A := id) (p := p) ok
    refine ⟨o, r, C, N, M, L, ⟨room, tri, block, hm, hl, ?_⟩, q, test⟩
    intro T ht
    refine ⟨(ctrl T ht).1, (ctrl T ht).2.1, ?_⟩
    intro B hb
    rcases (ctrl T ht).2.2 B hb with yes | ⟨W, hw, hits⟩
    · exact Or.inl yes
    · obtain ⟨V, hv, hsub⟩ := dst W hw
      exact Or.inr ⟨V, hv, fun x hx => hits x (hsub hx)⟩
  constructor
  · intro d hd
    filter_upwards [both d hd] with k hk
    obtain ⟨o, r, C, N, M, L, h₁, _⟩ := hk
    exact ⟨o, r, C, N, M, L, h₁⟩
  · intro d hd
    filter_upwards [both d hd] with k hk
    obtain ⟨o, r, C, N, M, L, h₁, q, hq⟩ := hk
    obtain ⟨b, hb, all⟩ := all_tests hq
    refine ⟨b, hb, ?_⟩
    intro can s _ _
    exact ⟨o, r, C, N, M, L, h₁, all (s+1)⟩

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_i_R3_H1_R1.H2 := by
  classical
  intro base step d hd
  filter_upwards [base d hd, step d hd] with k hbase hstep
  obtain ⟨b, hb, refineStep⟩ := hstep
  have bounds := host_bounds d k (fun h => OMA.R_Erdos544_erdos_544_parts_i_R3.lt_R h)
  have complete := stabilize (b := b) _ bounds (by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      obtain ⟨o, r, C, N, M, L, host⟩ := hbase
      have size : ∀ W ∈ L, 3 ≤ W.card := fun W h => (host.2.2.2.2.1 W h).1
      exact ⟨o, r, C, N, M, L, host, start_four size hb⟩
    | succ s hs ih => exact refineStep s hs ih)
  obtain ⟨o, r, C, N, M, L, ⟨room, tri, block, hm, hl, ctrl⟩, q, ok⟩ := complete
  obtain ⟨p, valid⟩ := restore_pairs hm hl ok
  exact ⟨o, r, C, N, M ∪ L, p, room, tri, block, valid, ctrl⟩

end OMA.R_Erdos544_erdos_544_parts_i_R3_H1_R1_H2_R1
