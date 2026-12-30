import OMAReductions.R_sync_rank_conjecture_R2_H2_R1
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

-- Reduction sync-rank-conjecture.R2.H2.R1.H2.R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edea66b43cd452217868561803815b84876ad957/proofs/sync-rank-conjecture.R2.H2.R1.H1.R1.H2.lean
-- Credit: @Cube-Oakley

/-!
# Minimum rank beyond a third

Source: Kiefer and Ryzhikov, arXiv:2511.09703, section 2.1.
Parent step H2 from @remuonageru in #385517.

Let r be the minimum rank, e = n − 3r, D = n − r. The following
conclusions hold independently of H1, H2 and H3.

* For a strongly connected automaton a test word whose image meets
  a minimum kernel part at most twice bounds the next rank drop.
  At defect d the charge is at most min(2d,n−1) plus the larger of
  the test length and one. In pay_test, summing this charge up to
  defect h, then using the second bound, leaves a saving of
  (D−h)(h−r) for the extra cost of a long test.
* When 0 < e < r, near_test gives a test within 1+4e² letters.
  Unless the empty word works, all but at most 4e states lie in
  triples of a minimum kernel. Apply the avoiding-or-compressing
  lemma at most e times after a singular letter. In particular,
  near_third_bound proves the quadratic estimate for 32e² ≤ r.
* If one kernel contains every mergeable pair, stable_five handles
  parts of sizes three through five provided a triple occurs.
  The uniform size-four case for r ≥ 3 is stable_four.

The quotient identifying states merged by every minimum word has
the same minimum rank, with every pair separated by some minimum
word. If there is a singleton class, a solution on that quotient
lifts at cost at most the square of the number of states removed.
The quotient may fall below the lower endpoint of this step. The
proof therefore includes the separated case up to 3r+2 from #401393.

H1 concerns separated states. H2 has varying minimum kernels and
no singleton classes. H3 is the remaining fixed-kernel problem.
They all inherit the failures of the tests just proved.

The profile and quotient arguments adapt #401393. The counting
arguments adapt #400603. For the method of adjacent minimum images
see Berlinkov and Nicaud, arXiv:1805.02154, section 3. For avoidance
see Szykuła, arXiv:1702.05455, Lemmas 2 and 3.
-/

open OMA.S_sync_rank_conjecture OMA.R_sync_rank_conjecture_R2_H2_R1 Finset
open Module
namespace OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2

/-- Minimum words separate all distinct states. Ranks r+1 and n−1 are excluded for words and letters respectively. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    rank δ m < 32 * (n - 3 * rank δ m)^2 →
    (∀ s, rank δ s = rank δ m → ∀ v : List (Fin k),
      (n - rank δ m - 1) * (v.length - 1) ≤
        (n - rank δ m - n/2) * (n/2 - rank δ m) →
      ∀ i ∈ univ.image (act δ s),
        3 ≤ ((univ.image (act δ v)).filter fun x => act δ s x = i).card) →
    (∀ x y, (∀ s, rank δ s = rank δ m → act δ s x = act δ s y) → x = y) →
    (∀ a, rank δ [a] + 1 ≠ n) →
    (∀ w, rank δ w ≠ rank δ m + 1) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

/-- Every state has a stable partner, yet a letter crosses the fixed minimum kernel. A missing pair lies in a part of size at least five in every minimum kernel. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    rank δ m < 32 * (n - 3 * rank δ m)^2 →
    (∀ s, rank δ s = rank δ m → ∀ v : List (Fin k),
      (n - rank δ m - 1) * (v.length - 1) ≤
        (n - rank δ m - n/2) * (n/2 - rank δ m) →
      ∀ i ∈ univ.image (act δ s),
        3 ≤ ((univ.image (act δ v)).filter fun x => act δ s x = i).card) →
    (∀ x, ∃ y, y ≠ x ∧ ∀ s, rank δ s = rank δ m → act δ s y = act δ s x) →
    (∃ a x y, act δ m x ≠ act δ m y ∧ act δ m (δ x a) = act δ m (δ y a)) →
    (∃ (a : Fin k) (x y : Fin n), y ≠ x ∧ x ∉ univ.image (act δ [a]) ∧
      y ∉ univ.image (act δ [a]) ∧ ∀ s, rank δ s = rank δ m →
        act δ s y = act δ s x ∧ 5 ≤ (univ.filter fun z => act δ s z = act δ s x).card) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

/-- One kernel contains every mergeable pair. At least one part has size five or more, and a triple would require a part of size six or more. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    rank δ m < 32 * (n - 3 * rank δ m)^2 →
    (∀ s, rank δ s = rank δ m → ∀ v : List (Fin k),
      (n - rank δ m - 1) * (v.length - 1) ≤
        (n - rank δ m - n/2) * (n/2 - rank δ m) →
      ∀ i ∈ univ.image (act δ s),
        3 ≤ ((univ.image (act δ v)).filter fun x => act δ s x = i).card) →
    (∀ x y, (∃ w, act δ w x = act δ w y) → act δ m x = act δ m y) →
    (∀ i ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = i).card) →
    (∃ i ∈ univ.image (act δ m), 5 ≤ (univ.filter fun x => act δ m x = i).card) →
    ((∀ i ∈ univ.image (act δ m), 4 ≤ (univ.filter fun x => act δ m x = i).card) ∨
      ∃ i ∈ univ.image (act δ m), 6 ≤ (univ.filter fun x => act δ m x = i).card) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

variable {n k : ℕ}

/-! A descending sequence of subspaces detects a violation after a short word. -/

private lemma horizon (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (nil : ∀ x, F [] x = x)
    (step : ∀ a w x, F (a :: w) x = F w (F [a] x))
    (V U T : Submodule ℚ (Fin n → ℚ)) (L : ℕ)
    (budget : finrank ℚ V ≤ finrank ℚ U + L)
    (safe : ∀ x ∈ U, ∀ w : List (Fin k), w.length ≤ L + 1 → F w x ∈ V)
    (holds : ∀ x ∈ U, ∀ w : List (Fin k), w.length ≤ L → F w x ∈ T)
    (breaks : ∃ x ∈ U, ∃ w, F w x ∉ T) : False := by
  let W : ℕ → Submodule ℚ (Fin n → ℚ) := fun i =>
    { carrier := {x | (∀ w : List (Fin k), w.length ≤ i → F w x ∈ V) ∧
                        ∀ w : List (Fin k), w.length < i → F w x ∈ T}
      zero_mem' := ⟨fun w _ => by rw [map_zero]; exact V.zero_mem,
        fun w _ => by rw [map_zero]; exact T.zero_mem⟩
      add_mem' := fun {x y} hx hy =>
        ⟨fun w h => by rw [map_add]; exact V.add_mem (hx.1 w h) (hy.1 w h),
          fun w h => by rw [map_add]; exact T.add_mem (hx.2 w h) (hy.2 w h)⟩
      smul_mem' := fun c x hx =>
        ⟨fun w h => by rw [map_smul]; exact V.smul_mem c (hx.1 w h),
          fun w h => by rw [map_smul]; exact T.smul_mem c (hx.2 w h)⟩ }
  have stay (i : ℕ) (hi : i ≤ L+1) : U ≤ W i :=
    fun x hx => ⟨fun w h => safe x hx w (by omega),fun w h => holds x hx w (by omega)⟩
  have decr (i : ℕ) (hi : i ≤ L) : W (i+1) < W i := by
    refine ⟨fun x hx => ⟨fun w h => hx.1 w (by omega),fun w h => hx.2 w (by omega)⟩, ?_⟩
    intro back
    have stable (a : Fin k) (x) (hx : x ∈ W i) : F [a] x ∈ W i := by
      have h := back hx
      constructor
      · intro w hw
        rw [← step]
        exact h.1 _ (by simp [hw])
      · intro w hw
        rw [← step]
        exact h.2 _ (by simp [hw])
    have all (w : List (Fin k)) (x) (hx : x ∈ W i) : F w x ∈ T := by
      induction w generalizing x with
      | nil => exact (back hx).2 [] (by simp)
      | cons a w ih => rw [step]; exact ih _ (stable a x hx)
    obtain ⟨x,hx,w,hw⟩ := breaks
    exact hw (all w x (stay i (by omega) hx))
  have lose (i : ℕ) (hi : i ≤ L+1) : finrank ℚ (W i) + i ≤ finrank ℚ V := by
    induction i with
    | zero =>
      apply Submodule.finrank_mono
      intro x hx
      simpa only [nil] using hx.1 [] (by simp)
    | succ j ih =>
      have a := ih (by omega)
      have b := Submodule.finrank_lt_finrank_of_lt (decr j (by omega))
      omega
  have a := lose (L+1) le_rfl
  have b := Submodule.finrank_mono (stay (L+1) le_rfl)
  omega

/-- If all vectors of V can be copied on B from U, at most one
dimension per remaining coordinate is lost. -/
private lemma lift_bound (V U : Submodule ℚ (Fin n → ℚ))
    (f : Fin n → Fin n) (B : Finset (Fin n))
    (lift : ∀ x ∈ V, ∃ y ∈ U, ∀ i ∈ B, x i = y (f i)) :
    finrank ℚ V ≤ finrank ℚ U + (n - B.card) := by
  let M : (U × (↥(Bᶜ) → ℚ)) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun p i => if h : i ∈ B then p.1.val (f i) else p.2 ⟨i,mem_compl.mpr h⟩
      map_add' := by
        intro p q
        funext i
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply]
        split <;> rfl
      map_smul' := by
        intro r p
        funext i
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
          Pi.smul_apply,RingHom.id_apply]
        split <;> rfl }
  have sub : V ≤ LinearMap.range M := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := lift x hx
    refine ⟨(⟨y,hy⟩,fun i => x i.val), ?_⟩
    funext i
    by_cases h : i ∈ B
    · simpa [M,h] using (eq i h).symm
    · simp [M,h]
  have le := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le M)
  rwa [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,card_compl,Fintype.card_fin] at le

private lemma singletons (δ : Aut n k) (u : List (Fin k)) :
    ∃ B : Finset (Fin n), n - B.card ≤ 2 * (n - rank δ u) ∧
      ∀ i ∈ B, ∀ j, act δ u j = act δ u i → j = i := by
  classical
  by_cases low : n < 2 * rank δ u
  · let B := univ.filter fun i => ∀ j, act δ u j = act δ u i → j = i
    let L := (univ.image (act δ u)).filter fun p =>
      (univ.filter fun i => act δ u i = p).card < 2
    have count : 2 * rank δ u ≤ n + L.card := (low_count δ u le_rfl low).2
    have sub : L ⊆ B.image (act δ u) := by
      intro y hy
      obtain ⟨mem,small⟩ := mem_filter.mp hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro j hj
      by_contra ne
      have big : 1 < (univ.filter fun t => act δ u t = act δ u i).card :=
        one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,i,
          mem_filter.mpr ⟨mem_univ _,rfl⟩,ne⟩
      omega
    have suff : L.card ≤ B.card := (card_le_card sub).trans card_image_le
    exact ⟨B,by omega,fun _ hi => (mem_filter.mp hi).2⟩
  · exact ⟨∅,by simp only [card_empty]; omega,by simp⟩

/-- The transition of a word pushes weights forward by summing over fibers. -/
private lemma weights (δ : Aut n k) :
    ∃ F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ),
      (∀ w f t, F w f t = ∑ x ∈ univ with act δ w x = t, f x) ∧
      (∀ x, F [] x = x) ∧
      (∀ a w x, F (a :: w) x = F w (F [a] x)) := by
  let F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := fun w =>
    { toFun := fun f t => ∑ x ∈ univ with act δ w x = t, f x
      map_add' := by intro x y; funext t; exact sum_add_distrib
      map_smul' := by intro c f; funext t; exact (mul_sum _ _ _).symm }
  refine ⟨F,fun _ _ _ => rfl,?_,?_⟩
  · intro x
    funext t
    change (∑ y ∈ univ with y = t, x y) = x t
    rw [sum_filter,sum_ite_eq',if_pos (mem_univ _)]
  · intro a w f
    funext t
    change (∑ x ∈ univ with act δ w (δ x a) = t, f x) =
      ∑ y ∈ univ with act δ w y = t, ∑ x ∈ univ with δ x a = y, f x
    rw [sum_filter, ← sum_fiberwise (g := fun x => δ x a), sum_filter]
    apply sum_congr rfl
    intro y _
    refine Eq.trans (b := ∑ x ∈ univ with δ x a = y, if act δ w y = t then f x else 0) ?_ ?_
    · apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    · rw [sum_ite_irrel, sum_const_zero]

private lemma push_single (δ : Aut n k)
    (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (push : ∀ w f t, F w f t = ∑ x ∈ univ with act δ w x = t, f x)
    (u w : List (Fin k)) (f : Fin n → ℚ)
    (support : ∀ x, x ∉ univ.image (act δ u) → f x = 0)
    (inj : Set.InjOn (act δ w) ↑(univ.image (act δ u))) (t : Fin n) :
    (∀ x ∈ univ.image (act δ u), act δ w x = t → F w f t = f x) ∧
    (t ∉ (univ.image (act δ u)).image (act δ w) → F w f t = 0) := by
  rw [push]
  constructor
  · intro x hx he
    refine sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,he⟩) ?_
    intro y hy ne
    exact support y fun mem => ne (inj mem hx ((mem_filter.mp hy).2.trans he.symm))
  · intro ht
    refine sum_eq_zero fun x hx => support x fun mem => ?_
    exact ht (mem_image.mpr ⟨x,mem,(mem_filter.mp hx).2⟩)

private lemma run (δ : Aut n k) (u w : List (Fin k)) (x : Fin n) :
    act δ (u ++ w) x = act δ w (act δ u x) := by
  simp only [act, List.foldl_append]

private lemma sets (δ : Aut n k) (u w : List (Fin k)) :
    univ.image (act δ (u ++ w)) = (univ.image (act δ u)).image (act δ w) := by
  rw [image_image, show act δ (u ++ w) = act δ w ∘ act δ u from funext (run δ u w)]

private lemma fixed_image {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ v, rank δ m ≤ rank δ v) (u v : List (Fin k)) (hv : rank δ v = rank δ m) :
    univ.image (act δ (u ++ v)) = univ.image (act δ v) := by
  refine eq_of_subset_of_card_le ?_ (hv.le.trans (hm (u ++ v)))
  rw [sets]
  exact image_subset_image (subset_univ _)

private lemma minimal {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ v, rank δ m ≤ rank δ v) (w : List (Fin k)) : rank δ (m ++ w) = rank δ m := by
  refine le_antisymm ?_ (hm _)
  unfold rank
  rw [sets]
  exact card_image_le

/-!
For each word u consider all minimum images followed by u.
A state gives a partition of the index words into at most two parts,
according to membership. Store this partition as its equivalence relation.
In particular, complementary profiles become equal. Constant profiles
give the universal relation.
-/
section
variable (δ : Aut n k) (m : List (Fin k))
    (P : List (Fin k) → Fin n → Set (List (Fin k) × List (Fin k)))

private lemma spaces (P : List (Fin k) → Fin n → Set (List (Fin k) × List (Fin k))) :
    ∃ U : List (Fin k) → Submodule ℚ (Fin n → ℚ), ∀ u f, f ∈ U u ↔
      ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
        g Set.univ = 0 ∧ ∀ x, f x = g (P u x) := by
  let U : List (Fin k) → Submodule ℚ (Fin n → ℚ) := fun u =>
    { carrier := {f | ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
        g Set.univ = 0 ∧ ∀ x, f x = g (P u x)}
      zero_mem' := ⟨fun _ => 0,rfl,fun _ => rfl⟩
      add_mem' := by
        rintro x y ⟨f,hf,ex⟩ ⟨g,hg,ey⟩
        exact ⟨f+g,by simp [hf,hg],fun i => by simp only [Pi.add_apply,ex,ey]⟩
      smul_mem' := by
        rintro c x ⟨g,hg,ex⟩
        exact ⟨c • g,by simp [hg],fun i => by simp only [Pi.smul_apply,ex]⟩ }
  exact ⟨U,fun _ _ => Iff.rfl⟩

private lemma constant
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (u : List (Fin k)) (x : Fin n) (h : x ∉ univ.image (act δ u)) :
    P u x = Set.univ := by
  have absent (i : List (Fin k)) : x ∉ univ.image (act δ ((m ++ i) ++ u)) := by
    rw [sets]
    exact fun hx => h (image_subset_image (subset_univ _) hx)
  exact Set.eq_univ_of_forall fun ⟨i,j⟩ => (hp _ _ _ _).mpr ((iff_false_intro (absent i)).trans (iff_false_intro (absent j)).symm)

private lemma profile_step
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (u w : List (Fin k)) (x : Fin n)
    (hx : x ∈ univ.image (act δ u))
    (inj : Set.InjOn (act δ w) ↑(univ.image (act δ u))) :
    P (u ++ w) (act δ w x) = P u x := by
  have rel (i : List (Fin k)) : act δ w x ∈ univ.image (act δ ((m ++ i) ++ (u ++ w))) ↔
      x ∈ univ.image (act δ ((m ++ i) ++ u)) := by
    rw [← List.append_assoc,sets]
    refine ⟨?_,mem_image_of_mem _⟩
    rintro h
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    have sub : y ∈ univ.image (act δ u) := by
      rw [sets] at hy
      exact image_subset_image (subset_univ _) hy
    exact (inj sub hx eq) ▸ hy
  ext ⟨i,j⟩
  rw [hp,hp,rel,rel]

private lemma pull_space
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : ∀ u f, f ∈ U u ↔ ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
       g Set.univ = 0 ∧ ∀ x, f x = g (P u x))
    (u w : List (Fin k)) : U (u ++ w) ≤ U w := by
  intro f hf
  obtain ⟨g,hg,hf⟩ := (hu _ _).mp hf
  let a := fun p : List (Fin k) × List (Fin k) => (p.1 ++ u,p.2 ++ u)
  refine (hu _ _).mpr ⟨fun t => g (a ⁻¹' t),?_,fun x => ?_⟩
  · exact hg
  · rw [hf]
    congr 1
    ext ⟨i,j⟩
    simp only [Set.mem_preimage,a,hp,List.append_assoc]

private lemma defect_bound
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : ∀ u f, f ∈ U u ↔ ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
       g Set.univ = 0 ∧ ∀ x, f x = g (P u x))
    (u : List (Fin k)) :
    finrank ℚ (U []) ≤ finrank ℚ (U u) + 2 * (n - rank δ u) := by
  obtain ⟨B,count,single⟩ := singletons δ u
  refine le_trans (lift_bound _ _ (act δ u) B ?_) (Nat.add_le_add_left count _)
  intro f hf
  obtain ⟨g,hg,eq⟩ := (hu [] f).mp hf
  refine ⟨fun x => g (P u x),(hu _ _).mpr ⟨g,hg,fun _ => rfl⟩,fun i hi => ?_⟩
  have rel (w : List (Fin k)) : act δ u i ∈ univ.image (act δ ((m ++ w) ++ u)) ↔
      i ∈ univ.image (act δ ((m ++ w) ++ [])) := by
    rw [List.append_nil,sets]
    refine ⟨?_,mem_image_of_mem _⟩
    intro hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hx
    exact (single i hi j he) ▸ hj
  rw [eq]
  congr 1
  ext ⟨a,b⟩
  rw [hp,hp,rel,rel]

private lemma varying
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : ∀ u f, f ∈ U u ↔ ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
       g Set.univ = 0 ∧ ∀ x, f x = g (P u x))
    (hm : ∀ v, rank δ m ≤ rank δ v)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (u : List (Fin k)) (lt : rank δ m < rank δ u) :
    ∃ f ∈ U u, (∀ y, 0 ≤ f y) ∧ ∃ x, 0 < f x := by
  classical
  let g := fun t : Set (List (Fin k) × List (Fin k)) => if t = Set.univ then (0:ℚ) else 1
  refine ⟨fun x => g (P u x),(hu _ _).mpr ⟨g,if_pos rfl,fun _ => rfl⟩,
    fun y => by change (0:ℚ) ≤ g (P u y); unfold g; split <;> norm_num, ?_⟩
  have h : ¬ univ.image (act δ u) ⊆ univ.image (act δ (m ++ u)) :=
    fun h => lt.not_ge ((card_le_card h).trans (minimal hm u).le)
  obtain ⟨y,hy,miss⟩ := not_subset.mp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,hx⟩ := hit x
  have there : act δ u x ∈ univ.image (act δ ((m ++ i) ++ u)) := by
    rw [sets,fixed_image hm _ i hi]
    exact mem_image_of_mem _ hx
  have live : P u (act δ u x) ≠ Set.univ := by
    intro eq
    have hrs := (hp u _ i []).mp (show (i,[]) ∈ P u (act δ u x) by rw [eq]; trivial)
    rw [List.append_nil] at hrs
    exact miss (hrs.mp there)
  exact ⟨act δ u x,by simp [g,live]⟩

/-- As long as a word preserves rank, it transports the entire space. -/
private lemma preserve
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : ∀ u f, f ∈ U u ↔ ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
       g Set.univ = 0 ∧ ∀ x, f x = g (P u x))
    (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (push : ∀ w f t, F w f t = ∑ x ∈ univ with act δ w x = t, f x)
    (u w : List (Fin k))
    (h : rank δ u ≤ rank δ (u ++ w)) (f : Fin n → ℚ) (hf : f ∈ U u) :
    F w f ∈ U w := by
  unfold rank at h
  rw [sets] at h
  have inj := injOn_of_card_image_eq (le_antisymm card_image_le h)
  obtain ⟨g,hg,eq⟩ := (hu _ _).mp hf
  have supp (x) (hx : x ∉ univ.image (act δ u)) : f x = 0 := by
    rw [eq,constant δ m P hp u x hx,hg]
  apply pull_space δ m P hp U hu u w
  refine (hu _ _).mpr ⟨g,hg,fun t => ?_⟩
  obtain ⟨present,absent⟩ := push_single δ F push u w f supp inj t
  by_cases ht : t ∈ univ.image (act δ (u ++ w))
  · rw [sets] at ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rw [present x hx rfl,eq,profile_step δ m P hp u w x hx inj]
  · rw [constant δ m P hp _ _ ht,hg]
    rw [sets] at ht
    exact absent ht

private lemma push_append
    (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (nil : ∀ x, F [] x = x)
    (step : ∀ a w x, F (a :: w) x = F w (F [a] x))
    (u v : List (Fin k)) (x) : F (u ++ v) x = F v (F u x) := by
  induction u generalizing x with
  | nil => rw [List.nil_append, nil]
  | cons a u ih => rw [List.cons_append,step,step a u,ih]

/-- A forced state or two complementary states after v provide a test.
Take any positive coordinate of a nonnegative vector and use connectivity
after a minimum word to send its mass into that test. -/
private lemma escape
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : ∀ u f, f ∈ U u ↔ ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
       g Set.univ = 0 ∧ ∀ x, f x = g (P u x))
    (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (push : ∀ w f t, F w f t = ∑ x ∈ univ with act δ w x = t, f x)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (v : List (Fin k)) (p : Fin n) (there : p ∈ univ.image (act δ v))
    (test : (∀ i, p ∈ univ.image (act δ ((m ++ i) ++ v))) ∨
      ∃ q, ∀ i, p ∈ univ.image (act δ ((m ++ i) ++ v)) ↔
        q ∉ univ.image (act δ ((m ++ i) ++ v)))
    (f : Fin n → ℚ) (pos : ∀ x, 0 ≤ f x) (x) (hx : 0 < f x) :
    ∃ w, F (w ++ v) f ∉ U v := by
  obtain ⟨z,_,hz⟩ := mem_image.mp there
  obtain ⟨w,hw⟩ := hc (act δ m x) z
  let t := (m ++ w) ++ v
  have atp : act δ t x = p := by unfold t; rw [run,run,hw,hz]
  have positive : 0 < F t f p := by
    rw [push]
    exact sum_pos' (fun y _ => pos y) ⟨x,mem_filter.mpr ⟨mem_univ _,atp⟩, hx⟩
  refine ⟨m ++ w,?_⟩
  intro good
  obtain ⟨g,hg,eq⟩ := (hu _ _).mp good
  change ∀ y, F t f y = g (P v y) at eq
  apply positive.ne'
  rw [eq]
  rcases test with all | ⟨q,opp⟩
  · have full : P v p = Set.univ :=
      Set.eq_univ_of_forall fun ⟨i,j⟩ => (hp _ _ _ _).mpr (iff_of_true (all i) (all j))
    rw [full,hg]
  · have same : P v p = P v q := by
      ext ⟨i,j⟩
      rw [hp,hp,opp,opp,not_iff_not]
    have miss : q ∉ univ.image (act δ t) :=
      (opp w).mp (mem_image.mpr ⟨x,mem_univ _,atp⟩)
    rw [same,← eq,push]
    exact sum_eq_zero fun y hy => (miss (mem_image.mpr ⟨y,mem_univ _,(mem_filter.mp hy).2⟩)).elim

/-- The next drop takes at most twice the current defect plus the cost of
a test. A second bound caps the dimension charge by n minus one. -/
private lemma shorten
    (hp : ∀ u x i j, (i,j) ∈ P u x ↔
       (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u))))
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : ∀ u f, f ∈ U u ↔ ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
       g Set.univ = 0 ∧ ∀ x, f x = g (P u x))
    (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (push : ∀ w f t, F w f t = ∑ x ∈ univ with act δ w x = t, f x)
    (nil : ∀ x, F [] x = x) (step : ∀ a w x, F (a :: w) x = F w (F [a] x))
    (hm : ∀ v, rank δ m ≤ rank δ v)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (v : List (Fin k)) (p : Fin n) (there : p ∈ univ.image (act δ v))
    (test : (∀ i, p ∈ univ.image (act δ ((m ++ i) ++ v))) ∨
      ∃ q, ∀ i, p ∈ univ.image (act δ ((m ++ i) ++ v)) ↔
        q ∉ univ.image (act δ ((m ++ i) ++ v)))
    (u : List (Fin k)) (lt : rank δ m < rank δ u) :
    ∃ w : List (Fin k), rank δ (u ++ w) < rank δ u ∧
      w.length ≤ min (2 * (n - rank δ u)) (n-1) + max v.length 1 := by
  obtain ⟨f,hf,pos,x,hx⟩ := varying δ m P hp U hu hm hit u lt
  obtain ⟨z,lose⟩ := escape δ m P hp U hu F push hc v p there test f pos x hx
  let L := min (2 * (n - rank δ u)) (n-1)
  have budget : finrank ℚ (U []) ≤ finrank ℚ (U u) + L := by
    have a := defect_bound δ m P hp U hu u
    have b := (U []).finrank_le
    rw [Module.finrank_pi,Fintype.card_fin] at b
    have active : (U u) ≠ ⊥ := by
      intro no
      rw [no,Submodule.mem_bot] at hf
      exact hx.ne (congrFun hf x).symm
    have c := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr active)
    rw [finrank_bot] at c
    unfold L
    omega
  by_contra no
  have bad (w : List (Fin k)) (hw : w.length ≤ L + max v.length 1) :
      rank δ u ≤ rank δ (u ++ w) :=
    le_of_not_gt fun h => no ⟨w,h,hw⟩
  apply horizon F nil step (U []) (U u) (Submodule.comap (F v) (U v)) L budget
  · intro g hg w hw
    have h := preserve δ m P hp U hu F push u w (bad w (by omega)) g hg
    exact pull_space δ m P hp U hu w [] (show F w g ∈ U (w ++ []) by simpa only [List.append_nil] using h)
  · intro g hg w hw
    change F v (F w g) ∈ U v
    rw [← push_append F nil step]
    apply pull_space δ m P hp U hu w v
    exact preserve δ m P hp U hu F push u (w ++ v)
      (bad (w ++ v) (by rw [List.length_append]; omega)) g hg
  · refine ⟨f,hf,z,?_⟩
    change F v (F z f) ∉ U v
    rwa [← push_append F nil step]

end

/-- A part of a minimum kernel visited in at most two places by the
image of v yields either a forced state or a complementary pair. -/
private lemma small_part (δ : Aut n k) (m v s : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (hs : rank δ s = rank δ m) (y : Fin n)
    (hy : y ∈ univ.image (act δ s))
    (small : ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2) :
    ∃ p ∈ univ.image (act δ v),
      (∀ i, p ∈ univ.image (act δ ((m ++ i) ++ v))) ∨
      ∃ q, ∀ i, p ∈ univ.image (act δ ((m ++ i) ++ v)) ↔
        q ∉ univ.image (act δ ((m ++ i) ++ v)) := by
  let B := (univ.image (act δ v)).filter fun x => act δ s x = y
  let A := fun i => univ.image (act δ ((m ++ i) ++ v))
  have transversal (i) : ∃ x ∈ B, x ∈ A i := by
    have h : y ∈ (A i).image (act δ s) := by
      unfold A
      rw [← sets,fixed_image hm _ s hs]
      exact hy
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    refine ⟨x,mem_filter.mpr ⟨?_,eq⟩, hx⟩
    unfold A at hx
    rw [sets] at hx
    exact image_subset_image (subset_univ _) hx
  have inj (i) : Set.InjOn (act δ s) ↑(A i) := by
    apply injOn_of_card_image_eq
    unfold A
    rw [← sets, fixed_image hm _ s hs, List.append_assoc]
    exact hs.trans (minimal hm _).symm
  obtain ⟨p,hp,_⟩ := transversal []
  refine ⟨p,(mem_filter.mp hp).1,?_⟩
  by_cases one : ∀ i, p ∈ A i
  · exact Or.inl one
  push Not at one
  obtain ⟨j,miss⟩ := one
  obtain ⟨q,hq,live⟩ := transversal j
  have ne : p ≠ q := fun e => miss (e.symm ▸ live)
  have pair : ({p,q} : Finset (Fin n)) = B :=
    eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq))
      (by rw [card_pair ne]; exact small)
  refine Or.inr ⟨q,fun i => ?_⟩
  constructor
  · exact fun a b => ne (inj i a b ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro notq
    obtain ⟨x,hx,h⟩ := transversal i
    rw [← pair,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact h
    · exact (notq h).elim

/-- A test word whose image meets a minimum kernel part in at most
two places gives the stated bound on the cost of a rank drop. -/
theorem short_extension (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (v : List (Fin k))
    (part : ∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2)
    (u : List (Fin k)) (lt : rank δ m < rank δ u) :
    ∃ w : List (Fin k), rank δ (u ++ w) < rank δ u ∧
      w.length ≤ min (2 * (n - rank δ u)) (n-1) + max v.length 1 := by
  obtain ⟨s,hs,y,hy,small⟩ := part
  obtain ⟨p,there,test⟩ := small_part δ m v s hm hs y hy small
  let P := fun (u : List (Fin k)) (x : Fin n) =>
    {ij : List (Fin k) × List (Fin k) |
      x ∈ univ.image (act δ ((m ++ ij.1) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ ij.2) ++ u))}
  obtain ⟨U,hu⟩ := spaces P
  obtain ⟨F,push,nil,step⟩ := weights δ
  exact shorten δ m P (fun _ _ _ _ => Iff.rfl) U hu F push nil step hm hc hit v p there test u lt

private lemma pigeon (δ : Aut n k) (m v : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (small : rank δ v < 3 * rank δ m) :
    ∃ y ∈ univ.image (act δ m),
      ((univ.image (act δ v)).filter fun x => act δ m x = y).card ≤ 2 := by
  let S := univ.image (act δ v)
  let R := univ.image (act δ m)
  have onto : S.image (act δ m) = R := by rw [← sets]; exact fixed_image hm v m rfl
  have total := card_eq_sum_card_image (act δ m) S
  rw [onto] at total
  by_contra! bad
  have ge : R.card * 3 ≤ ∑ y ∈ R, (S.filter fun x => act δ m x = y).card := by
    simpa using card_nsmul_le_sum R (fun y => (S.filter fun x => act δ m x = y).card) 3 bad
  rw [← total, Nat.mul_comm] at ge
  exact small.not_ge ge

private lemma all_hit {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ i, act δ i x = y)
    (x : Fin n) : ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i) := by
  obtain ⟨w,hw⟩ := hc (act δ m x) x
  exact ⟨m ++ w,minimal hm w,mem_image.mpr ⟨x,mem_univ _,(run δ m w x).trans hw⟩⟩

/-- Szykuła, arXiv:1702.05455, Lemma 2. Before an omission or a
collision, each coordinate in B is one and the total is s. Thus on
the span, each such coordinate times s is the total. The coordinates
outside B determine the vector, since s is strictly larger than |B|. -/
private lemma flat_space (B : Finset (Fin n)) (s : ℕ) (small : B.card < s) :
    ∃ V : Submodule ℚ (Fin n → ℚ), finrank ℚ V ≤ n - B.card ∧
      ∀ f, f ∈ V ↔ ∀ x ∈ B, (s : ℚ) * f x = ∑ y, f y := by
  let V : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {f | ∀ x ∈ B, (s : ℚ) * f x = ∑ y, f y}
      zero_mem' := fun _ _ => by simp
      add_mem' := by
        intro f g hf hg x hx
        rw [Pi.add_apply,mul_add,hf x hx,hg x hx]
        exact sum_add_distrib.symm
      smul_mem' := by
        intro a f hf x hx
        simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (s : ℚ) a,hf x hx,mul_sum] }
  let R : V →ₗ[ℚ] (↥Bᶜ → ℚ) :=
    { toFun := fun f i => f.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq (f : V) (x) (hx : x ∈ B) :
      ((s : ℚ) - B.card) * f.val x = ∑ y ∈ Bᶜ, f.val y := by
    have hs : (s : ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt small).ne'
    have same (y) (hy : y ∈ B) : f.val y = f.val x :=
      mul_left_cancel₀ hs ((f.property y hy).trans (f.property x hx).symm)
    have total := f.property x hx
    rw [← sum_add_sum_compl B, sum_congr rfl same,sum_const,nsmul_eq_mul] at total
    rw [sub_mul,total,add_sub_cancel_left]
  have inj : Function.Injective R := by
    intro f g h
    have agree (i) (hi : i ∈ Bᶜ) : f.val i = g.val i := congrFun h ⟨i,hi⟩
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ B
    · have ne : (s : ℚ) - B.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast small.ne')
      apply mul_left_cancel₀ ne
      rw [eq f i hi,eq g i hi]
      exact sum_congr rfl agree
    · exact agree i (mem_compl.mpr hi)
  refine ⟨V,?_,fun _ => Iff.rfl⟩
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_pi,Fintype.card_coe,card_compl,Fintype.card_fin] at h

/-- From the image of u, either omit some member of B or cause
a collision in at most n−|B| letters. -/
lemma avoid_or_drop (δ : Aut n k) (u : List (Fin k)) (B : Finset (Fin n))
    (small : B.card < rank δ u) (avoid : ∃ v, ¬ B ⊆ univ.image (act δ (u ++ v))) :
    ∃ w : List (Fin k), w.length ≤ n - B.card ∧
      (¬ B ⊆ univ.image (act δ (u ++ w)) ∨ rank δ (u ++ w) < rank δ u) := by
  classical
  obtain ⟨F,push,nil,step⟩ := weights δ
  obtain ⟨V,dim,law⟩ := flat_space B (rank δ u) small
  let S := univ.image (act δ u)
  let f : Fin n → ℚ := fun x => if x ∈ S then 1 else 0
  have total (v) : ∑ y, F v f y = (rank δ u : ℚ) := by
    simp only [push,sum_fiberwise]
    change (∑ x, if x ∈ S then (1:ℚ) else 0) = S.card
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  have nonzero : (rank δ u : ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt small).ne'
  have ne : f ≠ 0 := by
    intro h
    apply nonzero
    rw [← total [],h,map_zero]
    simp
  let U := Submodule.span ℚ {f}
  have span : finrank ℚ U = 1 := finrank_span_singleton ne
  have cap : rank δ u ≤ n := card_image_le.trans_eq (card_fin _)
  have supp : ∀ x, x ∉ univ.image (act δ u) → f x = 0 := fun x h => if_neg h
  by_contra fail
  have good (w : List (Fin k)) (hw : w.length ≤ n - B.card) : F w f ∈ V := by
    have sub : B ⊆ univ.image (act δ (u ++ w)) :=
      Classical.byContradiction fun h => fail ⟨w,hw,Or.inl h⟩
    have ge : rank δ u ≤ rank δ (u ++ w) := le_of_not_gt fun h => fail ⟨w,hw,Or.inr h⟩
    unfold rank at ge
    rw [sets] at ge sub
    have inj := injOn_of_card_image_eq (le_antisymm card_image_le ge)
    apply (law _).mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
    rw [total,(push_single δ F push u w f supp inj _).1 y hy rfl]
    rw [show f y = 1 from if_pos hy,mul_one]
  have holds (g) (hg : g ∈ U) (w : List (Fin k)) (hw : w.length ≤ n - B.card) : F w g ∈ V := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
    rw [map_smul]
    exact V.smul_mem _ (good w hw)
  apply horizon F nil step V U V (n - B.card - 1) (by omega)
  · exact fun g hg w hw => holds g hg w (by omega)
  · exact fun g hg w hw => holds g hg w (by omega)
  obtain ⟨v,hv⟩ := avoid
  obtain ⟨x,hx,miss⟩ := not_subset.mp hv
  rw [sets] at miss
  refine ⟨f,Submodule.mem_span_singleton_self _,v,fun h => nonzero ?_⟩
  have z : F v f x = 0 := by
    rw [push]
    exact sum_eq_zero fun y hy => supp y fun m =>
      miss (mem_image.mpr ⟨y,m,(mem_filter.mp hy).2⟩)
  have he := (law _).mp h x hx
  rw [z,mul_zero,total] at he
  exact he.symm

/-- If every part has at least three points and n = 3r+e, at most e
parts have more than three. Together they contain at most 4e states. -/
lemma triple_region (δ : Aut n k) (m : List (Fin k))
    (above : 3 * rank δ m < n)
    (large : ∀ y ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = y).card) :
    ∃ B : Finset (Fin n), B.card < 3 * rank δ m ∧ n - B.card ≤ 4 * (n - 3 * rank δ m) ∧
      ∀ v : List (Fin k), (∀ y ∈ univ.image (act δ m),
        3 ≤ ((univ.image (act δ v)).filter fun x => act δ m x = y).card) →
        B ⊆ univ.image (act δ v) := by
  let R := univ.image (act δ m)
  let f (y) := (univ.filter fun x => act δ m x = y).card
  let B := univ.filter fun x => f (act δ m x) = 3
  let g (y) := (B.filter fun x => act δ m x = y).card
  have sf : ∑ y ∈ R, f y = n :=
    (card_eq_sum_card_image (act δ m) univ).symm.trans (card_fin _)
  have sg : ∑ y ∈ R, g y = B.card :=
    (card_eq_sum_card_fiberwise (f := act δ m) (t := R) (s := B)
      (fun _ _ => mem_image_of_mem _ (mem_univ _))).symm
  have eg (y) : g y = if f y = 3 then 3 else 0 := by
    unfold g B
    rw [filter_filter]
    by_cases eq : f y = 3
    · rw [if_pos eq,show (univ.filter fun x => f (act δ m x) = 3 ∧ act δ m x = y) =
          (univ.filter fun x => act δ m x = y) from
        filter_congr fun x _ => ⟨And.right,fun h => ⟨h.symm ▸ eq,h⟩⟩]
      exact eq
    · rw [if_neg eq]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,e,h⟩ := mem_filter.mp hx
      exact eq (h ▸ e)
  have equal : R.card = rank δ m := rfl
  have count : 12 * rank δ m ≤ B.card + 3 * n := by
    have h : (∑ _y ∈ R, 12 : ℕ) ≤ ∑ y ∈ R, (g y + 3 * f y) := by
      apply sum_le_sum
      intro y hy
      have low : 3 ≤ f y := large y hy
      rw [eg]
      split <;> omega
    rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sg,sf,equal,Nat.mul_comm] at h
    exact h
  have lt : B.card < 3 * rank δ m := by
    have some : ∃ y ∈ R, f y ≠ 3 := by
      by_contra! all
      have eq : (∑ y ∈ R, f y) = ∑ _y ∈ R, (3:ℕ) := sum_congr rfl all
      rw [sf,sum_const,smul_eq_mul,equal] at eq
      omega
    obtain ⟨z,hz,ne⟩ := some
    have h : (∑ y ∈ R, g y) < ∑ _y ∈ R, (3:ℕ) := by
      refine sum_lt_sum (fun y _ => ?_) ⟨z,hz,?_⟩
      · rw [eg]; split <;> omega
      · rw [eg,if_neg ne]; omega
    rw [sg,sum_const,smul_eq_mul,equal,Nat.mul_comm] at h
    exact h
  refine ⟨B,lt,by omega,?_⟩
  intro v good x hx
  have fx : (univ.filter fun t => act δ m t = act δ m x).card = 3 := (mem_filter.mp hx).2
  have eq : ((univ.image (act δ v)).filter fun t => act δ m t = act δ m x) =
      univ.filter fun t => act δ m t = act δ m x := by
    apply eq_of_subset_of_card_le
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
    · exact fx.le.trans (good _ (mem_image_of_mem _ (mem_univ _)))
  have mem : x ∈ univ.filter (fun t => act δ m t = act δ m x) :=
    mem_filter.mpr ⟨mem_univ x,rfl⟩
  rw [← eq] at mem
  exact (mem_filter.mp mem).1

/-- While the image is still large, avoid a member of B or drop the
rank. Once the image has size below 3r a test is automatic. -/
lemma find_within (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (B : Finset (Fin n)) (small : B.card < 3 * rank δ m)
    (avoid : ∃ z, ¬ B ⊆ univ.image (act δ z))
    (covers : ∀ v : List (Fin k), (∀ y ∈ univ.image (act δ m),
        3 ≤ ((univ.image (act δ v)).filter fun x => act δ m x = y).card) →
        B ⊆ univ.image (act δ v))
    (d : ℕ) (u : List (Fin k)) (cap : rank δ u < 3 * rank δ m + d) :
    ∃ v : List (Fin k), v.length ≤ u.length + d * (n - B.card) ∧
      ∃ y ∈ univ.image (act δ m), ((univ.image (act δ v)).filter fun x => act δ m x = y).card ≤ 2 := by
  by_contra! bad
  have aux (t : ℕ) (i : List (Fin k))
      (len : i.length + t * (n - B.card) ≤ u.length + d * (n - B.card))
      (hi : rank δ i < 3 * rank δ m + t) : False := by
    induction t generalizing i with
    | zero =>
      obtain ⟨y,hy,low⟩ := pigeon δ m i hm hi
      exact low.not_gt (bad i (by omega) y hy)
    | succ t ih =>
      have large : 3 * rank δ m ≤ rank δ i := by
        by_contra! lt
        obtain ⟨y,hy,low⟩ := pigeon δ m i hm lt
        exact low.not_gt (bad i (by omega) y hy)
      have av : ∃ z, ¬ B ⊆ univ.image (act δ (i ++ z)) := by
        obtain ⟨z,hz⟩ := avoid
        refine ⟨z,fun h => hz ?_⟩
        rw [sets] at h
        exact h.trans (image_subset_image (subset_univ _))
      obtain ⟨w,hw,action⟩ := avoid_or_drop δ i B (small.trans_le large) av
      rw [Nat.succ_mul] at len
      have paid : (i ++ w).length + t * (n - B.card) ≤ u.length + d * (n - B.card) := by
        rw [List.length_append]
        omega
      have sub := covers (i ++ w) (bad _ (by omega))
      have drop := action.resolve_left (not_not.mpr sub)
      exact ih (i ++ w) paid (by omega)
  exact aux d u le_rfl cap

/-- For n=3r+e with 0<e<r, a test costs at most 1+4e². Starting
from any singular letter saves the first avoidance search. -/
lemma near_test (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (above : 3 * rank δ m < n) (below : n < 4 * rank δ m) :
    ∃ v : List (Fin k), v.length ≤ 1 + 4 * (n - 3 * rank δ m)^2 ∧
      ∃ y ∈ univ.image (act δ m), ((univ.image (act δ v)).filter fun x => act δ m x = y).card ≤ 2 := by
  by_cases large : ∀ y ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = y).card
  · obtain ⟨B,small,size,covers⟩ := triple_region δ m above large
    have hit := all_hit hm hc
    have av : ∃ z, ¬ B ⊆ univ.image (act δ z) := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
      let T := univ.filter fun y => act δ m y = act δ m x
      have low : 3 ≤ T.card := large _ (mem_image_of_mem _ (mem_univ _))
      obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset (Fin n)).card < T.card by rw [card_singleton]; omega)
      obtain ⟨z,hz,there⟩ := hit y
      refine ⟨z,fun h => ne (mem_singleton.mpr ?_)⟩
      have inj : Set.InjOn (act δ m) ↑(univ.image (act δ z)) := by
        apply injOn_of_card_image_eq
        rw [← sets,fixed_image hm z m rfl]
        exact hz.symm
      exact inj there (h hx) (mem_filter.mp hy).2
    obtain ⟨a,ha⟩ := has_drop δ m (by omega)
    obtain ⟨v,len,test⟩ := find_within δ m hm B small av covers (n - 3 * rank δ m) [a] (by omega)
    refine ⟨v,len.trans ?_,test⟩
    change 1 + _ ≤ _
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ size).trans_eq (by ring)) _
  push Not at large
  obtain ⟨y,hy,lo⟩ := large
  refine ⟨[],Nat.zero_le _,y,hy,?_⟩
  rw [show univ.image (act δ []) = univ from image_id]
  exact Nat.le_of_lt_succ lo

/-- A test of length L+1 costs at most 2d+L+1 per subsequent
drop at defect d. Stop charging the linear term at a threshold h.
The cap n+L pays for the added cost of the test. -/
lemma pay_test (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (pos : 1 ≤ rank δ m) (lt : rank δ m < n)
    (v : List (Fin k)) (test : ∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2)
    (L h : ℕ) (length : v.length ≤ 1 + L)
    (low : rank δ m ≤ h) (high : h ≤ n - rank δ m)
    (budget : (n - rank δ m - 1) * L ≤ (n - rank δ m - h) * (h - rank δ m)) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  have step (u) (hu : rank δ m < rank δ u) : ∃ w,
      rank δ (u ++ w) < rank δ u ∧
      w.length ≤ 2 * (n - rank δ u) + L + 1 ∧ w.length ≤ n + L := by
    obtain ⟨w,drop,cost⟩ := short_extension δ m hm hc (all_hit hm hc) v test u hu
    exact ⟨w,drop,by omega,by omega⟩
  have early (d : ℕ) (a : 1 ≤ d) (b : d ≤ h) :
      ∃ u, rank δ u + d ≤ n ∧ u.length ≤ d^2 + (d-1)*L := by
    induction d,a using Nat.le_induction with
    | base =>
      obtain ⟨x,hx⟩ := has_drop δ m lt
      exact ⟨[x],by omega,by simp⟩
    | succ d hd ih =>
      obtain ⟨u,hu,len⟩ := ih (by omega)
      by_cases done : rank δ u + (d+1) ≤ n
      · exact ⟨u,done,len.trans (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul_right _ (by omega)))⟩
      obtain ⟨w,hw,cost,_⟩ := step u (by omega)
      refine ⟨u ++ w,by omega,?_⟩
      rw [List.length_append,Nat.succ_sub_one]
      have hcost : w.length ≤ 2*d + L + 1 := by omega
      have he := congrArg (fun i => i * L) (Nat.sub_add_cancel hd)
      nlinarith only [he,len,hcost]
  have late (t : ℕ) (b : h + t ≤ n - rank δ m) :
      ∃ u, rank δ u + (h + t) ≤ n ∧ u.length ≤ h^2 + (h-1)*L + t*(n+L) := by
    induction t with
    | zero => simpa only [Nat.add_zero,Nat.zero_mul] using early h (by omega) le_rfl
    | succ t ih =>
      obtain ⟨u,hu,len⟩ := ih (by omega)
      by_cases done : rank δ u + (h + (t+1)) ≤ n
      · exact ⟨u,done,by rw [Nat.succ_mul]; omega⟩
      obtain ⟨w,hw,_,cost⟩ := step u (by omega)
      exact ⟨u ++ w,by omega,by rw [List.length_append,Nat.succ_mul]; omega⟩
  obtain ⟨u,hu,len⟩ := late (n - rank δ m - h) (by omega)
  have le := hm u
  refine ⟨u,by omega,len.trans ?_⟩
  let t := n - rank δ m - h
  have sub : n - rank δ m - 1 = (h - 1) + t := by unfold t; omega
  have first : n - rank δ m = h + t := by unfold t; omega
  have second : n + (h - rank δ m) = h + t + h := by omega
  rw [sub,add_mul] at budget
  change h^2 + (h-1)*L + t*(n+L) ≤ _
  rw [first]
  have eq := congrArg (fun i => t * i) second
  change (h-1)*L + t*L ≤ t*(h - rank δ m) at budget
  nlinarith only [budget,eq]

/-- The near-third range now includes an unbounded excess over 3r. -/
theorem near_third_bound (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (above : 3 * rank δ m < n)
    (small : 32 * (n - 3 * rank δ m)^2 ≤ rank δ m) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  let e := n - 3 * rank δ m
  have ep : 1 ≤ e := by unfold e; omega
  have size : n = 3 * rank δ m + e := by unfold e; omega
  change 32 * e^2 ≤ rank δ m at small
  have more : e < rank δ m := by nlinarith only [ep,small]
  obtain ⟨v,len,test⟩ := near_test δ m hm hc above (by omega)
  refine pay_test δ m hm hc (by omega) (by omega) v ⟨m,rfl,test⟩
    (4 * e^2) (n/2) len (by omega) (by omega) ?_
  have a : 2 * (n - rank δ m - n/2) ≥ rank δ m + e := by omega
  have b : 2 * (n/2 - rank δ m) ≥ rank δ m := by omega
  have c : n - rank δ m - 1 ≤ 2 * (rank δ m + e) := by omega
  have h := Nat.mul_le_mul a b
  have d := Nat.mul_le_mul c small
  nlinarith only [h,d]

private lemma full (δ : Aut n k) : rank δ [] = n :=
  (congrArg Finset.card (show univ.image (act δ []) = univ from image_id)).trans (card_fin _)

/-- Quadratic length follows as soon as one minimum kernel has a part
occupied in at most two places after at most one letter. -/
theorem one_letter (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (v : List (Fin k)) (short : v.length ≤ 1)
    (part : ∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  have aux (q : ℕ) (u : List (Fin k)) (e : rank δ u = q)
      (len : u.length ≤ (n - rank δ u)^2) :
      ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
    induction q using Nat.strongRecOn generalizing u with
    | ind q ih =>
      by_cases done : rank δ u = rank δ m
      · exact ⟨u,done,done ▸ len⟩
      have more := lt_of_le_of_ne (hm u) (Ne.symm done)
      obtain ⟨w,drop,cost⟩ := short_extension δ m hm hc hit v part u more
      have cap : rank δ u ≤ n := card_image_le.trans_eq (card_fin _)
      refine ih _ (drop.trans_eq e) (u ++ w) rfl ?_
      rw [List.length_append]
      exact pay_step cap drop len (by omega)
  exact aux _ [] rfl (Nat.zero_le _)

/-- For a strongly connected automaton with minimum rank r, the
quadratic bound holds for n ≤ 3r. No stable kernel is assumed. -/
theorem third_rank_bound (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (bound : n ≤ 3 * rank δ m) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  by_cases ge : n ≤ rank δ m
  · exact ⟨[],(full δ).trans (le_antisymm ge ((hm []).trans_eq (full δ))),Nat.zero_le _⟩
  obtain ⟨a,ha⟩ := has_drop δ m (by omega)
  have hit := all_hit hm hc
  exact one_letter δ m hm hc hit [a] le_rfl ⟨m,rfl,pigeon δ m [a] hm (by omega)⟩

private lemma min_inj {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ v, rank δ m ≤ rank δ v) {i : List (Fin k)}
    (hi : rank δ i = rank δ m) (v : List (Fin k)) :
    Set.InjOn (act δ v) ↑(univ.image (act δ i)) := by
  apply injOn_of_card_image_eq
  rw [← sets]
  exact le_antisymm (by rw [sets]; exact card_image_le) (hi.le.trans (hm (i ++ v)))

private lemma cover_image {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ v, rank δ m ≤ rank δ v)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    {u : List (Fin k)} {x : Fin n} (hx : x ∈ univ.image (act δ u)) :
    ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i) ∧
      univ.image (act δ i) ⊆ univ.image (act δ u) := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,hy⟩ := hit y
  refine ⟨i ++ u,?_,?_⟩
  · apply le_antisymm _ (hm _)
    unfold rank
    rw [sets]
    exact card_image_le.trans_eq hi
  · rw [sets]
    exact ⟨mem_image_of_mem _ hy,image_subset_image (subset_univ _)⟩

/-- In a reduced automaton two minimum images cannot differ by one
exchange. Every minimum map must match the two exchanged states, as
it acts injectively on both images with the same range. -/
private lemma no_exchange {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ v, rank δ m ≤ rank δ v) (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y))
    {i j : List (Fin k)} (hi : rank δ i = rank δ m) (hj : rank δ j = rank δ m)
    {x : Fin n} (hx : x ∈ univ.image (act δ i)) (miss : x ∉ univ.image (act δ j))
    (incl : ∀ p ∈ univ.image (act δ i), p ≠ x → p ∈ univ.image (act δ j)) : False := by
  let A := univ.image (act δ i)
  let B := univ.image (act δ j)
  have size : A.card = B.card := hi.trans hj.symm
  have smaller : (A.erase x).card < B.card := (card_erase_lt_of_mem hx).trans_eq size
  obtain ⟨y,hy,missy⟩ := exists_mem_notMem_of_card_lt_card smaller
  have ins : insert y (A.erase x) = B := by
    apply eq_of_subset_of_card_le
    · refine insert_subset hy fun p hp => incl p (mem_erase.mp hp).2 (mem_erase.mp hp).1
    · rw [card_insert_of_notMem missy,card_erase_add_one hx,size]
  apply miss
  suffices x = y by exact this.symm ▸ hy
  apply sep
  intro v hv
  have mem : act δ v x ∈ B.image (act δ v) := by
    unfold B
    rw [← sets,fixed_image hm _ _ hv]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨z,hz,he⟩ := mem_image.mp mem
  rw [← ins,mem_insert] at hz
  rcases hz with rfl|hz
  · exact he.symm
  · exact ((mem_erase.mp hz).1 (min_inj hm hi v (mem_erase.mp hz).2 hx he)).elim

private lemma gap {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ v, rank δ m ≤ rank δ v)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y)) (u : List (Fin k)) : rank δ u ≠ rank δ m + 1 := by
  intro eq
  let B := univ.image (act δ (m ++ u))
  have lt : B.card < (univ.image (act δ u)).card := by
    change rank δ (m ++ u) < rank δ u
    rw [minimal hm,eq]
    exact Nat.lt_succ_self _
  obtain ⟨x,hx,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨i,hi,hix,sub⟩ := cover_image hm hit hx
  have all : insert x B = univ.image (act δ u) := by
    apply eq_of_subset_of_card_le
    · apply insert_subset hx
      unfold B
      rw [sets]
      exact image_subset_image (subset_univ _)
    · rw [card_insert_of_notMem miss]
      change rank δ u ≤ rank δ (m ++ u) + 1
      rw [minimal hm,eq]
  refine no_exchange hm sep hi (minimal hm u) hix miss fun p hp ne => ?_
  have mem := sub hp
  rw [← all] at mem
  exact (mem_insert.mp mem).resolve_left ne

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88d91767b0d2ee4d7b7f8855c5d4beb9c12a5364/reductions/sync-rank-conjecture.R2.H2.R1.lean
-- Adapted from @remuonageru's prj_period, now for any invariant set mapped onto itself.
private lemma period_on (δ : Aut n k) (a : Fin k) (S : Finset (Fin n))
    (onto : S.image (act δ [a]) = S) :
    ∃ l : ℕ, ∀ p ∈ S, act δ (List.replicate (l+1) a) p = p := by
  let f := fun i : ℕ => act δ (List.replicate i a)
  obtain ⟨i,j,lt,eq⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_lt lt
  have cancel (t : ℕ) (e : ∀ p ∈ S, f (l+1+t) p = f t p) :
      ∀ p ∈ S, f (l+1) p = p := by
    induction t with
    | zero => exact e
    | succ t ih =>
      apply ih
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (show p ∈ S.image (act δ [a]) by rwa [onto])
      exact e q hq
  refine ⟨l, cancel i ?_⟩
  rw [show l+1+i = j by omega,eq]
  exact fun _ _ => rfl

/-- Follow the images of powers of a defect-one letter down to the
last strict inclusion. The next image is permuted, and the preceding
one differs by a single state. A positive power therefore exchanges
one state in a minimum image containing that last transient state. -/
private lemma no_single {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ v, rank δ m ≤ rank δ v)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y)) (a : Fin k) : rank δ [a] + 1 ≠ n := by
  intro ha
  let f := act δ [a]
  have aux (q : ℕ) (u : List (Fin k)) (x : Fin n) (size : rank δ u = q)
      (extra : x ∉ univ.image (act δ (u ++ [a])))
      (incl : insert x (univ.image (act δ (u ++ [a]))) = univ.image (act δ u)) : False := by
    induction q using Nat.strongRecOn generalizing u x with
    | ind q ih =>
      let S := univ.image (act δ (u ++ [a]))
      have eq : insert (f x) (S.image f) = S := by
        calc
          _ = (insert x S).image f := (image_insert _ _ _).symm
          _ = S := by rw [show insert x S = _ from incl]; exact (sets δ u [a]).symm
      by_cases more : f x ∉ S.image f
      · have lt : rank δ (u ++ [a]) < rank δ u := by
          change S.card < (univ.image (act δ u)).card
          rw [← incl,card_insert_of_notMem extra]
          exact Nat.lt_succ_self _
        refine ih _ (lt.trans_eq size) (u ++ [a]) (f x) rfl ?_ ?_ <;> rw [sets δ (u ++ [a])]
        · exact more
        · exact eq
      push Not at more
      rw [insert_eq_of_mem more] at eq
      obtain ⟨l,fix⟩ := period_on δ a S eq
      let w := List.replicate (l+1) a
      have stays (p) (hp : p ∈ univ.image (act δ u)) : act δ w p ∈ S := by
        have mem : f p ∈ S := by
          unfold S
          rw [sets]
          exact mem_image_of_mem _ hp
        have stable (d : ℕ) (y) (hy : y ∈ S) : act δ (List.replicate d a) y ∈ S := by
          induction d generalizing y with
          | zero => exact hy
          | succ d ih =>
            exact ih (f y) (show f y ∈ S by rw [← eq]; exact mem_image_of_mem _ hy)
        exact stable l _ mem
      have hx : x ∈ univ.image (act δ u) := incl ▸ mem_insert_self _ _
      obtain ⟨i,hi,hix,sub⟩ := cover_image hm hit hx
      have hj : rank δ (i ++ w) = rank δ m := by
        apply le_antisymm _ (hm _)
        unfold rank
        rw [sets]
        exact card_image_le.trans_eq hi
      refine no_exchange hm sep hi hj hix ?_ ?_
      · rw [sets]
        intro mem
        obtain ⟨p,hp,hpx⟩ := mem_image.mp mem
        exact extra (hpx ▸ stays p (sub hp))
      · intro p hp ne
        have mem := sub hp
        rw [← incl] at mem
        rw [sets]
        exact mem_image.mpr ⟨p,hp,fix p ((mem_insert.mp mem).resolve_left ne)⟩
  have lt : (univ.image (act δ [a])).card < (univ : Finset (Fin n)).card := by
    rw [card_fin]
    exact (Nat.lt_succ_self _).trans_eq ha
  obtain ⟨x,_,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  refine aux _ [] x rfl miss ?_
  change insert x (univ.image (act δ [a])) = univ.image id
  rw [image_id]
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_insert_of_notMem miss,card_fin]
  exact ha.ge

/-- If a test of size at most 3r fails, it meets every kernel of
minimum rank in exactly three points per part. -/
private lemma triples {δ : Aut n k} {m v : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (large : ¬ (∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2))
    (size : rank δ v ≤ 3 * rank δ m) {s : List (Fin k)} (hs : rank δ s = rank δ m)
    (p : Fin n) :
    ((univ.image (act δ v)).filter fun x => act δ s x = act δ s p).card = 3 := by
  let S := univ.image (act δ v)
  let R := univ.image (act δ s)
  let f (y : Fin n) := (S.filter fun x => act δ s x = y).card
  have onto : S.image (act δ s) = R := by rw [← sets]; exact fixed_image hm v s hs
  have total : S.card = ∑ y ∈ R, f y := by
    rw [show R = _ from onto.symm]
    exact card_eq_sum_card_image _ _
  have lo (y) (hy : y ∈ R) : 3 ≤ f y :=
    Nat.lt_of_not_ge fun h => large ⟨s,hs,y,hy,h⟩
  have mem : act δ s p ∈ R := mem_image_of_mem _ (mem_univ _)
  refine le_antisymm ?_ (lo _ mem)
  by_contra! more
  have lt : (∑ _y ∈ R, 3 : ℕ) < ∑ y ∈ R, f y :=
    sum_lt_sum lo ⟨act δ s p,mem,more⟩
  rw [← total,sum_const,smul_eq_mul,Nat.mul_comm] at lt
  change 3 * rank δ s < rank δ v at lt
  rw [hs] at lt
  exact size.not_gt lt

/-- In a reduced automaton of size 3r+2, two such images missing
the same point must be equal. Compare fibers after restoring the
other missing point in each image. -/
private lemma same_hole {δ : Aut n k} {m u v : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y))
    (size : n = 3 * rank δ m + 2)
    (hu : ¬ (∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ u)).filter fun x => act δ s x = y).card ≤ 2)) (hv : ¬ (∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2))
    (su : rank δ u = 3 * rank δ m) (sv : rank δ v = 3 * rank δ m)
    {x : Fin n} (mu : x ∉ univ.image (act δ u)) (mv : x ∉ univ.image (act δ v)) :
    univ.image (act δ u) = univ.image (act δ v) := by
  let R := univ.erase x
  have fill {w : List (Fin k)} (sw : rank δ w = 3 * rank δ m)
      (mw : x ∉ univ.image (act δ w)) :
      ∃ y, y ∉ univ.image (act δ w) ∧ insert y (univ.image (act δ w)) = R := by
    let S := univ.image (act δ w)
    have sub : S ⊆ R := fun p hp => mem_erase.mpr ⟨fun h => mw (h ▸ hp),mem_univ _⟩
    have card : R.card = S.card + 1 := by
      unfold R
      rw [card_erase_of_mem (mem_univ _),card_fin]
      change n - 1 = rank δ w + 1
      omega
    obtain ⟨y,hy,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < R.card by omega)
    refine ⟨y,miss,eq_of_subset_of_card_le (insert_subset hy sub) ?_⟩
    rw [card_insert_of_notMem miss,card]
  obtain ⟨y,my,ey⟩ := fill su mu
  obtain ⟨z,mz,ez⟩ := fill sv mv
  have eq : y = z := by
    apply sep
    intro s hs
    by_contra ne
    have count := congrArg (fun A : Finset (Fin n) =>
      (A.filter fun p => act δ s p = act δ s y).card) (ey.trans ez.symm)
    rw [filter_insert,if_pos rfl,filter_insert,if_neg (Ne.symm ne),
      card_insert_of_notMem (fun h => my (mem_filter.mp h).1),
      triples hm hu su.le hs y,triples hm hv sv.le hs y] at count
    omega
  subst z
  have e := congrArg (fun A : Finset (Fin n) => A.erase y) (ey.trans ez.symm)
  simpa only [erase_insert my,erase_insert mz] using e

/-- Starting with a singular letter, a test appears by length four.
Otherwise the first three images on a shortest route to a further
drop all have size 3r. Their complements are disjoint pairs, yet
each complement must meet the same pair collapsed by the letter. -/
private lemma four_test {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y))
    (size : n = 3 * rank δ m + 2) (pos : 2 ≤ rank δ m)
    (a : Fin k) (ha : rank δ [a] ≤ 3 * rank δ m) :
    ∃ v : List (Fin k), v.length ≤ 4 ∧ rank δ v ≤ 3 * rank δ m ∧ (∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2) := by
  classical
  by_contra fail
  let I := fun v => univ.image (act δ (a :: v))
  have small (v : List (Fin k)) : rank δ (a :: v) ≤ 3 * rank δ m := by
    change (univ.image (act δ ([a] ++ v))).card ≤ _
    rw [sets]
    exact card_image_le.trans ha
  have bad (v : List (Fin k)) (hv : v.length ≤ 3) : ¬ (∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ (a :: v))).filter fun x => act δ s x = y).card ≤ 2) :=
    fun h => fail ⟨a :: v,Nat.succ_le_succ hv,small v,h⟩
  have tight (v : List (Fin k)) (hv : v.length ≤ 3) : rank δ (a :: v) = 3 * rank δ m := by
    refine (small v).eq_or_lt.resolve_right fun lt => ?_
    exact bad v hv ⟨m,rfl,pigeon δ m (a :: v) hm lt⟩
  have few (u v w : List (Fin k)) (hu : u.length ≤ 2) (hv : v.length ≤ 2)
      (hw : w.length ≤ 2) : I u = I v ∨ I u = I w ∨ I v = I w := by
    have lt : (univ.image (act δ [a])).card < (univ : Finset (Fin n)).card := by
      rw [card_fin]
      exact lt_of_le_of_lt ha (by omega)
    obtain ⟨x,_,y,_,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt lt
    have misses (s : List (Fin k)) (hs : s.length ≤ 2) : x ∉ I s ∨ y ∉ I s := by
      by_contra! h
      apply ne
      have inj : Set.InjOn (act δ [a]) ↑(I s) := by
        apply injOn_of_card_image_eq
        unfold I
        rw [← sets,List.cons_append]
        exact (tight (s ++ [a]) (by simp; omega)).trans (tight s (by omega)).symm
      exact inj h.1 h.2 eq
    have same (s t : List (Fin k)) (hs : s.length ≤ 2) (ht : t.length ≤ 2) (p)
        (ms : p ∉ I s) (mt : p ∉ I t) : I s = I t :=
      same_hole hm sep size (bad s (by omega)) (bad t (by omega))
        (tight s (by omega)) (tight t (by omega)) ms mt
    rcases misses u hu with hx|hy
    · rcases misses v hv with hx'|hy'
      · exact Or.inl (same u v hu hv x hx hx')
      rcases misses w hw with hx''|hy''
      · exact Or.inr (Or.inl (same u w hu hw x hx hx''))
      · exact Or.inr (Or.inr (same v w hv hw y hy' hy''))
    · rcases misses v hv with hx'|hy'
      · rcases misses w hw with hx''|hy''
        · exact Or.inr (Or.inr (same v w hv hw x hx' hx''))
        · exact Or.inr (Or.inl (same u w hu hw y hy hy''))
      exact Or.inl (same u v hu hv y hy hy')
  have ex : ∃ d : ℕ, ∃ v : List (Fin k), v.length = d ∧ rank δ (a :: v) < 3 * rank δ m := by
    refine ⟨_,m,rfl,?_⟩
    change (univ.image (act δ ([a] ++ m))).card < _
    rw [fixed_image hm _ _ rfl]
    change rank δ m < _
    omega
  obtain ⟨v,hv,drop⟩ := Nat.find_spec ex
  have long : 3 < v.length := lt_of_not_ge fun h => drop.ne (tight v h)
  have cut (s t l : List (Fin k)) (e : t ++ l = v) (short : s.length < t.length)
      (eq : I s = I t) : False := by
    have early : (s ++ l).length < Nat.find ex := by
      rw [← hv,← e,List.length_append,List.length_append]
      omega
    apply Nat.find_min ex early
    refine ⟨s ++ l,rfl,?_⟩
    have same : I (s ++ l) = I (t ++ l) := by
      change univ.image (act δ ((a :: s) ++ l)) = univ.image (act δ ((a :: t) ++ l))
      rw [sets,sets]
      exact congrArg (fun A : Finset (Fin n) => A.image (act δ l)) eq
    change (I (s ++ l)).card < _
    rwa [same,e]
  match v with
  | [] => simp at long
  | [_] => simp at long
  | b :: c :: l =>
    rcases few [] [b] [b,c] (by simp) (by simp) (by simp) with eq|eq|eq
    · exact cut [] [b] (c :: l) rfl (by simp) eq
    · exact cut [] [b,c] l rfl (by simp) eq
    · exact cut [b] [b,c] l rfl (by simp) eq

/-- Charge 2d+4 at defect d until only three excess states remain.
Two further extensions suffice, each charged at most n+3. -/
private lemma last_two {δ : Aut n k} {m v : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ i, act δ i x = y)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y)) (size : n = 3 * rank δ m + 2) (pos : 2 ≤ rank δ m)
    (len : v.length ≤ 4) (cap : rank δ v ≤ 3 * rank δ m) (test : (∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
      ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2)) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  have step (u : List (Fin k)) (h : rank δ m < rank δ u) :
      ∃ w, rank δ (u ++ w) < rank δ u ∧
        w.length ≤ 2 * (n - rank δ u) + 4 ∧ w.length ≤ n + 3 := by
    obtain ⟨w,drop,cost⟩ := short_extension δ m hm hc hit v test u h
    exact ⟨w,drop,by omega,by omega⟩
  have early (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 2 * rank δ m - 1) :
      ∃ u, rank δ u + d ≤ n ∧ u.length + 6 ≤ d^2 + 3*d := by
    induction d,lo using Nat.le_induction with
    | base => exact ⟨v,by omega,by norm_num; omega⟩
    | succ d lo ih =>
      obtain ⟨u,hu,lu⟩ := ih (by omega)
      by_cases far : rank δ u + (d + 1) ≤ n
      · exact ⟨u,far,by nlinarith⟩
      obtain ⟨w,drop,cost,_⟩ := step u (by omega)
      refine ⟨u ++ w,by omega,?_⟩
      rw [List.length_append]
      have upper : w.length ≤ 2*d+4 := by omega
      nlinarith
  obtain ⟨u,hu,lu⟩ := early (2 * rank δ m - 1) (by omega) le_rfl
  have pay : u.length + 2 * (n + 3) ≤ (n - rank δ m)^2 := by
    have h : 2 * rank δ m - 1 + 1 = 2 * rank δ m := by omega
    have k : n - rank δ m = (2 * rank δ m - 1) + 3 := by omega
    rw [k]
    nlinarith only [lu,h,size]
  by_cases done : rank δ u = rank δ m
  · exact ⟨u,done,by omega⟩
  obtain ⟨w,hw,_,lw⟩ := step u (lt_of_le_of_ne (hm u) (Ne.symm done))
  by_cases end1 : rank δ (u ++ w) = rank δ m
  · exact ⟨u ++ w,end1,by rw [List.length_append]; omega⟩
  obtain ⟨t,ht,_,lt⟩ := step (u ++ w) (lt_of_le_of_ne (hm _) (Ne.symm end1))
  refine ⟨(u ++ w) ++ t,?_,by rw [List.length_append,List.length_append]; omega⟩
  have low := hm ((u ++ w) ++ t)
  have skip := gap hm hit sep ((u ++ w) ++ t)
  omega

private lemma separated_bound {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ i, act δ i x = y)
    (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y)) (bound : n ≤ 3 * rank δ m + 2) (pos : 2 ≤ rank δ m) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  by_cases small : n ≤ 3 * rank δ m
  · exact third_rank_bound δ m hm hc small
  have hit := all_hit hm hc
  obtain ⟨a,ha⟩ := has_drop δ m (by omega)
  have two := no_single hm hit sep a
  by_cases low : rank δ [a] < 3 * rank δ m
  · exact one_letter δ m hm hc hit [a] le_rfl ⟨m,rfl,pigeon δ m [a] hm low⟩
  have size : n = 3 * rank δ m + 2 := by omega
  obtain ⟨v,len,cap,test⟩ := four_test hm sep size pos a (by omega)
  exact last_two hm hc hit sep size pos len cap test

private lemma label_states (δ : Aut n k) (m : List (Fin k)) :
    ∃ p, ∃ g : Fin n → Fin p, Function.Surjective g ∧ (∀ x y, g x = g y ↔ ∀ v, rank δ v = rank δ m → act δ v x = act δ v y) := by
  classical
  let J := {v : List (Fin k) // rank δ v = rank δ m}
  let f (x : Fin n) (i : J) := act δ i.val x
  let T := univ.image f
  let h : Fin n → T := fun x => ⟨f x,mem_image_of_mem _ (mem_univ _)⟩
  let g := T.equivFin ∘ h
  refine ⟨T.card,g,?_,?_⟩
  · intro t
    obtain ⟨p,rfl⟩ := T.equivFin.surjective t
    obtain ⟨x,_,hx⟩ := mem_image.mp p.property
    exact ⟨x,congrArg T.equivFin (show h x = p from Subtype.ext hx)⟩
  · intro x y
    change T.equivFin (h x) = T.equivFin (h y) ↔ _
    rw [T.equivFin.injective.eq_iff,Subtype.ext_iff]
    change f x = f y ↔ _
    exact ⟨fun e v hv => congrFun e ⟨v,hv⟩,fun e => funext fun i => e i.val i.property⟩

variable {p : ℕ}

private lemma factor {δ : Aut n k} {m : List (Fin k)} {g : Fin n → Fin p}
    (hm : ∀ w, rank δ m ≤ rank δ w) (onto : Function.Surjective g) (lab : (∀ x y, g x = g y ↔ ∀ v, rank δ v = rank δ m → act δ v x = act δ v y)) :
    ∃ β : Aut p k, ∀ w x, act β w (g x) = g (act δ w x) := by
  let β : Aut p k := fun b a => g (δ (Function.surjInv onto b) a)
  have letter (x a) : β (g x) a = g (δ x a) := by
    apply (lab _ _).mpr
    intro v hv
    have minv : rank δ ([a] ++ v) = rank δ m :=
      (congrArg Finset.card (fixed_image hm [a] v hv)).trans hv
    exact (lab _ _).mp (Function.surjInv_eq onto (g x)) ([a] ++ v) minv
  refine ⟨β,fun w x => ?_⟩
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change act β w (β (g x) a) = g (act δ w (δ x a))
    rw [letter,ih]

private lemma factor_image {δ : Aut n k} {β : Aut p k} {g : Fin n → Fin p}
    (onto : Function.Surjective g) (comm : ∀ w x, act β w (g x) = g (act δ w x))
    (w : List (Fin k)) :
    univ.image (act β w) = (univ.image (act δ w)).image g := by
  ext y
  constructor
  · intro hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    obtain ⟨x,rfl⟩ := onto t
    rw [comm]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  · intro hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨g x,mem_univ _,comm w x⟩

/-- Every minimum image is faithfully represented in the quotient.
Each projected minimum word still attains the minimum there, so the
quotient has enough minimum words to separate all distinct labels. -/
private lemma factor_data {δ : Aut n k} {m : List (Fin k)} {β : Aut p k} {g : Fin n → Fin p}
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ i, act δ i x = y)
    (onto : Function.Surjective g) (lab : (∀ x y, g x = g y ↔ ∀ v, rank δ v = rank δ m → act δ v x = act δ v y))
    (comm : ∀ w x, act β w (g x) = g (act δ w x)) :
    rank β m = rank δ m ∧ (∀ w, rank β m ≤ rank β w) ∧
      (∀ x y, ∃ i, act β i x = y) ∧ (∀ x y, (∀ v, rank β v = rank β m → act β v x = act β v y) → x = y) := by
  have inj (v) (hv : rank δ v = rank δ m) : Set.InjOn g ↑(univ.image (act δ v)) :=
    fun x hx y hy e => min_inj hm hv m hx hy ((lab x y).mp e m rfl)
  have same (v) (hv : rank δ v = rank δ m) : rank β v = rank δ m := by
    unfold rank
    rw [factor_image onto comm,card_image_of_injOn (inj v hv)]
    exact hv
  refine ⟨same m rfl,?_,?_,?_⟩
  · intro v
    rw [same m rfl,← same (m ++ v) (minimal hm v)]
    unfold rank
    rw [sets]
    exact card_le_card (image_subset_image (subset_univ _))
  · intro x y
    obtain ⟨i,rfl⟩ := onto x
    obtain ⟨j,rfl⟩ := onto y
    obtain ⟨w,e⟩ := hc i j
    exact ⟨w,(comm w i).trans (congrArg g e)⟩
  · intro x y h
    obtain ⟨i,rfl⟩ := onto x
    obtain ⟨j,rfl⟩ := onto y
    refine (lab _ _).mpr fun v hv => inj v hv (mem_image_of_mem _ (mem_univ _))
      (mem_image_of_mem _ (mem_univ _)) ?_
    rw [← comm,← comm]
    exact h v ((same v hv).trans (same m rfl).symm)

private lemma single_count {g : Fin n → Fin p} (onto : Function.Surjective g) :
    2 * p ≤ n + (univ.filter fun t => (univ.filter fun x => g x = t).card ≤ 1).card := by
  let f (t) := (univ.filter fun x => g x = t).card
  have total : ∑ t, f t = n := by
    have h := card_eq_sum_card_image g univ
    rw [image_univ_of_surjective onto,card_fin] at h
    exact h.symm
  have lo (t : Fin p) (_ : t ∈ univ) : 2 ≤ f t + if f t ≤ 1 then 1 else 0 := by
    obtain ⟨x,hx⟩ := onto t
    have pos : 0 < f t := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    split <;> omega
  change 2 * p ≤ n + (univ.filter fun t => f t ≤ 1).card
  simpa [sum_add_distrib,total,Nat.mul_comm] using
    card_nsmul_le_sum univ (fun t => f t + if f t ≤ 1 then 1 else 0) 2 lo

private lemma factor_loss {δ : Aut n k} {β : Aut p k} {g : Fin n → Fin p}
    (onto : Function.Surjective g) (comm : ∀ w x, act β w (g x) = g (act δ w x))
    (u : List (Fin k)) : rank δ u ≤ rank β u + (n - p) := by
  let S := univ.image (act δ u)
  have sub : (S.image g)ᶜ ⊆ Sᶜ.image g := by
    intro t ht
    obtain ⟨x,rfl⟩ := onto t
    exact mem_image.mpr ⟨x,mem_compl.mpr fun hx =>
      mem_compl.mp ht (mem_image_of_mem _ hx),rfl⟩
  have le : (S.image g)ᶜ.card ≤ Sᶜ.card := (card_le_card sub).trans card_image_le
  rw [card_compl,card_compl,Fintype.card_fin,Fintype.card_fin] at le
  have cap : S.card ≤ n := card_image_le.trans_eq (card_fin _)
  unfold rank
  rw [factor_image onto comm]
  change S.card ≤ (S.image g).card + (n - p)
  omega

/-- Whenever a singleton class exists, a pair with the same label
can be merged in at most n-p steps. Travel in the quotient, where
only the nonsingleton labels can be interior vertices. -/
private lemma merge_pair {δ : Aut n k} {β : Aut p k} {g : Fin n → Fin p}
    (onto : Function.Surjective g) (comm : ∀ w x, act β w (g x) = g (act δ w x))
    (hc : ∀ x y, ∃ i, act β i x = y) (one : (univ.filter fun t => (univ.filter fun x => g x = t).card ≤ 1).Nonempty)
    {x y : Fin n} (eq : g x = g y) :
    ∃ w : List (Fin k), act δ w x = act δ w y ∧ w.length ≤ n - p := by
  obtain ⟨t,ht,w,hw,cost⟩ := bridge β hc {g x} _ (singleton_nonempty _) one
  rw [mem_singleton] at ht
  subst t
  have small := card_le_one.mp (mem_filter.mp hw).2
  rw [card_singleton] at cost
  have count := single_count onto
  exact ⟨w,small _ (mem_filter.mpr ⟨mem_univ _,(comm w x).symm⟩) _
    (mem_filter.mpr ⟨mem_univ _,by rw [eq,comm]⟩),by omega⟩

private lemma lift_min {δ : Aut n k} {β : Aut p k} {m : List (Fin k)} {g : Fin n → Fin p}
    (hm : ∀ v, rank δ m ≤ rank δ v)
    (onto : Function.Surjective g) (comm : ∀ w x, act β w (g x) = g (act δ w x))
    (hc : ∀ x y, ∃ i, act β i x = y) (one : (univ.filter fun t => (univ.filter fun x => g x = t).card ≤ 1).Nonempty)
    (same : rank β m = rank δ m)
    (short : ∃ u, rank β u = rank β m ∧ u.length ≤ (p - rank β m)^2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  have cost (d : ℕ) (u : List (Fin k)) (lo : rank β u ≤ rank δ m)
      (hi : rank δ u ≤ rank δ m + d) :
      ∃ w, rank δ w = rank δ m ∧ w.length ≤ u.length + d * (n-p) := by
    induction d generalizing u with
    | zero => exact ⟨u,le_antisymm hi (hm u),by omega⟩
    | succ d ih =>
      by_cases done : rank δ u = rank δ m
      · exact ⟨u,done,Nat.le_add_right _ _⟩
      have lt : ((univ.image (act δ u)).image g).card < (univ.image (act δ u)).card := by
        rw [← factor_image onto comm]
        exact lt_of_le_of_lt lo (lt_of_le_of_ne (hm u) (Ne.symm done))
      obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt lt
      obtain ⟨v,merge,len⟩ := merge_pair onto comm hc one eq
      have drop : rank δ (u ++ v) < rank δ u := by
        unfold rank
        rw [sets]
        refine lt_of_le_of_ne card_image_le fun e => ?_
        exact ne (injOn_of_card_image_eq e hx hy merge)
      have low : rank β (u ++ v) ≤ rank δ m := by
        unfold rank
        rw [sets]
        exact card_image_le.trans lo
      obtain ⟨w,hw,pay⟩ := ih (u ++ v) low (by omega)
      rw [List.length_append] at pay
      exact ⟨w,hw,by rw [Nat.succ_mul]; omega⟩
  obtain ⟨u,hu,lu⟩ := short
  rw [same] at hu lu
  have loss := factor_loss onto comm u
  obtain ⟨w,hw,lw⟩ := cost (n-p) u hu.le (by omega)
  have le : p ≤ n := by simpa using Fintype.card_le_of_surjective g onto
  have cap : rank δ m ≤ p := same.ge.trans (card_image_le.trans_eq (card_fin _))
  refine ⟨w,hw,?_⟩
  rw [show n - rank δ m = p - rank δ m + (n - p) by omega]
  nlinarith only [lu,lw,Nat.zero_le ((p - rank δ m) * (n - p))]

private lemma singular_factor {δ : Aut n k} {m : List (Fin k)} {β : Aut p k} {g : Fin n → Fin p}
    (lab : (∀ x y, g x = g y ↔ ∀ v, rank δ v = rank δ m → act δ v x = act δ v y)) (comm : ∀ w x, act β w (g x) = g (act δ w x))
    (hm : ∀ w, rank β m ≤ rank β w)
    (cross : ∃ a x y, act δ m x ≠ act δ m y ∧ act δ m (δ x a) = act δ m (δ y a)) :
    rank β m < p := by
  by_contra! ge
  have inj (w) : Set.InjOn (act β w) ↑(univ : Finset (Fin p)) := by
    apply injOn_of_card_image_eq
    refine le_antisymm card_image_le ?_
    rw [card_fin]
    exact ge.trans (hm w)
  obtain ⟨a,x,y,ne,eq⟩ := cross
  apply ne
  apply (lab x y).mp _ m rfl
  apply inj [a] (mem_univ _) (mem_univ _)
  rw [comm,comm]
  apply inj m (mem_univ _) (mem_univ _)
  rw [comm,comm]
  exact congrArg g eq

/-- In every remaining case all short tests fail, simultaneously for
all minimum kernels, and the near-third estimate must fail as well. -/
private lemma consequences {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ w, act δ w x = y)
    (pos : 2 ≤ rank δ m) (above : 3 * (rank δ m + 1) ≤ n)
    (fail : ¬ ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2) :
    rank δ m < 32 * (n - 3 * rank δ m)^2 ∧
      ∀ s, rank δ s = rank δ m → ∀ v : List (Fin k),
        (n - rank δ m - 1) * (v.length - 1) ≤
          (n - rank δ m - n/2) * (n/2 - rank δ m) →
        ∀ i ∈ univ.image (act δ s),
          3 ≤ ((univ.image (act δ v)).filter fun x => act δ s x = i).card := by
  refine ⟨lt_of_not_ge fun h => fail (near_third_bound δ m hm hc (by omega) h),?_⟩
  intro s hs v hv i hi
  by_contra! few
  apply fail
  exact pay_test δ m hm hc (by omega) (by omega) v ⟨s,hs,i,hi,by omega⟩
    (v.length-1) (n/2) (by omega) (by omega) (by omega) hv

/-- Apply the first hypothesis to a separated quotient even if its
number of states is below the present step's lower endpoint. -/
private lemma solve_separated (one : H1) {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ w, act δ w x = y)
    (pos : 2 ≤ rank δ m) (sep : (∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y)) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  by_cases above : 3 * (rank δ m + 1) ≤ n
  case neg => exact separated_bound hm hc sep (by omega) pos
  by_contra fail
  obtain ⟨outside,many⟩ := consequences hm hc pos above fail
  have hit := all_hit hm hc
  apply fail
  refine one n k δ m hm pos above hc hit ?_ ?_ outside many sep
    (no_single hm hit sep) (gap hm hit sep)
  · intro x
    let C := univ.filter fun y => act δ m y = act δ m x
    have size : 3 ≤ C.card := by
      have h := many m rfl [] (by simp) (act δ m x) (mem_image_of_mem _ (mem_univ _))
      rw [show univ.image (act δ []) = univ from image_id] at h
      exact h
    obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset (Fin n)).card < C.card by rw [card_singleton]; omega)
    obtain ⟨v,hv,mem⟩ := hit y
    exact ⟨v,hv,fun hx => ne (mem_singleton.mpr (min_inj hm hv m mem hx (mem_filter.mp hy).2))⟩
  · intro h hh high v q len
    by_contra! big
    exact fail (fixed_suffix δ m hm hc (has_drop δ m (by omega)) (by omega) high v q len big)

private lemma mixed_pair {δ : Aut n k} {β : Aut p k} {m : List (Fin k)} {g : Fin n → Fin p}
    (onto : Function.Surjective g) (lab : (∀ x y, g x = g y ↔ ∀ v, rank δ v = rank δ m → act δ v x = act δ v y))
    (comm : ∀ w x, act β w (g x) = g (act δ w x))
    (big : ¬ (univ.filter fun t => (univ.filter fun x => g x = t).card ≤ 1).Nonempty)
    (low : rank β m < p)
    (many : ∀ s, rank δ s = rank δ m → ∀ a : Fin k, ∀ i ∈ univ.image (act δ s),
      3 ≤ ((univ.image (act δ [a])).filter fun x => act δ s x = i).card) :
    (∀ x, ∃ y, y ≠ x ∧ ∀ s, rank δ s = rank δ m → act δ s y = act δ s x) ∧
    (∃ (a : Fin k) (x y : Fin n), y ≠ x ∧ x ∉ univ.image (act δ [a]) ∧
      y ∉ univ.image (act δ [a]) ∧ ∀ s, rank δ s = rank δ m →
        act δ s y = act δ s x ∧ 5 ≤ (univ.filter fun z => act δ s z = act δ s x).card) := by
  have other (x : Fin n) : ∃ y, y ≠ x ∧ g y = g x := by
    let C := univ.filter fun y => g y = g x
    have size : 1 < C.card := lt_of_not_ge fun h =>
      big ⟨g x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset (Fin n)).card < C.card by rw [card_singleton]; exact size)
    exact ⟨y,fun h => ne (mem_singleton.mpr h),(mem_filter.mp hy).2⟩
  constructor
  · intro x
    obtain ⟨y,ne,eq⟩ := other x
    exact ⟨y,ne,(lab y x).mp eq⟩
  obtain ⟨a,ha⟩ := has_drop β m low
  obtain ⟨b,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image (act β [a])).card < (univ : Finset (Fin p)).card by rw [card_fin]; exact ha)
  rw [factor_image onto comm] at miss
  obtain ⟨x,hx⟩ := onto b
  obtain ⟨y,ne,eq⟩ := other x
  have mx : x ∉ univ.image (act δ [a]) := fun h => miss (mem_image.mpr ⟨x,h,hx⟩)
  have my : y ∉ univ.image (act δ [a]) := fun h => miss (mem_image.mpr ⟨y,h,eq.trans hx⟩)
  refine ⟨a,x,y,ne,mx,my,fun s hs => ⟨(lab y x).mp eq s hs,?_⟩⟩
  let T := (univ.image (act δ [a])).filter fun z => act δ s z = act δ s x
  have large : 3 ≤ T.card := many s hs a _ (mem_image_of_mem _ (mem_univ _))
  have sub : insert y (insert x T) ⊆ univ.filter fun z => act δ s z = act δ s x := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,(lab y x).mp eq s hs⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_)
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have xout : x ∉ T := fun h => mx (mem_filter.mp h).1
  have yout : y ∉ insert x T := fun h => my (mem_filter.mp ((mem_insert.mp h).resolve_left ne)).1
  refine le_trans ?_ (card_le_card sub)
  rw [card_insert_of_notMem yout,card_insert_of_notMem xout]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eaa7ddeb90316998b2c18e650290886f0a2f0b4e/proofs/sync-rank-conjecture.R2.H2.R1.H1.R1.H1.lean
-- Credit: @Cube-Oakley
private theorem run_append (δ : Aut n k) (u v : List (Fin k)) (x : Fin n) :
    act δ (u ++ v) x = act δ v (act δ u x) := List.foldl_append

/-- Every word induces a permutation of the classes. Prepending it
cannot increase the number of classes or identify two of them. -/
private theorem same_class (δ : Aut n k) (m : List (Fin k))
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (w : List (Fin k)) (x y : Fin n) :
    act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y := by
  classical
  let g := act δ m
  let f := act δ (w ++ m)
  let I := univ.image g
  let J := univ.image f
  have ref (a b) (h : f a = f b) : g a = g b := fixed a b ⟨w ++ m,h⟩
  have sub : J ⊆ I := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨act δ w b,mem_univ _,(run_append δ w m b).symm⟩
  have pick (z : Fin n) : ∃ a, z ∈ J → f a = z := by
    by_cases h : z ∈ J
    · obtain ⟨a,_,ha⟩ := mem_image.mp h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨x,fun hz => (h hz).elim⟩
  choose s hs using pick
  have at_f (a) : g (s (f a)) = g a :=
    ref _ _ (hs _ (mem_image_of_mem _ (mem_univ _)))
  have surj : I ⊆ J.image (g ∘ s) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨f b,mem_image_of_mem _ (mem_univ _),at_f b⟩
  have inj : Set.InjOn (g ∘ s) (J : Set (Fin n)) :=
    card_image_iff.mp (le_antisymm card_image_le ((card_le_card sub).trans (card_le_card surj)))
  rw [← run_append,← run_append]
  exact ⟨ref x y,fun h => inj (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))
    ((at_f x).trans (h.trans (at_f y).symm))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3363936c5b4334425e7398e2707b856b2cd8e2f5/reductions/sync-rank-conjecture.R2.H2.R1.lean#L114-L170 (via LTS Wiki)
-- Use the shortest route argument of @remuonageru on classes.
/-- The first and last segments of a shortest route avoid the target
and the starting classes respectively. No class is visited twice. -/
private lemma route (δ : Aut n k) (g : Fin n → Fin n)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (A B : Finset (Fin n)) (ha : ∃ x, g x ∈ A) (hb : ∃ y, g y ∈ B) :
    ∃ (x : Fin n) (w : List (Fin k)), g x ∈ A ∧ g (act δ w x) ∈ B ∧
      w.length ≤ ((univ.image g) \ A).card ∧ w.length ≤ ((univ.image g) \ B).card := by
  classical
  have ex : ∃ t : ℕ, ∃ x, g x ∈ A ∧ ∃ w, (w : List (Fin k)).length = t ∧ g (act δ w x) ∈ B := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    obtain ⟨w,hw⟩ := hc x y
    exact ⟨w.length,x,hx,w,rfl,hw.symm ▸ hy⟩
  obtain ⟨x,hx,w,len,hw⟩ := Nat.find_spec ex
  have best (p) (hp : g p ∈ A) (v) (hv : g (act δ v p) ∈ B) : w.length ≤ v.length :=
    len.le.trans (Nat.find_min' ex ⟨p,hp,v,rfl,hv⟩)
  let z (i : ℕ) := act δ (w.take i) x
  have last (i) : g (act δ (w.drop i) (z i)) ∈ B := by
    unfold z
    rw [← run_append,List.take_append_drop]
    exact hw
  have distinct (i j : ℕ) (lt : i < j) (le : j ≤ w.length) (h : g (z i) = g (z j)) : False := by
    have hit : g (act δ (w.take i ++ w.drop j) x) ∈ B := by
      rw [run_append]
      exact ((stable (w.drop j) _ _).mpr h).symm ▸ last j
    have bd := best x hx _ hit
    rw [List.length_append,List.length_take,List.length_drop] at bd
    omega
  have inject (i j) (hi : i ≤ w.length) (hj : j ≤ w.length)
      (h : g (z i) = g (z j)) : i = j := by
    rcases lt_trichotomy i j with l|e|l
    · exact (distinct i j l hj h).elim
    · exact e
    · exact (distinct j i l hi h.symm).elim
  refine ⟨x,w,hx,hw,?_,?_⟩
  · rw [← card_range w.length]
    refine card_le_card_of_injOn (fun i => g (z (i+1))) ?_ ?_
    · intro i hi
      have lt := mem_range.mp hi
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),fun h => ?_⟩
      have bd := best _ h _ (last (i+1))
      rw [List.length_drop] at bd
      omega
    · intro i hi j hj e
      exact Nat.succ.inj (inject _ _ (mem_range.mp hi) (mem_range.mp hj) e)
  · rw [← card_range w.length]
    refine card_le_card_of_injOn (fun i => g (z i)) ?_ ?_
    · intro i hi
      have lt := mem_range.mp hi
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),fun h => ?_⟩
      have bd := best x hx (w.take i) h
      rw [List.length_take] at bd
      omega
    · intro i hi j hj e
      exact inject _ _ (mem_range.mp hi).le (mem_range.mp hj).le e

/-- Deleting one point from each listed t-set leaves at most t-1
points in each class, provided all monochromatic t-sets were listed. -/
private lemma capacity (g : Fin n → Fin n) (X I : Finset (Fin n)) (mapsX : ∀ x ∈ X, g x ∈ I) (t : ℕ) (ht : 1 ≤ t)
    (B : Finset (Finset (Fin n)))
    (cover : ∀ S ⊆ X, S.card = t → (∀ x ∈ S, ∀ y ∈ S, g x = g y) → S ∈ B) :
    X.card ≤ I.card * (t-1) + B.card := by
  classical
  by_cases hx : X.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hx]
  obtain ⟨x,_⟩ := hx
  let pick := fun S : Finset (Fin n) => if h : S.Nonempty then h.choose else x
  let Y := X \ B.image pick
  have bound (i) (_ : i ∈ I) : (Y.filter fun y => g y = i).card ≤ t-1 := by
    by_contra! h
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show t ≤ (Y.filter fun y => g y = i).card by omega)
    have inB : S ∈ B :=
      cover S (fun _ hs => (mem_sdiff.mp (mem_filter.mp (sub hs)).1).1) card
        (fun _ hp _ hq => (mem_filter.mp (sub hp)).2.trans (mem_filter.mp (sub hq)).2.symm)
    have pos : S.Nonempty := card_pos.mp (by omega)
    have mem : pick S ∈ S := by
      unfold pick
      rw [dif_pos pos]
      exact pos.choose_spec
    exact (mem_sdiff.mp (mem_filter.mp (sub mem)).1).2 (mem_image_of_mem pick inB)
  have cnt := sum_le_sum bound
  have maps : Set.MapsTo g (Y : Set (Fin n)) (↑I) :=
    fun _ h => mapsX _ (mem_sdiff.mp h).1
  rw [← card_eq_sum_card_fiberwise maps,sum_const,Nat.nsmul_eq_mul] at cnt
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add cnt card_image_le)

private lemma set_append (δ : Aut n k) (S : Finset (Fin n)) (u v : List (Fin k)) :
    S.image (act δ (u ++ v)) = (S.image (act δ u)).image (act δ v) := by
  rw [image_image,show act δ (u ++ v) = act δ v ∘ act δ u from funext (run_append δ u v)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3363936c5b4334425e7398e2707b856b2cd8e2f5/reductions/sync-rank-conjecture.R2.H2.R1.H1.R1.lean#L188-L298 (via LTS Wiki)
-- Generalize @winsid96's pair count to t-sets in the quotient.
/-- Search for the first collision inside any single-class t-set of X.
The intermediate t-sets before the last l letters are distinct and
cannot lie in X, since we minimized over all possible starting sets. -/
private lemma compress (δ : Aut n k) (m : List (Fin k))
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (t l : ℕ) (ht : 2 ≤ t) (E : Finset (Finset (Fin n)))
    (cover : ∀ S : Finset (Fin n), S.card = t →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t) → S ∈ E)
    (u : List (Fin k)) (large : rank δ m * (t-1) < rank δ u) :
    ∃ v : List (Fin k), rank δ (u ++ v) < rank δ u ∧
      (v.length ≤ l ∨ v.length + rank δ u ≤ l + E.card + 1 + rank δ m * (t-1)) := by
  classical
  let X := univ.image (act δ u)
  let g := act δ m
  let mono := fun S : Finset (Fin n) => ∀ x ∈ S, ∀ y ∈ S, g x = g y
  have witness : ∃ S ⊆ X, S.card = t ∧ mono S := by
    by_contra! h
    have le := capacity g X (univ.image g) (fun _ _ => mem_image_of_mem _ (mem_univ _)) t (by omega) ∅ (fun S hs he a => (h S hs he a).elim)
    rw [card_empty,add_zero] at le
    exact large.not_ge le
  have ex : ∃ d : ℕ, ∃ S ⊆ X, S.card = t ∧ mono S ∧
      ∃ v : List (Fin k), v.length = d ∧ (S.image (act δ v)).card < t := by
    obtain ⟨S,hS,he,one⟩ := witness
    refine ⟨m.length,S,hS,he,one,m,rfl,lt_of_le_of_lt (card_le_one.mpr ?_) ht⟩
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact one p hp q hq
  obtain ⟨S,sub,card,hs,v,hv,drop⟩ := Nat.find_spec ex
  have best (T) (hT : T ⊆ X) (eq : T.card = t) (same : mono T)
      (w) (h : (T.image (act δ w)).card < t) : v.length ≤ w.length :=
    hv.le.trans (Nat.find_min' ex ⟨T,hT,eq,same,w,rfl,h⟩)
  have keep (T) (hT : T ⊆ X) (eq : T.card = t) (same : mono T)
      (w : List (Fin k)) (h : w.length < v.length) : (T.image (act δ w)).card = t :=
    le_antisymm (card_image_le.trans eq.le) (le_of_not_gt fun e => h.not_ge (best T hT eq same w e))
  refine ⟨v,?_,?_⟩
  · unfold rank
    rw [set_append]
    refine lt_of_le_of_ne card_image_le ?_
    intro e
    have inj : Set.InjOn (act δ v) (↑X : Set (Fin n)) := card_image_iff.mp e
    rw [card_image_of_injOn (inj.mono sub),card] at drop
    exact (lt_irrefl t) drop
  by_cases fast : v.length ≤ l
  · exact Or.inl fast
  right
  let B := E.filter (fun T => T ⊆ X)
  have initial : X.card ≤ (univ.image g).card * (t-1) + B.card :=
    capacity g X (univ.image g) (fun _ _ => mem_image_of_mem _ (mem_univ _)) t (by omega) B fun T hT eq same =>
      mem_filter.mpr ⟨cover T eq same (fun w hw => keep T hT eq same w (by omega)),hT⟩
  let Z (i) := S.image (act δ (v.take i))
  have intact (i) (hi : i < v.length) : (Z i).card = t :=
    keep S sub card hs _ (by rw [List.length_take]; omega)
  have sameZ (i) : mono (Z i) := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact (stable _ _ _).mpr (hs p hp q hq)
  have finish (i) : ((Z i).image (act δ (v.drop i))).card < t := by
    unfold Z
    rw [← set_append,List.take_append_drop]
    exact drop
  have strict (i j : ℕ) (h : i < j) (hj : j < v.length) (e : Z i = Z j) : False := by
    have hit : (S.image (act δ (v.take i ++ v.drop j))).card < t := by
      rw [set_append]
      change ((Z i).image (act δ (v.drop j))).card < t
      rw [e]
      exact finish j
    have bd := best S sub card hs _ hit
    rw [List.length_append,List.length_take,List.length_drop] at bd
    omega
  have middle : v.length - l - 1 ≤ (E \ B).card := by
    rw [← card_range (v.length - l - 1)]
    refine card_le_card_of_injOn (fun i => Z (i+1)) ?_ ?_
    · intro i hi
      have bound := mem_range.mp hi
      have short : i+1 < v.length := by omega
      refine mem_sdiff.mpr ⟨cover _ (intact _ short) (sameZ _) ?_,?_⟩
      · intro w hw
        unfold Z
        rw [← set_append]
        exact keep S sub card hs _ (by rw [List.length_append,List.length_take]; omega)
      · intro h
        have bd := best _ (mem_filter.mp h).2 (intact _ short) (sameZ _) _ (finish _)
        rw [List.length_drop] at bd
        omega
    · intro i hi j hj e
      have p := mem_range.mp hi
      have q := mem_range.mp hj
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (strict (i+1) (j+1) (by omega) (by omega) e).elim
      · exact eq
      · exact (strict (j+1) (i+1) (by omega) (by omega) e.symm).elim
  have incl : B ⊆ E := filter_subset _ _
  rw [card_sdiff_of_subset incl] at middle
  have le := card_le_card incl
  change v.length + X.card ≤ l + E.card + 1 + (univ.image g).card * (t-1)
  omega

/-- Pay at most L+1-b for the next drop when b points still have
to be removed. The bound is summed in doubled units. -/
private lemma phase (δ : Aut n k) (m : List (Fin k))
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (t l L : ℕ) (ht : 2 ≤ t) (E : Finset (Finset (Fin n)))
    (cover : ∀ S : Finset (Fin n), S.card = t →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t) → S ∈ E)
    (budget : l + E.card ≤ L)
    (b : ℕ) (fits : b+l ≤ L+1)
    (u : List (Fin k)) (start : rank δ u ≤ rank δ m * (t-1) + b) :
    ∃ w, rank δ w ≤ rank δ m * (t-1) ∧
      2*w.length + b^2 ≤ 2*u.length + b*(2*L+1) := by
  induction b generalizing u with
  | zero => exact ⟨u,by simpa using start,by simp⟩
  | succ b ih =>
    by_cases h : rank δ u ≤ rank δ m * (t-1) + b
    · obtain ⟨w,hw,bd⟩ := ih (by omega) u h
      exact ⟨w,hw,by nlinarith⟩
    obtain ⟨v,hv,cost⟩ := compress δ m stable t l ht E cover u (by omega)
    have price : v.length + b ≤ L := by omega
    obtain ⟨w,hw,bd⟩ := ih (by omega) (u ++ v) (by omega)
    rw [List.length_append] at bd
    exact ⟨w,hw,by nlinarith⟩

/-- First use triples to get down to twice the minimum rank. Then
use pairs to reach the minimum. -/
private lemma two_phases (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (u : List (Fin k)) (b t K p M : ℕ)
    (start : rank δ u ≤ 2*rank δ m + b)
    (fitT : b+t ≤ K+1) (fitP : rank δ m+p ≤ M+1)
    (T P : Finset (Finset (Fin n)))
    (triples : ∀ S : Finset (Fin n), S.card = 3 →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ t → (S.image (act δ w)).card = 3) → S ∈ T)
    (pairs : ∀ S : Finset (Fin n), S.card = 2 →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ p → (S.image (act δ w)).card = 2) → S ∈ P)
    (cardT : t + T.card ≤ K) (cardP : p + P.card ≤ M)
    (bound : 2*u.length + b*(2*K+1) + rank δ m*(2*M+1) ≤
      2*(n-rank δ m)^2 + b^2 + (rank δ m)^2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  obtain ⟨v,hv,cv⟩ := phase δ m stable 3 t K (by decide) T triples cardT b fitT u (by
    simpa [mul_comm] using start)
  obtain ⟨w,hw,cw⟩ := phase δ m stable 2 p M (by decide) P pairs cardP
    (rank δ m) fitP v (by simp at hv ⊢; omega)
  simp at hw
  exact ⟨w,le_antisymm hw (hm w),by omega⟩

/-- A t-subset on which f is injective, when f takes at most t
values, is a transversal. Its intersection with the complement of
one fixed transversal determines it. -/
private lemma transversal_count (C : Finset (Fin n)) (t : ℕ)
    (f : Fin n → Fin n) (size : (C.image f).card ≤ t)
    (T : Finset (Finset (Fin n)))
    (good : ∀ S ∈ T, S ⊆ C ∧ S.card = t ∧ (S.image f).card = t) :
    T.card ≤ 2^(C.card - t) := by
  classical
  by_cases ne : T.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨R,hR⟩ := ne
  have full (S) (hS : S ∈ T) : S.image f = C.image f :=
    eq_of_subset_of_card_le (image_mono f (good S hS).1) (size.trans (good S hS).2.2.ge)
  have inj (S) (hS : S ∈ T) : Set.InjOn f (↑S : Set (Fin n)) :=
    card_image_iff.mp ((good S hS).2.2.trans (good S hS).2.1.symm)
  have mono (S) (hS : S ∈ T) (U) (hU : U ∈ T) (e : S \ R = U \ R) : S ⊆ U := by
    intro x hx
    by_cases hr : x ∈ R
    · have mem : f x ∈ U.image f := by
        rw [full U hU]
        exact mem_image_of_mem _ ((good S hS).1 hx)
      obtain ⟨y,hy,he⟩ := mem_image.mp mem
      by_cases hyr : y ∈ R
      · rwa [← inj R hR hyr hr he]
      · have hyS : y ∈ S := (mem_sdiff.mp (show y ∈ S \ R by rw [e]; exact mem_sdiff.mpr ⟨hy,hyr⟩)).1
        rwa [← inj S hS hyS hx he]
    · exact (mem_sdiff.mp (show x ∈ U \ R by rw [← e]; exact mem_sdiff.mpr ⟨hx,hr⟩)).1
  have bound : T.card ≤ (C \ R).powerset.card := by
    refine card_le_card_of_injOn (fun S => S \ R) ?_ ?_
    · intro S hS
      exact mem_powerset.mpr fun x hx =>
        mem_sdiff.mpr ⟨(good _ hS).1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · intro S hS U hU e
      exact Subset.antisymm (mono S hS U hU e) (mono U hU S hS e.symm)
  rwa [card_powerset,card_sdiff_of_subset (good R hR).1,(good R hR).2.1] at bound

/-- Every excess point beyond the image size forces at least one
distinct pair that can be removed from the count. -/
private lemma cheap_count (C : Finset (Fin n)) (f : Fin n → Fin n)
    (size : (C.image f).card ≤ 3) (P : Finset (Finset (Fin n)))
    (good : ∀ S ∈ P, S ⊆ C ∧ S.card = 2 ∧ (S.image f).card = 2) :
    P.card + C.card ≤ C.card.choose 2 + 3 := by
  classical
  have sub : P ⊆ C.powersetCard 2 := fun S hS =>
    mem_powersetCard.mpr ⟨(good S hS).1,(good S hS).2.1⟩
  have bound : C.card ≤ (C.image f).card * (2-1) + ((C.powersetCard 2) \ P).card := by
    refine capacity f C (C.image f) (fun _ h => mem_image_of_mem _ h) 2 (by decide) _ ?_
    intro S hS card mono
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hS,card⟩,fun h => ?_⟩
    have le : (S.image f).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mono a ha b hb
    rw [(good _ h).2.2] at le
    omega
  have up := card_le_card sub
  rw [card_sdiff_of_subset sub,card_powersetCard] at bound
  rw [card_powersetCard] at up
  omega

/-- Surviving pairs and triples when every class has size 3, 4 or 5.
The cost l counts the classes larger than three, and each such class
can be mapped into at most three states within l letters. -/
private lemma cost_pools (δ : Aut n k) (m : List (Fin k))
    (l e : ℕ) (he : n = 3*rank δ m + e)
    (lower : ∀ i ∈ univ.image (act δ m),
      3 ≤ (univ.filter fun x => act δ m x = i).card)
    (upper : ∀ i ∈ univ.image (act δ m),
      (univ.filter fun x => act δ m x = i).card ≤ 5)
    (small : ∀ i ∈ univ.image (act δ m), ∃ w : List (Fin k), w.length ≤ l ∧
      ((univ.filter fun x => act δ m x = i).image (act δ w)).card ≤ 3)
    (count : l + ((univ.image (act δ m)).filter fun i =>
      (univ.filter fun x => act δ m x = i).card ≤ 3).card = rank δ m) :
    ∃ T P : Finset (Finset (Fin n)),
      (∀ S : Finset (Fin n), S.card = 3 →
        (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
        (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = 3) → S ∈ T) ∧
      (∀ S : Finset (Fin n), S.card = 2 →
        (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
        (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = 2) → S ∈ P) ∧
      l + T.card ≤ rank δ m + 2*e ∧ l + P.card ≤ 3*rank δ m + 3*e := by
  classical
  let g := act δ m
  let I := univ.image g
  let F (i) := univ.filter fun x => g x = i
  let R (t : ℕ) (i) := ((F i).powersetCard t).filter fun S =>
    ∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t
  have cover (t) (ht : 0 < t) (S : Finset (Fin n)) (eq : S.card = t)
      (mono : ∀ x ∈ S, ∀ y ∈ S, g x = g y)
      (exp : ∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t) :
      S ∈ I.biUnion (R t) := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact mem_biUnion.mpr ⟨g x,mem_image_of_mem _ (mem_univ _),
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun y hy =>
        mem_filter.mpr ⟨mem_univ _,mono y hy x hx⟩,eq⟩,exp⟩⟩
  have bounds (i) (hi : i ∈ I) :
      (R 3 i).card ≤ 2^((F i).card-3) ∧
      (R 2 i).card + (F i).card ≤ (F i).card.choose 2 + 3 := by
    obtain ⟨w,hw,hle⟩ := small i hi
    have good (t S) (h : S ∈ R t i) :
        S ⊆ F i ∧ S.card = t ∧ (S.image (act δ w)).card = t := by
      obtain ⟨s,p⟩ := mem_filter.mp h
      exact ⟨(mem_powersetCard.mp s).1,(mem_powersetCard.mp s).2,p w hw⟩
    exact ⟨transversal_count _ _ _ hle _ (good 3),cheap_count _ _ hle _ (good 2)⟩
  have total : ∑ i ∈ I, (F i).card = n :=
    (card_eq_sum_card_image g univ).symm.trans (card_fin n)
  have size : I.card = rank δ m := rfl
  have bt : (I.biUnion (R 3)).card ≤ ∑ i ∈ I, (R 3 i).card := card_biUnion_le
  have bp : (I.biUnion (R 2)).card ≤ ∑ i ∈ I, (R 2 i).card := card_biUnion_le
  have point (i) (hi : i ∈ I) :
      (R 3 i).card + 6 ≤ 2 * (F i).card + (if (F i).card ≤ 3 then 1 else 0) ∧
      (R 2 i).card + 7 ≤ 3 * (F i).card + (if (F i).card ≤ 3 then 1 else 0) := by
    obtain ⟨a,b⟩ := bounds i hi
    have lo : 3 ≤ (F i).card := lower i hi
    have up : (F i).card ≤ 5 := upper i hi
    have cases : (F i).card = 3 ∨ (F i).card = 4 ∨ (F i).card = 5 := by omega
    rcases cases with h|h|h <;> rw [h] at a b ⊢ <;> norm_num [Nat.choose] at a b ⊢ <;> omega
  have q := sum_le_sum fun i hi => (point i hi).1
  have p := sum_le_sum fun i hi => (point i hi).2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,total,sum_const,Nat.nsmul_eq_mul,sum_boole] at q p
  simp only [Nat.cast_id] at q p
  change l + (I.filter fun i => (F i).card ≤ 3).card = rank δ m at count
  exact ⟨_,_,cover 3 (by decide),cover 2 (by decide),by omega,by omega⟩

/-- Any class can be brought down to three points in l steps.
Spend at most l for each excess state until there are at most 3r. -/
private lemma early_five (δ : Aut n k) (m : List (Fin k)) (l e : ℕ)
    (he : n = 3 * rank δ m + e)
    (small : ∀ i ∈ univ.image (act δ m), ∃ w : List (Fin k), w.length ≤ l ∧
      ((univ.filter fun x => act δ m x = i).image (act δ w)).card ≤ 3) :
    ∃ w, rank δ w ≤ 3 * rank δ m ∧ w.length ≤ e*l := by
  have aux (d) (u : List (Fin k)) (hu : rank δ u ≤ 3 * rank δ m + d) :
      ∃ w, rank δ w ≤ 3 * rank δ m ∧ w.length ≤ u.length + d*l := by
    induction d generalizing u with
    | zero => exact ⟨u,hu,by simp⟩
    | succ d ih =>
      by_cases h : rank δ u ≤ 3 * rank δ m + d
      · obtain ⟨w,hw,lw⟩ := ih u h
        exact ⟨w,hw,by rw [Nat.succ_mul]; omega⟩
      let g := act δ m
      let X := univ.image (act δ u)
      have ex : ∃ i ∈ univ.image g, 3 < (X.filter fun x => g x = i).card := by
        by_contra! top
        have maps : Set.MapsTo g (↑X) (↑(univ.image g)) :=
          fun _ _ => mem_image_of_mem _ (mem_univ _)
        have bound : X.card ≤ (univ.image g).card * 3 := by
          rw [card_eq_sum_card_fiberwise maps]
          simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum top
        rw [mul_comm] at bound
        exact h (bound.trans (Nat.le_add_right _ _))
      obtain ⟨i,hi,count⟩ := ex
      obtain ⟨w,hw,good⟩ := small i hi
      have drop : rank δ (u ++ w) < rank δ u := by
        unfold rank
        rw [set_append]
        refine lt_of_le_of_ne card_image_le fun e => ?_
        have inj : Set.InjOn (act δ w) ↑X := card_image_iff.mp e
        have b := (card_le_card (image_mono (act δ w)
          (filter_subset_filter (fun x => g x = i) (subset_univ X)))).trans good
        rw [card_image_of_injOn (inj.mono (filter_subset _ _))] at b
        exact count.not_ge b
      obtain ⟨v,hv,pay⟩ := ih (u ++ w) (by omega)
      rw [List.length_append] at pay
      exact ⟨v,hv,by rw [Nat.succ_mul]; omega⟩
  have full : rank δ [] = n :=
    (congrArg Finset.card (show univ.image (act δ []) = univ from image_id)).trans (card_fin _)
  simpa only [List.length_nil,zero_add] using aux e [] (by omega)

/-- Combine the charge for reaching 3r with the two pools of
surviving sets. Write e = n−3r. The permitted first charge is
r² + e² − re − r. -/
private lemma five_finish (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (l e : ℕ) (he : n = 3*rank δ m + e) (le : l ≤ e)
    (lower : ∀ i ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = i).card)
    (upper : ∀ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card ≤ 5)
    (small : ∀ i ∈ univ.image (act δ m), ∃ w : List (Fin k), w.length ≤ l ∧
      ((univ.filter fun x => act δ m x = i).image (act δ w)).card ≤ 3)
    (count : l + ((univ.image (act δ m)).filter fun i =>
      (univ.filter fun x => act δ m x = i).card ≤ 3).card = rank δ m)
    (u : List (Fin k)) (hu : rank δ u ≤ 3 * rank δ m)
    (len : u.length + rank δ m * e + rank δ m ≤ (rank δ m)^2 + e^2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  obtain ⟨T,P,triples,pairs,t,p⟩ := cost_pools δ m l e he lower upper small count
  refine two_phases δ m hm stable u (rank δ m) l (rank δ m + 2*e) l
    (3*rank δ m + 3*e) (by omega) (by omega) (by omega) T P triples pairs t p ?_
  rw [show n - rank δ m = 2*rank δ m + e by omega]
  nlinarith only [len]

/-- Map a class to a triple along a shortest route in the quotient.
There are l classes larger than three, so the cost is at most l.
The duration of the first phase is bounded by el. -/
lemma stable_five (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ w, act δ w x = y)
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (lower : ∀ i ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = i).card)
    (upper : ∀ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card ≤ 5)
    (triple : ∃ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 3) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  let g := act δ m
  let I := univ.image g
  let F (i) := univ.filter fun x => g x = i
  let A := I.filter fun i => (F i).card ≤ 3
  let l := (I \ A).card
  let r := rank δ m
  let e := n - 3*r
  have stable := same_class δ m fixed
  have size : I.card = r := rfl
  have count : l + A.card = r := (card_sdiff_add_card_eq_card (filter_subset _ _)).trans size
  have total : ∑ i ∈ I, (F i).card = n :=
    (card_eq_sum_card_image g univ).symm.trans (card_fin n)
  have base (i) (hi : i ∈ I) : 4 ≤ (F i).card + if (F i).card ≤ 3 then 1 else 0 := by
    have h : 3 ≤ (F i).card := lower i hi
    split <;> omega
  have all := sum_le_sum base
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,total,sum_boole] at all
  change I.card * 4 ≤ n + A.card at all
  have he : n = 3*r + e := by unfold e; omega
  have le : l ≤ e := by omega
  obtain ⟨j,hj,three⟩ := triple
  obtain ⟨y,_,hy⟩ := mem_image.mp hj
  have ja : j ∈ A := mem_filter.mpr ⟨hj,three.le⟩
  have lr : l < r := by
    have := card_pos.mpr (show A.Nonempty from ⟨j,ja⟩)
    omega
  have small (i) (hi : i ∈ I) : ∃ w : List (Fin k), w.length ≤ l ∧
      ((F i).image (act δ w)).card ≤ 3 := by
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    obtain ⟨z,w,hz,hits,_,short⟩ := route δ g stable hc {i} A
      ⟨x,mem_singleton.mpr hx⟩ ⟨y,by change act δ m y ∈ A; rwa [hy]⟩
    refine ⟨w,short,(card_le_card ?_).trans (show (F (g (act δ w z))).card ≤ 3 from
      (mem_filter.mp hits).2)⟩
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,
      (stable _ _ _).mpr ((mem_filter.mp ha).2.trans (mem_singleton.mp hz).symm)⟩
  obtain ⟨u,hu,len⟩ := early_five δ m l e he small
  refine five_finish δ m hm stable l e he le lower upper small count u hu ?_
  change u.length + r * e + r ≤ r^2 + e^2
  by_cases h : e < r
  · nlinarith only [len,Nat.mul_le_mul_left e le,Nat.mul_le_mul_left r h]
  · have hle : r ≤ e := le_of_not_gt h
    nlinarith only [len,hle,Nat.mul_le_mul_left e lr,sq_nonneg ((e:ℤ) - r)]

/-- If all r classes have size four there are just r possible
single-class four-sets. The first r rank drops therefore cost at
most r(r+1)/2 in total. A singular letter on one class gives a
destination for every other class. -/
lemma stable_four (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (hc : ∀ x y, ∃ w, act δ w x = y)
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (all : ∀ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 4)
    (hr : 3 ≤ rank δ m) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  let g := act δ m
  let I := univ.image g
  let F (i) := univ.filter fun x => g x = i
  let r := rank δ m
  have stable := same_class δ m fixed
  have size : I.card = r := rfl
  have four (i) (hi : i ∈ I) : (F i).card = 4 := all i hi
  have total : ∑ i ∈ I, (F i).card = n :=
    (card_eq_sum_card_image g univ).symm.trans (card_fin n)
  rw [sum_congr rfl four,sum_const,Nat.nsmul_eq_mul,size] at total
  change 3 ≤ r at hr
  have he : n = 3*r+r := by omega
  have count : r + (I.filter fun i => (F i).card ≤ 3).card = r := by
    have em : (I.filter fun i => (F i).card ≤ 3) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨mem,le⟩ := mem_filter.mp hi
      rw [four i mem] at le
      omega
    rw [em,card_empty,Nat.add_zero]
  have small (i) (hi : i ∈ I) : ∃ w : List (Fin k), w.length ≤ r ∧
      ((F i).image (act δ w)).card ≤ 3 := by
    obtain ⟨a,ha⟩ := has_drop δ m (show r < n by omega)
    have lt : (univ.image (act δ [a])).card < (univ : Finset (Fin n)).card := by
      rw [card_fin]; exact ha
    obtain ⟨x,_,y,_,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt lt
    have gx : g x ∈ I := mem_image_of_mem _ (mem_univ _)
    have same : g y = g x := fixed y x ⟨[a],eq.symm⟩
    have drop : ((F (g x)).image (act δ [a])).card < (F (g x)).card := by
      refine lt_of_le_of_ne card_image_le fun h => ne ?_
      exact injOn_of_card_image_eq h (mem_filter.mpr ⟨mem_univ _,rfl⟩)
        (mem_filter.mpr ⟨mem_univ _,same⟩) eq
    rw [four _ gx] at drop
    obtain ⟨p,_,hp⟩ := mem_image.mp hi
    obtain ⟨z,w,hz,hits,short,_⟩ := route δ g stable hc {i} {g x}
      ⟨p,mem_singleton.mpr hp⟩ ⟨x,mem_singleton_self _⟩
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),card_singleton,size] at short
    have sub : (F i).image (act δ w) ⊆ F (g x) := by
      intro q hq
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _,((stable _ _ _).mpr
        ((mem_filter.mp hb).2.trans (mem_singleton.mp hz).symm)).trans (mem_singleton.mp hits)⟩
    refine ⟨w ++ [a],by rw [List.length_append,List.length_singleton]; omega,?_⟩
    rw [set_append]
    exact (card_le_card (image_subset_image sub)).trans (Nat.le_of_lt_succ drop)
  have cover (S : Finset (Fin n)) (c : S.card = 4)
      (mono : ∀ x ∈ S, ∀ y ∈ S, g x = g y)
      (_ : ∀ w : List (Fin k), w.length ≤ 0 → (S.image (act δ w)).card = 4) :
      S ∈ I.image F := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have mem : g x ∈ I := mem_image_of_mem _ (mem_univ _)
    refine mem_image.mpr ⟨g x,mem,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · exact fun y hy => mem_filter.mpr ⟨mem_univ _,mono y hy x hx⟩
    · rw [four _ mem,c]
  have full : rank δ [] = n :=
    (congrArg Finset.card (show univ.image (act δ []) = univ from image_id)).trans (card_fin _)
  obtain ⟨u,hu,len⟩ := phase δ m stable 4 0 r (by decide) (I.image F) cover
    (by rw [zero_add]; exact card_image_le) r (by omega) []
    (show rank δ [] ≤ r*(4-1)+r by omega)
  rw [List.length_nil] at len
  refine five_finish δ m hm stable r r he le_rfl
    (fun i hi => by rw [all i hi]; omega) (fun i hi => by rw [all i hi]; omega) small count
    u (show rank δ u ≤ 3*r by simpa only [show 4-1 = (3:ℕ) from rfl,mul_comm] using hu) ?_
  change u.length + r * r + r ≤ r^2 + r^2
  nlinarith only [len,Nat.mul_le_mul_left r hr]

/-- The three hypotheses cover the remaining cases. A singleton
class of the common refinement allows passage to H1 on the quotient.
Otherwise use H2 for varying kernels, or the new class estimates and
H3 when there is a fixed kernel. -/
theorem main : H1 → H2 → H3 → OMA.R_sync_rank_conjecture_R2_H2_R1.H2 := by
  intro sep mixed fixedCase n k δ m hm pos above hc hit miss ob
  by_contra fail
  obtain ⟨outside,many⟩ := consequences hm hc pos above fail
  by_cases fixed : ∀ x y, (∃ w, act δ w x = act δ w y) → act δ m x = act δ m y
  · have lower (i) (hi : i ∈ univ.image (act δ m)) :
        3 ≤ (univ.filter fun x => act δ m x = i).card := by
      have h := many m rfl [] (by simp) i hi
      rw [show univ.image (act δ []) = univ from image_id] at h
      exact h
    have tall : ∃ i ∈ univ.image (act δ m), 5 ≤ (univ.filter fun x => act δ m x = i).card := by
      by_contra! small
      by_cases tr : ∃ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 3
      · exact fail (stable_five δ m hm hc fixed lower
          (fun i hi => (small i hi).le) tr)
      have equal (i) (hi : i ∈ univ.image (act δ m)) :
          (univ.filter fun x => act δ m x = i).card = 4 := by
        have := lower i hi
        have := small i hi
        have ne : (univ.filter fun x => act δ m x = i).card ≠ 3 := fun h => tr ⟨i,hi,h⟩
        omega
      have cnt := card_eq_sum_card_image (act δ m) univ
      rw [card_fin,sum_congr rfl equal,sum_const,Nat.nsmul_eq_mul] at cnt
      change n = rank δ m * 4 at cnt
      exact fail (stable_four δ m hm hc fixed equal (by omega))
    apply fail
    refine fixedCase n k δ m hm pos above hc hit miss ob outside many fixed lower tall ?_
    by_cases tr : ∃ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 3
    · right
      by_contra! upper
      exact fail (stable_five δ m hm hc fixed lower (fun i hi => Nat.le_of_lt_succ (upper i hi)) tr)
    · left
      intro i hi
      have ne : (univ.filter fun x => act δ m x = i).card ≠ 3 := fun h => tr ⟨i,hi,h⟩
      have := lower i hi
      omega
  have cross : ∃ a x y, act δ m x ≠ act δ m y ∧ act δ m (δ x a) = act δ m (δ y a) := by
    by_contra no
    apply fixed
    rintro x y ⟨w,h⟩
    induction w generalizing x y with
    | nil => exact congrArg (act δ m) h
    | cons a w ih =>
      exact Classical.byContradiction fun ne => no ⟨a,x,y,ne,ih (δ x a) (δ y a) h⟩
  obtain ⟨p,g,onto,lab⟩ := label_states δ m
  obtain ⟨β,comm⟩ := factor hm onto lab
  obtain ⟨same,hm',hc',reduced⟩ := factor_data hm hc onto lab comm
  by_cases one : (univ.filter fun t => (univ.filter fun x => g x = t).card ≤ 1).Nonempty
  · have short := solve_separated sep hm' hc' (by omega) reduced
    exact fail (lift_min hm onto comm hc' one same short)
  have low := singular_factor lab comm hm' cross
  obtain ⟨partners,large⟩ := mixed_pair onto lab comm one low
    (fun s hs a => many s hs [a] (by simp))
  exact fail (mixed n k δ m hm pos above hc hit miss ob outside many partners cross large)

end OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2
