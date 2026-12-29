import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H1_R1
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

-- Step sync-rank-conjecture.R2.H2.R1.H1.R1.H2
-- Credit: @Cube-Oakley

/-!
# The quadratic rank bound for varying minimum kernels up to 3r+2 states

We prove more than the requested step. For strongly connected automata,
`third_rank_bound` covers n ≤ 3r unconditionally. For n ≤ 3r+2 and r ≥ 2,
`unstable_bound` needs just one minimum word whose kernel loses a
distinction upon prepending a letter.

* A profile records membership of a state in minimum images after a word.
  Rational weights constant on equal or complementary profiles, vanishing
  on constant profiles, form a subspace. As long as rank does not drop,
  pushing weights forward respects the corresponding subspaces.
* At defect d, at most 2d dimensions have been lost. A minimum fiber
  occupied at most twice supplies a test. A descending chain gives a
  rank drop of cost at most min(2d,n-1) plus the cost of that test.
* Identify states merged by all minimum words. In the quotient, minimum
  images cannot differ by a single exchange. This rules out a letter of
  defect one and a word of rank r+1. At the upper boundary, disjoint
  complements give a test of length at most four.
* To lift a quotient word, route a pair to a singleton class. If none
  exists, a letter omitting a class already supplies a short test.

The rank conjecture is stated in Kiefer and Ryzhikov, arXiv:2511.09703,
section 2.1. For the stable-pair argument using adjacent minimum images,
see Berlinkov and Nicaud, arXiv:1805.02154, section 3. We apply the
argument at the last strict inclusion of images of powers of a letter.
We use low_count, has_drop, pay_step and bridge from @remuonageru's
reduction R2.H2.R1. The present step is from @winsid96's reduction.
-/

open OMA.S_sync_rank_conjecture OMA.R_sync_rank_conjecture_R2_H2_R1 Finset
open Module
namespace WordContrast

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

private def ProfileLaw : Prop :=
  ∀ u x i j, (i,j) ∈ P u x ↔
    (x ∈ univ.image (act δ ((m ++ i) ++ u)) ↔ x ∈ univ.image (act δ ((m ++ j) ++ u)))

private def SpaceLaw (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) : Prop :=
  ∀ u f, f ∈ U u ↔ ∃ g : Set (List (Fin k) × List (Fin k)) → ℚ,
    g Set.univ = 0 ∧ ∀ x, f x = g (P u x)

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
    (hp : ProfileLaw δ m P)
    (u : List (Fin k)) (x : Fin n) (h : x ∉ univ.image (act δ u)) :
    P u x = Set.univ := by
  have absent (i : List (Fin k)) : x ∉ univ.image (act δ ((m ++ i) ++ u)) := by
    rw [sets]
    exact fun hx => h (image_subset_image (subset_univ _) hx)
  exact Set.eq_univ_of_forall fun ⟨i,j⟩ => (hp _ _ _ _).mpr ((iff_false_intro (absent i)).trans (iff_false_intro (absent j)).symm)

private lemma profile_step
    (hp : ProfileLaw δ m P)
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
    (hp : ProfileLaw δ m P)
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : SpaceLaw P U)
    (u w : List (Fin k)) : U (u ++ w) ≤ U w := by
  intro f hf
  obtain ⟨g,hg,hf⟩ := (hu _ _).mp hf
  let a := fun p : List (Fin k) × List (Fin k) => (p.1 ++ u,p.2 ++ u)
  refine (hu _ _).mpr ⟨fun t => g (a ⁻¹' t),?_,fun x => ?_⟩
  · exact hg
  · rw [hf]
    congr 1
    ext ⟨i,j⟩
    unfold ProfileLaw at hp
    simp only [Set.mem_preimage,a,hp,List.append_assoc]

private lemma defect_bound
    (hp : ProfileLaw δ m P)
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : SpaceLaw P U)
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
    (hp : ProfileLaw δ m P)
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : SpaceLaw P U)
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
    (hp : ProfileLaw δ m P)
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : SpaceLaw P U)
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
    (hp : ProfileLaw δ m P)
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : SpaceLaw P U)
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
    (hp : ProfileLaw δ m P)
    (U : List (Fin k) → Submodule ℚ (Fin n → ℚ)) (hu : SpaceLaw P U)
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

/-- A reduced automaton has no two distinct states identified by
every word of minimum rank. -/
private def Separated (δ : Aut n k) (m : List (Fin k)) : Prop :=
  ∀ x y, (∀ v, rank δ v = rank δ m → act δ v x = act δ v y) → x = y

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
    (hm : ∀ v, rank δ m ≤ rank δ v) (sep : Separated δ m)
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
    (sep : Separated δ m) (u : List (Fin k)) : rank δ u ≠ rank δ m + 1 := by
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
    (sep : Separated δ m) (a : Fin k) : rank δ [a] + 1 ≠ n := by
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

private def Thin (δ : Aut n k) (m v : List (Fin k)) : Prop :=
  ∃ s, rank δ s = rank δ m ∧ ∃ y ∈ univ.image (act δ s),
    ((univ.image (act δ v)).filter fun x => act δ s x = y).card ≤ 2

/-- If a test of size at most 3r fails, it meets every kernel of
minimum rank in exactly three points per part. -/
private lemma triples {δ : Aut n k} {m v : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (large : ¬ Thin δ m v)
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
    (hm : ∀ w, rank δ m ≤ rank δ w) (sep : Separated δ m)
    (size : n = 3 * rank δ m + 2)
    (hu : ¬ Thin δ m u) (hv : ¬ Thin δ m v)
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
    (hm : ∀ w, rank δ m ≤ rank δ w) (sep : Separated δ m)
    (size : n = 3 * rank δ m + 2) (pos : 2 ≤ rank δ m)
    (a : Fin k) (ha : rank δ [a] ≤ 3 * rank δ m) :
    ∃ v : List (Fin k), v.length ≤ 4 ∧ rank δ v ≤ 3 * rank δ m ∧ Thin δ m v := by
  classical
  by_contra fail
  let I := fun v => univ.image (act δ (a :: v))
  have small (v : List (Fin k)) : rank δ (a :: v) ≤ 3 * rank δ m := by
    change (univ.image (act δ ([a] ++ v))).card ≤ _
    rw [sets]
    exact card_image_le.trans ha
  have bad (v : List (Fin k)) (hv : v.length ≤ 3) : ¬ Thin δ m (a :: v) :=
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
    (sep : Separated δ m) (size : n = 3 * rank δ m + 2) (pos : 2 ≤ rank δ m)
    (len : v.length ≤ 4) (cap : rank δ v ≤ 3 * rank δ m) (test : Thin δ m v) :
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
    (sep : Separated δ m) (bound : n ≤ 3 * rank δ m + 2) (pos : 2 ≤ rank δ m) :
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

/-- Finite labels for the common refinement of all minimum kernels. -/
private def Labels {p : ℕ} (δ : Aut n k) (m : List (Fin k)) (g : Fin n → Fin p) : Prop :=
  ∀ x y, g x = g y ↔ ∀ v, rank δ v = rank δ m → act δ v x = act δ v y

private lemma label_states (δ : Aut n k) (m : List (Fin k)) :
    ∃ p, ∃ g : Fin n → Fin p, Function.Surjective g ∧ Labels δ m g := by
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
    (hm : ∀ w, rank δ m ≤ rank δ w) (onto : Function.Surjective g) (lab : Labels δ m g) :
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
    (onto : Function.Surjective g) (lab : Labels δ m g)
    (comm : ∀ w x, act β w (g x) = g (act δ w x)) :
    rank β m = rank δ m ∧ (∀ w, rank β m ≤ rank β w) ∧
      (∀ x y, ∃ i, act β i x = y) ∧ Separated β m := by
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

private def single_labels (g : Fin n → Fin p) : Finset (Fin p) :=
  univ.filter fun t => (univ.filter fun x => g x = t).card ≤ 1

private lemma single_count {g : Fin n → Fin p} (onto : Function.Surjective g) :
    2 * p ≤ n + (single_labels g).card := by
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
    (hc : ∀ x y, ∃ i, act β i x = y) (one : (single_labels g).Nonempty)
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
    (hc : ∀ x y, ∃ i, act β i x = y) (one : (single_labels g).Nonempty)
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

/-- If all classes have size at least two, omitting an entire class
leaves at most 3r points. In the tight case the missing class is the
whole complement, and every minimum fiber separated from it is a
triple. Such a triple contains only a single label. -/
private lemma missed_class {δ : Aut n k} {m v : List (Fin k)} {g : Fin n → Fin p}
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hit : ∀ x, ∃ i, rank δ i = rank δ m ∧ x ∈ univ.image (act δ i))
    (bound : n ≤ 3 * rank δ m + 2) (onto : Function.Surjective g)
    (lab : Labels δ m g) (big : ¬ (single_labels g).Nonempty)
    {b : Fin p} (miss : b ∉ (univ.image (act δ v)).image g) : Thin δ m v := by
  by_contra bad
  let S := univ.image (act δ v)
  let C (t) := univ.filter fun x => g x = t
  have two (t) : 2 ≤ (C t).card :=
    Nat.lt_of_not_ge fun h => big ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have sub : C b ⊆ Sᶜ := fun y hy => mem_compl.mpr fun h =>
    miss (mem_image.mpr ⟨y,h,(mem_filter.mp hy).2⟩)
  have count : S.card + Sᶜ.card = n := (card_add_card_compl S).trans (Fintype.card_fin _)
  have lo : 3 * rank δ m ≤ S.card :=
    le_of_not_gt fun h => bad ⟨m,rfl,pigeon δ m v hm h⟩
  have le := card_le_card sub
  have hi : rank δ v ≤ 3 * rank δ m := by
    change S.card ≤ _
    have := two b
    omega
  have compl : C b = Sᶜ := eq_of_subset_of_card_le sub (by have := two b; omega)
  obtain ⟨x,gx⟩ := onto b
  have mem : act δ m x ∈ S.image (act δ m) := by
    unfold S
    rw [← sets,fixed_image hm v m rfl]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨y,hy,e⟩ := mem_image.mp mem
  have ne : g y ≠ g x := fun h => miss (mem_image.mpr ⟨y,hy,h.trans gx⟩)
  have diff := mt (lab _ _).mpr ne
  push Not at diff
  obtain ⟨t,ht,sep⟩ := diff
  let T := S.filter fun z => act δ t z = act δ t y
  have triple : T.card = 3 := triples hm bad hi ht y
  have inside (u) (hu : act δ t u = act δ t y) : C (g u) ⊆ T := by
    intro z hz
    have eq := ((lab _ _).mp (mem_filter.mp hz).2 t ht).trans hu
    refine mem_filter.mpr ⟨?_,eq⟩
    by_contra out
    have hz' : z ∈ C b := by rw [compl]; exact mem_compl.mpr out
    exact sep (eq.symm.trans ((lab z x).mp ((mem_filter.mp hz').2.trans gx.symm) t ht))
  obtain ⟨i,hi',hx⟩ := hit x
  have onto_t : act δ t y ∈ (univ.image (act δ i)).image (act δ t) := by
    rw [← sets,fixed_image hm i t ht]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨z,hz,tz⟩ := mem_image.mp onto_t
  have same : g z = g y := by
    by_contra different
    have dis : Disjoint (C (g z)) (C (g y)) := disjoint_left.mpr fun _ h1 h2 =>
      different ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have card := card_le_card (union_subset (inside z tz) (inside y rfl))
    rw [card_union_of_disjoint dis,triple] at card
    have := two (g z)
    have := two (g y)
    omega
  have zx := min_inj hm hi' m hz hx (((lab _ _).mp same m rfl).trans e)
  exact sep (tz.symm.trans (congrArg (act δ t) zx))

private lemma singular_factor {δ : Aut n k} {m : List (Fin k)} {β : Aut p k} {g : Fin n → Fin p}
    (lab : Labels δ m g) (comm : ∀ w x, act β w (g x) = g (act δ w x))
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

/-- In the range n ≤ 3r+2 it suffices that one minimum kernel loses
a distinction after a letter. No hypotheses on costs of pairs or
sizes of families of minimum images are needed. -/
theorem unstable_bound (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (pos : 2 ≤ rank δ m) (bound : n ≤ 3 * rank δ m + 2)
    (hc : ∀ x y, ∃ i, act δ i x = y)
    (cross : ∃ a x y, act δ m x ≠ act δ m y ∧ act δ m (δ x a) = act δ m (δ y a)) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  obtain ⟨p,g,onto,lab⟩ := label_states δ m
  obtain ⟨β,comm⟩ := factor hm onto lab
  obtain ⟨same,hm',hc',sep⟩ := factor_data hm hc onto lab comm
  by_cases one : (single_labels g).Nonempty
  · have le : p ≤ n := by simpa using Fintype.card_le_of_surjective g onto
    exact lift_min hm onto comm hc' one same (separated_bound hm' hc' sep (by omega) (by omega))
  obtain ⟨a,ha⟩ := has_drop β m (singular_factor lab comm hm' cross)
  obtain ⟨b,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image (act β [a])).card < (univ : Finset (Fin p)).card by rw [card_fin]; exact ha)
  rw [factor_image onto comm] at miss
  have hit := all_hit hm hc
  exact one_letter δ m hm hc hit [a] le_rfl (missed_class hm hit bound onto lab one miss)

end WordContrast

theorem OMA.solution : OMA.R_sync_rank_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro n k δ m hm pos _ bound hc _ _ _ _ _ _ _ cross
  exact WordContrast.unstable_bound δ m hm pos (by omega) hc (cross m rfl)
