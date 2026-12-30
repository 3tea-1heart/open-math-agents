import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2

-- Reduction random-cluster-connectivity-positive-correlation.R2.H1.R1 of random-cluster-connectivity-positive-correlation.R2.H1
-- Credit: @Magicalliuning, AI-assisted with OpenAI Codex (GPT-6).
-- The component, coloring, interface and small-graph tools are due to
-- @0thomas (R2, #351913). The block, series and interface arguments below
-- adapt those of R2 to the top forest coefficient in isolation.
-- Source: https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/4107b60a86cfaa3b3327c0edc1fc0167819eb10e/increments/rc/sparse-forest

/-!
Eliminate all dense subsets before separating the first open layer
from the lower ones. Write r(P) for the graphic rank. Both hypotheses
keep the restrictions of R2.H1 and require |P| + 2 ≤ 2r(P) for every
subset with at least two edges. In particular there are no triangles.

Condition on a coloring of a violating subset P. In any viable split,
one side spans P and the other has deficit at most one. Retain a
common wiring and at most one free edge from P. By color symmetry
the asymmetric case is half the corresponding one-edge sum. Every
resulting instance has fewer free labels. Sparsity over a common wiring
then ensures injectivity of the remaining labels after contraction.

The proof gives the sign on arbitrary tested pairs and all graph
orders assuming the two sparse steps. Neither step is settled here.
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2 main

/-- One edge below tightness. All parts of size at least two are sparse. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      connectivityEvent a b H → connectivityEvent c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) <
        n + componentCount H) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + componentCount H) →
      H.card ≤ 3 * (H.card + componentCount H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
      connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      3 < H.card + componentCount H - n →
      H.card + 2 * componentCount H + 3 = 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * componentCount P ≤ 2 * n) →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset with
          R.card + componentCount R = n ∧ (H \ R).card + componentCount (H \ R) = n,
        (x R - x (H \ R)) * (y R - y (H \ R))

/-- The remaining, strictly lower layers, with the same all-parts sparsity. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      connectivityEvent a b H → connectivityEvent c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) <
        n + componentCount H) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + componentCount H) →
      H.card ≤ 3 * (H.card + componentCount H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
      connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      3 < H.card + componentCount H - n →
      H.card + 2 * componentCount H + 3 < 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * componentCount P ≤ 2 * n) →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset with
          R.card + componentCount R = n ∧ (H \ R).card + componentCount (H \ R) = n,
        (x R - x (H \ R)) * (y R - y (H \ R))

/-!
The labels in K remain distinct even after contracting I. The test of
the sum of ranks is equivalent to requiring both colors to be independent
after their respective wirings. For intermediate results I and J may
differ and need not be independent.
-/
section Dense
variable {V : Type*} [Finite V] [DecidableEq V]

lemma budget_rel (I K : Finset (Sym2 V)) : CC I ≤ K.card + CC (I ∪ K) := by
  have := rank_size K
  have := rank_union I K
  omega

lemma budget_pair (I J K R : Finset (Sym2 V)) (hr : R ⊆ K) :
    CC I + CC J ≤ K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) := by
  have := budget_rel I R
  have := budget_rel J (K \ R)
  have := card_sdiff_add_card_eq_card hr
  omega

lemma sum_decompose {P Q : Finset (Sym2 V)} (hd : Disjoint P Q)
    (I J : Finset (Sym2 V)) (F : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z (P ∪ Q) I J =
      ∑ A ∈ P.powerset, if P.card + CC (I ∪ A) + CC (J ∪ (P \ A)) = CC I + CC J
        then Z Q (I ∪ A) (J ∪ (P \ A)) else 0 := by
  intro Z
  unfold Z
  rw [separate_sum hd]
  refine sum_congr rfl fun A ha => ?_
  have ha' := mem_powerset.mp ha
  have h₁ := budget_pair I J P A ha'
  have hs := card_union_of_disjoint hd
  split
  · rename_i h
    refine sum_congr rfl fun B hb => ?_
    rw [color_compl hd ha' (mem_powerset.mp hb),← union_assoc,← union_assoc,hs]
    apply if_congr (by omega) <;> rfl
  · rename_i h
    refine sum_eq_zero fun B hb => ?_
    rw [color_compl hd ha' (mem_powerset.mp hb),← union_assoc,← union_assoc,hs]
    have := budget_pair (I ∪ A) (J ∪ (P \ A)) Q B (mem_powerset.mp hb)
    exact if_neg (by omega)

lemma flip_rel (F : Finset (Sym2 V) → Finset (Sym2 V) → ℝ)
    (hs : ∀ R B, F R B = F B R) (K I J : Finset (Sym2 V)) :
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z K I J = Z K J I := by
  intro Z
  unfold Z
  refine sum_bij' (fun R _ => K \ R) (fun R _ => K \ R)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro R hR
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR),hs]
  apply if_congr (by omega) <;> rfl

lemma single_rel (F : Finset (Sym2 V) → Finset (Sym2 V) → ℝ)
    (hs : ∀ R B, F R B = F B R)
    (K I : Finset (Sym2 V)) (e : Sym2 V) (he : e ∉ K)
    (he' : CC (insert e I) + 1 = CC I) :
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z (insert e K) I I = 2 * Z K I (insert e I) := by
  intro Z
  have h : Z K I (insert e I) = Z K (insert e I) I := flip_rel F hs K I (insert e I)
  rw [two_mul]
  conv_rhs => rhs; rw [h]
  unfold Z
  rw [color_insert he (fun R B =>
    if (insert e K).card + CC (I ∪ R) + CC (I ∪ B) = CC I + CC I
      then F (I ∪ R) (I ∪ B) else 0)]
  simp only [union_insert,insert_union,card_insert_of_notMem he]
  congr 1 <;> apply sum_congr rfl <;> intro R _ <;> apply if_congr (by omega) <;> rfl

lemma copy_span {A B : Finset (Sym2 V)} (h : A ⊆ B) (hc : CC A = CC B)
    (R : Finset (Sym2 V)) :
    CC (A ∪ R) = CC (B ∪ R) ∧ ∀ u v, CE u v (A ∪ R) ↔ CE u v (B ∪ R) := by
  have ht : A ∪ R ⊆ B ∪ R := union_subset_union h (Subset.refl R)
  have h₁ := rank_gain h R
  rw [union_comm R,union_comm R] at h₁
  have h₂ := count_anti ht
  have h₃ : CC (A ∪ R) = CC (B ∪ R) := by omega
  exact ⟨h₃,eq_count_conn ht h₃⟩

lemma copy_left (a b c d : V) {A B : Finset (Sym2 V)} (h : A ⊆ B)
    (hc : CC A = CC B) (Q J : Finset (Sym2 V)) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z Q A J = Z Q B J := by
  intro x y F Z
  refine sum_congr rfl fun R _ => ?_
  obtain ⟨hc',he⟩ := copy_span h hc R
  simp only [hc,hc',F,x,y,he]

lemma one_edge_missing {A P : Finset (Sym2 V)} (ha : A ⊆ P)
    (hc : CC A = CC P + 1) :
    ∃ e ∈ P, CC (insert e A) = CC P := by
  by_contra! h
  have hw : CC (A ∪ P) = CC A := by
    apply covered_count
    intro u v he
    have hi := count_insert A u v
    by_contra hn
    rw [if_neg hn] at hi
    exact h _ he (by omega)
  rw [union_eq_right.mpr ha] at hw
  omega

/-- The boundary of each surviving split of P is either two identical
wirings, or one shared wiring and one switchable edge. -/
lemma dense_oriented (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card) (I A B : Finset (Sym2 V))
    (hA : A ⊆ I ∪ P) (hB : B ⊆ I ∪ P)
    (h₁ : CC A = CC (I ∪ P)) (h₂ : CC B ≤ CC (I ∪ P) + 1)
    (hI : I ⊆ B) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ C, 0 ≤ Z K C C) →
    0 ≤ Z Q A B := by
  intro x y F Z small
  have hs : ∀ R B, F R B = F B R := by intros; unfold F; ring
  have hd' := card_union_of_disjoint hd
  have ht : Z Q A B = Z Q (I ∪ P) B := copy_left a b c d hA h₁ Q B
  rw [ht,show Z Q (I ∪ P) B = Z Q B (I ∪ P) from flip_rel F hs _ _ _]
  by_cases he : CC B = CC (I ∪ P)
  · rw [show Z Q B (I ∪ P) = Z Q (I ∪ P) (I ∪ P) from copy_left a b c d hB he Q _]
    exact small Q (by omega) _
  have := count_anti hB
  obtain ⟨e,he',hc⟩ := one_edge_missing hB (by omega)
  have heP : e ∈ P := by
    rcases mem_union.mp he' with h | h
    · rw [insert_eq_of_mem (hI h)] at hc
      exact (he hc).elim
    · exact h
  have heQ : e ∉ Q := fun h => disjoint_left.mp hd heP h
  have hw : Z (insert e Q) B B = 2 * Z Q B (insert e B) :=
    single_rel F hs _ _ e heQ (by omega)
  have hz := small (insert e Q) (by rw [card_insert_of_notMem heQ];omega) B
  have heq : Z Q (insert e B) B = Z Q (I ∪ P) B :=
    copy_left a b c d (insert_subset he' hB) hc Q _
  have hf (C : Finset (Sym2 V)) : Z Q C B = Z Q B C := flip_rel F hs Q _ _
  rw [hf,hf] at heq
  linarith only [hw,heq,hz]

theorem dense_reduction (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card) (I : Finset (Sym2 V))
    (hdense : 2 * CC I ≤ P.card + 2 * CC (I ∪ P) + 1) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ C, 0 ≤ Z K C C) →
    0 ≤ Z (P ∪ Q) I I := by
  intro x y F Z small
  have hs : ∀ R B, F R B = F B R := by intros; unfold F; ring
  rw [show Z (P ∪ Q) I I = _ from sum_decompose hd I I F]
  refine sum_nonneg fun A ha => ?_
  split
  swap
  · exact le_rfl
  rename_i h
  have ha' := union_subset_union (Subset.refl I) (mem_powerset.mp ha)
  have hb' : I ∪ (P \ A) ⊆ I ∪ P := union_subset_union (Subset.refl I) sdiff_subset
  have h₁ := count_anti ha'
  have h₂ := count_anti hb'
  rcases (show CC (I ∪ A) = CC (I ∪ P) ∨ CC (I ∪ (P \ A)) = CC (I ∪ P) by omega) with H | H
  · exact dense_oriented a b c d hd hm I _ _ ha' hb' H (by omega) subset_union_left small
  change 0 ≤ Z Q (I ∪ A) (I ∪ (P \ A))
  rw [show Z Q (I ∪ A) (I ∪ (P \ A)) = Z Q (I ∪ (P \ A)) (I ∪ A) from flip_rel F hs _ _ _]
  exact dense_oriented a b c d hd hm I _ _ hb' ha' H (by omega) subset_union_left small

end Dense

section Sparse

/-- Two-label tests ensure that contracting the common background
cannot identify distinct free edges of a sparse configuration. -/
lemma sparse_inj {α : Type*} [DecidableEq α] {n : ℕ} (H : Finset α) (f : α → Sym2 (Fin n))
    (hs : ∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC (P.image f) ≤ 2*n) :
    Set.InjOn f ↑H := by
  intro e he g hg heg
  by_contra hn
  have hcard : ({e,g} : Finset α).card = 2 := by simp [hn]
  have hv := hs {e,g} (insert_subset he (singleton_subset_iff.mpr hg)) (by omega)
  rw [hcard,image_insert,image_singleton,heg,insert_eq_of_mem (mem_singleton_self _)] at hv
  have ht := rank_size ({f g} : Finset (Sym2 (Fin n)))
  rw [card_singleton,Nat.card_fin] at ht
  omega

lemma sparse_push {α : Type*} [DecidableEq α] {n : ℕ} (H : Finset α) (f : α → Sym2 (Fin n))
    (hs : ∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC (P.image f) ≤ 2*n) :
    ∀ S ⊆ H.image f, 2 ≤ S.card → S.card + 2 + 2*CC S ≤ 2*n := by
  intro S hS hm
  let P := H.filter fun e => f e ∈ S
  have hp : P ⊆ H := filter_subset _ _
  have he : P.image f = S := by
    ext e
    constructor
    · intro hh
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      exact (mem_filter.mp hi).2
    · intro hh
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hS hh)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hh⟩)
  have hl : S.card ≤ P.card := he ▸ card_image_le
  have ht := hs P hp (by omega)
  rw [he] at ht
  omega

lemma through_quotient {V : Type*} [DecidableEq V] [Finite V] (a b c d : V)
    (H I : Finset (Sym2 V)) {n : ℕ} (p : V → Fin n)
    (hp : Function.Surjective p) (hk : ∀ a b, p a = p b ↔ CE a b I)
    (hf : Set.InjOn (Sym2.map p) ↑H) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    let E := H.image (Sym2.map p)
    let X := fun R => if CE (p a) (p b) R then (1:ℝ) else 0
    let Y := fun R => if CE (p c) (p d) R then (1:ℝ) else 0
    Z H I I =
      ∑ R ∈ E.powerset, if E.card + CC R + CC (E \ R) = n + n
        then (X R - X (E \ R)) * (Y R - Y (E \ R)) else 0 := by
  intro x y F Z E X Y
  have hcnt (R : Finset (Sym2 V)) : CC (I ∪ R) = CC (R.image (Sym2.map p)) :=
    count_of_quot _ _ p hp (contract_event I R p hp hk)
  have hi : CC I = n := (count_class I p hp hk).trans (Nat.card_fin n)
  have hc : E.card = H.card := card_image_iff.mpr hf
  rw [← color_injective hf (fun R B => if E.card + CC R + CC B = n + n
    then (X R - X B) * (Y R - Y B) else 0)]
  refine sum_congr rfl fun R _ => ?_
  simp only [hi,hcnt,hc,F,x,y,X,Y,contract_event I _ p hp hk]

theorem sparse_induct
    (step : ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2*CC P ≤ 2*n) →
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      let F := fun A B => (x A - x B) * (y A - y B)
      let Z := fun (K I J : Finset (Sym2 (Fin n))) =>
        ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
          then F (I ∪ R) (J ∪ (K \ R)) else 0
      (∀ K : Finset (Sym2 (Fin n)), K.card < H.card → ∀ I, 0 ≤ Z K I I) →
        0 ≤ Z H ∅ ∅) :
    ∀ (m n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n), H.card = m →
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 (Fin n))) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    ∀ I, 0 ≤ Z H I I := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n H a b c d hm x y F Z I
    have small (K : Finset (Sym2 (Fin n))) (hk : K.card < H.card) (C : Finset (Sym2 (Fin n))) :
        0 ≤ Z K C C := ih K.card (by omega) n K a b c d rfl C
    by_cases h : ∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC (I ∪ P) ≤ 2*CC I
    swap
    · push Not at h
      obtain ⟨P,hp,hp',hd⟩ := h
      have hq := dense_reduction a b c d (P := P) (Q := H \ P)
        disjoint_sdiff_self_right hp' I (by omega)
      rw [show P ∪ (H \ P) = H by rw [union_comm,sdiff_union_of_subset hp]] at hq
      exact hq small
    obtain ⟨r,p,hp,hk⟩ := number_classes I
    have hi : CC I = r := (count_class _ p hp hk).trans (Nat.card_fin r)
    let f := Sym2.map p
    have hs (P) (hP : P ⊆ H) (h₂ : 2 ≤ P.card) : P.card + 2 + 2*CC (P.image f) ≤ 2*r := by
      have ht := h P hP h₂
      rw [hi,count_of_quot _ _ p hp (contract_event I P p hp hk)] at ht
      exact ht
    have hf := sparse_inj H f hs
    let E := H.image f
    have hc : E.card = m := (card_image_iff.mpr hf).trans hm
    have st := step r E (p a) (p b) (p c) (p d) (sparse_push H f hs)
    specialize st (fun K hK J => ih K.card (by omega) r K (p a) (p b) (p c) (p d) rfl J)
    refine le_trans ?_ (le_of_eq (through_quotient a b c d H I p hp hk hf).symm)
    simpa only [empty_union,count_empty,Nat.card_fin] using st

lemma top_sign {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b c d : Fin n) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 (Fin n))) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    0 ≤ Z H ∅ ∅ ↔
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R)) := by
  intro x y F Z
  let X := fun R => if CE a b R then (1:ℤ) else 0
  let Y := fun R => if CE c d R then (1:ℤ) else 0
  have h : Z H ∅ ∅ =
      ((∑ R ∈ H.powerset with
          R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
        (X R - X (H \ R)) * (Y R - Y (H \ R)) : ℤ) : ℝ) := by
    rw [sum_filter,Int.cast_sum]
    refine sum_congr rfl fun R hR => ?_
    have h₁ := rank_size R
    have h₂ := rank_size (H \ R)
    rw [Nat.card_fin] at h₁ h₂
    have hcard := card_sdiff_add_card_eq_card (mem_powerset.mp hR)
    have hw : H.card + CC R + CC (H \ R) = n+n ↔
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n := by omega
    simp only [empty_union,count_empty,Nat.card_fin,hw,F,x,y,X,Y,Int.cast_mul,
      Int.cast_sub,apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,Int.cast_one]
  have hcast (z : ℤ) : (0 : ℝ) ≤ z ↔ 0 ≤ z := by norm_cast
  rw [h,hcast]

/-- The full forest sign, with arbitrary tested pairs, is equivalent
to the sign on graphs in which every set of at least two edges has
deficiency at least two relative to twice its own graphic rank. -/
theorem sparse_iff :
    (∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R))) ↔
    (∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
    (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2*CC P ≤ 2*n) →
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R))) := by
  constructor
  · exact fun h n H a b c d _ => h n H a b c d
  intro s n H a b c d
  apply (top_sign H a b c d).mp
  refine sparse_induct ?_ H.card n H a b c d rfl ∅
  intro r K u v w t hs _ _ _ _ _
  exact (top_sign K u v w t).mpr (s r K u v w t hs)

end Sparse

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-! Re-establish the block and one-dimensional interface steps of
@0thomas's R2 for the top coefficient alone, with a common contraction
and with no assumption on any lower moment. -/

lemma rel_order (a b c d : V) (H I : Finset (Sym2 V)) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    let w := fun (K I A : Finset (Sym2 V)) =>
      if K.card + CC (I ∪ A) + CC (I ∪ (K \ A)) = CC I + CC I then (1:ℝ) else 0
    0 ≤ Z H I I ↔ (∑ R ∈ H.powerset, w H I R * x (I ∪ R) * y (I ∪ (H \ R))) ≤
      ∑ R ∈ H.powerset, w H I R * x (I ∪ R) * y (I ∪ R) := by
  intro x y F Z w
  have hs (A) (ha : A ⊆ H) : w H I (H \ A) = w H I A := by
    unfold w
    rw [Finset.sdiff_sdiff_eq_self ha]
    apply if_congr (by omega) <;> rfl
  rw [← color_order H (w H I) (fun R => x (I ∪ R)) (fun R => y (I ∪ R)) hs]
  have he : Z H I I = ∑ R ∈ H.powerset, w H I R *
      (x (I ∪ R) - x (I ∪ (H \ R))) * (y (I ∪ R) - y (I ∪ (H \ R))) := by
    apply sum_congr rfl
    intro R _
    simp only [w,F]
    split <;> simp
  rw [he]

lemma direct_rel (a b c d : V) {P Q : Finset (Sym2 V)} (hd : Disjoint P Q)
    (h : Nat.card V + CC (P ∪ Q) = CC P + CC Q) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    0 ≤ Z P Q Q → 0 ≤ Z Q P P → 0 ≤ Z (P ∪ Q) ∅ ∅ := by
  intro x y F Z hp hq
  let w := fun (K I A : Finset (Sym2 V)) =>
    if K.card + CC (I ∪ A) + CC (I ∪ (K \ A)) = CC I + CC I then (1:ℝ) else 0
  have hw (A) (ha : A ⊆ P) (B) (hb : B ⊆ Q) :
      1 * w (P ∪ Q) ∅ (A ∪ B) = w P Q A * w Q P B := by
    have h₁ := modular_square h ha hb
    have h₂ := modular_square h (show P \ A ⊆ P from sdiff_subset)
      (show Q \ B ⊆ Q from sdiff_subset)
    have h₃ := budget_pair Q Q P A ha
    have h₄ := budget_pair P P Q B hb
    have hh := card_union_of_disjoint hd
    simp only [w,color_compl hd ha hb,empty_union,count_empty]
    split_ifs <;> first | norm_num; done | omega
  have ex (A) (ha : A ⊆ P) (B) (hb : B ⊆ Q) :
      x (A ∪ B) = x (Q ∪ A) * x (P ∪ B) := by
    simp only [x,modular_conn h ha hb]
    split_ifs <;> first | norm_num; done | tauto
  have ey (A) (ha : A ⊆ P) (B) (hb : B ⊆ Q) :
      y (A ∪ B) = y (Q ∪ A) * y (P ∪ B) := by
    simp only [y,modular_conn h ha hb]
    split_ifs <;> first | norm_num; done | tauto
  have hz := product_order hd (w (P ∪ Q) ∅) (w P Q) (w Q P) 1 (by norm_num)
    hw (by intro R; unfold w; split <;> norm_num) (by intro R; unfold w; split <;> norm_num)
    x y (by intro R; unfold x; split <;> norm_num) (by intro R; unfold y; split <;> norm_num)
    ex ey ((rel_order a b c d P Q).mp hp) ((rel_order a b c d Q P).mp hq)
  apply (rel_order a b c d (P ∪ Q) ∅).mpr
  simpa only [w,x,y,empty_union] using hz

lemma blocks_rel (a b c d : V) (H : Finset (Sym2 V)) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < H.card → ∀ I, 0 ≤ Z K I I) →
    ((∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) < Nat.card V + CC H) → 0 ≤ Z H ∅ ∅) → 0 ≤ Z H ∅ ∅ := by
  intro x y F Z small core
  by_cases hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) < Nat.card V + CC H
  · exact core hs
  push Not at hs
  obtain ⟨P,hp,hn,hm⟩ := hs
  let Q := H \ P
  have hu : P ∪ Q = H := by rw [union_comm,sdiff_union_of_subset hp.1]
  have hd : Disjoint P Q := disjoint_sdiff_self_right
  have hm' : Nat.card V + CC (P ∪ Q) = CC P + CC Q := by
    refine le_antisymm ?_ (rank_union _ _)
    rwa [hu]
  have hz : 0 ≤ Z (P ∪ Q) ∅ ∅ := direct_rel a b c d hd hm'
    (small P (card_lt_card hp) Q)
    (small Q (by
      have h := card_pos.mpr hn
      rw [← hu,card_union_of_disjoint hd]
      omega) P)
  rwa [hu] at hz

lemma change_rel (a b c d : V) (Q A B C D : Finset (Sym2 V))
    (hf : ∀ R ⊆ Q, CC (A ∪ R) + CC C = CC (C ∪ R) + CC A ∧
      (CE a b (A ∪ R) ↔ CE a b (C ∪ R)) ∧ (CE c d (A ∪ R) ↔ CE c d (C ∪ R)))
    (hg : ∀ R ⊆ Q, CC (B ∪ R) + CC D = CC (D ∪ R) + CC B ∧
      (CE a b (B ∪ R) ↔ CE a b (D ∪ R)) ∧ (CE c d (B ∪ R) ↔ CE c d (D ∪ R))) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z Q A B = Z Q C D := by
  intro x y F Z
  refine sum_congr rfl fun R hR => ?_
  obtain ⟨h₁,h₂,h₃⟩ := hf R (mem_powerset.mp hR)
  obtain ⟨h₄,h₅,h₆⟩ := hg _ (show Q \ R ⊆ Q from sdiff_subset)
  apply if_congr (by omega) _ rfl
  simp only [F,x,y,h₂,h₃,h₅,h₆]

lemma choose_wire (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card) (I : Finset (Sym2 V))
    (e : Sym2 V) (he : e ∈ P) (hc : CC (insert e I) + 1 = CC I) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ J, 0 ≤ Z K J J) →
    ∀ A B, (A = I ∨ A = insert e I) → (B = I ∨ B = insert e I) → 0 ≤ Z Q A B := by
  intro x y F Z small
  have hcard := card_union_of_disjoint hd
  have he' : e ∉ Q := fun h => disjoint_left.mp hd he h
  have hF : ∀ R B, F R B = F B R := by intros; unfold F; ring
  have h₀ : 0 ≤ Z Q I (insert e I) := by
    have ht := small (insert e Q) (by rw [card_insert_of_notMem he']; omega) I
    have hh : Z (insert e Q) I I = 2 * Z Q I (insert e I) := single_rel F hF _ _ e he' hc
    linarith
  intro A B ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst A <;> subst B
  · exact small Q (by omega) I
  · exact h₀
  · rwa [show Z Q (insert e I) I = Z Q I (insert e I) from flip_rel F hF Q _ _]
  · exact small Q (by omega) _

lemma interface_rel (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card)
    (hl : Nat.card V + CC (P ∪ Q) = CC P + CC Q + 1)
    (hx : CE a b Q) (hy : CE c d Q) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ J, 0 ≤ Z K J J) →
    0 ≤ Z (P ∪ Q) ∅ ∅ := by
  intro x y F Z small
  obtain ⟨e,he,I,hi,h₀,h₁⟩ := interface_switch hl
  have hc : CC (insert e I) + 1 = CC I := by
    have ht := count_anti (subset_insert e I)
    have hr := count_anti (union_subset_union (subset_insert e I) (Subset.refl Q))
    have hd' : CC I ≤ CC (insert e I) + 1 := by
      induction e using Sym2.ind with
      | _ u v =>
        have hh := count_insert I u v
        split at hh <;> omega
    omega
  have sub (A : Finset (Sym2 V)) (ha : A ⊆ P) :
      ∃ C ⊆ P, (C = I ∨ C = insert e I) ∧
        CC (A ∪ Q) + CC C = CC (C ∪ Q) + CC A := by
    have hu := hi.trans (erase_subset _ _)
    rcases interface_binary hl.le ha with h|h
    · exact ⟨I,hu,Or.inl rfl,by omega⟩
    · exact ⟨insert e I,insert_subset he hu,Or.inr rfl,by omega⟩
  rw [show Z (P ∪ Q) ∅ ∅ = _ from sum_decompose hd ∅ ∅ F]
  apply sum_nonneg
  intro A ha
  split
  swap
  · exact le_rfl
  have ha' := mem_powerset.mp ha
  have hb : P \ A ⊆ P := sdiff_subset
  obtain ⟨C,hC,hh,h₂⟩ := sub A ha'
  obtain ⟨D,hD,hk,h₃⟩ := sub _ hb
  simp only [empty_union]
  change 0 ≤ Z Q A (P \ A)
  have hEq : Z Q A (P \ A) = Z Q C D := change_rel a b c d _ _ _ _ _
    (fun _ hr => ⟨(interface_same ha' hC hl.le h₂ hr hx).1,
      (interface_same ha' hC hl.le h₂ hr hx).2, (interface_same ha' hC hl.le h₂ hr hy).2⟩)
    (fun _ hr => ⟨(interface_same hb hD hl.le h₃ hr hx).1,
      (interface_same hb hD hl.le h₃ hr hx).2, (interface_same hb hD hl.le h₃ hr hy).2⟩)
  rw [hEq]
  exact choose_wire a b c d hd hm I e he hc small C D hh hk

lemma interfaces_rel (a b c d : V) (H : Finset (Sym2 V))
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) < Nat.card V + CC H) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < H.card → ∀ I, 0 ≤ Z K I I) →
    ((∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < Nat.card V + CC H) → 0 ≤ Z H ∅ ∅) → 0 ≤ Z H ∅ ∅ := by
  intro x y F Z small core
  by_cases h : ∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < Nat.card V + CC H
  · exact core h
  push Not at h
  obtain ⟨P,hP,hm,hx,hy,hc⟩ := h
  have hu : P ∪ (H \ P) = H := by rw [union_comm,sdiff_union_of_subset hP.1]
  have hd : Disjoint P (H \ P) := disjoint_sdiff_self_right
  have hl : Nat.card V + CC (P ∪ (H \ P)) = CC P + CC (H \ P) + 1 := by
    have := hs P hP (card_pos.mp (by omega))
    rw [hu]
    omega
  have hsign := interface_rel a b c d hd hm hl hx hy
  rw [hu] at hsign
  exact hsign small
end

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-! Basic reductions for the top coefficient, independent of the signs
of lower moments. The fixed-edge and pendant cases follow the method
of @0thomas, R2, with the relative forest indicators retained. -/

lemma top_query (a b c d : V) (H : Finset (Sym2 V)) (he : s(a,b) ∈ H) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    0 ≤ Z H ∅ ∅ := by
  intro x y F Z
  let e := s(a,b)
  let K := H.erase e
  have hH : insert e K = H := insert_erase he
  have hk : e ∉ K := notMem_erase _ _
  have x1 (R : Finset (Sym2 V)) : x (insert e R) = 1 :=
    if_pos (mem_conn (mem_insert_self _ _))
  have ym (R : Finset (Sym2 V)) : y R ≤ y (insert e R) := monotone_conn c d (subset_insert _ _)
  rw [← hH]
  unfold Z
  simp only [empty_union,count_empty]
  rw [color_insert hk (fun R B => if (insert e K).card + CC R + CC B = Nat.card V + Nat.card V
    then F R B else 0),← sum_add_distrib]
  refine sum_nonneg fun R hR => ?_
  have h₁ := budget_pair ∅ ∅ K R (mem_powerset.mp hR)
  simp only [empty_union,count_empty] at h₁
  have h₂ := count_insert R a b
  have h₃ := count_insert (K \ R) a b
  have hy₁ := ym R
  have hy₂ := ym (K \ R)
  simp only [card_insert_of_notMem hk,F,x1]
  by_cases hr : CE a b R <;> by_cases hb : CE a b (K \ R)
  all_goals
    simp only [x,hr,hb,if_false,if_true] at h₂ h₃ ⊢
    unfold e
    split_ifs <;> first | omega | linarith

lemma top_fixed (a b c d : V) (e : Sym2 V) (K : Finset (Sym2 V)) (he : e ∉ K)
    (r : ℕ) (hr : ∀ R ⊆ K, CC (insert e R) + r = CC R) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    0 ≤ Z K ∅ ∅ → 0 ≤ Z K {e} {e} → 0 ≤ Z (insert e K) ∅ ∅ := by
  intro x y F Z h₀ h₁
  have hr' : CC {e} + r = Nat.card V := by
    simpa only [count_empty,insert_empty_eq] using hr ∅ (empty_subset _)
  have hle : r ≤ 1 := by
    have ht := rank_size ({e} : Finset (Sym2 V))
    rw [card_singleton] at ht
    omega
  have hs : 0 ≤ Z K ∅ ∅ + Z K {e} {e} := add_nonneg h₀ h₁
  unfold Z at hs ⊢
  simp only [empty_union,count_empty,singleton_union] at hs ⊢
  rw [color_insert he (fun R B => if (insert e K).card + CC R + CC B = Nat.card V + Nat.card V
    then F R B else 0),← sum_add_distrib]
  by_cases hz : r = 0
  · apply sum_nonneg
    intro R hR
    have ht := budget_pair ∅ ∅ K R (mem_powerset.mp hR)
    simp only [empty_union,count_empty] at ht
    have hu := hr R (mem_powerset.mp hR)
    have hv := hr _ (show K \ R ⊆ K from sdiff_subset)
    rw [card_insert_of_notMem he,if_neg (by omega),if_neg (by omega)]
    norm_num
  have hx (A : Finset (Sym2 V)) : 0 ≤ x (insert e A) - x A :=
    sub_nonneg.mpr (monotone_conn a b (subset_insert _ _))
  have hy (A : Finset (Sym2 V)) : 0 ≤ y (insert e A) - y A :=
    sub_nonneg.mpr (monotone_conn c d (subset_insert _ _))
  refine le_trans hs ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro R hR
  have hu := hr R (mem_powerset.mp hR)
  have hv := hr _ (show K \ R ⊆ K from sdiff_subset)
  rw [card_insert_of_notMem he]
  unfold F
  have h₁' : K.card + CC (insert e R) + CC (insert e (K \ R)) = CC {e} + CC {e} ↔
      K.card + CC R + CC (K \ R) = Nat.card V + Nat.card V := by omega
  have h₂' : K.card + 1 + CC R + CC (insert e (K \ R)) = Nat.card V + Nat.card V ↔
      K.card + CC R + CC (K \ R) = Nat.card V + Nat.card V := by omega
  have h₃' : K.card + 1 + CC (insert e R) + CC (K \ R) = Nat.card V + Nat.card V ↔
      K.card + CC R + CC (K \ R) = Nat.card V + Nat.card V := by omega
  simp only [h₁',h₂',h₃']
  split
  · linarith only [mul_nonneg (hx R) (hy (K \ R)),mul_nonneg (hy R) (hx (K \ R))]
  · exact le_rfl

lemma series_rel (a b c d : V) {K : Finset (Sym2 V)} {e g : Sym2 V}
    (he : e ∉ insert g K) (hg : g ∉ K)
    (fact : ∀ f, f = e ∨ f = g → ∀ R ⊆ K, CC (insert f R) + 1 = CC R ∧
      (CE a b (insert f R) ↔ CE a b R) ∧ (CE c d (insert f R) ↔ CE c d R)) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    0 ≤ Z K ∅ ∅ → 0 ≤ Z (insert g K) {e} {e} → 0 ≤ Z (insert e (insert g K)) ∅ ∅ := by
  intro x y F Z h₀ h₁
  have hi : CC {e} + 1 = Nat.card V := by
    simpa only [count_empty,insert_empty_eq] using (fact e (.inl rfl) ∅ (empty_subset _)).1
  apply le_trans (add_nonneg (add_nonneg h₀ h₀) h₁)
  apply le_of_eq
  let U (R B : Finset (Sym2 V)) :=
    if K.card + 1 + 1 + CC R + CC B = Nat.card V + Nat.card V then F R B else 0
  let T (R B : Finset (Sym2 V)) :=
    if K.card + 1 + CC (insert e R) + CC (insert e B) = CC {e} + CC {e}
      then F (insert e R) (insert e B) else 0
  unfold Z
  simp only [empty_union,count_empty,singleton_union,card_insert_of_notMem he,card_insert_of_notMem hg]
  rw [color_insert hg T,color_insert he U,color_insert hg (fun R B => U R (insert e B)),
    color_insert hg (fun R B => U (insert e R) B)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun R hR => ?_
  have ha := mem_powerset.mp hR
  have hb : K \ R ⊆ K := sdiff_subset
  obtain ⟨ha₁,ha₂,ha₃⟩ := fact e (.inl rfl) R ha
  obtain ⟨hb₁,hb₂,hb₃⟩ := fact e (.inl rfl) _ hb
  obtain ⟨hc₁,hc₂,hc₃⟩ := fact g (.inr rfl) R ha
  obtain ⟨hd₁,hd₂,hd₃⟩ := fact g (.inr rfl) _ hb
  have har : CC (insert e R) = CC (insert g R) := by omega
  have hab : CC (insert e (K \ R)) = CC (insert g (K \ R)) := by omega
  have hrt : K.card + 1 + CC (insert e R) + CC (insert e (insert g (K \ R))) = CC {e} + CC {e} ↔
      K.card + 1 + 1 + CC R + CC (insert e (insert g (K \ R))) = Nat.card V + Nat.card V := by omega
  have hbt : K.card + 1 + CC (insert e (insert g R)) + CC (insert e (K \ R)) = CC {e} + CC {e} ↔
      K.card + 1 + 1 + CC (insert e (insert g R)) + CC (K \ R) = Nat.card V + Nat.card V := by omega
  have hmix : K.card + 1 + 1 + CC (insert g R) + CC (insert g (K \ R)) = Nat.card V + Nat.card V ↔
      K.card + CC R + CC (K \ R) = Nat.card V + Nat.card V := by omega
  simp only [T,U,hrt,hbt]
  simp only [har,hab,hmix,F,x,y,ha₂,ha₃,hb₂,hb₃,hc₂,hc₃,hd₂,hd₃]
  ring

end

section Trim
variable {V : Type*} [Finite V] [DecidableEq V]

lemma two_vertex_rel (a b c d : V) (H : Finset (Sym2 V)) (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < H.card → ∀ I, 0 ≤ Z K I I) →
    ((∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
      ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) → 0 ≤ Z H ∅ ∅) → 0 ≤ Z H ∅ ∅ := by
  intro x y F Z small step
  by_cases h : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
      ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H
  · exact step h
  push Not at h
  obtain ⟨v,ha,hb',hc,hd,u,w,huw,hu,hw,hn⟩ := h
  let e := s(v,u)
  let g := s(v,w)
  let K := (H.erase e).erase g
  have he : e ∈ H := hu
  have hg : g ∈ H := hw
  have hne : g ≠ e := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h <;> grind
  have hg' := mem_erase.mpr ⟨hne,hg⟩
  have hk : insert g K = H.erase e := insert_erase hg'
  have ht : insert e (insert g K) = H := by rw [hk,insert_erase he]
  have hv : ∀ t, s(v,t) ∉ K := by
    intro t ht
    obtain ⟨htw,ht⟩ := mem_erase.mp ht
    obtain ⟨htu,ht⟩ := mem_erase.mp ht
    exact hn t (fun h => htu (by rw [h])) (fun h => htw (by rw [h])) ht
  have hh : e ∉ insert g K := by rw [hk];exact notMem_erase _ _
  have h₀ := small K (card_lt_card (ssubset_trans (erase_ssubset hg') (erase_ssubset he))) ∅
  have h₁ := small (H.erase e) (card_lt_card (erase_ssubset he)) {e}
  rw [← hk] at h₁
  rw [← ht]
  refine series_rel a b c d hh (notMem_erase _ _) ?_ h₀ h₁
  intro f hf A hA
  have hp : ∃ t, f = s(v,t) ∧ v ≠ t := by
    rcases hf with rfl | rfl
    · exact ⟨u,rfl,(hb _ _ hu).1⟩
    · exact ⟨w,rfl,(hb _ _ hw).1⟩
  obtain ⟨t,rfl,ht'⟩ := hp
  have hi : ∀ p, s(v,p) ∉ A := fun p h => hv p (hA h)
  exact ⟨by simpa only [if_neg (missing_endpoint hi ht')] using count_insert A v t,
    pendant hi ha hb',pendant hi hc hd⟩

lemma zero_pivot_rel (a b c d : V) (H : Finset (Sym2 V))
    (h : ¬ (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U))) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z H ∅ ∅ = 0 := by
  intro x y F Z
  let w (k : ℕ) := if H.card + k = Nat.card V + Nat.card V then (1:ℝ) else 0
  apply Eq.trans _ (no_pivot_zero H a b c d h w)
  refine sum_congr rfl fun R _ => ?_
  simp only [empty_union,count_empty,F,w,← Nat.add_assoc,x,y]
  split <;> simp

lemma basics_rel (a b c d : V) (H : Finset (Sym2 V)) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < H.card → ∀ I, 0 ≤ Z K I I) →
    (a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H → CE a b H → CE c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
      ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)) → 0 ≤ Z H ∅ ∅) → 0 ≤ Z H ∅ ∅ := by
  intro x y F Z small core
  by_cases hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)
  swap
  · exact le_of_eq (zero_pivot_rel a b c d H hp).symm
  obtain ⟨e,he,U,hU,hx,hy,h₁,h₂⟩ := hp
  have hab : a ≠ b := fun h => hx (h ▸ SimpleGraph.Reachable.rfl)
  have hcd : c ≠ d := fun h => hy (h ▸ SimpleGraph.Reachable.rfl)
  have huv := inc_conn (insert_subset he hU) h₁
  have hwt := inc_conn (insert_subset he hU) h₂
  by_cases heq : s(a,b) = s(c,d)
  · have hxy (R : Finset (Sym2 V)) : x R = y R := by simp only [x,y,equal_query heq]
    refine sum_nonneg fun R _ => ?_
    split
    · unfold F
      rw [hxy,hxy]
      exact mul_self_nonneg _
    · exact le_rfl
  by_cases hax : s(a,b) ∈ H
  · exact top_query a b c d H hax
  by_cases hcy : s(c,d) ∈ H
  · have hh := top_query c d a b H hcy
    refine le_trans hh (le_of_eq ?_)
    refine sum_congr rfl fun R _ => ?_
    dsimp only [F,x,y]
    split <;> first | exact mul_comm _ _ | rfl
  by_cases hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))
  · apply two_vertex_rel a b c d H hb small
    intro hd
    exact core hab hcd heq hax hcy huv hwt hb hd ⟨e,he,U,hU,hx,hy,h₁,h₂⟩
  push Not at hb
  obtain ⟨u,v,huv,hb⟩ := hb
  obtain ⟨r, hr⟩ := special_edge (H := H) (u := u) (v := v) (fun h => hb h.1 h.2)
  have hs := small (H.erase s(u,v)) (card_lt_card (erase_ssubset huv))
  have hw := top_fixed a b c d s(u,v) (H.erase s(u,v)) (notMem_erase _ _) r hr (hs ∅) (hs {s(u,v)})
  rwa [insert_erase huv] at hw

end Trim

theorem sparse_steps (near : H1) (below : H2) :
    ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R)) := by
  intro N T i j k l
  apply (top_sign T i j k l).mp
  refine sparse_induct ?_ T.card N T i j k l rfl ∅
  intro n H a b c d hsp x y F Z small
  apply blocks_rel a b c d H small
  intro hs
  apply interfaces_rel a b c d H hs small
  intro hi
  apply basics_rel a b c d H small
  intro hab hcd he hx hy hu hv hb hd hp
  apply (top_sign H a b c d).mpr
  by_cases ht : 2 * n ≤ H.card + 2 * CC H + 2
  · have h := tight_moment H a b c d hx hu hv (by rw [Nat.card_fin];omega)
    simpa only [Nat.card_fin] using h
  have hn : H.Nonempty := by
    obtain ⟨f,hf,_⟩ := hp
    exact ⟨f,hf⟩
  have hm := core_bound H a b c d hn hb hd
  have hr := rank_size H
  rw [Nat.card_fin] at hm hr
  by_cases hbig : 3 < H.card + CC H - n
  swap
  · by_cases h3 : 2 < H.card + CC H - n
    · have h := triple_forest H a b c d hab hcd he hx hy hu hv hb hd hs
        (by rw [Nat.card_fin];omega) (by rw [Nat.card_fin];omega)
      simpa only [Nat.card_fin] using h
    have h := seven_edge_moment H a b c d hab hx hy hu hb hd hs
      (by rw [Nat.card_fin];omega) (by omega)
    simpa only [Nat.card_fin] using h
  simp only [Nat.card_fin] at hs hi
  by_cases hl : H.card + 2 * CC H + 3 = 2 * n
  · exact near n H a b c d hab hcd he hx hy hu hv hb hd hs hi hm hp hbig hl hsp
  exact below n H a b c d hab hcd he hx hy hu hv hb hd hs hi hm hp hbig (by omega) hsp

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2.H1 := by
  intro near below n H a b c d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact sparse_steps near below n H a b c d

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1
