import OMAReductions.R_Erdos835_johnson_chromaticNumber_R1
import Mathlib

-- Reduction Erdos835.johnson_chromaticNumber.R1.H2.R2 of step Erdos835.johnson_chromaticNumber.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos835_johnson_chromaticNumber_R1_H2_R2

open Finset

/- Fix a k-set A. Every non-base color gives a matching from A to its
complement by looking one exchange away. Two of the matchings have the
same sign. For k = 4 they force a common vertex. For k = 2m ≥ 6 it suffices
to study just two square matrices, recorded m exchanges away from A.

The first open claim concerns common entries. The second concerns common
incidences with sets of size m+1. The key to the second reduction is an
exact count for disjoint colors, proved by a recurrence on the distance
from A. Neither matrix problem quantifies over colorings. -/

/-- Index the rows and columns by m-subsets of two sets of size 2m.
Entries are 2m or -1. A rectangle sums the rows avoiding W over the
columns containing J. Impose a congruence on each such sum, with
the one-point rectangles specifying a matching. Require equal margins,
simultaneous complement symmetry, commutation with Johnson adjacency,
and at most one high entry on each line of an (m+1)-set.

If the relative permutation is an even derangement containing a two-cycle,
the two matrices must have a common high entry in the middle layer. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (2*m+1).Prime →
  ∀ (V : Type) [DecidableEq V] [Fintype V], Fintype.card V = 2*(2*m) →
  ∀ A : Finset V, A.card = 2*m →
    let B : Finset V := Aᶜ
    let R := A.powersetCard m
    let C := B.powersetCard m
    let k : ℤ := ((2*m : ℕ) : ℤ)
    let rect (M : Finset V → Finset V → ℤ) (W J : Finset V) :=
      ∑ T ∈ (A \ W).powersetCard m, ∑ U ∈ (B \ J).powersetCard (m-J.card), M T (J ∪ U)
    let scale (r w : ℕ) : ℤ := (-1 : ℤ)^(m-r) * ((2*m-w-r).choose (m-r) : ℤ)
    let fits (P : ↥A ≃ ↥B) (M : Finset V → Finset V → ℤ) :=
      (∀ W ⊆ A, ∀ J ⊆ B, W.card ≤ J.card → J.card ≤ m →
        ∃ z : ℤ, rect M W J = scale J.card W.card *
          (((2*m+1 : ℕ) : ℤ) * z - ((2*m-W.card).choose J.card : ℤ))) ∧
      (∀ i : ↥A, ∀ j : ↥B,
        rect M ∅ {j.val} / scale 1 0 - rect M {i.val} {j.val} / scale 1 1 =
          if P i = j then k else -1) ∧
      (∀ T ∈ R, (∑ Y ∈ C, M T Y) = (-1 : ℤ)^(m+1)) ∧
      (∀ Y ∈ C, (∑ T ∈ R, M T Y) = (-1 : ℤ)^(m+1)) ∧
      (∀ T ∈ R, ∀ Y ∈ C,
        (M T Y = k ∨ M T Y = -1) ∧ M T Y = M (A \ T) (B \ Y) ∧
        (∑ i ∈ T, ∑ x ∈ A \ T.erase i, M (insert x (T.erase i)) Y) =
          ∑ j ∈ Y, ∑ y ∈ B \ Y.erase j, M T (insert y (Y.erase j))) ∧
      (∀ T ∈ A.powersetCard (m+1), ∀ Y ∈ C, (∑ i ∈ T, M (T.erase i) Y) ≤ (m : ℤ)) ∧
      (∀ T ∈ R, ∀ Y ∈ B.powersetCard (m+1), (∑ j ∈ Y, M T (Y.erase j)) ≤ (m : ℤ))
    ∀ P Q : ↥A ≃ ↥B, (∀ i, P i ≠ Q i) →
      Equiv.Perm.sign (P.trans Q.symm) = 1 →
      (∃ i j, i ≠ j ∧ P i = Q j ∧ P j = Q i) →
      ∀ M N, fits P M → fits Q N →
        ∃ T ∈ R, ∃ Y ∈ C,
          M T Y = k ∧ N T Y = k

/-- Suppose the relative permutation is an even derangement without
a two-cycle and the two central matrices have disjoint high entries.
For each column count the (m+1)-sets containing a high row from each
matrix. The total over columns must exceed the indicated bound.
For example at m = 3 this asks for more than 96 such incidences. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (2*m+1).Prime →
  ∀ (V : Type) [DecidableEq V] [Fintype V], Fintype.card V = 2*(2*m) →
  ∀ A : Finset V, A.card = 2*m →
    let B : Finset V := Aᶜ
    let R := A.powersetCard m
    let C := B.powersetCard m
    let k : ℤ := ((2*m : ℕ) : ℤ)
    let rect (M : Finset V → Finset V → ℤ) (W J : Finset V) :=
      ∑ T ∈ (A \ W).powersetCard m, ∑ U ∈ (B \ J).powersetCard (m-J.card), M T (J ∪ U)
    let scale (r w : ℕ) : ℤ := (-1 : ℤ)^(m-r) * ((2*m-w-r).choose (m-r) : ℤ)
    let fits (P : ↥A ≃ ↥B) (M : Finset V → Finset V → ℤ) :=
      (∀ W ⊆ A, ∀ J ⊆ B, W.card ≤ J.card → J.card ≤ m →
        ∃ z : ℤ, rect M W J = scale J.card W.card *
          (((2*m+1 : ℕ) : ℤ) * z - ((2*m-W.card).choose J.card : ℤ))) ∧
      (∀ i : ↥A, ∀ j : ↥B,
        rect M ∅ {j.val} / scale 1 0 - rect M {i.val} {j.val} / scale 1 1 =
          if P i = j then k else -1) ∧
      (∀ T ∈ R, (∑ Y ∈ C, M T Y) = (-1 : ℤ)^(m+1)) ∧
      (∀ Y ∈ C, (∑ T ∈ R, M T Y) = (-1 : ℤ)^(m+1)) ∧
      (∀ T ∈ R, ∀ Y ∈ C,
        (M T Y = k ∨ M T Y = -1) ∧ M T Y = M (A \ T) (B \ Y) ∧
        (∑ i ∈ T, ∑ x ∈ A \ T.erase i, M (insert x (T.erase i)) Y) =
          ∑ j ∈ Y, ∑ y ∈ B \ Y.erase j, M T (insert y (Y.erase j))) ∧
      (∀ T ∈ A.powersetCard (m+1), ∀ Y ∈ C, (∑ i ∈ T, M (T.erase i) Y) ≤ (m : ℤ)) ∧
      (∀ T ∈ R, ∀ Y ∈ B.powersetCard (m+1), (∑ j ∈ Y, M T (Y.erase j)) ≤ (m : ℤ))
    ∀ P Q : ↥A ≃ ↥B, (∀ i, P i ≠ Q i) →
      Equiv.Perm.sign (P.trans Q.symm) = 1 →
      (¬ ∃ i j, i ≠ j ∧ P i = Q j ∧ P j = Q i) →
      ∀ M N, fits P M → fits Q N →
        (∀ T ∈ R, ∀ Y ∈ C,
          M T Y = k → N T Y ≠ k) →
        let b : ℤ := ((2*m-1).choose (m-1) : ℤ)
        let n : ℤ := ∑ Y ∈ C, ∑ T ∈ A.powersetCard (m+1),
          if (∃ t ∈ T, M (T.erase t) Y = k) ∧
             (∃ t ∈ T, N (T.erase t) Y = k) then 1 else 0
        2*(m : ℤ)*b*((2*(m : ℤ)-1)*b + 2*m*(-1 : ℤ)^(m+1)) <
          (2*(m : ℤ)+1)*(2*(m : ℤ)-1)*n

variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}

-- For a single color use weights k and -1. Every (k-1)-set has k+1 extensions,
-- one of each color. Start by deriving the consequences of their sum being zero.
private def level (V : Type) [Fintype V] (k : ℕ) := (univ : Finset V).powersetCard k

private lemma in_level (A : Finset V) : A ∈ level V k ↔ A.card = k := by
  simp [level]

private def face (k : ℕ) (f : Finset V → ℤ) (S : Finset V) :=
  ∑ B ∈ level V k, if S ⊆ B then f B else 0

private def harm (k : ℕ) (f : Finset V → ℤ) : Prop :=
  ∀ S : Finset V, S.card+1 = k → face k f S = 0

private lemma face_top (f : Finset V → ℤ) (S : Finset V) (h : S.card = k) : face k f S = f S := by
  unfold face
  rw [sum_eq_single_of_mem S ((in_level S).mpr h)]
  · simp
  intro B hb ne
  exact if_neg fun p => ne (eq_of_subset_of_card_le p (by rw [(in_level B).mp hb,h])).symm

private lemma lift_sum (k : ℕ) (f : Finset V → ℤ) (S : Finset V) :
    ∑ i ∈ Sᶜ, face k f (insert i S) = ((k-S.card : ℕ) : ℤ) * face k f S := by
  unfold face
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro B hb
  by_cases sb : S ⊆ B
  · simp only [insert_subset_iff,sb,and_true,if_true]
    rw [← sum_filter]
    have eq : Sᶜ.filter (fun i => i ∈ B) = B \ S := by ext i; simp [and_comm]
    rw [eq,sum_const,card_sdiff_of_subset sb,(in_level B).mp hb,nsmul_eq_mul]
  · simp [insert_subset_iff,sb]

-- Count chains through a face of size less than k. Each extension to a k-set
-- occurs once for each point of the difference.
private lemma face_zero {f : Finset V → ℤ} (p : harm k f) (S : Finset V) (hs : S.card < k) :
    face k f S = 0 := by
  by_cases h : S.card+1 = k
  · exact p S h
  have z : ∑ i ∈ Sᶜ, face k f (insert i S) = 0 := by
    apply sum_eq_zero
    intro i hi
    have fresh := mem_compl.mp hi
    exact face_zero p (insert i S) (by rw [card_insert_of_notMem fresh]; omega)
  rw [lift_sum] at z
  have pos : 0 < ((k - S.card : ℕ) : ℤ) := by omega
  exact (mul_eq_zero.mp z).resolve_left (ne_of_gt pos)
termination_by k - S.card
decreasing_by rw [card_insert_of_notMem fresh]; omega

private def box (k : ℕ) (f : Finset V → ℤ) (S I : Finset V) :=
  ∑ B ∈ level V k, if S ⊆ B ∧ Disjoint I B then f B else 0

private lemma sieve (k : ℕ) (f : Finset V → ℤ) (S I : Finset V) :
    box k f S I = ∑ T ∈ I.powerset, (-1 : ℤ)^T.card * face k f (S ∪ T) := by
  unfold box face
  simp_rw [mul_sum]
  rw [sum_comm (s := I.powerset)]
  apply sum_congr rfl
  intro B _
  by_cases u : S ⊆ B
  · simp only [union_subset_iff,u,true_and,mul_ite,mul_zero]
    rw [← sum_filter]
    have eq : I.powerset.filter (fun x => x ⊆ B) = (I ∩ B).powerset := by
      ext t
      simp only [mem_filter,mem_powerset,subset_inter_iff]
    rw [eq,← sum_mul,sum_powerset_neg_one_pow_card]
    simp only [disjoint_iff_inter_eq_empty,ite_mul,one_mul,zero_mul]
  · simp [union_subset_iff,u]

private lemma face_large (f : Finset V → ℤ) (S : Finset V) (h : k < S.card) : face k f S = 0 := by
  apply sum_eq_zero
  intro B hb
  have eq := (in_level B).mp hb
  exact if_neg fun p => (not_le.mpr h) ((card_le_card p).trans_eq eq)

-- Inclusion-exclusion on the forbidden points kills all terms below level k.
private lemma reflect_sum {f : Finset V → ℤ} (p : harm k f) (S I : Finset V)
    (dis : Disjoint S I) {r : ℕ} (size : S.card+r = k) :
    box k f S I = (-1 : ℤ)^r * ∑ T ∈ I.powersetCard r, f (S ∪ T) := by
  rw [sieve,mul_sum]
  have eq : I.powersetCard r = I.powerset.filter (fun T => T.card = r) := by
    ext T
    simp [mem_powersetCard]
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro T ht
  have mass := card_union_of_disjoint (dis.mono_right (mem_powerset.mp ht))
  split
  · rename_i he
    rw [he,face_top f _ (by omega)]
  · rcases lt_trichotomy (S ∪ T).card k with h|h|h
    · rw [face_zero p _ h,mul_zero]
    · omega
    · rw [face_large f _ h,mul_zero]

private lemma reflect_box {f : Finset V → ℤ} (p : harm k f) (S I : Finset V)
    (dis : Disjoint S I) {r : ℕ} (size : S.card+r = k) :
    (∑ T ∈ (S ∪ I)ᶜ.powersetCard r, f (S ∪ T)) =
      (-1 : ℤ)^r * ∑ T ∈ I.powersetCard r, f (S ∪ T) := by
  rw [← reflect_sum p S I dis size]
  unfold box
  rw [← sum_filter]
  apply sum_bij' (fun T _ => S ∪ T) (fun B _ => B \ S)
  · intro T ht
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
    have q : Disjoint (S ∪ I) T := by
      rw [disjoint_left]
      exact fun i hi h => mem_compl.mp (ts h) hi
    rw [mem_filter,in_level,card_union_of_disjoint (disjoint_union_left.mp q).1,tc]
    exact ⟨size,subset_union_left,disjoint_union_right.mpr ⟨dis.symm,(disjoint_union_left.mp q).2⟩⟩
  · intro B hb
    rw [mem_filter,in_level] at hb
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro i hi
      obtain ⟨ib,ns⟩ := mem_sdiff.mp hi
      exact mem_compl.mpr (fun h => (mem_union.mp h).elim ns
        (fun w => disjoint_left.mp hb.2.2 w ib))
    · rw [card_sdiff_of_subset hb.2.1,hb.1]
      omega
  · intro T ht
    have q := (mem_powersetCard.mp ht).1
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h,fun x => mem_compl.mp (q h) (mem_union_left _ x)⟩⟩
  · intro B hb
    exact union_sdiff_of_subset (mem_filter.mp hb).2.1
  · intro T ht
    rfl

private lemma row_sum {f : Finset V → ℤ} (p : harm k f) {A I : Finset V}
    (ha : A.card = k) (sub : I ⊆ A) :
    ∑ T ∈ Aᶜ.powersetCard I.card, f ((A \ I) ∪ T) = (-1 : ℤ)^I.card * f A := by
  have dis : Disjoint (A \ I) I := disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 y
  have n := card_le_card sub
  have eq := reflect_box p (A \ I) I dis (r := I.card)
    (by rw [card_sdiff_of_subset sub]; omega)
  simpa only [sdiff_union_of_subset sub,powersetCard_self,sum_singleton] using eq

-- In particular each weight is unchanged under complementation for even k.
private lemma anti {f : Finset V → ℤ} (p : harm k f) (hv : Fintype.card V = 2*k)
    {A : Finset V} (ha : A.card = k) : f Aᶜ = (-1 : ℤ)^k * f A := by
  have same : A.card = Aᶜ.card := by rw [card_compl,hv]; omega
  have r := row_sum p ha (Subset.rfl : A ⊆ A)
  rw [same,powersetCard_self,sum_singleton,← same,ha] at r
  simpa using r

private lemma reflected_slice {f : Finset V → ℤ} (p : harm k f)
    {A I J : Finset V} (ha : A.card = k) (ia : I ⊆ A) (ja : J ⊆ Aᶜ)
    (sz : J.card ≤ I.card) :
    (∑ U ∈ (Aᶜ \ J).powersetCard (I.card - J.card), f ((A \ I) ∪ J ∪ U)) =
    (-1 : ℤ)^(I.card-J.card) *
      ∑ W ∈ I.powersetCard J.card, f ((A \ W) ∪ J) := by
  have dj : Disjoint A J := disjoint_left.mpr fun _ x y => mem_compl.mp (ja y) x
  have dis : Disjoint ((A \ I) ∪ J) I :=
    disjoint_union_left.mpr ⟨disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 y,
      dj.symm.mono_right ia⟩
  have eq : ((A \ I) ∪ J ∪ I)ᶜ = Aᶜ \ J := by
    rw [union_right_comm,sdiff_union_of_subset ia]
    ext t
    simp
  have len : ((A \ I) ∪ J).card + (I.card - J.card) = k := by
    have le := card_le_card ia
    rw [card_union_of_disjoint (dj.mono_left sdiff_subset),card_sdiff_of_subset ia]
    omega
  have z := reflect_box p _ _ dis len
  rw [eq] at z
  rw [z]
  congr 1
  apply sum_bij' (fun U _ => I \ U) (fun W _ => I \ W)
  · intro U hu
    obtain ⟨ui,uc⟩ := mem_powersetCard.mp hu
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset ui];omega⟩
  · intro W hw
    obtain ⟨wi,wc⟩ := mem_powersetCard.mp hw
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset wi,wc]⟩
  · intro U h
    rw [sdiff_sdiff_self_left,inter_eq_right.mpr (mem_powersetCard.mp h).1]
  · intro W h
    rw [sdiff_sdiff_self_left,inter_eq_right.mpr (mem_powersetCard.mp h).1]
  · intro U h
    have ua := (mem_powersetCard.mp h).1.trans ia
    congr 1
    ext t
    simp only [mem_union,mem_sdiff]
    have := @ua t
    tauto

private lemma count_above (A I : Finset V) (m : ℕ) (ia : I ⊆ A) (im : I.card ≤ m) :
    ((A.powersetCard m).filter fun T => I ⊆ T).card =
      (A.card - I.card).choose (m - I.card) := by
  rw [← card_sdiff_of_subset ia,← card_powersetCard]
  apply card_bij' (fun T _ => T \ I) (fun U _ => I ∪ U)
  · intro T ht
    obtain ⟨h,u⟩ := mem_filter.mp ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ta (Subset.refl _),
      by rw [card_sdiff_of_subset u,tc]⟩
  · intro U hu
    obtain ⟨s,c⟩ := mem_powersetCard.mp hu
    have d : Disjoint I U := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (s y)).2 x
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset ia (s.trans sdiff_subset),?_⟩,
      subset_union_left⟩
    rw [card_union_of_disjoint d]
    omega
  · intro T ht
    exact union_sdiff_of_subset (mem_filter.mp ht).2
  · intro U hu
    have s := (mem_powersetCard.mp hu).1
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun x => x.1.resolve_left x.2,fun h => ⟨Or.inr h,(mem_sdiff.mp (s h)).2⟩⟩

private lemma sum_above (A : Finset V) (g : Finset V → ℤ) {r m : ℕ} (h : r ≤ m) :
    ∑ T ∈ A.powersetCard m, ∑ I ∈ T.powersetCard r, g I =
      ((A.card - r).choose (m-r) : ℤ) * ∑ I ∈ A.powersetCard r, g I := by
  have eq (T : Finset V) (ht : T ∈ A.powersetCard m) :
      T.powersetCard r = (A.powersetCard r).filter fun I => I ⊆ T := by
    have ta := (mem_powersetCard.mp ht).1
    ext I
    simp only [mem_powersetCard,mem_filter]
    exact ⟨fun p => ⟨⟨p.1.trans ta,p.2⟩,p.1⟩,fun p => ⟨p.2,p.1.2⟩⟩
  apply Eq.trans (b := ∑ T ∈ A.powersetCard m, ∑ I ∈ A.powersetCard r, if I ⊆ T then g I else 0)
  · apply sum_congr rfl
    intro T ht
    rw [eq T ht,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro I hi
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  rw [← sum_filter,sum_const,count_above A I m ia (ic.trans_le h),ic,nsmul_eq_mul]

private lemma recover (A R : Finset V) (g : Finset V → ℤ) (ra : R ⊆ A) :
    ∑ W ∈ R.powerset, (-1 : ℤ)^W.card * (∑ I ∈ (A \ W).powersetCard R.card, g I) = g R := by
  let L := A.powersetCard R.card
  have eq (W : Finset V) (hw : W ∈ R.powerset) :
      (A \ W).powersetCard R.card = L.filter fun I => W ⊆ R \ I := by
    ext I
    simp only [L,mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨p,c⟩
      exact ⟨⟨p.trans sdiff_subset,c⟩,fun x hx => mem_sdiff.mpr
        ⟨mem_powerset.mp hw hx,fun h => (mem_sdiff.mp (p h)).2 hx⟩⟩
    · rintro ⟨⟨p,c⟩,q⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨p hx,fun h => (mem_sdiff.mp (q h)).2 hx⟩,c⟩
  apply Eq.trans (b := ∑ W ∈ R.powerset, ∑ I ∈ L,
      if W ⊆ R \ I then (-1 : ℤ)^W.card * g I else 0)
  · apply sum_congr rfl
    intro W hw
    rw [eq W hw,mul_sum,sum_filter]
  rw [sum_comm]
  have one (I : Finset V) :
      (∑ W ∈ R.powerset, if W ⊆ R \ I then (-1 : ℤ)^W.card * g I else 0) =
      if R ⊆ I then g I else 0 := by
    rw [← sum_filter]
    have ee : R.powerset.filter (fun W => W ⊆ R \ I) = (R \ I).powerset := by
      ext W
      simp only [mem_filter,mem_powerset]
      exact ⟨fun p => p.2,fun p => ⟨p.trans sdiff_subset,p⟩⟩
    rw [ee,← sum_mul,sum_powerset_neg_one_pow_card]
    simp only [sdiff_eq_empty_iff_subset,ite_mul,one_mul,zero_mul]
  simp_rw [one]
  rw [sum_eq_single_of_mem R (show R ∈ L from mem_powersetCard.mpr ⟨ra,rfl⟩)]
  · simp
  intro I hi ne
  exact if_neg fun p => ne (eq_of_subset_of_card_le p (mem_powersetCard.mp hi).2.le).symm

-- A is the base vertex. T records the points removed and Y the points added.
-- The open claims use only the square with both coordinates of size m.
private def center (A : Finset V) (f : Finset V → ℤ) (T Y : Finset V) := f ((A \ T) ∪ Y)

private def rect (m : ℕ) (A : Finset V) (M : Finset V → Finset V → ℤ) (W J : Finset V) :=
  ∑ T ∈ (A \ W).powersetCard m, ∑ U ∈ (Aᶜ \ J).powersetCard (m-J.card), M T (J ∪ U)

private def scale (m r w : ℕ) : ℤ := (-1 : ℤ)^(m-r) * ((2*m-w-r).choose (m-r) : ℤ)

private def decode (m : ℕ) (A : Finset V) (M : Finset V → Finset V → ℤ) (R J : Finset V) :=
  ∑ W ∈ R.powerset, (-1 : ℤ)^W.card * (rect m A M W J / scale m J.card W.card)

-- Reflect each row, then count the rows containing a given smaller index.
-- The coefficient exactly accounts for the multiplicity, including the sign.
private lemma extract {m : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    {A W J : Finset V} (ha : A.card = 2*m) (wa : W ⊆ A) (ja : J ⊆ Aᶜ) (h : J.card ≤ m) :
    rect m A (center A f) W J = scale m J.card W.card *
      (∑ I ∈ (A \ W).powersetCard J.card, f ((A \ I) ∪ J)) := by
  unfold rect scale
  have e := sum_above (A \ W) (fun I => f ((A \ I) ∪ J)) h
  rw [card_sdiff_of_subset wa,ha] at e
  rw [mul_assoc,← e,mul_sum]
  apply sum_congr rfl
  intro T ht
  obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
  have b := reflected_slice p ha (ta.trans sdiff_subset) ja (h.trans_eq tc.symm)
  rw [tc] at b
  simpa only [center,union_assoc] using b

private lemma scale_ne {m r w : ℕ} (hr : r ≤ m) (hw : w ≤ r) : scale m r w ≠ 0 := by
  have pos : 0 < (2*m-w-r).choose (m-r) := Nat.choose_pos (by omega)
  unfold scale
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast pos.ne')

-- Divide by those multiplicities and invert the remaining avoidance sums.
-- The singleton case reads the matching directly off the central matrix.
private lemma lower_slice {m : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    {A R J : Finset V} (ha : A.card = 2*m) (ra : R ⊆ A) (ja : J ⊆ Aᶜ)
    (sz : R.card = J.card) (h : J.card ≤ m) :
    decode m A (center A f) R J = f ((A \ R) ∪ J) := by
  unfold decode
  have b := recover A R (fun I => f ((A \ I) ∪ J)) ra
  rw [sz] at b
  refine Eq.trans ?_ b
  apply sum_congr rfl
  intro W hw
  have wr := mem_powerset.mp hw
  have nz := scale_ne h ((card_le_card wr).trans_eq sz)
  rw [extract p ha (wr.trans ra) ja h,Int.mul_ediv_cancel_left _ nz]

private def valid (k : ℕ) (c : Finset V → Fin (k+1)) : Prop :=
  ∀ S B : Finset V, S.card = k → B.card = k → (S ∩ B).card+1 = k → c S ≠ c B

private def mark (k : ℕ) (c : Finset V → Fin (k+1)) (a : Fin (k+1)) (S : Finset V) : ℤ :=
  if c S = a then (k : ℤ) else -1

private lemma face_insert (f : Finset V → ℤ) (S : Finset V) (hs : S.card+1 = k) :
    face k f S = ∑ i ∈ Sᶜ, f (insert i S) := by
  have b := lift_sum k f S
  rw [show k - S.card = 1 by omega,Nat.cast_one,one_mul] at b
  rw [← b]
  apply sum_congr rfl
  intro i hi
  exact face_top f _ (by rw [card_insert_of_notMem (mem_compl.mp hi),hs])

private lemma centered_harm {c : Finset V → Fin (k+1)} (v : valid k c)
    (hv : Fintype.card V = 2*k) (a : Fin (k+1)) : harm k (mark k c a) := by
  intro S hs
  rw [face_insert _ _ hs]
  let u (i : V) := c (insert i S)
  have inj : Set.InjOn u ↑(Sᶜ : Finset V) := by
    intro i hi j hj e
    have io : i ∉ S := mem_compl.mp hi
    have jo : j ∉ S := mem_compl.mp hj
    by_contra ne
    have b : insert i S ∩ insert j S = S := by ext x; simp; grind
    exact v _ _ (by rw [card_insert_of_notMem io,hs])
      (by rw [card_insert_of_notMem jo,hs]) (by rw [b,hs]) e
  have all : Sᶜ.image u = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj,card_compl,hv,Fintype.card_fin]
    omega
  have z : ∑ x : Fin (k+1), (if x = a then (k : ℤ) else -1) = 0 := by
    have eq (x : Fin (k+1)) : (if x = a then (k : ℤ) else -1) =
        (if x = a then (k : ℤ)+1 else 0) - 1 := by split <;> omega
    simp only [eq,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    omega
  rw [← all,sum_image inj] at z
  exact z

private lemma swapped_size {A I J : Finset V} (ha : A.card = k)
    (ia : I ⊆ A) (ja : J ⊆ Aᶜ) (sz : I.card = J.card) :
    ((A \ I) ∪ J).card = k := by
  have d : Disjoint (A \ I) J :=
    disjoint_left.mpr fun _ a b => mem_compl.mp (ja b) (mem_sdiff.mp a).1
  have l := card_le_card ia
  rw [card_union_of_disjoint d,card_sdiff_of_subset ia]
  omega

private lemma turn {m : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    (hv : Fintype.card V = 2*(2*m)) {A I J : Finset V} (ha : A.card = 2*m)
    (ia : I ⊆ A) (ja : J ⊆ Aᶜ) (sz : I.card = J.card) :
    center Aᶜ f J I = center A f I J := by
  have b := anti p hv (swapped_size ha ia ja sz)
  have e : ((A \ I) ∪ J)ᶜ = (Aᶜ \ J) ∪ I := by
    ext x
    have l : x ∈ I → x ∈ A := fun h => ia h
    have r : x ∈ J → x ∉ A := fun h => mem_compl.mp (ja h)
    simp only [mem_union,mem_compl,mem_sdiff]
    tauto
  rw [e,pow_mul,show (-1 : ℤ)^2 = 1 by norm_num,one_pow,one_mul] at b
  exact b

private lemma reflect_matrix {m : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    (hv : Fintype.card V = 2*(2*m)) {A : Finset V} (ha : A.card = 2*m)
    (T : Finset V) (ht : T ∈ A.powersetCard m)
    (Y : Finset V) (hy : Y ∈ Aᶜ.powersetCard m) :
    center A f T Y = center A f (A \ T) (Aᶜ \ Y) := by
  obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
  obtain ⟨ya,yc⟩ := mem_powersetCard.mp hy
  rw [← turn p hv ha ta ya (tc.trans yc.symm)]
  unfold center
  rw [sdiff_sdiff_self_left,inter_eq_right.mpr ta,union_comm]

private lemma one_out {c : Finset V → Fin (k+1)} (v : valid k c) (hv : Fintype.card V = 2*k)
    (a : Fin (k+1)) {A : Finset V} (ha : A.card = k) (other : a ≠ c A) (i : ↥A) :
    ∃ j : ↥(Aᶜ : Finset V), c (insert j.val (A.erase i.val)) = a := by
  let S := A.erase i.val
  have hs : S.card+1 = k := (card_erase_add_one i.property).trans ha
  let u (x : V) := c (insert x S)
  have inj : Set.InjOn u ↑(Sᶜ : Finset V) := by
    intro x hx y hy e
    have io : x ∉ S := mem_compl.mp hx
    have jo : y ∉ S := mem_compl.mp hy
    by_contra ne
    have b : insert x S ∩ insert y S = S := by ext z; simp; grind
    exact v _ _ (by rw [card_insert_of_notMem io,hs])
      (by rw [card_insert_of_notMem jo,hs]) (by rw [b,hs]) e
  have all : Sᶜ.image u = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj,card_compl,hv,Fintype.card_fin]
    omega
  obtain ⟨x,hx,eq⟩ := mem_image.mp (show a ∈ Sᶜ.image u by rw [all];exact mem_univ _)
  have out : x ∉ A := by
    intro h
    have xi : x = i.val := by
      by_contra ne
      exact mem_compl.mp hx (mem_erase.mpr ⟨ne,h⟩)
    apply other
    simpa [u,S,xi,insert_erase i.property] using eq.symm
  exact ⟨⟨x,mem_compl.mpr out⟩,eq⟩

-- A color other than the base color appears exactly once in each row and
-- column at radius one. Regard these appearances as a bijection.
private lemma match_one {c : Finset V → Fin (k+1)} (v : valid k c) (hv : Fintype.card V = 2*k)
    (a : Fin (k+1)) {A : Finset V} (ha : A.card = k) (other : a ≠ c A) :
    ∃ P : ↥A ≃ ↥(Aᶜ : Finset V), ∀ i : ↥A, ∀ j : ↥(Aᶜ : Finset V),
      c (insert j.val (A.erase i.val)) = a ↔ P i = j := by
  choose t ht using one_out v hv a ha other
  have sz (i : ↥A) : (A.erase i.val).card+1 = k := (card_erase_add_one i.property).trans ha
  have size (i : ↥A) (j : ↥(Aᶜ : Finset V)) : (insert j.val (A.erase i.val)).card = k :=
    (card_insert_of_notMem (fun h => mem_compl.mp j.property (mem_erase.mp h).2)).trans (sz i)
  have inj : Function.Injective t := by
    intro i j h
    by_contra ij
    have neq : i.val ≠ j.val := fun e => ij (Subtype.ext e)
    have b : insert (t i).val (A.erase i.val) ∩ insert (t i).val (A.erase j.val)
        = insert (t i).val ((A.erase i.val).erase j.val) := by ext x; simp; tauto
    have jmem : j.val ∈ A.erase i.val := mem_erase.mpr ⟨Ne.symm neq,j.property⟩
    have out : (t i).val ∉ (A.erase i.val).erase j.val :=
      fun u => mem_compl.mp (t i).property (mem_erase.mp (mem_erase.mp u).2).2
    apply v _ _ (size i (t i)) (size j (t i)) _
    · rw [ht,h,ht]
    · rw [b,card_insert_of_notMem out,card_erase_add_one jmem,sz]
  have bij : Function.Bijective t := by
    refine (Fintype.bijective_iff_injective_and_card t).mpr ⟨inj,?_⟩
    rw [Fintype.card_coe,Fintype.card_coe,card_compl,hv,ha]
    omega
  refine ⟨Equiv.ofBijective t bij,?_⟩
  intro i j
  change _ ↔ t i = j
  constructor
  · intro e
    by_contra h
    have neq : (t i).val ≠ j.val := fun p => h (Subtype.ext p)
    have b : insert (t i).val (A.erase i.val) ∩ insert j.val (A.erase i.val)
        = A.erase i.val := by ext x; simp; grind
    exact v _ _ (size i (t i)) (size i j) (by rw [b,sz]) ((ht i).trans e.symm)
  · rintro rfl
    exact ht i

-- Compare each bijection to one fixed bijection. There are only two signs.
private lemma pair_sign {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Z]
    (e : Z → (X ≃ Y)) (n : 2 < Fintype.card Z) :
    ∃ a b : Z, a ≠ b ∧ Equiv.Perm.sign ((e a).trans (e b).symm) = 1 := by
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Z by omega)
  let d (a : Z) := (e a).trans (e z).symm
  obtain ⟨a,b,ne,s⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => Equiv.Perm.sign (d a)) (by rw [Fintype.card_units_int];exact n)
  refine ⟨a,b,ne,?_⟩
  have eq : (e a).trans (e b).symm = (d a).trans (d b).symm := by
    ext x
    simp [d]
  rw [eq,Equiv.Perm.sign_trans,Equiv.Perm.sign_symm,s,Int.units_mul_self]

private lemma two_cycle_four {X Y : Type} [DecidableEq X] [Fintype X]
    (card : Fintype.card X = 4) (P Q : X ≃ Y)
    (diff : ∀ i, P i ≠ Q i) (par : Equiv.Perm.sign (P.trans Q.symm) = 1) :
    ∃ i j, i ≠ j ∧ P i = Q j ∧ P j = Q i := by
  have tiny : ∀ p : Equiv.Perm (Fin 4), (∀ i, p i ≠ i) →
      Equiv.Perm.sign p = 1 → p (p 0) = 0 := by decide +kernel
  let e := Fintype.equivFinOfCardEq card
  let p := P.trans Q.symm
  have off (i : X) : p i ≠ i := by
    intro h
    apply diff i
    simpa [p] using congrArg Q h
  have con (x : X) : e (p x) = e.permCongr p (e x) := by simp
  have ne (j : Fin 4) : e.permCongr p j ≠ j := by
    rw [Equiv.permCongr_apply]
    intro q
    exact off (e.symm j) (e.injective (q.trans (e.apply_symm_apply j).symm))
  have good : Equiv.Perm.sign (e.permCongr p) = 1 :=
    (Equiv.Perm.sign_eq_sign_of_equiv _ _ e con).symm.trans par
  let i := e.symm 0
  have inv : p (p i) = i := by
    apply e.injective
    rw [con,con,show e i = 0 by simp [i]]
    exact tiny _ ne good
  refine ⟨i,p i,Ne.symm (off i),?_,?_⟩
  · simp [p]
  · simpa only [p,Equiv.trans_apply,Equiv.apply_symm_apply] using congrArg Q inv

private lemma outside_second {c : Finset V → Fin (k+1)} (v : valid k c)
    {A : Finset V} (ha : A.card = k) {i j x : V} (ia : i ∈ A) (ja : j ∈ A)
    (ij : i ≠ j) (xo : x ∉ A)
    {Y : Finset V} (ya : Y ⊆ Aᶜ) (yc : Y.card = 2)
    (same : c ((A \ {i,j}) ∪ Y) = c (insert x (A.erase i))) : x ∉ Y := by
  have ta : ({i,j} : Finset V) ⊆ A := insert_subset_iff.mpr ⟨ia,singleton_subset_iff.mpr ja⟩
  have tc : ({i,j} : Finset V).card = 2 := by simp [ij]
  have b := card_le_card ta
  intro xy
  have n : x ∉ A \ {i,j} := fun h => xo (mem_sdiff.mp h).1
  have e : ((A \ {i,j}) ∪ Y) ∩ insert x (A.erase i) = insert x (A \ {i,j}) := by
    ext t
    have out : t ∈ Y → t ∉ A := fun h => mem_compl.mp (ya h)
    simp only [mem_insert,mem_union,mem_inter,mem_sdiff,mem_singleton,mem_erase]
    by_cases tx : t = x
    · subst t; simp [xy]
    · tauto
  apply v _ _ (swapped_size ha ta ya (tc.trans yc.symm))
    (by rw [card_insert_of_notMem (fun h => xo (mem_erase.mp h).2),card_erase_add_one ia,ha]) _ same
  rw [e,card_insert_of_notMem n,card_sdiff_of_subset ta]
  omega

-- At k = 4 the only possible replacement for a pair is the complement
-- of the two matched points. A relative two-cycle forces a collision.
private lemma force_four {c : Finset V → Fin (4+1)} (v : valid 4 c)
    (hv : Fintype.card V = 2*4) {A : Finset V} (ha : A.card = 4)
    (a : Fin (4+1)) (other : a ≠ c A) (P : ↥A ≃ ↥(Aᶜ : Finset V))
    (matchP : ∀ i : ↥A, ∀ j : ↥(Aᶜ : Finset V),
      c (insert j.val (A.erase i.val)) = a ↔ P i = j)
    {i j : ↥A} (ij : i ≠ j) :
    c ((A \ {i.val,j.val}) ∪ (Aᶜ \ {(P i).val,(P j).val})) = a := by
  let I := ({i.val,j.val} : Finset V)
  have ia : I ⊆ A := insert_subset_iff.mpr ⟨i.property,singleton_subset_iff.mpr j.property⟩
  have ne : i.val ≠ j.val := fun h => ij (Subtype.ext h)
  have pn : (P i).val ≠ (P j).val := fun h => ij (P.injective (Subtype.ext h))
  have ic : I.card = 2 := by simp [I,ne]
  have ac : Aᶜ.card = 4 := by rw [card_compl,hv,ha]
  have ex : ∃ Y ∈ Aᶜ.powersetCard 2, c ((A \ I) ∪ Y) = a := by
    by_contra! bad
    have r := row_sum (centered_harm v hv a) ha ia
    rw [ic] at r
    have l : (∑ Y ∈ Aᶜ.powersetCard 2, mark 4 c a ((A \ I) ∪ Y)) =
        ∑ _Y ∈ Aᶜ.powersetCard 2, (-1 : ℤ) := by
      exact sum_congr rfl fun y hy => if_neg (bad y hy)
    rw [l,sum_const,card_powersetCard,ac] at r
    norm_num [mark,Ne.symm other,Nat.choose] at r
  obtain ⟨Y,hY,cy⟩ := ex
  obtain ⟨ya,yc⟩ := mem_powersetCard.mp hY
  have noI : (P i).val ∉ Y := outside_second v ha i.property j.property ne
    (mem_compl.mp (P i).property) ya yc (cy.trans ((matchP i (P i)).mpr rfl).symm)
  have noJ : (P j).val ∉ Y := by
    apply outside_second v ha j.property i.property (Ne.symm ne)
      (mem_compl.mp (P j).property) ya yc
    rw [pair_comm]
    exact cy.trans ((matchP j (P j)).mpr rfl).symm
  have h : Y = Aᶜ \ {(P i).val,(P j).val} := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_sdiff.mpr ⟨ya hy,by
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl) <;> contradiction⟩
    · have b : ({(P i).val,(P j).val} : Finset V) ⊆ Aᶜ :=
        insert_subset_iff.mpr ⟨(P i).property,singleton_subset_iff.mpr (P j).property⟩
      rw [card_sdiff_of_subset b,ac,yc]
      simp [pn]
  rw [← h]
  exact cy

-- Operators on the subsets of one half of the ground set.
private def rise (f : Finset V → ℤ) (T : Finset V) := ∑ t ∈ T, f (T.erase t)
private def dropAt (A : Finset V) (g : Finset V → ℤ) (I : Finset V) := ∑ i ∈ A \ I, g (insert i I)

private lemma sum_lower (f : Finset V → ℤ) (T : Finset V) {r : ℕ} (tc : T.card = r + 1) :
    rise f T = ∑ I ∈ T.powersetCard r, f I := by
  apply sum_bij (fun t _ => T.erase t)
  · intro t ht
    exact mem_powersetCard.mpr ⟨erase_subset t T,by rw [card_erase_of_mem ht,tc];omega⟩
  · intro x hx y hy e
    by_contra ne
    have h : x ∈ T.erase y := mem_erase.mpr ⟨ne,hx⟩
    rw [← e] at h
    exact notMem_erase _ _ h
  · intro I hi
    obtain ⟨it,ic⟩ := mem_powersetCard.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ I).card by
      rw [card_sdiff_of_subset it,tc,ic];omega)
    obtain ⟨xt,xi⟩ := mem_sdiff.mp hx
    refine ⟨x,xt,?_⟩
    have b : I ⊆ T.erase x := fun y hy => mem_erase.mpr
      ⟨fun e => xi (e ▸ hy),it hy⟩
    exact (eq_of_subset_of_card_le b (by rw [card_erase_of_mem xt,tc,ic];omega)).symm
  · intro i hi
    rfl

private lemma sum_higher (A I : Finset V) (g : Finset V → ℤ) (ia : I ⊆ A)
    {r : ℕ} (ic : I.card = r) :
    dropAt A g I = ∑ T ∈ (A.powersetCard (r+1)).filter (fun T => I ⊆ T), g T := by
  apply sum_bij (fun i _ => insert i I)
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨a,ia⟩,
      by rw [card_insert_of_notMem b,ic]⟩,subset_insert _ _⟩
  · intro i hi j hj e
    have ij := mem_insert_self i I
    rw [e] at ij
    exact (mem_insert.mp ij).resolve_right (mem_sdiff.mp hi).2
  · intro T ht
    obtain ⟨h,it⟩ := mem_filter.mp ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T \ I).card by
      rw [card_sdiff_of_subset it,tc,ic]; omega)
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact ⟨i,mem_sdiff.mpr ⟨ta a,b⟩,eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨a,it⟩) (by rw [card_insert_of_notMem b,tc,ic])⟩
  · intro i hi
    rfl

private lemma adjoint (A : Finset V) (r : ℕ) (f g : Finset V → ℤ) :
    (∑ T ∈ A.powersetCard (r+1), rise f T * g T) =
      ∑ I ∈ A.powersetCard r, f I * dropAt A g I := by
  apply Eq.trans (b := ∑ T ∈ A.powersetCard (r+1), ∑ I ∈ A.powersetCard r,
    if I ⊆ T then f I * g T else 0)
  · apply sum_congr rfl
    intro T ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
    have e : T.powersetCard r = (A.powersetCard r).filter (fun I => I ⊆ T) := by
      ext I
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun x => ⟨⟨x.1.trans ta,x.2⟩,x.1⟩,fun x => ⟨x.2,x.1.2⟩⟩
    rw [sum_lower f T tc,e,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro I hi
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  rw [sum_higher A I g ia ic,mul_sum,sum_filter]

-- Off-diagonal terms in the two compositions agree. Their diagonal
-- multiplicities differ by the ground set size minus twice the level.
private lemma commute (A I : Finset V) (f : Finset V → ℤ) (ia : I ⊆ A) :
    dropAt A (rise f) I = ((A.card : ℤ) - 2*(I.card : ℤ)) * f I + rise (dropAt A f) I := by
  let h (i j : V) := f (insert i (I.erase j))
  have l : dropAt A (rise f) I = ((A \ I).card : ℤ)*f I + ∑ i ∈ A \ I, ∑ j ∈ I, h i j := by
    have eq : ((A \ I).card : ℤ) * f I = ∑ _i ∈ A \ I, f I := by
      rw [sum_const,nsmul_eq_mul]
    rw [eq,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have ni := (mem_sdiff.mp hi).2
    unfold rise
    rw [sum_insert ni,erase_insert ni]
    congr 1
    apply sum_congr rfl
    intro j hj
    have ji : j ≠ i := fun q => ni (q ▸ hj)
    unfold h
    rw [erase_insert_of_ne (Ne.symm ji)]
  have r : rise (dropAt A f) I = (I.card : ℤ)*f I + ∑ j ∈ I, ∑ i ∈ A \ I, h i j := by
    have eq : (I.card : ℤ)*f I = ∑ _j ∈ I, f I := by rw [sum_const,nsmul_eq_mul]
    rw [eq,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have b : A \ I.erase j = insert j (A \ I) := by
      ext i
      have ja := ia hj
      by_cases ij : i = j <;> simp [ij,ja]
    unfold dropAt
    rw [b,sum_insert (by simp [hj]),insert_erase hj]
  rw [l,r,sum_comm (s := A \ I),card_sdiff_of_subset ia,Nat.cast_sub (card_le_card ia)]
  ring

private lemma edge_pair (A : Finset V) (r : ℕ) (f g : Finset V → ℤ) :
    (∑ T ∈ A.powersetCard (r+1), rise f T * rise g T) =
      ((A.card : ℤ) - 2*(r : ℤ)) * (∑ I ∈ A.powersetCard r, f I * g I) +
      (∑ I ∈ A.powersetCard r, f I * rise (dropAt A g) I) := by
  rw [adjoint,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro I hi
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  rw [commute A I g ia,ic]
  ring

private lemma edge_next (A : Finset V) (r : ℕ) (f g : Finset V → ℤ) :
    (∑ T ∈ A.powersetCard (r+1+1), rise f T * rise g T) =
      ((A.card : ℤ) - 2*((r+1 : ℕ) : ℤ)) * (∑ I ∈ A.powersetCard (r+1), f I * g I) +
      (∑ I ∈ A.powersetCard r, dropAt A f I * dropAt A g I) := by
  rw [edge_pair]
  congr 1
  conv_lhs => arg 2; ext I; rw [mul_comm]
  rw [adjoint]
  apply sum_congr rfl
  intro I _
  rw [mul_comm]

private lemma edge_zero (A : Finset V) (f g : Finset V → ℤ) :
    (∑ T ∈ A.powersetCard 1, rise f T * rise g T) = (A.card : ℤ) * (f ∅ * g ∅) := by
  rw [edge_pair A 0]
  simp [rise]

private lemma flip_step {m r : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    (hv : Fintype.card V = 2*(2*m)) {A : Finset V} (ha : A.card = 2*m)
    {I Y : Finset V} (hi : I ∈ A.powersetCard r) (hy : Y ∈ Aᶜ.powersetCard (r+1)) :
    dropAt A (fun R => center A f R Y) I =
      -rise (fun J => center Aᶜ f J I) Y := by
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  obtain ⟨ya,yc⟩ := mem_powersetCard.mp hy
  have ha' : Aᶜ.card = 2*m := by rw [card_compl,hv];omega
  have b := reflected_slice p ha' ya (show I ⊆ Aᶜᶜ by simpa using ia) (by omega)
  rw [compl_compl,ic,yc,show r+1-r = 1 by omega,pow_one,neg_one_mul] at b
  rw [sum_lower _ _ yc]
  apply Eq.trans _ b
  apply sum_bij (fun x _ => ({x} : Finset V))
  · intro x hx
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx,card_singleton _⟩
  · intro x _ y _ h
    exact singleton_inj.mp h
  · intro U hu
    obtain ⟨ua,uc⟩ := mem_powersetCard.mp hu
    obtain ⟨x,rfl⟩ := card_eq_one.mp uc
    exact ⟨x,singleton_subset_iff.mp ua,rfl⟩
  · intro x hx
    obtain ⟨xa,xi⟩ := mem_sdiff.mp hx
    have z := (turn p hv ha (insert_subset_iff.mpr ⟨xa,ia⟩) ya
      (by rw [card_insert_of_notMem xi,ic,yc])).symm
    simpa [center,union_assoc,union_comm,union_left_comm] using z

private def upper (r : ℕ) (A : Finset V) (M N : Finset V → Finset V → ℤ) :=
  ∑ Y ∈ Aᶜ.powersetCard r, ∑ T ∈ A.powersetCard (r+1),
    rise (fun I => M I Y) T * rise (fun I => N I Y) T

private def crossTerm (r : ℕ) (A : Finset V) (M N : Finset V → Finset V → ℤ) :=
  ∑ Y ∈ Aᶜ.powersetCard r, ∑ T ∈ A.powersetCard r, M T Y * N T Y

-- Adjointness and the commutator express the raised inner product in
-- terms of the current level and a raised inner product one level down.
-- The reflection identity interchanges the roles of A and its complement.
private lemma upper_step {m : ℕ} {f g : Finset V → ℤ} (p : harm (2*m) f) (q : harm (2*m) g)
    (hv : Fintype.card V = 2*(2*m)) (r : ℕ) {A : Finset V} (ha : A.card = 2*m) :
    upper (r+1) A (center A f) (center A g) =
      ((A.card : ℤ) - 2*((r+1 : ℕ) : ℤ)) *
        crossTerm (r+1) A (center A f) (center A g) +
      upper r Aᶜ (center Aᶜ f) (center Aᶜ g) := by
  unfold upper crossTerm
  simp_rw [edge_next]
  rw [sum_add_distrib,← mul_sum,compl_compl]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro I hi
  apply sum_congr rfl
  intro Y hy
  rw [flip_step p hv ha hi hy,flip_step q hv ha hi hy,neg_mul_neg]

private def coefficient (k r : ℕ) : ℤ :=
  2 * (-1 : ℤ)^r * (k.choose r : ℤ) - (k.choose r : ℤ)^2

-- With disjoint high entries the pointwise product is minus the sum
-- minus one. Thus the inner product is fixed by the margins alone.
private lemma no_common_entry {f g : Finset V → ℤ} (p : harm k f) (q : harm k g)
    (hv : Fintype.card V = 2*k) (r : ℕ) {A : Finset V} (ha : A.card = k)
    (fa : f A = -1) (ga : g A = -1)
    (sep : ∀ S, f S * g S = -f S - g S - 1) :
    crossTerm r A (center A f) (center A g) = coefficient k r := by
  have ac : Aᶜ.card = k := by rw [card_compl,hv]; omega
  have each (T : Finset V) (ht : T ∈ A.powersetCard r) :
      ∑ Y ∈ Aᶜ.powersetCard r, center A f T Y * center A g T Y =
        2 * (-1 : ℤ)^r - (k.choose r : ℤ) := by
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
    have u := row_sum p ha ta
    have v := row_sum q ha ta
    rw [tc,fa] at u
    rw [tc,ga] at v
    unfold center
    simp only [sep,sum_sub_distrib,sum_neg_distrib,u,v,sum_const,card_powersetCard,ac,
      nsmul_eq_mul]
    ring
  unfold crossTerm coefficient
  rw [sum_comm,sum_congr rfl each,sum_const,card_powersetCard,ha,nsmul_eq_mul]
  ring

private def reference (k r : ℕ) : ℤ :=
  ∑ i ∈ range (r+1), ((k : ℤ) - 2*(i : ℤ)) * coefficient k i

private lemma exact_upper {m : ℕ} {f g : Finset V → ℤ} (p : harm (2*m) f) (q : harm (2*m) g)
    (hv : Fintype.card V = 2*(2*m)) (r : ℕ) {A : Finset V} (ha : A.card = 2*m)
    (fa : f A = -1) (ga : g A = -1)
    (sep : ∀ S, f S * g S = -f S - g S - 1) :
    upper r A (center A f) (center A g) = reference (2*m) r := by
  induction r generalizing A with
  | zero =>
    unfold upper
    rw [powersetCard_zero,sum_singleton,edge_zero]
    simp [center,reference,coefficient,ha,fa,ga]
  | succ r ih =>
    have ac : Aᶜ.card = 2*m := by rw [card_compl,hv];omega
    have fc : f Aᶜ = -1 := by
      rw [anti p hv ha,pow_mul,show (-1 : ℤ)^2 = 1 by norm_num,one_pow,one_mul,fa]
    have gc : g Aᶜ = -1 := by
      rw [anti q hv ha,pow_mul,show (-1 : ℤ)^2 = 1 by norm_num,one_pow,one_mul,ga]
    rw [upper_step p q hv r ha,no_common_entry p q hv (r+1) ha fa ga sep,ih ac fc gc,ha]
    unfold reference
    rw [sum_range_succ _ (r+1),add_comm]

-- Evaluate the resulting weighted sum of alternating binomial coefficients
-- and squared binomial coefficients by telescoping before specializing to m.
private lemma closed_sum (n r : ℕ) (hr : r ≤ n) :
    (n : ℤ) * reference (n+1) r =
      ((n : ℤ)+1) * (2 * (-1 : ℤ)^r * (n - 2*(r : ℤ)) * (n.choose r : ℤ) -
        n * (n.choose r : ℤ)^2) := by
  induction r with
  | zero =>
    simp [reference,coefficient]
    ring
  | succ i ih =>
    have e : (n.choose (i+1) : ℤ) * ((i : ℤ)+1) =
        (n.choose i : ℤ) * ((n : ℤ)-i) := by
      have z := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq n i)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : i ≤ n)] using z
    have q : reference (n+1) (i+1) =
        reference (n+1) i + (((n+1 : ℕ) : ℤ)-2*((i+1 : ℕ) : ℤ)) * coefficient (n+1) (i+1) := by
      exact sum_range_succ _ _
    rw [q,mul_add,ih (by omega)]
    unfold coefficient
    rw [Nat.choose_succ_succ,pow_succ]
    push_cast
    linear_combination 2 * ((n : ℤ) * ((n.choose i : ℤ) + n.choose (i+1)) -
      2 * (-1 : ℤ)^i) * e

private def threshold (m : ℕ) : ℤ :=
  4 * (-1 : ℤ)^(m+1) * ((2*m-2).choose (m-1) : ℤ) -
    ((2*m : ℕ) : ℤ) * ((2*m-1).choose (m-1) : ℤ)^2

private lemma choose_edge (m : ℕ) (hm : 1 ≤ m) :
    ((2*m-2).choose (m-1) : ℤ) * (2*(m : ℤ)-1) =
    ((2*m-1).choose (m-1) : ℤ) * m := by
  have b := Nat.choose_mul_succ_eq (2*m-2) (m-1)
  rw [show 2*m-2+1 = 2*m-1 by omega,show 2*m-1-(m-1) = m by omega] at b
  have z := congrArg (fun t : ℕ => (t : ℤ)) b
  simpa only [Nat.cast_mul,Nat.cast_two,Nat.cast_sub (by omega : 1 ≤ 2*m),Nat.cast_one] using z

private lemma middle_cross (m : ℕ) (hm : 1 ≤ m) :
    reference (2*m) m = threshold m := by
  have lo : m ≤ 2*m-1 := by omega
  have e := closed_sum (2*m-1) m lo
  have sym : (2*m-1).choose m = (2*m-1).choose (m-1) := by
    rw [← Nat.choose_symm lo,show 2*m-1-m = m-1 by omega]
  rw [show 2*m-1+1 = 2*m by omega,sym] at e
  have c := choose_edge m hm
  have h : ((2*m-1 : ℕ) : ℤ) = 2*(m : ℤ) - 1 := by omega
  rw [h] at e
  apply mul_left_cancel₀ (show 2*(m : ℤ)-1 ≠ 0 by omega)
  unfold threshold
  rw [pow_succ]
  push_cast
  linear_combination e + 4 * (-1 : ℤ)^m * c

private lemma down_cols {k r : ℕ} {f : Finset V → ℤ} (p : harm k f)
    {A : Finset V} (ha : A.card = k) {T J : Finset V}
    (ht : T ∈ A.powersetCard (r+1)) (hj : J ∈ Aᶜ.powersetCard r) :
    dropAt Aᶜ (fun Y => center A f T Y) J = -rise (fun I => center A f I J) T := by
  obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
  obtain ⟨ja,jc⟩ := mem_powersetCard.mp hj
  have b := reflected_slice p ha ta ja (by omega)
  rw [jc,tc,show r+1-r = 1 by omega,pow_one,neg_one_mul] at b
  rw [sum_lower _ _ tc]
  apply Eq.trans _ b
  apply sum_bij (fun x _ => ({x} : Finset V))
  · intro x hx
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx,card_singleton _⟩
  · intro x _ y _ h
    exact singleton_inj.mp h
  · intro U hu
    obtain ⟨ua,uc⟩ := mem_powersetCard.mp hu
    obtain ⟨x,rfl⟩ := card_eq_one.mp uc
    exact ⟨x,singleton_subset_iff.mp ua,rfl⟩
  · intro x hx
    simp [center,union_assoc]

-- Lowering in either coordinate is the negative of raising in the other.
-- Apply both relations to get equal Johnson adjacency sums.
private lemma matrix_comm {m r : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    (hv : Fintype.card V = 2*(2*m)) {A : Finset V} (ha : A.card = 2*m)
    {T Y : Finset V} (ht : T ∈ A.powersetCard (r+1)) (hy : Y ∈ Aᶜ.powersetCard (r+1)) :
    rise (dropAt A (fun I => center A f I Y)) T =
      rise (dropAt Aᶜ (fun J => center A f T J)) Y := by
  have er {S B : Finset V} (s : S ∈ B.powersetCard (r+1)) {x : V} (h : x ∈ S) :
      S.erase x ∈ B.powersetCard r := by
    obtain ⟨a,b⟩ := mem_powersetCard.mp s
    exact mem_powersetCard.mpr ⟨(erase_subset x S).trans a,by rw [card_erase_of_mem h,b];omega⟩
  apply Eq.trans (b := -(∑ i ∈ T, ∑ j ∈ Y, center A f (T.erase i) (Y.erase j)))
  · rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [flip_step p hv ha (er ht hi) hy]
    congr 1
    apply sum_congr rfl
    intro j hj
    obtain ⟨ia,ic⟩ := mem_powersetCard.mp (er ht hi)
    obtain ⟨ja,jc⟩ := mem_powersetCard.mp (er hy hj)
    exact turn p hv ha ia ja (ic.trans jc.symm)
  · rw [sum_comm,← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    exact (down_cols p ha ht (er hy hj)).symm

private lemma star_bound {m : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    (hv : Fintype.card V = 2*(2*m)) (low : ∀ S, -1 ≤ f S) {A : Finset V} (ha : A.card = 2*m)
    {T J : Finset V} (ht : T ∈ A.powersetCard (m+1)) (hj : J ∈ Aᶜ.powersetCard m) :
    rise (fun I => center A f I J) T ≤ (m : ℤ) := by
  have z := down_cols p ha ht hj
  have sz := (mem_powersetCard.mp hj).2
  have b : ((Aᶜ \ J).card : ℤ) = m := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hj).1,card_compl,ha,sz,hv]
    omega
  have h : (∑ _x ∈ Aᶜ \ J, (-1 : ℤ)) ≤ dropAt Aᶜ (fun Y => center A f T Y) J :=
    sum_le_sum fun _ _ => low _
  rw [sum_const,nsmul_eq_mul,b,z] at h
  omega

private lemma star_bound_other {m : ℕ} {f : Finset V → ℤ} (p : harm (2*m) f)
    (hv : Fintype.card V = 2*(2*m)) (low : ∀ S, -1 ≤ f S) {A : Finset V} (ha : A.card = 2*m)
    {I U : Finset V} (hi : I ∈ A.powersetCard m) (hu : U ∈ Aᶜ.powersetCard (m+1)) :
    rise (fun J => center A f I J) U ≤ (m : ℤ) := by
  have h := star_bound p hv low (A := Aᶜ) (by rw [card_compl,hv];omega) hu
    (J := I) (by simpa using hi)
  apply le_of_eq_of_le _ h
  apply sum_congr rfl
  intro y hy
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  obtain ⟨ua,uc⟩ := mem_powersetCard.mp hu
  exact (turn p hv ha ia ((erase_subset y U).trans ua)
    (by rw [card_erase_of_mem hy,ic,uc];omega)).symm

private def permitted (m : ℕ) (A : Finset V) (P : ↥A ≃ ↥(Aᶜ : Finset V))
    (M : Finset V → Finset V → ℤ) : Prop :=
  (∀ W ⊆ A, ∀ J ⊆ Aᶜ, W.card ≤ J.card → J.card ≤ m →
    ∃ z : ℤ, rect m A M W J = scale m J.card W.card *
      (((2*m+1 : ℕ) : ℤ) * z - ((2*m-W.card).choose J.card : ℤ))) ∧
  (∀ i : ↥A, ∀ j : ↥(Aᶜ : Finset V),
    rect m A M ∅ {j.val} / scale m 1 0 - rect m A M {i.val} {j.val} / scale m 1 1 =
      if P i = j then ((2*m : ℕ) : ℤ) else -1) ∧
  (∀ T ∈ A.powersetCard m, (∑ Y ∈ Aᶜ.powersetCard m, M T Y) = (-1 : ℤ)^(m+1)) ∧
  (∀ Y ∈ Aᶜ.powersetCard m, (∑ T ∈ A.powersetCard m, M T Y) = (-1 : ℤ)^(m+1)) ∧
  (∀ T ∈ A.powersetCard m, ∀ Y ∈ Aᶜ.powersetCard m,
    (M T Y = (2*m : ℕ) ∨ M T Y = -1) ∧ M T Y = M (A \ T) (Aᶜ \ Y) ∧
    (∑ i ∈ T, ∑ x ∈ A \ T.erase i, M (insert x (T.erase i)) Y) =
      ∑ j ∈ Y, ∑ y ∈ Aᶜ \ Y.erase j, M T (insert y (Y.erase j))) ∧
  (∀ T ∈ A.powersetCard (m+1), ∀ Y ∈ Aᶜ.powersetCard m, (∑ i ∈ T, M (T.erase i) Y) ≤ (m : ℤ)) ∧
  (∀ T ∈ A.powersetCard m, ∀ Y ∈ Aᶜ.powersetCard (m+1), (∑ j ∈ Y, M T (Y.erase j)) ≤ (m : ℤ))

-- All the restrictions in the two matrix problems now hold for each color.
private lemma compatible {m : ℕ} (hm : 2 ≤ m) {c : Finset V → Fin (2*m+1)} (v : valid (2*m) c)
    (hv : Fintype.card V = 2*(2*m)) {A : Finset V} (ha : A.card = 2*m)
    (a : Fin (2*m+1)) (other : a ≠ c A) (P : ↥A ≃ ↥(Aᶜ : Finset V))
    (matchP : ∀ i : ↥A, ∀ j : ↥(Aᶜ : Finset V),
      c (insert j.val (A.erase i.val)) = a ↔ P i = j) :
    permitted m A P (center A (mark (2*m) c a)) := by
  let f := mark (2*m) c a
  have p : harm (2*m) f := centered_harm v hv a
  have low (S : Finset V) : -1 ≤ f S := by unfold f mark; split <;> omega
  have row (B : Finset V) (bc : B.card = 2*m) (fb : f B = -1)
      (T : Finset V) (ht : T ∈ B.powersetCard m) :
      (∑ Y ∈ Bᶜ.powersetCard m, center B f T Y) = (-1 : ℤ)^(m+1) := by
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
    have b := row_sum p bc ta
    rw [tc,fb] at b
    rw [pow_succ]
    exact b
  have origin : f A = -1 := if_neg (Ne.symm other)
  refine ⟨?_,?_,row A ha origin,?_,?_,?_,?_⟩
  · intro W wa J ja _ h
    let L := (A \ W).powersetCard J.card
    let z (I : Finset V) : ℤ := if c ((A \ I) ∪ J) = a then 1 else 0
    refine ⟨∑ I ∈ L, z I,?_⟩
    rw [extract p ha wa ja h]
    congr 1
    have each (I : Finset V) :
        f ((A \ I) ∪ J) = ((2*m+1 : ℕ) : ℤ) * z I - 1 := by
      unfold z f mark
      split <;> simp
    simp only [each,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,L,
      card_powersetCard,card_sdiff_of_subset wa,ha]
  · intro i j
    have e : A \ {i.val} ∪ {j.val} = insert j.val (A.erase i.val) := by
      ext x
      simp [and_comm]
    have b := lower_slice p ha (singleton_subset_iff.mpr i.property)
      (singleton_subset_iff.mpr j.property) (by simp) (by simp;omega)
    rw [e] at b
    have e' : f (insert j.val (A.erase i.val)) = if P i = j then ((2*m : ℕ) : ℤ) else -1 := by
      simp only [f,mark,matchP]
    rw [e'] at b
    unfold decode at b
    rw [show ({i.val} : Finset V) = insert i.val ∅ by ext t; simp,
      sum_powerset_insert (notMem_empty i.val)] at b
    simpa [sub_eq_add_neg] using b
  · intro Y hy
    have ac : Aᶜ.card = 2*m := by rw [card_compl,hv];omega
    have fc : f Aᶜ = -1 := by
      rw [anti p hv ha,pow_mul,show (-1 : ℤ)^2 = 1 by norm_num,one_pow,one_mul,origin]
    have r := row Aᶜ ac fc Y hy
    rw [compl_compl] at r
    refine Eq.trans ?_ r
    apply sum_congr rfl
    intro T ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
    obtain ⟨ya,yc⟩ := mem_powersetCard.mp hy
    exact (turn p hv ha ta ya (tc.trans yc.symm)).symm
  · intro T ht Y hy
    refine ⟨?_,reflect_matrix p hv ha T ht Y hy,?_⟩
    · unfold center mark
      split <;> simp
    · have e : m-1+1 = m := by omega
      exact matrix_comm (r := m-1) p hv ha (T := T) (Y := Y)
        (by rw [e];exact ht) (by rw [e];exact hy)
  · exact fun _ ht _ hy => star_bound p hv low ha ht hy
  · exact fun _ ht _ hy => star_bound_other p hv low ha ht hy

-- On an (m+1)-set, adding m+1 to the raised column gives 2m+1 if that
-- set contains a high entry, and zero otherwise. Expand the product of
-- two such indicators to convert the inner product into a count.
private def meetings (m : ℕ) (A : Finset V) (M N : Finset V → Finset V → ℤ) : ℤ :=
  ∑ Y ∈ Aᶜ.powersetCard m, ∑ T ∈ A.powersetCard (m+1),
    if (∃ t ∈ T, M (T.erase t) Y = (2*m : ℕ)) ∧
       (∃ t ∈ T, N (T.erase t) Y = (2*m : ℕ)) then 1 else 0

private lemma hit_value {m : ℕ} {A : Finset V} {P : ↥A ≃ ↥(Aᶜ : Finset V)}
    {M : Finset V → Finset V → ℤ} (h : permitted m A P M) {T Y : Finset V}
    (ht : T ∈ A.powersetCard (m+1)) (hy : Y ∈ Aᶜ.powersetCard m) :
    rise (fun I => M I Y) T + (m+1 : ℤ) =
      if ∃ t ∈ T, M (T.erase t) Y = (2*m : ℕ) then 2*(m : ℤ)+1 else 0 := by
  obtain ⟨ta,tc⟩ := mem_powersetCard.mp ht
  have val (t : V) (tT : t ∈ T) : M (T.erase t) Y = (2*m : ℕ) ∨ M (T.erase t) Y = -1 :=
    (h.2.2.2.2.1 _ (mem_powersetCard.mpr ⟨(erase_subset _ _).trans ta,
      by rw [card_erase_of_mem tT,tc];omega⟩) Y hy).1
  simp only [rise]
  split
  · rename_i u
    obtain ⟨i,hi,e⟩ := u
    have low : (∑ _ ∈ T.erase i, (-1 : ℤ)) ≤ ∑ t ∈ T.erase i, M (T.erase t) Y := by
      apply sum_le_sum
      intro t ht'
      rcases val t (mem_of_mem_erase ht') with eq|eq <;> omega
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,tc] at low
    have top := h.2.2.2.2.2.1 _ ht _ hy
    rw [← sum_erase_add _ _ hi,e] at top ⊢
    omega
  · rename_i no
    have e : (∑ t ∈ T, M (T.erase t) Y) = ∑ _ ∈ T, (-1 : ℤ) :=
      sum_congr rfl fun t h' => (val t h').resolve_left (fun u => no ⟨t,h',u⟩)
    rw [e,sum_const,nsmul_eq_mul,tc]
    omega

private lemma total_rise {m : ℕ} {A : Finset V} (ha : A.card = 2*m)
    {P : ↥A ≃ ↥(Aᶜ : Finset V)} {M : Finset V → Finset V → ℤ} (h : permitted m A P M)
    {Y : Finset V} (hy : Y ∈ Aᶜ.powersetCard m) :
    (∑ T ∈ A.powersetCard (m+1), rise (fun I => M I Y) T) = (-1 : ℤ)^(m+1) * m := by
  have e := adjoint A m (fun I => M I Y) (fun _ => 1)
  simp only [mul_one] at e
  rw [e,← h.2.2.2.1 _ hy,sum_mul]
  apply sum_congr rfl
  intro I hi
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp hi
  rw [dropAt,sum_const,nsmul_eq_mul,card_sdiff_of_subset ia,ha,ic,mul_one,
    show 2*m-m = m by omega]

private lemma meetings_sum {m : ℕ} {A : Finset V} (ha : A.card = 2*m)
    (hv : Fintype.card V = 2*(2*m)) {P Q : ↥A ≃ ↥(Aᶜ : Finset V)}
    {M N : Finset V → Finset V → ℤ} (h : permitted m A P M) (g : permitted m A Q N) :
    (2*(m : ℤ)+1)^2 * meetings m A M N =
      upper m A M N + m*((m : ℤ)+1) * ((2*m).choose m : ℤ) *
        (((2*m).choose m : ℤ) + 2 * (-1 : ℤ)^(m+1)) := by
  have ac : Aᶜ.card = 2*m := by rw [card_compl,hv];omega
  have ct : ((2*m).choose (m+1) : ℤ) * ((m : ℤ)+1) = ((2*m).choose m : ℤ) * m := by
    have u := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_succ_right_eq (2*m) m)
    rw [show 2*m-m = m by omega] at u
    push_cast at u
    exact u
  have s : (∑ _ ∈ Aᶜ.powersetCard m,
      (m : ℤ)*(m+1)*(((2*m).choose m : ℤ)+2*(-1 : ℤ)^(m+1))) =
      (m : ℤ)*(m+1)*((2*m).choose m : ℤ)*(((2*m).choose m : ℤ)+2*(-1 : ℤ)^(m+1)) := by
    rw [sum_const,nsmul_eq_mul,card_powersetCard,ac]
    ring
  rw [meetings,upper,mul_sum,← s,← sum_add_distrib]
  apply sum_congr rfl
  intro Y hy
  rw [mul_sum]
  let f := fun T => rise (fun I => M I Y) T
  let v := fun T => rise (fun I => N I Y) T
  let b := (m : ℤ)+1
  trans ∑ T ∈ A.powersetCard (m+1), (f T * v T + f T * b + v T * b + b^2)
  · apply sum_congr rfl
    intro T ht
    rw [show f T * v T + f T * b + v T * b + b^2 = (f T+b)*(v T+b) by ring]
    unfold f v b
    rw [hit_value h ht hy,hit_value g ht hy]
    simp only [ite_and]
    split_ifs <;> ring
  · rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,
        sum_const,nsmul_eq_mul,card_powersetCard,ha]
    unfold f v b
    rw [total_rise ha h hy,total_rise ha g hy]
    linear_combination ((m : ℤ)+1)*ct

private lemma count_meetings {m : ℕ} (hm : 1 ≤ m) {A : Finset V} (ha : A.card = 2*m)
    (hv : Fintype.card V = 2*(2*m)) {P Q : ↥A ≃ ↥(Aᶜ : Finset V)}
    {M N : Finset V → Finset V → ℤ} (h : permitted m A P M) (g : permitted m A Q N)
    (eq : upper m A M N = threshold m) :
    (2*(m : ℤ)+1) * (2*(m : ℤ)-1) * meetings m A M N =
      2*(m : ℤ) * ((2*m-1).choose (m-1) : ℤ) *
        ((2*(m : ℤ)-1) * ((2*m-1).choose (m-1) : ℤ) + 2*m*(-1 : ℤ)^(m+1)) := by
  have mid : ((2*m).choose m : ℤ) = 2 * ((2*m-1).choose (m-1) : ℤ) := by
    have u := Nat.choose_succ_succ (2*m-1) (m-1)
    simp only [Nat.succ_eq_add_one] at u
    rw [show 2*m-1+1 = 2*m by omega,show m-1+1 = m by omega,
      ← Nat.choose_symm (by omega : m ≤ 2*m-1),show 2*m-1-m = m-1 by omega] at u
    rw [u,Nat.cast_add,← two_mul]
  have edge := choose_edge m hm
  have r := meetings_sum ha hv h g
  rw [eq,threshold,mid] at r
  push_cast at r
  apply mul_left_cancel₀ (show (2*(m : ℤ)+1) ≠ 0 by omega)
  linear_combination (2*(m : ℤ)-1) * r + 4*(-1 : ℤ)^(m+1) * edge

private lemma get_pair {c : Finset V → Fin (k+1)} (v : valid k c) (hk : 3 ≤ k)
    (hv : Fintype.card V = 2*k) {A : Finset V} (ha : A.card = k) :
    ∃ (a b : Fin (k+1)) (P Q : ↥A ≃ ↥(Aᶜ : Finset V)), a ≠ b ∧ a ≠ c A ∧ b ≠ c A ∧
      (∀ i, P i ≠ Q i) ∧ Equiv.Perm.sign (P.trans Q.symm) = 1 ∧
      (∀ i : ↥A, ∀ j : ↥(Aᶜ : Finset V), c (insert j.val (A.erase i.val)) = a ↔ P i = j) ∧
      (∀ i : ↥A, ∀ j : ↥(Aᶜ : Finset V), c (insert j.val (A.erase i.val)) = b ↔ Q i = j) := by
  let D := (univ : Finset (Fin (k+1))).erase (c A)
  have n : 2 < Fintype.card ↥D := by
    rw [Fintype.card_coe]
    unfold D
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have notA (a : ↥D) : a.val ≠ c A := (mem_erase.mp a.property).1
  choose e he using fun a : ↥D => match_one v hv a.val ha (notA a)
  obtain ⟨a,b,ne,par⟩ := pair_sign e n
  have ab : a.val ≠ b.val := fun g => ne (Subtype.ext g)
  refine ⟨a.val,b.val,e a,e b,ab,notA a,notA b,?_,par,he a,he b⟩
  intro i hi
  exact ab (((he a i (e b i)).mpr hi).symm.trans ((he b i (e b i)).mpr rfl))

private lemma impossible_four {c : Finset V → Fin (4+1)} (v : valid 4 c)
    (hv : Fintype.card V = 2*4) {A : Finset V} (ha : A.card = 4) : False := by
  obtain ⟨a,b,P,Q,ab,na,nb,diff,par,hp,hq⟩ := get_pair v (by decide) hv ha
  obtain ⟨i,j,ij,x,y⟩ := two_cycle_four (by rw [Fintype.card_coe,ha]) P Q diff par
  have l := force_four v hv ha a na P hp ij
  have r := force_four v hv ha b nb Q hq ij
  rw [x,y,pair_comm (Q j).val (Q i).val] at l
  exact ab (l.symm.trans r)

-- For two colors of the same sign, the first claim gives a common entry
-- or the second claim contradicts the exact count of common incidences.
private lemma matrix_obstruction (first : H1) (second : H2)
    {m : ℕ} (hm : 3 ≤ m) (prime : (2*m+1).Prime)
    {c : Finset V → Fin (2*m+1)} (v : valid (2*m) c)
    (hv : Fintype.card V = 2*(2*m)) {A : Finset V} (ha : A.card = 2*m) : False := by
  obtain ⟨a,b,P,Q,ab,na,nb,diff,par,hp,hq⟩ := get_pair v (by omega) hv ha
  let f := mark (2*m) c a
  let g := mark (2*m) c b
  let M := center A f
  let N := center A g
  have fitM : permitted m A P M := compatible (by omega) v hv ha a na P hp
  have fitN : permitted m A Q N := compatible (by omega) v hv ha b nb Q hq
  have separate (S : Finset V) (l : f S = (2*m : ℕ)) (r : g S = (2*m : ℕ)) : False := by
    have hi : (-1 : ℤ) ≠ ((2*m : ℕ) : ℤ) := by omega
    have u : c S = a := by
      by_contra t
      exact hi (by simpa only [f,mark,if_neg t] using l)
    have w : c S = b := by
      by_contra t
      exact hi (by simpa only [g,mark,if_neg t] using r)
    exact ab (u.symm.trans w)
  by_cases short : ∃ i j, i ≠ j ∧ P i = Q j ∧ P j = Q i
  · obtain ⟨T,_,Y,_,l,r⟩ := first m hm prime V hv A ha P Q diff par short M N fitM fitN
    exact separate ((A \ T) ∪ Y) l r
  · have dis : ∀ T ∈ A.powersetCard m, ∀ Y ∈ Aᶜ.powersetCard m,
        M T Y = (2*m : ℕ) → N T Y ≠ (2*m : ℕ) :=
      fun T _ Y _ l r => separate ((A \ T) ∪ Y) l r
    have big := second m hm prime V hv A ha P Q diff par short M N fitM fitN dis
    have sep (S : Finset V) : f S * g S = -f S - g S - 1 := by
      by_cases u : c S = a
      · have low : g S = -1 := by simp [g,mark,u,ab]
        rw [low]
        ring
      · have low : f S = -1 := by simp [f,mark,u]
        rw [low]
        ring
    have eq : upper m A M N = threshold m := by
      rw [← middle_cross m (by omega)]
      exact exact_upper (centered_harm v hv a) (centered_harm v hv b) hv m ha
        (by simp [mark,Ne.symm na]) (by simp [mark,Ne.symm nb]) sep
    exact (ne_of_lt big) (count_meetings (by omega) ha hv fitM fitN eq).symm

private lemma impossible (first : H1) (second : H2) (hk : 3 ≤ k) (prime : (k+1).Prime)
    {c : Finset V → Fin (k+1)} (v : valid k c) (hv : Fintype.card V = 2*k) : False := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := k)
    (by rw [card_univ,hv];omega)
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨m,hm⟩ := odd
  have e : k = 2*m := by omega
  by_cases l : k = 4
  · subst l
    exact impossible_four v hv ha
  · subst e
    exact matrix_obstruction first second (by omega) prime v hv ha

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R1.H2 := by
  intro first second k hk hp
  by_contra hn
  have col : (SimpleGraph.johnson (2 * k) k).Colorable (k + 1) := by
    apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    apply Order.le_of_lt_add_one
    push_cast
    exact lt_of_not_ge hn
  obtain ⟨C⟩ := col
  let c (S : Finset (Fin (2*k))) : Fin (k+1) :=
    if hs : S.card = k then C ⟨S,hs⟩ else 0
  have v : valid k c := by
    intro S T hs ht eq
    simp only [c,dif_pos hs,dif_pos ht]
    apply C.valid
    exact eq
  exact impossible first second hk hp v (Fintype.card_fin _)

end OMA.R_Erdos835_johnson_chromaticNumber_R1_H2_R2
