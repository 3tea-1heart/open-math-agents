import OMAStatements.S_oeis_a250337
import Mathlib

namespace OMA.S_oeis_a250337

namespace RankPatterns
variable {L : ℕ} (P : (Fin L → ℕ) → Prop)

def ordEq (y z : Fin L → ℕ) : Prop := ∀ i j, (y i < y j ↔ z i < z j) ∧ (y i = y j ↔ z i = z j)

def PF {m : ℕ} (x : Fin L → Fin m) : Prop := P (fun i => (x i : ℕ))

instance {m : ℕ} [DecidablePred P] : DecidablePred (PF (m := m) P) :=
  fun x => inferInstanceAs (Decidable (P (fun i => (x i : ℕ))))

def embS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) : Fin N :=
  ((Finset.orderIsoOfFin S hS) j).1

def rkS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (v : Fin N) (hv : v ∈ S) : Fin k :=
  (Finset.orderIsoOfFin S hS).symm ⟨v, hv⟩

theorem embS_mem {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) : embS S hS j ∈ S :=
  ((Finset.orderIsoOfFin S hS) j).2

theorem embS_lt {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j j' : Fin k) :
    embS S hS j < embS S hS j' ↔ j < j' := by
  unfold embS
  have := (Finset.orderIsoOfFin S hS).lt_iff_lt (x := j) (y := j')
  rw [← this]; rfl

theorem embS_inj {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j j' : Fin k) :
    embS S hS j = embS S hS j' ↔ j = j' := by
  unfold embS
  constructor
  · intro h
    exact (Finset.orderIsoOfFin S hS).injective (Subtype.ext h)
  · intro h; rw [h]

theorem embS_rkS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (v : Fin N) (hv : v ∈ S) :
    embS S hS (rkS S hS v hv) = v := by
  unfold embS rkS
  simp

theorem rkS_embS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) :
    rkS S hS (embS S hS j) (embS_mem S hS j) = j := by
  unfold embS rkS
  exact (Finset.orderIsoOfFin S hS).symm_apply_apply j

theorem rkS_congr {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) {v w : Fin N} (h : v = w)
    (hv : v ∈ S) (hw : w ∈ S) : rkS S hS v hv = rkS S hS w hw := by
  subst h; rfl

theorem rkS_set {N : ℕ} {S S' : Finset (Fin N)} {k : ℕ} (hS : S.card = k) (hS' : S'.card = k) (h : S' = S)
    (v : Fin N) (hv : v ∈ S') (hv' : v ∈ S) : rkS S' hS' v hv = rkS S hS v hv' := by
  subst h; rfl

theorem ordEq_emb {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) (y : Fin L → Fin k) :
    ordEq (fun i => (embS S hS (y i) : ℕ)) (fun i => (y i : ℕ)) := by
  intro i j
  constructor
  · exact embS_lt S hS (y i) (y j)
  · constructor
    · intro h
      have := (embS_inj S hS (y i) (y j)).1 (Fin.ext h)
      show (y i : ℕ) = (y j : ℕ)
      rw [this]
    · intro h
      have := Fin.ext h
      show (embS S hS (y i) : ℕ) = (embS S hS (y j) : ℕ)
      rw [this]

def pat_equiv (hP : ∀ y z, ordEq y z → (P y ↔ P z)) (n k : ℕ) :
    {x : Fin L → Fin (n+1) // PF P x ∧ (Finset.univ.image x).card = k} ≃
      {S : Finset (Fin (n+1)) // S.card = k} × {y : Fin L → Fin k // Function.Surjective y ∧ PF P y} where
  toFun x :=
    ⟨⟨Finset.univ.image x.1, x.2.2⟩,
      ⟨fun i => rkS _ x.2.2 (x.1 i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        by
          have hx : ∀ i, embS _ x.2.2 (rkS _ x.2.2 (x.1 i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))) = x.1 i :=
            fun i => embS_rkS _ _ _ _
          constructor
          · intro j
            obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (embS_mem (Finset.univ.image x.1) x.2.2 j)
            refine ⟨i, ?_⟩
            exact (rkS_congr _ _ hi _ (embS_mem _ _ _)).trans (rkS_embS _ _ _)
          · have := x.2.1
            unfold PF at this ⊢
            refine (hP _ _ ?_).1 this
            have := ordEq_emb (L := L) (Finset.univ.image x.1) x.2.2
              (fun i => rkS _ x.2.2 (x.1 i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            simp only [hx] at this
            intro i j
            exact (this i j)⟩⟩
  invFun p := ⟨fun i => embS p.1.1 p.1.2 (p.2.1 i), by
      have hy : ordEq (fun i => (embS p.1.1 p.1.2 (p.2.1 i) : ℕ)) (fun i => (p.2.1 i : ℕ)) :=
        ordEq_emb _ _ _
      refine ⟨(hP _ _ hy).2 p.2.2.2, ?_⟩
      have : Finset.univ.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) = p.1.1 := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact embS_mem _ _ _
        · intro hv
          obtain ⟨i, hi⟩ := p.2.2.1 (rkS _ p.1.2 v hv)
          exact ⟨i, by rw [hi]; exact embS_rkS _ _ _ _⟩
      rw [this]; exact p.1.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact embS_rkS _ _ _ _
  right_inv p := by
    have hS : Finset.univ.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) = p.1.1 := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact embS_mem _ _ _
      · intro hv
        obtain ⟨i, hi⟩ := p.2.2.1 (rkS _ p.1.2 v hv)
        exact ⟨i, by rw [hi]; exact embS_rkS _ _ _ _⟩
    refine Prod.ext (Subtype.ext hS) (Subtype.ext (funext fun i => ?_))
    show rkS (Finset.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) Finset.univ) _ _ _ = p.2.1 i
    exact (rkS_set (S := p.1.1) (S' := Finset.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) Finset.univ)
      p.1.2 _ hS _ _ (embS_mem _ _ _)).trans (rkS_embS p.1.1 p.1.2 (p.2.1 i))

open Classical in
theorem count_pat [DecidablePred P] (hP : ∀ y z, ordEq y z → (P y ↔ P z)) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin L → Fin (n+1) => PF P x)).card =
      ∑ k ∈ Finset.range (L+1), (n+1).choose k *
        (Finset.univ.filter (fun y : Fin L → Fin k => Function.Surjective y ∧ PF P y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin L → Fin (n+1) => (Finset.univ.image x).card)
    (t := Finset.range (L+1))]
  · apply Finset.sum_congr rfl
    intro k _
    have h1 : ((Finset.univ.filter (fun x : Fin L → Fin (n+1) => PF P x)).filter
        (fun x => (Finset.univ.image x).card = k)).card =
        Fintype.card {x : Fin L → Fin (n+1) // PF P x ∧ (Finset.univ.image x).card = k} := by
      rw [Finset.filter_filter, Fintype.card_subtype]
    rw [h1, Fintype.card_congr (pat_equiv P hP n k), Fintype.card_prod, Fintype.card_subtype,
      Fintype.card_subtype]
    congr 1
    have : (Finset.univ.filter (fun S : Finset (Fin (n+1)) => S.card = k)) =
        Finset.powersetCard k (Finset.univ : Finset (Fin (n+1))) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard]
    simp
  · intro x _
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin L))) (f := x)
    simp at this
    omega
end RankPatterns

open RankPatterns PowerSeries

private theorem same_max (x y : Fin 6 → ℕ) (h : ordEq x y) (i j : Fin 6) :
    ∃ k, max (x i) (x j) = x k ∧ max (y i) (y j) = y k := by
  have hh : x i ≤ x j ↔ y i ≤ y j := by
    simpa only [not_lt] using not_congr (h j i).1
  by_cases hi : x i ≤ x j
  · exact ⟨j,max_eq_right hi,max_eq_right (hh.mp hi)⟩
  · exact ⟨i,max_eq_left (le_of_not_ge hi),max_eq_left (le_of_not_ge (mt hh.mpr hi))⟩

private theorem same_min (x y : Fin 6 → ℕ) (h : ordEq x y) (i j : Fin 6) :
    ∃ k, min (x i) (x j) = x k ∧ min (y i) (y j) = y k := by
  have hh : x i ≤ x j ↔ y i ≤ y j := by
    simpa only [not_lt] using not_congr (h j i).1
  by_cases hi : x i ≤ x j
  · exact ⟨i,min_eq_left hi,min_eq_left (hh.mp hi)⟩
  · exact ⟨j,min_eq_right (le_of_not_ge hi),min_eq_right (le_of_not_ge (mt hh.mpr hi))⟩

private theorem same_good (x y : Fin 6 → ℕ) (h : ordEq x y) : good x ↔ good y := by
  have hterm (i j k l m n : Fin 6) :
      max (max (x i) (x j)) (x k) = min (min (x l) (x m)) (x n) ↔
        max (max (y i) (y j)) (y k) = min (min (y l) (y m)) (y n) := by
    obtain ⟨a,xa,ya⟩ := same_max x y h i j
    obtain ⟨b,xb,yb⟩ := same_max x y h a k
    obtain ⟨c,xc,yc⟩ := same_min x y h l m
    obtain ⟨d,xd,yd⟩ := same_min x y h c n
    rw [xa,ya,xb,yb,xc,yc,xd,yd]
    exact (h b d).2
  simp only [good,split33,hterm]

private def patternNumber (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun y : Fin 6 → Fin k => Function.Surjective y ∧
    good (fun i => (y i : ℕ)))).card

private def digit (k t j : ℕ) : ℕ := t / k^j % k

private def covers (k t : ℕ) : Prop :=
  ∀ i < k, ∃ j < 6, digit k t j = i

private instance (k t : ℕ) : Decidable (covers k t) := by
  unfold covers
  infer_instance

private def rankMask (xs : List ℕ) : ℕ :=
  xs.foldr (fun x m => 2^x ||| m) 0

private theorem rankMask_bit (xs : List ℕ) (j : ℕ) :
    (rankMask xs).testBit j = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [rankMask]
  | cons x xs ih =>
    simp only [rankMask,List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp [eq_comm]

private theorem fullRanks_iff (k t : ℕ) (hk : 0 < k) :
    covers k t ↔ rankMask ((List.range 6).map (digit k t)) = rankMask (List.range k) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [rankMask_bit,rankMask_bit,List.mem_range,List.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact Nat.mod_lt _ hk
    · intro hj
      obtain ⟨i,hi,he⟩ := h j hj
      exact ⟨i,List.mem_range.mpr hi,he⟩
  · intro h j hj
    have hbit : (rankMask ((List.range 6).map (digit k t))).testBit j = true := by
      rw [h,rankMask_bit]
      exact List.mem_range.mpr hj
    obtain ⟨i,hi,he⟩ := List.mem_map.mp ((rankMask_bit _ _).mp hbit)
    exact ⟨i,List.mem_range.mp hi,he⟩

private def weight (k t : ℕ) : ℕ :=
  if rankMask ((List.range 6).map (digit k t)) = rankMask (List.range k) ∧
      good (fun j => digit k t j.val) then 1 else 0

private theorem covers_iff (k : ℕ) (t : Fin (k^6)) :
    Function.Surjective ((finFunctionFinEquiv (m := k) (n := 6)).symm t) ↔ covers k t.val := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := h ⟨i,hi⟩
    exact ⟨j.val,j.isLt,congrArg Fin.val hj⟩
  · intro h i
    obtain ⟨j,hj,he⟩ := h i.val i.isLt
    exact ⟨⟨j,hj⟩,Fin.ext he⟩

private theorem count_weights (k : ℕ) :
    patternNumber k = ∑ t ∈ Finset.range (k^6), weight k t := by
  unfold patternNumber
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (weight k)]
  apply Fintype.sum_equiv (finFunctionFinEquiv (m := k) (n := 6))
  intro y
  have he (t : Fin (k^6)) :
      (Function.Surjective ((finFunctionFinEquiv (m := k) (n := 6)).symm t) ∧
          good (fun j => (((finFunctionFinEquiv (m := k) (n := 6)).symm t) j).val)) ↔
        (covers k t.val ∧ good (fun j => digit k t.val j.val)) :=
      and_congr (covers_iff k t) Iff.rfl
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (y 0).isLt
  have hh := (he (finFunctionFinEquiv y)).trans (and_congr (fullRanks_iff k _ hk) Iff.rfl)
  rw [Equiv.symm_apply_apply] at hh
  unfold weight
  rw [if_congr hh rfl rfl]

private theorem extendCount {k a p : ℕ} (b q : ℕ)
    (prior : ∑ i ∈ Finset.range a, weight k i = p)
    (block : (∑ i ∈ Finset.range b, weight k (a+i)) = q := by decide +kernel) :
    ∑ i ∈ Finset.range (a+b), weight k i = p+q := by
  rw [Finset.sum_range_add,prior,block]

private theorem pn0 : patternNumber 0 = 0 := by
  rw [count_weights]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn1 : patternNumber 1 = 1 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 1 i = 0 := by simp
  have t := prefix0
  have t := extendCount 1 1 t
  exact t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn2 : patternNumber 2 = 42 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 2 i = 0 := by simp
  have t := prefix0
  have t := extendCount 64 42 t
  exact t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn3 : patternNumber 3 = 300 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 3 i = 0 := by simp
  have t := prefix0
  have t := extendCount 256 92 t
  have t := extendCount 256 125 t
  have t := extendCount 217 83 t
  exact t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn4 : patternNumber 4 = 600 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 4 i = 0 := by simp
  have t := prefix0
  have t := extendCount 256 12 t
  have t := extendCount 256 46 t
  have t := extendCount 256 40 t
  have t := extendCount 256 32 t
  have t := extendCount 256 46 t
  have t := extendCount 256 36 t
  have t := extendCount 256 48 t
  have t := extendCount 256 40 t
  have t := extendCount 256 40 t
  have t := extendCount 256 48 t
  have t := extendCount 256 36 t
  have t := extendCount 256 46 t
  have t := extendCount 256 32 t
  have t := extendCount 256 40 t
  have t := extendCount 256 46 t
  have t := extendCount 256 12 t
  exact t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn5 : patternNumber 5 = 360 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 5 i = 0 := by simp
  have t := prefix0
  have t := extendCount 256 0 t
  have t := extendCount 256 0 t
  have t := extendCount 256 0 t
  have t := extendCount 256 6 t
  have t := extendCount 256 6 t
  have t := extendCount 256 6 t
  have t := extendCount 256 13 t
  have t := extendCount 256 5 t
  have t := extendCount 256 9 t
  have t := extendCount 256 3 t
  have t := extendCount 256 6 t
  have t := extendCount 256 6 t
  have t := extendCount 256 0 t
  have t := extendCount 256 8 t
  have t := extendCount 256 4 t
  have t := extendCount 256 0 t
  have t := extendCount 256 0 t
  have t := extendCount 256 6 t
  have t := extendCount 256 12 t
  have t := extendCount 256 9 t
  have t := extendCount 256 6 t
  have t := extendCount 256 3 t
  have t := extendCount 256 3 t
  have t := extendCount 256 9 t
  have t := extendCount 256 0 t
  have t := extendCount 256 12 t
  have t := extendCount 256 12 t
  have t := extendCount 256 8 t
  have t := extendCount 256 12 t
  have t := extendCount 256 12 t
  have t := extendCount 256 8 t
  have t := extendCount 256 11 t
  have t := extendCount 256 13 t
  have t := extendCount 256 8 t
  have t := extendCount 256 11 t
  have t := extendCount 256 13 t
  have t := extendCount 256 0 t
  have t := extendCount 256 7 t
  have t := extendCount 256 5 t
  have t := extendCount 256 3 t
  have t := extendCount 256 6 t
  have t := extendCount 256 9 t
  have t := extendCount 256 12 t
  have t := extendCount 256 6 t
  have t := extendCount 256 0 t
  have t := extendCount 256 0 t
  have t := extendCount 256 4 t
  have t := extendCount 256 8 t
  have t := extendCount 256 0 t
  have t := extendCount 256 5 t
  have t := extendCount 256 7 t
  have t := extendCount 256 3 t
  have t := extendCount 256 9 t
  have t := extendCount 256 4 t
  have t := extendCount 256 13 t
  have t := extendCount 256 7 t
  have t := extendCount 256 6 t
  have t := extendCount 256 6 t
  have t := extendCount 256 0 t
  have t := extendCount 256 0 t
  have t := extendCount 256 0 t
  have t := extendCount 9 0 t
  exact t

set_option maxHeartbeats 2500000 in
private theorem pn6 : patternNumber 6 = 0 := by
  rw [patternNumber, Finset.card_eq_zero]
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨sur,h⟩
  have inj : Function.Injective y := Finite.injective_iff_surjective.mpr sur
  simp only [good,split33,max_def,min_def] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals split_ifs at h <;> exact absurd (inj (Fin.ext h)) (by decide)

private theorem values (n : ℕ) : a n = 1 * (n+1).choose 1 + 42 * (n+1).choose 2 + 300 * (n+1).choose 3 + 600 * (n+1).choose 4 + 360 * (n+1).choose 5 := by
  have h : a n = ∑ k ∈ Finset.range 7, (n+1).choose k * patternNumber k := by
    classical
    let u : Finset (Fin 6 → Fin (n+1)) := Finset.univ.filter (fun x => PF good x)
    have hu : a n = u.card := by
      unfold a u
      apply congrArg Finset.card
      ext x
      constructor
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
    rw [hu, show u.card = _ from count_pat good same_good n]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
  simpa [Finset.sum_range_succ, pn0, pn1, pn2, pn3, pn4, pn5, pn6, Nat.mul_comm] using h

private def chooseSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => ((n+1).choose (k+1) : ℤ))

private theorem shifted_choose (k : ℕ) :
    chooseSeries k = X ^ k * PowerSeries.mk (fun n => ((k+1+n).choose (k+1) : ℤ)) := by
  ext n
  rw [chooseSeries, coeff_mk, coeff_X_pow_mul']
  split_ifs with hn
  · rw [coeff_mk, show k + 1 + (n-k) = n+1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+1 < k+1), Nat.cast_zero]

private theorem cancel_choose (k d : ℕ) (hk : k+2 ≤ d) :
    chooseSeries k * (1-X)^d = X^k * (1-X)^(d-(k+2)) := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ (k+1)
  have he : (1-X : PowerSeries ℤ)^d =
      (1-X)^(k+2) * (1-X)^(d-(k+2)) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [shifted_choose, he]
  calc
    (X^k * PowerSeries.mk (fun n => ((k+1+n).choose (k+1) : ℤ))) *
        ((1-X)^(k+2) * (1-X)^(d-(k+2))) =
        X^k * ((PowerSeries.mk (fun n => ((k+1+n).choose (k+1) : ℤ)) * (1-X)^(k+2)) *
          (1-X)^(d-(k+2))) := by simp only [mul_assoc]
    _ = _ := by rw [h, one_mul]

private def seqSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))

private theorem series_eq : seqSeries = C (1:ℤ) * chooseSeries 0 + C (42:ℤ) * chooseSeries 1 + C (300:ℤ) * chooseSeries 2 + C (600:ℤ) * chooseSeries 3 + C (360:ℤ) * chooseSeries 4 - 1 := by
  ext n
  simp only [seqSeries, chooseSeries, coeff_mk, coeff_C_mul, map_add, map_sub]
  by_cases hn : n = 0
  · subst n; norm_num [coeff_one, Nat.choose_eq_zero_of_lt]
  · simp [hn, coeff_one, values]

private theorem gf : seqSeries * (1-X)^6 = X * (44 + 165 * X + 142 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
  rw [series_eq]
  simp only [add_mul, sub_mul, mul_assoc, one_mul, cancel_choose 0 6 (by decide), cancel_choose 1 6 (by decide), cancel_choose 2 6 (by decide), cancel_choose 3 6 (by decide), cancel_choose 4 6 (by decide)]
  simp only [map_ofNat, map_one]
  ring

end OMA.S_oeis_a250337

open OMA.S_oeis_a250337 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a250337.main := by
  refine ⟨?_, gf⟩
  intro n hn
  have hd : (1 - X : PowerSeries ℤ)^6 = 1 - C (6 : ℤ) * X^1 + C (15 : ℤ) * X^2 - C (20 : ℤ) * X^3 + C (15 : ℤ) * X^4 - C (6 : ℤ) * X^5 + X^6 := by
    simp only [map_ofNat]
    ring
  have he : (X * (44 + 165 * X + 142 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : PowerSeries ℤ) = C (44 : ℤ) * X^1 + C (165 : ℤ) * X^2 + C (142 : ℤ) * X^3 + C (4 : ℤ) * X^4 + C (6 : ℤ) * X^5 - X^6 := by
    simp only [map_ofNat]
    ring
  have hc (c : ℤ) (k : ℕ) :
      coeff n (seqSeries * (C c * X^k)) =
        c * (if k ≤ n then coeff (n-k) seqSeries else 0) := by
    rw [mul_left_comm,coeff_C_mul,coeff_mul_X_pow']
  have h := congrArg (coeff n) gf
  rw [hd,he] at h
  simp only [mul_add,mul_sub,mul_one,map_add,map_sub,hc] at h
  simp only [coeff_C_mul,coeff_X_pow,coeff_C,coeff_X,coeff_mul_X_pow',seqSeries,coeff_mk, show ¬ n = 0 by omega, show ¬ n = 1 by omega, show ¬ n = 2 by omega, show ¬ n = 3 by omega, show ¬ n = 4 by omega, show ¬ n = 5 by omega, show ¬ n = 6 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega, show n - 6 ≠ 0 by omega, if_true, if_false] at h
  linarith