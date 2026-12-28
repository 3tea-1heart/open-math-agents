import OMAReductions.R_saw_3d_polynomially_subballistic_R1
import Mathlib

/-!
# Hammersley–Welsh bound for three-dimensional self-avoiding walks

Credit for the adaptation and final argument: @remuonageru

The first two parts of the credited ratio-limit proof below use the identical
nearest-neighbour walk definition. Only the ambient namespace and local count
definition change. The new argument at the end supplies the root limit and
absorbs the shift in the bridge estimate, recovering the all-length bound.
-/

open OMA.S_saw_3d_polynomially_subballistic

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ca12c012e0ba4e0f61201feab136631c9be4d45/proofs/saw-one-step-ratio-limit.R1.H1.lean (Parts 1 and 2)
-- Credit: @longvvy

namespace SAWProof
noncomputable def count (d n : ℕ) : ℕ := (saw d n).ncard

open Filter Topology BigOperators
open OMA.S_saw_3d_polynomially_subballistic

/-! ## Part 1: Basic SAW Properties, Submultiplicativity, `2 ≤ μ`, and `1 ≤ a n` -/

/-- Coordinate-wise bound on any walk starting at `0` with `ℓ¹`-unit steps. -/
lemma saw_coord_abs_le {d n : ℕ} {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    (k : Fin (n + 1)) (i : Fin d) : |w k i| ≤ n := by
  rcases hw with ⟨hw0, _, hstep⟩
  have haux : ∀ m : ℕ, (hm : m ≤ n) → |w ⟨m, Nat.lt_succ_of_le hm⟩ i| ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _
      have : w ⟨0, Nat.zero_lt_succ n⟩ = w 0 := rfl
      rw [this, hw0]
      simp
    | succ m ih =>
      intro hm
      have hm' : m < n := hm
      have h1 : |w (⟨m, hm'⟩ : Fin n).succ i - w (⟨m, hm'⟩ : Fin n).castSucc i| ≤
          ∑ j : Fin d, |w (⟨m, hm'⟩ : Fin n).succ j - w (⟨m, hm'⟩ : Fin n).castSucc j| :=
        Finset.single_le_sum
          (f := fun j => |w (⟨m, hm'⟩ : Fin n).succ j - w (⟨m, hm'⟩ : Fin n).castSucc j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      rw [hstep ⟨m, hm'⟩] at h1
      have h2 := ih (Nat.le_of_lt hm')
      have hcs : (⟨m, hm'⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ :=
        Fin.ext rfl
      have hsc : (⟨m, hm'⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
        Fin.ext rfl
      rw [hcs, hsc] at h1
      have htri := abs_add_le (w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ i)
        (w ⟨m + 1, Nat.lt_succ_of_le hm⟩ i - w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ i)
      rw [add_sub_cancel] at htri
      push_cast
      omega
  have hk := haux k.1 (Nat.le_of_lt_succ k.2)
  have hkeq : (⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.2)⟩ : Fin (n + 1)) = k := Fin.ext rfl
  rw [hkeq] at hk
  exact le_trans hk (Nat.cast_le.mpr (Nat.le_of_lt_succ k.2))

/-- The set of `n`-step self-avoiding walks in `ℤ^d` is finite. -/
lemma finite_saw (d n : ℕ) : (saw d n).Finite := by
  let B : Set (Fin (n + 1) → Fin d → ℤ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-(n : ℤ)) (n : ℤ)
  have hB : B.Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hB.subset ?_
  intro w hw k _ i _
  exact abs_le.mp (saw_coord_abs_le hw k i)

/-- Standard basis vector `e_r` in `ℤ^d`. -/
def stdBasis (d : ℕ) (r : Fin d) : Fin d → ℤ :=
  fun i => if i = r then 1 else 0

lemma l1_stdBasis (d : ℕ) (r : Fin d) : ∑ i : Fin d, |stdBasis d r i| = 1 := by
  simp [stdBasis, apply_ite abs]

lemma l1_neg_stdBasis (d : ℕ) (r : Fin d) : ∑ i : Fin d, |-stdBasis d r i| = 1 := by
  have : ∀ i : Fin d, |-stdBasis d r i| = |stdBasis d r i| := fun i => abs_neg _
  simp_rw [this]
  exact l1_stdBasis d r

/-- `count d 0 = 1`. -/
lemma count_zero (d : ℕ) : count d 0 = 1 := by
  unfold count
  have h : saw d 0 = {0} := by
    ext w
    simp only [saw, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw0, _, _⟩
      ext k i
      fin_cases k
      exact congrFun hw0 i
    · rintro rfl
      refine ⟨rfl, ?_, fun j => Fin.elim0 j⟩
      intro a b _
      fin_cases a; fin_cases b; rfl
  rw [h, Set.ncard_singleton]

/-- Monotone binary walk using `+e_0` and `+e_1` for `d ≥ 2`. -/
def monoWalk {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (b : Fin n → Bool) : Fin (n + 1) → Fin d → ℤ :=
  fun k => ∑ t ∈ Finset.range k.1,
    if ht : t < n then
      (if b ⟨t, ht⟩ then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩)
    else 0

lemma monoWalk_step {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (b : Fin n → Bool) (j : Fin n) :
    monoWalk hd n b j.succ - monoWalk hd n b j.castSucc =
      if b j then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩ := by
  ext i
  simp only [monoWalk, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Fin.val_succ,
    Fin.val_castSucc, Finset.sum_range_succ, add_sub_cancel_left, dif_pos j.2, Fin.eta]

lemma monoWalk_mem_saw {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (b : Fin n → Bool) :
    monoWalk hd n b ∈ saw d n := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp [monoWalk]
  · intro k₁ k₂ hEq
    have hsum : ∀ k : Fin (n + 1), ∑ i : Fin d, monoWalk hd n b k i = (k.1 : ℤ) := by
      intro k
      simp only [monoWalk, Finset.sum_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ t ∈ Finset.range k.1,
          (∑ i : Fin d, (if ht : t < n then
            (if b ⟨t, ht⟩ then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩)
            else 0) i) = 1 := by
        intro t ht_mem
        have ht : t < n := lt_of_lt_of_le (Finset.mem_range.mp ht_mem) (Nat.le_of_lt_succ k.2)
        rw [dif_pos ht]
        cases b ⟨t, ht⟩ <;> simp [stdBasis]
      rw [Finset.sum_congr rfl hinner]
      simp
    have h1 := hsum k₁
    have h2 := hsum k₂
    rw [hEq] at h1
    exact Fin.ext (Int.ofNat.inj (h1.symm.trans h2))
  · intro j
    have hst := monoWalk_step hd n b j
    have hpt : ∀ i, monoWalk hd n b j.succ i - monoWalk hd n b j.castSucc i =
        (if b j then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩) i :=
      fun i => congrFun hst i
    simp_rw [hpt]
    cases b j <;> simp [l1_stdBasis]

lemma monoWalk_injective {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Function.Injective (monoWalk hd n) := by
  intro b₁ b₂ hEq
  ext j
  have hst₁ := monoWalk_step hd n b₁ j
  have hst₂ := monoWalk_step hd n b₂ j
  rw [hEq] at hst₁
  have heq := hst₁.symm.trans hst₂
  have h0 := congrFun heq ⟨0, by omega⟩
  cases hb₁ : b₁ j <;> cases hb₂ : b₂ j
  · rfl
  · simp [hb₁, hb₂, stdBasis] at h0
  · simp [hb₁, hb₂, stdBasis] at h0
  · rfl

/-- `2^n ≤ count d n` for `d ≥ 2`. -/
lemma two_pow_le_count {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : 2 ^ n ≤ count d n := by
  unfold count
  have hsub : Set.range (monoWalk hd n) ⊆ saw d n := by
    rintro _ ⟨b, rfl⟩
    exact monoWalk_mem_saw hd n b
  have hcard := Set.ncard_le_ncard hsub (finite_saw d n)
  rw [Set.ncard_range_of_injective (monoWalk_injective hd n)] at hcard
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hcard

lemma count_pos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : 0 < count d n :=
  lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) (two_pow_le_count hd n)

/-- Head `m` steps of an `(m + n)`-step walk. -/
def walkHead {d m n : ℕ} (w : Fin (m + n + 1) → Fin d → ℤ) : Fin (m + 1) → Fin d → ℤ :=
  fun k => w ⟨k.1, by omega⟩

/-- Translated tail `n` steps of an `(m + n)`-step walk. -/
def walkTail {d m n : ℕ} (w : Fin (m + n + 1) → Fin d → ℤ) : Fin (n + 1) → Fin d → ℤ :=
  fun k => w ⟨m + k.1, by omega⟩ - w ⟨m, by omega⟩

lemma walkHead_mem_saw {d m n : ℕ} {w : Fin (m + n + 1) → Fin d → ℤ} (hw : w ∈ saw d (m + n)) :
    walkHead w ∈ saw d m := by
  rcases hw with ⟨hw0, hinj, hstep⟩
  refine ⟨hw0, ?_, ?_⟩
  · intro a b hab
    have := hinj hab
    exact Fin.ext (Fin.mk.inj this)
  · intro j
    have hdiff : ∀ i, walkHead w j.succ i - walkHead w j.castSucc i =
        w (⟨j.1, by omega⟩ : Fin (m + n)).succ i -
        w (⟨j.1, by omega⟩ : Fin (m + n)).castSucc i := by
      intro i
      simp only [walkHead]
      rfl
    simp_rw [hdiff]
    exact hstep ⟨j.1, by omega⟩

lemma walkTail_mem_saw {d m n : ℕ} {w : Fin (m + n + 1) → Fin d → ℤ} (hw : w ∈ saw d (m + n)) :
    walkTail w ∈ saw d n := by
  rcases hw with ⟨_, hinj, hstep⟩
  refine ⟨by ext i; simp [walkTail], ?_, ?_⟩
  · intro a b hab
    have h1 : w ⟨m + a.1, by omega⟩ = w ⟨m + b.1, by omega⟩ := by
      ext i
      have hi := congrFun hab i
      simp only [walkTail, Pi.sub_apply] at hi
      omega
    have h2 := Fin.mk.inj (hinj h1)
    exact Fin.ext (by omega)
  · intro j
    have hdiff : ∀ i, walkTail w j.succ i - walkTail w j.castSucc i =
        w (⟨m + j.1, by omega⟩ : Fin (m + n)).succ i -
        w (⟨m + j.1, by omega⟩ : Fin (m + n)).castSucc i := by
      intro i
      simp only [walkTail, Pi.sub_apply]
      have h1 : w ⟨m + j.succ.1, by omega⟩ i = w (⟨m + j.1, by omega⟩ : Fin (m + n)).succ i :=
        congrFun (congrArg w (Fin.ext (Nat.add_assoc m j.1 1))) i
      have h2 : w ⟨m + j.castSucc.1, by omega⟩ i = w (⟨m + j.1, by omega⟩ : Fin (m + n)).castSucc i :=
        rfl
      rw [h1, h2]
      omega
    simp_rw [hdiff]
    exact hstep ⟨m + j.1, by omega⟩

/-- Submultiplicativity: `count d (m + n) ≤ count d m * count d n`. -/
lemma count_submult (d m n : ℕ) : count d (m + n) ≤ count d m * count d n := by
  unfold count
  let f : (Fin (m + n + 1) → Fin d → ℤ) → (Fin (m + 1) → Fin d → ℤ) × (Fin (n + 1) → Fin d → ℤ) :=
    fun w => (walkHead w, walkTail w)
  have hf_maps : Set.MapsTo f (saw d (m + n)) (saw d m ×ˢ saw d n) :=
    fun w hw => ⟨walkHead_mem_saw hw, walkTail_mem_saw hw⟩
  have hf_inj : Set.InjOn f (saw d (m + n)) := by
    intro w₁ _ w₂ _ hEq
    have hH : walkHead w₁ = walkHead w₂ := congrArg Prod.fst hEq
    have hT : walkTail w₁ = walkTail w₂ := congrArg Prod.snd hEq
    ext k i
    by_cases hk : k.1 ≤ m
    · have := congrFun (congrFun hH ⟨k.1, Nat.lt_succ_of_le hk⟩) i
      simpa [walkHead] using this
    · have hlt : k.1 - m < n + 1 := by omega
      have h1 := congrFun (congrFun hT ⟨k.1 - m, hlt⟩) i
      have h2 := congrFun (congrFun hH ⟨m, Nat.lt_succ_self m⟩) i
      simp only [walkTail, walkHead, Pi.sub_apply] at h1 h2
      have hidx : (⟨m + (k.1 - m), by omega⟩ : Fin (m + n + 1)) = k := by
        ext; dsimp; omega
      rw [hidx] at h1
      omega
  have hfin : (saw d m ×ˢ saw d n).Finite := (finite_saw d m).prod (finite_saw d n)
  have hle := Set.ncard_le_ncard_of_injOn f hf_maps hf_inj hfin
  rwa [Set.ncard_prod] at hle

lemma count_mul_le_pow (d m q : ℕ) : count d (q * m) ≤ (count d m) ^ q := by
  induction q with
  | zero => simp [count_zero]
  | succ q ih =>
    rw [Nat.succ_mul, pow_succ']
    have h1 := count_submult d m (q * m)
    rw [Nat.add_comm (q * m) m]
    exact le_trans h1 (Nat.mul_le_mul_left _ ih)

/-- `2 ≤ μ` whenever `d ≥ 2` and `(count d n)^(1/n) → μ`. -/
lemma two_le_mu {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) :
    2 ≤ μ := by
  refine ge_of_tendsto hμ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h2 : ((2 : ℝ) ^ n) ≤ (count d n : ℝ) := by exact_mod_cast two_pow_le_count hd n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / n) = 2 := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num)]
    field_simp [hn0]
    simp
  rw [← hpow]
  exact Real.rpow_le_rpow (by positivity) h2 (by positivity)

/-- Fekete lower bound: `μ^m ≤ count d m` for every `m : ℕ`. -/
lemma mu_pow_le_count {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ))
    (m : ℕ) : μ ^ m ≤ (count d m : ℝ) := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  have hμpos : 0 ≤ μ := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [count_zero]
  · have hsubseq : Tendsto (fun q : ℕ => (q + 1) * m) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => ?_⟩
      calc B ≤ q + 1 := by omega
        _ = (q + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (q + 1) * m := Nat.mul_le_mul_left _ hm
    have hlim := hμ.comp hsubseq
    have hle : μ ≤ (count d m : ℝ) ^ ((1 : ℝ) / m) := by
      refine le_of_tendsto hlim ?_
      filter_upwards with q
      simp only [Function.comp_apply]
      have hcnt : (count d ((q + 1) * m) : ℝ) ≤ ((count d m : ℝ) ^ (q + 1)) := by
        exact_mod_cast count_mul_le_pow d m (q + 1)
      have h1 := Real.rpow_le_rpow (by positivity) hcnt
        (show (0 : ℝ) ≤ (1 : ℝ) / (((q + 1) * m : ℕ) : ℝ) by positivity)
      have hqm0 : ((q + 1 : ℝ)) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((count d m : ℝ) ^ (q + 1)) ^ ((1 : ℝ) / (((q + 1) * m : ℕ) : ℝ)) =
          (count d m : ℝ) ^ ((1 : ℝ) / m) := by
        rw [← Real.rpow_natCast (count d m : ℝ) (q + 1),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        field_simp [hqm0, hm0]
      rwa [h2] at h1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := Real.rpow_le_rpow hμpos hle (Nat.cast_nonneg m)
    rw [Real.rpow_natCast] at hpow
    have hrhs : ((count d m : ℝ) ^ ((1 : ℝ) / m)) ^ (m : ℝ) = (count d m : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      field_simp [hm0]
      simp
    rwa [hrhs] at hpow

lemma one_le_a {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ))
    (n : ℕ) : 1 ≤ (count d n : ℝ) / μ ^ n := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  have hpow : 0 < μ ^ n := pow_pos (by linarith) n
  rw [one_le_div hpow]
  exact mu_pow_le_count hd hμ n

end SAWProof

namespace SAWProof

open Filter Topology BigOperators
open OMA.S_saw_3d_polynomially_subballistic

/-! ## Part 2: Bridges, Half-Space Unfolding, and the Hammersley–Welsh Bound -/

lemma ncard_coe_finset {α : Type*} (s : Finset α) : (s : Set α).ncard = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : ((insert a s : Finset α) : Set α) = {a} ∪ (s : Set α) := by ext x; simp
    have hdisj : Disjoint ({a} : Set α) (s : Set α) := by simp [ha]
    rw [hEq, Set.ncard_union_eq hdisj (Set.finite_singleton a) s.finite_toSet,
      Set.ncard_singleton, ih, Finset.card_insert_of_notMem ha, Nat.add_comm]

lemma ncard_biUnion_finset_le {α β : Type*} [DecidableEq α] (s : Finset α) (t : α → Set β) :
    (⋃ i ∈ (s : Set α), t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ ((insert a s : Finset α) : Set α), t i) =
        t a ∪ ⋃ i ∈ (s : Set α), t i := by
      ext x; simp
    rw [hEq, Finset.sum_insert ha]
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)

lemma ncard_biUnion_finset_eq {α β : Type*} [DecidableEq α] (s : Finset α) (t : α → Set β)
    (hfin : ∀ i ∈ s, (t i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) :
    (⋃ i ∈ (s : Set α), t i).ncard = ∑ i ∈ s, (t i).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ ((insert a s : Finset α) : Set α), t i) =
        t a ∪ ⋃ i ∈ (s : Set α), t i := by
      ext x; simp
    have hfin_a : (t a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_rest : (⋃ i ∈ (s : Set α), t i).Finite :=
      s.finite_toSet.biUnion fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (t a) (⋃ i ∈ (s : Set α), t i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun hEq' => ha (hEq' ▸ hi))
    rw [hEq, Set.ncard_union_eq hdisj_a hfin_a hfin_rest, Finset.sum_insert ha,
      ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Cast a walk along a length equality `n₁ = n₂`. -/
def castWalk {d n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin (n₁ + 1) → Fin d → ℤ) :
    Fin (n₂ + 1) → Fin d → ℤ :=
  fun k => w ⟨k.1, by omega⟩

lemma castWalk_mem_saw {d n₁ n₂ : ℕ} (h : n₁ = n₂) {w : Fin (n₁ + 1) → Fin d → ℤ}
    (hw : w ∈ saw d n₁) : castWalk h w ∈ saw d n₂ := by
  subst h; exact hw

/-- Concatenation of an `m`-step walk and an `n`-step walk. -/
def walkConcat {d m n : ℕ} (u : Fin (m + 1) → Fin d → ℤ) (v : Fin (n + 1) → Fin d → ℤ) :
    Fin (m + n + 1) → Fin d → ℤ :=
  fun k => if hk : k.1 ≤ m then u ⟨k.1, Nat.lt_succ_of_le hk⟩
    else u (Fin.last m) + v ⟨k.1 - m, by omega⟩

lemma walkHead_walkConcat {d m n : ℕ} (u : Fin (m + 1) → Fin d → ℤ)
    (v : Fin (n + 1) → Fin d → ℤ) :
    walkHead (walkConcat u v) = u := by
  ext k i
  have hk : k.1 ≤ m := Nat.le_of_lt_succ k.2
  simp [walkHead, walkConcat, hk]

lemma walkTail_walkConcat {d m n : ℕ} (u : Fin (m + 1) → Fin d → ℤ)
    {v : Fin (n + 1) → Fin d → ℤ} (hv0 : v 0 = 0) :
    walkTail (walkConcat u v) = v := by
  ext k i
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hkeq : k = 0 := Fin.ext hk0
    subst hkeq
    simp [walkTail, walkConcat, hv0]
  · have hnot : ¬ (m + k.1 ≤ m) := by omega
    have hmle : m ≤ m := le_rfl
    simp only [walkTail, walkConcat, dif_neg hnot, dif_pos hmle, Pi.add_apply, Pi.sub_apply]
    have hidx1 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    have hidx2 : (⟨m + k.1 - m, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2]
    ring

/-- Reversing an `m`-step walk and translating start to `0`. -/
def revWalk {d m : ℕ} (w : Fin (m + 1) → Fin d → ℤ) : Fin (m + 1) → Fin d → ℤ :=
  fun k => w ⟨m - k.1, by omega⟩ - w ⟨m, Nat.lt_succ_self m⟩

lemma revWalk_mem_saw {d m : ℕ} {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ saw d m) :
    revWalk w ∈ saw d m := by
  rcases hw with ⟨_, hinj, hstep⟩
  refine ⟨by ext i; simp [revWalk], ?_, ?_⟩
  · intro a b hab
    have hEq : w ⟨m - a.1, by omega⟩ = w ⟨m - b.1, by omega⟩ := by
      ext i
      have hi := congrFun hab i
      simp only [revWalk, Pi.sub_apply] at hi
      omega
    have := Fin.mk.inj (hinj hEq)
    exact Fin.ext (by omega)
  · intro j
    have hdiff : ∀ i, |revWalk w j.succ i - revWalk w j.castSucc i| =
        |w (⟨m - 1 - j.1, by omega⟩ : Fin m).succ i -
         w (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc i| := by
      intro i
      simp only [revWalk, Pi.sub_apply]
      have h1 : (⟨m - j.succ.1, by omega⟩ : Fin (m + 1)) =
          (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc := by ext; simp; omega
      have h2 : (⟨m - j.castSucc.1, by omega⟩ : Fin (m + 1)) =
          (⟨m - 1 - j.1, by omega⟩ : Fin m).succ := by ext; simp; omega
      rw [h1, h2]
      rw [show w (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc i - w ⟨m, Nat.lt_succ_self m⟩ i -
          (w (⟨m - 1 - j.1, by omega⟩ : Fin m).succ i - w ⟨m, Nat.lt_succ_self m⟩ i) =
          -(w (⟨m - 1 - j.1, by omega⟩ : Fin m).succ i -
            w (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc i) by ring, abs_neg]
    simp_rw [hdiff]
    exact hstep ⟨m - 1 - j.1, by omega⟩

section Bridges

variable {d : ℕ} [NeZero d]

/-- An `n`-step bridge along coordinate `0`: `0 < w k 0 ≤ w n 0` for all `1 ≤ k ≤ n`. -/
def bridge (d n : ℕ) [NeZero d] : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ saw d n ∧ ∀ k : Fin (n + 1), 0 < k.1 → 0 < w k 0 ∧ w k 0 ≤ w (Fin.last n) 0}

/-- Bridges of length `n` with final `0`-coordinate equal to `A`. -/
def bridgeSpan (d n A : ℕ) [NeZero d] : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ bridge d n ∧ w (Fin.last n) 0 = (A : ℤ)}

/-- An `n`-step half-space walk along coordinate `0`: `0 < w k 0` for all `1 ≤ k ≤ n`. -/
def halfSpace (d n : ℕ) [NeZero d] : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ saw d n ∧ ∀ k : Fin (n + 1), 0 < k.1 → 0 < w k 0}

noncomputable def bCount (d n : ℕ) [NeZero d] : ℕ := (bridge d n).ncard
noncomputable def bCountSpan (d n A : ℕ) [NeZero d] : ℕ := (bridgeSpan d n A).ncard
noncomputable def hCount (d n : ℕ) [NeZero d] : ℕ := (halfSpace d n).ncard

lemma finite_bridge (d n : ℕ) [NeZero d] : (bridge d n).Finite :=
  (finite_saw d n).subset fun _ hw => hw.1

lemma finite_bridgeSpan (d n A : ℕ) [NeZero d] : (bridgeSpan d n A).Finite :=
  (finite_bridge d n).subset fun _ hw => hw.1

lemma finite_halfSpace (d n : ℕ) [NeZero d] : (halfSpace d n).Finite :=
  (finite_saw d n).subset fun _ hw => hw.1

lemma bridge_subset_saw (d n : ℕ) [NeZero d] : bridge d n ⊆ saw d n := fun _ hw => hw.1

lemma bCount_le_count (d n : ℕ) [NeZero d] : bCount d n ≤ count d n :=
  Set.ncard_le_ncard (bridge_subset_saw d n) (finite_saw d n)

lemma bCount_zero (d : ℕ) [NeZero d] : bCount d 0 = 1 := by
  unfold bCount
  have : bridge d 0 = saw d 0 := by
    ext w
    simp only [bridge, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ k hk
    omega
  rw [this]
  exact count_zero d

lemma bCountSpan_zero_zero (d : ℕ) [NeZero d] : bCountSpan d 0 0 = 1 := by
  unfold bCountSpan
  have : bridgeSpan d 0 0 = saw d 0 := by
    ext w
    simp only [bridgeSpan, bridge, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1.1
    · intro hw
      refine ⟨⟨hw, fun k hk => by omega⟩, ?_⟩
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, hw.1]
      rfl
  rw [this]
  exact count_zero d

lemma bCountSpan_eq_zero_of_gt {n A : ℕ} (hA : n < A) : bCountSpan d n A = 0 := by
  unfold bCountSpan
  rw [Set.ncard_eq_zero (finite_bridgeSpan d n A)]
  ext w
  simp only [bridgeSpan, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hw, _⟩, hspan⟩
  have hle := (abs_le.mp (saw_coord_abs_le hw (Fin.last n) 0)).2
  omega

lemma sum_bCountSpan (d n : ℕ) [NeZero d] :
    ∑ A ∈ Finset.range (n + 1), bCountSpan d n A = bCount d n := by
  classical
  have hfin := finite_bridge d n
  let f : (Fin (n + 1) → Fin d → ℤ) → ℕ := fun w => (w (Fin.last n) 0).toNat
  have hpart : ∀ A ∈ Finset.range (n + 1),
      bCountSpan d n A = ({w ∈ hfin.toFinset | f w = A}).card := by
    intro A _
    unfold bCountSpan
    rw [← ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, bridgeSpan]
    constructor
    · rintro ⟨hwb, hEq⟩
      refine ⟨hwb, ?_⟩
      dsimp [f]
      rw [hEq]
      exact Int.toNat_natCast A
    · rintro ⟨hwb, hfEq⟩
      refine ⟨hwb, ?_⟩
      have hnn : 0 ≤ w (Fin.last n) 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [this, hwb.1.1]; rfl
        · exact le_of_lt ((hwb.2 (Fin.last n) hn).1)
      have := Int.toNat_of_nonneg hnn
      dsimp [f] at hfEq
      omega
  rw [Finset.sum_congr rfl hpart]
  have hmaps : ∀ w ∈ hfin.toFinset, f w ∈ Finset.range (n + 1) := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [Finset.mem_range]
    have hle := (abs_le.mp (saw_coord_abs_le hw.1 (Fin.last n) 0)).2
    dsimp [f]
    omega
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hfilt : ({w ∈ hfin.toFinset | f w ∈ Finset.range (n + 1)}) = hfin.toFinset :=
    Finset.filter_true_of_mem hmaps
  rw [hfilt]
  unfold bCount
  rw [Set.ncard_eq_toFinset_card (bridge d n) hfin]

/-- Reflect coordinate `0` of a walk. -/
def refl0Walk {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : Fin (n + 1) → Fin d → ℤ :=
  fun k i => if i = 0 then -w k 0 else w k i

lemma refl0Walk_involutive {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) :
    refl0Walk (refl0Walk w) = w := by
  ext k i
  by_cases hi : i = 0 <;> simp [refl0Walk, hi]

lemma refl0Walk_mem_saw {n : ℕ} {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n) :
    refl0Walk w ∈ saw d n := by
  rcases hw with ⟨hw0, hinj, hstep⟩
  refine ⟨?_, ?_, ?_⟩
  · ext i; by_cases hi : i = 0 <;> simp [refl0Walk, hi, hw0]
  · intro a b hab
    apply hinj
    ext i
    have hi := congrFun hab i
    by_cases h0 : i = 0
    · subst h0; simp [refl0Walk] at hi; exact hi
    · simp [refl0Walk, h0] at hi; exact hi
  · intro j
    have hdiff : ∀ i : Fin d, |refl0Walk w j.succ i - refl0Walk w j.castSucc i| =
        |w j.succ i - w j.castSucc i| := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [refl0Walk, ↓reduceIte]
        rw [show -w j.succ 0 - -w j.castSucc 0 = -(w j.succ 0 - w j.castSucc 0) by ring, abs_neg]
      · simp [refl0Walk, hi]
    simp_rw [hdiff]
    exact hstep j

lemma walkConcat_mem_bridge {m n : ℕ} {u : Fin (m + 1) → Fin d → ℤ}
    {v : Fin (n + 1) → Fin d → ℤ} (hu : u ∈ bridge d m) (hv : v ∈ bridge d n) :
    walkConcat u v ∈ bridge d (m + n) := by
  rcases hu with ⟨⟨hu0, huinj, hustep⟩, hub⟩
  rcases hv with ⟨⟨hv0, hvinj, hvstep⟩, hvb⟩
  have hum_nonneg : 0 ≤ u (Fin.last m) 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [this, hu0]; rfl
    · exact le_of_lt (hub (Fin.last m) hm).1
  have hlast : walkConcat u v (Fin.last (m + n)) = u (Fin.last m) + v (Fin.last n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i
      have hmle : (Fin.last (m + 0)).1 ≤ m := by simp
      simp only [walkConcat, dif_pos hmle, Pi.add_apply]
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, hv0]
      simp [Fin.last]
    · have hnot : ¬ ((Fin.last (m + n)).1 ≤ m) := by simp; omega
      simp only [walkConcat, dif_neg hnot]
      congr 1
      exact congrArg v (Fin.ext (by simp))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [walkConcat, hu0]
  · intro a b hab
    by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
    · simp only [walkConcat, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (huinj hab))
    · exfalso
      have h0 := congrFun hab 0
      simp only [walkConcat, dif_pos ha, dif_neg hb, Pi.add_apply] at h0
      have hua : u ⟨a.1, Nat.lt_succ_of_le ha⟩ 0 ≤ u (Fin.last m) 0 := by
        rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
        · have : (⟨a.1, Nat.lt_succ_of_le ha⟩ : Fin (m + 1)) = 0 := Fin.ext ha0
          rw [this, hu0]; exact hum_nonneg
        · exact (hub ⟨a.1, Nat.lt_succ_of_le ha⟩ hapos).2
      have hvb' : 0 < v ⟨b.1 - m, by omega⟩ 0 := (hvb ⟨b.1 - m, by omega⟩ (by dsimp; omega)).1
      omega
    · exfalso
      have h0 := congrFun hab 0
      simp only [walkConcat, dif_neg ha, dif_pos hb, Pi.add_apply] at h0
      have hub' : u ⟨b.1, Nat.lt_succ_of_le hb⟩ 0 ≤ u (Fin.last m) 0 := by
        rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
        · have : (⟨b.1, Nat.lt_succ_of_le hb⟩ : Fin (m + 1)) = 0 := Fin.ext hb0
          rw [this, hu0]; exact hum_nonneg
        · exact (hub ⟨b.1, Nat.lt_succ_of_le hb⟩ hbpos).2
      have hva' : 0 < v ⟨a.1 - m, by omega⟩ 0 := (hvb ⟨a.1 - m, by omega⟩ (by dsimp; omega)).1
      omega
    · simp only [walkConcat, dif_neg ha, dif_neg hb] at hab
      have hvEq : v ⟨a.1 - m, by omega⟩ = v ⟨b.1 - m, by omega⟩ := by
        ext i
        have hi := congrFun hab i
        simp only [Pi.add_apply] at hi
        omega
      have := Fin.mk.inj (hvinj hvEq)
      exact Fin.ext (by omega)
  · intro j
    by_cases hj : j.1 + 1 ≤ m
    · have hjc : j.castSucc.1 ≤ m := by simp; omega
      have hjs : j.succ.1 ≤ m := by simp; omega
      have hdiff : ∀ i, walkConcat u v j.succ i - walkConcat u v j.castSucc i =
          u (⟨j.1, by omega⟩ : Fin m).succ i - u (⟨j.1, by omega⟩ : Fin m).castSucc i := by
        intro i
        simp only [walkConcat, dif_pos hjs, dif_pos hjc]
        rfl
      simp_rw [hdiff]
      exact hustep ⟨j.1, by omega⟩
    · by_cases hjm : j.1 = m
      · have hjc : j.castSucc.1 ≤ m := by simp; omega
        have hjs : ¬ (j.succ.1 ≤ m) := by simp; omega
        have hdiff : ∀ i, walkConcat u v j.succ i - walkConcat u v j.castSucc i =
            v (⟨0, by omega⟩ : Fin n).succ i - v (⟨0, by omega⟩ : Fin n).castSucc i := by
          intro i
          simp only [walkConcat, dif_neg hjs, dif_pos hjc, Pi.add_apply]
          have h1 : (⟨j.castSucc.1, Nat.lt_succ_of_le hjc⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [hjm])
          have h2 : (⟨j.succ.1 - m, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ :=
            Fin.ext (by simp [hjm])
          have h3 : (⟨0, by omega⟩ : Fin n).castSucc = 0 := Fin.ext rfl
          rw [h1, h2, h3, hv0]
          simp
        simp_rw [hdiff]
        exact hvstep ⟨0, by omega⟩
      · have hjgt : m < j.1 := by omega
        have hjc : ¬ (j.castSucc.1 ≤ m) := by simp; omega
        have hjs : ¬ (j.succ.1 ≤ m) := by simp; omega
        have hdiff : ∀ i, walkConcat u v j.succ i - walkConcat u v j.castSucc i =
            v (⟨j.1 - m, by omega⟩ : Fin n).succ i -
            v (⟨j.1 - m, by omega⟩ : Fin n).castSucc i := by
          intro i
          simp only [walkConcat, dif_neg hjs, dif_neg hjc, Pi.add_apply]
          have h1 : (⟨j.succ.1 - m, by omega⟩ : Fin (n + 1)) =
              (⟨j.1 - m, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
          have h2 : (⟨j.castSucc.1 - m, by omega⟩ : Fin (n + 1)) =
              (⟨j.1 - m, by omega⟩ : Fin n).castSucc := Fin.ext (by simp)
          rw [h1, h2]
          ring
        simp_rw [hdiff]
        exact hvstep ⟨j.1 - m, by omega⟩
  · intro k hk
    rw [hlast, Pi.add_apply]
    have hvn_nonneg : 0 ≤ v (Fin.last n) 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [this, hv0]; rfl
      · exact le_of_lt (hvb (Fin.last n) hn).1
    by_cases hkm : k.1 ≤ m
    · simp only [walkConcat, dif_pos hkm]
      have ⟨h1, h2⟩ := hub ⟨k.1, Nat.lt_succ_of_le hkm⟩ hk
      exact ⟨h1, by omega⟩
    · simp only [walkConcat, dif_neg hkm, Pi.add_apply]
      have ⟨h1, h2⟩ := hvb ⟨k.1 - m, by omega⟩ (by dsimp; omega)
      exact ⟨by omega, by omega⟩

lemma walkConcat_mem_bridgeSpan {m n A B : ℕ} {u : Fin (m + 1) → Fin d → ℤ}
    {v : Fin (n + 1) → Fin d → ℤ} (hu : u ∈ bridgeSpan d m A) (hv : v ∈ bridgeSpan d n B) :
    walkConcat u v ∈ bridgeSpan d (m + n) (A + B) := by
  refine ⟨walkConcat_mem_bridge hu.1 hv.1, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmle : (Fin.last (m + 0)).1 ≤ m := by simp
    simp only [walkConcat, dif_pos hmle]
    have hB : B = 0 := by
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      have hv0 := hv.2
      rw [h0, hv.1.1.1] at hv0
      exact Int.ofNat.inj hv0.symm
    subst hB
    simpa [Fin.last] using hu.2
  · have hnot : ¬ ((Fin.last (m + n)).1 ≤ m) := by simp; omega
    simp only [walkConcat, dif_neg hnot, Pi.add_apply]
    have hidx : (⟨(Fin.last (m + n)).1 - m, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp)
    rw [hidx, hu.2, hv.2]
    push_cast; ring

lemma walkConcat_le_span_iff {m n A : ℕ} {u : Fin (m + 1) → Fin d → ℤ}
    {v : Fin (n + 1) → Fin d → ℤ} (hu : u ∈ bridgeSpan d m A) (hv : v ∈ bridge d n)
    (k : Fin (m + n + 1)) :
    walkConcat u v k 0 ≤ (A : ℤ) ↔ k.1 ≤ m := by
  constructor
  · intro hle
    by_contra hnot
    simp only [walkConcat, dif_neg hnot, Pi.add_apply] at hle
    have hvpos : 0 < v ⟨k.1 - m, by omega⟩ 0 := (hv.2 ⟨k.1 - m, by omega⟩ (by dsimp; omega)).1
    rw [hu.2] at hle
    omega
  · intro hkm
    simp only [walkConcat, dif_pos hkm]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have : (⟨k.1, Nat.lt_succ_of_le hkm⟩ : Fin (m + 1)) = 0 := Fin.ext hk0
      rw [this, hu.1.1.1]
      simp
    · have := (hu.1.2 ⟨k.1, Nat.lt_succ_of_le hkm⟩ hkpos).2
      rwa [hu.2] at this

lemma bCount_supermult (d m n : ℕ) [NeZero d] :
    bCount d m * bCount d n ≤ bCount d (m + n) := by
  unfold bCount
  let f : (Fin (m + 1) → Fin d → ℤ) × (Fin (n + 1) → Fin d → ℤ) → (Fin (m + n + 1) → Fin d → ℤ) :=
    fun p => walkConcat p.1 p.2
  have hmaps : Set.MapsTo f (bridge d m ×ˢ bridge d n) (bridge d (m + n)) :=
    fun p hp => walkConcat_mem_bridge hp.1 hp.2
  have hinj : Set.InjOn f (bridge d m ×ˢ bridge d n) := by
    rintro ⟨u₁, v₁⟩ ⟨_, hv₁⟩ ⟨u₂, v₂⟩ ⟨_, hv₂⟩ hEq
    have hH := congrArg walkHead hEq
    rw [walkHead_walkConcat, walkHead_walkConcat] at hH
    have hT := congrArg walkTail hEq
    rw [walkTail_walkConcat u₁ hv₁.1.1, walkTail_walkConcat u₂ hv₂.1.1] at hT
    exact Prod.ext hH hT
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (finite_bridge d (m + n))
  rw [Set.ncard_prod] at hle
  exact hle

lemma pow_le_bCount_mul (d m q : ℕ) [NeZero d] :
    (bCount d m) ^ q ≤ bCount d (q * m) := by
  induction q with
  | zero => simp [bCount_zero]
  | succ q ih =>
    rw [Nat.succ_mul, pow_succ', Nat.add_comm (q * m) m]
    exact le_trans (Nat.mul_le_mul_left _ ih) (bCount_supermult d m (q * m))

lemma bCount_le_mu_pow (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ))
    (m : ℕ) : (bCount d m : ℝ) ≤ μ ^ m := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bCount_zero]
  · have hsubseq : Tendsto (fun q : ℕ => (q + 1) * m) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => ?_⟩
      calc B ≤ q + 1 := by omega
        _ = (q + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (q + 1) * m := Nat.mul_le_mul_left _ hm
    have hlim := hμ.comp hsubseq
    have hle : (bCount d m : ℝ) ^ ((1 : ℝ) / m) ≤ μ := by
      refine ge_of_tendsto hlim ?_
      filter_upwards with q
      simp only [Function.comp_apply]
      have hcnt : ((bCount d m : ℝ) ^ (q + 1)) ≤ (count d ((q + 1) * m) : ℝ) := by
        exact_mod_cast le_trans (pow_le_bCount_mul d m (q + 1)) (bCount_le_count d ((q + 1) * m))
      have h1 := Real.rpow_le_rpow (by positivity) hcnt
        (show (0 : ℝ) ≤ (1 : ℝ) / (((q + 1) * m : ℕ) : ℝ) by positivity)
      have hqm0 : ((q + 1 : ℝ)) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((bCount d m : ℝ) ^ (q + 1)) ^ ((1 : ℝ) / (((q + 1) * m : ℕ) : ℝ)) =
          (bCount d m : ℝ) ^ ((1 : ℝ) / m) := by
        rw [← Real.rpow_natCast (bCount d m : ℝ) (q + 1),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        field_simp [hqm0, hm0]
      rwa [h2] at h1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := Real.rpow_le_rpow (by positivity) hle (Nat.cast_nonneg m)
    rw [Real.rpow_natCast, Real.rpow_natCast] at hpow
    have hlhs : ((bCount d m : ℝ) ^ ((1 : ℝ) / m)) ^ m = (bCount d m : ℝ) := by
      rw [← Real.rpow_natCast ((bCount d m : ℝ) ^ ((1 : ℝ) / m)) m,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      field_simp [hm0]
      simp
    rwa [hlhs] at hpow

/-! ### One-Step Half-Space Decomposition at Last Maximum of Coordinate `0` -/

def max0Val {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℤ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun k : Fin (n + 1) => w k 0)

lemma le_max0Val {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (k : Fin (n + 1)) :
    w k 0 ≤ max0Val w :=
  Finset.le_sup' (fun j : Fin (n + 1) => w j 0) (Finset.mem_univ k)

def lastMax0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun k : Fin (n + 1) => if w k 0 = max0Val w then k.1 else 0)

lemma lastMax0Idx_le {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : lastMax0Idx w ≤ n := by
  unfold lastMax0Idx
  refine Finset.sup_le fun k _ => ?_
  split_ifs
  · exact Nat.le_of_lt_succ k.2
  · exact Nat.zero_le n

lemma w_lastMax0Idx_eq {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) :
    w ⟨lastMax0Idx w, Nat.lt_succ_of_le (lastMax0Idx_le w)⟩ 0 = max0Val w := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩
    (fun k : Fin (n + 1) => w k 0)
  let S := Finset.univ.filter (fun k : Fin (n + 1) => w k 0 = max0Val w)
  have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩
  obtain ⟨k₁, hk₁S, hk₁max⟩ := Finset.exists_mem_eq_sup' hSne (fun k : Fin (n + 1) => k.1)
  have hk₁eq : S.sup' hSne (fun k : Fin (n + 1) => k.1) = lastMax0Idx w := by
    apply le_antisymm
    · refine Finset.sup'_le hSne _ fun k hk => ?_
      have hkw : w k 0 = max0Val w := (Finset.mem_filter.mp hk).2
      calc k.1 = (if w k 0 = max0Val w then k.1 else 0) := by rw [if_pos hkw]
        _ ≤ lastMax0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
            if w j 0 = max0Val w then j.1 else 0) (Finset.mem_univ k)
    · unfold lastMax0Idx
      refine Finset.sup_le fun k _ => ?_
      split_ifs with hkw
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkw⟩
        exact Finset.le_sup' (f := fun j : Fin (n + 1) => j.1) hkS
      · exact Nat.zero_le _
  have hval : k₁.1 = lastMax0Idx w := hk₁max.symm.trans hk₁eq
  have hfin : (⟨lastMax0Idx w, Nat.lt_succ_of_le (lastMax0Idx_le w)⟩ : Fin (n + 1)) = k₁ :=
    Fin.ext hval.symm
  rw [hfin]
  exact (Finset.mem_filter.mp hk₁S).2

lemma lt_max0Val_of_gt_lastMax0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ)
    {k : Fin (n + 1)} (hk : lastMax0Idx w < k.1) :
    w k 0 < max0Val w := by
  have hle := le_max0Val w k
  refine lt_of_le_of_ne hle fun hEq => ?_
  have hsup : k.1 ≤ lastMax0Idx w := by
    calc k.1 = (if w k 0 = max0Val w then k.1 else 0) := by rw [if_pos hEq]
      _ ≤ lastMax0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
          if w j 0 = max0Val w then j.1 else 0) (Finset.mem_univ k)
  omega

/-- Half-space walks in predicate `P` with `max0Val ≤ M`. -/
def halfSpaceMaxLe (d : ℕ) [NeZero d] (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ))
    (M n : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ halfSpace d n ∧ w ∈ P ∧ ∀ k : Fin (n + 1), w k 0 ≤ (M : ℤ)}

lemma finite_halfSpaceMaxLe (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) (M n : ℕ) :
    (halfSpaceMaxLe d P M n).Finite :=
  (finite_halfSpace d n).subset fun _ hw => hw.1

lemma halfSpaceMaxLe_zero_zero (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) :
    halfSpaceMaxLe d P 0 0 = halfSpace d 0 ∩ P := by
  ext w
  simp only [halfSpaceMaxLe, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hh, hp⟩
    refine ⟨hh, hp, fun k => ?_⟩
    have hk : k = 0 := Fin.ext (by omega)
    rw [hk, hh.1.1]
    simp

lemma halfSpaceMaxLe_zero_succ (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) (n : ℕ) :
    halfSpaceMaxLe d P 0 (n + 1) = ∅ := by
  ext w
  simp only [halfSpaceMaxLe, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hh, _, hle⟩
  have hpos := hh.2 (Fin.last (n + 1)) (by simp)
  have h0 := hle (Fin.last (n + 1))
  omega

lemma halfSpaceMaxLe_self (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) (M n : ℕ) (hn : n ≤ M) :
    halfSpaceMaxLe d P M n = halfSpace d n ∩ P := by
  ext w
  simp only [halfSpaceMaxLe, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hh, hp⟩
    refine ⟨hh, hp, fun k => ?_⟩
    have hle := (abs_le.mp (saw_coord_abs_le hh.1 k 0)).2
    omega

lemma halfSpaceMaxLe_succ_le (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ))
    (hP_cast : ∀ {m₁ m₂} (h : m₁ = m₂) {w}, w ∈ @P m₁ → castWalk h w ∈ @P m₂)
    (hP_head : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ}, w ∈ P → walkHead w ∈ P)
    (hP_tail_refl : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ},
      1 ≤ m₁ → w ∈ P → refl0Walk (walkTail w) ∈ P)
    (M n : ℕ) :
    (halfSpaceMaxLe d P (M + 1) n).ncard ≤
      (halfSpaceMaxLe d P M n).ncard +
      ∑ m₁ ∈ Finset.Icc 1 n,
        (bridgeSpan d m₁ (M + 1) ∩ P).ncard * (halfSpaceMaxLe d P M (n - m₁)).ncard := by
  classical
  let S_lt := {w ∈ halfSpaceMaxLe d P (M + 1) n | max0Val w ≤ (M : ℤ)}
  let S_eq := {w ∈ halfSpaceMaxLe d P (M + 1) n | max0Val w = ((M + 1 : ℕ) : ℤ)}
  have hfin := finite_halfSpaceMaxLe (d := d) P (M + 1) n
  have hunion : halfSpaceMaxLe d P (M + 1) n ⊆ S_lt ∪ S_eq := by
    intro w hw
    have hmax : max0Val w ≤ ((M + 1 : ℕ) : ℤ) :=
      Finset.sup'_le _ _ fun k _ => hw.2.2 k
    by_cases h : max0Val w ≤ (M : ℤ)
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, by omega⟩
  have hlt_sub : S_lt ⊆ halfSpaceMaxLe d P M n := by
    rintro w ⟨⟨hh, hp, _⟩, hmax⟩
    exact ⟨hh, hp, fun k => le_trans (le_max0Val w k) hmax⟩
  have hcard1 : (halfSpaceMaxLe d P (M + 1) n).ncard ≤
      (halfSpaceMaxLe d P M n).ncard + S_eq.ncard := by
    calc (halfSpaceMaxLe d P (M + 1) n).ncard
        ≤ (S_lt ∪ S_eq).ncard := Set.ncard_le_ncard hunion
            (hfin.subset (by intro x hx; rcases hx with h | h; exact h.1; exact h.1))
      _ ≤ S_lt.ncard + S_eq.ncard := Set.ncard_union_le S_lt S_eq
      _ ≤ (halfSpaceMaxLe d P M n).ncard + S_eq.ncard :=
          Nat.add_le_add_right (Set.ncard_le_ncard hlt_sub (finite_halfSpaceMaxLe P M n)) _
  refine le_trans hcard1 (Nat.add_le_add_left ?_ _)
  let S_fiber (m₁ : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
    {w ∈ S_eq | lastMax0Idx w = m₁}
  have hS_eq_sub : S_eq ⊆ ⋃ m₁ ∈ (Finset.Icc 1 n : Set ℕ), S_fiber m₁ := by
    intro w ⟨hw, hmax⟩
    have hm_le : lastMax0Idx w ≤ n := lastMax0Idx_le w
    have hm_pos : 1 ≤ lastMax0Idx w := by
      by_contra h0
      have hm0 : lastMax0Idx w = 0 := by omega
      have hw0 := w_lastMax0Idx_eq w
      have hidx0 : (⟨lastMax0Idx w, Nat.lt_succ_of_le hm_le⟩ : Fin (n + 1)) = 0 := Fin.ext hm0
      rw [hidx0, hw.1.1.1] at hw0
      simp only [Pi.zero_apply] at hw0
      omega
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩)) ⟨⟨hw, hmax⟩, rfl⟩
  have hcard_union : S_eq.ncard ≤ ∑ m₁ ∈ Finset.Icc 1 n, (S_fiber m₁).ncard := by
    calc S_eq.ncard
        ≤ (⋃ m₁ ∈ (Finset.Icc 1 n : Set ℕ), S_fiber m₁).ncard :=
          Set.ncard_le_ncard hS_eq_sub
            ((Finset.Icc 1 n).finite_toSet.biUnion fun _ _ => hfin.subset fun _ h => h.1.1)
      _ ≤ ∑ m₁ ∈ Finset.Icc 1 n, (S_fiber m₁).ncard := ncard_biUnion_finset_le _ _
  refine le_trans hcard_union (Finset.sum_le_sum fun m₁ hm₁ => ?_)
  have hm₁_bounds := Finset.mem_Icc.mp hm₁
  have hsplit : m₁ + (n - m₁) = n := by omega
  let φ : (Fin (n + 1) → Fin d → ℤ) →
      (Fin (m₁ + 1) → Fin d → ℤ) × (Fin (n - m₁ + 1) → Fin d → ℤ) :=
    fun w => (walkHead (castWalk hsplit.symm w), refl0Walk (walkTail (castWalk hsplit.symm w)))
  have hφ_maps : Set.MapsTo φ (S_fiber m₁)
      ((bridgeSpan d m₁ (M + 1) ∩ P) ×ˢ halfSpaceMaxLe d P M (n - m₁)) := by
    rintro w ⟨⟨⟨hh, hp, _⟩, hmax⟩, hmEq⟩
    have hw'_saw : castWalk hsplit.symm w ∈ saw d (m₁ + (n - m₁)) :=
      castWalk_mem_saw hsplit.symm hh.1
    have hw'_P : castWalk hsplit.symm w ∈ P := hP_cast hsplit.symm hp
    have hwm₁ : w ⟨m₁, by omega⟩ 0 = ((M + 1 : ℕ) : ℤ) := by
      have h1 := w_lastMax0Idx_eq w
      have hidx : (⟨lastMax0Idx w, Nat.lt_succ_of_le (lastMax0Idx_le w)⟩ : Fin (n + 1)) =
          ⟨m₁, by omega⟩ := Fin.ext hmEq
      rw [hidx, hmax] at h1
      exact h1
    constructor
    · refine ⟨⟨⟨walkHead_mem_saw hw'_saw, ?_⟩, ?_⟩, hP_head hw'_P⟩
      · intro k hk
        have hpos : 0 < w ⟨k.1, by omega⟩ 0 := hh.2 ⟨k.1, by omega⟩ hk
        have hle : w ⟨k.1, by omega⟩ 0 ≤ max0Val w := le_max0Val w ⟨k.1, by omega⟩
        rw [hmax] at hle
        dsimp [φ, walkHead, castWalk, Fin.last]
        rw [hwm₁]
        exact ⟨hpos, hle⟩
      · dsimp [φ, walkHead, castWalk, Fin.last]
        exact hwm₁
    · refine ⟨⟨refl0Walk_mem_saw (walkTail_mem_saw hw'_saw), ?_⟩, hP_tail_refl hm₁_bounds.1 hw'_P, ?_⟩
      · intro k hk
        have hgt : lastMax0Idx w < m₁ + k.1 := by omega
        have hlt := lt_max0Val_of_gt_lastMax0Idx w (k := ⟨m₁ + k.1, by omega⟩) hgt
        rw [hmax] at hlt
        dsimp [φ, refl0Walk, walkTail, castWalk]
        rw [hwm₁]
        omega
      · intro k
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · have hkeq : k = 0 := Fin.ext hk0
          rw [hkeq]
          dsimp [φ, refl0Walk, walkTail, castWalk]
          omega
        · have hpos : 0 < w ⟨m₁ + k.1, by omega⟩ 0 := hh.2 ⟨m₁ + k.1, by omega⟩ (by dsimp; omega)
          dsimp [φ, refl0Walk, walkTail, castWalk]
          rw [hwm₁]
          omega
  have hφ_inj : Set.InjOn φ (S_fiber m₁) := by
    intro w₁ _ w₂ _ hEq
    have hH : walkHead (castWalk hsplit.symm w₁) = walkHead (castWalk hsplit.symm w₂) :=
      congrArg Prod.fst hEq
    have hT : walkTail (castWalk hsplit.symm w₁) = walkTail (castWalk hsplit.symm w₂) := by
      ext k i
      have hi := congrFun (congrFun (congrArg Prod.snd hEq) k) i
      by_cases h0 : i = 0
      · subst h0; simp [φ, refl0Walk] at hi; exact hi
      · simp [φ, refl0Walk, h0] at hi; exact hi
    ext k i
    by_cases hk : k.1 ≤ m₁
    · have := congrFun (congrFun hH ⟨k.1, Nat.lt_succ_of_le hk⟩) i
      simpa [walkHead, castWalk] using this
    · have h1 := congrFun (congrFun hT ⟨k.1 - m₁, by omega⟩) i
      have h2 := congrFun (congrFun hH ⟨m₁, Nat.lt_succ_self m₁⟩) i
      simp only [walkTail, walkHead, castWalk, Pi.sub_apply] at h1 h2
      have hidx : (⟨m₁ + (k.1 - m₁), by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      omega
  have hprod_fin := ((finite_bridgeSpan d m₁ (M + 1)).subset (Set.inter_subset_left (t := @P m₁))).prod
    (finite_halfSpaceMaxLe P M (n - m₁))
  have hle := Set.ncard_le_ncard_of_injOn φ hφ_maps hφ_inj hprod_fin
  rw [Set.ncard_prod] at hle
  exact hle

/-! ### Hammersley–Welsh Unfolding Inequality & Partition Bound -/

lemma castWalk_mem_bridgeSpan {n₁ n₂ A : ℕ} (h : n₁ = n₂) {w : Fin (n₁ + 1) → Fin d → ℤ}
    (hw : w ∈ bridgeSpan d n₁ A) : castWalk h w ∈ bridgeSpan d n₂ A := by
  subst h; exact hw

lemma sum_bCountSpan_mul_le (n A B : ℕ) :
    ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ A * bCountSpan d (n - m₁) B ≤
      bCountSpan d n (A + B) := by
  classical
  let Img (m₁ : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
    if hm₁ : m₁ ∈ Finset.Icc 1 n then
      (fun p : (Fin (m₁ + 1) → Fin d → ℤ) × (Fin (n - m₁ + 1) → Fin d → ℤ) =>
        castWalk (by have := Finset.mem_Icc.mp hm₁; omega) (walkConcat p.1 p.2)) ''
        (bridgeSpan d m₁ A ×ˢ bridgeSpan d (n - m₁) B)
    else ∅
  have hImg_sub : ∀ m₁ ∈ Finset.Icc 1 n, Img m₁ ⊆ bridgeSpan d n (A + B) := by
    intro m₁ hm₁
    simp only [Img, dif_pos hm₁]
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact castWalk_mem_bridgeSpan _ (walkConcat_mem_bridgeSpan hu hv)
  have hImg_fin : ∀ m₁ ∈ Finset.Icc 1 n, (Img m₁).Finite :=
    fun m₁ hm₁ => (finite_bridgeSpan d n (A + B)).subset (hImg_sub m₁ hm₁)
  have hImg_card : ∀ m₁ ∈ Finset.Icc 1 n,
      (Img m₁).ncard = bCountSpan d m₁ A * bCountSpan d (n - m₁) B := by
    intro m₁ hm₁
    simp only [Img, dif_pos hm₁]
    let g : (Fin (m₁ + 1) → Fin d → ℤ) × (Fin (n - m₁ + 1) → Fin d → ℤ) →
        (Fin (n + 1) → Fin d → ℤ) :=
      fun p => castWalk (by have := Finset.mem_Icc.mp hm₁; omega) (walkConcat p.1 p.2)
    have hginj : Set.InjOn g (bridgeSpan d m₁ A ×ˢ bridgeSpan d (n - m₁) B) := by
      rintro ⟨u₁, v₁⟩ ⟨_, hv₁⟩ ⟨u₂, v₂⟩ ⟨_, hv₂⟩ hEq
      have hcatEq : walkConcat u₁ v₁ = walkConcat u₂ v₂ := by
        ext k i
        have := congrFun (congrFun hEq ⟨k.1, by have := Finset.mem_Icc.mp hm₁; omega⟩) i
        simpa [g, castWalk] using this
      have hH := congrArg walkHead hcatEq
      rw [walkHead_walkConcat, walkHead_walkConcat] at hH
      have hT := congrArg walkTail hcatEq
      rw [walkTail_walkConcat u₁ hv₁.1.1.1, walkTail_walkConcat u₂ hv₂.1.1.1] at hT
      exact Prod.ext hH hT
    rw [hginj.ncard_image, Set.ncard_prod]
    rfl
  have hImg_disj : ∀ m₁ ∈ Finset.Icc 1 n, ∀ m₂ ∈ Finset.Icc 1 n, m₁ ≠ m₂ →
      Disjoint (Img m₁) (Img m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Set.disjoint_left]
    simp only [Img, dif_pos hm₁, dif_pos hm₂]
    rintro w ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, hEq⟩
    have b₁ := Finset.mem_Icc.mp hm₁
    have b₂ := Finset.mem_Icc.mp hm₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval : walkConcat u₂ v₂ ⟨m₂, by omega⟩ 0 = walkConcat u₁ v₁ ⟨m₂, by omega⟩ 0 := by
        have := congrFun (congrFun hEq ⟨m₂, Nat.lt_succ_of_le b₂.2⟩) 0
        simpa [castWalk] using this
      have hrhs : walkConcat u₂ v₂ ⟨m₂, by omega⟩ 0 ≤ (A : ℤ) :=
        (walkConcat_le_span_iff hu₂ hv₂.1 ⟨m₂, by omega⟩).mpr le_rfl
      have hlhs : ¬ (walkConcat u₁ v₁ ⟨m₂, by omega⟩ 0 ≤ (A : ℤ)) := by
        rw [walkConcat_le_span_iff hu₁ hv₁.1 ⟨m₂, by omega⟩]; dsimp; omega
      rw [hval] at hrhs
      exact hlhs hrhs
    · have hval : walkConcat u₂ v₂ ⟨m₁, by omega⟩ 0 = walkConcat u₁ v₁ ⟨m₁, by omega⟩ 0 := by
        have := congrFun (congrFun hEq ⟨m₁, Nat.lt_succ_of_le b₁.2⟩) 0
        simpa [castWalk] using this
      have hlhs : walkConcat u₁ v₁ ⟨m₁, by omega⟩ 0 ≤ (A : ℤ) :=
        (walkConcat_le_span_iff hu₁ hv₁.1 ⟨m₁, by omega⟩).mpr le_rfl
      have hrhs : ¬ (walkConcat u₂ v₂ ⟨m₁, by omega⟩ 0 ≤ (A : ℤ)) := by
        rw [walkConcat_le_span_iff hu₂ hv₂.1 ⟨m₁, by omega⟩]; dsimp; omega
      rw [← hval] at hlhs
      exact hrhs hlhs
  rw [← Finset.sum_congr rfl hImg_card,
    ← ncard_biUnion_finset_eq (Finset.Icc 1 n) Img hImg_fin hImg_disj]
  refine Set.ncard_le_ncard ?_ (finite_bridgeSpan d n (A + B))
  intro w hw
  rcases Set.mem_iUnion₂.mp hw with ⟨m₁, hm₁, hwm₁⟩
  exact hImg_sub m₁ hm₁ hwm₁

lemma sum_powerset_Icc_succ {M : ℕ} (f : Finset ℕ → ℕ) :
    ∑ S ∈ (Finset.Icc 1 (M + 1)).powerset, f S =
      (∑ S ∈ (Finset.Icc 1 M).powerset, f S) +
      (∑ S ∈ (Finset.Icc 1 M).powerset, f (insert (M + 1) S)) := by
  classical
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
  rw [hIcc, Finset.powerset_insert]
  rw [Finset.sum_union]
  · congr 1
    refine Finset.sum_image ?_
    intro S₁ hS₁ S₂ hS₂ hEq
    have h1 : M + 1 ∉ S₁ := fun h => hnot (Finset.mem_powerset.mp hS₁ h)
    have h2 : M + 1 ∉ S₂ := fun h => hnot (Finset.mem_powerset.mp hS₂ h)
    have := congrArg (fun T => T.erase (M + 1)) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rcases Finset.mem_image.mp hT₂ with ⟨S, _, rfl⟩
    exact hnot (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self _ _))

lemma halfSpaceMaxLe_univ_le_powerset (M : ℕ) :
    ∀ n : ℕ, (halfSpaceMaxLe d (fun {_} => Set.univ) M n).ncard ≤
      ∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d n (∑ a ∈ S, a) := by
  induction M with
  | zero =>
    intro n
    have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc0, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty]
    cases n with
    | zero =>
      rw [halfSpaceMaxLe_zero_zero, Set.inter_univ, bCountSpan_zero_zero]
      have : halfSpace d 0 = saw d 0 := by
        ext w; simp only [halfSpace, Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _ k hk; omega
      rw [this]
      exact le_of_eq (count_zero d)
    | succ n =>
      rw [halfSpaceMaxLe_zero_succ, Set.ncard_empty]
      exact Nat.zero_le _
  | succ M ih =>
    intro n
    have hstep := halfSpaceMaxLe_succ_le (d := d) (fun {_} => Set.univ)
      (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) M n
    have hsimp : ∀ m₁, (bridgeSpan d m₁ (M + 1) ∩ Set.univ).ncard = bCountSpan d m₁ (M + 1) := by
      intro m₁; rw [Set.inter_univ]; rfl
    simp_rw [hsimp] at hstep
    rw [sum_powerset_Icc_succ]
    refine le_trans hstep (Nat.add_le_add (ih n) ?_)
    calc ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ (M + 1) *
            (halfSpaceMaxLe d (fun {_} => Set.univ) M (n - m₁)).ncard
        ≤ ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ (M + 1) *
            (∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d (n - m₁) (∑ a ∈ S, a)) :=
          Finset.sum_le_sum fun m₁ _ => Nat.mul_le_mul_left _ (ih (n - m₁))
      _ = ∑ S ∈ (Finset.Icc 1 M).powerset,
            ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ (M + 1) * bCountSpan d (n - m₁) (∑ a ∈ S, a) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d n ((M + 1) + ∑ a ∈ S, a) :=
          Finset.sum_le_sum fun S _ => sum_bCountSpan_mul_le n (M + 1) (∑ a ∈ S, a)
      _ = ∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d n (∑ a ∈ insert (M + 1) S, a) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hnot : M + 1 ∉ S := by
            intro hmem
            have := Finset.mem_Icc.mp (Finset.mem_powerset.mp hS hmem)
            omega
          rw [Finset.sum_insert hnot]

lemma hCount_le_partitions_mul_bCount (d n : ℕ) [NeZero d] :
    hCount d n ≤
      ({S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}).card * bCount d n := by
  have h1 := halfSpaceMaxLe_univ_le_powerset (d := d) n n
  rw [halfSpaceMaxLe_self _ n n le_rfl, Set.inter_univ] at h1
  change hCount d n ≤ _ at h1
  let P_le := {S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}
  have h2 : ∑ S ∈ (Finset.Icc 1 n).powerset, bCountSpan d n (∑ a ∈ S, a) =
      ∑ S ∈ P_le, bCountSpan d n (∑ a ∈ S, a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n).powerset (fun S => ∑ a ∈ S, a ≤ n)]
    have hzero : ∑ S ∈ {S ∈ (Finset.Icc 1 n).powerset | ¬ ∑ a ∈ S, a ≤ n},
        bCountSpan d n (∑ a ∈ S, a) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hgt : n < ∑ a ∈ S, a := Nat.lt_of_not_ge (Finset.mem_filter.mp hS).2
      exact bCountSpan_eq_zero_of_gt hgt
    rw [hzero, add_zero]
  rw [h2] at h1
  have hfib : ∑ S ∈ P_le, bCountSpan d n (∑ a ∈ S, a) =
      ∑ A ∈ Finset.range (n + 1), ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A := by
    symm
    have hmaps : ∀ S ∈ P_le, (∑ a ∈ S, a) ∈ Finset.range (n + 1) := by
      intro S hS
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2
    calc ∑ A ∈ Finset.range (n + 1), ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A
        = ∑ A ∈ Finset.range (n + 1), ∑ S ∈ P_le with ∑ a ∈ S, a = A, bCountSpan d n (∑ a ∈ S, a) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          symm
          calc ∑ S ∈ P_le with ∑ a ∈ S, a = A, bCountSpan d n (∑ a ∈ S, a)
              = ∑ _S ∈ P_le with ∑ a ∈ _S, a = A, bCountSpan d n A :=
                Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
            _ = ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A := by
                rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ S ∈ P_le, bCountSpan d n (∑ a ∈ S, a) := Finset.sum_fiberwise_of_maps_to hmaps _
  rw [hfib] at h1
  refine le_trans h1 ?_
  calc ∑ A ∈ Finset.range (n + 1), ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A
      ≤ ∑ A ∈ Finset.range (n + 1), P_le.card * bCountSpan d n A :=
        Finset.sum_le_sum fun A _ => Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = P_le.card * ∑ A ∈ Finset.range (n + 1), bCountSpan d n A := (Finset.mul_sum _ _ _).symm
    _ = P_le.card * bCount d n := by rw [sum_bCountSpan]

lemma card_partitions_le_exp_sqrt (n : ℕ) :
    (({S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}).card : ℝ) ≤
      Real.exp (2 * Real.sqrt n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    have hle1 : ({S ∈ (Finset.Icc 1 0).powerset | ∑ a ∈ S, a ≤ 0}).card ≤ 1 := by
      rw [hIcc0]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have h1 : (({S ∈ (Finset.Icc 1 0).powerset | ∑ a ∈ S, a ≤ 0}).card : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    simpa using h1
  · let t : ℝ := 1 / Real.sqrt n
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have ht_pos : 0 < t := by positivity
    let P_le := {S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}
    have hstep1 : (P_le.card : ℝ) * Real.exp (-t * n) ≤
        ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ a ∈ S, Real.exp (-t * a) := by
      calc (P_le.card : ℝ) * Real.exp (-t * n)
          = ∑ _S ∈ P_le, Real.exp (-t * n) := by simp
        _ ≤ ∑ S ∈ P_le, ∏ a ∈ S, Real.exp (-t * a) := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [← Real.exp_sum]
            have hnat : (∑ a ∈ S, a) ≤ n := (Finset.mem_filter.mp hS).2
            have hle : (∑ a ∈ S, (a : ℝ)) ≤ (n : ℝ) := by
              rw [← Nat.cast_sum]
              exact Nat.cast_le.mpr hnat
            have : -t * (n : ℝ) ≤ ∑ a ∈ S, (-t * (a : ℝ)) := by
              rw [← Finset.mul_sum]
              nlinarith
            exact Real.exp_le_exp.mpr this
        _ ≤ ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ a ∈ S, Real.exp (-t * a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    have hprod_id : ∀ F : Finset ℕ,
        ∏ a ∈ F, (1 + Real.exp (-t * a)) = ∑ S ∈ F.powerset, ∏ a ∈ S, Real.exp (-t * a) := by
      intro F
      simpa using Finset.prod_one_add (s := F) (f := fun a : ℕ => Real.exp (-t * a))
    rw [← hprod_id] at hstep1
    have hstep2 : ∏ a ∈ Finset.Icc 1 n, (1 + Real.exp (-t * a)) ≤
        Real.exp (∑ a ∈ Finset.Icc 1 n, Real.exp (-t * a)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun _ _ => by positivity)
        fun a _ => by linarith [Real.add_one_le_exp (Real.exp (-t * a))]
    have hgeom : ∑ a ∈ Finset.Icc 1 n, Real.exp (-t * a) ≤ 1 / t := by
      let r : ℝ := Real.exp (-t)
      have hr0 : 0 ≤ r := Real.exp_nonneg _
      have hconv : ∑ a ∈ Finset.Icc 1 n, Real.exp (-t * a) =
          r * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]
        have hbij : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨hx1, hxn⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hconv]
      have hgs : (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
        simpa [mul_comm] using mul_neg_geom_sum r n
      have hgs_le : (1 - r) * ∑ j ∈ Finset.range n, r ^ j ≤ 1 := by
        rw [hgs]; linarith [pow_nonneg hr0 n]
      have h1mr : 1 - r = r * (Real.exp t - 1) := by
        dsimp [r]
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_left hgs_le hr0
      rw [h1mr] at hmul
      have hr_pos : 0 < r := Real.exp_pos _
      have hcancel : (Real.exp t - 1) * (r * ∑ j ∈ Finset.range n, r ^ j) ≤ 1 := by
        have : r * ((Real.exp t - 1) * (r * ∑ j ∈ Finset.range n, r ^ j)) ≤ r * 1 := by
          linarith
        exact le_of_mul_le_mul_left this hr_pos
      have ht_le : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      have hsum_nn : 0 ≤ r * ∑ j ∈ Finset.range n, r ^ j :=
        mul_nonneg hr0 (Finset.sum_nonneg fun j _ => pow_nonneg hr0 j)
      have ht_mul : t * (r * ∑ j ∈ Finset.range n, r ^ j) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right ht_le hsum_nn) hcancel
      rwa [le_div_iff₀' ht_pos]
    have htot : (P_le.card : ℝ) * Real.exp (-t * n) ≤ Real.exp (1 / t) :=
      le_trans hstep1 (le_trans hstep2 (Real.exp_le_exp.mpr hgeom))
    have hfin_le : (P_le.card : ℝ) ≤ Real.exp (1 / t + t * n) := by
      have := mul_le_mul_of_nonneg_right htot (Real.exp_nonneg (t * n))
      have h0 : -t * (n : ℝ) + t * (n : ℝ) = 0 := by ring
      rw [mul_assoc, ← Real.exp_add, h0, Real.exp_zero, mul_one, ← Real.exp_add] at this
      exact this
    have hexp_eq : 1 / t + t * (n : ℝ) = 2 * Real.sqrt n := by
      dsimp [t]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      field_simp [ne_of_gt hsqrt_pos]
      linarith
    rwa [hexp_eq] at hfin_le

lemma hCount_le_exp_mul_bCount (d n : ℕ) [NeZero d] :
    (hCount d n : ℝ) ≤ Real.exp (2 * Real.sqrt n) * (bCount d n : ℝ) := by
  have h1 : (hCount d n : ℝ) ≤
      (({S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}).card : ℝ) * (bCount d n : ℝ) := by
    exact_mod_cast hCount_le_partitions_mul_bCount d n
  exact le_trans h1 (mul_le_mul_of_nonneg_right (card_partitions_le_exp_sqrt n) (Nat.cast_nonneg _))

/-! ### Polynomial / Generating-Function Bound for `P`-Restricted Half-Space Walks -/

lemma sum_halfSpace_P_le_exp (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ))
    (hP_cast : ∀ {m₁ m₂} (h : m₁ = m₂) {w}, w ∈ @P m₁ → castWalk h w ∈ @P m₂)
    (hP_head : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ}, w ∈ P → walkHead w ∈ P)
    (hP_tail_refl : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ},
      1 ≤ m₁ → w ∈ P → refl0Walk (walkTail w) ∈ P)
    {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((halfSpace d n ∩ P).ncard : ℝ) * x ^ n ≤
      Real.exp (∑ m ∈ Finset.Icc 1 N, ((bridge d m ∩ P).ncard : ℝ) * x ^ m) := by
  have hind : ∀ M : ℕ,
      ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P M n).ncard : ℝ) * x ^ n ≤
        ∏ A ∈ Finset.Icc 1 M,
          (1 + ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m) := by
    intro M
    induction M with
    | zero =>
      have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
      rw [hIcc0, Finset.prod_empty, Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range N,
          ((halfSpaceMaxLe d P 0 (k + 1)).ncard : ℝ) * x ^ (k + 1) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [halfSpaceMaxLe_zero_succ, Set.ncard_empty]
        simp
      rw [hrest, zero_add, pow_zero, mul_one, halfSpaceMaxLe_zero_zero]
      have hle1 : (halfSpace d 0 ∩ P).ncard ≤ 1 := by
        calc (halfSpace d 0 ∩ P).ncard ≤ (saw d 0).ncard :=
            Set.ncard_le_ncard (fun _ hw => hw.1.1) (finite_saw d 0)
          _ = 1 := count_zero d
      exact_mod_cast hle1
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.prod_insert hnot]
      have hstep : ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P (M + 1) n).ncard : ℝ) * x ^ n ≤
          (1 + ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m (M + 1) ∩ P).ncard : ℝ) * x ^ m) *
          (∑ r ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P M r).ncard : ℝ) * x ^ r) := by
        rw [one_add_mul]
        have hsum1 : ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P (M + 1) n).ncard : ℝ) * x ^ n ≤
            (∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P M n).ncard : ℝ) * x ^ n) +
            ∑ n ∈ Finset.range (N + 1),
              (∑ m₁ ∈ Finset.Icc 1 n,
                ((bridgeSpan d m₁ (M + 1) ∩ P).ncard : ℝ) *
                ((halfSpaceMaxLe d P M (n - m₁)).ncard : ℝ)) * x ^ n := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun n _ => ?_
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx n)
          exact_mod_cast halfSpaceMaxLe_succ_le P hP_cast hP_head hP_tail_refl M n
        refine le_trans hsum1 (add_le_add le_rfl ?_)
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hcauchy : ∑ n ∈ Finset.range (N + 1),
            (∑ m₁ ∈ Finset.Icc 1 n,
              ((bridgeSpan d m₁ (M + 1) ∩ P).ncard : ℝ) *
              ((halfSpaceMaxLe d P M (n - m₁)).ncard : ℝ)) * x ^ n =
            ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.range (N + 1)) with p.1 + p.2 ≤ N,
              (((bridgeSpan d p.1 (M + 1) ∩ P).ncard : ℝ) * x ^ p.1) *
              (((halfSpaceMaxLe d P M p.2).ncard : ℝ) * x ^ p.2) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
          · intro p hmem
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hmem
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
            omega
          · intro p₁ h₁ p₂ h₂ hEq
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
            have hm : p₁.2 = p₂.2 := congrArg Prod.fst hEq
            have hr : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd hEq
            exact Sigma.ext (by omega) (heq_of_eq hm)
          · rintro ⟨m₁, r⟩ hmem
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hmem
            refine ⟨⟨m₁ + r, m₁⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
            · simp
          · intro p hmem
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hmem
            have hnEq : p.1 = p.2 + (p.1 - p.2) := by omega
            calc ((bridgeSpan d p.2 (M + 1) ∩ P).ncard : ℝ) *
                  ((halfSpaceMaxLe d P M (p.1 - p.2)).ncard : ℝ) * x ^ p.1
                = ((bridgeSpan d p.2 (M + 1) ∩ P).ncard : ℝ) *
                  ((halfSpaceMaxLe d P M (p.1 - p.2)).ncard : ℝ) * (x ^ p.2 * x ^ (p.1 - p.2)) := by
                    rw [← pow_add, ← hnEq]
              _ = (((bridgeSpan d p.2 (M + 1) ∩ P).ncard : ℝ) * x ^ p.2) *
                  (((halfSpaceMaxLe d P M (p.1 - p.2)).ncard : ℝ) * x ^ (p.1 - p.2)) := by ring
        rw [hcauchy, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
      refine le_trans hstep (mul_le_mul_of_nonneg_left ih ?_)
      positivity
  have hN := hind N
  have hself : ∑ n ∈ Finset.range (N + 1), ((halfSpace d n ∩ P).ncard : ℝ) * x ^ n =
      ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P N n).ncard : ℝ) * x ^ n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [halfSpaceMaxLe_self P N n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  rw [hself]
  refine le_trans hN ?_
  have hexp1 : ∏ A ∈ Finset.Icc 1 N,
      (1 + ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m) ≤
      Real.exp (∑ A ∈ Finset.Icc 1 N,
        ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun A _ => ?_
    linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m)]
  refine le_trans hexp1 (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx m)
  classical
  have hm_bounds := Finset.mem_Icc.mp hm
  have hfinP := (finite_bridge d m).subset (Set.inter_subset_left (t := P))
  let f : (Fin (m + 1) → Fin d → ℤ) → ℕ := fun w => (w (Fin.last m) 0).toNat
  have hpart : ∀ A ∈ Finset.Icc 1 N,
      (bridgeSpan d m A ∩ P).ncard = ({w ∈ hfinP.toFinset | f w = A}).card := by
    intro A _
    rw [← ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      bridgeSpan, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hwb, hEq⟩, hwp⟩
      refine ⟨⟨hwb, hwp⟩, ?_⟩
      dsimp [f]; rw [hEq]; exact Int.toNat_natCast A
    · rintro ⟨⟨hwb, hwp⟩, hfEq⟩
      refine ⟨⟨hwb, ?_⟩, hwp⟩
      have hpos := (hwb.2 (Fin.last m) (by simp; omega)).1
      have := Int.toNat_of_nonneg (le_of_lt hpos)
      dsimp [f] at hfEq
      omega
  have hnat : ∑ A ∈ Finset.Icc 1 N, (bridgeSpan d m A ∩ P).ncard ≤ (bridge d m ∩ P).ncard := by
    rw [Finset.sum_congr rfl hpart, Finset.sum_card_fiberwise_eq_card_filter,
      Set.ncard_eq_toFinset_card _ hfinP]
    exact Finset.card_filter_le _ _
  exact_mod_cast hnat

/-! ### Splitting a General SAW at the Last Minimum of Coordinate `0` -/

def min0Val {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℤ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun k : Fin (n + 1) => w k 0)

lemma min0Val_le {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (k : Fin (n + 1)) :
    min0Val w ≤ w k 0 :=
  Finset.inf'_le (fun j : Fin (n + 1) => w j 0) (Finset.mem_univ k)

def lastMin0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun k : Fin (n + 1) => if w k 0 = min0Val w then k.1 else 0)

lemma lastMin0Idx_le {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : lastMin0Idx w ≤ n := by
  unfold lastMin0Idx
  refine Finset.sup_le fun k _ => ?_
  split_ifs
  · exact Nat.le_of_lt_succ k.2
  · exact Nat.zero_le n

lemma w_lastMin0Idx_eq {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) :
    w ⟨lastMin0Idx w, Nat.lt_succ_of_le (lastMin0Idx_le w)⟩ 0 = min0Val w := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ _⟩
    (fun k : Fin (n + 1) => w k 0)
  let S := Finset.univ.filter (fun k : Fin (n + 1) => w k 0 = min0Val w)
  have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩
  obtain ⟨k₁, hk₁S, hk₁max⟩ := Finset.exists_mem_eq_sup' hSne (fun k : Fin (n + 1) => k.1)
  have hk₁eq : S.sup' hSne (fun k : Fin (n + 1) => k.1) = lastMin0Idx w := by
    apply le_antisymm
    · refine Finset.sup'_le hSne _ fun k hk => ?_
      have hkw : w k 0 = min0Val w := (Finset.mem_filter.mp hk).2
      calc k.1 = (if w k 0 = min0Val w then k.1 else 0) := by rw [if_pos hkw]
        _ ≤ lastMin0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
            if w j 0 = min0Val w then j.1 else 0) (Finset.mem_univ k)
    · unfold lastMin0Idx
      refine Finset.sup_le fun k _ => ?_
      split_ifs with hkw
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkw⟩
        exact Finset.le_sup' (f := fun j : Fin (n + 1) => j.1) hkS
      · exact Nat.zero_le _
  have hval : k₁.1 = lastMin0Idx w := hk₁max.symm.trans hk₁eq
  have hfin : (⟨lastMin0Idx w, Nat.lt_succ_of_le (lastMin0Idx_le w)⟩ : Fin (n + 1)) = k₁ :=
    Fin.ext hval.symm
  rw [hfin]
  exact (Finset.mem_filter.mp hk₁S).2

lemma min0Val_lt_of_gt_lastMin0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ)
    {k : Fin (n + 1)} (hk : lastMin0Idx w < k.1) :
    min0Val w < w k 0 := by
  have hle := min0Val_le w k
  refine lt_of_le_of_ne hle fun hEq => ?_
  have hsup : k.1 ≤ lastMin0Idx w := by
    calc k.1 = (if w k 0 = min0Val w then k.1 else 0) := by rw [if_pos hEq.symm]
      _ ≤ lastMin0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
          if w j 0 = min0Val w then j.1 else 0) (Finset.mem_univ k)
  omega

def leftHalfWalk {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (m : ℕ) (hm : m ≤ n) :
    Fin (m + 1 + 1) → Fin d → ℤ :=
  fun k => if hk : k.1 = 0 then 0
    else (w ⟨m + 1 - k.1, by omega⟩ - w ⟨m, Nat.lt_succ_of_le hm⟩) + stdBasis d 0

lemma walkTail_one_leftHalfWalk {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (m : ℕ) (hm : m ≤ n) :
    walkTail (m := 1) (n := m) (castWalk (by omega) (leftHalfWalk w m hm)) =
      revWalk (walkHead (m := m) (n := n - m) (castWalk (by omega) w)) := by
  ext k i
  have hk1 : ¬ (1 + k.1 = 0) := by omega
  have h10 : ¬ (1 = 0) := by omega
  simp only [walkTail, castWalk, leftHalfWalk, dif_neg hk1, dif_neg h10, revWalk, walkHead,
    Pi.sub_apply, Pi.add_apply]
  have hidx1 : (⟨m + 1 - (1 + k.1), by omega⟩ : Fin (n + 1)) = ⟨m - k.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hidx2 : (⟨m + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ :=
    Fin.ext rfl
  rw [hidx1, hidx2]
  ring

lemma leftHalfWalk_mem_halfSpace {n : ℕ} {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    (m : ℕ) (hm : m ≤ n) (hmin : ∀ k : Fin (n + 1), w ⟨m, Nat.lt_succ_of_le hm⟩ 0 ≤ w k 0) :
    leftHalfWalk w m hm ∈ halfSpace d (m + 1) := by
  rcases hw with ⟨_, hinj, hstep⟩
  have hpos : ∀ k : Fin (m + 1 + 1), 0 < k.1 → 0 < leftHalfWalk w m hm k 0 := by
    intro k hk
    have hk0 : ¬ (k.1 = 0) := by omega
    simp only [leftHalfWalk, dif_neg hk0, Pi.add_apply, Pi.sub_apply, stdBasis, ↓reduceIte]
    have := hmin ⟨m + 1 - k.1, by omega⟩
    omega
  refine ⟨⟨by simp [leftHalfWalk], ?_, ?_⟩, hpos⟩
  · intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · exfalso
      have h0 : leftHalfWalk w m hm a 0 = leftHalfWalk w m hm b 0 := congrFun hab 0
      have ha0 : leftHalfWalk w m hm a 0 = 0 := by simp [leftHalfWalk, ha]
      have hbp := hpos b (by omega)
      omega
    · exfalso
      have h0 : leftHalfWalk w m hm a 0 = leftHalfWalk w m hm b 0 := congrFun hab 0
      have hb0 : leftHalfWalk w m hm b 0 = 0 := by simp [leftHalfWalk, hb]
      have hap := hpos a (by omega)
      omega
    · simp only [leftHalfWalk, dif_neg ha, dif_neg hb] at hab
      have hwEq : w ⟨m + 1 - a.1, by omega⟩ = w ⟨m + 1 - b.1, by omega⟩ := by
        ext i
        have hi := congrFun hab i
        simp only [Pi.add_apply, Pi.sub_apply] at hi
        omega
      have := Fin.mk.inj (hinj hwEq)
      exact Fin.ext (by omega)
  · intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hs_ne0 : ¬ (j.succ.1 = 0) := by simp
      have hc_eq0 : j.castSucc.1 = 0 := by simp [hj0]
      have hdiff : ∀ i, leftHalfWalk w m hm j.succ i - leftHalfWalk w m hm j.castSucc i =
          stdBasis d 0 i := by
        intro i
        simp only [leftHalfWalk, dif_neg hs_ne0, dif_pos hc_eq0, Pi.add_apply, Pi.sub_apply,
          Pi.zero_apply, sub_zero]
        have hs1 : j.succ.1 = 1 := by simp [hj0]
        have hidx : (⟨m + 1 - j.succ.1, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        ring
      simp_rw [hdiff]
      exact l1_stdBasis d 0
    · have hs : ¬ (j.succ.1 = 0) := by simp
      have hc : ¬ (j.castSucc.1 = 0) := by rw [Fin.val_castSucc]; omega
      have hdiff : ∀ i, |leftHalfWalk w m hm j.succ i - leftHalfWalk w m hm j.castSucc i| =
          |w (⟨m - j.1, by omega⟩ : Fin n).succ i - w (⟨m - j.1, by omega⟩ : Fin n).castSucc i| := by
        intro i
        simp only [leftHalfWalk, dif_neg hs, dif_neg hc, Pi.add_apply, Pi.sub_apply]
        have h1 : (⟨m + 1 - j.succ.1, by omega⟩ : Fin (n + 1)) =
            (⟨m - j.1, by omega⟩ : Fin n).castSucc := Fin.ext (by simp)
        have h2 : (⟨m + 1 - j.castSucc.1, by omega⟩ : Fin (n + 1)) =
            (⟨m - j.1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
        rw [h1, h2]
        rw [show w (⟨m - j.1, by omega⟩ : Fin n).castSucc i - w ⟨m, Nat.lt_succ_of_le hm⟩ i + stdBasis d 0 i -
            (w (⟨m - j.1, by omega⟩ : Fin n).succ i - w ⟨m, Nat.lt_succ_of_le hm⟩ i + stdBasis d 0 i) =
            -(w (⟨m - j.1, by omega⟩ : Fin n).succ i -
              w (⟨m - j.1, by omega⟩ : Fin n).castSucc i) by ring, abs_neg]
      simp_rw [hdiff]
      exact hstep ⟨m - j.1, by omega⟩

lemma saw_split_le_sum_halfSpace {n : ℕ}
    (Q : Set (Fin (n + 1) → Fin d → ℤ))
    (P_R P_L : ∀ {k}, Set (Fin (k + 1) → Fin d → ℤ))
    (hQR : ∀ w ∈ saw d n ∩ Q,
      walkTail (m := lastMin0Idx w) (n := n - lastMin0Idx w)
        (castWalk (by have := lastMin0Idx_le w; omega) w) ∈ P_R)
    (hQL : ∀ w ∈ saw d n ∩ Q,
      leftHalfWalk w (lastMin0Idx w) (lastMin0Idx_le w) ∈ P_L) :
    (saw d n ∩ Q).ncard ≤
      ∑ m ∈ Finset.range (n + 1),
        (halfSpace d (n - m) ∩ P_R).ncard * (halfSpace d (m + 1) ∩ P_L).ncard := by
  classical
  let S_fib (m : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
    {w ∈ saw d n ∩ Q | lastMin0Idx w = m}
  have hfin := (finite_saw d n).subset (Set.inter_subset_left (t := Q))
  have hcov : saw d n ∩ Q ⊆ ⋃ m ∈ (Finset.range (n + 1) : Set ℕ), S_fib m := by
    intro w hw
    have hm : lastMin0Idx w ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (lastMin0Idx_le w))
    exact Set.mem_biUnion (Finset.mem_coe.mpr hm) ⟨hw, rfl⟩
  have hunion : (saw d n ∩ Q).ncard ≤ ∑ m ∈ Finset.range (n + 1), (S_fib m).ncard := by
    calc (saw d n ∩ Q).ncard
        ≤ (⋃ m ∈ (Finset.range (n + 1) : Set ℕ), S_fib m).ncard :=
          Set.ncard_le_ncard hcov
            ((Finset.range (n + 1)).finite_toSet.biUnion fun _ _ => hfin.subset fun _ h => h.1)
      _ ≤ ∑ m ∈ Finset.range (n + 1), (S_fib m).ncard := ncard_biUnion_finset_le _ _
  refine le_trans hunion (Finset.sum_le_sum fun m hm_mem => ?_)
  have hm : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm_mem)
  have hsplit : m + (n - m) = n := by omega
  let θ : (Fin (n + 1) → Fin d → ℤ) →
      (Fin (n - m + 1) → Fin d → ℤ) × (Fin (m + 1 + 1) → Fin d → ℤ) :=
    fun w => (walkTail (m := m) (n := n - m) (castWalk hsplit.symm w), leftHalfWalk w m hm)
  have hθ_maps : Set.MapsTo θ (S_fib m)
      ((halfSpace d (n - m) ∩ P_R) ×ˢ (halfSpace d (m + 1) ∩ P_L)) := by
    rintro w ⟨⟨hw, hq⟩, hmEq⟩
    have hwm_eq : w ⟨m, Nat.lt_succ_of_le hm⟩ 0 = min0Val w := by
      have h1 := w_lastMin0Idx_eq w
      have hidx : (⟨lastMin0Idx w, Nat.lt_succ_of_le (lastMin0Idx_le w)⟩ : Fin (n + 1)) =
          ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext hmEq
      rwa [hidx] at h1
    constructor
    · refine ⟨⟨walkTail_mem_saw (castWalk_mem_saw hsplit.symm hw), ?_⟩, ?_⟩
      · intro k hk
        have hgt : lastMin0Idx w < m + k.1 := by omega
        have hlt := min0Val_lt_of_gt_lastMin0Idx w (k := ⟨m + k.1, by omega⟩) hgt
        dsimp [θ, walkTail, castWalk]
        have hidx : (⟨m, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
        rw [hidx, hwm_eq]
        omega
      · subst hmEq
        exact hQR w ⟨hw, hq⟩
    · refine ⟨leftHalfWalk_mem_halfSpace hw m hm (fun k => by rw [hwm_eq]; exact min0Val_le w k), ?_⟩
      subst hmEq
      exact hQL w ⟨hw, hq⟩
  have hθ_inj : Set.InjOn θ (S_fib m) := by
    rintro w₁ ⟨⟨hw₁, _⟩, _⟩ w₂ ⟨⟨hw₂, _⟩, _⟩ hEq
    have hR : walkTail (m := m) (n := n - m) (castWalk hsplit.symm w₁) =
              walkTail (m := m) (n := n - m) (castWalk hsplit.symm w₂) := congrArg Prod.fst hEq
    have hL : leftHalfWalk w₁ m hm = leftHalfWalk w₂ m hm := congrArg Prod.snd hEq
    have hwm : w₁ ⟨m, Nat.lt_succ_of_le hm⟩ = w₂ ⟨m, Nat.lt_succ_of_le hm⟩ := by
      have hlast := congrFun hL (Fin.last (m + 1))
      have hne0 : ¬ ((Fin.last (m + 1)).1 = 0) := by simp
      simp only [leftHalfWalk, dif_neg hne0] at hlast
      have hidx0 : (⟨m + 1 - (Fin.last (m + 1)).1, by omega⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (by simp)
      rw [hidx0, hw₁.1, hw₂.1] at hlast
      ext i
      have hi := congrFun hlast i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
      omega
    ext k i
    by_cases hk : k.1 ≤ m
    · have hl := congrFun (congrFun hL ⟨m + 1 - k.1, by omega⟩) i
      have hne0 : ¬ (m + 1 - k.1 = 0) := by omega
      simp only [leftHalfWalk, dif_neg hne0, Pi.add_apply, Pi.sub_apply] at hl
      have hidx : (⟨m + 1 - (m + 1 - k.1), by omega⟩ : Fin (n + 1)) = k :=
        Fin.ext (by dsimp; omega)
      rw [hidx, congrFun hwm i] at hl
      omega
    · have hr := congrFun (congrFun hR ⟨k.1 - m, by omega⟩) i
      simp only [walkTail, castWalk, Pi.sub_apply] at hr
      have hidx : (⟨m + (k.1 - m), by omega⟩ : Fin (n + 1)) = k :=
        Fin.ext (by dsimp; omega)
      have hidxm : (⟨m, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
      rw [hidx, hidxm, congrFun hwm i] at hr
      omega
  have hprod_fin := ((finite_halfSpace d (n - m)).subset (Set.inter_subset_left (t := @P_R (n - m)))).prod
    ((finite_halfSpace d (m + 1)).subset (Set.inter_subset_left (t := @P_L (m + 1))))
  have hle := Set.ncard_le_ncard_of_injOn θ hθ_maps hθ_inj hprod_fin
  rw [Set.ncard_prod] at hle
  exact hle

lemma count_le_sum_hCount (d n : ℕ) [NeZero d] :
    count d n ≤ ∑ m ∈ Finset.range (n + 1), hCount d (n - m) * hCount d (m + 1) := by
  have h := saw_split_le_sum_halfSpace (d := d) (n := n) Set.univ
    (fun {_} => Set.univ) (fun {_} => Set.univ) (fun _ _ => trivial) (fun _ _ => trivial)
  simpa [count, hCount] using h

lemma hammersley_welsh_bCount (d n : ℕ) [NeZero d] :
    (count d n : ℝ) ≤ (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) := by
  have h1 : (count d n : ℝ) ≤
      ∑ m ∈ Finset.range (n + 1), (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ) := by
    exact_mod_cast count_le_sum_hCount d n
  refine le_trans h1 ?_
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ) ≤
        Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) := by
    intro m hm_mem
    have hm : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm_mem)
    have ha := hCount_le_exp_mul_bCount d (n - m)
    have hb := hCount_le_exp_mul_bCount d (m + 1)
    have hmul := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
    have hb_sup : (bCount d (n - m) : ℝ) * (bCount d (m + 1) : ℝ) ≤ (bCount d (n + 1) : ℝ) := by
      have := bCount_supermult d (n - m) (m + 1)
      rw [show n - m + (m + 1) = n + 1 by omega] at this
      exact_mod_cast this
    have hexp_le : Real.exp (2 * Real.sqrt (n - m : ℕ)) * Real.exp (2 * Real.sqrt (m + 1 : ℕ)) ≤
        Real.exp (4 * Real.sqrt (n + 1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs1 : Real.sqrt (n - m : ℕ) ≤ Real.sqrt (n + 1 : ℝ) := by
        refine Real.sqrt_le_sqrt ?_
        have : (n - m : ℕ) ≤ n + 1 := by omega
        exact_mod_cast this
      have hs2 : Real.sqrt (m + 1 : ℕ) ≤ Real.sqrt (n + 1 : ℝ) := by
        refine Real.sqrt_le_sqrt ?_
        have : m + 1 ≤ n + 1 := by omega
        exact_mod_cast this
      linarith
    calc (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ)
        ≤ (Real.exp (2 * Real.sqrt (n - m : ℕ)) * Real.exp (2 * Real.sqrt (m + 1 : ℕ))) *
          ((bCount d (n - m) : ℝ) * (bCount d (m + 1) : ℝ)) := by linarith
      _ ≤ Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) :=
          mul_le_mul hexp_le hb_sup (by positivity) (by positivity)
  calc ∑ m ∈ Finset.range (n + 1), (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ)
      ≤ ∑ _m ∈ Finset.range (n + 1), Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

lemma hammersley_welsh_count (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) (n : ℕ) :
    (count d n : ℝ) ≤ (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * μ ^ (n + 1) :=
  le_trans (hammersley_welsh_bCount d n)
    (mul_le_mul_of_nonneg_left (bCount_le_mu_pow hd hμ (n + 1)) (by positivity))
end Bridges

end SAWProof

open Filter Topology

/-- Convert the rooted walk count hypotheses in the Hammersley–Welsh inequality
with a shifted bridge length to the unshifted bound, including length zero. -/
lemma hw_numeric (c : ℕ → ℕ) (h0 : c 0 = 1) (hpos : ∀ n, 0 < c n)
    (hsub : ∀ n m, c (n + m) ≤ c n * c m)
    (hshift : ∀ μ : ℝ, Tendsto (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ) →
      ∀ n : ℕ, (c n : ℝ) ≤ (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * μ ^ (n + 1)) :
    ∃ μ K : ℝ, 0 < μ ∧ 0 < K ∧ ∀ n : ℕ,
      μ ^ n ≤ (c n : ℝ) ∧ (c n : ℝ) ≤ μ ^ n * Real.exp (K * Real.sqrt n) := by
  have pos (n : ℕ) : 0 < (c n : ℝ) := by exact_mod_cast hpos n
  let u := fun n => Real.log (c n)
  have su : Subadditive u := by
    intro m n
    unfold u
    rw [← Real.log_mul (pos m).ne' (pos n).ne']
    exact Real.log_le_log (pos _) (by exact_mod_cast hsub m n)
  have low : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (hpos n)))
      (Nat.cast_nonneg _)
  let μ := Real.exp su.lim
  have hp : 0 < μ := Real.exp_pos _
  have hlim : Tendsto (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ) := by
    refine (su.tendsto_lim low).rexp.congr' ?_
    filter_upwards with n
    rw [Real.rpow_def_of_pos (pos n)]
    dsimp [u]
    ring_nf
  refine ⟨μ, 10 + μ, hp, by positivity, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, h0]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  constructor
  · have h1 := (le_div_iff₀ hn0).mp (su.lim_le_div low hn)
    unfold μ
    rw [← Real.exp_nat_mul, mul_comm]
    exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (pos n))
  · let t := Real.sqrt n
    have ht : 1 ≤ t := by
      simpa [t] using Real.sqrt_le_sqrt hn1
    have ht2 : t ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hpoly : (n : ℝ) + 1 ≤ Real.exp (2*t) := by
      calc
        _ ≤ (t+1)^2 := by nlinarith
        _ ≤ (Real.exp t)^2 := by gcongr; exact Real.add_one_le_exp t
        _ = _ := by rw [two_mul, Real.exp_add, sq]
    have hrad : Real.sqrt (n + 1) ≤ 2*t := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith
    have hμ : μ ≤ Real.exp (μ*t) := by nlinarith [Real.add_one_le_exp (μ*t)]
    have he : Real.exp (4*Real.sqrt (n+1)) ≤ Real.exp (8*t) :=
      Real.exp_le_exp.mpr (by linarith)
    refine (hshift μ hlim n).trans ?_
    rw [pow_succ]
    calc
      _ ≤ Real.exp (2*t) * Real.exp (8*t) * (μ^n * Real.exp (μ*t)) := by
        have hex := Real.exp_pos (2*t)
        exact mul_le_mul (mul_le_mul hpoly he (Real.exp_pos _).le hex.le)
          (mul_le_mul_of_nonneg_left hμ (by positivity)) (by positivity) (by positivity)
      _ = μ^n * Real.exp ((10+μ)*t) := by
        rw [← Real.exp_add, mul_left_comm, ← Real.exp_add]
        ring_nf

theorem OMA.solution : OMA.R_saw_3d_polynomially_subballistic_R1.H1 := by
  have hd : 2 ≤ 3 := by decide
  exact hw_numeric (SAWProof.count 3) (SAWProof.count_zero 3)
    (SAWProof.count_pos hd) (SAWProof.count_submult 3)
    (fun μ hμ n => SAWProof.hammersley_welsh_count hd hμ n)
