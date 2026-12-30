import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2_H2_R3

-- Step Erdos3.erdos_3.variants.gowers.R2.H2.R3.H2: hypothesis H2 of reduction Erdos3.erdos_3.variants.gowers.R2.H2.R3
-- Credit: @a458312

/-! Transfer estimates for arithmetic progression-free sets.
The interval lemmas below are from the cited prior reduction for Erdős 142.
The abbreviation r is opened from Erdos3 and denotes the same maxCard. -/

namespace TernaryBlocks
open Erdos3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L74-L82 (via LTS Wiki)
theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L84-L88 (via LTS Wiki)
theorem maxCard_monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L90-L102 (via LTS Wiki)
theorem isAPOfLength_translate {t : Set ℕ} {k : ℕ} (ht : t.IsAPOfLength k) (M : ℕ) :
    ((fun x : ℕ ↦ M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := ht
  refine ⟨M + a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun x : ℕ ↦ M + x) := fun _ _ h ↦ Nat.add_left_cancel h
    simpa only [ENat.card_coe_set_eq, hi.encard_image] using hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [Nat.add_assoc]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L104-L143 (via LTS Wiki)
theorem maxCard_add_le (k M N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (M + N) ≤
      Set.IsAPOfLengthFree.maxCard k M + Set.IsAPOfLengthFree.maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  let L := S.filter fun x ↦ x ≤ M
  let R := S.filter fun x ↦ ¬ x ≤ M
  let T := R.image fun x ↦ x - M
  have hL : L.card ≤ Set.IsAPOfLengthFree.maxCard k M := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro t ht h
      apply hfree t _ h
      exact ht.trans (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  have hT : T.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hyMN := (Finset.mem_Icc.mp (hS hyS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht h
      apply hfree ((fun x : ℕ ↦ M + x) '' t) _ (isAPOfLength_translate h M)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (ht hx)
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      change M + (y - M) ∈ S
      rwa [Nat.add_sub_of_le (by omega : M ≤ y)]
  have hRT : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxM := (Finset.mem_filter.mp hx).2
    have hyM := (Finset.mem_filter.mp hy).2
    change x - M = y - M at h
    omega
  have hLR : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L263-L281 (via LTS Wiki)
lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L284-L300 (via LTS Wiki)
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

end TernaryBlocks

/-! Simultaneous lower bounds for every prefix of one progression-free set.
Each finite block lies in (2·3^j, 3·3^j]. The interval (3^j, 6·3^j]
meets no other block. -/
namespace TernaryBlocks
open Erdos3

def pack (B : ℕ → Finset ℕ) : Set ℕ :=
  insert 1 {x | ∃ j b, b ∈ B j ∧ x = 2 * 3 ^ j + b}

theorem window {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (3 ^ j))
    {j x : ℕ} (hx : x ∈ pack B) (lo : 3 ^ j < x) (hi : x ≤ 6 * 3 ^ j) :
    x - 2 * 3 ^ j ∈ B j ∧ 2 * 3 ^ j < x ∧ x ≤ 3 * 3 ^ j := by
  have hp : 0 < 3 ^ j := by positivity
  rcases hx with rfl | ⟨i, b, hb, rfl⟩
  · omega
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (hB i hb)
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show i + 1 ≤ j from hij)
    rw [pow_succ] at h
    omega
  · exact ⟨by simpa using hb, by omega, by omega⟩
  · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show j + 1 ≤ i from hij)
    rw [pow_succ] at h
    omega

theorem packed_free {k : ℕ} (hk : 3 ≤ k) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (3 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    (pack B).IsAPOfLengthFree k := by
  rintro t ht ⟨a, d, hc, he⟩
  by_cases hd : d = 0
  · subst d
    have hs : t ⊆ {a} := by
      rw [he]
      rintro _ ⟨i, _, rfl⟩
      simp
    rw [← hc, ENat.card_coe_set_eq]
    simpa using Set.encard_mono hs
  have ha (i : ℕ) (hi : i < k) : a + i*d ∈ pack B := by
    apply ht
    rw [he]
    exact ⟨i, ENat.natCast_lt_natCast.mpr hi, by simp⟩
  have h₀ : a ∈ pack B := by simpa using ha 0 (by omega)
  have h₁ : a + d ∈ pack B := by simpa using ha 1 (by omega)
  have ha0 : 1 ≤ a := by
    rcases h₀ with he' | ⟨j, b, hb, he'⟩
    · exact le_of_eq he'.symm
    · have h := Finset.mem_Icc.mp (hB j hb)
      omega
  rcases h₁ with he' | ⟨j, b, hb, heq⟩
  · change a + d = 1 at he'
    omega
  obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp (hB j hb)
  have mid : 2 * 3 ^ j < a + d ∧ a + d ≤ 3 * 3 ^ j := by omega
  have top := (window hB (j := j) (ha 2 (by omega)) (by omega) (by omega)).2.2
  have bot := (window hB (j := j) h₀ (by omega) (by omega)).2.1
  apply False.elim
  apply no_positive_step (by omega : 1 < k) (hf j)
  refine ⟨a - 2 * 3 ^ j, d, Nat.pos_of_ne_zero hd, fun i hi => ?_⟩
  have cap (u : ℕ) (hu : u < k) : a + u*d ≤ 3 * 3 ^ j := by
    induction u with
    | zero => simp only [zero_mul]; omega
    | succ u ih =>
      have prev := ih (by omega)
      have hs := ha (u + 1) hu
      rw [Nat.succ_mul] at hs ⊢
      exact (window hB (j := j) hs (by omega) (by omega)).2.2
  have hc' := cap i hi
  have hmem := (window hB (j := j) (ha i hi) (by omega) (by omega)).1
  change a - 2 * 3 ^ j + i*d ∈ B j
  rwa [show a - 2 * 3 ^ j + i*d = a + i*d - 2 * 3 ^ j by omega]

end TernaryBlocks

/-! A simultaneous extremizer up to an absolute factor, at all scales. -/
namespace TernaryBlocks
open Erdos3

theorem mult_bound (k a b : ℕ) : r k (a * b) ≤ a * r k b := by
  induction a with
  | zero =>
    simp only [zero_mul]
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le'
    rintro _ ⟨s, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 0)
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (maxCard_add_le k (a*b) b).trans (Nat.add_le_add_right ih _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff93d2212e87298f83d840e6196079db95cbdc41/reductions/Erdos3.erdos_3.variants.gowers.R2.H2.R2.lean#L13-L18
theorem basic (k N : ℕ) : r k N ≤ N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨s, hs, _, rfl⟩
  exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)

theorem next_mass {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (3 ^ j)) (j : ℕ) :
    (pack B ∩ Set.Icc 1 (3 ^ j)).ncard + (B j).card ≤
    (pack B ∩ Set.Icc 1 (3 ^ (j+1))).ncard := by
  let f (b : ℕ) := 2 * 3 ^ j + b
  let V := pack B ∩ Set.Icc 1 (3 ^ j)
  let W := f '' (B j : Set ℕ)
  have w : W.ncard = (B j).card := by
    have hf : Function.Injective f := fun _ _ he => Nat.add_left_cancel he
    rw [show W = f '' (B j : Set ℕ) by rfl, Set.ncard_image_of_injective _ hf,
      Set.ncard_coe_finset]
  have sub : V ∪ W ⊆ pack B ∩ Set.Icc 1 (3 ^ (j+1)) := by
    rintro x (⟨hx, h₁, h₂⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨hx, h₁, h₂.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (hB j hb)
      refine ⟨Or.inr ⟨j, b, hb, rfl⟩, ?_⟩
      change 1 ≤ 2 * 3 ^ j + b ∧ 2 * 3 ^ j + b ≤ 3 ^ (j + 1)
      rw [pow_succ]
      omega
  have dis : Disjoint V W := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, h⟩ ⟨b, hb, rfl⟩
    have hl := (Finset.mem_Icc.mp (hB j hb)).1
    change 2 * 3 ^ j + b ≤ 3 ^ j at h
    omega
  have h := Set.ncard_le_ncard sub ((Set.finite_Icc _ _).inter_of_right _)
  rw [Set.ncard_union_eq dis ((Set.finite_Icc _ _).inter_of_right _)
    ((B j).finite_toSet.image f), w] at h
  exact h

theorem prior_mass {k : ℕ} {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (3 ^ j))
    (hcard : ∀ j, (B j).card = r k (3 ^ j)) (j : ℕ) :
    r k (3 ^ j) ≤ 2 * (pack B ∩ Set.Icc 1 (3 ^ j)).ncard := by
  induction j with
  | zero =>
    rw [pow_zero]
    have sub : ({1} : Set ℕ) ⊆ pack B ∩ Set.Icc 1 1 :=
      Set.singleton_subset_iff.mpr ⟨Or.inl rfl, le_rfl, le_rfl⟩
    have h := Set.ncard_le_ncard sub ((Set.finite_Icc _ _).inter_of_right _)
    rw [Set.ncard_singleton] at h
    have h' := basic k 1
    omega
  | succ j ih =>
    have h := next_mass hB j
    rw [hcard] at h
    have hi : r k (3 ^ (j+1)) ≤ 3 * r k (3 ^ j) := by
      rw [pow_succ']
      exact mult_bound k 3 _
    omega

theorem scale (m : ℕ) (hm : 3 ≤ m) :
    ∃ j : ℕ, 3 * 3 ^ j ≤ m ∧ m < 9 * 3 ^ j := by
  have hl := Nat.log_pos (by decide : 1 < 3) hm
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hd := Nat.pow_log_le_self 3 (by omega : m ≠ 0)
  rw [hj, pow_succ] at hd
  rw [hj, pow_succ, pow_succ] at hu
  exact ⟨j, by omega, by omega⟩

end TernaryBlocks

/-! A single set representing all finite scales. -/
namespace TernaryBlocks
open Erdos3

theorem packed_scale {k : ℕ} {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (3 ^ j))
    (hcard : ∀ j, (B j).card = r k (3 ^ j)) {j m : ℕ} (h : 3 * 3 ^ j ≤ m) :
    3 * r k (3 ^ j) ≤ 2 * (pack B ∩ Set.Icc 1 m).ncard := by
  have hi := prior_mass hB hcard j
  have he := next_mass hB j
  rw [hcard] at he
  have hp : (pack B ∩ Set.Icc 1 (3 ^ (j+1))).ncard ≤
      (pack B ∩ Set.Icc 1 m).ncard := by
    refine Set.ncard_le_ncard ?_ ((Set.finite_Icc _ _).inter_of_right _)
    rintro x ⟨hx, h₁, h₂⟩
    exact ⟨hx, h₁, h₂.trans (by rwa [pow_succ'])⟩
  omega

theorem count_transfer (k N m b : ℕ) (hb : 0 < b) (hm : m < 9 * b) (hle : m ≤ N) :
    m * r k N ≤ 10 * N * r k b := by
  have hm' : r k N ≤ (N / b + 1) * r k b := by
    refine (maxCard_monotone k ?_).trans (mult_bound k (N / b + 1) b)
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ N hb).le
  have cap : m * (N / b + 1) ≤ 10 * N := by
    have hu := Nat.mul_le_mul_right (N / b) hm.le
    rw [mul_assoc] at hu
    have := Nat.mul_div_le N b
    rw [mul_add, mul_one]
    omega
  calc m * r k N ≤ m * ((N / b + 1) * r k b) := Nat.mul_le_mul_left m hm'
       _ = m * (N / b + 1) * r k b := (mul_assoc ..).symm
       _ ≤ 10 * N * r k b := Nat.mul_le_mul_right _ cap

/-- At each prefix the packed set achieves at least one sixth of the optimal size.
It also controls the densities at every larger scale. -/
theorem simultaneous (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧
      (∀ m : ℕ, r k m ≤ 6 * (A ∩ Set.Icc 1 m).ncard) ∧
      ∀ m N : ℕ, 1 ≤ m → m ≤ N →
        m * r k N ≤ 7 * N * (A ∩ Set.Icc 1 m).ncard := by
  choose B hB hf he using fun j : ℕ => extremizer (by omega : 1 < k) (3 ^ j)
  have first {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (pack B ∩ Set.Icc 1 m).ncard := by
    have sub : ({1} : Set ℕ) ⊆ pack B ∩ Set.Icc 1 m :=
      Set.singleton_subset_iff.mpr ⟨Or.inl rfl, le_rfl, hm⟩
    simpa using Set.ncard_le_ncard sub ((Set.finite_Icc _ _).inter_of_right _)
  refine ⟨pack B, packed_free hk B hB hf, ?_, ?_⟩
  · intro m
    by_cases h : 3 ≤ m
    · obtain ⟨j, hj, hj'⟩ := scale m h
      have hh := packed_scale hB he hj
      have ht : r k m ≤ 9 * r k (3 ^ j) :=
        (maxCard_monotone k hj'.le).trans (mult_bound k 9 _)
      omega
    · have ha := basic k m
      by_cases hp : 1 ≤ m
      · have := first hp
        omega
      · omega
  · intro m N hm hle
    by_cases h : 3 ≤ m
    · obtain ⟨j, hj, hj'⟩ := scale m h
      have hm' := packed_scale hB he hj
      have hh := Nat.mul_le_mul_left N hm'
      have ht := count_transfer k N m (3 ^ j) (by positivity) hj' hle
      rw [mul_left_comm N 3, mul_left_comm N 2] at hh
      rw [mul_assoc 10] at ht
      rw [mul_assoc 7]
      omega
    · have ha : m * r k N ≤ 2 * N := Nat.mul_le_mul (by omega) (basic k N)
      have hh := Nat.mul_le_mul_left (7 * N) (first hm)
      rw [mul_one] at hh
      omega

end TernaryBlocks

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R3.H2 := by
  intro k hk
  obtain ⟨A, hf, _, h⟩ := TernaryBlocks.simultaneous k hk
  exact ⟨A, hf, h⟩
