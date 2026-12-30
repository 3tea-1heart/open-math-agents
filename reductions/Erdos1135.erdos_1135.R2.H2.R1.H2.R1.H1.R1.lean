import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1
import Mathlib

/-! Shrink the at-most-eighteen-minima cycle leaf using odd blocks and
rational bounds on log₂ 3. -/

-- Reduction Erdos1135.erdos_1135.R2.H2.R1.H2.R1.H1.R1 of step Erdos1135.erdos_1135.R2.H2.R1.H2.R1.H1

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1

open Finset Function

open OMA.R_Erdos1135_erdos_1135_R2 (product_identity shortcut_rec shortcut_positive)
open OMA.R_Erdos1135_erdos_1135_R2_H2_R1 (cycle_last_even)

private def step (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def hits : List ℕ :=
  [306, 612, 971, 1277, 1636, 1942, 2301, 2607, 2966, 3272, 3631, 3937, 4296, 4602]

private def okU (u : ℕ) : Bool :=
  let c := 1054 * u / 665 + 1
  if u ∈ hits then true
  else decide (u * 24727 < c * 15601 ∧ 63 ≤ c * 15601 - u * 24727)

private lemma odd_run_formula {x : ℕ → ℕ}
    (hrec : ∀ i, x i % 2 = 1 → 2 * x (i + 1) = 3 * x i + 1)
    {i r : ℕ} (hodd : ∀ j, j < r → x (i + j) % 2 = 1) :
    2 ^ r * x (i + r) + 2 ^ r = 3 ^ r * (x i + 1) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    have h0 : x i % 2 = 1 := by simpa using hodd 0 (by omega)
    have hstep : 2 * x (i + 1) = 3 * x i + 1 := hrec i h0
    have htail : ∀ j, j < r → x ((i + 1) + j) % 2 = 1 := by
      intro j hj
      have h := hodd (j + 1) (by omega)
      have hidx : i + (j + 1) = (i + 1) + j := by omega
      rwa [hidx] at h
    have ih' := ih (i := i + 1) htail
    have hidx2 : i + (r + 1) = (i + 1) + r := by omega
    rw [pow_succ, pow_succ, hidx2]
    calc
      2 ^ r * 2 * x ((i + 1) + r) + 2 ^ r * 2
          = 2 * (2 ^ r * x ((i + 1) + r) + 2 ^ r) := by ring
      _ = 2 * (3 ^ r * (x (i + 1) + 1)) := by rw [ih']
      _ = 3 ^ r * (2 * x (i + 1) + 2) := by ring
      _ = 3 ^ r * (3 * x i + 1 + 2) := by rw [hstep]
      _ = 3 ^ r * 3 * (x i + 1) := by ring

private lemma block_bound {x : ℕ → ℕ}
    (hrec : ∀ i, x i % 2 = 1 → 2 * x (i + 1) = 3 * x i + 1)
    (hpos : ∀ i, 0 < x i) {i r : ℕ}
    (hodd : ∀ j, j < r → x (i + j) % 2 = 1) :
    (∏ j ∈ Ico i (i + r), (3 * x j + 1)) * x i
      < 3 ^ r * (∏ j ∈ Ico i (i + r), x j) * (x i + 1) := by
  let y : ℕ → ℕ := fun t => x (i + t)
  have hypos : ∀ t, 0 < y t := fun t => hpos (i + t)
  have hrel : ∀ r, (∏ t ∈ range r, y (t + 1)) * y 0 =
      (∏ t ∈ range r, y t) * y r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [prod_range_succ, prod_range_succ]
      calc
        (∏ t ∈ range r, y (t + 1)) * y (r + 1) * y 0
            = ((∏ t ∈ range r, y (t + 1)) * y 0) * y (r + 1) := by ring
        _ = ((∏ t ∈ range r, y t) * y r) * y (r + 1) := by rw [ih]
        _ = (∏ t ∈ range r, y t) * y r * y (r + 1) := by ring
  have hnum : ∏ j ∈ Ico i (i + r), (3 * x j + 1) =
      2 ^ r * ∏ t ∈ range r, y (t + 1) := by
    rw [Finset.prod_Ico_eq_prod_range (fun j => 3 * x j + 1) i (i + r)]
    rw [show i + r - i = r by omega]
    have hstep : ∀ t, t < r → 3 * x (i + t) + 1 = 2 * y (t + 1) := by
      intro t ht
      have hodd_t : x (i + t) % 2 = 1 := hodd t ht
      have h := hrec (i + t) hodd_t
      have hidx : i + t + 1 = i + (t + 1) := by omega
      rw [hidx] at h
      dsimp [y]
      omega
    calc
      ∏ t ∈ range r, (3 * x (i + t) + 1)
          = ∏ t ∈ range r, (2 * y (t + 1)) := by
            exact prod_congr rfl (fun t ht => hstep t (mem_range.mp ht))
      _ = (∏ _t ∈ range r, (2 : ℕ)) * ∏ t ∈ range r, y (t + 1) := by
            rw [Finset.prod_mul_distrib]
      _ = 2 ^ r * ∏ t ∈ range r, y (t + 1) := by
            rw [Finset.prod_const, Finset.card_range]
  have hden : ∏ j ∈ Ico i (i + r), x j = ∏ t ∈ range r, y t := by
    rw [Finset.prod_Ico_eq_prod_range (fun j => x j) i (i + r)]
    rw [show i + r - i = r by omega]
  have hP : 0 < ∏ t ∈ range r, y t := prod_pos fun t _ => hypos t
  have hform := odd_run_formula hrec hodd
  have h2pos : 0 < 2 ^ r := pow_pos (by decide) r
  have hlt : 2 ^ r * y r < 3 ^ r * (y 0 + 1) := by
    have hform' : 2 ^ r * y r + 2 ^ r = 3 ^ r * (y 0 + 1) := by
      simpa [y] using hform
    omega
  have hy0 : y 0 = x i := by simp [y]
  calc
    (∏ j ∈ Ico i (i + r), (3 * x j + 1)) * x i
        = (2 ^ r * ∏ t ∈ range r, y (t + 1)) * y 0 := by
          rw [hnum, hy0]
    _ = 2 ^ r * ((∏ t ∈ range r, y (t + 1)) * y 0) := by ring
    _ = 2 ^ r * ((∏ t ∈ range r, y t) * y r) := by rw [hrel r]
    _ = (∏ t ∈ range r, y t) * (2 ^ r * y r) := by ring
    _ < (∏ t ∈ range r, y t) * (3 ^ r * (y 0 + 1)) :=
          Nat.mul_lt_mul_of_pos_left hlt hP
    _ = 3 ^ r * (∏ j ∈ Ico i (i + r), x j) * (x i + 1) := by
          rw [hden, hy0]
          ring

private lemma local_minima_card (x : ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (hx0 : x 0 % 2 = 1) (hxk : x k % 2 = 1) (hlast : x (k - 1) % 2 = 0) :
    ((range k).filter fun i => x i % 2 = 1 ∧ (i = 0 ∨ x (i - 1) % 2 = 0)).card =
    ((range k).filter fun i => x i % 2 = 0 ∧ x (i + 1) % 2 = 1).card := by
  classical
  let M := (range k).filter fun i => x i % 2 = 1 ∧ (i = 0 ∨ x (i - 1) % 2 = 0)
  let A := (range k).filter fun i => x i % 2 = 0 ∧ x (i + 1) % 2 = 1
  change M.card = A.card
  refine (Finset.card_bij (s := A) (t := M)
    (fun a ha => if a + 1 = k then 0 else a + 1) ?_ ?_ ?_).symm
  · intro a ha
    have ha' := mem_filter.mp ha
    have hak : a < k := mem_range.mp ha'.1
    have hxa : x a % 2 = 0 := ha'.2.1
    have hxa1 : x (a + 1) % 2 = 1 := ha'.2.2
    by_cases hstep : a + 1 = k
    · rw [if_pos hstep]
      refine mem_filter.mpr ⟨mem_range.mpr hk, hx0, Or.inl rfl⟩
    · rw [if_neg hstep]
      have hlt : a + 1 < k := by omega
      refine mem_filter.mpr ⟨mem_range.mpr hlt, hxa1, Or.inr ?_⟩
      simpa using hxa
  · intro a ha b hb hab
    have ha' := mem_filter.mp ha
    have hak : a < k := mem_range.mp ha'.1
    have hb' := mem_filter.mp hb
    have hbk : b < k := mem_range.mp hb'.1
    by_cases hak' : a + 1 = k <;> by_cases hbk' : b + 1 = k
    · rw [if_pos hak', if_pos hbk'] at hab
      omega
    · rw [if_pos hak', if_neg hbk'] at hab
      omega
    · rw [if_neg hak', if_pos hbk'] at hab
      omega
    · rw [if_neg hak', if_neg hbk'] at hab
      omega
  · intro b hb
    have hb' := mem_filter.mp hb
    have hbk : b < k := mem_range.mp hb'.1
    have hxb : x b % 2 = 1 := hb'.2.1
    have hpred : b = 0 ∨ x (b - 1) % 2 = 0 := hb'.2.2
    by_cases hb0 : b = 0
    · refine ⟨k - 1, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩
        · exact hlast
        · rw [show k - 1 + 1 = k by omega]
          exact hxk
      · rw [if_pos (by omega : k - 1 + 1 = k)]
        omega
    · have hpredb : x (b - 1) % 2 = 0 := by
        rcases hpred with h | h
        · exact absurd h hb0
        · exact h
      refine ⟨b - 1, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_range.mpr (by omega), hpredb, ?_⟩
        rw [show b - 1 + 1 = b by omega]
        exact hxb
      · rw [if_neg (by omega : ¬ (b - 1 + 1 = k))]
        omega

private lemma chain_product (x : ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (hx0 : x 0 % 2 = 1) (hlast : x (k - 1) % 2 = 0)
    (hrec : ∀ i, x i % 2 = 1 → 2 * x (i + 1) = 3 * x i + 1)
    (hpos : ∀ i, 0 < x i) :
    let U := (range k).filter fun i => x i % 2 = 1
    let M := (range k).filter fun i => x i % 2 = 1 ∧ (i = 0 ∨ x (i - 1) % 2 = 0)
    (∏ j ∈ U, (3 * x j + 1)) * (∏ i ∈ M, x i) <
      3 ^ U.card * (∏ j ∈ U, x j) * (∏ i ∈ M, (x i + 1)) := by
  classical
  intro U M
  let P : ℕ → ℕ → Prop := fun i j => 0 < j ∧ i + j < k ∧ x (i + j) % 2 = 0
  have hex : ∀ i ∈ M, ∃ j, P i j := by
    intro i hi
    have hik : i < k := mem_range.mp (mem_filter.mp hi).1
    have hio : x i % 2 = 1 := (mem_filter.mp hi).2.1
    have hine : i ≠ k - 1 := by
      intro h
      rw [h] at hio
      omega
    have hik1 : i < k - 1 := by omega
    refine ⟨k - 1 - i, ?_⟩
    refine ⟨by omega, by omega, ?_⟩
    have hidx : i + (k - 1 - i) = k - 1 := by omega
    rw [hidx]
    exact hlast
  let r : ℕ → ℕ := fun i => if hi : i ∈ M then Nat.find (hex i hi) else 0
  have hr_eq : ∀ i (hi : i ∈ M), r i = Nat.find (hex i hi) := by
    intro i hi
    dsimp only [r]
    rw [dif_pos hi]
  have hr_spec : ∀ i (hi : i ∈ M), P i (r i) := by
    intro i hi
    rw [hr_eq i hi]
    exact Nat.find_spec (hex i hi)
  have hr_min : ∀ i (hi : i ∈ M), ∀ j, j < r i → ¬ P i j := by
    intro i hi j hj
    rw [hr_eq i hi] at hj
    exact Nat.find_min (hex i hi) hj
  have hr_pos : ∀ i (hi : i ∈ M), 0 < r i := fun i hi => (hr_spec i hi).1
  have hr_lt : ∀ i (hi : i ∈ M), i + r i < k := fun i hi => (hr_spec i hi).2.1
  have hr_even : ∀ i (hi : i ∈ M), x (i + r i) % 2 = 0 := fun i hi => (hr_spec i hi).2.2
  have hr_odd : ∀ i (hi : i ∈ M), ∀ j, 0 < j → j < r i → x (i + j) % 2 = 1 := by
    intro i hi j hj0 hjlt
    by_contra hodd
    have hmod : x (i + j) % 2 = 0 := by
      have := Nat.mod_lt (x (i + j)) (by decide : 0 < 2)
      omega
    exact hr_min i hi j hjlt ⟨hj0, by have := hr_lt i hi; omega, hmod⟩
  let C : ℕ → Finset ℕ := fun i => Ico i (i + r i)
  have hCsub : ∀ i ∈ M, C i ⊆ U := by
    intro i hi j hj
    have hmem := mem_Ico.mp hj
    have hjk : j < k := by have := hr_lt i hi; omega
    have hodd_j : x j % 2 = 1 := by
      rcases eq_or_lt_of_le hmem.1 with hjeq | hjlt'
      · rw [← hjeq]
        exact (mem_filter.mp hi).2.1
      · have hjr : j - i < r i := by omega
        have := hr_odd i hi (j - i) (by omega) hjr
        have hidx : i + (j - i) = j := Nat.add_sub_of_le hmem.1
        rwa [hidx] at this
    exact mem_filter.mpr ⟨mem_range.mpr hjk, hodd_j⟩
  have hsep : ∀ {a b : ℕ}, a ∈ M → b ∈ M → a < b → Disjoint (C a) (C b) := by
    intro a b ha hb hab
    rw [Finset.disjoint_left]
    intro j hja hjb
    have hbeven : x (b - 1) % 2 = 0 := by
      rcases (mem_filter.mp hb).2.2 with h0 | he
      · omega
      · exact he
    have hle : a + r a ≤ b := by
      by_contra hnot
      have hbmem : b - 1 ∈ C a := by
        refine mem_Ico.mpr ⟨by omega, by omega⟩
      have hodd := (mem_filter.mp (hCsub a ha hbmem)).2
      omega
    have hja_ge : a ≤ j := (mem_Ico.mp hja).1
    have hja_lt : j < a + r a := (mem_Ico.mp hja).2
    have hjb_ge : b ≤ j := (mem_Ico.mp hjb).1
    omega
  have hdisj : Set.PairwiseDisjoint (↑M : Set ℕ) C := by
    intro a ha b hb hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep ha hb hlt
    · exact (hsep hb ha hgt).symm
  have hcover : ∀ t, t < k → x t % 2 = 1 →
      ∃ i ∈ M, i ≤ t ∧ ∀ s, i ≤ s → s ≤ t → x s % 2 = 1 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro htk ht
      by_cases ht0 : t = 0
      · subst t
        refine ⟨0, ?_, le_rfl, ?_⟩
        · exact mem_filter.mpr ⟨mem_range.mpr hk, hx0, Or.inl rfl⟩
        · intro s hs0 hst
          have hsz : s = 0 := by omega
          subst s
          exact hx0
      · have htpos : 0 < t := by omega
        by_cases hpar : x (t - 1) % 2 = 0
        · refine ⟨t, ?_, le_rfl, ?_⟩
          · exact mem_filter.mpr ⟨mem_range.mpr htk, ht, Or.inr hpar⟩
          · intro s hs hst
            have hsz : s = t := by omega
            subst s
            exact ht
        · have hprevodd : x (t - 1) % 2 = 1 := by
            have := Nat.mod_lt (x (t - 1)) (by decide : 0 < 2)
            omega
          obtain ⟨i, hiM, hile, hall⟩ := ih (t - 1) (by omega) (by omega) hprevodd
          refine ⟨i, hiM, by omega, ?_⟩
          intro s hs hst
          rcases eq_or_lt_of_le hst with hEq | hLt
          · rw [hEq]
            exact ht
          · exact hall s hs (by omega)
  have hUeq : U = M.biUnion C := by
    ext j
    constructor
    · intro hj
      have hjk : j < k := mem_range.mp (mem_filter.mp hj).1
      have hjo : x j % 2 = 1 := (mem_filter.mp hj).2
      obtain ⟨i, hiM, hij, hall⟩ := hcover j hjk hjo
      have hjr : j < i + r i := by
        by_contra hnot
        have hle : i + r i ≤ j := by omega
        have hodd := hall (i + r i) (by omega) hle
        have heven := hr_even i hiM
        omega
      exact mem_biUnion.mpr ⟨i, hiM, mem_Ico.mpr ⟨hij, hjr⟩⟩
    · intro hj
      obtain ⟨i, hiM, hji⟩ := mem_biUnion.mp hj
      exact hCsub i hiM hji
  have hprod_biUnion : ∀ f : ℕ → ℕ,
      ∏ j ∈ U, f j = ∏ i ∈ M, ∏ j ∈ C i, f j := by
    intro f
    rw [hUeq]
    exact Finset.prod_biUnion (s := M) (t := C) hdisj
  have hcardC : ∀ i, (C i).card = r i := by
    intro i
    simp [C]
  have hsum : ∑ i ∈ M, r i = U.card := by
    have hc := Finset.card_biUnion (s := M) (t := C) hdisj
    rw [← hUeq] at hc
    rw [hc]
    exact Finset.sum_congr rfl (fun i _ => (hcardC i).symm)
  have hblock : ∀ i ∈ M,
      (∏ j ∈ C i, (3 * x j + 1)) * x i <
        3 ^ r i * (∏ j ∈ C i, x j) * (x i + 1) := by
    intro i hi
    have hodd : ∀ j, j < r i → x (i + j) % 2 = 1 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst j
        simpa using (mem_filter.mp hi).2.1
      · exact hr_odd i hi j hjpos hj
    have hb := block_bound hrec hpos (i := i) (r := r i) hodd
    simpa [C] using hb
  have hMne : M.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr hk, hx0, Or.inl rfl⟩⟩
  have hmlt : ∏ i ∈ M, ((∏ j ∈ C i, (3 * x j + 1)) * x i) <
      ∏ i ∈ M, (3 ^ r i * (∏ j ∈ C i, x j) * (x i + 1)) :=
    Finset.prod_lt_prod_of_nonempty
      (s := M)
      (f := fun i => (∏ j ∈ C i, (3 * x j + 1)) * x i)
      (g := fun i => 3 ^ r i * (∏ j ∈ C i, x j) * (x i + 1))
      (fun i _ => Nat.mul_pos
        (Finset.prod_pos (fun j _ => by have := hpos j; omega)) (hpos i))
      (fun i hi => hblock i hi) hMne
  have hleft : ∏ i ∈ M, ((∏ j ∈ C i, (3 * x j + 1)) * x i) =
      (∏ j ∈ U, (3 * x j + 1)) * (∏ i ∈ M, x i) := by
    rw [Finset.prod_mul_distrib]
    rw [← hprod_biUnion (fun j => 3 * x j + 1)]
  have hright : ∏ i ∈ M, (3 ^ r i * (∏ j ∈ C i, x j) * (x i + 1)) =
      3 ^ U.card * (∏ j ∈ U, x j) * (∏ i ∈ M, (x i + 1)) := by
    calc
      ∏ i ∈ M, (3 ^ r i * (∏ j ∈ C i, x j) * (x i + 1))
          = (∏ i ∈ M, 3 ^ r i) * (∏ i ∈ M, ∏ j ∈ C i, x j) *
              (∏ i ∈ M, (x i + 1)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = 3 ^ (∑ i ∈ M, r i) * (∏ j ∈ U, x j) *
              (∏ i ∈ M, (x i + 1)) := by
            rw [Finset.prod_pow_eq_pow_sum, ← hprod_biUnion (fun j => x j)]
      _ = 3 ^ U.card * (∏ j ∈ U, x j) * (∏ i ∈ M, (x i + 1)) := by
            rw [hsum]
  rw [hleft, hright] at hmlt
  exact hmlt

private lemma cycle_minima_bound {T : ℕ → ℕ}
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n k : ℕ} (hn4 : n % 4 = 3) (hk : 0 < k)
    (hmin : ∀ i, n ≤ T^[i] n) (hfix : T^[k] n = n) :
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    2 ^ k * n ^ m < 3 ^ s * (n + 1) ^ m := by
  intro s m
  let x := fun i => T^[i] n
  let U := (range k).filter fun i => x i % 2 = 1
  let M := (range k).filter fun i => x i % 2 = 1 ∧ (i = 0 ∨ x (i - 1) % 2 = 0)
  have hn : 0 < n := by omega
  have hx0 : x 0 % 2 = 1 := by
    dsimp only [x]
    have : n % 2 = 1 := by omega
    exact this
  have hxk : x k % 2 = 1 := by
    dsimp only [x]
    rw [hfix]
    exact hx0
  have hlast : x (k - 1) % 2 = 0 := by
    dsimp only [x]
    exact cycle_last_even hT hn hk hfix hmin
  have hpos : ∀ i, 0 < x i := by
    intro i
    dsimp only [x]
    exact shortcut_positive hT hn i
  have hrec : ∀ i, x i % 2 = 1 → 2 * x (i + 1) = 3 * x i + 1 := by
    intro i hi
    have hi' : T^[i] n % 2 = 1 := by simpa [x] using hi
    have h := shortcut_rec hT n i
    rw [if_pos hi'] at h
    simpa [x] using h
  have hcardM : M.card = m := by
    have h := local_minima_card x hk hx0 hxk hlast
    dsimp only [x] at h
    exact h
  have hchain := chain_product x hk hx0 hlast hrec hpos
  -- combine with the cycle product identity
  let odds := fun t => (range t).filter fun i => x i % 2 = 1
  have hstep : ∀ i, 2 * x (i + 1) =
      if x i % 2 = 1 then 3 * x i + 1 else x i := by
    intro i
    have h := shortcut_rec hT n i
    simpa [x] using h
  have hp := product_identity (x := x) (odds := odds)
    hstep (fun _ => rfl) k
  change (2 ^ k * x k) * (∏ i ∈ U, (3 * x i)) =
      (3 ^ U.card * x 0) * (∏ i ∈ U, (3 * x i + 1)) at hp
  have hxk_eq : x k = n := hfix
  have hx0_eq : x 0 = n := by simp [x]
  have hD : ∏ i ∈ U, (3 * x i) = 3 ^ U.card * ∏ i ∈ U, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hD, hxk_eq, hx0_eq] at hp
  have hbal : 2 ^ k * ∏ i ∈ U, x i = ∏ i ∈ U, (3 * x i + 1) := by
    have hfac : 0 < 3 ^ U.card * n := Nat.mul_pos (by positivity) hn
    apply Nat.eq_of_mul_eq_mul_left hfac
    calc
      (3 ^ U.card * n) * (2 ^ k * ∏ i ∈ U, x i)
          = (2 ^ k * n) * (3 ^ U.card * ∏ i ∈ U, x i) := by ring
      _ = (3 ^ U.card * n) * ∏ i ∈ U, (3 * x i + 1) := hp
  have hcore : (2 ^ k * ∏ j ∈ U, x j) * (∏ i ∈ M, x i) <
      3 ^ U.card * (∏ j ∈ U, x j) * (∏ i ∈ M, (x i + 1)) := by
    rw [hbal]
    exact hchain
  have hUpos : 0 < ∏ j ∈ U, x j := Finset.prod_pos (fun j _ => hpos j)
  have hcancel : 2 ^ k * (∏ i ∈ M, x i) <
      3 ^ U.card * (∏ i ∈ M, (x i + 1)) := by
    have hcore' : (∏ j ∈ U, x j) * (2 ^ k * ∏ i ∈ M, x i) <
        (∏ j ∈ U, x j) * (3 ^ U.card * ∏ i ∈ M, (x i + 1)) := by
      calc
        (∏ j ∈ U, x j) * (2 ^ k * ∏ i ∈ M, x i)
            = (2 ^ k * ∏ j ∈ U, x j) * (∏ i ∈ M, x i) := by ring
        _ < 3 ^ U.card * (∏ j ∈ U, x j) * (∏ i ∈ M, (x i + 1)) := hcore
        _ = (∏ j ∈ U, x j) * (3 ^ U.card * ∏ i ∈ M, (x i + 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hcore'
  have hratio : (∏ i ∈ M, (x i + 1)) * n ^ M.card ≤
      (n + 1) ^ M.card * ∏ i ∈ M, x i := by
    have hbase : ∀ i ∈ M, (x i + 1) * n ≤ (n + 1) * x i := by
      intro i _
      have hni : n ≤ x i := hmin i
      calc
        (x i + 1) * n = x i * n + n := by ring
        _ ≤ x i * n + x i := Nat.add_le_add_left hni _
        _ = (n + 1) * x i := by ring
    have hprod := Finset.prod_le_prod (s := M)
      (f := fun i => (x i + 1) * n) (g := fun i => (n + 1) * x i)
      (fun i _ => Nat.zero_le _) hbase
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const] at hprod
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hprod
  have hPxpos : 0 < ∏ i ∈ M, x i := Finset.prod_pos (fun i _ => hpos i)
  have hcomb : (2 ^ k * n ^ M.card) * (∏ i ∈ M, x i) <
      (3 ^ U.card * (n + 1) ^ M.card) * (∏ i ∈ M, x i) := by
    calc
      (2 ^ k * n ^ M.card) * (∏ i ∈ M, x i)
          = (2 ^ k * ∏ i ∈ M, x i) * n ^ M.card := by ring
      _ < (3 ^ U.card * ∏ i ∈ M, (x i + 1)) * n ^ M.card :=
            Nat.mul_lt_mul_of_pos_right hcancel (pow_pos hn M.card)
      _ = 3 ^ U.card * ((∏ i ∈ M, (x i + 1)) * n ^ M.card) := by ring
      _ ≤ 3 ^ U.card * ((n + 1) ^ M.card * ∏ i ∈ M, x i) :=
            Nat.mul_le_mul_left _ hratio
      _ = (3 ^ U.card * (n + 1) ^ M.card) * (∏ i ∈ M, x i) := by ring
  have hcomb' : (∏ i ∈ M, x i) * (2 ^ k * n ^ M.card) <
      (∏ i ∈ M, x i) * (3 ^ U.card * (n + 1) ^ M.card) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hcomb
  have hfinal : 2 ^ k * n ^ M.card < 3 ^ U.card * (n + 1) ^ M.card :=
    Nat.lt_of_mul_lt_mul_left hcomb'
  have hsU : U.card = s := rfl
  rw [hsU, hcardM] at hfinal
  exact hfinal

private lemma pow_lower : 2 ^ 1054 < 3 ^ 665 := by decide +kernel

private lemma pow_upper : 3 ^ 15601 < 2 ^ 24727 := by decide +kernel

private lemma cert_all :
    (List.range 4761).all (fun i => okU (i + 200)) = true := by
  decide +kernel

private lemma cert_lookup (u : ℕ) (hlo : 200 ≤ u) (hhi : u ≤ 4960)
    (hnot : u ∉ hits) :
    u * 24727 < (1054 * u / 665 + 1) * 15601 ∧
      63 ≤ (1054 * u / 665 + 1) * 15601 - u * 24727 := by
  have hmem : u - 200 ∈ List.range 4761 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp cert_all (u - 200) hmem
  have heq : u - 200 + 200 = u := by omega
  rw [heq] at hall
  dsimp only [okU] at hall
  rw [if_neg hnot] at hall
  exact of_decide_eq_true hall

private lemma ratio_pow_less :
    8194 ^ (18 * 15601) < 2 ^ 63 * 8193 ^ (18 * 15601) := by
  have hlog_le : Real.log ((8194 : ℝ) / 8193) ≤ 1 / 8193 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (8194 : ℝ) / 8193 by norm_num)
    have heq : (8194 : ℝ) / 8193 - 1 = 1 / 8193 := by norm_num
    linarith
  have hpos : (0 : ℝ) < ((8194 : ℝ) / 8193) ^ (18 * 15601) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ 63 := by positivity
  have hlt : Real.log (((8194 : ℝ) / 8193) ^ (18 * 15601)) <
      Real.log ((2 : ℝ) ^ 63) := by
    rw [Real.log_pow, Real.log_pow]
    have hbound : (18 * 15601 : ℝ) * Real.log ((8194 : ℝ) / 8193) ≤
        (18 * 15601 : ℝ) * (1 / 8193) := by
      gcongr
    have hnum : (18 * 15601 : ℝ) * (1 / 8193) <
        63 * Real.log 2 := by
      have h0 : (18 * 15601 : ℝ) * (1 / 8193) < 63 * 0.6931471803 := by norm_num
      have h1 := Real.log_two_gt_d9
      linarith
    linarith
  have hreal : ((8194 : ℝ) / 8193) ^ (18 * 15601) < (2 : ℝ) ^ 63 :=
    (Real.log_lt_log_iff hpos hpos2).mp hlt
  have hreal' : (8194 : ℝ) ^ (18 * 15601) <
      (2 : ℝ) ^ 63 * (8193 : ℝ) ^ (18 * 15601) := by
    rw [div_pow] at hreal
    have hden : (0 : ℝ) < (8193 : ℝ) ^ (18 * 15601) := by positivity
    exact (div_lt_iff₀ hden).mp hreal
  exact_mod_cast hreal'

private lemma cert_bounds (u : ℕ) (hlo : 200 ≤ u) (hhi : u ≤ 4960)
    (hnot : u ∉ hits) :
    2 ^ (1054 * u / 665) < 3 ^ u ∧
    3 ^ u < 2 ^ (1054 * u / 665 + 1) ∧
    3 ^ u * 8194 ^ 18 < 2 ^ (1054 * u / 665 + 1) * 8193 ^ 18 := by
  have hcert := cert_lookup u hlo hhi hnot
  let c := 1054 * u / 665 + 1
  have hlow : 2 ^ (1054 * u / 665) < 3 ^ u := by
    let d := 1054 * u / 665
    have hdivle : d * 665 ≤ 1054 * u := Nat.div_mul_le_self _ _
    have hp1 : 2 ^ (d * 665) ≤ 2 ^ (1054 * u) :=
      Nat.pow_le_pow_right (by decide) hdivle
    have hbase := Nat.pow_lt_pow_left pow_lower (by omega : u ≠ 0)
    have hp2 : 2 ^ (1054 * u) < 3 ^ (665 * u) := by
      rw [pow_mul, pow_mul]
      exact hbase
    have hmid : (2 ^ d) ^ 665 < (3 ^ u) ^ 665 := by
      calc
        (2 ^ d) ^ 665 = 2 ^ (d * 665) := by rw [pow_mul]
        _ ≤ 2 ^ (1054 * u) := hp1
        _ < 3 ^ (665 * u) := hp2
        _ = (3 ^ u) ^ 665 := by rw [Nat.mul_comm 665 u, pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by omega : 665 ≠ 0)).mp hmid
  have hhigh : 3 ^ u < 2 ^ c := by
    have hbase := Nat.pow_lt_pow_left pow_upper (by omega : u ≠ 0)
    have hraise : 3 ^ (15601 * u) < 2 ^ (24727 * u) := by
      rw [pow_mul, pow_mul]
      exact hbase
    have hlin : 24727 * u < c * 15601 := by
      have := hcert.1
      dsimp only [c]
      omega
    have hpow : 2 ^ (24727 * u) < 2 ^ (c * 15601) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) hlin
    have hmid : (3 ^ u) ^ 15601 < (2 ^ c) ^ 15601 := by
      calc
        (3 ^ u) ^ 15601 = 3 ^ (u * 15601) := by rw [pow_mul]
        _ = 3 ^ (15601 * u) := by rw [Nat.mul_comm]
        _ < 2 ^ (24727 * u) := hraise
        _ < 2 ^ (c * 15601) := hpow
        _ = (2 ^ c) ^ 15601 := by rw [pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by omega : 15601 ≠ 0)).mp hmid
  have hbig : 3 ^ u * 8194 ^ 18 < 2 ^ c * 8193 ^ 18 := by
    have hbase := Nat.pow_lt_pow_left pow_upper (by omega : u ≠ 0)
    have hraise : 3 ^ (15601 * u) < 2 ^ (24727 * u) := by
      rw [pow_mul, pow_mul]
      exact hbase
    have hreal := ratio_pow_less
    have hprod1 : 3 ^ (15601 * u) * 8194 ^ (18 * 15601) <
        2 ^ (24727 * u) * 8194 ^ (18 * 15601) :=
      Nat.mul_lt_mul_of_pos_right hraise (by positivity : 0 < 8194 ^ (18 * 15601))
    have hprod2 : 2 ^ (24727 * u) * 8194 ^ (18 * 15601) <
        2 ^ (24727 * u) * (2 ^ 63 * 8193 ^ (18 * 15601)) :=
      Nat.mul_lt_mul_of_pos_left hreal (by positivity : 0 < 2 ^ (24727 * u))
    have hprod := lt_trans hprod1 hprod2
    have hlin : 24727 * u + 63 ≤ c * 15601 := by
      have := hcert.2
      dsimp only [c]
      omega
    have hbound : 2 ^ (24727 * u) * (2 ^ 63 * 8193 ^ (18 * 15601)) ≤
        2 ^ (c * 15601) * 8193 ^ (18 * 15601) := by
      calc
        2 ^ (24727 * u) * (2 ^ 63 * 8193 ^ (18 * 15601))
            = (2 ^ (24727 * u) * 2 ^ 63) * 8193 ^ (18 * 15601) := by rw [mul_assoc]
        _ = 2 ^ (24727 * u + 63) * 8193 ^ (18 * 15601) := by rw [← pow_add]
        _ ≤ 2 ^ (c * 15601) * 8193 ^ (18 * 15601) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlin)
    have hchainpow := lt_of_lt_of_le hprod hbound
    have hmid : (3 ^ u * 8194 ^ 18) ^ 15601 <
        (2 ^ c * 8193 ^ 18) ^ 15601 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [Nat.mul_comm 15601 u] at hchainpow
      exact hchainpow
    exact (Nat.pow_lt_pow_iff_left (by omega : 15601 ≠ 0)).mp hmid
  exact ⟨hlow, hhigh, hbig⟩

private lemma short_cycle_contra {T : ℕ → ℕ}
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n k : ℕ) (hn8 : 8192 < n) (hn4 : n % 4 = 3) (hk : 0 < k)
    (hmin : ∀ i, n ≤ T^[i] n) (hfix : T^[k] n = n) :
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → 2 ≤ m → m ≤ 18 → s ≤ 4960 → s ∉ hits → False := by
  intro s m hs hlt hm2 hm18 hupper hnot
  have hbound := cycle_minima_bound hT hn4 hk hmin hfix
  change 2 ^ k * n ^ m < 3 ^ s * (n + 1) ^ m at hbound
  have hnge : 8193 ≤ n := by omega
  have hbase : (n + 1) * 8193 ≤ n * 8194 := by
    calc
      (n + 1) * 8193 = n * 8193 + 8193 := by ring
      _ ≤ n * 8193 + n := Nat.add_le_add_left hnge _
      _ = n * 8194 := by ring
  have hpowle : (n + 1) ^ m * 8193 ^ 18 ≤ n ^ m * 8194 ^ 18 := by
    have h1 : (n + 1) ^ m * 8193 ^ m ≤ n ^ m * 8194 ^ m := by
      have hp := Nat.pow_le_pow_left hbase m
      simpa [mul_pow, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hp
    have hsplit : 8193 ^ 18 = 8193 ^ m * 8193 ^ (18 - m) := by
      rw [← pow_add]
      congr 1
      omega
    have h3 : 8193 ^ (18 - m) ≤ 8194 ^ (18 - m) :=
      Nat.pow_le_pow_left (by decide) (18 - m)
    calc
      (n + 1) ^ m * 8193 ^ 18
          = (n + 1) ^ m * (8193 ^ m * 8193 ^ (18 - m)) := by rw [hsplit]
      _ = ((n + 1) ^ m * 8193 ^ m) * 8193 ^ (18 - m) := by ring
      _ ≤ (n ^ m * 8194 ^ m) * 8194 ^ (18 - m) := Nat.mul_le_mul h1 h3
      _ = n ^ m * (8194 ^ m * 8194 ^ (18 - m)) := by ring
      _ = n ^ m * 8194 ^ 18 := by
            congr 1
            rw [← pow_add]
            congr 1
            omega
  have hscaled0 : (2 ^ k * 8193 ^ 18) * n ^ m <
      (3 ^ s * 8194 ^ 18) * n ^ m := by
    calc
      (2 ^ k * 8193 ^ 18) * n ^ m
          = (2 ^ k * n ^ m) * 8193 ^ 18 := by ring
      _ < (3 ^ s * (n + 1) ^ m) * 8193 ^ 18 :=
            Nat.mul_lt_mul_of_pos_right hbound (pow_pos (by decide) 18)
      _ = 3 ^ s * ((n + 1) ^ m * 8193 ^ 18) := by ring
      _ ≤ 3 ^ s * (n ^ m * 8194 ^ 18) := Nat.mul_le_mul_left _ hpowle
      _ = (3 ^ s * 8194 ^ 18) * n ^ m := by ring
  have hscaled0' : n ^ m * (2 ^ k * 8193 ^ 18) <
      n ^ m * (3 ^ s * 8194 ^ 18) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hscaled0
  have hscaled : 2 ^ k * 8193 ^ 18 < 3 ^ s * 8194 ^ 18 :=
    Nat.lt_of_mul_lt_mul_left hscaled0'
  obtain ⟨hlow, hhigh, hbig⟩ := cert_bounds s hs hupper hnot
  let c := 1054 * s / 665 + 1
  have hcge : c ≤ k := by
    by_contra hbad
    have hkle : k ≤ 1054 * s / 665 := by
      dsimp only [c] at hbad
      omega
    have hpowle2 : 2 ^ k ≤ 2 ^ (1054 * s / 665) :=
      Nat.pow_le_pow_right (by decide) hkle
    have hlt' : 2 ^ k < 3 ^ s := lt_of_le_of_lt hpowle2 hlow
    exact lt_asymm hlt hlt'
  have hbig' : 3 ^ s * 8194 ^ 18 < 2 ^ k * 8193 ^ 18 := by
    have hpow2 : 2 ^ c ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hcge
    have hmul : 2 ^ c * 8193 ^ 18 ≤ 2 ^ k * 8193 ^ 18 :=
      Nat.mul_le_mul_right _ hpow2
    exact lt_of_lt_of_le hbig hmul
  exact lt_asymm hscaled hbig'

def H1 : Prop :=
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 → 0 < k →
    (∀ i : ℕ, n ≤ step^[i] n) → Set.InjOn (fun i => step^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => step^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => step^[i] n % 2 = 0 ∧ step^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    2 ≤ m → m ≤ 18 → s ∈ hits → step^[k] n ≠ n

def H2 : Prop :=
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 → 0 < k →
    (∀ i : ℕ, n ≤ step^[i] n) → Set.InjOn (fun i => step^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => step^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => step^[i] n % 2 = 0 ∧ step^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    2 ≤ m → m ≤ 18 → 4961 ≤ s → step^[k] n ≠ n

theorem main :
    H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n k hn8 hn4 hn3 hk hmin hinj s m hs hlt sixth hm2 hm18
  have hT : ∀ v, step v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 :=
    fun _ => rfl
  by_cases hfix : step^[k] n = n
  · exfalso
    by_cases hmem : s ∈ hits
    · exact h1 n k hn8 hn4 hn3 hk hmin hinj hs hlt sixth hm2 hm18 hmem hfix
    · by_cases hle : s ≤ 4960
      · exact short_cycle_contra (T := step) hT n k hn8 hn4 hk hmin hfix
          hs hlt hm2 hm18 hle hmem
      · have hs4961 : 4961 ≤ s := by omega
        exact h2 n k hn8 hn4 hn3 hk hmin hinj hs hlt sixth hm2 hm18 hs4961 hfix
  · exact hfix

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1
