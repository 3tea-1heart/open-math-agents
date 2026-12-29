import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Shrink the cycle queue `4961 ≤ s` using the odd-run growth along the
trajectory together with the relative power gap and the cycle product identity.
The two remaining hypotheses are the relative power gap and the finite range
`s < 2^23`. -/

-- Reduction Erdos1135.erdos_1135.R2.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos1135.erdos_1135.R2.H2.R1.H2.R1.H1.R1.H2

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Finset Function

open OMA.R_Erdos1135_erdos_1135_R2 (product_identity shortcut_rec shortcut_positive)
open OMA.R_Erdos1135_erdos_1135_R2_H2_R1 (cycle_last_even)

private def step (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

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

private def startSet (x : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (range k).filter fun i => x i % 2 = 1 ∧ (i = 0 ∨ x (i - 1) % 2 = 0)

private noncomputable def runLen (x : ℕ → ℕ) (k i : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ j, 0 < j ∧ i + j < k ∧ x (i + j) % 2 = 0 then Nat.find h else 0

private noncomputable def nextJump (x : ℕ → ℕ) (k i : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ j, runLen x k i < j ∧ i + j ≤ k ∧ x (i + j) % 2 = 1 then
      Nat.find h
    else 0

private noncomputable def orbitPos (x : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => orbitPos x k t + nextJump x k (orbitPos x k t)

private lemma runLen_eq_find (x : ℕ → ℕ) (k i : ℕ)
    (h : ∃ j, 0 < j ∧ i + j < k ∧ x (i + j) % 2 = 0) :
    runLen x k i = Nat.find h := by
  dsimp only [runLen]
  rw [dif_pos h]

private lemma runLen_exists (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hiM : i ∈ startSet x k) :
    ∃ j, 0 < j ∧ i + j < k ∧ x (i + j) % 2 = 0 := by
  have hi := mem_filter.mp hiM
  have hik : i < k := mem_range.mp hi.1
  have hio : x i % 2 = 1 := hi.2.1
  have hine : i < k - 1 := by
    by_contra hnot
    have hle : k - 1 ≤ i := by omega
    have heq : i = k - 1 := by omega
    rw [heq] at hio
    omega
  refine ⟨k - 1 - i, by omega, by omega, ?_⟩
  have hidx : i + (k - 1 - i) = k - 1 := by omega
  rw [hidx]
  exact hlast

private lemma runLen_spec (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hiM : i ∈ startSet x k) :
    0 < runLen x k i ∧ i + runLen x k i < k ∧ x (i + runLen x k i) % 2 = 0 := by
  have hex := runLen_exists x hlast hiM
  rw [runLen_eq_find x k i hex]
  exact Nat.find_spec hex

private lemma runLen_odd (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hiM : i ∈ startSet x k) {j : ℕ}
    (hj0 : 0 < j) (hjlt : j < runLen x k i) : x (i + j) % 2 = 1 := by
  have hex := runLen_exists x hlast hiM
  have heq := runLen_eq_find x k i hex
  rw [heq] at hjlt
  by_contra hodd
  have hmod : x (i + j) % 2 = 0 := by
    have := Nat.mod_lt (x (i + j)) (by decide : 0 < 2)
    omega
  have hrlt := (runLen_spec x hlast hiM).2.1
  exact Nat.find_min hex hjlt ⟨hj0, by omega, hmod⟩

private lemma nextJump_exists (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1) (hiM : i ∈ startSet x k) :
    ∃ j, runLen x k i < j ∧ i + j ≤ k ∧ x (i + j) % 2 = 1 := by
  have hspec := runLen_spec x hlast hiM
  refine ⟨k - i, by omega, by omega, ?_⟩
  have hidx : i + (k - i) = k := by omega
  rw [hidx]
  exact hxk

private lemma nextJump_eq_find (x : ℕ → ℕ) (k i : ℕ)
    (h : ∃ j, runLen x k i < j ∧ i + j ≤ k ∧ x (i + j) % 2 = 1) :
    nextJump x k i = Nat.find h := by
  dsimp only [nextJump]
  rw [dif_pos h]

private lemma nextJump_spec (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1) (hiM : i ∈ startSet x k) :
    runLen x k i < nextJump x k i ∧ i + nextJump x k i ≤ k ∧
      x (i + nextJump x k i) % 2 = 1 := by
  have hex := nextJump_exists x hlast hxk hiM
  rw [nextJump_eq_find x k i hex]
  exact Nat.find_spec hex

private lemma nextJump_min (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1) (hiM : i ∈ startSet x k)
    {j : ℕ} (hj1 : runLen x k i < j) (hj2 : i + j ≤ k)
    (hj3 : x (i + j) % 2 = 1) : nextJump x k i ≤ j := by
  have hex := nextJump_exists x hlast hxk hiM
  rw [nextJump_eq_find x k i hex]
  exact Nat.find_min' hex ⟨hj1, hj2, hj3⟩

private lemma nextJump_between_even (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1) (hiM : i ∈ startSet x k)
    (s : ℕ) (hs1 : i + runLen x k i ≤ s) (hs2 : s < i + nextJump x k i) :
    x s % 2 = 0 := by
  have hR := runLen_spec x hlast hiM
  have hJ := nextJump_spec x hlast hxk hiM
  have hsix : s = i + (s - i) := by omega
  by_contra hne
  have hodd : x s % 2 = 1 := by
    have := Nat.mod_lt (x s) (by decide : 0 < 2)
    omega
  have hneend : s ≠ i + runLen x k i := by
    intro heq
    rw [heq] at hodd
    omega
  have hlt : runLen x k i < s - i := by omega
  have hle : i + (s - i) ≤ k := by omega
  have hodd' : x (i + (s - i)) % 2 = 1 := by rwa [← hsix]
  have := nextJump_min x hlast hxk hiM hlt hle hodd'
  omega

private lemma nextJump_halves (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1) (hiM : i ∈ startSet x k)
    (hstep2 : ∀ t, 2 * x (t + 1) =
      if x t % 2 = 1 then 3 * x t + 1 else x t) :
    2 * x (i + nextJump x k i) ≤ x (i + runLen x k i) := by
  set r := runLen x k i
  set j := nextJump x k i
  have hR := runLen_spec x hlast hiM
  have hJ := nextJump_spec x hlast hxk hiM
  have hbetween : ∀ s, i + runLen x k i ≤ s → s < i + nextJump x k i →
      x s % 2 = 0 := fun s => nextJump_between_even x hlast hxk hiM s
  have hpow : ∀ t, t ≤ j - r → 2 ^ t * x (i + r + t) = x (i + r) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have htle : t ≤ j - r := by omega
      have hprev := ih htle
      have heven : x (i + r + t) % 2 = 0 := by
        apply hbetween
        · omega
        · have : t < j - r := by omega
          omega
      have hs := hstep2 (i + r + t)
      have hnot : x (i + r + t) % 2 ≠ 1 := by omega
      rw [if_neg hnot] at hs
      have hidx : i + r + (t + 1) = (i + r + t) + 1 := by omega
      calc
        2 ^ (t + 1) * x (i + r + (t + 1))
            = 2 ^ t * (2 * x ((i + r + t) + 1)) := by rw [pow_succ, hidx]; ring
        _ = 2 ^ t * x (i + r + t) := by rw [hs]
        _ = x (i + r) := hprev
  have h2le : 2 ≤ 2 ^ (j - r) := by
    have hpos : 1 ≤ j - r := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j - r) := Nat.pow_le_pow_right (by decide : 0 < 2) hpos
  have hfin := hpow (j - r) le_rfl
  have hidx : i + r + (j - r) = i + j := by omega
  rw [hidx] at hfin
  calc
    2 * x (i + j) ≤ 2 ^ (j - r) * x (i + j) :=
      Nat.mul_le_mul_right _ h2le
    _ = x (i + r) := hfin

private lemma orbit_min_next (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1)
    (hiM : i ∈ startSet x k) (j : ℕ) (hjM : j ∈ startSet x k) (hij : i < j) :
    i + nextJump x k i ≤ j := by
  have hR := runLen_spec x hlast hiM
  have hj' := mem_filter.mp hjM
  have hjltk : j < k := mem_range.mp hj'.1
  have hRlt : i + runLen x k i < j := by
    by_contra hnot
    have hle : j ≤ i + runLen x k i := by omega
    have hne : j ≠ i + runLen x k i := by
      intro heq
      have hz := hR.2.2
      rw [← heq] at hz
      omega
    have hlt : j < i + runLen x k i := by omega
    have hpos : 0 < j - i := by omega
    have hd : j - i < runLen x k i := by omega
    have hprev := runLen_odd x hlast hiM hpos hd
    have hidx : i + (j - i) = j := by omega
    rw [hidx] at hprev
    rcases hj'.2.2 with hj0 | heven
    · omega
    · have hjprev_odd : x (j - 1) % 2 = 1 := by
        by_cases hjeq : j = i + 1
        · rw [hjeq]
          have hidx : i + 1 - 1 = i := by omega
          rw [hidx]
          exact (mem_filter.mp hiM).2.1
        · have hpos' : 0 < j - 1 - i := by omega
          have hlt' : j - 1 - i < runLen x k i := by omega
          have h := runLen_odd x hlast hiM hpos' hlt'
          have hidx : i + (j - 1 - i) = j - 1 := by omega
          rwa [hidx] at h
      omega
  have hspec : runLen x k i < j - i ∧ i + (j - i) ≤ k ∧ x (i + (j - i)) % 2 = 1 := by
    refine ⟨by omega, by omega, ?_⟩
    have hidx : i + (j - i) = j := by omega
    rw [hidx]
    exact hj'.2.1
  have := nextJump_min x hlast hxk hiM hspec.1 hspec.2.1 hspec.2.2
  omega

private lemma orbit_pos_step (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1) (hiM : i ∈ startSet x k) :
    i < i + nextJump x k i ∧ i + nextJump x k i ≤ k ∧
      (i + nextJump x k i < k → i + nextJump x k i ∈ startSet x k) := by
  have hR := runLen_spec x hlast hiM
  have hJ := nextJump_spec x hlast hxk hiM
  refine ⟨by omega, hJ.2.1, ?_⟩
  intro hqk
  have hqodd := hJ.2.2
  have hqpos : 0 < i + nextJump x k i := by omega
  rw [startSet, mem_filter]
  refine ⟨mem_range.mpr hqk, hqodd, Or.inr ?_⟩
  have hidx : (i + nextJump x k i) - 1 = i + (nextJump x k i - 1) := by omega
  rw [hidx]
  by_cases hjeq : nextJump x k i - 1 = runLen x k i
  · rw [hjeq]
    exact hR.2.2
  · have hjgt : runLen x k i < nextJump x k i - 1 := by omega
    by_contra hne
    have hmod : x (i + (nextJump x k i - 1)) % 2 = 1 := by
      have := Nat.mod_lt (x (i + (nextJump x k i - 1))) (by decide : 0 < 2)
      omega
    have hle := nextJump_min x hlast hxk hiM hjgt (by omega) hmod
    omega

private lemma orbit_enum (x : ℕ → ℕ) {k m : ℕ} (hk : 0 < k)
    (hx0 : x 0 % 2 = 1) (hxk : x k % 2 = 1) (hlast : x (k - 1) % 2 = 0)
    (hcard : (startSet x k).card = m) :
    (∀ t < m, orbitPos x k t < k ∧ orbitPos x k t ∈ startSet x k) ∧
      orbitPos x k m = k ∧
      Set.InjOn (orbitPos x k) (Set.Iio m) := by
  classical
  let p := orbitPos x k
  have hmain : ∀ t ≤ m,
      (t < m → p t < k ∧ p t ∈ startSet x k) ∧
      (p t < k → p t ∈ startSet x k) ∧
      p t ≤ k ∧
      (∀ s < t, p s ∈ startSet x k) ∧
      (∀ s u, s < u → u < t → p s < p u) ∧
      (∀ s < t, p s < p t) ∧
      (p t = k → t = m) ∧
      (∀ j ∈ startSet x k, j ≤ p t → ∃ s ≤ t, p s = j) := by
    intro t ht
    induction t with
    | zero =>
      have h0M : 0 ∈ startSet x k := by
        rw [startSet, mem_filter]
        exact ⟨mem_range.mpr hk, hx0, Or.inl rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        exact ⟨hk, h0M⟩
      · intro _
        exact h0M
      · show p 0 ≤ k
        simp [p, orbitPos]
      · intro s hs
        omega
      · intro s u hs hu
        omega
      · intro s hs
        omega
      · intro heq
        have hp0 : p 0 = 0 := rfl
        omega
      · intro j hj hjle
        have hp0 : p 0 = 0 := rfl
        have hj0 : j = 0 := by omega
        exact ⟨0, le_rfl, by simp [p, orbitPos, hj0]⟩
    | succ t ih =>
      have htm : t < m := by omega
      have ihp := ih (by omega)
      obtain ⟨ih_ltm, ih_mem, ih_le, ih_prevM, ih_mono, ih_inc, ih_kimp, ih_Q⟩ := ihp
      obtain ⟨hptk, hptM⟩ := ih_ltm htm
      have hstep := orbit_pos_step x hlast hxk hptM
      let q := p t + nextJump x k (p t)
      have hpq : p (t + 1) = q := rfl
      obtain ⟨hpt_lt_q, hq_le_k, hq_mem⟩ := hstep
      have hq_imp : q = k → t + 1 = m := by
        intro hqk
        have hsub1 : (range (t + 1)).image p ⊆ startSet x k := by
          intro j hj
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
          have hsu : s < t + 1 := mem_range.mp hs
          rcases lt_or_eq_of_le (by omega : s ≤ t) with hslt | hseq
          · exact ih_prevM s (by omega)
          · rw [hseq]
            exact hptM
        have hsub2 : startSet x k ⊆ (range (t + 1)).image p := by
          intro j hj
          have hjltk : j < k := mem_range.mp (mem_filter.mp hj).1
          have hjq : j ≤ q := by
            rw [hqk]
            omega
          rcases le_or_gt j (p t) with hjle | hjgt
          · obtain ⟨s, hsle, hseq⟩ := ih_Q j hj hjle
            exact mem_image.mpr ⟨s, mem_range.mpr (by omega), hseq⟩
          · have := orbit_min_next x hlast hxk hptM j hj hjgt
            have hqj : q ≤ j := by simpa [q] using this
            have hjeq : j = q := by omega
            exact mem_image.mpr ⟨t + 1, mem_range.mpr (by omega),
              by rw [hpq, hjeq]⟩
        have heqset : (range (t + 1)).image p = startSet x k :=
          Subset.antisymm hsub1 hsub2
        have hinj : Set.InjOn p ((range (t + 1) : Finset ℕ) : Set ℕ) := by
          intro a ha b hb hab
          have ha' : a < t + 1 := mem_range.mp ha
          have hb' : b < t + 1 := mem_range.mp hb
          rcases lt_trichotomy a b with hlt | hEq | hgt
          · rcases lt_or_eq_of_le (by omega : b ≤ t) with hblt | hbeq
            · have hmono := ih_mono a b hlt hblt
              omega
            · rw [hbeq] at hab
              have hinc := ih_inc a (by omega)
              omega
          · exact hEq
          · rcases lt_or_eq_of_le (by omega : a ≤ t) with halt | haeq
            · have hmono := ih_mono b a hgt halt
              omega
            · rw [haeq] at hab
              have hinc := ih_inc b (by omega)
              omega
        have hcardimg := Finset.card_image_of_injOn hinj
        rw [heqset, Finset.card_range] at hcardimg
        rw [hcard] at hcardimg
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hq_imp, ?_⟩
      · intro ht1m
        have hqk : q < k := by
          by_contra hnot
          have hqeq : q = k := by omega
          have := hq_imp hqeq
          omega
        exact ⟨by simpa [hpq] using hqk,
          by simpa [hpq] using hq_mem hqk⟩
      · intro hqk
        simpa [hpq] using hq_mem hqk
      · simpa [hpq] using hq_le_k
      · intro s hs
        have hsu : s < t + 1 := hs
        rcases lt_or_eq_of_le (by omega : s ≤ t) with hslt | hseq
        · exact ih_prevM s (by omega)
        · rw [hseq]
          exact hptM
      · intro s u hsu hu
        have hu' : u ≤ t := by omega
        rcases lt_or_eq_of_le hu' with hult | hueq
        · exact ih_mono s u hsu hult
        · rw [hueq]
          exact ih_inc s (by omega)
      · intro s hs
        have hsu : s < t + 1 := hs
        rcases lt_or_eq_of_le (by omega : s ≤ t) with hslt | hseq
        · have h1 : p s < p t := ih_inc s (by omega)
          have h2 : p t < p (t + 1) := by rw [hpq]; exact hpt_lt_q
          linarith
        · rw [hseq]
          rw [hpq]
          exact hpt_lt_q
      · intro j hj hjle
        have hjle' : j ≤ q := by simpa [hpq] using hjle
        rcases le_or_gt j (p t) with hjlept | hjgt
        · obtain ⟨s, hsle, hseq⟩ := ih_Q j hj hjlept
          exact ⟨s, by omega, hseq⟩
        · have hle : q ≤ j := by
            have := orbit_min_next x hlast hxk hptM j hj hjgt
            simpa [q] using this
          have hjeq : j = q := by omega
          exact ⟨t + 1, le_rfl, by rw [hpq, hjeq]⟩
  have hm := hmain m le_rfl
  obtain ⟨hm_lt, hm_mem, hm_le, hm_prevM, hm_mono, hm_inc, _, hm_Q⟩ := hm
  have hpm_le : p m ≤ k := hm_le
  have hpm_not_lt : ¬ p m < k := by
    intro hlt
    have hmem : p m ∈ startSet x k := hm_mem hlt
    have hsub : (range (m + 1)).image p ⊆ startSet x k := by
      intro j hj
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
      have hsu : s < m + 1 := mem_range.mp hs
      rcases lt_or_eq_of_le (by omega : s ≤ m) with hslt | hseq
      · exact hm_prevM s hslt
      · rw [hseq]
        exact hmem
    have hinjall : Set.InjOn p ((range (m + 1) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < m + 1 := mem_range.mp ha
      have hb' : b < m + 1 := mem_range.mp hb
      rcases lt_trichotomy a b with hltab | heqab | hgtab
      · rcases lt_or_eq_of_le (by omega : b ≤ m) with hbm | hbeq
        · have hmono := hm_mono a b hltab hbm
          omega
        · rw [hbeq] at hab
          have hinc := hm_inc a (by omega)
          omega
      · exact heqab
      · rcases lt_or_eq_of_le (by omega : a ≤ m) with ham | haeq
        · have hmono := hm_mono b a hgtab ham
          omega
        · rw [haeq] at hab
          have hinc := hm_inc b (by omega)
          omega
    have hcardimg := Finset.card_image_of_injOn hinjall
    have hcardle := Finset.card_le_card hsub
    rw [hcardimg, Finset.card_range, hcard] at hcardle
    omega
  have hpm : p m = k := by omega
  refine ⟨?_, hpm, ?_⟩
  · intro t ht
    exact (hmain t (by omega)).1 ht
  · intro a ha b hb hab
    have ha' : a < m := ha
    have hb' : b < m := hb
    change p a = p b at hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have := hm_mono a b hlt hb'
      omega
    · exact heq
    · have := hm_mono b a hgt ha'
      omega

private lemma sum_runLen_eq_odd_card (x : ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (hx0 : x 0 % 2 = 1) (hxk : x k % 2 = 1) (hlast : x (k - 1) % 2 = 0) :
    ∑ i ∈ startSet x k, runLen x k i =
      ((range k).filter fun i => x i % 2 = 1).card := by
  classical
  let U := (range k).filter fun i => x i % 2 = 1
  let M := startSet x k
  let r := runLen x k
  have hr_spec : ∀ i ∈ M, 0 < r i ∧ i + r i < k ∧ x (i + r i) % 2 = 0 := by
    intro i hi
    exact runLen_spec x hlast hi
  have hr_pos : ∀ i (hi : i ∈ M), 0 < r i := fun i hi => (hr_spec i hi).1
  have hr_lt : ∀ i (hi : i ∈ M), i + r i < k := fun i hi => (hr_spec i hi).2.1
  have hr_even : ∀ i (hi : i ∈ M), x (i + r i) % 2 = 0 := fun i hi => (hr_spec i hi).2.2
  have hr_odd : ∀ i (hi : i ∈ M), ∀ j, 0 < j → j < r i → x (i + j) % 2 = 1 := by
    intro i hi j hj0 hjlt
    exact runLen_odd x hlast hi hj0 hjlt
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
  have hcardC : ∀ i, (C i).card = r i := by
    intro i
    simp [C]
  have hsum : ∑ i ∈ M, r i = U.card := by
    have hc := Finset.card_biUnion (s := M) (t := C) hdisj
    rw [← hUeq] at hc
    rw [hc]
    exact Finset.sum_congr rfl (fun i _ => (hcardC i).symm)
  exact hsum

private lemma runLen_le_log2 (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hiM : i ∈ startSet x k)
    (hrec : ∀ t, x t % 2 = 1 → 2 * x (t + 1) = 3 * x t + 1) :
    (runLen x k i : ℝ) ≤ Real.log ((x i : ℝ) + 1) / Real.log 2 := by
  have hR := runLen_spec x hlast hiM
  have hodd : ∀ j, j < runLen x k i → x (i + j) % 2 = 1 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst j
      simpa using (mem_filter.mp hiM).2.1
    · exact runLen_odd x hlast hiM hjpos hj
  have hform := odd_run_formula hrec hodd
  have hform' : 2 ^ runLen x k i * (x (i + runLen x k i) + 1) =
      3 ^ runLen x k i * (x i + 1) := by
    calc
      2 ^ runLen x k i * (x (i + runLen x k i) + 1)
          = 2 ^ runLen x k i * x (i + runLen x k i) + 2 ^ runLen x k i := by ring
      _ = 3 ^ runLen x k i * (x i + 1) := hform
  have hdvd3 : 2 ^ runLen x k i ∣ 3 ^ runLen x k i * (x i + 1) :=
    ⟨x (i + runLen x k i) + 1, hform'.symm⟩
  have hcop : (2 ^ runLen x k i).Coprime (3 ^ runLen x k i) :=
    ((by decide : (2 : ℕ).Coprime 3).pow_left (runLen x k i)).pow_right (runLen x k i)
  have hdiv : 2 ^ runLen x k i ∣ x i + 1 := hcop.dvd_of_dvd_mul_left hdvd3
  have hle : 2 ^ runLen x k i ≤ x i + 1 :=
    Nat.le_of_dvd (Nat.succ_pos (x i)) hdiv
  have hLpos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le : Real.log ((2 : ℝ) ^ runLen x k i) ≤ Real.log ((x i : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hle
  rw [Real.log_pow] at hlog_le
  have hmul : (runLen x k i : ℝ) * Real.log 2 ≤ Real.log ((x i : ℝ) + 1) := by
    simpa using hlog_le
  rw [le_div_iff₀ hLpos]
  exact hmul

private lemma hercher_next_log (x : ℕ → ℕ) {k i : ℕ}
    (hlast : x (k - 1) % 2 = 0) (hxk : x k % 2 = 1) (hiM : i ∈ startSet x k)
    (hrec : ∀ t, x t % 2 = 1 → 2 * x (t + 1) = 3 * x t + 1)
    (hstep2 : ∀ t, 2 * x (t + 1) =
      if x t % 2 = 1 then 3 * x t + 1 else x t) :
    Real.log ((x (i + nextJump x k i) : ℝ) + 1) / Real.log 2 ≤
      (Real.log 3 / Real.log 2) *
        (Real.log ((x i : ℝ) + 1) / Real.log 2) := by
  let r := runLen x k i
  let q := i + nextJump x k i
  have hR := runLen_spec x hlast hiM
  have hJ := nextJump_spec x hlast hxk hiM
  have hhalve := nextJump_halves x hlast hxk hiM hstep2
  have hqx : x q ≤ x (i + r) := by
    have h2 : 2 * x q ≤ x (i + r) := by simpa [q, r] using hhalve
    omega
  have hodd : ∀ j, j < r → x (i + j) % 2 = 1 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst j
      simpa using (mem_filter.mp hiM).2.1
    · exact runLen_odd x hlast hiM hjpos hj
  have hform := odd_run_formula hrec (i := i) (r := r) hodd
  have hform' : 2 ^ r * (x (i + r) + 1) = 3 ^ r * (x i + 1) := by
    calc
      2 ^ r * (x (i + r) + 1)
          = 2 ^ r * x (i + r) + 2 ^ r := by ring
      _ = 3 ^ r * (x i + 1) := hform
  have hformR0 : (2 : ℝ) ^ r * ((x (i + r) : ℝ) + 1) =
      (3 : ℝ) ^ r * ((x i : ℝ) + 1) := by
    exact_mod_cast hform'
  have hformR : (x (i + r) : ℝ) + 1 = ((3 : ℝ) / 2) ^ r * ((x i : ℝ) + 1) := by
    rw [div_pow]
    have h2ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
    field_simp [h2ne]
    linarith [hformR0]
  have hLpos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le : Real.log ((x q : ℝ) + 1) ≤ Real.log ((x (i + r) : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    have hqcast : (x q : ℝ) ≤ (x (i + r) : ℝ) := by exact_mod_cast hqx
    linarith
  have hri : (r : ℝ) ≤ Real.log ((x i : ℝ) + 1) / Real.log 2 := by
    exact runLen_le_log2 x hlast hiM hrec
  have hlog_form : Real.log ((x (i + r) : ℝ) + 1) =
      (r : ℝ) * (Real.log 3 - Real.log 2) + Real.log ((x i : ℝ) + 1) := by
    rw [hformR, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_div (by norm_num) (by norm_num)]
  have hcore : ((r : ℝ) * (Real.log 3 - Real.log 2) + Real.log ((x i : ℝ) + 1)) /
      Real.log 2 ≤
      (Real.log 3 / Real.log 2) * (Real.log ((x i : ℝ) + 1) / Real.log 2) := by
    have hrL : (r : ℝ) * Real.log 2 ≤ Real.log ((x i : ℝ) + 1) := by
      have := (le_div_iff₀ hLpos).mp hri
      simpa [mul_comm] using this
    have hnonneg : 0 ≤ Real.log 3 - Real.log 2 := by
      have h32 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    have hprod := mul_le_mul_of_nonneg_left hrL hnonneg
    rw [div_le_iff₀ hLpos]
    have hright : (Real.log 3 / Real.log 2) *
        (Real.log ((x i : ℝ) + 1) / Real.log 2) * Real.log 2 =
        Real.log 3 * Real.log ((x i : ℝ) + 1) / Real.log 2 := by
      field_simp [hLpos.ne']
    rw [hright, le_div_iff₀ hLpos]
    nlinarith [hprod]
  calc
    Real.log ((x q : ℝ) + 1) / Real.log 2
        ≤ ((r : ℝ) * (Real.log 3 - Real.log 2) + Real.log ((x i : ℝ) + 1)) /
            Real.log 2 := by
          apply div_le_div_of_nonneg_right (by linarith [hlog_le, hlog_form]) hLpos.le
    _ ≤ (Real.log 3 / Real.log 2) *
          (Real.log ((x i : ℝ) + 1) / Real.log 2) := hcore

private lemma hercher_bound (x : ℕ → ℕ) {k m : ℕ} (hk : 0 < k)
    (hx0 : x 0 % 2 = 1) (hxk : x k % 2 = 1) (hlast : x (k - 1) % 2 = 0)
    (hrec : ∀ t, x t % 2 = 1 → 2 * x (t + 1) = 3 * x t + 1)
    (hstep2 : ∀ t, 2 * x (t + 1) =
      if x t % 2 = 1 then 3 * x t + 1 else x t)
    (hm18 : m ≤ 18) (hcard : (startSet x k).card = m) :
    (((range k).filter fun i => x i % 2 = 1).card : ℝ) ≤
      8192 * (Real.log ((x 0 : ℝ) + 1) / Real.log 2) := by
  classical
  let p := orbitPos x k
  let s := ((range k).filter fun i => x i % 2 = 1).card
  let L := Real.log 2
  let δ := Real.log 3 / L
  let h : ℕ → ℝ := fun t => Real.log ((x t : ℝ) + 1) / L
  have hLpos : 0 < L := by linarith [Real.log_two_gt_d9]
  obtain ⟨horb_lt, hpm, hinj_orb⟩ := orbit_enum x hk hx0 hxk hlast hcard
  have hMcard : (startSet x k).card = m := hcard
  have hM_image : (range m).image p = startSet x k := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
      have htm : t < m := mem_range.mp ht
      exact (horb_lt t htm).2
    · rw [Finset.card_image_of_injOn]
      · rw [Finset.card_range, hMcard]
      · intro a ha b hb hab
        have ha' : a < m := mem_range.mp ha
        have hb' : b < m := mem_range.mp hb
        exact hinj_orb ha' hb' hab
  have hsum_orbit : ∑ t ∈ range m, runLen x k (p t) = s := by
    calc
      ∑ t ∈ range m, runLen x k (p t)
          = ∑ i ∈ (range m).image p, runLen x k i := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            have ha' : a < m := mem_range.mp ha
            have hb' : b < m := mem_range.mp hb
            exact hinj_orb ha' hb' hab
      _ = ∑ i ∈ startSet x k, runLen x k i := by rw [hM_image]
      _ = s := sum_runLen_eq_odd_card x hk hx0 hxk hlast
  have hstep_rec : ∀ t < m, h (p (t + 1)) ≤ δ * h (p t) := by
    intro t ht
    have hpt := horb_lt t ht
    have hq : p (t + 1) = p t + nextJump x k (p t) := rfl
    have hrecstep := hercher_next_log x hlast hxk hpt.2 hrec hstep2
    simpa [h, δ, L, hq] using hrecstep
  have hH_le : ∀ t, t ≤ m → h (p t) ≤ δ ^ t * h 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [p, orbitPos]
    | succ t ih =>
      intro ht
      have htm : t < m := by omega
      have ih' := ih (by omega)
      have hd_nonneg : 0 ≤ δ := by
        have : 0 < Real.log 3 := Real.log_pos (by norm_num)
        exact div_nonneg this.le hLpos.le
      have h1 := hstep_rec t htm
      have h2 := mul_le_mul_of_nonneg_left ih' hd_nonneg
      calc
        h (p (t + 1)) ≤ δ * h (p t) := h1
        _ ≤ δ * (δ ^ t * h 0) := h2
        _ = δ ^ (t + 1) * h 0 := by rw [pow_succ]; ring
  have hsum_run_le : ∑ t ∈ range m, (runLen x k (p t) : ℝ) ≤
      ∑ t ∈ range m, h (p t) := by
    apply Finset.sum_le_sum
    intro t ht
    have htm : t < m := mem_range.mp ht
    have hpt := horb_lt t htm
    exact runLen_le_log2 x hlast hpt.2 hrec
  have hsR : (s : ℝ) = ∑ t ∈ range m, (runLen x k (p t) : ℝ) := by
    rw [← hsum_orbit]
    push_cast
    rfl
  have hsum_h_le : ∑ t ∈ range m, h (p t) ≤
      (∑ t ∈ range m, δ ^ t) * h 0 := by
    calc
      ∑ t ∈ range m, h (p t)
          ≤ ∑ t ∈ range m, δ ^ t * h 0 := by
            apply Finset.sum_le_sum
            intro t ht
            exact hH_le t (by have := mem_range.mp ht; omega)
      _ = (∑ t ∈ range m, δ ^ t) * h 0 := by rw [Finset.sum_mul]
  have hδ32 : (3 / 2 : ℝ) < δ := by
    have hpow : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have h32 : (3 / 2 : ℝ) * L < Real.log 3 := by
      dsimp [L]
      norm_num at hlog ⊢
      linarith
    dsimp [δ]
    rw [lt_div_iff₀ hLpos]
    exact h32
  have hδ_upper : δ < 317 / 200 := by
    have hpow : (3 : ℕ) ^ 200 < 2 ^ 317 := by decide +kernel
    have hpowR : (3 : ℝ) ^ 200 < (2 : ℝ) ^ 317 := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    dsimp [δ]
    rw [div_lt_iff₀ hLpos]
    dsimp [L] at hlog ⊢
    norm_num at hlog ⊢
    nlinarith
  have hgeom_le : ∑ t ∈ range m, δ ^ t ≤ 2 * δ ^ 18 := by
    have hδne : δ ≠ 1 := by linarith
    rw [geom_sum_eq hδne m]
    have hδ1 : (1 : ℝ) < δ := by linarith
    have hpow_le : δ ^ m ≤ δ ^ 18 := pow_le_pow_right₀ hδ1.le hm18
    have hnum_nonneg : 0 ≤ δ ^ m - 1 := by
      have := pow_le_pow_right₀ hδ1.le (show 0 ≤ m by omega)
      have h1 : (1 : ℝ) ≤ δ ^ m := by
        simpa using this
      linarith
    have hden_pos : 0 < δ - 1 := by linarith
    have hden_ge : (1 / 2 : ℝ) ≤ δ - 1 := by linarith
    calc
      (δ ^ m - 1) / (δ - 1) ≤ δ ^ 18 / (δ - 1) := by
        exact (div_le_div_iff_of_pos_right hden_pos).mpr (by linarith)
      _ ≤ 2 * δ ^ 18 := by
        rw [div_le_iff₀ hden_pos]
        have hnonneg : 0 ≤ δ ^ 18 := by positivity
        nlinarith
  have hδ18_lt : δ ^ 18 < (317 / 200 : ℝ) ^ 18 := by
    have hδpos : 0 < δ := by linarith
    gcongr
  have hconst : 2 * (317 / 200 : ℝ) ^ 18 < 8192 := by norm_num
  have hgeom_const : ∑ t ∈ range m, δ ^ t < 8192 := by
    linarith
  have hh0_nonneg : 0 ≤ h 0 := by
    dsimp [h]
    apply div_nonneg
    · apply Real.log_nonneg
      have hcast : (0 : ℝ) ≤ (x 0 : ℝ) := by positivity
      linarith
    · exact hLpos.le
  calc
    (s : ℝ) = ∑ t ∈ range m, (runLen x k (p t) : ℝ) := hsR
    _ ≤ ∑ t ∈ range m, h (p t) := hsum_run_le
    _ ≤ (∑ t ∈ range m, δ ^ t) * h 0 := hsum_h_le
    _ ≤ 8192 * h 0 := by
      apply mul_le_mul_of_nonneg_right _ hh0_nonneg
      linarith
    _ = 8192 * (Real.log ((x 0 : ℝ) + 1) / Real.log 2) := by dsimp [h, L]

private lemma log_poly_bound (s : ℕ) (hs : 2 ^ 23 ≤ s) :
    Real.log ((s : ℝ) * (2 * (s : ℝ)) ^ 40 + 1) <
      (s : ℝ) * Real.log 2 / 8192 := by
  let S : ℕ := 2 ^ 23
  let L := Real.log 2
  have hLlo : 0.6931471803 < L := Real.log_two_gt_d9
  have hLhi : L < 0.6931471808 := Real.log_two_lt_d9
  have hLpos : 0 < L := by linarith
  have hsS : S ≤ s := hs
  have hsR : ((S : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsS
  have hSpos : (0 : ℝ) < (S : ℝ) := by
    dsimp [S]
    positivity
  have hS_ge1 : (1 : ℝ) ≤ (s : ℝ) := by
    have : (1 : ℝ) ≤ (S : ℝ) := by
      dsimp [S]
      norm_num
    linarith
  have hxpos : (0 : ℝ) < (s : ℝ) * (2 * (s : ℝ)) ^ 40 := by positivity
  have hxge1 : (1 : ℝ) ≤ (s : ℝ) * (2 * (s : ℝ)) ^ 40 := by
    have h2s : 2 ≤ 2 * (s : ℝ) := by linarith
    have hpow : 1 ≤ (2 * (s : ℝ)) ^ 40 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2s 40
      have h2p : (2 : ℝ) ^ 40 ≥ 1 := by norm_num
      linarith
    nlinarith
  have habs1 : (s : ℝ) * (2 * (s : ℝ)) ^ 40 + 1 ≤
      2 * ((s : ℝ) * (2 * (s : ℝ)) ^ 40) := by linarith
  have hlog1 : Real.log ((s : ℝ) * (2 * (s : ℝ)) ^ 40 + 1) ≤
      41 * L + 41 * Real.log (s : ℝ) := by
    have hle := Real.log_le_log (by linarith) habs1
    have hsne : (s : ℝ) ≠ 0 := by linarith
    have hlogX : Real.log ((s : ℝ) * (2 * (s : ℝ)) ^ 40) =
        Real.log (s : ℝ) + Real.log ((2 * (s : ℝ)) ^ 40) := by
      apply Real.log_mul hsne (by positivity)
    have hlog2s : Real.log ((2 * (s : ℝ)) ^ 40) =
        40 * (L + Real.log (s : ℝ)) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) hsne]
      dsimp [L]
    have hlogprod : Real.log (2 * ((s : ℝ) * (2 * (s : ℝ)) ^ 40)) =
        L + Real.log (s : ℝ) + 40 * (L + Real.log (s : ℝ)) := by
      rw [Real.log_mul (by norm_num) hxpos.ne', hlogX, hlog2s]
      dsimp [L]
      ring
    rw [hlogprod] at hle
    linarith
  have hlogS : Real.log ((S : ℝ)) = 23 * L := by
    have hScast : ((S : ℝ)) = (2 : ℝ) ^ 23 := by
      dsimp [S]
      norm_num
    rw [hScast, Real.log_pow]
    dsimp [L]
  have hlog_split : Real.log (s : ℝ) =
      Real.log ((S : ℝ)) + Real.log ((s : ℝ) / (S : ℝ)) := by
    have hmul : (s : ℝ) = (S : ℝ) * ((s : ℝ) / (S : ℝ)) := by
      field_simp [hSpos.ne']
    conv_lhs => rw [hmul]
    rw [Real.log_mul hSpos.ne' (by positivity)]
  have hlogquot : Real.log ((s : ℝ) / (S : ℝ)) ≤ (s : ℝ) / (S : ℝ) - 1 := by
    have hpos : (0 : ℝ) < (s : ℝ) / (S : ℝ) := by positivity
    exact Real.log_le_sub_one_of_pos hpos
  have hlog_s_le : Real.log (s : ℝ) ≤ 23 * L + ((s : ℝ) - (S : ℝ)) / (S : ℝ) := by
    rw [hlog_split, hlogS]
    have hrewrite : (s : ℝ) / (S : ℝ) - 1 = ((s : ℝ) - (S : ℝ)) / (S : ℝ) := by
      field_simp [hSpos.ne']
    linarith
  have hcoef : (41 : ℝ) / (S : ℝ) < L / 8192 := by
    have hSval : (S : ℝ) = 8388608 := by
      dsimp [S]
    rw [hSval]
    have hsmall : (41 : ℝ) / 8388608 < 0.6931471803 / 8192 := by norm_num
    have hLdiv : 0.6931471803 / 8192 < L / 8192 := by
      apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 8192)
      linarith
    linarith
  have ht_nonneg : 0 ≤ (s : ℝ) - (S : ℝ) := by linarith
  have hSlin : ((S : ℕ) : ℝ) / 8192 = 1024 := by
    dsimp [S]
    norm_num
  have hfinal_lin : 41 * L + 41 * Real.log (s : ℝ) <
      (s : ℝ) * L / 8192 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_s_le (by norm_num : (0 : ℝ) ≤ 41)
    have hleft_le : 41 * L + 41 * Real.log (s : ℝ) ≤
        984 * L + 41 * (((s : ℝ) - (S : ℝ)) / (S : ℝ)) := by
      nlinarith
    have hcoefmul : ((41 : ℝ) / (S : ℝ)) * ((s : ℝ) - (S : ℝ)) ≤
        (L / 8192) * ((s : ℝ) - (S : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoef.le ht_nonneg
    have hrewrite_left : 41 * (((s : ℝ) - (S : ℝ)) / (S : ℝ)) =
        ((41 : ℝ) / (S : ℝ)) * ((s : ℝ) - (S : ℝ)) := by
      field_simp [hSpos.ne']
    have hrewrite_right : (L / 8192) * ((s : ℝ) - (S : ℝ)) =
        ((s : ℝ) - (S : ℝ)) * L / 8192 := by ring
    have hSsplit : (s : ℝ) * L / 8192 =
        ((S : ℕ) : ℝ) * L / 8192 + ((s : ℝ) - (S : ℝ)) * L / 8192 := by
      ring
    have hSL : ((S : ℕ) : ℝ) * L / 8192 = 1024 * L := by
      have := hSlin
      field_simp [hSpos.ne'] at this ⊢
      linarith
    have h40L : 0 < 40 * L := by linarith
    rw [hrewrite_left] at hleft_le
    rw [hrewrite_right] at hcoefmul
    rw [hSsplit, hSL]
    nlinarith [hleft_le, hcoefmul, h40L]
  linarith

def H1 : Prop :=
  ∀ k s : ℕ, 2 ≤ k → s ≤ k → 3 ^ s < 2 ^ k →
    2 ^ k ≤ k ^ 40 * (2 ^ k - 3 ^ s)

def H2 : Prop :=
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 → 0 < k →
    (∀ i : ℕ, n ≤ step^[i] n) → Set.InjOn (fun i => step^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => step^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => step^[i] n % 2 = 0 ∧ step^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    2 ≤ m → m ≤ 18 → 4961 ≤ s → s < 2 ^ 23 → step^[k] n ≠ n

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro hgap hfinite n k hn8 hn4 hn3 hk hmin hinj s m hs hlt hsix hm2 hm18 hs4961
  change step^[k] n ≠ n
  change ∀ i, n ≤ step^[i] n at hmin
  by_cases hfix : step^[k] n = n
  · exfalso
    let x : ℕ → ℕ := fun i => step^[i] n
    have hx0v : x 0 = n := rfl
    have hxkv : x k = n := hfix
    have hx0odd : x 0 % 2 = 1 := by
      dsimp [x]
      have : n % 2 = 1 := by omega
      exact this
    have hxkodd : x k % 2 = 1 := by
      rw [hxkv]
      rwa [hx0v] at hx0odd
    have hnpos : 0 < n := by omega
    have hT : ∀ v, step v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 :=
      fun _ => rfl
    have hlast : x (k - 1) % 2 = 0 := by
      have h := cycle_last_even hT hnpos hk hfix hmin
      simpa [x] using h
    have hpos : ∀ i, 0 < x i := by
      intro i
      dsimp [x]
      exact shortcut_positive hT hnpos i
    have hrec : ∀ i, x i % 2 = 1 → 2 * x (i + 1) = 3 * x i + 1 := by
      intro i hi
      have h := shortcut_rec hT n i
      have hi' : step^[i] n % 2 = 1 := by simpa [x] using hi
      rw [if_pos hi'] at h
      simpa [x] using h
    have hstep2 : ∀ i, 2 * x (i + 1) =
        if x i % 2 = 1 then 3 * x i + 1 else x i := by
      intro i
      have h := shortcut_rec hT n i
      simpa [x] using h
    have hcardM : (startSet x k).card = m := by
      have h := local_minima_card x hk hx0odd hxkodd hlast
      dsimp [startSet]
      exact h
    have hs_eq : s = ((range k).filter fun i => x i % 2 = 1).card := rfl
    have hs_le_k : s ≤ k := by
      rw [show s = ((range k).filter fun i => x i % 2 = 1).card from rfl]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
    have hk2 : 2 ≤ k := by omega
    have hgapk := hgap k s hk2 hs_le_k hlt
    have hhercher := hercher_bound x hk hx0odd hxkodd hlast hrec hstep2 hm18 hcardM
    have hx0eq : (x 0 : ℝ) = (n : ℝ) := by exact_mod_cast congrArg (fun z => z) hx0v
    rw [hx0v] at hhercher
    have hs_bound : (s : ℝ) ≤ 8192 * (Real.log ((n : ℝ) + 1) / Real.log 2) :=
      hhercher
    let U := (range k).filter fun i => x i % 2 = 1
    have hUcard : U.card = s := rfl
    have hstepid := hstep2
    have hp := product_identity (x := x) (odds := fun t => (range t).filter fun i => x i % 2 = 1)
      (by intro i; simpa using hstepid i) (fun _ => rfl) k
    change (2 ^ k * x k) * (∏ i ∈ U, (3 * x i)) =
      (3 ^ U.card * x 0) * (∏ i ∈ U, (3 * x i + 1)) at hp
    have hD : ∏ i ∈ U, (3 * x i) = 3 ^ U.card * ∏ i ∈ U, x i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hD, hxkv, hx0v, hUcard] at hp
    have hnpos' : 0 < n := hnpos
    have hfac : 0 < 3 ^ s * n := Nat.mul_pos (by positivity) hnpos'
    have hbal : 2 ^ k * ∏ i ∈ U, x i = ∏ i ∈ U, (3 * x i + 1) := by
      apply Nat.eq_of_mul_eq_mul_left hfac
      calc
        (3 ^ s * n) * (2 ^ k * ∏ i ∈ U, x i)
            = (2 ^ k * n) * (3 ^ s * ∏ i ∈ U, x i) := by ring
        _ = (3 ^ s * n) * ∏ i ∈ U, (3 * x i + 1) := hp
    have hPpos : 0 < ∏ i ∈ U, x i :=
      Finset.prod_pos (fun i _ => hpos i)
    have hk_lt_2s : k < 2 * s := by
      have hprod_lt : ∏ i ∈ U, (3 * x i + 1) < ∏ i ∈ U, (4 * x i) := by
        have hUne : U.Nonempty := by
          rw [← Finset.card_pos, hUcard]
          omega
        apply Finset.prod_lt_prod_of_nonempty
        · intro i _
          have hi := hpos i
          omega
        · intro i hi
          have hiU := mem_filter.mp hi
          have hnle : n ≤ x i := hmin i
          have hxgt : 1 < x i := by omega
          nlinarith
        · exact hUne
      have hprod4 : ∏ i ∈ U, (4 * x i) = 4 ^ s * ∏ i ∈ U, x i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hUcard]
      rw [hprod4] at hprod_lt
      have h2prod : 2 ^ k * ∏ i ∈ U, x i < 4 ^ s * ∏ i ∈ U, x i := by
        rw [hbal]
        exact hprod_lt
      have h2k : 2 ^ k < 4 ^ s := Nat.lt_of_mul_lt_mul_right h2prod
      have h4 : 4 ^ s = 2 ^ (2 * s) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm]
      rw [h4] at h2k
      by_contra hnot
      have hle : 2 * s ≤ k := by omega
      have hpowle : 2 ^ (2 * s) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have hlog_upper : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ s) ≤ (s : ℝ) / (n : ℝ) := by
      have hPposR : (0 : ℝ) < ∏ i ∈ U, (x i : ℝ) := by
        apply Finset.prod_pos
        intro i _
        exact_mod_cast hpos i
      have hQcast : (∏ i ∈ U, ((3 : ℝ) * (x i : ℝ) + 1)) =
          (2 : ℝ) ^ k * ∏ i ∈ U, (x i : ℝ) := by
        have := congrArg (fun z : ℕ => (z : ℝ)) hbal
        push_cast at this
        simpa [Finset.prod_mul_distrib, mul_assoc] using this.symm
      have hratio : (2 : ℝ) ^ k / (3 : ℝ) ^ s =
          ∏ i ∈ U, (1 + 1 / (3 * (x i : ℝ))) := by
        have hden : (∏ i ∈ U, (3 * (x i : ℝ))) = (3 : ℝ) ^ s * ∏ i ∈ U, (x i : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hUcard]
        have hprod1 : (∏ i ∈ U, ((3 : ℝ) * (x i : ℝ) + 1) / (3 * (x i : ℝ))) =
            ∏ i ∈ U, (1 + 1 / (3 * (x i : ℝ))) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hxi : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hpos i
          field_simp [hxi.ne']
        rw [← hprod1, Finset.prod_div_distrib, hQcast, hden]
        field_simp [hPposR.ne', (show ((3 : ℝ) ^ s) ≠ 0 by positivity)]
      rw [hratio]
      have hlogprod : Real.log (∏ i ∈ U, (1 + 1 / (3 * (x i : ℝ)))) =
          ∑ i ∈ U, Real.log (1 + 1 / (3 * (x i : ℝ))) := by
        apply Real.log_prod
        intro i hi
        have hxi : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hpos i
        positivity
      rw [hlogprod]
      have hterm_log : ∀ i ∈ U, Real.log (1 + 1 / (3 * (x i : ℝ))) ≤
          1 / (3 * (n : ℝ)) := by
        intro i hi
        have hxi_pos : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hpos i
        have hn_le : (n : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hmin i
        have hlog_le := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x i : ℝ)) by positivity)
        have hsub : 1 + 1 / (3 * (x i : ℝ)) - 1 = 1 / (3 * (x i : ℝ)) := by ring
        rw [hsub] at hlog_le
        have hle : 1 / (3 * (x i : ℝ)) ≤ 1 / (3 * (n : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        linarith
      have hsum_le := Finset.sum_le_sum hterm_log
      have hsum_const : ∑ i ∈ U, (1 / (3 * (n : ℝ))) = (s : ℝ) * (1 / (3 * (n : ℝ))) := by
        rw [Finset.sum_const, hUcard, nsmul_eq_mul]
      rw [hsum_const] at hsum_le
      calc
        ∑ i ∈ U, Real.log (1 + 1 / (3 * (x i : ℝ)))
            ≤ (s : ℝ) * (1 / (3 * (n : ℝ))) := hsum_le
        _ ≤ (s : ℝ) / (n : ℝ) := by
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
          have hsR : (0 : ℝ) ≤ (s : ℝ) := by positivity
          have : (s : ℝ) * (1 / (3 * (n : ℝ))) = (s : ℝ) / (3 * (n : ℝ)) := by ring
          rw [this]
          apply div_le_div_of_nonneg_left hsR (by positivity) (by linarith : (n : ℝ) ≤ 3 * (n : ℝ))
    have hlog_ratio_eq : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ s) =
        (k : ℝ) * Real.log 2 - (s : ℝ) * Real.log 3 := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h3p : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
      rw [Real.log_div h2p.ne' h3p.ne', Real.log_pow, Real.log_pow]
    have hgap_eta : (1 : ℝ) / ((k : ℝ) ^ 40) ≤
        1 - (3 : ℝ) ^ s / (2 : ℝ) ^ k := by
      let eta : ℝ := 1 - (3 : ℝ) ^ s / (2 : ℝ) ^ k
      have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hcast : ((2 ^ k - 3 ^ s : ℕ) : ℝ) =
          (2 : ℝ) ^ k - (3 : ℝ) ^ s := by
        rw [Nat.cast_sub hlt.le]
        push_cast
        ring
      have hgapR : (2 : ℝ) ^ k ≤ (k : ℝ) ^ 40 *
          ((2 : ℝ) ^ k - (3 : ℝ) ^ s) := by
        have hgapR0 : ((2 ^ k : ℕ) : ℝ) ≤
            ((k ^ 40 * (2 ^ k - 3 ^ s) : ℕ) : ℝ) := by
          exact_mod_cast hgapk
        have hcastL : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
          push_cast
          ring
        have hcastR : ((k ^ 40 * (2 ^ k - 3 ^ s) : ℕ) : ℝ) =
            (k : ℝ) ^ 40 * ((2 : ℝ) ^ k - (3 : ℝ) ^ s) := by
          rw [Nat.cast_mul, Nat.cast_sub hlt.le]
          push_cast
          ring
        rwa [hcastL, hcastR] at hgapR0
      have hk40 : (0 : ℝ) < (k : ℝ) ^ 40 := by
        have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        positivity
      have heta_eq : (2 : ℝ) ^ k - (3 : ℝ) ^ s = (2 : ℝ) ^ k * eta := by
        dsimp [eta]
        field_simp [h2p.ne']
      have hstep : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((k : ℝ) ^ 40 * eta) := by
        calc
          (2 : ℝ) ^ k ≤ (k : ℝ) ^ 40 * ((2 : ℝ) ^ k - (3 : ℝ) ^ s) := hgapR
          _ = (k : ℝ) ^ 40 * ((2 : ℝ) ^ k * eta) := by rw [heta_eq]
          _ = (2 : ℝ) ^ k * ((k : ℝ) ^ 40 * eta) := by ring
      have h1 : 1 ≤ (k : ℝ) ^ 40 * eta := by
        by_contra hbad
        have hlt : (k : ℝ) ^ 40 * eta < 1 := by linarith
        have hmul : (2 : ℝ) ^ k * ((k : ℝ) ^ 40 * eta) < (2 : ℝ) ^ k * 1 :=
          mul_lt_mul_of_pos_left hlt h2p
        nlinarith [hstep]
      rw [div_le_iff₀ hk40]
      dsimp [eta] at h1
      linarith
    have hlog_lower : (1 : ℝ) / ((k : ℝ) ^ 40) ≤
        Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ s) := by
      let eta : ℝ := 1 - (3 : ℝ) ^ s / (2 : ℝ) ^ k
      have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h3p : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
      have heta_pos : 0 < eta := by
        have hltR : (3 : ℝ) ^ s < (2 : ℝ) ^ k := by exact_mod_cast hlt
        dsimp [eta]
        have : 0 < ((2 : ℝ) ^ k - (3 : ℝ) ^ s) / (2 : ℝ) ^ k := by positivity
        have hrewrite : ((2 : ℝ) ^ k - (3 : ℝ) ^ s) / (2 : ℝ) ^ k =
            1 - (3 : ℝ) ^ s / (2 : ℝ) ^ k := by field_simp [h2p.ne']
        rwa [hrewrite] at this
      have heta_lt1 : eta < 1 := by
        have h3pos : 0 < (3 : ℝ) ^ s / (2 : ℝ) ^ k := by positivity
        dsimp [eta]
        linarith
      have hlog_eq_eta : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ s) = -Real.log (1 - eta) := by
        have hinv : (2 : ℝ) ^ k / (3 : ℝ) ^ s = (1 - eta)⁻¹ := by
          dsimp [eta]
          field_simp [h2p.ne', h3p.ne']
          ring
        rw [hinv, Real.log_inv]
      have hlog_le_eta : Real.log (1 - eta) ≤ -eta := by
        have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - eta by linarith)
        linarith
      calc
        (1 : ℝ) / ((k : ℝ) ^ 40) ≤ eta := hgap_eta
        _ ≤ -Real.log (1 - eta) := by linarith
        _ = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ s) := hlog_eq_eta.symm
    have hn_le : (n : ℝ) ≤ (s : ℝ) * ((2 * (s : ℝ)) ^ 40) := by
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
      have hkRpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk40 : (0 : ℝ) < (k : ℝ) ^ 40 := by positivity
      have h1 : (1 : ℝ) / ((k : ℝ) ^ 40) ≤ (s : ℝ) / (n : ℝ) := by
        linarith [hlog_lower, hlog_upper]
      have h2 : (n : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 40)) ≤ (s : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hnR.le
        calc
          (n : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 40)) ≤
              (n : ℝ) * ((s : ℝ) / (n : ℝ)) := hmul
          _ = (s : ℝ) := by field_simp [hnR.ne']
      have h3 : (n : ℝ) ≤ (s : ℝ) * ((k : ℝ) ^ 40) := by
        have := mul_le_mul_of_nonneg_right h2 hk40.le
        field_simp [hk40.ne'] at this
        linarith
      have hk_le : (k : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hk_lt_2s.le
      have hkpow_le : ((k : ℝ) ^ 40) ≤ (2 * (s : ℝ)) ^ 40 := by
        exact pow_le_pow_left₀ hkRpos.le hk_le 40
      have hsnonneg : (0 : ℝ) ≤ (s : ℝ) := by positivity
      calc
        (n : ℝ) ≤ (s : ℝ) * ((k : ℝ) ^ 40) := h3
        _ ≤ (s : ℝ) * (2 * (s : ℝ)) ^ 40 := mul_le_mul_of_nonneg_left hkpow_le hsnonneg
    have hs_lt : s < 2 ^ 23 := by
      by_contra hnot
      have hsge : 2 ^ 23 ≤ s := by omega
      have hpoly := log_poly_bound s hsge
      have hlog_ge : (s : ℝ) * Real.log 2 / 8192 ≤ Real.log ((n : ℝ) + 1) := by
        have hLpos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hmul := mul_le_mul_of_nonneg_right hs_bound hLpos.le
        have hsimp : 8192 * (Real.log ((n : ℝ) + 1) / Real.log 2) * Real.log 2 =
            8192 * Real.log ((n : ℝ) + 1) := by
          field_simp [hLpos.ne']
        rw [hsimp] at hmul
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8192)]
        linarith
      have hlog_le : Real.log ((n : ℝ) + 1) ≤
          Real.log ((s : ℝ) * (2 * (s : ℝ)) ^ 40 + 1) := by
        apply Real.log_le_log (by positivity)
        linarith
      linarith [hpoly, hlog_ge, hlog_le]
    exact (hfinite n k hn8 hn4 hn3 hk hmin hinj hs hlt hsix hm2 hm18 hs4961 hs_lt) hfix
  · exact hfix

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1_H2_R1
