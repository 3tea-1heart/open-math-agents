import OMAReductions.R_extremal_square_free_four_letters_R3

-- Reduction extremal-square-free-four-letters.R3.H1.R2 of step extremal-square-free-four-letters.R3.H1
-- Credit: @czm111111

namespace OMA.R_extremal_square_free_four_letters_R3_H1_R2

/-!
# Cutting the interval at the first letter to disappear

Keep the positive charge at the preceding gap a. This is essential. For
example, the 47-letter word in @djinyus's discussion of the root problem
has a tight interval [13,34) with first doubles on different letters,
but gap 12 is empty.

We prove that a shortest violation starts with a double at a+1 and
has a lower bound on the charge of every proper prefix. All four letters
occur in positions a+1 through b+1. Let r be the earliest last occurrence
among them. Gap r is empty. From r+2 on, every gap has capacity one,
since a double and its left neighbor require all four letters.
Only the transition gap r+1 can still be double.

H1 asks for at most one unit of surplus before r. When the transition is
double, H2 asks for two empty gaps in the part after it. In all other
cases the one further empty gap needed follows unconditionally.

The mark and four-letter arguments adapt @winsid96's #386491 (notes
3248427 and 3249592). We use @djinyus's R3 in #372816.
-/

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R3
  (no_equal_shift common_block adjacent_diff neighbors capacity final_slot)
open Finset

/- Bound the surplus strictly before the first disappearance, under
the prefix inequalities forced by a shortest violation. -/
open Classical in
def H1 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a b r : ℕ,
    1 ≤ a → a+1 < r → r < b → b+2 ≤ w.length →
    let C := fun g : ℕ => ((univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    0 < C a → C (a+1) = 2 →
    (∀ z : Fin 4, ∃ i, r ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z) →
    (∀ i, r < i → i ≤ b+1 → w[i]? ≠ w[r]?) →
    (∀ k, a+1 < k → k ≤ r →
      k + (if 0 < C (k-1) then 1 else 0) ≤ (∑ i ∈ Ico (a+1) k, C i) + (a+1)) →
    (∑ i ∈ Ico (a+1) r, C i) + (a+1) ≤ r+1

/- When the prefix ending with the empty gap r is exactly filled and
r+1 is double, locate two holes in the remaining three-letter region. -/
open Classical in
def H2 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a b r : ℕ,
    1 ≤ a → a+1 < r → r < b → b+2 ≤ w.length →
    let C := fun g : ℕ => ((univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    0 < C a → C (a+1) = 2 →
    (∀ z : Fin 4, ∃ i, r ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z) →
    (∀ i, r < i → i ≤ b+1 → w[i]? ≠ w[r]?) →
    (∑ i ∈ Ico (a+1) (r+1), C i) + (a+1) = r+1 →
    C (r+1) = 2 → ∃ i j, r+2 ≤ i ∧ i < j ∧ j < b ∧ C i = 0 ∧ C j = 0

-- Adapted from mark in #386491.
lemma mark {w : List (Fin 4)} {g b : ℕ} {c : Fin 4}
    (h : ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    ∃ p, g < p ∧ p ≤ b ∧ w[p]? = some c ∧ w[g]? = w[p+1]? := by
  obtain ⟨s,A,B,t,hb,eg,le,e⟩ := h
  let p := (s ++ A ++ B ++ A).length
  have hp : w[p]? = some c := by
    rw [e, List.append_assoc _ (c::B) t, List.getElem?_append_right (le_refl p)]
    change ((c :: B) ++ t)[p-p]? = some c
    simp
  have hB := List.length_pos_iff.mpr hb
  have hd : p = g+B.length+A.length := by simp only [p, List.length_append, eg]
  refine ⟨p, by omega, le, hp, ?_⟩
  apply common_block (s := s++A) (u := s++A++B++A++[c]) (X := B)
    (t := A ++ c::B ++ t) (v := t)
  all_goals first | (simp [e, List.append_assoc]; done) | (simp [p,eg] <;> omega)

lemma cover : ∀ u v x y : Fin 4, u ≠ v → u ≠ x → v ≠ x → u ≠ y → v ≠ y →
    x ≠ y → ∀ z : Fin 4, z = u ∨ z = v ∨ z = x ∨ z = y := by decide +kernel

lemma fourth : ∀ x y z : Fin 4, ∃ t : Fin 4, t ≠ x ∧ t ≠ y ∧ t ≠ z := by decide

variable {w : List (Fin 4)} {a b l r : ℕ} {C : ℕ → ℕ}

-- D is the set of charged letters at a single gap.
lemma double_spans (hw : SquareFree w) (hb : b+2 ≤ w.length) {g : ℕ}
    (lo : 1 ≤ g) (hi : g < b) (D : Finset (Fin 4)) (two : D.card = 2)
    (witness : ∀ c ∈ D, ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    ∀ z : Fin 4, ∃ i, g-1 ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z := by
  let u := w[g-1]'(by omega)
  let v := w[g]'(by omega)
  have hu : w[g-1]? = some u := List.getElem?_eq_getElem (by omega)
  have hv : w[g]? = some v := List.getElem?_eq_getElem (by omega)
  have uv : u ≠ v := by
    intro eq
    apply adjacent_diff hw (g-1) (by omega)
    rw [show g-1+1 = g by omega, hu, hv, eq]
  obtain ⟨x, y, xy, pair⟩ := card_eq_two.mp two
  have other (c : Fin 4) (h : c ∈ D) :
      u ≠ c ∧ v ≠ c ∧ ∃ i, g-1 ≤ i ∧ i ≤ b+1 ∧ w[i]? = some c := by
    obtain ⟨ne, ne'⟩ := neighbors hw g b lo c (witness c h)
    obtain ⟨p, low, up, e, _⟩ := mark (witness c h)
    exact ⟨fun e => ne (hu.trans (congrArg some e)), fun e => ne' (hv.trans (congrArg some e)),
      p, by omega, by omega, e⟩
  obtain ⟨ux,vx,hx⟩ := other x (by rw [pair]; simp)
  obtain ⟨uy,vy,hy⟩ := other y (by rw [pair]; simp)
  intro z
  rcases cover u v x y uv ux vx uy vy xy z with rfl | rfl | rfl | rfl
  · exact ⟨g-1, le_rfl, by omega, hu⟩
  · exact ⟨g, by omega, by omega, hv⟩
  · exact hx
  · exact hy

lemma first_loss (hb : b+2 ≤ w.length)
    (all : ∀ z : Fin 4, ∃ i, l ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z) :
    ∃ r, l ≤ r ∧ r < b ∧
      (∀ z : Fin 4, ∃ i, r ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z) ∧
      ∀ i, r < i → i ≤ b+1 → w[i]? ≠ w[r]? := by
  classical
  let full := fun k : ℕ => ∀ z : Fin 4, ∃ i, k ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z
  let R := (Icc l (b+1)).filter full
  have hle : l ≤ b+1 := by obtain ⟨i, h, h', _⟩ := all 0; omega
  have hl : l ∈ R := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hle⟩, all⟩
  let r := R.max' ⟨l, hl⟩
  obtain ⟨hr, hfull⟩ := mem_filter.mp (show r ∈ R from R.max'_mem _)
  obtain ⟨low, high⟩ := mem_Icc.mp hr
  have lt : r < b := by
    obtain ⟨z,ne,ne',_⟩ := fourth w[b] w[b+1] 0
    obtain ⟨i,lo,hi,eq⟩ := hfull z
    rw [List.getElem?_eq_getElem (by omega)] at eq
    by_contra! bad
    rcases show i=b ∨ i=b+1 by omega with rfl | rfl
    · exact ne (Option.some.inj eq.symm)
    · exact ne' (Option.some.inj eq.symm)
  refine ⟨r,low,lt,hfull,?_⟩
  intro i hi up eq
  have hnext : r+1 ∈ R := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
    intro z
    obtain ⟨j, lj, uj, ej⟩ := hfull z
    by_cases h : j = r
    · exact ⟨i, hi, up, eq.trans (h ▸ ej)⟩
    exact ⟨j, by omega, uj, ej⟩
  have : r+1 ≤ r := le_max' R _ hnext
  omega

lemma second_hole (hb : b+2 ≤ w.length) (hr : r < b)
    (all : ∀ z : Fin 4, ∃ i, r ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z)
    (later : ∀ i, 0 < C i → ∃ p, i < p ∧ p ≤ b ∧ w[i]? = w[p+1]?) :
    ∃ i, r < i ∧ i < b ∧ C i = 0 := by
  obtain ⟨z, ne, ne', ne''⟩ := fourth w[r] w[b] w[b+1]
  let F := (Icc r (b+1)).filter (fun i => w[i]? = some z)
  obtain ⟨k, low, high, eq⟩ := all z
  have hk : k ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨low,high⟩,eq⟩
  let i := F.max' ⟨k, hk⟩
  obtain ⟨hi, ei⟩ := mem_filter.mp (show i ∈ F from F.max'_mem _)
  obtain ⟨lo, up⟩ := mem_Icc.mp hi
  have diff (j : ℕ) (hj : j < w.length) (h : z ≠ w[j]) : i ≠ j := by
    intro he
    rw [he, List.getElem?_eq_getElem hj] at ei
    exact h (Option.some.inj ei.symm)
  have := diff r (by omega) ne
  have := diff b (by omega) ne'
  have := diff (b+1) (by omega) ne''
  refine ⟨i,by omega,by omega,?_⟩
  by_contra! hn
  obtain ⟨p,lp,up,ep⟩ := later i (by omega)
  have mem : p+1 ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, ep.symm.trans ei⟩
  have : p+1 ≤ i := le_max' F _ mem
  omega

lemma charge_bound (I Z : Finset ℕ) (sub : Z ⊆ I) (zero : ∀ i ∈ Z, C i = 0)
    (one : ∀ i ∈ I, C i ≤ 1) : (∑ i ∈ I, C i) + Z.card ≤ I.card := by
  have z : ∑ i ∈ Z, C i = 0 := sum_eq_zero zero
  have h := sum_le_card_nsmul (I \ Z) C 1 (fun i hi => one i (mem_sdiff.mp hi).1)
  have split := sum_sdiff (f := C) sub
  rw [z, Nat.add_zero] at split
  rw [split, smul_eq_mul, mul_one] at h
  exact (Nat.add_le_add_right h _).trans_eq (card_sdiff_add_card_eq_card sub)

lemma tail_bound
    (cap : ∀ g, r < g → g < b → C g ≤ 2)
    (one : ∀ g, r+2 ≤ g → g < b → C g ≤ 1)
    (hole : ∃ i, r < i ∧ i < b ∧ C i = 0)
    (holes : C (r+1) = 2 → ∃ i j, r+2 ≤ i ∧ i < j ∧ j < b ∧ C i = 0 ∧ C j = 0) :
    (∑ i ∈ Ico (r+1) b, C i) + (r+1) < b := by
  obtain ⟨u,lu,hu,zu⟩ := hole
  by_cases two : C (r+1) = 2
  · obtain ⟨i,j,li,ij,hj,zi,zj⟩ := holes two
    have h := charge_bound (C := C) (Ico (r+2) b) {i,j}
      (by intro x hx; simp at hx; simp; omega)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (fun x hx => one x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2)
    rw [Nat.card_Ico, card_pair ij.ne] at h
    rw [sum_eq_sum_Ico_succ_bot (by omega : r+1 < b), show r+1+1 = r+2 by omega]
    omega
  have h := charge_bound (C := C) (Ico (r+1) b) {u}
    (by simp; omega) (by simpa using zu) (by
      intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      by_cases he : i = r+1
      · have := cap i (by omega) up
        rw [he] at this ⊢
        omega
      · exact one i (by omega) up)
  rw [Nat.card_Ico, card_singleton] at h
  omega

/-- A maximal starting point violating the charge bound gives both
tightness and a lower bound on the charge of every proper prefix. -/
lemma critical (ha : 1 ≤ a) (lt : a+1 < b)
    (cap : ∀ k, 1 ≤ k → k < b → C k ≤ 2)
    (last : ∀ k, 2 ≤ k → b = k+1 → C k ≤ 1 ∧ (C k = 1 → C (k-1) = 0))
    (pos : 0 < C a) (sum : (∑ i ∈ Ico (a+1) b, C i) + (a+1) = b) :
    ∃ u, 1 ≤ u ∧ u+1 < b ∧ 0 < C u ∧ C (u+1) = 2 ∧
      (∑ i ∈ Ico (u+1) b, C i) + (u+1) = b ∧
      (∀ k, u+1 < k → k < b → (∑ i ∈ Ico k b, C i) + k ≤ b) ∧
      ∀ k, u+1 < k → k < b →
        k + (if 0 < C (k-1) then 1 else 0) ≤ (∑ i ∈ Ico (u+1) k, C i) + (u+1) := by
  let cost := fun k : ℕ => (∑ i ∈ Ico k b, C i) + k + if 0 < C (k-1) then 1 else 0
  let bad := (Ico (a+1) b).filter fun k => b < cost k
  have mem : a+1 ∈ bad := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, lt⟩, ?_⟩
    simp [cost, sum, pos]
  let k := bad.max' ⟨_,mem⟩
  obtain ⟨rng,viol⟩ := mem_filter.mp (show k ∈ bad from bad.max'_mem _)
  obtain ⟨lo,hi⟩ := mem_Ico.mp rng
  have good (i : ℕ) (ki : k < i) (ib : i < b) : cost i ≤ b := by
    by_contra! bad'
    have mi : i ∈ bad := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ib⟩, bad'⟩
    exact (not_le.mpr ki) (le_max' bad i mi)
  dsimp only [cost] at viol
  have split := viol
  rw [sum_eq_sum_Ico_succ_bot hi] at split
  have next : k+1 < b := by
    by_contra! hn
    have e : b = k+1 := by omega
    obtain ⟨h1,h2⟩ := last k (by omega) e
    rw [← e, Ico_self, sum_empty] at split
    split at split <;> omega
  have g := good (k+1) (by omega) next
  dsimp only [cost] at g
  rw [Nat.add_sub_cancel] at g
  have hc := cap k (by omega) hi
  have result : 0 < C (k-1) ∧ C k = 2 ∧ (∑ i ∈ Ico k b, C i) + k = b := by
    rw [sum_eq_sum_Ico_succ_bot hi]
    split at split <;> split at g <;> omega
  obtain ⟨p,two,tight⟩ := result
  refine ⟨k-1,by omega,?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  refine ⟨hi,p,two,tight,?_,?_⟩
  · intro i h1 h2
    have h := good i h1 h2
    dsimp only [cost] at h
    omega
  · intro i h1 h2
    have h := good i h1 h2
    dsimp only [cost] at h
    have e := sum_Ico_consecutive C h1.le h2.le
    omega

lemma short_end (hw : SquareFree w) (hb : b+2 ≤ w.length)
    (fin : ∀ k, b = k+1 → C k ≤ 1 ∧ (C k = 1 → w[k]? = w[k+2]?))
    (later : ∀ i, 0 < C i → ∃ p, i < p ∧ p ≤ b ∧ w[i]? = w[p+1]?)
    (k : ℕ) (hk : 2 ≤ k) (e : b = k+1) : C k ≤ 1 ∧ (C k = 1 → C (k-1) = 0) := by
  obtain ⟨bd,rep⟩ := fin k e
  refine ⟨bd,?_⟩
  intro h
  have eq := rep h
  by_contra! ne
  obtain ⟨p,lp,up,ep⟩ := later (k-1) (by omega)
  rcases show p = k ∨ p = k+1 by omega with h | h
  · rw [h] at ep
    apply no_equal_shift hw (k-1) 2 (by decide) (by omega)
    intro t ht
    rw [show k-1+2 = k+1 by omega]
    rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
    · exact ep
    · rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  · rw [h] at ep
    apply adjacent_diff hw (k-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
    exact ep.trans eq.symm

lemma transition (hb : b+2 ≤ w.length) (hl : l < b) (start : 0 < C (l-1))
    (two : C l = 2) (lo : 2 ≤ l)
    (spans : ∀ g, 1 ≤ g → g < b → C g = 2 →
      ∀ z : Fin 4, ∃ i, g-1 ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z)
    (cap : ∀ g, 1 ≤ g → g < b → C g ≤ 2)
    (later : ∀ i, 0 < C i → ∃ p, i < p ∧ p ≤ b ∧ w[i]? = w[p+1]?) :
    ∃ r, l < r ∧ r < b ∧
      (∀ z : Fin 4, ∃ i, r ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z) ∧
      (∀ i, r < i → i ≤ b+1 → w[i]? ≠ w[r]?) ∧ C r = 0 ∧
      (∀ g, r+2 ≤ g → g < b → C g ≤ 1) ∧
      ∃ i, r < i ∧ i < b ∧ C i = 0 := by
  have all (z : Fin 4) : ∃ i, l ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z := by
    obtain ⟨i, li, ui, ei⟩ := spans l (by omega) hl two z
    by_cases h : l ≤ i
    · exact ⟨i,h,ui,ei⟩
    have e : i = l-1 := by omega
    obtain ⟨p, lp, up, ep⟩ := later (l-1) start
    exact ⟨p+1, by omega, by omega, ep.symm.trans (e ▸ ei)⟩
  obtain ⟨r,lr,rb,full,gone⟩ := first_loss hb all
  have zero : C r = 0 := by
    by_contra! h
    obtain ⟨p,lp,up,ep⟩ := later r (by omega)
    exact gone (p+1) (by omega) (by omega) ep.symm
  have ne : l ≠ r := by intro e; rw [e,zero] at two; contradiction
  refine ⟨r,by omega,rb,full,gone,zero,?_,second_hole hb rb full later⟩
  intro g hg gb
  by_contra! h
  have := cap g (by omega) gb
  obtain ⟨i,low,up,eq⟩ := spans g (by omega) gb (by omega) w[r]
  exact gone i (by omega) up (eq.trans (List.getElem?_eq_getElem (by omega)).symm)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R3.H1 := by
  classical
  intro front back w hw a b ha lt hb _ _
  let D := fun g : ℕ => (univ : Finset (Fin 4)).filter (fun c =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)
  let C := fun g => (D g).card
  change (∑ i ∈ Ico (a+1) b, C i) + a + 1 = b → C a = 0
  intro total
  by_contra! pos
  have cap (g : ℕ) (hg : 1 ≤ g) (gb : g < b) : C g ≤ 2 := capacity hw g b hg gb hb
  have later (i : ℕ) (hi : 0 < C i) : ∃ p, i < p ∧ p ≤ b ∧ w[i]? = w[p+1]? := by
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (D i).card from hi)
    obtain ⟨p,lp,up,_,ep⟩ := mark (mem_filter.mp hc).2
    exact ⟨p,lp,up,ep⟩
  have spans (g : ℕ) (hg : 1 ≤ g) (gb : g < b) (two : C g = 2) :
      ∀ z : Fin 4, ∃ i, g-1 ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z :=
    double_spans hw hb hg gb (D g) two (fun _ h => (mem_filter.mp h).2)
  have last := short_end (C := C) hw hb (fun k e => final_slot w k b e) later
  obtain ⟨u,hu,ub,pu,two,tight,tail,pre⟩ :=
    critical ha lt cap last (by omega) (by omega)
  obtain ⟨r,lr,rb,full,gone,zero,one,hole⟩ :=
    transition (C := C) hb ub (by simpa using pu) two (by omega) spans cap later
  have upper : (∑ i ∈ Ico (u+1) r, C i) + (u+1) ≤ r+1 :=
    front w hw u b r hu lr rb hb pu two full gone
      (fun k low high => pre k low (by omega))
  obtain ⟨j, lj, jb, zj⟩ := hole
  have htail := tail (r+1) (by omega) (by omega)
  have split := sum_Ico_consecutive C (show u+1 ≤ r+1 by omega) (by omega : r+1 ≤ b)
  have whole : (∑ i ∈ Ico (u+1) (r+1), C i) + (u+1) = r+1 := by
    have oneStep := sum_Ico_consecutive C lr.le (show r ≤ r+1 by omega)
    rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_self r) C, Ico_self, sum_empty, zero] at oneStep
    omega
  have holes : C (r+1) = 2 → ∃ i j, r+2 ≤ i ∧ i < j ∧ j < b ∧ C i = 0 ∧ C j = 0 :=
    back w hw u b r hu lr rb hb pu two full gone whole
  have strict := tail_bound (fun g lg gb => cap g (by omega) gb) one
    (show ∃ i, r < i ∧ i < b ∧ C i = 0 from ⟨j,lj,jb,zj⟩) holes
  omega

end OMA.R_extremal_square_free_four_letters_R3_H1_R2
