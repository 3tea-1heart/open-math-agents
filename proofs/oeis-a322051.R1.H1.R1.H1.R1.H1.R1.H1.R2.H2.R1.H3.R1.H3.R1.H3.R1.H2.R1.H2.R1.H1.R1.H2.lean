import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897

/-!
# Binary Pascal characterization of the two leading faces at `2^(m+1) - 2`

Factors `2^(m+1) - 2 = 2^1 * (2^m - 1)` via `KnightPascal.row_mul` and `KnightPascal.row_full`
so that both the vertical facet `u = 4` (`x = 2*(2^(m+1) - 2)`) and the diagonal facet
`u + v = 6` (`x + y = 3*(2^(m+1) - 2)`) reduce directly to `-(T - 2) ≤ Y ≤ T - 2 ∧ Y % 4 = 2`.
-/

namespace KnightMismatch
open OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1

lemma reverse_step {a c : ℤ × ℤ} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma parent_new {t : ℕ} {c a : ℤ × ℤ}
    (hc : c ∈ gen (t+2) \ gen (t+1))
    (ha : a ∈ gen (t+1)) (hn : c ∈ nbrs a) :
    a ∈ gen (t+1) \ gen t := by
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro old
  have hca : a ∈ nbrs c := reverse_step hn
  have hu := one_nbr hc
  have he : ((nbrs c).filter (fun d => d ∈ gen t)) =
      ((nbrs c).filter (fun d => d ∈ gen (t+1))) := by
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hu
    have hab : a ∈ ({b} : Finset (ℤ × ℤ)) := by
      rw [← hb]
      exact Finset.mem_filter.mpr ⟨hca, ha⟩
    have e := Finset.mem_singleton.mp hab
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx1, gen_mono t hx2⟩
    · rw [hb, ← e]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hca,old⟩)
  have hv := (Finset.mem_sdiff.mp hc).2
  apply hv
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨a,old,hn⟩, fun h => hv (gen_mono t h), by rw [he]; exact hu⟩


end KnightMismatch

namespace KnightBits

abbrev Cell := Int × Int
def steps : List Cell := [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]


open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Box (r : ℤ) (p : Cell) : Prop :=
  -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r

lemma widen {a b : ℤ} {p : Cell} (h : Box a p) (le : a ≤ b) : Box b p := by
  unfold Box at *
  omega

lemma offset {p : Cell} {r : ℤ} (h : Box r p) {a : Cell} (ha : a ∈ steps) :
    Box (r+2) (p+a) := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold Box at *
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

lemma adj (p : Cell) : (steps.map (p + ·)).toFinset = nbrs p := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, nbrs, Finset.mem_image, knight_mem,
    steps, List.mem_cons, List.not_mem_nil, or_false]

lemma birth_iff (t : ℕ) (p : Cell) : p ∈ gen (t+1) ↔ p ∈ gen t ∨
    ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right (fun k => k.2.2)
  · rintro (ho|hc)
    · exact Or.inl ho
    by_cases ho : p ∈ gen t
    · exact Or.inl ho
    refine Or.inr ⟨?_,ho,hc⟩
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (nbrs p).filter (fun c => c ∈ gen t) := by rw [ha]; simp
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a,hg,KnightMismatch.reverse_step hp⟩

lemma single (x i : ℕ) : (1 <<< x : ℕ).testBit i = true ↔ x = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

lemma extent {t : ℕ} {p : Cell} (hp : p ∈ gen t) : Box (2*(t : ℤ)) p := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    unfold Box
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · exact widen (ih hp) (by omega)
    rw [← adj, List.mem_toFinset, List.mem_map] at hn
    obtain ⟨b,hb,rfl⟩ := hn
    exact widen (offset (ih ha) hb) (by omega)


def tip (s : ℕ) : Cell := (2 * (s : ℤ), (s : ℤ))
def front (s : ℕ) := gen s \ gen (s-1)

lemma sum_bound {t : ℕ} {p : Cell} (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · have := ih hp
      omega
    have := ih ha
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

lemma tip_live (t : ℕ) : tip t ∈ gen t := by
  induction t with
  | zero => simp [tip, gen]
  | succ t ih =>
    apply (birth_iff _ _).mpr
    right
    apply Finset.card_eq_one.mpr
    refine ⟨tip t, ?_⟩
    ext p
    rw [Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      have he := extent hp
      have hs := sum_bound hp
      unfold Box at he
      rw [mem_nbrs'] at hn
      dsimp only [tip] at hn ⊢
      rcases hn with h|h|h|h|h|h|h|h <;> apply Prod.ext <;> omega
    · rintro rfl
      refine ⟨?_, ih⟩
      rw [mem_nbrs']
      dsimp only [tip]
      omega

lemma gen_le {u v : ℕ} (h : u ≤ v) : gen u ⊆ gen v := by
  induction v, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ v _ ih => exact Finset.Subset.trans ih (gen_mono v)


end KnightBits

/- Time zero is a genuine birth for the recurrence. The finite difference
   front 0 is empty because subtraction on naturals saturates. -/
namespace KnightBits
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Born (t : ℕ) (p : Cell) : Prop := p ∈ gen t ∧ ∀ u < t, p ∉ gen u

lemma born_zero {p : Cell} : Born 0 p ↔ p = (0,0) := by
  simp [Born, gen]

lemma born_front {t : ℕ} {p : Cell} (ht : 0 < t) : Born t p ↔ p ∈ front t := by
  unfold Born front
  rw [Finset.mem_sdiff]
  exact and_congr_right fun _ =>
    ⟨fun h => h _ (by omega), fun h u hu h' => h (gen_le (by omega : u ≤ t-1) h')⟩

lemma exists_born {t : ℕ} {p : Cell} (h : p ∈ gen t) : ∃ u ≤ t, Born u p := by
  induction t with
  | zero => exact ⟨0, le_rfl, h, fun u hu => by omega⟩
  | succ t ih =>
    by_cases h' : p ∈ gen t
    · obtain ⟨u,hu,hb⟩ := ih h'
      exact ⟨u,by omega,hb⟩
    · exact ⟨t+1, le_rfl, h, fun u hu h'' => h' (gen_le (by omega : u ≤ t) h'')⟩

lemma born_parent {t : ℕ} {p q : Cell} (h : Born (t+1) p) (hn : q ∈ nbrs p)
    (hq : q ∈ gen t) : Born t q := by
  cases t with
  | zero => exact ⟨hq,fun u hu => by omega⟩
  | succ t =>
    exact (born_front (by omega)).mpr
      (KnightMismatch.parent_new ((born_front (by omega)).mp h) hq
        (KnightMismatch.reverse_step hn))

lemma born_parity {t : ℕ} {p : Cell} (h : Born t p) :
    (p.1+p.2)%2 = (t:ℤ)%2 := by
  induction t generalizing p with
  | zero =>
    rw [born_zero] at h
    subst p
    decide
  | succ t ih =>
    have one := one_nbr (t := t) ((born_front (by omega)).mp h)
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
    have hh : q ∈ (nbrs p).filter (fun a => a ∈ gen t) := by rw [hq]; simp
    obtain ⟨hn,ha⟩ := Finset.mem_filter.mp hh
    have hp := ih (born_parent h hn ha)
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

end KnightBits

/- On the two fastest facets only the two extreme moves can contribute.
   Their exclusive-or rule gives the binary Pascal row. -/
namespace KnightPascal
open KnightBits OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-- Every bit of the index `i` also occurs in the time `t`. -/
def Mask (t i : ℕ) : Prop := i &&& t = i

/-- Leading ordinate, measured from the positive extreme of the facet. -/
def Row (t : ℕ) (Y : ℤ) : Prop := ∃ i : ℕ, Mask t i ∧ Y = (t : ℤ) - 2 * i

lemma Mask.le {t i : ℕ} (h : Mask t i) : i ≤ t := by
  unfold Mask at h
  exact h ▸ (Nat.and_le_right (n := i) (m := t))

lemma mask_zero (t : ℕ) : Mask t 0 := by simp [Mask]
lemma mask_self (t : ℕ) : Mask t t := by simp [Mask]

/-- Split both integers at an arbitrary bit. -/
lemma mask_parts (n t i : ℕ) :
    Mask t i ↔ Mask (t % 2^n) (i % 2^n) ∧ Mask (t / 2^n) (i / 2^n) := by
  unfold Mask
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    have h := Nat.mod_add_div (i &&& t) (2^n)
    rw [h₁, h₂, Nat.mod_add_div] at h
    exact h.symm

lemma mask_choose (t i : ℕ) : Mask t i ↔ t.choose i % 2 = 1 := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    by_cases hi : i = 0
    · simp [hi, mask_zero]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := t) (k := i)
    change t.choose i % 2 = _ at h
    rw [mask_parts 1, pow_one, ih (i / 2) (by omega), h]
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
      rcases Nat.mod_two_eq_zero_or_one i with hj|hj <;>
      simp [ht, hj, Mask]

lemma row_index (t i : ℕ) : Row t (t - 2 * (i : ℤ)) ↔ Mask t i := by
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [show i = j by omega]
  · exact fun h => ⟨i,h,rfl⟩

lemma row_step (t : ℕ) (Y : ℤ) :
    Row (t+1) Y ↔ ¬ (Row t (Y-1) ↔ Row t (Y+1)) := by
  by_cases h : ∃ i : ℕ, Y = ((t+1 : ℕ) : ℤ) - 2 * i
  · obtain ⟨i, hi⟩ := h
    have hp : Y - 1 = (t : ℤ) - 2 * i := by omega
    rw [hp, row_index]
    cases i with
    | zero =>
      have hq : ¬ Row t (Y+1) := by rintro ⟨j,_,hj⟩; omega
      rw [hi, row_index]
      simp [mask_zero]
      simpa [hi] using hq
    | succ i =>
      have hq : Y + 1 = (t : ℤ) - 2 * i := by omega
      rw [hq, row_index, hi, row_index, mask_choose, mask_choose, mask_choose, Nat.choose_succ_succ, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one (t.choose i) with ha|ha <;>
        rcases Nat.mod_two_eq_zero_or_one (t.choose i.succ) with hb|hb <;>
        simp [ha, hb, Nat.succ_eq_add_one] at *
  · have hs : ¬ Row (t+1) Y := by rintro ⟨i,_,hi⟩; exact h ⟨i,hi⟩
    have hp : ¬ Row t (Y-1) := by rintro ⟨i,_,hi⟩; exact h ⟨i,by omega⟩
    have hq : ¬ Row t (Y+1) := by rintro ⟨i,_,hi⟩; exact h ⟨i+1,by omega⟩
    tauto

private lemma two_slots {p a b : Cell} {t : ℕ} (old : p ∉ gen t)
    (ha : a ∈ nbrs p) (hb : b ∈ nbrs p) (hne : a ≠ b)
    (only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b) :
    p ∈ gen (t+1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t) := by
  rw [birth_iff, or_iff_right old, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq⟩ h
    have hmem := (hq q).mpr rfl
    have hab : a ∈ gen t ∧ b ∈ gen t := by
      rcases only q hmem.1 hmem.2 with rfl|rfl
      · exact ⟨hmem.2,h.mp hmem.2⟩
      · exact ⟨h.mpr hmem.2,hmem.2⟩
    exact hne (((hq a).mp ⟨ha,hab.1⟩).trans ((hq b).mp ⟨hb,hab.2⟩).symm)
  · intro h
    by_cases h₁ : a ∈ gen t
    · refine ⟨a, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with ha'|rfl
        · exact ha'
        exact (h (iff_of_true h₁ hq.2)).elim
      · rintro rfl
        exact ⟨ha,h₁⟩
    · have h₂ : b ∈ gen t := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      refine ⟨b, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with rfl|hb'
        · exact (h₁ hq.2).elim
        exact hb'
      · rintro rfl
        exact ⟨hb,h₂⟩

lemma row_zero (Y : ℤ) : Row 0 Y ↔ Y = 0 := by
  constructor
  · rintro ⟨i, hi, he⟩
    have := hi.le
    omega
  · rintro rfl
    exact ⟨0, mask_zero 0, by omega⟩

/-- The whole vertical leading column, with both signs of the ordinate. -/
theorem vertical {t : ℕ} {p : Cell} (h : p.1 = 2 * (t : ℤ)) :
    p ∈ gen t ↔ Row t p.2 := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 2, p.2 + 1)
    have old : p ∉ gen t := by
      intro hp
      have he := extent hp
      unfold Box at he
      omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have he := extent hg
      unfold Box at he
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step]

/-- The leading diagonal, using the coordinate difference as ordinate. -/
theorem diagonal {t : ℕ} {p : Cell} (h : p.1 + p.2 = 3 * (t : ℤ)) :
    p ∈ gen t ↔ Row t (p.1 - p.2) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 1, p.2 - 2)
    have old : p ∉ gen t := by intro hp; have := sum_bound hp; omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have := sum_bound hg
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step,
      show a.1 - a.2 = p.1 - p.2 - 1 by dsimp only [a]; omega,
      show b.1 - b.2 = p.1 - p.2 + 1 by dsimp only [b]; omega]

lemma Row.bounds {t : ℕ} {Y : ℤ} (h : Row t Y) : -(t : ℤ) ≤ Y ∧ Y ≤ (t : ℤ) := by
  obtain ⟨i, hi, _⟩ := h
  have := hi.le
  omega

lemma row_neg (t : ℕ) (Y : ℤ) : Row t (-Y) ↔ Row t Y := by
  rw [← vertical (p := (2 * (t : ℤ), -Y)) rfl,
      ← vertical (p := (2 * (t : ℤ), Y)) rfl, gen_ny]

lemma row_one (Y : ℤ) : Row 1 Y ↔ Y = 1 ∨ Y = -1 := by
  rw [row_step, row_zero, row_zero]
  omega

lemma mask_low {n t i : ℕ} (hi : i < 2^n) : Mask t i ↔ Mask (t % 2^n) i := by
  rw [mask_parts n, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, and_iff_left (mask_zero _)]

lemma mask_periodic {n t t' i : ℕ} (hi : i < 2^n) (h : t % 2^n = t' % 2^n) :
    Mask t i ↔ Mask t' i := by
  rw [mask_low hi, h, ← mask_low hi]

lemma mask_block {n b j : ℕ} (hb : b < 2^n) (hj : j < 2^n) (a i : ℕ) :
    Mask (2^n * a + b) (2^n * i + j) ↔ Mask b j ∧ Mask a i := by
  have h : 0 < (2 : ℕ)^n := by positivity
  rw [mask_parts n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hj, Nat.mul_add_div h, Nat.mul_add_div h, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hj, add_zero, add_zero]

/-- Factor a Pascal row at an arbitrary binary boundary. -/
lemma row_block {n b : ℕ} (hb : b < 2^n) (a : ℕ) (Y : ℤ) :
    Row (2^n * a + b) Y ↔ ∃ Z : ℤ, Row a Z ∧ Row b (Y - 2^n * Z) := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 2^n ∧ k = 2^n * i + j :=
      ⟨k / 2^n, k % 2^n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod k _).symm⟩
    obtain ⟨hl,hh⟩ := (mask_block hb hj a i).mp hk
    refine ⟨(a : ℤ) - 2 * i, ⟨i,hh,rfl⟩, j,hl,?_⟩
    push_cast
    ring
  · rintro ⟨Z,⟨i,hi,rfl⟩,j,hj,he⟩
    refine ⟨2^n * i + j, (mask_block hb (hj.le.trans_lt hb) a i).mpr ⟨hj,hi⟩,?_⟩
    push_cast
    linear_combination he

theorem row_mul (n t : ℕ) (Y : ℤ) :
    Row (2^n * t) Y ↔ ∃ Z : ℤ, Row t Z ∧ Y = 2^n * Z := by
  simpa only [add_zero, row_zero, sub_eq_zero] using
    row_block (show 0 < (2 : ℕ)^n by positivity) t Y

theorem row_split {n t : ℕ} (ht : t < 2^n) (Y : ℤ) :
    Row (2^n + t) Y ↔ Row t (Y - (2 : ℤ)^n) ∨ Row t (Y + (2 : ℤ)^n) := by
  simpa [row_one, or_and_right, exists_or] using row_block ht 1 Y

theorem row_pow (n : ℕ) (Y : ℤ) :
    Row (2^n) Y ↔ Y = (2 : ℤ)^n ∨ Y = -(2 : ℤ)^n := by
  simpa [row_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    row_split (show 0 < (2 : ℕ)^n by positivity) Y

lemma mask_full (n i : ℕ) : Mask (2^n - 1) i ↔ i < 2^n := by
  constructor
  · intro h
    have := h.le
    have : 0 < (2 : ℕ)^n := by positivity
    omega
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow

theorem row_full (n : ℕ) (Y : ℤ) :
    Row (2^n - 1) Y ↔ -((2 : ℤ)^n - 1) ≤ Y ∧ Y ≤ (2 : ℤ)^n - 1 ∧
      Y % 2 = ((2 : ℤ)^n - 1) % 2 := by
  have hp : 1 ≤ (2 : ℕ)^n := Nat.one_le_two_pow
  have hc : ((2^n - 1 : ℕ) : ℤ) = (2 : ℤ)^n - 1 := by
    rw [Nat.cast_sub hp]
    push_cast
    rfl
  constructor
  · intro h
    have := h.bounds
    obtain ⟨i,_,he⟩ := h
    omega
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(((2 : ℤ)^n - 1 - Y) / 2).toNat, (mask_full _ _).mpr ?_, ?_⟩ <;> omega

/-- At a dyadic multiple the leading points occupy a single lattice of
    spacing twice the period. -/
theorem row_sparse {n t : ℕ} {Y : ℤ} (ht : 2^n ∣ t) (h : Row t Y) :
    ∃ j : ℕ, Y = (t : ℤ) - 2 * (2 : ℤ)^n * j := by
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨Z,⟨j,_,rfl⟩,rfl⟩ := (row_mul n a Y).mp h
  refine ⟨j,?_⟩
  push_cast
  ring


end KnightPascal

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs')

private lemma row_two_pow_sub_two {m : ℕ} (hm : 4 ≤ m) (Y : ℤ) :
    KnightPascal.Row (2^(m+1) - 2) Y ↔
      -((2:ℤ)^(m+1) - 2) ≤ Y ∧ Y ≤ (2:ℤ)^(m+1) - 2 ∧ Y % 4 = 2 := by
  have hpos : 2 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m)
  have hfac : 2^(m+1) - 2 = 2^1 * (2^m - 1) := by rw [pow_succ, pow_one]; omega
  have heven : (2:ℤ)^m % 2 = 0 := by
    have hd : (2:ℤ)^1 ∣ (2:ℤ)^m := pow_dvd_pow 2 (by omega : 1 ≤ m)
    rw [pow_one] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have h2 : (2:ℤ)^(m+1) = 2 * (2:ℤ)^m := by rw [pow_succ]; ring
  rw [hfac, KnightPascal.row_mul 1 (2^m - 1) Y]
  simp only [KnightPascal.row_full m, pow_one]
  constructor
  · rintro ⟨Z, ⟨h1, h2z, h3⟩, rfl⟩
    omega
  · rintro ⟨h1, h2y, h3⟩
    refine ⟨Y / 2, ⟨by omega, by omega, by omega⟩, by omega⟩

private lemma row_two_pow_sub_four {m : ℕ} (hm : 4 ≤ m) (Y : ℤ) :
    KnightPascal.Row (2^(m+1) - 4) Y ↔
      -((2:ℤ)^(m+1) - 4) ≤ Y ∧ Y ≤ (2:ℤ)^(m+1) - 4 ∧ Y % 8 = 4 := by
  have hpos : 2 ≤ (2:ℕ)^(m-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - 1)
  have hpow_split : 2^(m+1) = 4 * 2^(m-1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
    ring
  have hfac : 2^(m+1) - 4 = 2^2 * (2^(m-1) - 1) := by rw [hpow_split]; norm_num; omega
  have heven : (2:ℤ)^(m-1) % 2 = 0 := by
    have hd : (2:ℤ)^1 ∣ (2:ℤ)^(m-1) := pow_dvd_pow 2 (by omega : 1 ≤ m - 1)
    rw [pow_one] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have h4Z : (2:ℤ)^(m+1) = 4 * (2:ℤ)^(m-1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
    ring
  rw [hfac, KnightPascal.row_mul 2 (2^(m-1) - 1) Y]
  simp only [KnightPascal.row_full (m - 1)]
  norm_num
  constructor
  · rintro ⟨Z, ⟨h1, h2z, h3⟩, rfl⟩
    omega
  · rintro ⟨h1, h2y, h3⟩
    refine ⟨Y / 4, ⟨by omega, by omega, by omega⟩, by omega⟩

private lemma no_vert_lag1 {n : ℕ} (hn_odd : (n : ℤ) % 2 = 1) {y : ℤ}
    (hy_odd : y % 2 = 1) : (2 * (n : ℤ) - 1, y) ∉ gen n := by
  intro hmem
  obtain ⟨u, hu_le, hb⟩ := KnightBits.exists_born hmem
  have he := (KnightBits.extent hb.1).2.1
  have hu_eq : u = n := by dsimp only at he; omega
  subst hu_eq
  have hpar := KnightBits.born_parity hb
  dsimp only at hpar
  omega

private lemma vert_lag2_iff {n : ℕ} (hn_pos : 1 ≤ n) (hn_odd : (n : ℤ) % 2 = 1) {y : ℤ}
    (hy_even : y % 2 = 0) :
    (2 * (n : ℤ) - 2, y) ∈ gen n ↔ KnightPascal.Row (n - 1) y := by
  have hnot_born : ¬ KnightBits.Born n (2 * (n : ℤ) - 2, y) := by
    intro hb
    have hpar := KnightBits.born_parity hb
    dsimp only at hpar
    omega
  have hstep : (2 * (n : ℤ) - 2, y) ∈ gen n ↔ (2 * (n : ℤ) - 2, y) ∈ gen (n - 1) := by
    refine ⟨fun h => ?_, fun h => KnightBits.gen_le (by omega) h⟩
    obtain ⟨u, hu_le, hb⟩ := KnightBits.exists_born h
    rcases eq_or_lt_of_le hu_le with rfl | hlt
    · exact (hnot_born hb).elim
    · exact KnightBits.gen_le (by omega : u ≤ n - 1) hb.1
  rw [hstep]
  exact KnightPascal.vertical (t := n - 1) (p := (2 * (n : ℤ) - 2, y)) (by dsimp only; omega)

private lemma no_diag_lag1 {n : ℕ} {p : ℤ × ℤ}
    (hsum : p.1 + p.2 = 3 * (n : ℤ) - 1) : p ∉ gen n := by
  intro hmem
  obtain ⟨u, hu_le, hb⟩ := KnightBits.exists_born hmem
  have hs := KnightBits.sum_bound hb.1
  have hu_eq : u = n := by omega
  subst hu_eq
  have hpar := KnightBits.born_parity hb
  omega

private lemma diag_lag3_iff {n : ℕ} (hn_pos : 1 ≤ n) {p : ℤ × ℤ}
    (hsum : p.1 + p.2 = 3 * (n : ℤ) - 3) :
    p ∈ gen n ↔ KnightPascal.Row (n - 1) (p.1 - p.2) := by
  have hnot_born : ¬ KnightBits.Born n p := by
    intro hb
    have hpar := KnightBits.born_parity hb
    omega
  have hstep : p ∈ gen n ↔ p ∈ gen (n - 1) := by
    refine ⟨fun h => ?_, fun h => KnightBits.gen_le (by omega) h⟩
    obtain ⟨u, hu_le, hb⟩ := KnightBits.exists_born h
    rcases eq_or_lt_of_le hu_le with rfl | hlt
    · exact (hnot_born hb).elim
    · exact KnightBits.gen_le (by omega : u ≤ n - 1) hb.1
  rw [hstep]
  exact KnightPascal.diagonal (t := n - 1) (p := p) (by omega)

theorem OMA.solution :
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro m n hm hn T x y _ _ _ _ _ _ hstar q hq z hzq hz_born hface w hwq hwn
  have hpow : 32 ≤ (2:ℕ)^(m+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ m + 1)
  have hn_pos : 1 ≤ n := by omega
  have hq_not : q ∉ gen (n + 1) := hstar q hq
  have hTcast : T = (2:ℤ)^(m+1) := by
    dsimp only [T]
    have hc : ((n + 3 : ℕ) : ℤ) = ((2^(m+1) : ℕ) : ℤ) := by rw [hn]
    push_cast at hc
    omega
  have hT8 : T % 8 = 0 := by
    rw [hTcast]
    have hd : (2:ℤ)^3 ∣ (2:ℤ)^(m+1) := pow_dvd_pow 2 (by omega : 3 ≤ m + 1)
    norm_num at hd
    exact Int.emod_eq_zero_of_dvd hd
  have hnZ : (n : ℤ) = T - 3 := by dsimp only [T]; omega
  have hn1Z : ((n + 1 : ℕ) : ℤ) = T - 2 := by dsimp only [T]; omega
  have hn_odd : (n : ℤ) % 2 = 1 := by omega
  have hn1_eq : n + 1 = 2^(m+1) - 2 := by omega
  have hnm1_eq : n - 1 = 2^(m+1) - 4 := by omega
  have hzq_step := (mem_nbrs' z q).mp hzq
  have hwq_step := (mem_nbrs' w q).mp hwq
  have hw_ext := (KnightBits.extent hwn).2.1
  have hw_sum := KnightBits.sum_bound hwn
  rcases hface with hz_vert | hz_diag
  · have hz_row : z.2 % 4 = 2 := by
      have hv := (KnightPascal.vertical (t := n + 1) (p := z) (by omega)).mp
        (Finset.mem_sdiff.mp hz_born).1
      rw [hn1_eq, row_two_pow_sub_two hm] at hv
      exact hv.2.2
    have hqx : q.1 = 2 * T - 5 ∨ q.1 = 2 * T - 6 := by omega
    rcases hqx with hqx5 | hqx6
    · have hqy_mod : q.2 % 4 = 0 := by omega
      have hwx : w.1 = 2 * (n : ℤ) ∨ w.1 = 2 * (n : ℤ) - 1 := by omega
      rcases hwx with hwx0 | hwx1
      · have hwy_even : w.2 % 2 = 0 := by omega
        have hrow := (KnightPascal.vertical (t := n) (p := w) hwx0).mp hwn
        obtain ⟨i, _, hi⟩ := hrow
        omega
      · have hwy_odd : w.2 % 2 = 1 := by omega
        have hw_eq : w = (2 * (n : ℤ) - 1, w.2) := Prod.ext hwx1 rfl
        rw [hw_eq] at hwn
        exact no_vert_lag1 hn_odd hwy_odd hwn
    · have hqy_odd : q.2 % 2 = 1 := by omega
      have hcard1 : ((nbrs q).filter (· ∈ gen n)).card = 1 := by
        refine Finset.card_eq_one.mpr ⟨w, ?_⟩
        ext u
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huq, hun⟩
          have hu_step := (mem_nbrs' u q).mp huq
          have hu_ext := (KnightBits.extent hun).2.1
          have hux : u.1 = 2 * (n : ℤ) - 1 ∨ u.1 = 2 * (n : ℤ) - 2 := by omega
          rcases hux with hux1 | hux2
          · exfalso
            have huy_odd : u.2 % 2 = 1 := by omega
            have hu_eq : u = (2 * (n : ℤ) - 1, u.2) := Prod.ext hux1 rfl
            rw [hu_eq] at hun
            exact no_vert_lag1 hn_odd huy_odd hun
          · have hw_not1 : w.1 ≠ 2 * (n : ℤ) - 1 := by
              intro hw1
              have hwy_odd : w.2 % 2 = 1 := by omega
              have hw_eq : w = (2 * (n : ℤ) - 1, w.2) := Prod.ext hw1 rfl
              rw [hw_eq] at hwn
              exact no_vert_lag1 hn_odd hwy_odd hwn
            have hwx2 : w.1 = 2 * (n : ℤ) - 2 := by omega
            have huy_even : u.2 % 2 = 0 := by omega
            have hwy_even : w.2 % 2 = 0 := by omega
            have hu_eq : u = (2 * (n : ℤ) - 2, u.2) := Prod.ext hux2 rfl
            have hw_eq : w = (2 * (n : ℤ) - 2, w.2) := Prod.ext hwx2 rfl
            have hu_row : KnightPascal.Row (n - 1) u.2 :=
              (vert_lag2_iff hn_pos hn_odd huy_even).mp (hu_eq ▸ hun)
            have hw_row : KnightPascal.Row (n - 1) w.2 :=
              (vert_lag2_iff hn_pos hn_odd hwy_even).mp (hw_eq ▸ hwn)
            rw [hnm1_eq, row_two_pow_sub_four hm] at hu_row hw_row
            have huy_mod : u.2 % 8 = 4 := hu_row.2.2
            have hwy_mod : w.2 % 8 = 4 := hw_row.2.2
            exact Prod.ext (by omega) (by omega)
        · rintro rfl
          exact ⟨hwq, hwn⟩
      exact hq_not ((KnightBits.birth_iff n q).mpr (Or.inr hcard1))
  · have hz_row : (z.1 - z.2) % 4 = 2 := by
      have hd := (KnightPascal.diagonal (t := n + 1) (p := z) (by omega)).mp
        (Finset.mem_sdiff.mp hz_born).1
      rw [hn1_eq, row_two_pow_sub_two hm] at hd
      exact hd.2.2
    have hq_sum : q.1 + q.2 = 3 * T - 7 ∨ q.1 + q.2 = 3 * T - 9 := by
      rcases hzq_step with h|h|h|h|h|h|h|h <;> omega
    rcases hq_sum with hqs7 | hqs9
    · have hw_s1 : w.1 + w.2 = 3 * (n : ℤ) - 1 := by
        rcases hwq_step with h|h|h|h|h|h|h|h <;> omega
      exact no_diag_lag1 hw_s1 hwn
    · have hcard1 : ((nbrs q).filter (· ∈ gen n)).card = 1 := by
        refine Finset.card_eq_one.mpr ⟨w, ?_⟩
        ext u
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huq, hun⟩
          have hu_step := (mem_nbrs' u q).mp huq
          have hu_sum := KnightBits.sum_bound hun
          have hus : u.1 + u.2 = 3 * (n : ℤ) - 1 ∨ u.1 + u.2 = 3 * (n : ℤ) - 3 := by
            rcases hu_step with h|h|h|h|h|h|h|h <;> omega
          rcases hus with hus1 | hus3
          · exact (no_diag_lag1 hus1 hun).elim
          · have hws : w.1 + w.2 = 3 * (n : ℤ) - 1 ∨ w.1 + w.2 = 3 * (n : ℤ) - 3 := by
              rcases hwq_step with h|h|h|h|h|h|h|h <;> omega
            rcases hws with hws1 | hws3
            · exact (no_diag_lag1 hws1 hwn).elim
            · have hu_row : KnightPascal.Row (n - 1) (u.1 - u.2) :=
                (diag_lag3_iff hn_pos hus3).mp hun
              have hw_row : KnightPascal.Row (n - 1) (w.1 - w.2) :=
                (diag_lag3_iff hn_pos hws3).mp hwn
              rw [hnm1_eq, row_two_pow_sub_four hm] at hu_row hw_row
              have hu_mod : (u.1 - u.2) % 8 = 4 := hu_row.2.2
              have hw_mod : (w.1 - w.2) % 8 = 4 := hw_row.2.2
              have hud : (u.1 - u.2) = (q.1 - q.2) - 1 ∨ (u.1 - u.2) = (q.1 - q.2) + 1 := by
                rcases hu_step with h|h|h|h|h|h|h|h <;> omega
              have hwd : (w.1 - w.2) = (q.1 - q.2) - 1 ∨ (w.1 - w.2) = (q.1 - q.2) + 1 := by
                rcases hwq_step with h|h|h|h|h|h|h|h <;> omega
              exact Prod.ext (by omega) (by omega)
        · rintro rfl
          exact ⟨hwq, hwn⟩
      exact hq_not ((KnightBits.birth_iff n q).mpr (Or.inr hcard1))
