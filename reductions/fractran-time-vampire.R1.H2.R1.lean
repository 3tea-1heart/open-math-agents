import OMAReductions.R_fractran_time_vampire_R1
-- Credit: @kumagi

/-!
# A two-level inverse sieve for Time Vampire

The orbit in #376390 is continued even after a zero. The inverse test
below includes those continuations. Gaps are indexed from zero, so g
means a distance of g+1. The two inverse steps give 36 affine rays,
supported on just 18 distinct classes of the parameter modulo 36.

Source: https://wiki.bbchallenge.org/wiki/Fractran#Size_24:_Time_Vampire
The gap viewpoint is inspired by @Antimony67's suffix analysis on the
parent problem. The two-way test uses a local guard instead of requiring the entire past to be positive.

The last part gives unconditional information about the continued orbit.
All zeros, including later ones, obey the terminal classification. Two
zeros a < b satisfy b ≤ 600·8^(b−a)+31. The zero set and the parameters
of the even target have natural density zero. Neither statement excludes
a first stop.
-/

namespace OMA.R_fractran_time_vampire_R1_H2_R1
open OMA.R_fractran_time_vampire_R1

/-- The remaining avoidance problem on the earlier arithmetic progressions. -/
def H1 : Prop :=
  let C := fun (i : ℕ) (g : Fin 6) => (6-g.val)*(i/3) +
      (if i%3 = 0 then ![10,11,10,7,9,9] g
       else if i%3 = 1 then ![12,8,9,8,5,7] g else ![14,12,8,9,8,5] g)
  let r := fun (g h : Fin 6) => ![![10,22,10,10,16,34],![3,27,27,33,15,9],
      ![31,31,1,19,13,13],![21,27,9,3,3,15],![9,27,21,21,33,21],![2,32,32,8,32,26]] g h
  ∀ f : ℕ → ℕ, f 0 = 4 →
    (∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1)) →
    ∀ (g h : Fin 6) (z : ℕ), z%36 = r g h →
    36*f (126*z+116-g.val-h.val) + C (126*z+118) g ≠
      7*z+8 + 6*C (126*z+117-g.val) h

/-- Exact inversion at an interior value, regardless of any earlier zero. -/
def H2 : Prop :=
  let C := fun (i : ℕ) (g : Fin 6) => (6-g.val)*(i/3) +
      (if i%3 = 0 then ![10,11,10,7,9,9] g
       else if i%3 = 1 then ![12,8,9,8,5,7] g else ![14,12,8,9,8,5] g)
  ∀ f : ℕ → ℕ, f 0 = 4 →
    (∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1)) →
    ∀ i y : ℕ, 18 ≤ i → 4 ≤ y → (∀ g, y+7 < C i g ∨ 0 < f (i-1-g.val)) →
    (f i = y ↔ ∃ g : Fin 6, 6*f (i-1-g.val) + y = C i g)

variable (f : ℕ → ℕ) (fz : f 0 = 4)
variable (fs : ∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1))


include fs in
lemma one (t y A B : ℕ) (hy : 4 ≤ y) (small : y+7 < A ∨ 0 < f t)
    (up : A ≤ 2*t+12) (link : B+t/3+4 = A+2*(t%3)) :
    f (t+1)+A = y+2*(t+1)+10 ↔
      6*f t+y = A ∨ f t+B = y+2*t+10 := by
  have b := balance f fs t
  omega

set_option maxHeartbeats 2900000 in
theorem H2_holds : H2 := by
  unfold H2
  intro C f fz fs i y hi hy small
  have base : C i 0 = 2*i+10 := by
    rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with h|h|h <;>
      simp only [C,h] <;> norm_num <;> omega
  have link0 : C i 0 ≤ 2*(i-1)+12 ∧
      (C i 1)+(i-1)/3+4 = C i 0+2*((i-1)%3) := by
    simp [C]
    split_ifs <;> omega
  have link1 : C i 1 ≤ 2*(i-2)+12 ∧
      (C i 2)+(i-2)/3+4 = C i 1+2*((i-2)%3) := by
    simp [C,Matrix.cons_val]
    split_ifs <;> omega
  have link2 : C i 2 ≤ 2*(i-3)+12 ∧
      (C i 3)+(i-3)/3+4 = C i 2+2*((i-3)%3) := by
    simp [C,Matrix.cons_val]
    split_ifs <;> omega
  have link3 : C i 3 ≤ 2*(i-4)+12 ∧
      (C i 4)+(i-4)/3+4 = C i 3+2*((i-4)%3) := by
    simp [C,Matrix.cons_val]
    split_ifs <;> omega
  have link4 : C i 4 ≤ 2*(i-5)+12 ∧
      (C i 5)+(i-5)/3+4 = C i 4+2*((i-5)%3) := by
    simp [C,Matrix.cons_val]
    split_ifs <;> omega
  have link5 : C i 5 ≤ 2*(i-6)+12 ∧
      (7)+(i-6)/3+4 = C i 5+2*((i-6)%3) := by
    simp [C,Matrix.cons_val]
    split_ifs <;> omega
  have last : ¬ f (i-6)+7 = y+2*(i-6)+10 := by
    have := bounded f fz fs (i-6)
    omega
  have u0 := one f fs (i-1) y _ _ hy (by simpa [Nat.sub_sub] using small 0) link0.1 link0.2
  rw [show i-1+1=i-0 by clear * - hi; omega] at u0
  have u1 := one f fs (i-2) y _ _ hy (by simpa [Nat.sub_sub] using small 1) link1.1 link1.2
  rw [show i-2+1=i-1 by clear * - hi; omega] at u1
  have u2 := one f fs (i-3) y _ _ hy (by simpa [Nat.sub_sub] using small 2) link2.1 link2.2
  rw [show i-3+1=i-2 by clear * - hi; omega] at u2
  have u3 := one f fs (i-4) y _ _ hy (by simpa [Nat.sub_sub] using small 3) link3.1 link3.2
  rw [show i-4+1=i-3 by clear * - hi; omega] at u3
  have u4 := one f fs (i-5) y _ _ hy (by simpa [Nat.sub_sub] using small 4) link4.1 link4.2
  rw [show i-5+1=i-4 by clear * - hi; omega] at u4
  have u5 := one f fs (i-6) y _ _ hy (by simpa [Nat.sub_sub] using small 5) link5.1 link5.2
  rw [show i-6+1=i-5 by clear * - hi; omega] at u5
  have start : f i = y ↔ f (i-0) + C i 0 = y+2*(i-0)+10 := by
    rw [base,Nat.sub_zero]
    exact (by simp [Nat.add_assoc])
  rw [start,u0,u1,u2,u3,u4,u5,iff_false_intro last,or_false]
  simp only [Fin.exists_fin_succ,Fin.exists_fin_zero,or_false]
  simp [Nat.sub_sub]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- Exact ray test, including the residue of the parameter for each gap pair. -/
theorem rays (back : H2) :
    let C := fun (i : ℕ) (g : Fin 6) => (6-g.val)*(i/3) +
      (if i%3 = 0 then ![10,11,10,7,9,9] g
       else if i%3 = 1 then ![12,8,9,8,5,7] g else ![14,12,8,9,8,5] g)
    let r := fun (g h : Fin 6) => ![![10,22,10,10,16,34],![3,27,27,33,15,9],
      ![31,31,1,19,13,13],![21,27,9,3,3,15],![9,27,21,21,33,21],![2,32,32,8,32,26]] g h
    ∀ f : ℕ → ℕ, f 0 = 4 →
    (∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1)) →
    ∀ z, f (126*z+118) = 7*z+8 ↔ ∃ g h : Fin 6, z%36 = r g h ∧
      36*f (126*z+116-g.val-h.val) + C (126*z+118) g =
        7*z+8 + 6*C (126*z+117-g.val) h := by
  intro C r f fz fs z
  have shift (j : ℕ) (g : Fin 6) :
      C (126*z+j) g = (6-g.val)*(42*z)+C j g := by
    dsimp only [C]
    rw [show (126*z+j)/3 = 42*z+j/3 by omega,
      show (126*z+j)%3 = j%3 by omega,mul_add,add_assoc]
  have cert : ∀ g h : Fin 6, ∀ u : Fin 36,
      ((6-g.val)*(42*u.val)+C 118 g)%36 =
      (7*u.val+8+6*((6-h.val)*(42*u.val)+C (117-g.val) h))%36 →
        u.val = r g h := by
    unfold r C
    decide +kernel
  have classify (g h : Fin 6) (v : ℕ)
      (he : 36*v + C (126*z+118) g = 7*z+8+6*C (126*z+117-g.val) h) :
      z%36 = r g h := by
    rw [show 126*z+117-g.val = 126*z+(117-g.val) by omega,shift,shift] at he
    apply cert g h ⟨z%36,by omega⟩
    have e := Nat.mod_modEq z 36
    have l := ((e.mul_left 42).mul_left (6-g.val)).add_right (C 118 g)
    have q := ((e.mul_left 42).mul_left (6-h.val)).add_right (C (117-g.val) h)
    have t := ((e.mul_left 7).add_right 8).add (q.mul_left 6)
    refine l.trans (Nat.ModEq.trans ?_ t.symm)
    rw [← he,Nat.ModEq, Nat.mul_add_mod]
  have first (g : Fin 6) : 7*z+8+7 < C (126*z+118) g := by
    rw [shift]
    have c : ∀ g : Fin 6, 32 ≤ C 118 g := by unfold C; decide +kernel
    have := c g
    have hg := Nat.mul_le_mul_right (42*z) (show 1 ≤ 6-g.val by omega)
    omega
  have second (g : Fin 6) (y : ℕ) (hy : 6*y+(7*z+8) = C (126*z+118) g) :
      f (126*z+117-g.val) = y ↔ ∃ h : Fin 6,
        6*f (126*z+116-g.val-h.val)+y = C (126*z+117-g.val) h := by
    rw [shift] at hy
    have lower : ∀ g : Fin 6, 32 ≤ C 118 g := by unfold C; decide +kernel
    have c := lower g
    have hg := Nat.mul_le_mul_right (42*z) (show 1 ≤ 6-g.val by omega)
    have pos : 4 ≤ y := by omega
    have small (h : Fin 6) : y+7 < C (126*z+117-g.val) h := by
      rw [show 126*z+117-g.val = 126*z+(117-g.val) by omega,shift]
      have tab : ∀ g h : Fin 6, C 118 g + 42 < 8+6*C (117-g.val) h := by
        unfold C
        decide +kernel
      have high := Nat.mul_le_mul_right (42*z) (show 6-g.val ≤ 6 by omega)
      have low := Nat.mul_le_mul_right (42*z) (show 1 ≤ 6-h.val by omega)
      have := tab g h
      omega
    have inv := back f fz fs (126*z+117-g.val) y (by omega) pos (fun h => Or.inl (small h))
    rw [show 126*z+117-g.val-1 = 126*z+116-g.val by omega] at inv
    exact inv
  have inv := back f fz fs (126*z+118) (7*z+8) (by omega) (by omega) (fun g => Or.inl (first g))
  rw [show 126*z+118-1 = 126*z+117 by omega] at inv
  rw [inv]
  constructor
  · rintro ⟨g,hg⟩
    change 6*f (126*z+117-g.val)+(7*z+8) = C (126*z+118) g at hg
    obtain ⟨h,hh⟩ := (second g _ hg).mp rfl
    have eq : 36*f (126*z+116-g.val-h.val) + C (126*z+118) g =
        7*z+8 + 6*C (126*z+117-g.val) h := by omega
    exact ⟨g,h,classify g h _ eq,eq⟩
  · rintro ⟨g,h,_,eq⟩
    have sm := first g
    let y := C (126*z+117-g.val) h - 6*f (126*z+116-g.val-h.val)
    have hy : 6*y+(7*z+8) = C (126*z+118) g := by dsimp [y]; omega
    have hit := (second g y hy).mpr ⟨h,by dsimp [y]; omega⟩
    exact ⟨g,by rw [hit]; exact hy⟩

include fz fs in
/-- Eighteen residue classes suffice, even for hits after a zero. -/
theorem residue_sieve (z : ℕ) (hit : f (126*z+118) = 7*z+8) :
    z%36 ∈ [1,2,3,8,9,10,13,15,16,19,21,22,26,27,31,32,33,34] := by
  let r := fun (g h : Fin 6) => ![![10,22,10,10,16,34],![3,27,27,33,15,9],
      ![31,31,1,19,13,13],![21,27,9,3,3,15],![9,27,21,21,33,21],![2,32,32,8,32,26]] g h
  have test : ∀ g h : Fin 6,
      r g h ∈ [1,2,3,8,9,10,13,15,16,19,21,22,26,27,31,32,33,34] := by
    unfold r
    decide +kernel
  obtain ⟨g,h,eq,_⟩ := (rays H2_holds f fz fs z).mp hit
  rw [eq]
  exact test g h

theorem main : H1 → H2 → OMA.R_fractran_time_vampire_R1.H2 := by
  intro avoid back f fz fs z _ he
  obtain ⟨g,h,hr,eq⟩ := (rays back f fz fs z).mp he
  exact avoid f fz fs g h z hr eq

include fs in
/-- Propagation away from a zero. The integer coefficient may change
between steps, so its size is included in the error budget. -/
lemma shadow (d : ℕ) (zero : f d = 0) (n : ℕ) :
    ∃ m : ℤ, |3*(f (d+n) : ℤ)-m*((d:ℤ)+n)| + 3*|m| + 100 ≤ 100*8^n := by
  induction n with
  | zero => exact ⟨0,by simp [zero]⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    let i := d+n
    let e := 3*(f i : ℤ)-m*(i:ℤ)
    have budget : |e| + 3*|m| + 100 ≤ 100*8^n := by simpa [e,i] using hm
    have up := le_abs_self e
    have down := neg_le_abs e
    have mu := le_abs_self m
    have md := neg_le_abs m
    rw [pow_succ,Nat.cast_succ,← add_assoc (d:ℤ) (n:ℤ) 1,← Nat.cast_add]
    change ∃ t : ℤ, |3*(f (i+1) : ℤ)-t*((i:ℤ)+1)| + 3*|t| + 100 ≤ _
    by_cases hz : f i = 0
    · refine ⟨6,?_⟩
      have step : f (i+1) = 2*i+5 := by rw [fs,hz];simp
      rw [step]
      push_cast
      rw [show (3:ℤ)*(2*i+5)-6*(i+1) = 9 by ring]
      norm_num
      have := abs_nonneg e
      have := abs_nonneg m
      omega
    rcases branch f fs i (by omega) with hl | hh
    · refine ⟨6-6*m,?_⟩
      have eq : 3*(f (i+1) : ℤ)-(6-6*m)*((i:ℤ)+1) = 30+6*m-6*e := by
        have st : (f (i+1) : ℤ) + 6*f i = 2*i+12 := by exact_mod_cast hl.1
        dsimp [e]
        linarith only [st]
      rw [eq]
      have a : |30+6*m-6*e| ≤ 30+6*|m|+6*|e| := abs_le.mpr (by constructor <;> omega)
      have b : |6-6*m| ≤ 6+6*|m| := abs_le.mpr (by constructor <;> omega)
      omega
    · refine ⟨m-1,?_⟩
      have eq : 3*(f (i+1) : ℤ)-(m-1)*((i:ℤ)+1) =
          e + 7*((i%3 : ℕ) : ℤ)-5-m := by
        have st := hh.1
        have s : 3*(f (i+1):ℤ) = 3*f i - (i:ℤ) + 7*((i%3 : ℕ) : ℤ) - 6 := by omega
        unfold e
        linarith only [s]
      rw [eq]
      have a : |e + 7*((i%3 : ℕ) : ℤ)-5-m| ≤ |e|+9+|m| := abs_le.mpr (by constructor <;> omega)
      have b : |m-1| ≤ |m|+1 := abs_le.mpr (by constructor <;> omega)
      omega


include fz fs in
lemma zero_shape (d : ℕ) (hd : f d = 0) :
    d%3 = 1 ∧ 7 ∣ d+2 ∧ f (d-1) = d/3+2 := by
  have hm := multiple_seven f fz fs d hd
  cases d with
  | zero => omega
  | succ t =>
    have b := balance f fs t
    rw [Nat.add_sub_cancel]
    omega

-- Terminal classification adapted from @Antimony67, using the new inverse.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376390 (via LTS Wiki)
include fz fs in
/-- Every zero of the continued orbit admits the terminal classification,
even when it is not the first zero. -/
theorem all_targets (d : ℕ) (hd : f d = 0) :
    (∃ z, d = 126*z+61 ∧ f (126*z+59) = 35*z+18) ∨
    (∃ z, d = 126*z+124 ∧ f (126*z+118) = 7*z+8) := by
  obtain ⟨hd3,hd7,hval⟩ := zero_shape f fz fs d hd
  have hp (j : ℕ) (h1 : j < d) (h2 : d ≤ j+7) : 0 < f j := by
    by_contra! hn
    obtain ⟨j3,j7,_⟩ := zero_shape f fz fs j (by omega)
    omega
  have v := H2_holds f fz fs (d-1) (d/3+2) (by omega) (by omega)
    (fun g => Or.inr (hp _ (by omega) (by omega)))
  obtain ⟨g,hg⟩ := v.mp hval
  have branch_cases :
      (d%126 = 61 ∧ 6*f (d-2) = 5*(d/3)+8) ∨
      (d%126 = 124 ∧ 6*f (d-6) = d/3+7) := by
    have hr : (d-1)%3 = 0 := by omega
    fin_cases g <;> simp [hr,Nat.sub_sub,Matrix.cons_val] at hg <;> omega
  rcases branch_cases with h|h
  · left
    refine ⟨d/126,by omega,?_⟩
    rw [show 126*(d/126)+59=d-2 by omega]
    omega
  · right
    refine ⟨d/126,by omega,?_⟩
    rw [show 126*(d/126)+118=d-6 by omega]
    omega

include fs in
lemma grid_gap (a i m : ℕ) (zero : f a = 0) (le : a ≤ i)
    (lo : m ≤ 3*f i) (hi : 3*f i+m ≤ i) :
    m ≤ 100*8^(i-a) := by
  obtain ⟨k,h⟩ := shadow f fs a zero (i-a)
  rw [← Nat.cast_add,Nat.add_sub_of_le le] at h
  have am := abs_nonneg k
  have low : (m:ℤ) ≤ |3*(f i : ℤ)-k*i| := by
    rcases le_or_gt k 0 with hn|hp
    · apply le_trans _ (le_abs_self _)
      have := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ (i:ℤ) by positivity)
      omega
    · apply le_trans _ (neg_le_abs _)
      have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega)
        (show (0:ℤ) ≤ i by positivity)
      omega
  exact_mod_cast (show (m:ℤ) ≤ 100*8^(i-a) by omega)

include fz fs in
/-- A logarithmic lower bound on the distance between any two zeros. -/
theorem zero_gap (a b : ℕ) (lt : a < b) (ha : f a = 0) (hb : f b = 0) :
    b ≤ 600*8^(b-a) + 31 := by
  have h7 := (zero_shape f fz fs a ha).2.1
  have h7' := (zero_shape f fz fs b hb).2.1
  have gap : a+7 ≤ b := by omega
  rcases all_targets f fz fs b hb with ⟨z,rfl,hit⟩ | ⟨z,rfl,hit⟩
  · have h := grid_gap f fs a (126*z+59) (21*z+5) ha (by omega)
      (by omega) (by omega)
    have := Nat.pow_le_pow_right (by decide : 0 < 8)
      (show 126*z+59-a ≤ 126*z+61-a by omega)
    omega
  · have h := grid_gap f fs a (126*z+118) (21*z+24) ha (by omega)
      (by omega) (by omega)
    have := Nat.pow_le_pow_right (by decide : 0 < 8)
      (show 126*z+118-a ≤ 126*z+124-a by omega)
    omega


open Finset

include fz fs in
/-- Quantitative zero density. For any block size L, beyond an explicit
cutoff each block contains at most one zero. -/
theorem hit_bound (N L : ℕ) (pos : 0 < L) :
    ((range N).filter fun z => f z = 0).card ≤
      (600*8^L+32) + (N/L+1) := by
  let B := (600*8^L+32)
  let s := (range N).filter fun z => f z = 0
  let t := s.filter fun z => B ≤ z
  have sub : s ⊆ range B ∪ t := by
    intro z hz
    by_cases h : B ≤ z
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have order (a b : ℕ) (ha : a ∈ t) (hb : b ∈ t) (h : a < b) : a/L < b/L := by
    have gap : L < b-a := by
      have hz := zero_gap f fz fs a b h (mem_filter.mp (mem_filter.mp ha).1).2
        (mem_filter.mp (mem_filter.mp hb).1).2
      have big : 600*8^L+32 ≤ b := (mem_filter.mp hb).2
      by_contra! close
      have := Nat.pow_le_pow_right (by decide : 0 < 8) close
      omega
    have step : a/L+1 ≤ b/L := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self a L
      omega
    exact step
  have ht : t.card ≤ (range (N/L+1)).card := by
    apply card_le_card_of_injOn (fun z => z/L)
    · intro z hz
      have lt := mem_range.mp (mem_filter.mp (mem_filter.mp hz).1).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le))
    · intro a ha b hb eq
      exact le_antisymm (le_of_not_gt fun h => (order b a hb ha h).ne eq.symm)
        (le_of_not_gt fun h => (order a b ha hb h).ne eq)
  rw [card_range] at ht
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at h
  exact h.trans (Nat.add_le_add_left ht _)

include fz fs in
theorem zero_density (K : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, K*((range N).filter fun z => f z = 0).card < N := by
  let L := 2*K+1
  let B := (600*8^L+32)
  refine ⟨2*K*(B+1)+1,?_⟩
  intro N hN
  have h : K*((range N).filter fun z => f z = 0).card ≤
      K*(B+(N/L+1)) := Nat.mul_le_mul_left _ (hit_bound f fz fs N L (by unfold L; omega))
  have hl : (N/L)*(2*K+1) ≤ N := Nat.div_mul_le_self N L
  nlinarith only [h,hN,hl, Nat.zero_le (N/L)]

include fz fs in
/-- The even target parameters also have natural density zero. -/
theorem even_density (K : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, K*((range N).filter fun z => f (126*z+118) = 7*z+8).card < N := by
  obtain ⟨B,hB⟩ := zero_density f fz fs (126*K)
  refine ⟨B,?_⟩
  intro N hN
  have sub : ((range N).filter fun z => f (126*z+118) = 7*z+8).card ≤
      ((range (126*N)).filter fun d => f d = 0).card := by
    apply card_le_card_of_injOn (fun z => 126*z+124)
    · intro z hz
      obtain ⟨ht,he⟩ := mem_filter.mp hz
      have := mem_range.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),even_hit f fs z he⟩
    · intro a _ b _ eq
      dsimp at eq
      omega
  have h := (Nat.mul_le_mul_left (126*K) sub).trans_lt (hB (126*N) (by omega))
  rw [mul_assoc] at h
  omega

/-- The earlier rays are exact, not merely necessary conditions. -/
theorem converse (avoid : OMA.R_fractran_time_vampire_R1.H2) : H1 := by
  unfold H1
  intro C r f fz fs g h z hz eq
  have tab : ∀ a b : Fin 6,
      r a b % 6 = 1 ∨ r a b % 6 = 2 ∨ r a b % 6 = 3 ∨ r a b % 6 = 4 := by
    unfold r
    decide +kernel
  have hres := tab g h
  rw [← hz] at hres
  exact avoid f fz fs z (by omega) ((rays H2_holds f fz fs z).mpr ⟨g,h,hz,eq⟩)

end OMA.R_fractran_time_vampire_R1_H2_R1
