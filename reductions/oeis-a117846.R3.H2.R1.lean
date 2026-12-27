import OMAReductions.R_oeis_a117846_R3

-- Reduction oeis-a117846.R3.H2.R1 of step oeis-a117846.R3.H2
-- Credit: @dotneet
-- Source: https://oeis.org/A117846
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384568
-- Uses @dchaplinsky's finite inverse images and @pankajarm's exact line criterion.

/-
# A common-time formula for the finite inverse images

For any upper summation limit D and any prefix K, mass_formula
evaluates the entire sum in the target with a single time T per
seed, testing s(T) ≤ D*(T+1). Here s(t) = b(t) = seqB n (t-1).
Writing k = floor(log₂(D+2)) and a = floor(log₂(k+1)), we can take
T = (k+a+15)*(D+2)-1. No word hypothesis is used for this identity.

We also give finite estimates for arbitrary trajectories.

* At t ≥ 21*(s 1+1)+66 we have 14*s t+t+8 ≤ 5*t².
* If there is no exact hit through t, then, for L = floor(log₂ t),
  t ≤ (L+10)*floor(s t/(t+1))+2*L+18.
* Suppose N ≥ 21*(s 1+1)+66 and N ≥ 1024. Take words of length
  4*(floor(log₂(8N))+1)+1 starting anywhere in [N,2N].
  If U and D count distinct Boolean words of quotient increases and
  quotient decreases, respectively, then 1024*U²*D² ≤ N at this
  one scale suffices for an arithmetic progression by time 3*N.

The word estimate uses agreement on overlapping intervals to recover
an exact rational slope. Its denominator is the distance between two
occurrences of a word. A bounded affine correction and four returns
of the slope modulo one force a contradiction.

The two remaining hypotheses concern the residual seeds. They permit
growing word counts. For decreases it suffices to bound the count
at arbitrarily large scales.
-/

namespace OMA.R_oeis_a117846_R3_H2_R1

open Finset OMA.S_oeis_a117846 OMA.R_oeis_a117846_R3
open scoped Classical

-- Divide s i by i+1 to get the index of the highest ray already crossed.
-- The excess u is always nonnegative. If 2*d ≤ i the ray index never
-- decreases, even when the ordinary quotient s i / i decreases.
private lemma qr {i d u x : ℕ} (h : x = d*(i+1)+u) (hu : u ≤ i) :
    x/(i+1) = d ∧ x%(i+1) = u := by
  rw [h, Nat.add_comm, Nat.mul_comm]
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < i + 1), Nat.div_eq_of_lt (by omega : u < i+1),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : u < i+1), zero_add]
  exact ⟨rfl, rfl⟩

private lemma motion {i d u e v x y : ℕ} (pos : 1 ≤ i) (small : 2*d ≤ i)
    (dd : d = x/(i+1)) (du : u = x%(i+1))
    (de : e = y/(i+2)) (dv : v = y%(i+2)) (rec : y = x+x%i) :
    (u+d < i ∧ 2*u < i+2 ∧ e = d ∧ v = 2*u) ∨
    (u+d < i ∧ i+2 ≤ 2*u ∧ e = d+1 ∧ v+(i+2) = 2*u) ∨
    (i ≤ u+d ∧ e = d ∧ v+i = 2*u) := by
  have eq : x = d*(i+1)+u := by rw [dd, du, Nat.mul_comm, Nat.div_add_mod]
  have hu : u ≤ i := by rw [du]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have rem : x%i = (u+d)%i := by
    rw [eq, show d*(i+1)+u = u+d+i*d by ring, Nat.add_mul_mod_self_left]
  by_cases h : u+d < i
  · rw [Nat.mod_eq_of_lt h] at rem
    have eq' : y = d*(i+2)+2*u := by rw [rec, rem, eq]; ring
    by_cases h' : 2*u < i+2
    · obtain ⟨a,b⟩ := qr (i:=i+1) eq' (by omega)
      left
      exact ⟨h,h',de.trans a,dv.trans b⟩
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h')
      have z : y = (d+1)*(i+2)+r := by rw [eq',hr]; ring
      obtain ⟨a,b⟩ := qr (i:=i+1) z (by omega)
      right; left
      exact ⟨h,by omega,de.trans a,by rw [dv.trans b]; omega⟩
  · have h' : 2*u ≥ i := by omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h'
    rw [Nat.mod_eq_sub_mod (by omega : i ≤ u+d), Nat.mod_eq_of_lt (by omega : u+d-i < i)] at rem
    have z : y = d*(i+2)+r := by
      rw [rec, rem, eq, show d*(i+2) = d*(i+1)+d by ring]
      omega
    obtain ⟨a,b⟩ := qr (i:=i+1) z (by omega)
    right; right
    exact ⟨by omega,de.trans a,by rw [dv.trans b]; omega⟩

private lemma entry {s : ℕ → ℕ} (rec : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    {i : ℕ} (pos : 1 ≤ i) (late : s 1 ≤ i) : 2*(s i/(i+1)) ≤ i := by
  have h (k : ℕ) (hk : 1 ≤ k) : 2*s k + k ≤ k*k + 2*s 1 := by
    induction k, hk using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      rw [rec k hk]
      nlinarith [Nat.mod_lt (s k) (show 0 < k by omega)]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < i+1)
  nlinarith only [h i pos, late, Nat.div_mul_le_self (s i) (i+1)]

-- Four bands of the excess. When the ray index increases high in the
-- strip, the band number falls by at least two. On all other steps
-- it can rise by at most one. The slack gives an actual contraction.
private lemma contraction {i d u e v : ℕ} (step : (e=d ∧ v ≤ 2*u) ∨
    (e=d+1 ∧ v+(i+2)=2*u ∧ u+d < i)) :
    let c := fun i u : ℕ => if 7*u ≤ i then 0 else if 7*u ≤ 2*i then 1
      else if 7*u ≤ 4*i then 2 else 3
    42*e + 14*c (i+1) v + 24 ≤ max (15*(i+1)) (42*d+14*c i u+24+14) := by
  dsimp only
  rcases step with h|h
  · apply le_max_of_le_right
    split_ifs <;> omega
  · by_cases small : 14*d + 31 ≤ 5*i
    · apply le_max_of_le_left
      split_ifs <;> omega
    · apply le_max_of_le_right
      split_ifs <;> omega

theorem parabola (s : ℕ → ℕ) (rec : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    (t : ℕ) (ht : 21*(s 1+1)+66 ≤ t) : 14*s t + t + 8 ≤ 5*t*t := by
  let m := s 1 + 1
  let d := fun i => s i/(i+1)
  let u := fun i => s i%(i+1)
  let c := fun i u : ℕ => if 7*u ≤ i then 0 else if 7*u ≤ 2*i then 1
    else if 7*u ≤ 4*i then 2 else 3
  have b (i : ℕ) (hi : m ≤ i) :
      42*d i + 14*c i (u i) + 24 ≤ max (15*i) (21*m+66+14*i) := by
    induction i, hi using Nat.le_induction with
    | base =>
      have d0 : 2*d m ≤ m := entry rec (by unfold m; omega) (by unfold m; omega)
      have c0 : c m (u m) ≤ 3 := by unfold c; split_ifs <;> omega
      omega
    | succ i hi ih =>
      have pos : 1 ≤ i := by unfold m at hi; omega
      have sml : 2*d i ≤ i := entry rec pos (by unfold m at hi; omega)
      have st := motion (u:=u i) (e:=d (i+1)) (v:=u (i+1)) pos sml rfl rfl rfl rfl (rec i pos)
      have next : 42*d (i+1) + 14*c (i+1) (u (i+1)) + 24 ≤
          max (15*(i+1)) (42*d i+14*c i (u i)+24+14) := by
        apply contraction
        rcases st with a|a|a <;> omega
      omega
  change 21*m+66 ≤ t at ht
  have ci : 42*d t + 14*c t (u t) + 24 ≤ 15*t := by have := b t (by omega); omega
  have small : 42*u t ≤ 14*c t (u t)*(t+1) + 6*t := by
    have ub : u t < t+1 := Nat.mod_lt _ (by omega)
    unfold c
    split_ifs <;> norm_num <;> omega
  have ts : s t = d t*(t+1) + u t := by unfold d u; rw [Nat.mul_comm, Nat.div_add_mod]
  nlinarith only [Nat.mul_le_mul_right (t+1) ci, small, ts]

-- Give each ray a budget of L+2 steps. In the bottom band the excess
-- doubles. At the very top the deficit doubles. A direct passage from
-- bottom to top may use both budgets, but leaving the top then forces
-- two successive advances, which pay for both.
private lemma advance_credit {i d u e v t : ℕ} (ht : i < t) (big : 8*d+16 ≤ i)
    (hu : 1 ≤ u) (hi : u ≤ i)
    (step : (u+d < i ∧ 2*u < i+2 ∧ e = d ∧ v = 2*u) ∨
      (u+d < i ∧ i+2 ≤ 2*u ∧ e = d+1 ∧ v+(i+2) = 2*u) ∨
      (i ≤ u+d ∧ e = d ∧ v+i = 2*u)) :
    let L := Nat.log 2 t
    let c := fun i d u : ℕ =>
      if 2*u < i+2 then Nat.log 2 u
      else if i ≤ u+d then L+1+Nat.log 2 (i+1-u)
      else if i+1-u ≤ 2*d+2 then 2*L+2 else L+1
    (L+2)*d + c i d u + 1 ≤ (L+2)*e + c (i+1) e v := by
  dsimp only
  have low := Nat.log_mono_right (b:=2) (show u ≤ t by omega)
  have high := Nat.log_mono_right (b:=2) (show i+1-u ≤ t by omega)
  rcases step with ⟨a,b,rfl,rfl⟩ | ⟨a,b,rfl,hv⟩ | ⟨a,rfl,hv⟩
  · have log : Nat.log 2 (2*u) = Nat.log 2 u+1 := by
      rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
    rw [if_pos b]
    split_ifs <;> omega
  · rw [if_neg (by omega : ¬ 2*u < i+2), if_neg (by omega : ¬ i ≤ u+d), Nat.mul_succ]
    split_ifs <;> omega
  · have log : Nat.log 2 (i+1+1-v) = Nat.log 2 (i+1-u)+1 := by
      rw [show i+1+1-v = (i+1-u)*2 by omega, Nat.log_mul_base (by decide) (by omega)]
    rw [if_neg (by omega : ¬ 2*u < i+2), if_pos a]
    split_ifs <;> omega

theorem floor_bound (s : ℕ → ℕ) (rec : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    (t : ℕ) (nohit : ∀ i, 1 ≤ i → i ≤ t → ∀ d, d < i → s i ≠ d*(i+1)) :
    t ≤ (Nat.log 2 t+10)*(s t/(t+1)) + 2*Nat.log 2 t + 18 := by
  let d := fun i => s i/(i+1)
  let u := fun i => s i%(i+1)
  let m := 8*d t + 16
  let L := Nat.log 2 t
  let c := fun i d u : ℕ =>
    if 2*u < i+2 then Nat.log 2 u
    else if i ≤ u+d then L+1+Nat.log 2 (i+1-u)
    else if i+1-u ≤ 2*d+2 then 2*L+2 else L+1
  change t ≤ (L+10)*d t + 2*L + 18
  by_cases early : t < m
  · rw [Nat.add_mul]
    unfold m at early
    omega
  have cap (i : ℕ) (h : m ≤ i) (b : i ≤ t) : d i ≤ d t := by
    by_contra! hi
    have hi' : (d t+1)*(i+1) ≤ s i :=
      (Nat.mul_le_mul_right (i+1) hi).trans (Nat.div_mul_le_self _ _)
    have hx' : s t < (d t+1)*(t+1) := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < t+1)).mp
      exact Nat.lt_succ_self _
    -- At index t the value can still be strictly above its own ray.
    -- We only need to exclude indices where d has already passed d t.
    have pass : (d t+1)*(i+1) < s i :=
      lt_of_le_of_ne hi' (Ne.symm (nohit i (by unfold m at h; omega) b
        (d t+1) (by unfold m at h; omega)))
    have more := strict_barrier s rec (by unfold m at h; omega : 2*(d t+1) < i) pass t b
    exact (not_lt_of_ge more.le) hx'
  have count (i : ℕ) (h : m ≤ i) (b : i ≤ t) : i ≤ m + (L+2)*d i + c i (d i) (u i) := by
    induction i, h using Nat.le_induction with
    | base => omega
    | succ i h ih =>
      have sml : 8*d i+16 ≤ i := by
        have := cap i h (by omega)
        unfold m at h
        omega
      have nz : 1 ≤ u i := by
        by_contra! z
        apply nohit i (by omega) (by omega) (d i) (by omega)
        have a : s i = d i*(i+1)+u i := by unfold d u; rw [Nat.mul_comm, Nat.div_add_mod]
        omega
      have ub : u i ≤ i := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
      have st := motion (u:=u i) (e:=d (i+1)) (v:=u (i+1)) (by omega : 1 ≤ i)
        (by omega : 2*d i ≤ i) rfl rfl rfl rfl (rec i (by omega))
      have cr : (L+2)*d i + c i (d i) (u i)+1 ≤
          (L+2)*d (i+1) + c (i+1) (d (i+1)) (u (i+1)) :=
        advance_credit (by omega : i < t) sml nz ub st
      have := ih (by omega)
      omega
  have final := count t (by omega) le_rfl
  have bound : c t (d t) (u t) ≤ 2*L+2 := by
    have ub : u t ≤ t := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have lo : Nat.log 2 (u t) ≤ L := Nat.log_mono_right ub
    have hi : 1 ≤ u t → Nat.log 2 (t+1-u t) ≤ L := fun _ => Nat.log_mono_right (by omega)
    unfold c
    split_ifs <;> omega
  rw [Nat.add_mul] at final ⊢
  unfold m at final
  omega

private lemma short_log {t : ℕ} (ht : 1024 ≤ t) : 32*Nat.log 2 t + 64 ≤ t := by
  have step (j : ℕ) (hj : 10 ≤ j) : 32*j + 64 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have lo : 10 ≤ Nat.log 2 t :=
    (show 10 ≤ Nat.log 2 1024 by decide).trans (Nat.log_mono_right ht)
  exact (step _ lo).trans (Nat.pow_log_le_self _ (by omega))

-- Now return to the ordinary quotient q and signed deviation e.
-- We only need these estimates on a finite interval far along a
-- hypothetical trajectory with no exact hit.
private lemma control (s : ℕ → ℕ) (rec : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    {q e c : ℕ → ℤ} (hq : ∀ i, q i = (s i / i : ℕ))
    (he : ∀ i, e i = (s i % i : ℕ) - q i) (hc : ∀ i, c i = q (i+1)-q i)
    (i : ℕ) (miss : ∀ j, 1 ≤ j → j ≤ i → ∀ d, d < j → s j ≠ d*(j+1))
    (large : 1024 ≤ i) (late : 21*(s 1+1)+66 ≤ i) :
    3 ≤ q i ∧ 2*q i ≤ i ∧ -q i ≤ e i ∧ e i < (i:ℤ)-q i ∧ e i ≠ 0 ∧
    |c i| ≤ 1 ∧ e (i+1) = 2*e i - ((i:ℤ)+2)*c i := by
  have pos : 0 < i := by omega
  have lo : 3 ≤ s i/i := by
    have b := floor_bound s rec i miss
    have div : s i/(i+1) ≤ s i/i := Nat.div_le_div_left (show i ≤ i+1 by omega) pos
    have len := short_log large
    by_contra! sm
    have := Nat.mul_le_mul_left (Nat.log 2 i+10) (show s i/(i+1) ≤ 2 by omega)
    omega
  have hi : 2*(s i/i) ≤ i := by
    apply Nat.le_of_mul_le_mul_right _ pos
    nlinarith only [parabola s rec i late, Nat.div_mul_le_self (s i) i,
      Nat.zero_le i]
  have r := Nat.mod_lt (s i) pos
  have decomp := Nat.div_add_mod (s i) i
  have nxt : |c i| ≤ 1 := by
    have small : s (i+1)/(i+1) < s i/i+2 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos i)).mpr
      rw [rec i pos]
      nlinarith only [decomp,r,Nat.zero_le (s i / i),pos]
    have big : s i/i ≤ s (i+1)/(i+1)+1 := by
      have test : s (i+1) < (s (i+1)/(i+1)+1)*(i+1) :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos i)).mp (Nat.lt_succ_self _)
      nth_rw 1 [rec i pos] at test
      by_contra! bad
      nlinarith only [decomp, test, Nat.zero_le (s i%i), hi, pos, bad,
        Nat.mul_le_mul_right (i+1) bad]
    rw [hc, hq, hq, abs_le]
    omega
  have eq : e (i+1) = 2*e i - ((i:ℤ)+2)*c i := by
    have repr (j : ℕ) : (s j : ℤ) = j*q j+(s j%j : ℕ) := by
      rw [hq]; exact_mod_cast (Nat.div_add_mod (s j) j).symm
    have sr : (s (i+1) : ℤ) = (s i : ℤ)+(s i%i : ℕ) := by exact_mod_cast rec i pos
    rw [he i, he (i+1), hc]
    have y := repr (i+1)
    rw [Nat.cast_succ] at y
    linarith only [y, repr i, sr]
  refine ⟨?_,?_,?_,?_,?_,nxt,eq⟩
  · rw [hq]; omega
  · rw [hq]; omega
  · rw [he]; omega
  · rw [he]; omega
  · intro z
    rw [he, hq] at z
    apply miss i pos le_rfl (s i/i) (by omega)
    rw [Nat.mul_succ, Nat.mul_comm]
    omega

-- A sequence modulo h that doubles on each step is periodic by the
-- h-th step. Move the origin within the cycle to the residue of the
-- least lift. A change of lift by h is now possible in this phase only.
private lemma cycle_start {h : ℕ} (hp : 0 < h) (A : ℕ → ℤ)
    (hd : ∀ i, (h:ℤ) ∣ A (i+1)-2*A i)
    (width : ∀ i ≤ 16*h, ∀ j ≤ 16*h, A i - A j ≤ h) :
    ∃ s P : ℕ, h ≤ s ∧ s ≤ 2*h ∧ 0 < P ∧ P ≤ h ∧ A s ≡ A (s+P) [ZMOD (h:ℤ)] ∧
      ∀ i j : ℕ, s ≤ i → i ≤ 16*h → s ≤ j → j ≤ 16*h →
        A i ≡ A j [ZMOD (h:ℤ)] → A i ≠ A j → A i ≡ A s [ZMOD (h:ℤ)] := by
  have up (i j : ℕ) (he : A i ≡ A j [ZMOD (h:ℤ)]) (k : ℕ) :
      A (i+k) ≡ A (j+k) [ZMOD (h:ℤ)] := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [←Nat.add_assoc, ←Nat.add_assoc]
      exact (Int.modEq_of_dvd (hd (i+k))).symm.trans
        ((ih.mul_left 2).trans (Int.modEq_of_dvd (hd (j+k))))
  let f (i : Fin (h+1)) : Fin h :=
    ⟨(A i.val % (h:ℤ)).toNat, by
      have := Int.emod_lt_of_pos (A i.val) (by omega : 0 < (h:ℤ)); omega⟩
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have same : A a.val ≡ A b.val [ZMOD (h:ℤ)] := by
    have e : (A a.val % (h:ℤ)).toNat = (A b.val % (h:ℤ)).toNat := congrArg Fin.val eq
    have x := Int.emod_nonneg (A a.val) (by omega : (h:ℤ) ≠ 0)
    have y := Int.emod_nonneg (A b.val) (by omega : (h:ℤ) ≠ 0)
    rw [Int.ModEq]; omega
  obtain ⟨i,j,lt,hj,collision⟩ : ∃ i j, i < j ∧ j ≤ h ∧ A i ≡ A j [ZMOD (h:ℤ)] := by
    rcases lt_or_gt_of_ne ne with x|x
    · exact ⟨a.val,b.val,x,by omega,same⟩
    · exact ⟨b.val,a.val,x,by omega,same.symm⟩
  let P := j-i
  have pp : 0 < P := by unfold P; omega
  have cap : P ≤ h := by unfold P; omega
  have per (t : ℕ) (ht : h ≤ t) : A t ≡ A (t+P) [ZMOD (h:ℤ)] := by
    have v := up i j collision (t-i)
    rw [show i+(t-i) = t by omega, show j+(t-i) = t+P by unfold P; omega] at v
    exact v
  obtain ⟨m,hm,mn⟩ := exists_min_image (Icc h (16*h)) A ⟨h,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  let s := h+(m-h)%P
  have slow : h ≤ s := Nat.le_add_right _ _
  have shigh : s ≤ 2*h := by have := Nat.mod_lt (m-h) pp; unfold s; omega
  have rep (k : ℕ) : A s ≡ A (s+k*P) [ZMOD (h:ℤ)] := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc]; exact ih.trans (per _ (by omega))
  have sm : A s ≡ A m [ZMOD (h:ℤ)] := by
    have v := rep ((m-h)/P)
    rw [show s + (m-h)/P*P = m by
      unfold s
      rw [Nat.mul_comm ((m-h)/P), Nat.add_assoc, Nat.mod_add_div]
      omega] at v
    exact v
  refine ⟨s,P,slow,shigh,pp,cap,per s slow,?_⟩
  intro i j il ih jl jh he hn
  have mi := mn i (mem_Icc.mpr ⟨by omega,ih⟩)
  have mj := mn j (mem_Icc.mpr ⟨by omega,jh⟩)
  have wi := width i ih m hi
  have wj := width j jh m hi
  by_cases ai : A m = A i
  · rw [←ai]; exact sm.symm
  by_cases aj : A m = A j
  · rw [←aj] at he
    exact he.trans sm.symm
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he.dvd (by omega)
  omega

-- Credit: @dchaplinsky. Adapted from min_return in A094405.R2 to
-- require only one return modulo the denominator, with a size bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a094405.R2.lean (via LTS Wiki)
private lemma first_return {P : ℕ} (_hP : 0 < P) (a : ℕ → ℤ) {t : ℕ} (ht : 0 < t) (le : t ≤ P)
    (ha : a 0 ≡ a t [ZMOD (P:ℤ)])
    (hd : ∀ i, (P:ℤ) ∣ a (i+1) - 2*a i) (hn : ¬ (P:ℤ) ∣ a 0) :
    ∃ r : ℕ, 0 < r ∧ r ≤ P ∧ (∀ i, (P:ℤ) ∣ a (i+r)-a i) ∧
      (∀ i, 0 < i → i < r → ¬ (P:ℤ) ∣ a i - a 0) ∧
      ((P:ℤ) ∣ ((2:ℤ)^r-1)*a 0) ∧ ¬ (P:ℤ) ∣ (r:ℤ)*a 0 := by
  have advance (i k : ℕ) : (2:ℤ)^k * a i ≡ a (i+k) [ZMOD (P:ℤ)] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← Nat.add_assoc]
      exact (ih.mul_left 2).trans (Int.modEq_of_dvd (hd (i+k)))
  have init (k : ℕ) : (2:ℤ)^k * a 0 ≡ a k [ZMOD (P:ℤ)] := by
    simpa using advance 0 k
  have propagate (i j : ℕ) (h : a i ≡ a j [ZMOD (P:ℤ)]) (t : ℕ) :
      a (i+t) ≡ a (j+t) [ZMOD (P:ℤ)] :=
    (advance i t).symm.trans ((h.mul_left _).trans (advance j t))
  have existsR : ∃ r : ℕ, 0 < r ∧ a 0 ≡ a r [ZMOD (P:ℤ)] :=
    ⟨t, ht, ha⟩
  let r := Nat.find existsR
  obtain ⟨hr, hret⟩ : 0 < r ∧ a 0 ≡ a r [ZMOD (P:ℤ)] := Nat.find_spec existsR
  have per (i : ℕ) : a i ≡ a (i+r) [ZMOD (P:ℤ)] := by
    simpa only [zero_add, Nat.add_comm r] using propagate 0 r hret i
  have first (i : ℕ) (hi : 0 < i) (lt : i < r) : ¬ (P:ℤ) ∣ a i - a 0 :=
    fun d => Nat.find_min existsR lt ⟨hi, Int.modEq_of_dvd d⟩
  refine ⟨r, hr, (Nat.find_min' existsR ⟨ht,ha⟩).trans le, fun i => (per i).dvd, first, ?_, ?_⟩
  · rw [sub_mul, one_mul]
    exact (hret.trans (init r).symm).dvd
  -- If r annihilates a 0, each residue in the cycle has a coefficient
  -- in Fin r. Minimality forces all these coefficients to be distinct.
  intro ann
  let f (i : Fin r) : Fin r := ⟨2^i.val % r, Nat.mod_lt _ hr⟩
  have repr (i : Fin r) : ((f i).val:ℤ) * a 0 ≡ a i.val [ZMOD (P:ℤ)] := by
    refine Int.ModEq.trans ?_ (init i.val)
    have div : ((f i).val:ℤ) + (r:ℤ) * ((2^i.val / r : ℕ):ℤ) = (2:ℤ)^i.val := by
      have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (2^i.val) r)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
      exact e
    rw [Int.modEq_iff_dvd, ← sub_mul, ← div, add_sub_cancel_left, mul_right_comm]
    exact dvd_mul_of_dvd_left ann _
  have distinct (i j : Fin r) (lt : i < j) (eq : f i = f j) : False := by
    have hi := repr i
    rw [eq] at hi
    have e := propagate i.val j.val (hi.symm.trans (repr j)) (r-i.val)
    rw [Nat.add_sub_of_le i.isLt.le, show j.val+(r-i.val) = j.val-i.val+r by omega] at e
    exact first (j.val-i.val) (by omega) (by omega)
      ((hret.trans e).trans (per _).symm).dvd
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (distinct i j lt e).elim
    · exact eq
    · exact (distinct j i gt e.symm).elim
  -- Coefficient zero would then occur, forcing zero at the return.
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨0,hr⟩
  have e := repr i
  rw [hi] at e
  have hz : (P:ℤ) ∣ a i.val := e.dvd_iff.mp (by simp)
  have last := (advance i.val (r-i.val)).dvd_iff.mp (dvd_mul_of_dvd_right hz _)
  rw [Nat.add_sub_of_le i.isLt.le] at last
  exact hn (hret.dvd_iff.mpr last)

-- The finite version of the intercept obstruction takes only four
-- periods after the initial coincidence, by the explicit error bound.
-- The periodic predecessor of this telescoping argument is gap_zero
-- of @dchaplinsky in A094405.R2.
private lemma finite_drift {h r : ℕ} (hp : 0 < h) (hr : 0 < r) (V B : ℕ → ℤ)
    (hb : ∀ i ≤ 5, ∀ j ≤ 5, B i - B j ≤ h) (hv : |V 4| ≤ 2*h)
    (step : ∀ i < 4, V (i+1)=2^r*V i-(B (i+2)-B (i+1)))
    (div : (h:ℤ) ∣ ((2:ℤ)^r-1)*V 0) : V 0 = 0 := by
  have bound (W C : ℕ → ℤ)
      (box : ∀ i ≤ 5, ∀ j ≤ 5, C i - C j ≤ h) (last : W 4 ≤ 2*h)
      (rule : ∀ i < 4, W (i+1)=2^r*W i-(C (i+2)-C (i+1)))
      (mult : (h:ℤ) ∣ ((2:ℤ)^r-1)*W 0) : W 0 ≤ 0 := by
    by_contra! pos
    have fac : 0 < (2:ℤ)^r - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) hr.ne')
    have first := Int.le_of_dvd (mul_pos fac pos) mult
    have grow (k : ℕ) (hk : k ≤ 4) :
        W 0 ≤ W k ∧ W 0 + C 1 + (k:ℤ)*h ≤ W k + C (k+1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨a,b⟩ := ih (by omega)
        have low := first.trans (mul_le_mul_of_nonneg_left a fac.le)
        have gain : W k + C (k+1) + h ≤ W (k+1) + C (k+2) := by
          rw [rule k (by omega)]
          linarith only [low]
        have lim := box (k+2) (by omega) (k+1) (by omega)
        rw [Nat.cast_succ,add_mul,one_mul,show k+1+1=k+2 by rfl]
        omega
    have last4 := (grow 4 le_rfl).2
    norm_num at last4
    have := box 5 le_rfl 1 (by decide)
    omega
  apply le_antisymm (bound V B hb (abs_le.mp hv).2 step div)
  apply neg_nonpos.mp
  refine bound (fun i => -V i) (fun i => -B i) ?_ ?_ ?_ ?_
  · intro i hi j hj
    have := hb j hj i hi
    omega
  · exact neg_le.mp (abs_le.mp hv).1
  · intro k hk
    rw [step k hk]; ring
  · rw [mul_neg]
    exact dvd_neg.mpr div

private lemma grid_obstruction {h : ℕ} (hp : 0 < h) (n : ℤ) (A F : ℕ → ℤ)
    (hd : ∀ i, (h:ℤ) ∣ A (i+1)-2*A i)
    (width : ∀ i ≤ 16*h, ∀ j ≤ 16*h, A i-A j ≤ h)
    (hn : ∀ i ≤ 2*h, ¬ (h:ℤ) ∣ A i)
    (hf : ∀ i ≤ 16*h, |F i| ≤ h)
    (he : ∀ i < 16*h, F (i+1) = 2*F i - A (i+1))
    (hm : ∀ i, (h:ℤ) ∣ F i + (n+i)*A i) : False := by
  obtain ⟨s,P,sl,sh,pp,ph,same,edge⟩ := cycle_start hp A hd width
  let a (i : ℕ) := A (s+i)
  let f (i : ℕ) := F (s+i)
  obtain ⟨r,pr,rh,ret,first,fac,fail⟩ := first_return hp a pp ph
    (by simpa only [a,Nat.add_zero] using same)
    (fun i => by unfold a; rw [←Nat.add_assoc]; exact hd _)
    (by simpa only [a,Nat.add_zero] using hn s sh)
  have shift (i k : ℕ) : (h:ℤ) ∣ a (i+k*r)-a i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,←sub_add_sub_cancel _ (a (i+k*r)) (a i)]
      exact dvd_add (ret _) ih
  have inner (k j : ℕ) (hk : k < 4) (lo : 0 < j) (hi : j < r) :
      a (k*r+j+r) = a (k*r+j) := by
    by_contra ne
    have bound : s + (k*r+j+r) ≤ 16*h := by
      have := Nat.mul_le_mul (show k ≤ 4 by omega) rh
      omega
    have x : A (s+(k*r+j)) ≡ A s [ZMOD (h:ℤ)] :=
      edge _ _ (by omega) (by omega) (by omega) bound (Int.modEq_of_dvd (ret (k*r+j))) (Ne.symm ne)
    have nd : (h:ℤ) ∣ a (k*r+j)-a 0 := by
      simpa only [a,Nat.add_zero] using x.symm.dvd
    have h' := shift j k
    rw [Nat.add_comm j] at h'
    exact first j lo hi (by simpa only [sub_sub_sub_cancel_left] using dvd_sub nd h')
  let v (i : ℕ) := f (i+r)-f i
  have vstep (i : ℕ) (hi : s+(i+r) < 16*h) :
      v (i+1) = 2*v i - (a (i+1+r)-a (i+1)) := by
    unfold v a f
    rw [show i+1+r=i+r+1 by omega,←Nat.add_assoc s (i+r),←Nat.add_assoc s i 1,
      he (s+(i+r)) hi,he (s+i) (by omega)]
    ring
  have within (k j : ℕ) (hk : k < 4) (hj : j < r) :
      v (k*r+j) = (2:ℤ)^j*v (k*r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have bound := Nat.mul_le_mul (show k ≤ 4 by omega) rh
      rw [← Nat.add_assoc, vstep _ (by omega), Nat.add_assoc (k*r) j 1,
        inner k (j+1) hk (by omega) hj, ih (by omega),pow_succ]
      ring
  let V (k : ℕ) := v (k*r)
  let B (k : ℕ) := a (k*r)
  have rule (k : ℕ) (hk : k < 4) :
      V (k+1) = 2^r * V k - (B (k+2)-B (k+1)) := by
    have bound := Nat.mul_le_mul (show k ≤ 4 by omega) rh
    have idx : k*r+(r-1)+1 = (k+1)*r := by rw [Nat.succ_mul]; omega
    have h' := vstep (k*r+(r-1)) (by omega)
    rw [within k (r-1) hk (by omega),idx,←Nat.succ_mul] at h'
    have pow : (2:ℤ)^r = 2^(r-1)*2 := by rw [←pow_succ, Nat.sub_add_cancel pr]
    unfold V B
    rw [h',pow]
    ring
  have divf (i : ℕ) : (h:ℤ) ∣ f i + (n+s+i)*a i := by
    simpa only [f,a,Nat.cast_add,add_assoc] using hm (s+i)
  have rem : (h:ℤ) ∣ V 0 + (r:ℤ)*a 0 := by
    unfold V v
    simp only [zero_mul,zero_add]
    have d := dvd_sub (dvd_sub (divf r) (divf 0))
      (dvd_mul_of_dvd_right (ret 0) (n+s+r))
    simp only [zero_add,Nat.cast_zero,add_zero] at d
    rw [show f r-f 0+(r:ℤ)*a 0 =
      (f r+(n+s+r)*a r-(f 0+(n+s)*a 0))-(n+s+r)*(a r-a 0) by ring]
    exact d
  have mult : (h:ℤ) ∣ ((2:ℤ)^r-1)*V 0 := by
    have d := dvd_sub (dvd_mul_of_dvd_right rem ((2:ℤ)^r-1)) (dvd_mul_of_dvd_right fac (r:ℤ))
    rw [show ((2:ℤ)^r-1)*V 0 = (2^r-1)*(V 0+(r:ℤ)*a 0)-(r:ℤ)*((2^r-1)*a 0) by ring]
    exact d
  have box (i : ℕ) (hi : i ≤ 5) (j : ℕ) (hj : j ≤ 5) : B i - B j ≤ h := by
    exact width _ (by have := Nat.mul_le_mul hi rh; omega) _
      (by have := Nat.mul_le_mul hj rh; omega)
  have last : |V 4| ≤ 2*h := by
    have a1 := abs_le.mp (hf (s+(4*r+r)) (by omega))
    have a2 := abs_le.mp (hf (s+4*r) (by omega))
    unfold V v f
    rw [abs_le]
    omega
  have zero := finite_drift hp pr V B box last rule mult
  rw [zero,zero_add] at rem
  exact fail rem

private lemma strip_width {h t : ℕ} (hp : 0 < h) (room : 32*h*h ≤ t)
    (q e A F : ℕ → ℤ)
    (walk : ∀ i < 16*h, |q (i+1) - q i| ≤ 1)
    (strip : ∀ i ≤ 16*h, -q i ≤ e i ∧ e i < (t:ℤ)+i-q i)
    (repr : ∀ i, F i = h*e i - ((t:ℤ)+i+2)*A i)
    (ha : ∀ i ≤ 16*h, |A i| ≤ h) (hf : ∀ i ≤ 16*h, |F i| ≤ h)
    (i : ℕ) (hi : i ≤ 16*h) (j : ℕ) (hj : j ≤ 16*h) : A i-A j ≤ h := by
  have err : ((j:ℤ)-i)*A j ≤ 16*h*h := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul (show |(j:ℤ)-i| ≤ 16*h by rw [abs_le]; omega)
      (ha j hj) (abs_nonneg _) (by omega)
  by_contra! gt
  have ar : ((t:ℤ)+i+2)*((h:ℤ)+1) ≤ ((t:ℤ)+i+2)*(A i-A j) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have a := abs_le.mp (hf i hi)
  have b := abs_le.mp (hf j hj)
  have r : 32*(h:ℤ)*h ≤ t := by exact_mod_cast room
  have cross (a b : ℕ) (ab : a ≤ b) (bh : b ≤ 16*h) : |q b-q a| ≤ (b:ℤ)-a := by
    induction b, ab using Nat.le_induction with
    | base => simp
    | succ b ab ih =>
      have x := abs_le.mp (walk b bh)
      have y := abs_le.mp (ih (by omega))
      rw [abs_le,Nat.cast_succ]
      omega
  have change : q j-q i ≤ 16*h := by
    rcases le_total i j with ij|ji
    · have := abs_le.mp (cross i j ij hj); omega
    · have := abs_le.mp (cross j i ji hi); omega
  have gd : e i - e j ≤ (t:ℤ)+i+16*h-1 := by
    have x := (strip i hi).2
    have y := (strip j hj).1
    omega
  linarith only [mul_le_mul_of_nonneg_left gd (Int.natCast_nonneg h),
    err, ar, a.1, b.2, r, repr i, repr j, Int.natCast_nonneg h, Int.natCast_nonneg i]

private lemma no_multiple {h t : ℕ} (hp : 0 < h) (e A F : ℕ → ℤ)
    (size : ∀ i ≤ 16*h, |e i| ≤ (t:ℤ)+i ∧ e i ≠ 0)
    (repr : ∀ i, F i = h*e i - ((t:ℤ)+i+2)*A i)
    (hd : ∀ i, (h:ℤ) ∣ A (i+1)-2*A i)
    (he : ∀ i < 16*h, F (i+1) = 2*F i - A (i+1))
    (hf : ∀ i ≤ 16*h, |F i| ≤ h) (i : ℕ) (hi : i ≤ 2*h) : ¬ (h:ℤ) ∣ A i := by
  have zero (j : ℕ) (hj : j ≤ 16*h) (hm : (h:ℤ) ∣ A j) : A j = 0 := by
    have z := abs_le.mp (hf j hj)
    have xy := abs_le.mp (size j hj).1
    have lt : |A j| < h := by
      rw [abs_lt]
      constructor
      · by_contra! low
        linarith only [mul_le_mul_of_nonneg_left low (show 0 ≤ (t:ℤ)+j+2 by omega),
          mul_le_mul_of_nonneg_left xy.1 (Int.natCast_nonneg h), repr j, z.2,
          show (0:ℤ)<h by omega]
      · by_contra! high
        linarith only [mul_le_mul_of_nonneg_left high (show 0 ≤ (t:ℤ)+j+2 by omega),
          mul_le_mul_of_nonneg_left xy.2 (Int.natCast_nonneg h), repr j, z.1,
          show (0:ℤ)<h by omega]
    rw [abs_lt] at lt
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (by omega)
  intro hm
  have a := zero i (by omega) hm
  have b := zero (i+1) (by omega) (by simpa [a] using hd i)
  have large : (h:ℤ) ≤ |F i| := by
    rw [repr,a,mul_zero,sub_zero,abs_mul,abs_of_nonneg (Int.natCast_nonneg h)]
    have nz := (size i (by omega)).2
    exact le_mul_of_one_le_right (by omega) (by rw [le_abs]; omega)
  have small := hf (i+1) (by omega)
  rw [he i (by omega),b,sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)] at small
  omega

-- Backwards contraction. An excess of one in an integral slope
-- would grow beyond the endpoint bound.
private lemma shrink (x : ℕ → ℤ) {r : ℕ} {h : ℤ} (hp : 0 ≤ h)
    (step : ∀ i < r, |x (i+1) - 2*x i| ≤ h) (last : |x r| < 2^r) : |x 0| ≤ h := by
  by_contra! bad
  have big (i : ℕ) (hi : i ≤ r) : h + (2:ℤ)^i ≤ |x i| := by
    induction i with
    | zero => rw [pow_zero]; omega
    | succ i ih =>
      have u := ih (by omega)
      have v := abs_le.mp (step i hi)
      rw [pow_succ]
      rcases le_abs.mp u with p|p
      · exact le_abs.mpr (Or.inl (by omega))
      · exact le_abs.mpr (Or.inr (by omega))
  have := big r le_rfl
  omega

-- A matching word supplies a rational slope with denominator the
-- distance between its two occurrences. Two such local slopes agree
-- exactly on a sufficiently long overlap, by integrality after clearing
-- denominators. No restriction on the prime factors of the distance.
private lemma overlap {N h g r : ℕ} (pn : 1 ≤ N) (ph : h ≤ N) (pg : 0 < g) (gn : g ≤ N)
    (room : 12*(N:ℤ)^3 < 2^r) (A B c : ℕ → ℤ)
    (rule : ∀ i ≤ r, A (i+1)=2*A i-h*c i)
    (other : ∀ i ≤ r, B (i+1)=2*B i-g*c i)
    (old : |A r| ≤ 6*(N:ℤ)^2) (small : ∀ i ≤ r+1, |B i| ≤ 6*(N:ℤ)) :
    |A (r+1)| ≤ 6*(N:ℤ)^2 := by
  let D := fun i => (g:ℤ)*A i - h*B i
  have step (i : ℕ) (hi : i ≤ r) : D (i+1) = 2*D i := by
    unfold D
    rw [rule i hi,other i hi]
    ring
  have bound : |D r| < 2^r := by
    have ag : |(g:ℤ)*A r| ≤ (N:ℤ)*(6*N^2) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg g)]
      exact mul_le_mul (by omega) old (abs_nonneg _) (Int.natCast_nonneg _)
    have bh : |(h:ℤ)*B r| ≤ (N:ℤ)*(6*N) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
      exact mul_le_mul (by omega) (small r (by omega)) (abs_nonneg _) (Int.natCast_nonneg _)
    apply lt_of_le_of_lt _ room
    exact (abs_sub _ _).trans (by
      have z : (N:ℤ)^2 ≤ (N:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
      linarith only [z,ag,bh])
  have zero : D 0 = 0 := by
    have := shrink D le_rfl (fun i hi => by rw [step i hi.le]; simp) bound
    exact abs_nonpos_iff.mp this
  have all (i : ℕ) (hi : i ≤ r+1) : D i = 0 := by
    induction i with
    | zero => exact zero
    | succ i ih => rw [step _ (by omega), ih (by omega),mul_zero]
  have eq : (g:ℤ)*A (r+1) = h*B (r+1) := sub_eq_zero.mp (all _ le_rfl)
  have y := congrArg abs eq
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg g),
    abs_of_nonneg (Int.natCast_nonneg h)] at y
  have a := le_mul_of_one_le_left (abs_nonneg (A (r+1))) (by omega : (1:ℤ) ≤ g)
  rw [y] at a
  exact a.trans ((mul_le_mul (show (h:ℤ) ≤ N by omega) (small _ le_rfl) (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by nlinarith))

private lemma slide {N h r K : ℕ} (pn : 1 ≤ N) (ph : h ≤ N)
    (room : 12*(N:ℤ)^3 < 2^r) (A c : ℕ → ℤ)
    (rule : ∀ i, A (i+1)=2*A i-h*c i)
    (init : ∀ i ≤ r+1, |A i| ≤ 6*(N:ℤ))
    (localSlope : ∀ k ≤ K, ∃ g : ℕ, ∃ B : ℕ → ℤ, 0 < g ∧ g ≤ N ∧
      (∀ i ≤ r+1, |B i| ≤ 6*(N:ℤ)) ∧ (∀ i ≤ r, B (i+1)=2*B i-g*c (k+i))) :
    ∀ k ≤ K, ∀ i ≤ r+1, |A (k+i)| ≤ 6*(N:ℤ)^2 := by
  intro k hk
  induction k with
  | zero =>
    intro i hi
    rw [zero_add]
    apply le_trans (init i hi)
    nlinarith [show (1:ℤ) ≤ N by omega]
  | succ k ih =>
    intro i hi
    by_cases last : i = r+1
    · subst i
      obtain ⟨g,B,pg,gn,small,other⟩ := localSlope (k+1) hk
      exact overlap pn ph pg gn room (fun j => A (k+1+j)) B (fun j => c (k+1+j))
        (fun j _ => by rw [←Nat.add_assoc]; exact rule _) other
        (by rw [show k+1+r=k+(r+1) by omega]; exact ih (by omega) _ le_rfl) small
    · rw [show k+1+i=k+(i+1) by omega]
      exact ih (by omega) _ (by omega)

private lemma locked {N h t G : ℕ} (pn : 1 ≤ N) (hp : 0 < h) (ph : h ≤ N)
    (room : 32*h*h ≤ t) (fits : t+16*h+4*G+1 ≤ 3*N)
    (wide : 8*(N:ℤ) < 2^G)
    (q e c : ℕ → ℤ)
    (sweep : ∀ i ≤ 16*h+4*G, -q i ≤ e i ∧ e i < (t:ℤ)+i-q i ∧
      |e i| ≤ (t:ℤ)+i ∧ e i ≠ 0 ∧ |c i| ≤ 1 ∧ c i = q (i+1)-q i ∧
      e (i+1)=2*e i-((t:ℤ)+i+2)*c i)
    (initial : ∃ b : ℕ → ℤ, (∀ i ≤ 4*G+1, |b i| ≤ 6*(N:ℤ)) ∧
      (∀ i ≤ 4*G, b (i+1)=2*b i-h*c i))
    (localSlope : ∀ k ≤ 16*h, ∃ g : ℕ, ∃ b : ℕ → ℤ, 0 < g ∧ g ≤ N ∧
      (∀ i ≤ 4*G+1, |b i| ≤ 6*(N:ℤ)) ∧ (∀ i ≤ 4*G, b (i+1)=2*b i-g*c (k+i))) :
    False := by
  have growth : 12*(N:ℤ)^2 < 2^(2*G) := by
    rw [Nat.mul_comm 2 G, pow_mul]
    nlinarith [show (1:ℤ) ≤ N by omega]
  have length : 12*(N:ℤ)^3 < 2^(4*G) := by
    rw [show 4*G = (2*G)*2 by omega,pow_mul]
    have sq := pow_le_pow_right₀ (show (1:ℤ) ≤ N by omega) (show 3 ≤ 4 by decide)
    nlinarith only [sq, pow_nonneg (Int.natCast_nonneg N) 4,
      pow_lt_pow_left₀ growth (by positivity) (show 2 ≠ 0 by decide)]
  obtain ⟨b,bb,br⟩ := initial
  let A : ℕ → ℤ := Nat.rec (b 0) (fun i z => 2*z - h*c i)
  have rule (i : ℕ) : A (i+1)=2*A i-h*c i := by rfl
  have eq (i : ℕ) (hi : i ≤ 4*G+1) : A i = b i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [rule,br _ (by omega),ih (by omega)]
  have slid := slide pn ph length A c rule
    (fun i hi => by rw [eq i hi]; exact bb i hi) localSlope
  have scaled (k : ℕ) (hk : k ≤ 16*h) (j : ℕ) (hj : j ≤ 2*G) :
      |A (k+j)| ≤ h := by
    apply shrink (fun a => A (k+j+a)) (r:=2*G) (Int.natCast_nonneg h)
    · intro a ha
      rw [←Nat.add_assoc,rule,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
        abs_of_nonneg (Int.natCast_nonneg h)]
      exact mul_le_of_le_one_right (Int.natCast_nonneg h)
        (sweep (k+j+a) (by omega)).2.2.2.2.1
    · rw [Nat.add_assoc]
      exact lt_of_le_of_lt (slid k hk (j+2*G) (by omega)) (by linarith only [growth, sq_nonneg (N:ℤ)])
  let F := fun i => (h:ℤ)*e i-((t:ℤ)+i+2)*A i
  have affine (i : ℕ) (hi : i ≤ 16*h+4*G) : F (i+1)=2*F i - A (i+1) := by
    unfold F
    rw [(sweep i hi).2.2.2.2.2.2, rule i, Nat.cast_succ]
    ring
  have small (k : ℕ) (hk : k ≤ 16*h) : |F k| ≤ h := by
    apply shrink (fun a => F (k+a)) (r:=2*G) (Int.natCast_nonneg h)
    · intro a ha
      rw [←Nat.add_assoc,affine _ (by omega),sub_right_comm,sub_self,zero_sub,abs_neg,
        Nat.add_assoc]
      exact scaled k hk (a+1) ha
    · apply lt_of_le_of_lt _ growth
      unfold F
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg h),
        abs_of_nonneg (by omega : (0:ℤ) ≤ t+↑(k+2*G)+2)]
      have a : |e (k+2*G)| ≤ 3*(N:ℤ) :=
        (sweep _ (by omega : k+2*G ≤ 16*h+4*G)).2.2.1.trans (by omega)
      have b1 := mul_le_mul (show (h:ℤ) ≤ N by omega) a (abs_nonneg _) (Int.natCast_nonneg _)
      have b2 := mul_le_mul (show (t:ℤ)+↑(k+2*G)+2 ≤ 5*(N:ℤ) by omega)
        (scaled k hk _ le_rfl) (abs_nonneg _) (by omega)
      have b3 := mul_le_mul_of_nonneg_left (show (h:ℤ) ≤ N by omega) (show (0:ℤ) ≤ 5*N by omega)
      linarith only [b1,b2,b3,sq_nonneg (N:ℤ)]
  have hd (i : ℕ) : (h:ℤ) ∣ A (i+1)-2*A i := by rw [rule i]; exact ⟨-c i, by ring⟩
  have widths := strip_width hp room q e A F
    (fun i hi => by
      obtain ⟨_,_,_,_,hs,hc,_⟩ := sweep i (by omega)
      rwa [←hc])
    (fun i hi => ⟨(sweep i (by omega)).1,(sweep i (by omega)).2.1⟩)
    (fun _ => rfl) (fun i hi => scaled i hi 0 (by omega)) small
  have nz := no_multiple (t:=t) hp e A F
    (fun i hi => ⟨(sweep i (by omega)).2.2.1,(sweep i (by omega)).2.2.2.1⟩)
    (fun _ => rfl) hd (fun i hi => affine i (by omega)) small
  exact grid_obstruction hp (t+2) A F hd widths nz small
    (fun i hi => affine i (by omega)) (fun i => ⟨e i,by unfold F; ring⟩)

-- There are at most R singleton occurrences. One out of R+1 disjoint
-- intervals therefore consists entirely of matched positions. Its
-- first R+1 words also supply a short matching displacement.
private lemma matched_chunk {α : Type} {R N : ℕ} (pr : 1 ≤ R) (scale : 1024*R*R ≤ N)
    (f : ℕ → α) (S : Finset α) (hs : S.card ≤ R)
    (mem : ∀ i, N ≤ i → i ≤ 2*N → f i ∈ S) :
    ∃ t h : ℕ, N ≤ t ∧ 0 < h ∧ h ≤ R ∧ t+16*h ≤ 2*N ∧ f t = f (t+h) ∧
      ∀ k ≤ 16*h, ∃ j, N ≤ j ∧ j ≤ 2*N ∧ j ≠ t+k ∧ f j = f (t+k) := by
  let start := fun z : ℕ => N+(20*R+1)*z
  have fits (z i : ℕ) (hz : z ≤ R) (hi : i ≤ 20*R) : start z+i ≤ 2*N := by
    unfold start
    nlinarith only [scale,hi,Nat.mul_le_mul_left (20*R+1) hz,
      Nat.mul_le_mul_left R pr, Nat.zero_le R]
  have low (z i : ℕ) : N ≤ start z+i := by unfold start; omega
  have pigeon (p : ℕ → ℕ) (a : ∀ i ≤ R, N ≤ p i) (b : ∀ i ≤ R, p i ≤ 2*N) :
      ∃ i j : ℕ, i < j ∧ j ≤ R ∧ f (p i) = f (p j) := by
    have le : S.card < (range (R+1)).card := by rw [card_range]; omega
    obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to le
      (f:=fun i => f (p i)) (fun i hi => mem _ (a i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (b i (Nat.le_of_lt_succ (mem_range.mp hi))))
    rw [mem_range] at hi hj
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j,lt,by omega,eq⟩
    · exact ⟨j,i,gt,by omega,eq.symm⟩
  obtain ⟨z,hz,good⟩ : ∃ z ≤ R, ∀ i ≤ 20*R,
      ∃ j, N ≤ j ∧ j ≤ 2*N ∧ j ≠ start z+i ∧ f j=f (start z+i) := by
    by_contra! bad
    choose! p hp single using bad
    obtain ⟨a,b,ab,bR,eq⟩ := pigeon (fun i => start i+p i) (fun i _ => low _ _)
      (fun i hi => fits _ _ hi (hp i hi))
    have sep : start a+p a < start b+p b := by
      have u := hp a (by omega)
      have z1 := Nat.mul_le_mul_left (20*R+1) ab
      rw [Nat.mul_succ] at z1
      unfold start
      omega
    exact single a (by omega) _ (low b _) (fits b _ bR (hp _ bR)) sep.ne' eq.symm
  obtain ⟨a,b,ab,bR,eq⟩ := pigeon (fun i => start z+i) (fun i _ => low z i)
    (fun i hi => fits z i hz (by omega))
  refine ⟨start z+a,b-a,low z a,by omega,by omega,?_,?_,?_⟩
  · rw [Nat.add_assoc]; exact fits z _ hz (by omega)
  · rw [show start z+a+(b-a)=start z+b by omega]; exact eq
  · intro k hk
    rw [Nat.add_assoc]
    exact good _ (by omega)

private lemma local_model {N L : ℕ} (fit : L+1 ≤ N) (e c : ℕ → ℤ)
    (rule : ∀ i, N ≤ i → i ≤ 3*N →
      |e i| ≤ i ∧ e (i+1) = 2*e i-((i:ℤ)+2)*c i)
    {x y t : ℕ} (hx : N ≤ x) (hxy : x < y) (hy : y ≤ 2*N)
    (xw : ∀ j ≤ L, c (x+j)=c (t+j)) (yw : ∀ j ≤ L, c (y+j)=c (t+j)) :
    ∃ b : ℕ → ℤ, (∀ j ≤ L+1, |b j| ≤ 6*(N:ℤ)) ∧
      (∀ j ≤ L, b (j+1) = 2*b j-((y-x:ℕ):ℤ)*c (t+j)) := by
  refine ⟨fun j => e (y+j)-e (x+j),?_,?_⟩
  · intro j hj
    exact (abs_sub _ _).trans (by
      have a := (rule (y+j) (by omega) (by omega)).1
      have b := (rule (x+j) (by omega) (by omega)).1
      omega)
  · intro j hj
    dsimp only
    rw [←Nat.add_assoc,←Nat.add_assoc,
      (rule (y+j) (by omega) (by omega)).2, (rule (x+j) (by omega) (by omega)).2,
      xw j hj, yw j hj,Nat.cast_add,Nat.cast_add,Nat.cast_sub hxy.le]
    ring

-- The number of distinct signed words in a single interval must
-- exceed R. Their length grows only logarithmically in the interval.
theorem many_words {q e c : ℕ → ℤ} {N R G : ℕ} (pr : 1 ≤ R) (scale : 1024*R*R ≤ N)
    (fit : 4*G+1 ≤ N) (wide : 8*(N:ℤ) < 2^G)
    (hc : ∀ i, c i = q (i+1)-q i)
    (ctrl : ∀ i ≥ N, i ≤ 3*N → 3 ≤ q i ∧ 2*q i ≤ i ∧ -q i ≤ e i ∧ e i < (i:ℤ)-q i ∧
      e i ≠ 0 ∧ |c i| ≤ 1 ∧ e (i+1) = 2*e i - ((i:ℤ)+2)*c i)
    (S : Finset (Fin (4*G+1) → ℤ))
    (mem : ∀ i, N ≤ i → i ≤ 2*N → (fun j : Fin (4*G+1) => c (i+j.val)) ∈ S) :
    R < S.card := by
  by_contra! small
  let f (i : ℕ) := fun j : Fin (4*G+1) => c (i+j.val)
  obtain ⟨t,h,low,hp,hr,hil,eq,good⟩ := matched_chunk pr scale f S small mem
  have rule (i : ℕ) (hi : N ≤ i) (hj : i ≤ 3*N) :
      |e i| ≤ i ∧ e (i+1)=2*e i-((i:ℤ)+2)*c i := by
    obtain ⟨a,b,z,w,_,_,r⟩ := ctrl i hi hj
    exact ⟨by rw [abs_le]; omega,r⟩
  have same {x y : ℕ} (w : f x=f y) (j : ℕ) (hj : j ≤ 4*G) : c (x+j)=c (y+j) :=
    congrFun w ⟨j,by omega⟩
  have size : 32*h*h ≤ t := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hr) hr
    nlinarith only [this,scale,low,Nat.zero_le (R*R)]
  have pn : 1 ≤ N := by omega
  have ph : h ≤ N := by omega
  apply locked pn hp ph size (by omega : t+16*h+4*G+1 ≤ 3*N) wide
    (fun i => q (t+i)) (fun i => e (t+i)) (fun i => c (t+i))
  · intro i hi
    have a := ctrl (t+i) (by omega) (by omega)
    rw [Nat.cast_add] at a
    obtain ⟨u,v,w,x,y,z,l⟩ := a
    rw [←Nat.add_assoc]
    exact ⟨w,x,by rw [abs_le]; omega,y,z,hc _,l⟩
  · have p := local_model fit e c rule low (by omega : t < t+h) (by omega)
      (fun _ _ => rfl) (same eq.symm)
    rw [show t+h-t=h by omega] at p
    exact p
  · intro k hk
    obtain ⟨j,lj,hj,ne,copy⟩ := good k hk
    simp only [←Nat.add_assoc t k]
    rcases lt_or_gt_of_ne ne with lt|gt
    · obtain ⟨b,bb,br⟩ := local_model fit e c rule lj lt (by omega)
        (same copy) (fun _ _ => rfl)
      exact ⟨t+k-j,b,by omega,by omega,bb,br⟩
    · obtain ⟨b,bb,br⟩ := local_model fit e c rule (by omega) gt hj
        (fun _ _ => rfl) (same copy)
      exact ⟨j-(t+k),b,by omega,by omega,bb,br⟩

-- A single inequality at a fixed time decides whether the eventual
-- increment belongs to [0,D]. The factor of the logarithmic term is
-- one, including for trajectories whose ordinary quotient decreases.
theorem one_probe (s : ℕ → ℕ) (rec : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    {T D : ℕ} (wide : (Nat.log 2 T+10)*D + 2*Nat.log 2 T + 18 < T) :
    (∃ d ≤ D, ∃ m : ℕ, ∀ i ≥ m, s (i+1) = s i + d) ↔ s T ≤ D*(T+1) := by
  have lt : 2*D < T := by rw [Nat.add_mul] at wide; omega
  constructor
  · rintro ⟨d,hd,m,tail⟩
    by_contra! high
    have up := strict_barrier s rec lt high (T+m+1) (by omega)
    have eq := tail_line s rec (by omega : 1 ≤ m+1)
      (fun i hi => tail i (by omega)) (T+m+1) (by omega)
    rw [eq] at up
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ hd)) up
  · intro below
    have hit : ∃ i, 1 ≤ i ∧ i ≤ T ∧ ∃ b, b < i ∧ s i = b*(i+1) := by
      by_contra! miss
      have bd := floor_bound s rec T miss
      have low : s T/(T+1) ≤ D :=
        (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact below))
      have test := Nat.mul_le_mul_left (Nat.log 2 T+10) low
      omega
    obtain ⟨i,ip,it,b,bi,lock⟩ := hit
    have yes := captured s rec bi lock
    have eq := tail_line s rec ip yes T it
    rw [eq] at below
    exact ⟨b,Nat.le_of_mul_le_mul_right below (by omega),i,yes⟩

theorem probe_time (D : ℕ) :
    let L := Nat.log 2 (D+2) + Nat.log 2 (Nat.log 2 (D+2)+1) + 5
    let T := (L+10)*D + 2*L + 19
    (Nat.log 2 T+10)*D + 2*Nat.log 2 T + 18 < T := by
  let k := Nat.log 2 (D+2)
  let e := Nat.log 2 (k+1)
  let L := k+e+5
  let T := (L+10)*D + 2*L + 19
  change (Nat.log 2 T + 10)*D + 2*Nat.log 2 T + 18 < T
  have hd : D+2 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hk : k+1 < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hd hk
  have he : e < 2^e := Nat.lt_two_pow_self
  have size : L+10 ≤ 16*2^e := by unfold L; omega
  have small : T < 2^L := by
    have p := Nat.mul_le_mul size hd.le
    unfold T L
    rw [pow_add,pow_add]
    unfold L at p
    nlinarith only [p]
  have log : Nat.log 2 T ≤ L := by
    have := Nat.log_lt_of_lt_pow (by omega : T ≠ 0) small
    omega
  have := Nat.mul_le_mul_right D (Nat.add_le_add_right log 10)
  unfold T at *
  omega

theorem fast_test (n D : ℕ) :
    let L := Nat.log 2 (D+2) + Nat.log 2 (Nat.log 2 (D+2)+1) + 5
    let T := (L+10)*D + 2*L + 19
    (∃ d ≤ D, ∃ m : ℕ, ∀ i ≥ m, seqB n (i+1) = seqB n i + d) ↔
      seqB n (T-1) ≤ D*(T+1) := by
  refine Iff.trans ?_ (one_probe (fun i => seqB n (i-1)) (sequence_step n) (probe_time D))
  exact exists_congr (fun d => and_congr_right (fun _ => arith_iff n d))

theorem sign_bound (s : ℕ → ℕ) (rec : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    (N : ℕ) (miss : ∀ i, 1 ≤ i → i ≤ 3*N → ∀ d, d < i → s i ≠ d*(i+1))
    (large : 1024 ≤ N) (late : 21*(s 1+1)+66 ≤ N) :
    let q := fun i => s i / i
    let L := 4*(Nat.log 2 (8*N)+1)+1
    let up := (Icc N (2*N)).image (fun i => fun j : Fin L => decide (q (i+j.val) < q (i+j.val+1)))
    let dn := (Icc N (2*N)).image (fun i => fun j : Fin L => decide (q (i+j.val+1) < q (i+j.val)))
    N < 1024*(up.card*dn.card)*(up.card*dn.card) := by
  let q := fun i => s i/i
  let G := Nat.log 2 (8*N)+1
  let L := 4*G+1
  let u := fun i => fun j : Fin L => decide (q (i+j.val) < q (i+j.val+1))
  let d := fun i => fun j : Fin L => decide (q (i+j.val+1) < q (i+j.val))
  let up := (Icc N (2*N)).image u
  let dn := (Icc N (2*N)).image d
  let R := up.card * dn.card
  change N < 1024*R*R
  by_contra! small
  have m : N ∈ Icc N (2*N) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have pr : 1 ≤ R :=
    Nat.mul_pos (card_pos.mpr ⟨u N,mem_image_of_mem u m⟩)
      (card_pos.mpr ⟨d N,mem_image_of_mem d m⟩)
  let e := fun i => ((s i%i : ℕ):ℤ) - q i
  let c := fun i => (q (i+1):ℤ) - q i
  have ctrl (i : ℕ) (hi : N ≤ i) (hj : i ≤ 3*N) := control s rec (q:=fun i => (q i:ℤ)) (e:=e)
    (c:=c) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) i (fun j a b => miss j a (b.trans hj)) (by omega) (by omega)
  have fit : 4*G+1 ≤ N := by
    have := short_log (by omega : 1024 ≤ 8*N)
    unfold G
    omega
  let fuse := fun x : (Fin L → Bool) × (Fin L → Bool) =>
    fun j : Fin L => if x.1 j then (1:ℤ) else if x.2 j then -1 else 0
  let S := (up ×ˢ dn).image fuse
  have mem (i : ℕ) (lo : N ≤ i) (hi : i ≤ 2*N) :
      (fun j : Fin (4*G+1) => c (i+j.val)) ∈ S := by
    have a := mem_Icc.mpr ⟨lo,hi⟩
    refine mem_image.mpr ⟨(u i,d i),mem_product.mpr
      ⟨mem_image_of_mem u a,mem_image_of_mem d a⟩,?_⟩
    ext j
    have step := abs_le.mp (ctrl (i+j.val) (by omega) (by omega)).2.2.2.2.2.1
    unfold c at step
    simp only [fuse,u,d,c,decide_eq_true_eq]
    split_ifs <;> omega
  have wide : 8*(N:ℤ) < 2^G := by
    have b : 8*N < 2^G := Nat.lt_pow_succ_log_self (by decide) _
    exact_mod_cast b
  have many := many_words pr small fit wide (q:=fun i => (q i:ℤ)) (c:=c) (e:=e)
    (fun _ => rfl) ctrl S mem
  exact (not_lt_of_ge (card_image_le.trans (le_of_eq (card_product up dn)))) many

-- A signed word catalogue small enough at even one eligible scale
-- already certifies an arithmetic progression by time 3*N.
theorem sign_trigger (s : ℕ → ℕ) (rec : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    (N : ℕ) (large : 1024 ≤ N) (late : 21*(s 1+1)+66 ≤ N) :
    let q := fun i => s i / i
    let L := 4*(Nat.log 2 (8*N)+1)+1
    let up := (Icc N (2*N)).image (fun i => fun j : Fin L => decide (q (i+j.val) < q (i+j.val+1)))
    let dn := (Icc N (2*N)).image (fun i => fun j : Fin L => decide (q (i+j.val+1) < q (i+j.val)))
    1024*(up.card*dn.card)*(up.card*dn.card) ≤ N →
      ∃ d < 3*N, ∀ i ≥ 3*N, s (i+1)=s i+d := by
  intro q L up dn small
  by_contra no
  have miss (i : ℕ) (hi : 1 ≤ i) (tim : i ≤ 3*N) (d : ℕ) (hd : d < i)
      (hit : s i = d*(i+1)) : False :=
    no ⟨d,hd.trans_le tim,fun j hj => captured s rec hd hit j (tim.trans hj)⟩
  exact (not_lt_of_ge small) (sign_bound s rec N miss large late)

-- R3.H2 is an exact count. Exclude all seeds outside its residual set
-- from d ≥ 101 by rechecking the small endpoint. At time 49 many
-- trajectories coincide, so a common continuation can be checked once.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385169
-- Credit: @dotneet, proof of oeis-a117846.R3.H1
private lemma run_eq (n i k : ℕ) :
    Nat.rec (motive := fun _ => ℕ) (seqB n i) (fun j z => z+z%(i+j+1)) k = seqB n (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc, seqB]
    exact congrArg (fun z => z+z%(i+k+1)) ih

private lemma each_true {l : ℕ} (v : ℕ → Bool)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i b => b && v i) l = true) :
    ∀ i < l, v i = true := by
  intro i hi
  induction l with
  | zero => omega
  | succ k ih =>
    change (Nat.rec (motive := fun _ => Bool) true (fun i b => b && v i) k && v k) = true at h
    rw [Bool.and_eq_true] at h
    by_cases last : i=k
    · rw [last]; exact h.2
    · exact ih h.1 (by omega)

private lemma certify (s l a c mask : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i b => b &&
      (let x : ℕ := Nat.rec (motive := fun _ => ℕ)
         (2*(s+i)-1) (fun j z => z+z%(0+j+1)) 48
       Nat.ble a x && Nat.ble (x+1) (a+c) && mask.testBit (x-a))) l = true)
    (v : Nat.rec (motive := fun _ => Bool) true (fun i b => b &&
      (!mask.testBit i || (let y : ℕ := Nat.rec (motive := fun _ => ℕ) (a+i) (fun j z => z+z%(48+j+1)) 360; Nat.ble 41001 y || y%410 == 0))) c = true) :
    ∀ n : ℕ, s ≤ n → n < s+l → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 := by
  let test := fun i : ℕ =>
    let x : ℕ := Nat.rec (motive := fun _ => ℕ)
      (2*(s+i)-1) (fun j z => z+z%(0+j+1)) 48
    Nat.ble a x && Nat.ble (x+1) (a+c) && mask.testBit (x-a)
  let test' := fun i : ℕ =>
    !mask.testBit i || (let y : ℕ := Nat.rec (motive := fun _ => ℕ) (a+i) (fun j z => z+z%(48+j+1)) 360; Nat.ble 41001 y || y%410 == 0)
  intro n lo hi
  have pre := each_true (l:=l) test h (n-s) (by omega)
  unfold test at pre
  rw [Nat.add_sub_of_le lo] at pre
  have run : Nat.rec (motive := fun _ => ℕ) (2*n-1) (fun j z => z+z%(0+j+1)) 48 =
      seqB n 48 := run_eq n 0 48
  simp only [run, Bool.and_eq_true, Nat.ble_eq] at pre
  have post := each_true (l:=c) test' v (seqB n 48-a) (by omega)
  unfold test' at post
  rw [pre.2, Nat.add_sub_of_le pre.1.1] at post
  simp only [run_eq, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Nat.ble_eq, beq_iff_eq] at post
  change 41001 ≤ seqB n 408 ∨ seqB n 408 % 410 = 0 at post
  omega

private lemma glue {l m r : ℕ}
    (a : ∀ n : ℕ, l ≤ n → n < m → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0)
    (b : ∀ n : ℕ, m ≤ n → n < r → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0) :
    ∀ n : ℕ, l ≤ n → n < r → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 := by
  intro n lo hi
  rcases lt_or_ge n m with le|le
  · exact a n lo le
  · exact b n le hi

set_option maxRecDepth 5000 in
private lemma cert1 : ∀ n : ℕ, 1 ≤ n → n < 506 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 1 505 50 1651
    0x40000000000010000000000000000000000001040101004000410000405000504000000400040000000100050000000100014000000040404000000010100400000004040101000001010040000040004010000010101004000004000001000101010000400040004000140010001000050004000400014000000000005000040000001400000000000501000000000100400000000040000000000010000000000004000000000000000000000000400000000000000000000000040000000000010000000000004000000000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert506 : ∀ n : ℕ, 506 ≤ n → n < 1011 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 506 505 1520 1101
    0x100010001004000000000501000000000100000000405040501000001500140400000144410100041010100050010404000010000100001404000040010401000010404100000004001010000000040404000000010101000000004040000000141010000004010500000001004140000100000040100010000000000014000104000000000001004001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert1011 : ∀ n : ℕ, 1011 ≤ n → n < 1516 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 1011 505 2448 1201
    0x1000101000000401040400010000010101004000004000000000001000040000000500010100000140004040000050001414000004000105000000004041400000401010400010000004100400000001040400000000410100004000104040001400001410000000040004000000011000000010400410001404040004100000010001040000400000010000100000004000040000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert1516 : ∀ n : ℕ, 1516 ≤ n → n < 2021 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 1516 505 3632 1003
    0x40004000100000001000040004000400000001000000000000500010000000100014000400100005000000000101000000000000400014001010000001000500000000404140010000101000004000040400000000010101000400014040400010005000100004001400040000010100000000004140104040101050001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert2021 : ∀ n : ℕ, 2021 ≤ n → n < 2526 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 2021 505 4550 1161
    0x100000000000000000000010010000010000004001004000001000401000000400000400000100000001010001400000001000501010000000100404000000040101000000010040500000000000100000000400040000000100010000000040005000000010001410000404040504004001000040000000500050000000000014040000000005010000004000400000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert2526 : ∀ n : ℕ, 2526 ≤ n → n < 3031 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 2526 505 5528 1135
    0x40000040000010000000000004400000100001100000050000010000010000004040001000405010000400101504000100040000000040001000404010000400001004010100000401004140000040000050000000000010000000000005000000000001400040400040500010100010040004000004014001000001000000401000400000100000000000040001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert3031 : ∀ n : ℕ, 3031 ≤ n → n < 3536 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 3031 505 6582 1135
    0x40000000000000004000000014040000000001010400040001404101000000501000000000040400000505010001000141000000400010400010100004100000050001040000004000500000001000500000000400140010000500040004000040000000000040004000000004001004040000000400000000001100000000000450450100000114000040000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert3536 : ∀ n : ℕ, 3536 ≤ n → n < 4041 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 3536 505 7658 1037
    0x10000010001000000404000000010001040040000040400010400010101004040004000005010000010141500000000050044000000014010400000000004041000000501010400050041400140004010000040004004000010001001000000000440400100010010004040000004040010000001010000000000404100000000101
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert4041 : ∀ n : ℕ, 4041 ≤ n → n < 4546 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 4041 505 8654 995
    0x404000000400541400000504050100000040010040000010500010000000100004000000040101010000014000404000004004001000000000000400000100000104010140001001044050000400401010040100000404010140100001004010000040000004000110000005000044000001000001004000000010401
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert4546 : ∀ n : ℕ, 4546 ≤ n → n < 5051 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 4546 505 9598 1137
    0x100000000000140000010000054000004000004000000400001000000000000400000040000100010050400040004010140010001000040404000040014100000000005000400000001400140001000404010001400001004000401040404000000410100000000100040001400040010000500010100000141000000100050400010040000100014000000000005
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert5051 : ∀ n : ℕ, 5051 ≤ n → n < 5556 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 5051 505 10634 1095
    0x4000000004000000000001000000040004000001010000500000501000040010040000010404010001000100004000400040401000000010000400100401000100050100400000014040000010040010000004011404000000004400014000010040000000104014100404000005000100004001500040000000040050000000010004000001000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert5556 : ∀ n : ℕ, 5556 ≤ n → n < 6061 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 5556 505 11642 1065
    0x100010100000040000040000010140000000100010005000001000001500040401000440010100400010004000000004000000000505000100000041400040001010404000100010101000000101010400000041004100000010400000000000100000000000000004000000010000404000404410101000100004140000044001000000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert6061 : ∀ n : ℕ, 6061 ≤ n → n < 6566 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 6061 505 12632 1129
    0x1000000000000400004000005100401050001400000404050500040000004140000000001010004000100404001000040000000500010100400140004040100054041010100001010400040000404000010000100000004010040040001004010100000400004040000100001000000040001400000400100100000004040040010001000010004000400004001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert6566 : ∀ n : ℕ, 6566 ≤ n → n < 7071 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 6566 505 13634 1187
    0x400000000000000000000000000000000000010100004000004040001000001014000000000505000100000101401010004040100404000010140100010000050000004000014040001000000010000000040004000000050401014010114050404014105004000005041000000001400400000000400040004004100010000001040004000400410000000000004000000000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert7071 : ∀ n : ℕ, 7071 ≤ n → n < 7576 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 7071 505 14634 1131
    0x4000000000101000450000040004004000010040001040000000000400100000010100040000000040010000000000004040000000401010000001000404000001400101000000400040400000100004001000040105000000014041400000005000100004040410050000000100000100000040000000000010100010000004000004000000004000000000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert7576 : ∀ n : ℕ, 7576 ≤ n → n < 8081 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 7576 505 15700 1083
    0x4000000000000000100010100000140000040100050000010040014000000000004000000000001000000000400400000100400140000000041004000400050401010000004100404140004000001000001400000400000100000004000100000001000040000000400000000000100100000144440040400041110014000010004000000004001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert8081 : ∀ n : ℕ, 8081 ≤ n → n < 8586 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 8081 505 16642 1179
    0x4000100000001010040000000004010001000001004000001000001014000410000000000104010000400000404000100000101010040000050405010001000101004000400000400000100010001400040000040400010000010000004000000000441000001400000404000000000001410000001000500000001400100000000500040000000100000000004000000000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert8586 : ∀ n : ℕ, 8586 ≤ n → n < 9091 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 8586 505 17662 1103
    0x400000000014100000000001040004000000010001000000004000400000001000000000000440040000410010000000100000044000000004001000010001000400404100400100001000100050000410040005400504010004500101000000140040401010010010000400004004000100000011004040100000001010000000000004000000000001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert9091 : ∀ n : ℕ, 9091 ≤ n → n < 9596 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 9091 505 18648 1219
    0x40000000100010000000000004000000000001040000000000500000400000100000100000000004050000010041010040000000404010001000140410000400050500000001010000400000405010141000101101040000040040404001000010105000500004100400140001000101050100400000400000100010001010040004000500010001000000004000000010001000000004001
    (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
private lemma cert9596 : ∀ n : ℕ, 9596 ≤ n → n < 10101 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  certify 9596 505 19698 1121
    0x10000000000000040004000004010001040000000000400000101000101004040004050001050001004000400000401400104000000400041001000000010100000010404040000000101010000500000404010040010101404000000000401000000010001404000000050400010100004100000010401040400010000410000004000000004001000000001
    (by decide +kernel) (by decide +kernel)

private lemma endpoints : ∀ n : ℕ, 1 ≤ n → n < 10101 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 :=
  (glue (glue (glue (glue cert1 cert506)
        (glue cert1011 (glue cert1516 cert2021)))
      (glue (glue cert2526 cert3031)
        (glue cert3536 (glue cert4041 cert4546))))
    (glue (glue (glue cert5051 cert5556)
        (glue cert6061 (glue cert6566 cert7071)))
      (glue (glue cert7576 cert8081)
        (glue cert8586 (glue cert9091 cert9596)))))


-- Adapt the disjoint inverse-image count of @dchaplinsky (prefix_iff)
-- to a prescribed upper limit D. A single common time counts the exact
-- total up through D, without a scan of the individual differences.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a117846.R3.lean
theorem mass_formula (K D : ℕ) :
    (∑ d ∈ Icc 101 D, (
      let L := Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8
      let T := 8*(d+1)+8+2*L*(d+1)
      (Icc 1 (min K (d*(d+1)))).filter fun n =>
        45*(2*n-1) + 6*d*(d/6) + 5*d*(d/5) + 10*d*(d/4) ≤ 90*d*(d+1) ∧
        seqB n (T-1) = d*(T+1)).card) =
    let L := Nat.log 2 (D+2) + Nat.log 2 (Nat.log 2 (D+2)+1) + 5
    let T := (L+10)*D + 2*L + 19
    (((Icc 1 K).filter (fun n => 10100 < n ∨ 41000 < seqB n 408)).filter
      (fun n => seqB n (T-1) ≤ D*(T+1))).card := by
  let L := Nat.log 2 (D+2) + Nat.log 2 (Nat.log 2 (D+2)+1) + 5
  let T := (L+10)*D + 2*L + 19
  let S := ((Icc 1 K).filter (fun n => 10100 < n ∨ 41000 < seqB n 408)).filter
      (fun n => seqB n (T-1) ≤ D*(T+1))
  let f := fun (d : ℕ) =>
      let L := Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8
      let T := 8*(d+1)+8+2*L*(d+1)
      (Icc 1 (min K (d*(d+1)))).filter fun n =>
        45*(2*n-1) + 6*d*(d/6) + 5*d*(d/5) + 10*d*(d/4) ≤ 90*d*(d+1) ∧
        seqB n (T-1) = d*(T+1)
  have spec (n d : ℕ) : n ∈ f d ↔
      1 ≤ n ∧ n ≤ K ∧ ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+d := by
    simp only [f, mem_filter, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨a,b,_⟩,_,hit⟩
      exact ⟨a,b,(timed n d).mpr hit⟩
    · rintro ⟨a,b,win⟩
      obtain ⟨cap,cut⟩ := seed_cap n d win
      exact ⟨⟨a,b,cap⟩,cut,(timed n d).mp win⟩
  have sub (d : ℕ) (hd : d ∈ Icc 101 D) : f d ⊆ S := by
    intro n hn
    obtain ⟨a,b,w⟩ := (spec n d).mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,?_⟩,
      (fast_test n D).mp ⟨d,hi,w⟩⟩
    by_contra! h
    have eq := uniq n d _ w (low_solution n h.2 (endpoints n a (by omega) h.2))
    omega
  have disj : ∀ d ∈ Icc 101 D, ∀ e ∈ Icc 101 D, ∀ n ∈ f d, n ∈ f e → d=e := by
    intro d _ e _ n h g
    exact uniq n d e ((spec n d).mp h).2.2 ((spec n e).mp g).2.2
  apply (count_cover S (Icc 101 D) f sub disj).mpr
  intro n hn
  obtain ⟨h,atT⟩ := mem_filter.mp hn
  obtain ⟨rangeN,large⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_Icc.mp rangeN
  obtain ⟨d,hd,w⟩ := (fast_test n D).mpr atT
  refine ⟨d,mem_Icc.mpr ⟨?_,hd⟩,(spec n d).mpr ⟨a,b,w⟩⟩
  by_contra! low
  have cap := low_bound n d w (by omega)
  omega

private lemma incompatible {N a b : ℕ} (ha : 1024*a^4 ≤ N) (hb : 1024*b^4 ≤ N)
    (strict : N < 1024*(a*b)*(a*b)) : False := by
  rcases le_total a b with ab|ba
  · have h := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (Nat.mul_le_mul_right b ab) 2)
    nlinarith only [h,hb,strict]
  · have h := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (Nat.mul_le_mul_left a ba) 2)
    nlinarith only [h,ha,strict]

-- Increases of the ordinary quotient. Only count words starting in
-- one finite interval, allowing the catalogue to grow with N.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (10100 < n ∨ 41000 < seqB n 408) →
    ∃ A : ℕ, ∀ N ≥ A,
    let q := fun i => seqB n (i-1) / i
    let L := 4*(Nat.log 2 (8*N)+1)+1
    1024*((Icc N (2*N)).image (fun i => fun j : Fin L =>
      decide (q (i+j.val) < q (i+j.val+1)))).card^4 ≤ N

-- Decreases. Here an unbounded sequence of good scales suffices.
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (10100 < n ∨ 41000 < seqB n 408) →
    ∀ A : ℕ, ∃ N ≥ A,
    let q := fun i => seqB n (i-1) / i
    let L := 4*(Nat.log 2 (8*N)+1)+1
    1024*((Icc N (2*N)).image (fun i => fun j : Fin L =>
      decide (q (i+j.val+1) < q (i+j.val)))).card^4 ≤ N

theorem main : H1 → H2 → OMA.R_oeis_a117846_R3.H2 := by
  intro inc dec K
  let S := (Icc 1 K).filter (fun n => 10100 < n ∨ 41000 < seqB n 408)
  have close (n : ℕ) (hn : n ∈ S) :
      ∃ d m : ℕ, ∀ i ≥ m, seqB n (i+1)=seqB n i+d := by
    obtain ⟨lo,residual⟩ := mem_filter.mp hn
    have pos := (mem_Icc.mp lo).1
    let s := fun i => seqB n (i-1)
    have hrec : ∀ i ≥ 1, s (i+1) = s i + s i % i := sequence_step n
    obtain ⟨B,hB⟩ := inc n pos residual
    obtain ⟨N,large,dn⟩ := dec n pos residual (max B (max 1024 (21*(s 1+1)+66)))
    have up := hB N (by omega)
    obtain ⟨d,_,tail⟩ := sign_trigger s hrec N (by omega) (by omega)
      (le_of_not_gt (incompatible up dn))
    exact ⟨d,(arith_iff n d).mpr ⟨3*N,tail⟩⟩
  choose! d m tail using close
  let D := S.sup d
  refine ⟨D, (mass_formula K D).trans ?_⟩
  let L := Nat.log 2 (D+2) + Nat.log 2 (Nat.log 2 (D+2)+1) + 5
  let T := (L+10)*D + 2*L + 19
  have full : S.filter (fun n => seqB n (T-1) ≤ D*(T+1)) = S := by
    ext n
    rw [mem_filter]
    exact and_iff_left_of_imp (fun h =>
      (fast_test n D).mp ⟨d n,Finset.le_sup h,m n,tail n h⟩)
  exact congrArg Finset.card full

end OMA.R_oeis_a117846_R3_H2_R1
