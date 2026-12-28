import OMAReductions.R_oeis_a035313_R1_H2_R1

-- Step oeis-a035313.R1.H2.R1.H1
-- Credit: @amp2600
-- Source: https://oeis.org/A035313, averaging test by @czm111111 in #388266.

/-! Descend from the last unbounded weighted difference.
Above that order there is a uniform bound. At that order, arbitrarily
large values persist on any prescribed window, in all the columns we
need. A finite family of sequences with increments uniformly far from
zero and of fixed sign can be simultaneously kept away from zero on
a shorter window. Applying this observation repeatedly gives the result. -/

namespace ArraySeparation
open Finset Filter

private def Run (B : ℝ) (a L : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ k, a ≤ k → k ≤ a+L → B < f k) ∨ (∀ k, a ≤ k → k ≤ a+L → f k < -B)

private lemma restrictRun {B : ℝ} {a L b K : ℕ} {f : ℕ → ℝ} (h : Run B a L f)
    (ab : a ≤ b) (endpt : b+K ≤ a+L) : Run B b K f := by
  rcases h with h | h
  · exact Or.inl fun k lo hi => h k (by omega) (by omega)
  · exact Or.inr fun k lo hi => h k (by omega) (by omega)

private lemma rise {B : ℝ} (pos : 0 < B) {a L : ℕ} (f : ℕ → ℝ)
    (h : ∀ k, a ≤ k → k ≤ a+(L+L+1) → 2*B < f (k+1) - f k) :
    ∃ b ≥ a, b+L ≤ a+(L+L+1) ∧ Run B b L f := by
  have mono (i j : ℕ) (ai : a ≤ i) (ij : i ≤ j) (hi : j ≤ a+(L+L+1)) : f i ≤ f j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (ih (by omega)).trans (by linarith [h j (by omega) (by omega)])
  by_cases e : f (a+L) < -B
  · refine ⟨a, le_rfl, by omega, Or.inr ?_⟩
    exact fun k lo hi => lt_of_le_of_lt (mono k (a+L) lo hi (by omega)) e
  · refine ⟨a+L+1, by omega, by omega, Or.inl ?_⟩
    intro k lo hi
    exact lt_of_lt_of_le (by linarith [h (a+L) (by omega) (by omega)])
      (mono (a+L+1) k (by omega) lo (by omega))

private lemma shrink {B : ℝ} (pos : 0 < B) {a L : ℕ} (f : ℕ → ℝ)
    (h : Run (2*B) a (L+L+1) (fun k => f (k+1) - f k)) :
    ∃ b ≥ a, b+L ≤ a+(L+L+1) ∧ Run B b L f := by
  rcases h with h | h
  · exact rise pos f h
  · obtain ⟨b,hb,he,g⟩ := rise (a:=a) (L:=L) pos (fun k => -f k) (by
      intro k lo hi
      linarith [h k lo hi])
    refine ⟨b,hb,he,?_⟩
    rcases g with g | g
    · exact Or.inr fun k lo hi => by linarith [g k lo hi]
    · exact Or.inl fun k lo hi => by linarith [g k lo hi]

private lemma simultaneous {ι : Type} (S : Finset ι) (B : ℝ) (pos : 0 < B) (L : ℕ) :
    ∃ K : ℕ, ∀ (f : ι → ℕ → ℝ) (a : ℕ),
      (∀ i ∈ S, Run (2*B) a K (fun k => f i (k+1) - f i k)) →
      ∃ b ≥ a, b+L ≤ a+K ∧ ∀ i ∈ S, Run B b L (f i) := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty => exact ⟨L, fun f a _ => ⟨a, le_rfl, le_rfl, by simp⟩⟩
  | @insert i S _ ih =>
    obtain ⟨K,hK⟩ := ih (L+L+1)
    refine ⟨K, fun f a h => ?_⟩
    obtain ⟨b,hb,he,hS⟩ := hK f a (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨c,hc,hf,hi⟩ := shrink pos (f i)
      (restrictRun (h i (mem_insert_self ..)) hb he)
    refine ⟨c, by omega, by omega, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hs
    · exact hi
    · exact restrictRun (hS j hs) hc hf

private def W (n : ℕ) : ℝ := ((n:ℝ)+1)^2

private lemma wmono {i j : ℕ} (h : i ≤ j) : W i ≤ W j := by
  unfold W
  gcongr

private def Windows {ι : Type} (S : Finset ι) (f : ι → ℕ → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ L N : ℕ, ∃ a ≥ N, ∃ w : ℝ, 0 < w ∧ w ≤ W a ∧
    ∀ i ∈ S, Run B a L (fun k => w * f i k)

private lemma down {ι : Type} {S : Finset ι} (f : ι → ℕ → ℝ)
    (h : Windows S (fun i k => f i (k+1) - f i k)) : Windows S f := by
  intro B pos L N
  obtain ⟨K,hK⟩ := simultaneous S B pos L
  obtain ⟨a,ha,w,hw,we,hs⟩ := h (2*B) (by positivity) K N
  obtain ⟨b,hb,_,hS⟩ := hK (fun i k => w * f i k) a (by
    intro i hi
    simp only [← mul_sub]
    exact hs i hi)
  exact ⟨b,ha.trans hb,w,hw,we.trans (wmono hb),hS⟩

private def Controlled (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, W n * |f n| ≤ C

private lemma first (f : ℕ → ℝ) (ht : Tendsto f atTop atTop) :
    ¬ Controlled (fun n => f (n+1) - f n) := by
  rintro ⟨C,hC,N,h⟩
  let F := fun n : ℕ => f n + 2*C/((n:ℝ)+1)
  have bound (n : ℕ) (hn : N ≤ n) : F n ≤ F N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have step : ((n:ℝ)+1)^2 * (f (n+1) - f n) ≤ C :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans (h n hn)
      have gap : f (n+1) - f n ≤ C / ((n:ℝ)+1)^2 :=
        (le_div_iff₀' (by positivity)).mpr step
      have frac : C / ((n:ℝ)+1)^2 + 2*C/((n:ℝ)+1+1) ≤ 2*C/((n:ℝ)+1) := by
        field_simp
        nlinarith [mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) n)]
      refine le_trans ?_ ih
      simp only [F, Nat.cast_succ]
      linarith
  obtain ⟨n,hn,gt⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop (F N)))).exists
  exact gt.not_ge ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*C/((n:ℝ)+1))).trans (bound n hn))

private lemma jump (B : ℝ) (pos : 0 < B) (f : ℕ → ℝ) {i j : ℕ} (lt : i < j)
    (h : ∀ t < j, B < f (t+1) - f t) : B < f j - f i := by
  induction j, lt using Nat.le_induction with
  | base => exact h i (by omega)
  | succ j hj ih =>
    linarith [ih (fun t ht => h t (by omega)), h j (by omega)]

private lemma variation (f : ℕ → ℕ → ℝ)
    (avg : ∀ n i, 2 * f (n+1) i = f n i + f n (i+1))
    {C : ℝ} (hc : 0 ≤ C) {a : ℕ}
    (h : ∀ n ≥ a, W n * |f (n+1) 0 - f n 0| ≤ C)
    (T n i : ℕ) (lo : a ≤ n) (hi : n+i ≤ a+T) :
    |W a * f n i - W a * f a 0| ≤ 3^i * (T*C) := by
  induction i generalizing n with
  | zero =>
    have aux (m : ℕ) :
        |W a * f (a+m) 0 - W a * f a 0| ≤ m*C := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
        have u : |W a * f (a+m+1) 0 - W a * f (a+m) 0| ≤ C := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ W a by unfold W; positivity)]
          exact (mul_le_mul_of_nonneg_right (wmono (Nat.le_add_right a m))
            (abs_nonneg _)).trans (h (a+m) (by omega))
        exact (abs_sub_le _ (W a * f (a+m) 0) _).trans
          (by rw [add_comm]; exact add_le_add ih u)
    rw [pow_zero, one_mul]
    have v := aux (n-a)
    rw [Nat.add_sub_of_le lo] at v
    exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n-a ≤ T by omega)) hc)
  | succ i ih =>
    have left := abs_le.mp (ih n lo (by omega))
    have right := abs_le.mp (ih (n+1) (by omega) (by omega))
    have m := congrArg (W a * ·) (avg n i)
    rw [pow_succ, abs_le]
    constructor <;> linarith



private def gaps (f : ℕ → ℕ → ℝ) (p : ℕ × ℕ) (n : ℕ) := f n p.2 - f n p.1

private lemma highest (f g : ℕ → ℕ → ℝ)
    (avg : ∀ n i, 2 * g (n+1) i = g n i + g n (i+1))
    (col : ∀ n i, f n (i+1) - f n i = 2 * g n i)
    (large : ¬ Controlled (fun n => g n 0))
    (small : Controlled (fun n => g (n+1) 0 - g n 0))
    (R : ℕ) (S : Finset (ℕ × ℕ)) (idx : ∀ p ∈ S, p.1 < p.2 ∧ p.2 ≤ R) :
    Windows S (gaps f) := by
  obtain ⟨C,hC,n₀,h⟩ := small
  intro B pos L N
  let T := L+R
  let E : ℝ := 3^R * (T*C)
  have peak : ∃ a ≥ max N n₀, B+E < W a * |g a 0| := by
    by_contra! bad
    exact large ⟨B+E, by unfold E; positivity, max N n₀, bad⟩
  obtain ⟨a,ha,big⟩ := peak
  have wa : 0 < W a := by unfold W; positivity
  rw [← abs_of_pos wa, ← abs_mul] at big
  refine ⟨a,by omega,W a,wa,le_rfl,?_⟩
  have close (k i : ℕ) (lo : a ≤ k) (hi : k ≤ a+L) (ir : i ≤ R) :
      -E ≤ W a * g k i - W a * g a 0 ∧ W a * g k i - W a * g a 0 ≤ E := by
    apply abs_le.mp
    refine (variation g avg hC (a:=a) (fun n hn => h n (by omega))
      T k i lo (by unfold T; omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ir) (by positivity)
  intro p hp
  obtain ⟨lt,le⟩ := idx p hp
  rcases lt_abs.mp big with gt | neg
  · left
    intro k lo hi
    have e := jump B pos (fun i => W a * f k i) lt (by
      intro i hi'
      have z := congrArg (W a * ·) (col k i)
      linarith [(close k i lo hi (hi'.le.trans le)).1])
    simpa only [gaps, mul_sub] using e
  · right
    intro k lo hi
    have e := jump B pos (fun i => -(W a * f k i)) lt (by
      intro i hi'
      have z := congrArg (W a * ·) (col k i)
      linarith [(close k i lo hi (hi'.le.trans le)).2])
    unfold gaps
    linarith

end ArraySeparation

open ArraySeparation Filter Finset

theorem OMA.solution : OMA.R_oeis_a035313_R1_H2_R1.H1 := by
  intro u step grow _ smooth R N
  let S := ((range (R+1)) ×ˢ (range (R+1))).filter fun p => p.1 < p.2
  have idx (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < p.2 ∧ p.2 ≤ R := by
    simp only [S, mem_filter, mem_product, mem_range] at hp
    omega
  -- The recurrence for iterated differences is from @czm111111 (#388266).
  let D := fun (d n i : ℕ) => ((fwdDiff 1)^[d] (fun t => u t i)) n
  have inc (d n i : ℕ) : D (d+1) n i = D d (n+1) i - D d n i := by
    simp only [D, Function.iterate_succ_apply']
    rfl
  have avg (d n i : ℕ) : 2 * D d (n+1) i = D d n i + D d n (i+1) := by
    induction d generalizing n i with
    | zero => exact step n i
    | succ d ih =>
      rw [inc, inc, inc]
      linarith [ih n i, ih (n+1) i]
  have unwind (d : ℕ) (hd : Windows S (gaps (D d))) : Windows S (gaps (D 0)) := by
    induction d with
    | zero => exact hd
    | succ d ih =>
      apply ih
      apply down
      have eq : (fun i k => gaps (D d) i (k+1) - gaps (D d) i k) = gaps (D (d+1)) := by
        funext p n
        unfold gaps
        rw [inc, inc]
        ring
      rw [eq]
      exact hd
  have descend (d : ℕ) (hd : Controlled (fun n => D (d+1) n 0)) :
      Windows S (gaps (D 0)) := by
    induction d with
    | zero =>
      apply (first (fun n => u n 0) grow).elim
      exact hd
    | succ d ih =>
      by_cases e : Controlled (fun n => D (d+1) n 0)
      · exact ih e
      apply unwind d
      refine highest (D d) (D (d+1)) (avg _) ?_ e ?_ R S idx
      · intro n i
        rw [inc]
        linarith [avg d n i]
      · simp only [inc (d+1)] at hd
        exact hd
  obtain ⟨C,hC⟩ := smooth
  have top : Controlled (fun n => D 12 n 0) := by
    refine ⟨max C 0, le_max_right .., 0, ?_⟩
    intro n _
    refine le_trans ?_ ((hC n).trans (le_max_left ..))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ n+1) (show 2 ≤ 3 by decide)) (abs_nonneg _)
  obtain ⟨a,ha,w,hw,we,h⟩ := descend 11 top 1 zero_lt_one R N
  refine ⟨a,ha,?_⟩
  intro k lo hi i j ij jr
  have hp : (i,j) ∈ S := by
    simp only [S, mem_filter, mem_product, mem_range]
    omega
  have e : 1 < |w * (u k j - u k i)| := by
    rcases h (i,j) hp with t | t
    · exact lt_abs.mpr (Or.inl (t k lo hi))
    · have neg : w * (u k j - u k i) < -1 := t k lo hi
      exact lt_abs.mpr (Or.inr (by linarith))
  rw [abs_mul, abs_of_pos hw] at e
  exact e.trans_le (mul_le_mul_of_nonneg_right (we.trans (wmono lo)) (abs_nonneg _))
