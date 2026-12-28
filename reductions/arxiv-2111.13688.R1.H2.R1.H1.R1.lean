import OMAReductions.R_arxiv_2111_13688_R1_H2_R1

-- Credit: @kumagi
-- Source: https://arxiv.org/abs/2111.13688
/-!
Rifford's Strong Lonely Runner Conjecture, obstruction form.
A strict integer test on pairwise coprime speeds in a single residue class.
-/
namespace OMA.R_arxiv_2111_13688_R1_H2_R1_H1_R1

open Filter Topology

/-- One pivot and one bounded integer suffice for each speed tuple. -/
def H1 : Prop := ∀ d : ℕ, 3 ≤ d → d ≤ 303 → ∃ N : ℕ, 1 ≤ N ∧
    ∀ v : Fin (d+1) → ℕ, (∀ i, 0 < v i) → Function.Injective v →
    (∀ i j, i ≠ j → Nat.Coprime (v i) (v j)) → (∀ i, v i % (d+2) = 1) →
    ∃ i, ∃ u < N*v i, (∃ b, ((d+2)*u+1)*v b < (d+2)*N*v i) ∧
      ∀ j, v i ≤ (((d+2)*u+1)*v j) % ((d+2)*v i) ∧
        (((d+2)*u+1)*v j) % ((d+2)*v i) < (d+1)*v i

/-- Closedness at a positive limit vector with the same round budget. -/
def H2 : Prop := ∀ (d N : ℕ) (w : Fin (d+1) → ℝ), (∀ i, 0 < w i) →
    ∀ u : ℕ → Fin (d+1) → ℝ, (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (w i))) →
    (∀ n, ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t*u n i ≤ N) ∧
      ∀ i, 1/((d:ℝ)+2) ≤ Int.fract (t*u n i) ∧ Int.fract (t*u n i) ≤ 1-1/((d:ℝ)+2)) →
    ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t*w i ≤ N) ∧
      ∀ i, 1/((d:ℝ)+2) ≤ Int.fract (t*w i) ∧ Int.fract (t*w i) ≤ 1-1/((d:ℝ)+2)

lemma safe (x δ : ℝ) : (δ ≤ Int.fract x ∧ Int.fract x ≤ 1-δ) ↔
    ∀ z : ℤ, δ ≤ |x-z| := by
  constructor
  · intro h z
    apply le_trans _ (round_le x z)
    rw [abs_sub_round_eq_min, le_min_iff]
    exact ⟨h.1, by linarith [h.2]⟩
  · intro h
    have hr := h (round x)
    rw [abs_sub_round_eq_min, le_min_iff] at hr
    exact ⟨hr.1, by linarith [hr.2]⟩

theorem H2_holds : H2 := by
  intro d N w hw u hu witnesses
  choose t ht hb hs using witnesses
  obtain ⟨a, _, hmin⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
  have pos : 0 < w a / 2 := half_pos (hw a)
  have low : ∀ᶠ n in atTop, ∀ i, w a / 2 < u n i := by
    apply eventually_all.mpr
    intro i
    exact (hu i).eventually (lt_mem_nhds ((half_lt_self (hw a)).trans_le
      (hmin i (Finset.mem_univ i))))
  have bound : ∀ᶠ n in atTop, t n ∈ Set.Icc 0 ((N : ℝ)/(w a / 2)) := by
    filter_upwards [low] with n hn
    obtain ⟨i, hi⟩ := hb n
    exact ⟨ht n, (le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left
      (hn i).le (ht n)).trans hi)⟩
  obtain ⟨x, hx, φ, hφ, lim⟩ := isCompact_Icc.tendsto_subseq' bound.frequently
  have prod (i : Fin (d+1)) :
      Tendsto (fun n => t (φ n) * u (φ n) i) atTop (𝓝 (x*w i)) :=
    lim.mul ((hu i).comp hφ.tendsto_atTop)
  refine ⟨x, hx.1, ?_, ?_⟩
  · by_contra! h
    have past : ∀ᶠ n in atTop, ∀ i, (N : ℝ) < t (φ n) * u (φ n) i :=
      eventually_all.mpr (fun i => (prod i).eventually (lt_mem_nhds (h i)))
    obtain ⟨n, hn⟩ := past.exists
    obtain ⟨i, hi⟩ := hb (φ n)
    exact (hn i).not_ge hi
  · intro i
    apply (safe _ _).mpr
    intro z
    exact ge_of_tendsto ((prod i).sub_const (z : ℝ)).abs
      (Eventually.of_forall (fun n => (safe _ _).mp (hs (φ n) i) z))

/-- A common multiplier absorbing every nonzero difference removes all
common prime divisors after translation by one. -/
lemma coprime_shift {a b B : ℕ} (dv : b-a ∣ B) :
    Nat.Coprime (B*a+1) (B*b+1) := by
  apply Nat.coprime_of_dvd
  intro q hq hqa hqb
  have nb : ¬ q ∣ B := fun h => hq.not_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_left h a)).mp hqa)
  have e : B*b+1 - (B*a+1) = B*(b-a) := by rw [Nat.mul_sub]; omega
  have sub := Nat.dvd_sub hqb hqa
  rw [e] at sub
  exact nb (dvd_trans ((hq.dvd_mul.mp sub).resolve_left nb) dv)

lemma prepare {d : ℕ} (a : Fin (d+1) → ℕ) (inj : Function.Injective a) :
    ∃ B : ℕ, 0 < B ∧ Function.Injective (fun i => B*a i+1) ∧
      (∀ i j, i ≠ j → Nat.Coprime (B*a i+1) (B*a j+1)) ∧
      ∀ i, (B*a i+1) % (d+2) = 1 := by
  let m := Finset.univ.sup a
  let B := (d+2)*m.factorial
  have pb : 0 < B := Nat.mul_pos (by omega) (Nat.factorial_pos m)
  have aux (i j : Fin (d+1)) (lt : a i < a j) :
      Nat.Coprime (B*a i+1) (B*a j+1) := by
    apply coprime_shift
    have ub : a j ≤ m := Finset.le_sup (f := a) (Finset.mem_univ j)
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega : a j-a i ≤ m)) _
  refine ⟨B, pb, ?_, ?_, ?_⟩
  · intro i j he
    exact inj (Nat.eq_of_mul_eq_mul_left pb (Nat.add_right_cancel he))
  · intro i j ne
    rcases lt_or_gt_of_ne (inj.ne ne) with lt | gt
    · exact aux i j lt
    · exact (aux j i gt).symm
  · intro i
    unfold B
    rw [Nat.mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < d+2)]

lemma approx {d n : ℕ} (w : Fin (d+1) → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (v : Fin (d+1) → ℕ) (s : ℝ), 0 < s ∧ (∀ i, 0 < v i) ∧
      Function.Injective v ∧ (∀ i j, i ≠ j → Nat.Coprime (v i) (v j)) ∧
      (∀ i, v i % (d+2) = 1) ∧
      ∀ i, w i - 1/((n:ℝ)+1) ≤ (v i : ℝ)/s ∧ (v i : ℝ)/s ≤ w i + 1/((n:ℝ)+1) := by
  let a := fun i => (d+1)*⌊((n:ℝ)+1)*w i⌋₊ + i.val
  have inj : Function.Injective a := by
    intro i j h
    apply Fin.ext
    have e := congrArg (fun x : ℕ => x % (d+1)) h
    simpa only [a, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
      using e
  obtain ⟨B, pb, iv, cv, mv⟩ := prepare a inj
  refine ⟨fun i => B*a i+1, ((B:ℝ)*(d+1))*((n:ℝ)+1), by positivity,
    fun i => Nat.succ_pos _, iv, cv, mv, ?_⟩
  intro i
  have bn : (1:ℝ) ≤ B := by exact_mod_cast pb
  have lt : (i.val:ℝ) ≤ d := by exact_mod_cast (show i.val ≤ d by omega)
  have lp : 0 ≤ ((n:ℝ)+1)*w i := mul_nonneg (by positivity) (hw i).le
  have f := Nat.floor_le lp
  have g := Nat.lt_floor_add_one (((n:ℝ)+1)*w i)
  have l := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ B*(d+1:ℝ) by positivity)
  have u := mul_le_mul_of_nonneg_left g.le (show (0:ℝ) ≤ B*(d+1:ℝ) by positivity)
  have p := mul_le_mul_of_nonneg_left lt (show (0:ℝ) ≤ B by positivity)
  have t := mul_nonneg (show (0:ℝ) ≤ B by positivity) (Nat.cast_nonneg (α := ℝ) i.val)
  dsimp only [a]
  push_cast
  generalize ⌊((n:ℝ)+1)*w i⌋₊ = r at *
  constructor <;> field_simp <;> linarith

/-- Realize a box by taking the largest lower endpoint. -/
lemma realize {d N : ℕ} {v k : Fin (d+1) → ℕ} (hv : ∀ i, 0 < v i)
    (small : ∃ b, k b < N)
    (cross : ∀ i j, ((d+2)*k i+1)*v j < ((d+2)*k j+(d+1))*v i) :
    ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t*(v i : ℝ) ≤ N) ∧
      ∀ i, 1/((d:ℝ)+2) ≤ Int.fract (t*(v i : ℝ)) ∧
        Int.fract (t*(v i : ℝ)) ≤ 1-1/((d:ℝ)+2) := by
  let L := fun i => (((d:ℝ)+2)*k i+1)/(((d:ℝ)+2)*v i)
  obtain ⟨a, _, maxa⟩ := Finset.univ.exists_max_image L Finset.univ_nonempty
  have vp (i) : (0:ℝ) < v i := by exact_mod_cast hv i
  have dp : 0 < (d:ℝ)+2 := by positivity
  have bounds (j) :
      (k j : ℝ) + 1/((d:ℝ)+2) ≤ L a * v j ∧
      L a * v j < (k j : ℝ)+1-1/((d:ℝ)+2) := by
    have va := vp a
    have vj := vp j
    have c : (((d:ℝ)+2)*k a+1)*v j < (((d:ℝ)+2)*k j+(d+1:ℝ))*v a := by
      exact_mod_cast cross a j
    have h := (div_le_iff₀ (mul_pos dp vj)).mp (maxa j (Finset.mem_univ _))
    constructor
    · rw [← le_sub_iff_add_le', div_le_iff₀ dp]
      nlinarith
    · unfold L
      field_simp
      linarith
  have delta : 0 < 1/((d:ℝ)+2) := by positivity
  have va := vp a
  refine ⟨L a, by unfold L; positivity, ?_, ?_⟩
  · obtain ⟨b,hb⟩ := small
    have ub : (k b : ℝ)+1 ≤ N := by exact_mod_cast hb
    exact ⟨b, by linarith [(bounds b).2]⟩
  · intro i
    obtain ⟨lo,hi⟩ := bounds i
    have fl : ⌊L a * (v i : ℝ)⌋ = (k i : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      constructor <;> linarith
    unfold Int.fract
    rw [fl, Int.cast_natCast]
    constructor <;> linarith

/-- Conversely, on the selected congruence class any real solution gives
a strict integer certificate, with the original budget. The two sides
of a would-be equality reduce to 1 and d+1 modulo d+2. -/
theorem necessary {d N : ℕ} (hd : 3 ≤ d) {v : Fin (d+1) → ℕ}
    (hv : ∀ i, 0 < v i) (modv : ∀ i, v i % (d+2) = 1)
    {t : ℝ} (ht : 0 ≤ t) (hb : ∃ i, t*(v i : ℝ) ≤ N)
    (hs : ∀ i, 1/((d:ℝ)+2) ≤ Int.fract (t*(v i : ℝ)) ∧
      Int.fract (t*(v i : ℝ)) ≤ 1-1/((d:ℝ)+2)) :
    ∃ k : Fin (d+1) → ℕ, (∀ i, k i < N*v i) ∧ (∃ b, k b < N) ∧
      ∀ i j, ((d+2)*k i+1)*v j < ((d+2)*k j+(d+1))*v i := by
  let k := fun i => ⌊t*(v i : ℝ)⌋₊
  have dp : 0 < (d:ℝ)+2 := by positivity
  have bounds (i) :
      ((d:ℝ)+2)*k i + 1 ≤ t * v i * (d+2:ℝ) ∧
      t * v i * (d+2:ℝ) ≤ ((d:ℝ)+2)*k i + (d+1:ℝ) := by
    have h := hs i
    have fl : ⌊t*(v i : ℝ)⌋ = (k i : ℤ) :=
      (Int.natCast_floor_eq_floor (mul_nonneg ht (Nat.cast_nonneg _))).symm
    unfold Int.fract at h
    rw [fl, Int.cast_natCast] at h
    have l := (div_le_iff₀ dp).mp h.1
    have u := (div_le_iff₀ dp).mp (show 1/((d:ℝ)+2) ≤ 1-(t*v i-k i) by linarith [h.2])
    constructor <;> linarith
  have below (i) : (k i : ℝ) < t*v i := by
    apply lt_of_mul_lt_mul_right _ dp.le
    linarith [(bounds i).1]
  obtain ⟨b, budget⟩ := hb
  have tb : t ≤ N := (le_mul_of_one_le_right ht
    (by exact_mod_cast hv b : (1:ℝ) ≤ v b)).trans budget
  refine ⟨k, ?_, ⟨b, by exact_mod_cast (below b).trans_le budget⟩, ?_⟩
  · intro i
    exact_mod_cast (below i).trans_le (mul_le_mul_of_nonneg_right tb (Nat.cast_nonneg (v i)))
  intro i j
  have le : ((d+2)*k i+1)*v j ≤ ((d+2)*k j+(d+1))*v i := by
    have h : (((d:ℝ)+2)*k i+1)*v j ≤ (((d:ℝ)+2)*k j+(d+1:ℝ))*v i := by
      linarith only [mul_le_mul_of_nonneg_right (bounds i).1 (Nat.cast_nonneg (α := ℝ) (v j)),
        mul_le_mul_of_nonneg_right (bounds j).2 (Nat.cast_nonneg (α := ℝ) (v i))]
    exact_mod_cast h
  apply le.lt_of_ne
  intro eq
  have e := congrArg (fun u => u % (d+2)) eq
  rw [Nat.mul_mod, Nat.mul_add_mod, modv j, mul_one,
    Nat.mod_mod, Nat.mod_eq_of_lt (show 1 < d+2 by omega)] at e
  rw [Nat.mul_mod, Nat.mul_add_mod, modv i, mul_one,
    Nat.mod_mod, Nat.mod_eq_of_lt (show d+1 < d+2 by omega)] at e
  omega

/-- Each modular test supplies all lap numbers by division. -/
lemma decode {d N : ℕ} {v : Fin (d+1) → ℕ} (hv : ∀ i, 0 < v i)
    {i : Fin (d+1)} {u : ℕ} (budget : ∃ b, ((d+2)*u+1)*v b < (d+2)*N*v i)
    (ok : ∀ j, v i ≤ (((d+2)*u+1)*v j) % ((d+2)*v i) ∧
        (((d+2)*u+1)*v j) % ((d+2)*v i) < (d+1)*v i) :
    ∃ k : Fin (d+1) → ℕ, (∃ b, k b < N) ∧
      ∀ j l, ((d+2)*k j+1)*v l < ((d+2)*k l+(d+1))*v j := by
  let x := fun j => ((d+2)*u+1)*v j
  let k := fun j => x j / ((d+2)*v i)
  have bounds (j) : ((d+2)*k j+1)*v i ≤ x j ∧ x j < ((d+2)*k j+(d+1))*v i := by
    have e : (d+2)*v i*k j + x j % ((d+2)*v i) = x j := Nat.div_add_mod _ _
    have h : v i ≤ x j % ((d+2)*v i) ∧ x j % ((d+2)*v i) < (d+1)*v i := ok j
    constructor <;> linarith only [e,h.1,h.2]
  refine ⟨k, ?_, ?_⟩
  · obtain ⟨b,hb⟩ := budget
    change x b < _ at hb
    refine ⟨b, Nat.lt_of_mul_lt_mul_left (a := (d+2)*v i) ?_⟩
    linarith only [hb, (bounds b).1, hv i]
  intro j l
  apply Nat.lt_of_mul_lt_mul_right (a := v i)
  have le := Nat.mul_le_mul_right (v l) (bounds j).1
  have lt := Nat.mul_lt_mul_of_pos_right (bounds l).2 (hv j)
  unfold x at le lt
  linarith only [le, lt]

/-- Selecting a maximal lower endpoint reduces the search from the
whole box to at most N times the sum of the speeds many tests. -/
lemma encode {d N : ℕ} {v k : Fin (d+1) → ℕ} (hv : ∀ i, 0 < v i)
    (box : ∀ i, k i < N*v i) (budget : ∃ b, k b < N)
    (cross : ∀ i j, ((d+2)*k i+1)*v j < ((d+2)*k j+(d+1))*v i) :
    ∃ i, ∃ u < N*v i, (∃ b, ((d+2)*u+1)*v b < (d+2)*N*v i) ∧
      ∀ j, v i ≤ (((d+2)*u+1)*v j) % ((d+2)*v i) ∧
        (((d+2)*u+1)*v j) % ((d+2)*v i) < (d+1)*v i := by
  let f := fun i => (↑((d+2)*k i+1) : ℝ) / v i
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨i, k i, box i, ?_, ?_⟩
  · obtain ⟨b,hb⟩ := budget
    refine ⟨b, (cross i b).trans_le (Nat.mul_le_mul_right _ ?_)⟩
    nlinarith [Nat.mul_le_mul_left (d+2) (show k b+1 ≤ N from hb)]
  intro j
  have lo : ((d+2)*k j+1)*v i ≤ ((d+2)*k i+1)*v j := by
    have le := (div_le_div_iff₀ (by exact_mod_cast hv j : (0:ℝ) < v j)
      (by exact_mod_cast hv i : (0:ℝ) < v i)).mp (hmax j (Finset.mem_univ _))
    exact_mod_cast le
  have hi := cross i j
  have quot : ((d+2)*k i+1)*v j / ((d+2)*v i) = k j := by
    apply Nat.div_eq_of_lt_le <;> linarith only [lo,hi,hv i]
  have rem := Nat.div_add_mod (((d+2)*k i+1)*v j) ((d+2)*v i)
  rw [quot] at rem
  constructor <;> linarith only [lo,hi,rem]

/-- The arithmetic reduction loses no dimensions or rounds. -/
theorem converse (h : OMA.R_arxiv_2111_13688_R1_H2_R1.H1) : H1 := by
  intro d hd du
  obtain ⟨N,pN,works⟩ := h d hd du
  refine ⟨N,pN,?_⟩
  intro v hv _ _ modv
  obtain ⟨t,ht,hb,hs⟩ := works (fun i => v i) (fun i => by exact_mod_cast hv i)
  obtain ⟨k,box,b,cross⟩ := necessary hd hv modv ht hb hs
  exact encode hv box b cross

/-- A six-runner example in the restricted family. These five speeds
are chosen inside Rifford's non-covering region (§4.3). The slowest
moving runner must start a second round, and two rounds suffice. -/
theorem six_runners :
    let v : Fin 5 → ℕ := ![211,547,721,943,1243]
    Function.Injective v ∧ (∀ i j, i ≠ j → Nat.Coprime (v i) (v j)) ∧
    (∀ i, v i % 6 = 1) ∧
    ∀ N : ℕ, (∃ t : ℝ, 0 ≤ t ∧ (∃ i, t*(v i : ℝ) ≤ N) ∧
      ∀ i, 1/(4+2:ℝ) ≤ Int.fract (t*(v i : ℝ)) ∧
        Int.fract (t*(v i : ℝ)) ≤ 1-1/(4+2:ℝ)) ↔ 2 ≤ N := by
  let v : Fin 5 → ℕ := ![211,547,721,943,1243]
  have hv : ∀ i, 0 < v i := by decide +kernel
  have modv : ∀ i, v i % 6 = 1 := by decide +kernel
  refine ⟨?_, by decide +kernel, modv, ?_⟩
  · intro i j
    exact (show ∀ i j, v i = v j → i = j by decide +kernel) i j
  intro N
  constructor
  · rintro ⟨t,ht,hb,hs⟩
    by_contra! h
    obtain ⟨k,box,b,cross⟩ := necessary (d := 4) (N := N) (v := v)
      (by decide) hv modv ht hb (by norm_num at hs ⊢; exact hs)
    obtain ⟨i,u,_,⟨j,lim⟩,ok⟩ := encode (d := 4) (v := v) hv box b cross
    have low : 211 ≤ v j := (show ∀ j, 211 ≤ v j by decide +kernel) j
    have up : v i ≤ 1243 := (show ∀ i, v i ≤ 1243 by decide +kernel) i
    have small : (6*u+1)*211 < 6*v i :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ low)
        (lim.trans_le (Nat.mul_le_mul_right _ (by omega)))
    have pu : u < 6 := by omega
    have check : ∀ a : Fin 5, ∀ z : Fin 6, (6*z.val+1)*211 < 6*v a →
        ¬ ∀ l, v a ≤ ((6*z.val+1)*v l) % (6*v a) ∧
           ((6*z.val+1)*v l) % (6*v a) < 5*v a := by decide +kernel
    exact check i ⟨u,pu⟩ small ok
  · intro h
    let k : Fin 5 → ℕ := ![1,3,4,5,7]
    have test : ∀ i j, (6*k i+1)*v j < (6*k j+5)*v i := by decide +kernel
    have bud : ∃ b, k b < N := ⟨0, (show k 0 < 2 by decide +kernel).trans_le h⟩
    simpa using realize (d := 4) (v := v) (k := k) hv bud test

theorem main : H1 → H2 → OMA.R_arxiv_2111_13688_R1_H2_R1.H1 := by
  intro arith closed d hd du
  obtain ⟨N, pn, test⟩ := arith d hd du
  refine ⟨N, pn, ?_⟩
  intro w hw
  choose v s ps pv iv cv mv close using (fun n : ℕ => approx (n := n) w hw)
  let u := fun n i => (v n i : ℝ) / s n
  apply closed d N w hw u
  · intro i
    have small : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have lim : Tendsto (fun _ : ℕ => w i) atTop (𝓝 (w i)) := tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using lim.sub small)
      (by simpa only [add_zero] using lim.add small)
      (fun n => (close n i).1) (fun n => (close n i).2)
  · intro n
    obtain ⟨a, u₀, _, budget, ok⟩ := test (v n) (pv n) (iv n) (cv n) (mv n)
    obtain ⟨k, b, cross⟩ := decode (pv n) budget ok
    obtain ⟨t, ht, ⟨i, hi⟩, good⟩ := realize (pv n) b cross
    have cancel (j) : t*s n*u n j = t*v n j := by
      unfold u
      field_simp [(ps n).ne']
    refine ⟨t*s n, mul_nonneg ht (ps n).le, ⟨i, by rwa [cancel]⟩, ?_⟩
    intro j
    rw [cancel]
    exact good j

end OMA.R_arxiv_2111_13688_R1_H2_R1_H1_R1
