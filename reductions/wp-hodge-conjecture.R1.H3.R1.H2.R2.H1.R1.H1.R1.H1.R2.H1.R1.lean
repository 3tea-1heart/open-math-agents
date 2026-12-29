import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Projective cap estimates from a reversible operator

By @William7743. The angular bins are those in the parent reduction.
H1 asks for a local network on a finite sample. It has no prescribed
number of vertices, no mass bound on any ball, and no conditions on
sums over annuli. Its conductances and potential can depend on the
center. The same weights must serve all centers.

The geometric existence assertion in H1 remains open. The supporting
line inequalities only compare pairs of sampled values. A signed source
with positive part confined to small radii must send net flux across
every intermediate threshold. Its total is at least one.
Truncating the potential at a slope found by this argument gives the
critical lower bound on the first bin.

H2 is a scalar estimate on a finite reversible network. Its use here
converts two local drift estimates and approximate subharmonicity into
all the required first moments. A separate error budget r allows
larger deviations at individual vertices. It has no projective assumptions.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1
open OMA.S_wp_hodge_conjecture Set Metric
open scoped BigOperators Topology ContDiff

/-- Open geometric input at arbitrarily small edge scales. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X d k α → period α c = 0) →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  ∃ η : ℝ, 0 < η ∧
  ∀ Fp : Finset (E → ℂ), ∃ B : ℝ, 1 ≤ B ∧
  ∀ e : ℝ, 0 < e → e ≤ 1/4 →
  ∃ (N : ℕ) (z : Fin N → E) (w : Fin N → ℝ),
    (∀ i, (∑ a, z i a * star (z i a)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
    ∀ i,
    let b := fun j => ∑ a, star (z i a) * z j a
    let s := fun j => max (1-‖b j‖^2) (‖(b j)⁻¹ • z j - z i‖^2/2)
    ∃ (A : Fin N → Fin N → ℝ) (G d' f r : Fin N → ℝ),
      (∀ j, w j ≤ r j) ∧ (∑ j, r j) ≤ 1 ∧
      (∀ j y, 0 ≤ A j y) ∧ (∀ j y, A j y = A y j) ∧
      (∀ j y, A j y ≠ 0 → s j ≤ 1/2 → s y - s j ≤ e) ∧
      (∀ j, s j ≤ 1/2 →
        ((k:ℝ) - ((k:ℝ)+1) * s j) * w j - e*r j ≤ (∑ y, A j y * (s y - s j)) ∧
        (∑ y, A j y * (s y - s j)) ≤ ((k:ℝ)+1) * w j ∧
        (∑ y, A j y * (Real.log (1-s j) - Real.log (1-s y))) ≤
          (k:ℝ)*w j + e*r j) ∧
      1 ≤ (∑ j, f j) ∧ (∀ j, e < s j → f j ≤ 0) ∧
      (∀ j, s j ≤ 1/2 → ∀ y, G j - d' j * (s y - s j) ≤ G y) ∧
      (∀ j, 0 < s j → s j ≤ 1/2 → 0 ≤ d' j ∧ d' j * (s j)^k ≤ C) ∧
      (∀ j, s j ≤ 1/2 →
        (∑ y, A j y * (G y - G j)) ≤ -f j) ∧
      ∀ P ∈ Fp, Differentiable ℂ P →
        let p := fun j => ‖P ((b j)⁻¹ • z j)‖^2
        ∀ j, s j ≤ 1/2 → p j ≤ B ∧
          -e * r j ≤ ∑ y, A j y * (p y - p j)

/-- A scalar cap estimate with a common local error. -/
def H2 : Prop :=
  ∀ (N l : ℕ) (k m B e : ℝ), 0 ≤ k → 2 ≤ m → 2 * (l : ℝ) ≤ m →
  1 ≤ B → 0 ≤ e → e ≤ 1/4 →
  ∀ (s w r p : Fin N → ℝ) (h : Fin N → ℕ) (A : Fin N → Fin N → ℝ),
    (∀ j, 0 ≤ s j) → (∀ j, 0 ≤ w j) → (∀ j, w j ≤ r j) → (∑ j, r j) ≤ 1 →
    (∀ j, 0 ≤ p j) → (∀ j, s j ≤ 1/2 → p j ≤ B) →
    (∀ j, m * s j ≤ h j) → (∀ j, h j ≤ l ↔ m * s j < l) →
    (∀ j y, 0 ≤ A j y) → (∀ j y, A j y = A y j) →
    (∀ j y, A j y ≠ 0 → s j ≤ 1/2 → s y - s j ≤ e) →
    (∀ j, s j ≤ 1/2 → (k - (k+1) * s j) * w j - e*r j ≤
      ∑ y, A j y * (s y - s j)) →
    (∀ j, s j ≤ 1/2 → (∑ y, A j y * (Real.log (1-s j) - Real.log (1-s y))) ≤
      k*w j + e*r j) →
    (∀ j, s j ≤ 1/2 → -e * r j ≤ ∑ y, A j y * (p y - p j)) →
    (∑ j, if h j ≤ l then w j * p j * (k*l - (k+1)*h j) else 0) ≤
      m * ((k+2)*B+1) * e

variable {N : ℕ}

/-- A symmetric array has zero total divergence, without any regularity assumptions. -/
lemma cancel_flow (A : Fin N → Fin N → ℝ) (sym : ∀ i j, A i j = A j i)
    (v : Fin N → ℝ) :
    ∑ j, ∑ y, A j y * (v y - v j) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [sym y j]

/-- A nonzero source cannot be isolated by a gap in the list of radii.
The cutoff radius can therefore be chosen from the actual vertices. -/
lemma radial_vertex {m e : ℝ} (hm : 2 ≤ m) (small : 4 * m * e ≤ 1)
    (s G u : Fin N → ℝ) (unit : 1 ≤ ∑ j, u j)
    (outside : ∀ j, e < s j → u j ≤ 0)
    (A : Fin N → Fin N → ℝ) (sym : ∀ j y, A j y = A y j)
    (near : ∀ j y, A j y ≠ 0 → s j ≤ 1/2 → s y - s j ≤ e)
    (green : ∀ j, s j ≤ 1/2 →
      (∑ y, A j y * (G y - G j)) ≤ -u j) :
    ∃ t, 1 ≤ 2*m*s t ∧ 4*m*s t < 3 := by
  by_contra miss
  have pm : 0 < m := by linarith
  have stay (j y : Fin N) (a : A j y ≠ 0) (u : 2*m*s j < 1) : 2*m*s y < 1 := by
    by_contra! high
    have h : s j ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ pm
      linarith only [hm,u]
    have inc := mul_le_mul_of_nonneg_left (near j y a h)
      (show 0 ≤ 4*m by positivity)
    exact miss ⟨y,high,by linarith only [inc,small,u]⟩
  let v := fun j => if 2*m*s j < 1 then G j else 0
  have step (j : Fin N) :
      (∑ y, A j y * (v y - v j)) ≤ -u j := by
    by_cases hj : 2*m*s j < 1
    · have h : s j ≤ 1/2 := by
        apply le_of_mul_le_mul_left _ pm
        linarith only [hm,hj]
      refine le_trans ?_ (green j h)
      apply Finset.sum_le_sum
      intro y _
      by_cases z : A j y = 0
      · simp [z]
      · simp [v,hj,stay j y z hj]
    · have lt : e < s j := by
        apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*m by positivity)
        linarith only [small, le_of_not_gt hj]
      refine le_trans ?_ (neg_nonneg.mpr (outside j lt))
      apply Finset.sum_nonpos
      intro y _
      by_cases z : A j y = 0
      · simp [z]
      · have far : ¬ 2*m*s y < 1 := fun hy => hj (stay y j (by rwa [sym y j]) hy)
        simp [v,hj,far]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => step j)
  rw [cancel_flow A sym v, Finset.sum_neg_distrib] at total
  linarith only [unit,total]

/-- Slopes at distinct radii are ordered by the two secant inequalities. -/
lemma slope_drop {s G d : Fin N → ℝ}
    (supp : ∀ j, s j ≤ 1/2 → ∀ y, G j - d j * (s y - s j) ≤ G y)
    {t j : Fin N} (lt : s t < s j) (hj : s j ≤ 1/2) : d j ≤ d t := by
  by_contra! bad
  linarith [supp j hj t, supp t (lt.le.trans hj) j,
    mul_pos (sub_pos.mpr bad) (sub_pos.mpr lt)]

lemma cut_edge {s G d : Fin N → ℝ}
    (supp : ∀ j, s j ≤ 1/2 → ∀ y, G j - d j * (s y - s j) ≤ G y)
    {t j : Fin N} (ht : s t ≤ 1/2) (hj : s j ≤ 1/2) (y : Fin N) :
    let q := fun z => if s z ≤ s t then G z - G t + d t * (s z - s t) else 0
    q y - q j ≤ G y - G j + d (if s j ≤ s t then t else j) * (s y - s j) := by
  dsimp only
  by_cases lt : s j ≤ s t
  · rw [if_pos lt, if_pos lt]
    have h := supp t ht y
    split_ifs <;> linarith
  · rw [if_neg lt, if_neg lt]
    split_ifs with hy
    · have u := mul_le_mul_of_nonpos_right (slope_drop supp (not_le.mp lt) hj)
        (sub_nonpos.mpr hy)
      linarith [supp j hj t]
    · linarith [supp j hj y]

lemma cut_slope {D b r m : ℝ} {k : ℕ}
    (pm : 0 < m) (pb : 0 ≤ b) (fix : 1 ≤ m * r)
    (h : b * r^k ≤ D) : b ≤ D * m^k := by
  have u := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=k) fix) pb
  have t := mul_le_mul_of_nonneg_right h (pow_nonneg pm.le k)
  rw [mul_assoc, ← mul_pow, mul_comm r] at t
  simpa using u.trans t

/-- An upper bound on angular drift and a Green function with unit flux
force the critical mass on the first bin. No bound on the number of
vertices or on the smallest vertex weight is used. -/
lemma inner_mass {k : ℕ} {m D K e : ℝ} (hm : 2 ≤ m) (pK : 0 ≤ K)
    (small : 4 * m * e ≤ 1)
    (s w : Fin N → ℝ) (h : Fin N → ℕ)
    (pw : ∀ j, 0 ≤ w j)
    (bin : ∀ j, h j ≤ 1 ↔ m * s j < 1)
    (A : Fin N → Fin N → ℝ)
    (pa : ∀ j y, 0 ≤ A j y) (sym : ∀ j y, A j y = A y j)
    (locality : ∀ j y, A j y ≠ 0 → s j ≤ 1/2 → s y - s j ≤ e)
    (upper : ∀ j, s j ≤ 1/2 → (∑ y, A j y * (s y - s j)) ≤ K * w j)
    (G d f : Fin N → ℝ)
    (unit : 1 ≤ ∑ j, f j) (outside : ∀ j, e < s j → f j ≤ 0)
    (supp : ∀ j, s j ≤ 1/2 → ∀ y, G j - d j * (s y - s j) ≤ G y)
    (slope : ∀ j, 0 < s j → s j ≤ 1/2 → 0 ≤ d j ∧ d j * (s j)^k ≤ D)
    (green : ∀ j, s j ≤ 1/2 →
      (∑ y, A j y * (G y - G j)) ≤ -f j) :
    1 ≤ D * 2^k * K * m^k * (∑ j, if h j ≤ 1 then w j else 0) := by
  have pm : 0 < m := by linarith
  obtain ⟨t,lt,ut⟩ := radial_vertex hm small s G f unit outside A sym locality green
  have pt : 0 < s t := pos_of_mul_pos_right (by linarith only [lt] : 0 < 2*m*s t)
    (show 0 ≤ 2*m by positivity)
  have bt : s t ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ pm
    linarith only [hm,ut]
  let q := fun j => if s j ≤ s t then G j - G t + d t * (s j - s t) else 0
  let C := D * 2^k * K * m^k
  have bd : d t ≤ D * (2*m)^k :=
    cut_slope (by positivity) (slope t pt bt).1 lt (slope t pt bt).2
  have each (j : Fin N) :
      (∑ y, A j y * (q y - q j)) ≤
      C * (if h j ≤ 1 then w j else 0) - f j := by
    by_cases here : h j ≤ 1
    · rw [if_pos here]
      have b := (bin j).mp here
      have near : s j ≤ 1/2 := by
        apply le_of_mul_le_mul_left _ pm
        linarith only [hm,b]
      let u := if s j ≤ s t then t else j
      have pu : 0 < s u := by
        dsimp only [u]
        split_ifs with l
        · exact pt
        · exact pt.trans (not_le.mp l)
      have bu : s u ≤ 1/2 := by
        dsimp only [u]
        split_ifs <;> assumption
      have pd := (slope u pu bu).1
      have cap : d u ≤ D * (2*m)^k := by
        dsimp only [u]
        split_ifs with l
        · exact bd
        · exact (slope_drop supp (not_le.mp l) near).trans bd
      have dom := mul_le_mul_of_nonneg_right cap (mul_nonneg pK (pw j))
      have sum : (∑ y, A j y * (q y - q j)) ≤
          (∑ y, A j y * (G y - G j)) + d u * ∑ y, A j y * (s y - s j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro y _
        apply (mul_le_mul_of_nonneg_left
          (cut_edge supp bt near y) (pa j y)).trans
        change A j y * (G y - G j + d u * (s y - s j)) ≤ _
        exact le_of_eq (by ring)
      refine sum.trans ((add_le_add (green j near)
          (mul_le_mul_of_nonneg_left (upper j near) pd)).trans ?_)
      dsimp only [C]
      rw [mul_pow] at dom
      linarith
    · have far : 1 ≤ m * s j := le_of_not_gt (mt (bin j).mpr here)
      have lt : e < s j := by
        apply lt_of_mul_lt_mul_left _ pm.le
        linarith only [small,far]
      have fj : ¬ s j ≤ s t := by
        intro low
        linarith only [ut,far,mul_le_mul_of_nonneg_left low pm.le]
      have zero : q j = 0 := if_neg fj
      rw [if_neg here, mul_zero, zero_sub]
      refine le_trans ?_ (neg_nonneg.mpr (outside j lt))
      apply Finset.sum_nonpos
      intro y _
      by_cases hy : A j y = 0
      · simp [hy]
      by_cases yr : s y ≤ s t
      · have step := locality y j (by rwa [sym y j]) (yr.trans bt)
        have stop := mul_le_mul_of_nonneg_left step (show 0 ≤ 4*m by positivity)
        linarith only [stop,ut,small,far,mul_le_mul_of_nonneg_left yr pm.le]
      · have zy : q y = 0 := if_neg yr
        simp [zero,zy]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  rw [cancel_flow A sym q, Finset.sum_sub_distrib, ← Finset.mul_sum] at total
  exact unit.trans (sub_nonneg.mp total)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2.H1 := by
  intro input analytic n dim X proj k kd dk c onX smooth cycle vanishing
  obtain ⟨C,hC,net⟩ := input n dim X proj k kd dk c onX smooth cycle vanishing
  have pk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have pc : 1 ≤ C * 2^k * ((k:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
      (one_le_pow₀ (by norm_num))) (by linarith)
  refine ⟨C * 2^k * ((k:ℝ)+1),pc,?_⟩
  intro F hf E
  obtain ⟨η,pη,panels⟩ := net F hf
  refine ⟨η,pη,?_⟩
  intro R Fp
  obtain ⟨B,hB,network⟩ := panels Fp
  let M := max R 2
  let m : ℝ := M
  have hm : 2 ≤ m := by
    change (2:ℝ) ≤ (M:ℝ)
    exact_mod_cast (le_max_right R 2)
  have pm : 0 < m := by linarith
  have pB : 0 < B := by linarith
  let D := m * (((k:ℝ)+2)*B+1)
  have pD : 0 < D := by dsimp only [D]; positivity
  let e := min (1/4:ℝ) (min ((4*m)⁻¹) ((m⁻¹)^(k+1)/D))
  have pe : 0 < e := by dsimp only [e]; positivity
  have se : e ≤ 1/4 := min_le_left _ _
  have u : e ≤ (4*m)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have small : 4*m*e ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 4*m)).trans
    exact le_of_eq (mul_inv_cancel₀ (by positivity))
  have v : e ≤ (m⁻¹)^(k+1)/D := (min_le_right _ _).trans (min_le_right _ _)
  have error : D*e ≤ (m⁻¹)^(k+1) := by
    rw [mul_comm]
    exact (le_div_iff₀ pD).mp v
  obtain ⟨N,z,w,live,detect,pw,total,rows⟩ := network e pe se
  refine ⟨M,N,z,w,le_max_left _ _,live,detect,pw,total,?_⟩
  intro i
  let b := fun j => ∑ a, star (z i a) * z j a
  let s := fun j => max (1-‖b j‖^2) (‖(b j)⁻¹ • z j - z i‖^2/2)
  let h := fun j => 1 + ⌊m * s j⌋₊
  have ps (j : Fin N) : 0 ≤ s j :=
    le_max_of_le_right (by positivity)
  have bin (j : Fin N) (l : ℕ) : h j ≤ l ↔ m * s j < l := by
    rw [← Nat.floor_lt (mul_nonneg pm.le (ps j))]
    dsimp only [h]
    omega
  obtain ⟨A,G,d',f,r,wr,sumr,pa,sym,near,drift,unit,outside,supp,sl,green,tests⟩ := rows i
  constructor
  · exact inner_mass (k:=k) hm (show 0 ≤ (k:ℝ)+1 by positivity) small
      s w h pw (fun j => by simpa only [Nat.cast_one] using bin j 1)
      A pa sym near (fun j hj => (drift j hj).2.1) G d' f unit outside supp sl green
  · intro P member hol l _ cap
    let p := fun j => ‖P ((b j)⁻¹ • z j)‖^2
    have rad : 2*(l:ℝ) ≤ m := by
      change 2*(l:ℝ) ≤ (M:ℝ)
      exact_mod_cast cap
    have round (j : Fin N) : m * s j ≤ h j := by
      have q := Nat.lt_floor_add_one (m * s j)
      dsimp only [h]
      rw [Nat.cast_add,Nat.cast_one,add_comm]
      exact q.le
    have test := tests P member hol
    exact (analytic N l k m B e pk hm rad hB pe.le se s w r p h A ps pw wr sumr
      (fun _ => sq_nonneg _) (fun j hj => (test j hj).1) round (fun j => bin j l)
      pa sym near (fun j hj => (drift j hj).1) (fun j hj => (drift j hj).2.2)
      (fun j hj => (test j hj).2)).trans error

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1
