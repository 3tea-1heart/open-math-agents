import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Gallium71

/-!
Stability under simultaneous displacements. The first hypothesis concerns
the second variation for arbitrary velocities. Taking the three coordinate
directions with independent scalar coefficients at each atom gives a
positive semidefinite weighted graph Laplacian, with signed edge weights
(22 - 5 r^6) / r^14. This implies that every nontrivial partition has a
crossing edge with r^6 ≤ 22/5. The trace argument for a rigidly translated
component appears in Zhang and Cui, PC-90225, §2. The scalar tests here
also allow arbitrary real coefficients on all vertices.

For transverse motion at a bond of length d below one, the two-endpoint
principal minor gives c(A+B) ≤ AB with c = (2-d^6)/d^14, where A and B
are the external directional stiffnesses. If n-2 ≤ 12c, each endpoint
has a neighbour off every plane containing the bond, at distance below
(7/2)^(1/6). This applies in particular for n = 13 and 14.

The virial identity and the directional trace give a separate exclusion
for all n. In every direction there must be a bond with sixth power below
7/2 projecting more than d/(9n), where d is the shortest distance.
Thus H2 only needs to supply a trial shape for clusters passing these tests.
We optimize the scale of that shape in the proof of main.
-/
namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1_H2_R1
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open Finset
open scoped InnerProductSpace
variable {N : ℕ}

/-- Stability under all simultaneous linear displacements. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ x : Fin n → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ v : Fin n → EuclideanSpace ℝ (Fin 3),
    0 ≤ ∑ i, ∑ j,
      let s := dist (x i) (x j)^2
      let u := v i-v j
      ‖u‖^2 * ((s^4)⁻¹ - 2*(s^7)⁻¹) +
        ⟪u,x i-x j⟫_ℝ^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹)

/-- A scale-free trial for the surviving three-dimensional configurations. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ n : ℕ, 13 ≤ n → ∀ x : Fin n → E,
    let r := fun i j => dist (x i) (x j)
    (∀ a b, a ≠ b → 7/8 < r a b) →
    (∃ i j, i ≠ j ∧ r i j < 1) →
    (∀ i, (∑ k ∈ univ.erase i, pairEnergy (r i k)) ≤ -1/2) →
    (∀ i (v : E), (∑ k ∈ univ.erase i, (r i k^6 - 2) *
      ⟪v,x i - x k⟫_ℝ / r i k^14) = 0) →
    (∀ i (p : E), (∀ k, k ≠ i → p ≠ x k) →
      (∑ k ∈ univ.erase i, pairEnergy (r i k)) ≤
        ∑ k ∈ univ.erase i, pairEnergy (dist p (x k))) →
    (∀ i j, i ≠ j → r i j < 1 →
      ∀ p : E, (∀ k ∈ (univ.erase i).erase j, p ≠ x k) →
      pairEnergy (r i j) + 1/2 ≤
        ∑ k ∈ (univ.erase i).erase j, (pairEnergy (dist p (x k)) -
          pairEnergy (r i k) - pairEnergy (r j k))) →
    (25*(n:ℝ)-98)/6 ≤ -4*energy x →
    (∀ v : Fin n → E,
    0 ≤ ∑ i, ∑ j,
      let s := r i j^2
      let u := v i-v j
      ‖u‖^2 * ((s^4)⁻¹ - 2*(s^7)⁻¹) +
        ⟪u,x i-x j⟫_ℝ^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹)) →
    (∀ w : Fin n → ℝ, 0 ≤ ∑ i, ∑ j,
      ((22 - 5*r i j^6) / r i j^14) * (w i - w j)^2) →
    (∀ S : Finset (Fin n), S.Nonempty → (∃ j, j ∉ S) →
      ∃ i ∈ S, ∃ j ∉ S, r i j^6 ≤ 22/5) →
    (∀ i j, i ≠ j → r i j < 1 →
    ∀ v : E, ‖v‖ = 1 → ⟪v,x i-x j⟫_ℝ = 0 →
      let T := (univ.erase i).erase j
      let d := r i j
      let c := (2-d^6)/d^14
      let W := fun a b =>
        let s := r a b^2
        (s^4)⁻¹ - 2*(s^7)⁻¹ + ⟪v,x a-x b⟫_ℝ^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹)
      let A := ∑ k ∈ T, W i k
      let B := ∑ k ∈ T, W j k
      c < A ∧ c < B ∧ c*(A+B) ≤ A*B ∧ 4*c ≤ A+B ∧
      ((n:ℝ)-2 ≤ 12*c → ∃ k ∈ T, r i k^6 < 7/2 ∧ ⟪v,x i-x k⟫_ℝ ≠ 0)) →
    (∀ i j, i ≠ j → r i j < 1 →
    (∀ a b, a ≠ b → r i j ≤ r a b) →
    ∀ v : E, ‖v‖ = 1 →
      ∃ a b, r a b^6 < 7/2 ∧
        r i j < 9*(n:ℝ)*|⟪v,x a-x b⟫_ℝ|) →
    ∃ y : Fin n → E, Function.Injective y ∧
      -4 * energy x < (∑ a, ∑ b ∈ Ioi a, (dist (y a) (y b)^6)⁻¹)^2 /
        (∑ a, ∑ b ∈ Ioi a, (dist (y a) (y b)^12)⁻¹)

-- Credit: @drdedge. Adapted from the FCC certificate and scaling lemmas
-- of https://github.com/lefttosolve2/open-math-agents/pull/376175
namespace Strip
theorem scale_sum {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) (hc : 0 < c) (k : ℕ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (dist (c • x i) (c • x j) ^ k)⁻¹) =
      (∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ k)⁻¹) / c^k := by
  simp only [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, mul_pow, mul_inv,
    ← Finset.mul_sum, div_eq_inv_mul]

theorem sum_pos {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : Function.Injective x) (k : ℕ) :
    0 < ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ k)⁻¹ := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i < j := Nat.zero_lt_one
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨j, Finset.mem_Ioi.mpr hij, inv_pos.mpr (pow_pos (dist_pos.mpr (hx.ne hij.ne)) _)⟩

/-- The best dilation has sixth power 2A/B. It realizes energy
minus one quarter of the scale invariant score B²/A. -/
theorem realize_score {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : Function.Injective x) :
    let A := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 12)⁻¹
    let B := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 6)⁻¹
    ∃ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y = -(B^2 / A)/4 := by
  intro A B
  have ha : 0 < A := sum_pos hn x hx _
  have hb : 0 < B := sum_pos hn x hx _
  let c := (2*A/B) ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc6 : c^6 = 2*A/B := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  refine ⟨fun i => c • x i, (smul_right_injective _ hc.ne').comp hx, ?_⟩
  simp only [energy, pairEnergy, Finset.sum_sub_distrib]
  rw [scale_sum _ _ hc, scale_sum _ _ hc]
  change A / c^12 - B / c^6 = _
  rw [show c^12 = (c^6)^2 by rw [← pow_mul], hc6]
  field_simp
  ring

/-- Global optimality bounds the score of every injective trial shape. -/
theorem score_bound {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) (y : Fin N → EuclideanSpace ℝ (Fin 3)) (hy : Function.Injective y) :
    let A := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ 12)⁻¹
    let B := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ 6)⁻¹
    B^2 / A ≤ -4 * energy x := by
  intro A B
  obtain ⟨z,hz,he⟩ := realize_score hn y hy
  have h := hx.2 z hz
  rw [he] at h
  change energy x ≤ -(B^2 / A)/4 at h
  linarith

/-- Integer certificate for the first two periods of a 3 by 3 FCC strip.
C is carried credit, in units of 1/30. The nearest three shells contribute
at least 30, 7, 2 units per pair, respectively. -/
theorem strip_certificate :
    ∃ X Y Z : ℕ → ℤ,
      let D := fun i j => (X i-X j)^2 + (Y i-Y j)^2 + (Z i-Z j)^2
      let W := fun d : ℤ => if d = 2 then 30 else if d = 4 then 7 else if d = 6 then 2 else 0
      (∀ i j, i < j → 2 ≤ D i j) ∧
        ∀ N, 125*N ≤ 490 + ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, W (D i j) := by
  let X := fun n : ℕ => (![1,0,-1,0,0,1,-1,-1,1] : Fin 9 → ℤ) ⟨n%9, by omega⟩
  let Y := fun n : ℕ => (![0,1,0,-1,0,1,1,-1,-1] : Fin 9 → ℤ) ⟨n%9, by omega⟩
  let Z := fun n : ℕ => (2:ℤ)*(n/9:ℕ) + if n%9 < 4 then 0 else 1
  let D := fun i j => (X i-X j)^2 + (Y i-Y j)^2 + (Z i-Z j)^2
  let W := fun d : ℤ => if d = 2 then 30 else if d = 4 then 7 else if d = 6 then 2 else 0
  let C := fun n : ℕ =>
    (if n < 9 then ![490,365,270,182,124,119,88,64,40]
     else ![23,3,13,30,77,87,65,50,35] : Fin 9 → ℕ) ⟨n%9, by omega⟩
  have hfinite : ∀ i : Fin 18, (∀ j : Fin 18, j < i → 2 ≤ D j.val i.val) ∧
      125 + C (i.val+1) ≤ C i.val + ∑ j ∈ Finset.range i.val, W (D j i.val) := by
    unfold C W D X Y Z
    decide
  have hz (n) : Z (9+n) = 2+Z n := by
    unfold Z
    have h : (9+n)%9 = n%9 := by omega
    rw [h]
    omega
  have hper (i j) : D (9+i) (9+j) = D i j := by
    unfold D X Y
    rw [hz, hz, add_sub_add_left_eq_sub]
    have h (n : ℕ) : (9+n)%9 = n%9 := by omega
    simp only [h]
  have hc (n : ℕ) (hn : 9 ≤ n) : C (9+n) = C n := by
    have h : (9+n)%9 = n%9 := by omega
    simp only [C, if_neg (by omega : ¬ 9+n < 9), if_neg (not_lt.mpr hn), h]
  have hrow (j : ℕ) : (∀ i, i < j → 2 ≤ D i j) ∧
      125+C (j+1) ≤ C j + ∑ i ∈ Finset.range j, W (D i j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < 18
      · have h := hfinite ⟨j,hj⟩
        exact ⟨fun i hi => h.1 ⟨i,by omega⟩ hi, h.2⟩
      obtain ⟨k,hk,rfl⟩ : ∃ k, 9 ≤ k ∧ j = 9+k := ⟨j-9, by omega, by omega⟩
      obtain ⟨hsep,hbound⟩ := ih k (by omega)
      constructor
      · intro i hi
        by_cases hi' : i < 9
        · have hi0 : Z i ≤ 1 := by unfold Z; omega
          have hj0 : 4 ≤ Z (9+k) := by unfold Z; omega
          have hsq : (3:ℤ)^2 ≤ (Z (9+k) - Z i)^2 :=
            pow_le_pow_left₀ (by decide) (by omega) _
          unfold D
          linarith only [hsq, sq_nonneg (X i-X (9+k)), sq_nonneg (Y i-Y (9+k))]
        obtain ⟨l,rfl⟩ : ∃ l, i = 9+l := ⟨i-9, by omega⟩
        rw [hper]
        exact hsep l (by omega)
      · rw [add_assoc, hc _ (by omega), hc _ hk, Finset.sum_range_add]
        simp only [hper]
        omega
  refine ⟨X,Y,Z,fun i j hij => (hrow j).1 i hij, ?_⟩
  have hsum (N : ℕ) : 125*N + C N ≤
      490 + ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, W (D i j) := by
    induction N with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact le_rfl
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := (hrow n).2
      omega
  exact fun N => (Nat.le_add_right _ _).trans (hsum N)

theorem shell_value {r : ℝ} {d : ℤ} (h : 2 ≤ d) (hr : r^2 = d) :
    let W : ℤ → ℕ := fun t : ℤ => if t = 2 then 30 else if t = 4 then 7 else if t = 6 then 2 else 0
    (W d : ℝ) ≤ 30*(16*(r^6)⁻¹-64*(r^12)⁻¹) := by
  intro W
  rw [show r^6 = (r^2)^3 by rw [← pow_mul], show r^12 = (r^2)^6 by rw [← pow_mul], hr]
  by_cases h2 : d = 2
  · norm_num [h2, W]
  by_cases h4 : d = 4
  · norm_num [h4, W]
  by_cases h6 : d = 6
  · norm_num [h6, W]
  have hd : 2 ≤ (d:ℝ) := by exact_mod_cast h
  have hp : 0 < (d:ℝ) := by linarith
  have h3 := pow_le_pow_left₀ (by norm_num) hd 3
  simp only [W, if_neg h2, if_neg h4, if_neg h6, Nat.cast_zero]
  apply mul_nonneg (by norm_num)
  field_simp
  linarith

theorem pairs_range (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, f i.val j.val) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, f i j := by
  have hi (i : Fin N) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp
  simp only [hi, Finset.sum_filter, Fin.lt_def]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range j, f i j) N]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val then f i j.val else 0) N, ← Finset.sum_filter]
  have he : (Finset.range N).filter (fun i => i < j.val) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun h => h.trans j.isLt
  rw [he]

/-- A concrete lower bound on the optimal score. The square
(B-8A)² makes 16B-64A a lower bound on B²/A, so only three
neighbor shells are needed for the trial shape. -/
theorem strip_bound {N : ℕ} (hn : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) : (25*(N:ℝ)-98)/6 ≤ -4 * energy x := by
  obtain ⟨X,Y,Z,hstrip⟩ := strip_certificate
  let D := fun i j => (X i-X j)^2 + (Y i-Y j)^2 + (Z i-Z j)^2
  let W : ℤ → ℕ := fun d : ℤ => if d = 2 then 30 else if d = 4 then 7 else if d = 6 then 2 else 0
  let y := fun i : Fin N => (WithLp.toLp 2 ![(X i.val:ℝ),(Y i.val:ℝ),(Z i.val:ℝ)] :
    EuclideanSpace ℝ (Fin 3))
  have hd (i j) : dist (y i) (y j)^2 = (D i.val j.val : ℝ) := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, y, Real.dist_eq, sq_abs, D]
  have hne (i j : Fin N) (hij : i < j) : y i ≠ y j := by
    intro h
    have hzero := hd i j
    rw [h, dist_self] at hzero
    have h2 : (2:ℝ) ≤ (D i.val j.val:ℝ) := by exact_mod_cast hstrip.1 i.val j.val hij
    linarith
  have hy : Function.Injective y := by
    intro i j h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact (hne i j h1 h).elim
    · exact h1
    · exact (hne j i h1 h.symm).elim
  let A := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j)^12)⁻¹
  let B := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j)^6)⁻¹
  have ha : 0 < A := sum_pos hn y hy _
  have hlow : 125*(N:ℝ) ≤
      490 + ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, (W (D i j):ℝ) := by
    exact_mod_cast hstrip.2 N
  rw [← pairs_range N (fun i j => (W (D i j):ℝ))] at hlow
  have hs : (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (W (D i.val j.val):ℝ)) ≤ 30*(16*B-64*A) := by
    simp only [A, B, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    exact shell_value (hstrip.1 i.val j.val (show i < j from Finset.mem_Ioi.mp hj)) (hd i j)
  apply le_trans _ (score_bound hn x hx y hy)
  change (25*(N:ℝ)-98)/6 ≤ B^2 / A
  apply le_trans (b := 16*B-64*A) (by linarith only [hlow, hs])
  exact (le_div_iff₀ ha).mpr (by linarith only [sq_nonneg (B-8*A)])

end Strip

/-- Test the signed Laplacian on arbitrary values at two distinguished
vertices, grounding all remaining vertices. -/
lemma two_nodes (W : Fin N → Fin N → ℝ) (sym : ∀ i j, W i j = W j i)
    (psd : ∀ w : Fin N → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (w i-w j)^2)
    (i j : Fin N) (ij : i ≠ j) (c : ℝ) (hc : 0 < c) (bond : W i j = -c) :
    let T := (univ.erase i).erase j
    let A := ∑ k ∈ T, W i k
    let B := ∑ k ∈ T, W j k
    c < A ∧ c < B ∧ c*(A+B) ≤ A*B ∧ 4*c ≤ A+B := by
  intro T A B
  have split (f : Fin N → ℝ) : (∑ k, f k) = (∑ k ∈ T, f k) + f j + f i := by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
    rw [← sum_erase_add _ f (mem_univ i), ← sum_erase_add _ f hj]
  have q (a b : ℝ) : 0 ≤ A*a^2 + B*b^2 - c*(a-b)^2 := by
    let w (k : Fin N) := if k = i then a else if k = j then b else 0
    let g (k l : Fin N) := W k l * (w k-w l)^2
    have wi : w i = a := by simp [w]
    have wj : w j = b := by simp [w,ij.symm]
    have wz (k) (hk : k ∈ T) : w k = 0 := by
      simp [w,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
    have gs (k l) : g k l = g l k := by unfold g; rw [sym k l,sub_sq_comm]
    have row (k) (hk : k ∈ T) : (∑ l, g k l) = g i k + g j k := by
      rw [split, sum_eq_zero (fun l hl => show g k l = 0 by simp [g,wz k hk,wz l hl]),
        gs k j,gs k i,zero_add,add_comm]
    have ri : (∑ k ∈ T, g i k) = A*a^2 := by
      unfold A
      rw [sum_mul]
      exact sum_congr rfl fun k hk => by simp [g,wi,wz k hk]
    have rj : (∑ k ∈ T, g j k) = B*b^2 := by
      unfold B
      rw [sum_mul]
      exact sum_congr rfl fun k hk => by simp [g,wj,wz k hk]
    have h : 0 ≤ ∑ k, ∑ l, g k l := psd w
    rw [split, sum_congr rfl row, sum_add_distrib, split (g j), split (g i), ri,rj,gs j i] at h
    simp only [g,wi,wj,bond,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    linarith only [h]
  have det : c^2 ≤ (A-c)*(B-c) := by
    have h := discrim_le_zero (a := A-c) (b := 2*c) (c := B-c)
      (fun t => by linarith only [q t 1])
    unfold discrim at h
    linarith only [h]
  have ha : 0 ≤ A-c := by linarith only [q 1 0]
  have hb : 0 ≤ B-c := by linarith only [q 0 1]
  have prod := (sq_pos_of_pos hc).trans_le det
  exact ⟨sub_pos.mp (pos_of_mul_pos_left prod hb),sub_pos.mp (pos_of_mul_pos_right prod ha),
    by linarith only [det],by linarith only [q 1 (-1)]⟩

/-- A uniform upper bound for the tangential stiffness. -/
lemma tangent_cap {r : ℝ} (hr : 0 < r) :
    ((r^2)^4)⁻¹ - 2*((r^2)^7)⁻¹ ≤ 1/12 := by
  let y := r^2
  have hy : 0 < y := by unfold y; positivity
  have h : 0 ≤ y^7 - 12*y^3 + 24 := by
    by_cases e : y ≤ 3/2
    · have p := mul_nonneg (sq_nonneg (y-3/2))
        (show 0 ≤ y^5+3*y^4+27/4*y^3+27/2*y^2+213/16*y+153/16 by positivity)
      linarith only [p,e]
    · linarith only [sq_nonneg (y^3-4),
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge e)) (show 0 ≤ (y^3)^2 by positivity)]
  change (y^4)⁻¹ - 2*(y^7)⁻¹ ≤ 1/12
  field_simp
  linarith only [h]


/-- The negative transverse stiffness of a short bond forces support
at both endpoints, with a joint product bound. -/
lemma transverse (stable : H1) (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) :
    ∀ i j, i ≠ j → dist (x i) (x j) < 1 →
    ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → ⟪v,x i-x j⟫_ℝ = 0 →
      let T := (univ.erase i).erase j
      let d := dist (x i) (x j)
      let c := (2-d^6)/d^14
      let W := fun a b =>
        let s := dist (x a) (x b)^2
        (s^4)⁻¹ - 2*(s^7)⁻¹ + ⟪v,x a-x b⟫_ℝ^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹)
      let A := ∑ k ∈ T, W i k
      let B := ∑ k ∈ T, W j k
      c < A ∧ c < B ∧ c*(A+B) ≤ A*B ∧ 4*c ≤ A+B ∧
      ((n:ℝ)-2 ≤ 12*c → ∃ k ∈ T, dist (x i) (x k)^6 < 7/2 ∧ ⟪v,x i-x k⟫_ℝ ≠ 0) := by
  intro i j ij short v unit ortho T d c W A B
  have hd : 0 < d := dist_pos.mpr (hx.1.ne ij)
  have h6 : d^6 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le short.le 6
  have hc : 0 < c := div_pos (by linarith only [h6]) (by positivity)
  have bond : W i j = -c := by
    simp only [W,ortho,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    change ((d^2)^4)⁻¹ - 2*((d^2)^7)⁻¹ = -((2-d^6)/d^14)
    field_simp
    ring
  have sym (a b) : W a b = W b a := by
    simp only [W,inner_sub_right]
    rw [dist_comm (x a) (x b),sub_sq_comm]
  have psd (w : Fin n → ℝ) : 0 ≤ ∑ a, ∑ b, W a b * (w a-w b)^2 := by
    refine (stable n x hx (fun k => w k • v)).trans_eq ?_
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [W,← sub_smul,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs,real_inner_smul_left]
    ring
  obtain ⟨hA,hB,det,add⟩ := two_nodes W sym psd i j ij c hc bond
  refine ⟨hA,hB,det,add,?_⟩
  intro count
  by_contra! flat
  have cap (k) (hk : k ∈ T) : W i k ≤ 1/12 := by
    have ki := (mem_erase.mp (mem_erase.mp hk).2).1
    have hp := dist_pos.mpr (hx.1.ne ki.symm)
    refine le_trans (add_le_of_nonpos_right ?_) (tangent_cap hp)
    by_cases r : dist (x i) (x k)^6 < 7/2
    · simp [flat k hk r]
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    field_simp
    linarith only [le_of_not_gt r]
  have card : (T.card:ℝ) = (n:ℝ)-2 := by
    have a : ((univ.erase i).card:ℝ)+1 = n := by
      exact_mod_cast (card_erase_add_one (mem_univ i)).trans (by simp)
    have b : (T.card:ℝ)+1 = (univ.erase i).card := by
      exact_mod_cast card_erase_add_one (mem_erase.mpr ⟨ij.symm,mem_univ _⟩)
    linarith only [a,b]
  have up := sum_le_sum cap
  rw [sum_const,nsmul_eq_mul,card] at up
  linarith only [up,hA,count]

/-- Sum the diagonal tests for a signed Laplacian. -/
lemma total_stiff (W : Fin N → Fin N → ℝ) (diag : ∀ i, W i i = 0)
    (psd : ∀ w : Fin N → ℝ, 0 ≤ ∑ a, ∑ b, W a b * (w a-w b)^2) :
    0 ≤ ∑ a, ∑ b, W a b := by
  let w (k i : Fin N) : ℝ := if i = k then 1 else 0
  have h (a b : Fin N) : (∑ k, W a b * (w k a-w k b)^2) = 2*W a b := by
    by_cases e : a = b
    · simp [e,diag]
    have f (k) : (w k a-w k b)^2 = (if a = k then (1:ℝ) else 0) +
        (if b = k then (1:ℝ) else 0) := by
      by_cases ha : a = k
      · subst k; simp [w,Ne.symm e]
      by_cases hb : b = k <;> simp [w,ha,hb]
    simp only [← mul_sum,f,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    ring
  have p := sum_nonneg (s := univ) fun k _ => psd (w k)
  rw [sum_comm] at p
  have r (a : Fin N) : (∑ k, ∑ b, W a b * (w k a-w k b)^2) = 2*∑ b, W a b := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun b _ => h a b
  simp_rw [r, ← mul_sum] at p
  linarith only [p]

lemma scale_work (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) :
    (∑ a, ∑ b, (dist (x a) (x b)^6-2)*dist (x a) (x b)^2 / dist (x a) (x b)^14) = 0 := by
  let g (a b : Fin N) :=
    (dist (x a) (x b)^6-2)*⟪x a,x a-x b⟫_ℝ / dist (x a) (x b)^14
  have row (a) : ∑ b, g a b = 0 := by
    rw [← sum_erase_add _ _ (mem_univ a)]
    exact (add_eq_zero_iff_eq_neg.mpr (by
      have h := OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1.balance x hx a (x a)
      simpa [g] using h))
  have work (a b) : (dist (x a) (x b)^6-2)*dist (x a) (x b)^2 / dist (x a) (x b)^14 =
      g a b + g b a := by
    unfold g
    rw [dist_comm (x b) (x a), ← neg_sub (x a) (x b),inner_neg_right,
      ← add_div,← mul_add,← sub_eq_add_neg,← inner_sub_left,real_inner_self_eq_norm_sq,
      ← dist_eq_norm]
  simp only [work,sum_add_distrib,row,zero_add]
  rw [sum_comm]
  exact sum_eq_zero fun a _ => row a

lemma loss {a r : ℝ} (ha : 5/4 ≤ a) (root : a^3 = 2) (hr : 0 < r) :
    0 ≤ (r^6-2)*(r^2-a)/r^14 ∧ (r < 1 → 1/4 /r^14 ≤ (r^6-2)*(r^2-a)/r^14) := by
  have f : r^6-2 = (r^2-a)*(r^4+r^2*a+a^2) := by linarith only [root]
  constructor
  · rw [f, mul_right_comm, ← sq]
    have : 0 < a := by linarith only [ha]
    positivity
  intro h
  have h6 : r^6 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le h.le 6
  have h2 : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le h.le 2
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul (show (1:ℝ) ≤ 2-r^6 by linarith)
    (show 1/4 ≤ a-r^2 by linarith) (by norm_num) (by linarith : 0 ≤ 2-r^6)]

lemma small_projection {a r d n z : ℝ} (ha : 0 < a) (ub : a ≤ 4/3)
    (hd : 0 < d) (hn : 0 < n) (hr : d ≤ r) (flat : r^6 < 7/2 → 9*n*|z| ≤ d) :
    a*(z^2*(28*((r^2)^8)⁻¹ - 8*((r^2)^5)⁻¹)) ≤ 112/(243*n^2*d^14) := by
  have hp := hd.trans_le hr
  by_cases b : r^6 < 7/2
  · have hz : z^2 ≤ (d/(9*n))^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀ (by positivity)).mpr
        (by linarith only [flat b])) 2
    have e : 28*((r^2)^8)⁻¹ - 8*((r^2)^5)⁻¹ ≤ 28*(d^16)⁻¹ := by
      apply le_trans (sub_le_self _ (by positivity))
      rw [← pow_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hr 16)
    calc
      _ ≤ a * (z^2 * (28*(d^16)⁻¹)) := by gcongr
      _ ≤ (4/3) * ((d/(9*n))^2 * (28*(d^16)⁻¹)) := by gcongr
      _ = _ := by field_simp; ring
  · have e : 28*((r^2)^8)⁻¹ - 8*((r^2)^5)⁻¹ ≤ 0 := by
      field_simp
      linarith only [le_of_not_gt b]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) e)) (by positivity)


/-- Every direction sees a short-range bond of appreciable projected
length. The proof combines the virial identity with the diagonal
second variations along that direction. -/
lemma width (stable : H1) (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 3))
    (hx : IsOptimal x) :
    ∀ i j, i ≠ j → dist (x i) (x j) < 1 →
    (∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) →
    ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      ∃ a b, dist (x a) (x b)^6 < 7/2 ∧
        dist (x i) (x j) < 9*(n:ℝ)*|⟪v,x a-x b⟫_ℝ| := by
  intro i j ij short near v unit
  let d := dist (x i) (x j)
  have hd : 0 < d := dist_pos.mpr (hx.1.ne ij)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let t := (2:ℝ) ^ ((3:ℕ):ℝ)⁻¹
  have root : t^3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have ht : 5/4 ≤ t := by
    by_contra! h
    have e := pow_lt_pow_left₀ h (show 0 ≤ t by unfold t; positivity) (by decide : 3 ≠ 0)
    linarith only [e,root]
  have ht' : t ≤ 4/3 := by
    by_contra! h
    have e := pow_lt_pow_left₀ h (by norm_num) (by decide : 3 ≠ 0)
    linarith only [e,root]
  have tp : 0 < t := by linarith only [ht]
  let W := fun a b =>
    let s := dist (x a) (x b)^2
    (s^4)⁻¹ - 2*(s^7)⁻¹ + ⟪v,x a-x b⟫_ℝ^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹)
  have psd (w : Fin n → ℝ) : 0 ≤ ∑ a, ∑ b, W a b * (w a-w b)^2 := by
    refine (stable n x hx (fun k => w k • v)).trans_eq ?_
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [W,← sub_smul,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs,real_inner_smul_left]
    ring
  have tr := total_stiff W (fun a => by simp [W]) psd
  by_contra! flat
  let K := 112/(243*(n:ℝ)^2*d^14)
  let F (a b : Fin n) := (dist (x a) (x b)^6-2)*dist (x a) (x b)^2 / dist (x a) (x b)^14
  let D (a b : Fin n) := (dist (x a) (x b)^6-2)*(dist (x a) (x b)^2-t)/dist (x a) (x b)^14
  have pos (a b) : 0 ≤ D a b := by
    by_cases e : a = b
    · simp [D,e]
    exact (loss ht root (dist_pos.mpr (hx.1.ne e))).1
  have cell (a b) : t * W a b - F a b + D a b ≤ K := by
    by_cases e : a = b
    · simp [W,F,D,e]; unfold K; positivity
    have h := small_projection tp ht' hd hn (near a b e) (flat a b)
    refine le_trans (le_of_eq ?_) h
    have hp := dist_pos.mpr (hx.1.ne e)
    simp only [W,F,D]
    field_simp
    ring
  have tot := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) fun b _ => cell a b)
  simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at tot
  have vir : ∑ a, ∑ b, F a b = 0 := scale_work x hx
  have cap : (n:ℝ)*(n*K) < 2*(1/4/d^14) := by
    unfold K
    field_simp
    norm_num
  have lower : 1/4/d^14 ≤ D i j := (loss ht root hd).2 short
  have row (a b) : D a b ≤ ∑ l, D a l :=
    single_le_sum (f := D a) (fun k _ => pos a k) (mem_univ b)
  have p : (∑ b, D i b) + (∑ b, D j b) ≤ ∑ a, ∑ b, D a b := by
    rw [← sum_erase_add _ (fun a => ∑ b, D a b) (mem_univ j)]
    exact add_le_add (single_le_sum (f := fun a => ∑ b, D a b)
      (fun a _ => sum_nonneg (fun b _ => pos a b)) (mem_erase.mpr ⟨ij,mem_univ i⟩)) le_rfl
  have eq : D j i = D i j := by unfold D; rw [dist_comm]
  linarith only [tot,vir,cap,lower,row i j,row j i,p,eq,mul_nonneg tp.le tr]

lemma trace_pair (a b : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let s := dist a b ^ 2
    (∑ k : Fin 3,
      let u := t • EuclideanSpace.single k (1:ℝ)
      ‖u‖^2 * ((s^4)⁻¹ - 2*(s^7)⁻¹) +
        ⟪u,a-b⟫_ℝ^2 * (28*(s^8)⁻¹ - 8*(s^5)⁻¹)) =
        (22-5*dist a b^6) / dist a b^14 * t^2 := by
  intro s
  have h : (∑ k, ((a-b) k)^2) = s := by
    unfold s
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have e (k : Fin 3) : ‖EuclideanSpace.single k (1:ℝ)‖ = 1 := by simp
  simp only [norm_smul, e, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_smul_left, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_trivial, one_mul,mul_pow,sum_add_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [h]
  unfold s
  by_cases hz : dist a b = 0
  · norm_num [hz]
  field_simp
  ring

lemma laplacian (stable : H1) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (w : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, ((22 - 5*dist (x i) (x j)^6) / dist (x i) (x j)^14) * (w i - w j)^2 := by
  let v := fun (k : Fin 3) (i : Fin N) => w i • EuclideanSpace.single k (1:ℝ)
  have h := sum_nonneg (s := univ) (fun k _ => stable N x hx (v k))
  rw [sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [v, ← sub_smul]
  exact trace_pair (x i) (x j) (w i-w j)

lemma connected (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : Function.Injective x)
    (lap : ∀ w : Fin N → ℝ, 0 ≤ ∑ i, ∑ j,
      ((22 - 5*dist (x i) (x j)^6) / dist (x i) (x j)^14) * (w i - w j)^2)
    (S : Finset (Fin N)) (ha : S.Nonempty) (hb : ∃ j, j ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, dist (x i) (x j)^6 ≤ 22/5 := by
  by_contra! bad
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let w := fun i => if i ∈ S then (1:ℝ) else 0
  let g := fun i j => ((22-5*dist (x i) (x j)^6) / dist (x i) (x j)^14)*(w i-w j)^2
  have cross (i) (hi : i ∈ S) (j) (hj : j ∉ S) : g i j < 0 := by
    have hne : i ≠ j := fun e => hj (e ▸ hi)
    have hp := dist_pos.mpr (hx.ne hne)
    simp only [g,w,if_pos hi,if_neg hj,sub_zero,one_pow,mul_one]
    exact div_neg_of_neg_of_pos (by linarith only [bad i hi j hj]) (by positivity)
  have neg (i j) : g i j ≤ 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [g,w,hi,hj]
    · exact (cross i hi j hj).le
    · rw [show g i j = g j i by unfold g; rw [dist_comm (x i) (x j),sub_sq_comm (w i) (w j)]]
      exact (cross j hj i hi).le
    · simp [g,w,hi,hj]
  apply (lap w).not_gt
  exact sum_neg' (fun i _ => sum_nonpos fun j _ => neg i j)
    ⟨a,mem_univ _,sum_neg' (fun j _ => neg a j) ⟨b,mem_univ _,cross a ha b hb⟩⟩

theorem main : H1 → H2 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1.H2 := by
  intro stable improve n hn x sep short site force best vacancy
  have inj : Function.Injective x := by
    intro i j he
    by_contra h
    have hh := sep i j h
    rw [he,dist_self] at hh
    norm_num at hh
  by_contra! fail
  have hx : IsOptimal x := ⟨inj,fail⟩
  have lap := laplacian stable x hx
  obtain ⟨y,hy,h⟩ := improve n hn x sep short site force best vacancy
    (Strip.strip_bound (by omega) x hx) (stable n x hx) lap (connected x inj lap)
    (transverse stable n x hx) (width stable n x hx)
  exact h.not_ge (Strip.score_bound (by omega) x hx y hy)

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1_H2_R1
