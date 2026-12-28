import OMAStatements.S_oeis_a288247

/-!
# 排列格点多边形的最小面积
本证明整合了 lefttosolve2/open-math-agents 的 oeis-a288247.R1 归约树和各子证明。
上游来源为 9e6d7254c3 版本的 reductions/ 和 proofs/ 中该树的文件。
三角剖分取自 @zy32tang，整点判据与小规模构造取自 @Deldor14 和 Tom Sirgedas。
较大规模的表和验证引理取自 @dzako 等人的协作，条带构造基于 @winsid96 的方法。
22 和 48 阶构造分别来自 @sashaMSU 和 Antigravity。

先用有向三角剖分给出下界。对上界，分别验证有限数据和模 12 的十二个无穷族。
每个族的行用仿射函数编码，代入非负参数后逐项控制行列式各系数的符号。
-/

-- Credit: @Deldor14
-- Small witnesses: Tom Sirgedas, https://pastebin.com/gE8azmB4
-- The lower bound uses the integer areas of oriented triangles in a triangulation.

namespace Poly
open OMA.S_oeis_a288247 Set

/-- A coherently oriented triangulation suffices. The last condition expresses
cancellation of the two opposite orientations of each interior edge. -/
def H1 : Prop :=
  ∀ (n : ℕ), 15 < n → ∀ x y : Equiv.Perm (Fin n),
    let v := point x y
    Valid v → ∃ a b c : Fin (n-2) → Fin n,
      let area (j : Fin (n-2)) := det (v (b j) - v (a j)) (v (c j) - v (a j))
      ((∀ j, 0 < area j) ∨ ∀ j, area j < 0) ∧
      ∀ w : Fin n → Fin n → ℤ, (∀ i k, w i k = -w k i) →
        ∑ i, w i (nextVertex i) = ∑ j, (w (a j) (b j) + w (b j) (c j) + w (c j) (a j))

/-- The outstanding construction uses only integer arithmetic. For two
nonparallel edges, D is their determinant and T/D, S/D are the intersection
parameters. A positive product means the corresponding parameter lies outside [0,1]. -/
def H2 : Prop :=
  ∀ n : ℕ, 20 < n → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

lemma on_segment (a b p : ℝ × ℝ) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1,
      p.1 = a.1 + t*(b.1-a.1) ∧ p.2 = a.2 + t*(b.2-a.2) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,rfl,rfl⟩
  · rintro ⟨t,ht,hx,hy⟩
    exact ⟨t,ht,Prod.ext hx.symm hy.symm⟩

lemma product_interval (t : ℝ) : t*(t-1) ≤ 0 ↔ t ∈ Icc 0 1 := by
  constructor
  · intro h
    rcases mul_nonpos_iff.mp h with h | h
    · exact ⟨h.1,by linarith [h.2]⟩
    · linarith [h.1,h.2]
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos h.1 (sub_nonpos.mpr h.2)

lemma scaled_interval {t d w : ℝ} (hd : d ≠ 0) (hw : t*d=w) :
    w*(w-d) ≤ 0 ↔ t ∈ Icc 0 1 := by
  rw [← hw, ← product_interval]
  have eq : t*d*(t*d-d) = d^2 * (t*(t-1)) := by ring
  rw [eq, mul_nonpos_iff]
  simp [(sq_pos_of_ne_zero hd).le, not_le_of_gt (sq_pos_of_ne_zero hd)]

lemma crossing_test (a b c e : ℝ × ℝ) :
    let ux := b.1-a.1
    let uy := b.2-a.2
    let vx := e.1-c.1
    let vy := e.2-c.2
    let wx := c.1-a.1
    let wy := c.2-a.2
    let D := ux*vy-uy*vx
    let T := wx*vy-wy*vx
    let S := wx*uy-wy*ux
    D ≠ 0 → (Disjoint (segment ℝ a b) (segment ℝ c e) ↔
      0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  intro ux uy vx vy wx wy D T S hd
  have tdiv : T / D * D = T := div_mul_cancel₀ _ hd
  have sdiv : S / D * D = S := div_mul_cancel₀ _ hd
  constructor
  · intro dis
    by_contra! h
    have ht := (scaled_interval hd tdiv).mp h.1
    have hs := (scaled_interval hd sdiv).mp h.2
    let p : ℝ × ℝ := (a.1 + T/D*ux, a.2 + T/D*uy)
    apply Set.disjoint_left.mp dis ((on_segment a b p).mpr ⟨_,ht,rfl,rfl⟩)
    apply (on_segment c e p).mpr
    refine ⟨_,hs,?_,?_⟩
    · change a.1 + T/D*ux = c.1 + S/D*vx
      field_simp
      dsimp [T,S,D,ux,uy,vx,vy,wx,wy]
      ring
    · change a.2 + T/D*uy = c.2 + S/D*vy
      field_simp
      dsimp [T,S,D,ux,uy,vx,vy,wx,wy]
      ring
  · intro h
    apply Set.disjoint_left.mpr
    intro p hab hce
    obtain ⟨t,ht,hx,hy⟩ := (on_segment a b p).mp hab
    obtain ⟨s,hs,kx,ky⟩ := (on_segment c e p).mp hce
    have ex : t*ux = wx+s*vx := by dsimp [ux,wx,vx]; linarith only [hx,kx]
    have ey : t*uy = wy+s*vy := by dsimp [uy,wy,vy]; linarith only [hy,ky]
    have eqt : t*D=T := by dsimp [D,T]; linear_combination vy*ex-vx*ey
    have eqs : s*D=S := by dsimp [D,S]; linear_combination uy*ex-ux*ey
    rcases h with h|h
    · exact (not_lt_of_ge ((scaled_interval hd eqt).mpr ht)) h
    · exact (not_lt_of_ge ((scaled_interval hd eqs).mpr hs)) h

lemma valid_integer {n : ℕ} (v : Fin n → ℤ × ℤ) :
    Valid v ↔ ∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  have check (a b c e : ℤ × ℤ) (hd : det (b-a) (e-c) ≠ 0) :
      Disjoint (segment ℝ (overReals a) (overReals b)) (segment ℝ (overReals c) (overReals e)) ↔
      0 < det (c-a) (e-c) * (det (c-a) (e-c) - det (b-a) (e-c)) ∨
      0 < det (c-a) (b-a) * (det (c-a) (b-a) - det (b-a) (e-c)) := by
    have d := crossing_test (overReals a) (overReals b) (overReals c) (overReals e)
    dsimp [overReals] at d
    dsimp [det, overReals] at hd ⊢
    rw [d (by exact_mod_cast hd)]
    norm_cast
  constructor
  · intro h i j ne
    refine ⟨h.1 i j ne, fun hi hj => ?_⟩
    exact (check _ _ _ _ (h.1 i j ne)).mp (h.2 i j ne hi hj)
  · intro h
    exact ⟨fun i j ne => (h i j ne).1,fun i j ne hi hj =>
      (check _ _ _ _ (h i j ne).1).mpr ((h i j ne).2 hi hj)⟩

lemma lower_from_faces (triangulate : H1) (n : ℕ) (hn : 15 < n) (x y : Equiv.Perm (Fin n))
    (valid : Valid (point x y)) : n-2 ≤ twiceArea (point x y) := by
  let v := point x y
  obtain ⟨a,b,c,sgn,chain⟩ := triangulate n hn x y valid
  let A (j : Fin (n-2)) := det (v (b j) - v (a j)) (v (c j) - v (a j))
  change (∀ j, 0 < A j) ∨ (∀ j, A j < 0) at sgn
  have area : ∑ i, det (v i) (v (nextVertex i)) = ∑ j, A j := by
    rw [chain (fun i k => det (v i) (v k)) (by intro i k; simp only [det]; ring)]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [A, det]
    ring
  have sum_bound (f : Fin (n-2) → ℤ) (hp : ∀ i, 0 < f i) : ((n-2 : ℕ) : ℤ) ≤ ∑ j, f j := by
    calc ((n-2 : ℕ) : ℤ) = ∑ _ : Fin (n-2), (1:ℤ) := by simp
         _ ≤ _ := Finset.sum_le_sum (fun j _ => hp j)
  change n-2 ≤ (∑ i, det (v i) (v (nextVertex i))).natAbs
  rw [area]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  rcases sgn with pos | neg
  · exact (sum_bound A pos).trans (le_abs_self _)
  · have h := sum_bound (fun j => -A j) (fun j => neg_pos.mpr (neg j))
    rw [Finset.sum_neg_distrib] at h
    exact h.trans (neg_le_abs _)

lemma witness_16 : ∃ x y : Equiv.Perm (Fin 16),
    Valid (point x y) ∧ twiceArea (point x y) = 14 := by
  let xx : Fin 16 → Fin 16 := ![0, 5, 15, 2, 6, 3, 12, 9, 8, 10, 14, 13, 4, 11, 1, 7]
  let yy : Fin 16 → Fin 16 := ![0, 4, 11, 2, 5, 3, 13, 9, 7, 10, 15, 14, 6, 12, 1, 8]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_17 : ∃ x y : Equiv.Perm (Fin 17),
    Valid (point x y) ∧ twiceArea (point x y) = 15 := by
  let xx : Fin 17 → Fin 17 := ![0, 4, 9, 7, 16, 5, 2, 14, 11, 15, 10, 3, 13, 6, 12, 1, 8]
  let yy : Fin 17 → Fin 17 := ![0, 3, 6, 5, 10, 4, 2, 15, 11, 16, 12, 7, 14, 8, 13, 1, 9]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_18 : ∃ x y : Equiv.Perm (Fin 18),
    Valid (point x y) ∧ twiceArea (point x y) = 16 := by
  let xx : Fin 18 → Fin 18 := ![0, 1, 5, 10, 8, 17, 6, 3, 15, 12, 16, 11, 4, 14, 7, 13, 2, 9]
  let yy : Fin 18 → Fin 18 := ![0, 1, 4, 7, 6, 11, 5, 3, 16, 12, 17, 13, 8, 15, 9, 14, 2, 10]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_19 : ∃ x y : Equiv.Perm (Fin 19),
    Valid (point x y) ∧ twiceArea (point x y) = 17 := by
  let xx : Fin 19 → Fin 19 := ![0, 1, 9, 2, 15, 7, 17, 11, 18, 13, 10, 12, 16, 4, 6, 14, 3, 8, 5]
  let yy : Fin 19 → Fin 19 := ![0, 1, 8, 2, 14, 5, 16, 9, 17, 13, 11, 12, 15, 4, 7, 18, 3, 10, 6]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_20 : ∃ x y : Equiv.Perm (Fin 20),
    Valid (point x y) ∧ twiceArea (point x y) = 18 := by
  let xx : Fin 20 → Fin 20 := ![0, 1, 16, 6, 17, 12, 11, 8, 13, 19, 14, 18, 2, 15, 5, 7, 10, 3, 9, 4]
  let yy : Fin 20 → Fin 20 := ![0, 1, 15, 4, 16, 10, 8, 3, 11, 18, 14, 17, 2, 19, 6, 9, 13, 7, 12, 5]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288247.main := by
  intro triangulate construct n hn
  have upper : ∃ x y : Equiv.Perm (Fin n), Valid (point x y) ∧ twiceArea (point x y) ≤ n-2 := by
    by_cases large : 20 < n
    · obtain ⟨x,y,h,ha⟩ := construct n large
      exact ⟨x,y,(valid_integer _).mpr h,ha⟩
    have use_eq (q : ℕ) (w : ∃ x y : Equiv.Perm (Fin q), Valid (point x y) ∧ twiceArea (point x y) = q-2) :
        ∃ x y : Equiv.Perm (Fin q), Valid (point x y) ∧ twiceArea (point x y) ≤ q-2 := by
      obtain ⟨x,y,h,e⟩ := w
      exact ⟨x,y,h,e.le⟩
    interval_cases n
    · exact use_eq _ witness_16
    · exact use_eq _ witness_17
    · exact use_eq _ witness_18
    · exact use_eq _ witness_19
    · exact use_eq _ witness_20
  obtain ⟨x,y,h,ha⟩ := upper
  exact ⟨⟨x,y,h,ha.antisymm (lower_from_faces triangulate n hn x y h)⟩,
    fun _ ⟨x,y,h,e⟩ => e ▸ lower_from_faces triangulate n hn x y h⟩

end Poly

namespace Poly2

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 41 → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, 41 < n → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → Poly.H2 := by
  intro small large n hn
  by_cases h : n ≤ 41
  · exact small n hn h
  exact large n (lt_of_not_ge h)

end Poly2

namespace Poly22

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H3 : Prop :=
  ∀ n : ℕ, 41 < n → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → H3 → Poly2.H2 := by
  intro even odd rest n hn
  by_cases a : ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n))
  · exact even n a
  by_cases b : ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n))
  · exact odd n b
  exact rest n hn a b

end Poly22

namespace Poly223

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, 41 < n → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → Poly22.H3 := by
  intro one rest n hn a b
  by_cases c : ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n))
  · exact one n c
  exact rest n hn a b c

end Poly223

namespace Poly2232

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H3 : Prop :=
  ∀ n : ℕ, ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H4 : Prop :=
  ∀ n : ℕ, 41 < n → n ≤ 593 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → H3 → H4 → Poly223.H2 := by
  intro hfirst hsecond hthird rest n hn a b c
  by_cases d : ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n))
  · exact hfirst n d
  by_cases e : ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n))
  · exact hsecond n e
  by_cases f : ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n))
  · exact hthird n f
  have small : n ≤ 593 := by
    have r : n%12 < 12 := Nat.mod_lt _ (by decide)
    omega
  exact rest n hn small a b c d e f

end Poly2232

namespace Poly22324

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 41 < n → n ≤ 58 → n ≠ 48 → n ≠ 56 → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, 467 ≤ n → n ≤ 516 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H3 : Prop :=
  ∀ n : ℕ, 517 ≤ n → n ≤ 593 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H4 : Prop :=
  ∀ n : ℕ, 41 < n → n ≤ 466 → (n = 48 ∨ n = 56 ∨ 59 ≤ n) → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → H3 → H4 → Poly2232.H4 := by
  intro small lo hi rest n hn h a b c d e f
  by_cases high : 517 ≤ n
  · exact hi n high h a b c d e f
  by_cases mid : 467 ≤ n
  · exact lo n mid (by omega) a b c d e f
  by_cases low : n = 48 ∨ n = 56 ∨ 59 ≤ n
  · exact rest n hn (by omega) low a b c d e f
  exact small n hn (by omega) (by omega) (by omega)

end Poly22324

namespace Poly223244

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 322 ≤ n → n ≤ 377 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, 378 ≤ n → n ≤ 421 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H3 : Prop :=
  ∀ n : ℕ, 422 ≤ n → n ≤ 466 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H4 : Prop :=
  ∀ n : ℕ, 41 < n → n ≤ 321 → (n = 48 ∨ n = 56 ∨ 59 ≤ n) → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → H3 → H4 → Poly22324.H4 := by
  intro lo mid hi rest n hn h small a b c d e f
  by_cases high : 422 ≤ n
  · exact hi n high h a b c d e f
  by_cases medium : 378 ≤ n
  · exact mid n medium (by omega) a b c d e f
  by_cases low : 322 ≤ n
  · exact lo n low (by omega) a b c d e f
  exact rest n hn (by omega) small a b c d e f

end Poly223244

namespace Poly2232444

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 202 → ¬ (n = 107 ∨ n = 108 ∨ n = 110 ∨ n = 111 ∨ n = 113 ∨ n = 114 ∨ n = 116) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, 203 ≤ n → n ≤ 263 → ¬ (False) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H3 : Prop :=
  ∀ n : ℕ, 264 ≤ n → n ≤ 321 → ¬ (n = 272 ∨ n = 282 ∨ n = 296 ∨ n = 302 ∨ n = 314) → ¬ (n%12=1 ∧ 265≤n) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H4 : Prop :=
  ∀ n : ℕ, (n = 48 ∨ n = 56 ∨ (59 ≤ n ∧ n ≤ 105) ∨ n = 107 ∨ n = 108 ∨ n = 110 ∨ n = 111 ∨ n = 113 ∨ n = 114 ∨ n = 116 ∨ n = 272 ∨ n = 282 ∨ n = 296 ∨ n = 302 ∨ n = 314) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → Poly223244.H4 := by
  intro lo mid hi rest n _ h small _ _ c _ _ _
  by_cases upper : 264 ≤ n
  · by_cases bad : n = 272 ∨ n = 282 ∨ n = 296 ∨ n = 302 ∨ n = 314
    · rcases bad with rfl | rfl | rfl | rfl | rfl <;> apply rest <;> decide
    exact hi n upper h bad (fun u => c (Or.inl u))
  have top : n ≤ 263 := Nat.le_of_lt_succ (Nat.lt_of_not_ge upper)
  by_cases medium : 203 ≤ n
  · exact mid n medium top (fun h => h)
  have bound : n ≤ 202 := Nat.le_of_lt_succ (Nat.lt_of_not_ge medium)
  by_cases lower : 106 ≤ n
  · by_cases bad : n = 107 ∨ n = 108 ∨ n = 110 ∨ n = 111 ∨ n = 113 ∨ n = 114 ∨ n = 116
    · rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply rest <;> decide
    exact lo n lower bound bad
  apply rest
  rcases small with h48 | h56 | h59
  · exact Or.inl h48
  · exact Or.inr (Or.inl h56)
  · exact Or.inr (Or.inr (Or.inl ⟨h59,Nat.le_of_lt_succ (Nat.lt_of_not_ge lower)⟩))

end Poly2232444

namespace Poly22324444

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, (n = 56 ∨ (59 ≤ n ∧ n ≤ 105) ∨ n = 107 ∨ n = 108 ∨ n = 110 ∨ n = 111 ∨ n = 113 ∨ n = 114 ∨ n = 116 ∨ n = 272 ∨ n = 282 ∨ n = 296 ∨ n = 302 ∨ n = 314) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, n = 48 → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → Poly2232444.H4 := by
  intro good rest n h
  exact h.elim (rest n) (good n)

end Poly22324444

-- Credit: @zy32tang
/- Triangulate the polygon as an oriented chain, so the boundary identity
   holds simultaneously for every antisymmetric edge weight.

   At the leftmost vertex split toward the first other vertex reached by a
   sweep parallel to the opposite chord. Otherwise clip the empty corner.
   A signed crossing count along the exterior ray fixes the orientation of
   the remaining polygon even when its new leftmost vertex is elsewhere.
   Vertices on the chord are included in the splitting case. -/
namespace EarChain

abbrev Pt := ℝ × ℝ

def turn (x y z : Pt) : ℝ :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

def mix (v a b : Pt) (s t : ℝ) : Pt :=
  (v.1+s*(a.1-v.1)+t*(b.1-v.1), v.2+s*(a.2-v.2)+t*(b.2-v.2))

def seg (a b z : Pt) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = ((1-s)*a.1+s*b.1,(1-s)*a.2+s*b.2)

variable {V : Type} (p : V → Pt)

def clean (E : List (V × V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ z : Pt,
    seg (p e.1) (p e.2) z → seg (p f.1) (p f.2) z → z = p e.1 ∨ z = p e.2

def trail (x : V) : List V → V → List (V × V)
  | [], y => [(x,y)]
  | b::l, y => (x,b) :: trail b l y

def cost (w : V → V → ℤ) (E : List (V × V)) : ℤ :=
  (E.map fun e => w e.1 e.2).sum

def faceCost (w : V → V → ℤ) (t : V × V × V) : ℤ :=
  w t.1 t.2.1 + w t.2.1 t.2.2 + w t.2.2 t.1

def Tri (E : List (V × V)) (σ : ℝ) : Prop :=
  ∃ T : List (V × V × V), T.length + 2 = E.length ∧
    (∀ t ∈ T, 0 < σ * turn (p t.1) (p t.2.1) (p t.2.2)) ∧
    ∀ w : V → V → ℤ, (∀ i j, w i j = -w j i) →
      cost w E = (T.map (faceCost w)).sum

def SimpleClaim : Prop :=
  ∀ (x : V) (l : List V), 2 ≤ l.length → (x::l).Nodup →
    clean p (trail x l x) → ∃ σ : ℝ, Tri p (trail x l x) σ

variable {V : Type} {p : V → Pt}

def rim : List V → List (V × V)
  | [] => []
  | x::s => trail x s x

def border (a v b : V) (m : List V) : List (V × V) :=
  (a,v)::(v,b)::trail b m a

private theorem trail_length (x : V) (s : List V) (y : V) :
    (trail x s y).length = s.length + 1 := by
  induction s generalizing x <;> simp_all [trail]

private theorem trail_cut (x : V) (s : List V) (v : V) (t : List V) (y : V) :
    trail x (s ++ v::t) y = trail x s v ++ trail v t y := by
  induction s generalizing x <;> simp_all [trail]

private theorem tail_pair {x y : V} {s : List V} {e : V × V}
    (h : e ∈ trail x s y) : e.1 ∈ x::s ∧ e.2 ∈ y::s := by
  induction s generalizing x with
  | nil => simp [trail] at h; simp [h]
  | cons b s ih =>
    simp only [trail,List.mem_cons] at h
    rcases h with rfl | k
    · simp
    · obtain ⟨u,v⟩ := ih k
      simp only [List.mem_cons] at u v ⊢
      tauto

private theorem trail_start {z x : V} (s : List V) (y : V) (h : z ∈ x::s) :
    ∃ t, (z,t) ∈ trail x s y := by
  induction s generalizing x with
  | nil => simp at h; subst z; exact ⟨y,by simp [trail]⟩
  | cons b s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b,by simp [trail]⟩
    obtain ⟨t,k⟩ := ih h
    exact ⟨t,by simp [trail,k]⟩

private theorem rim_rotate (s t : List V) : (rim (s++t)).Perm (rim (t++s)) := by
  cases s with
  | nil => simp
  | cons x s =>
    cases t with
    | nil => simp
    | cons y t =>
      simp only [List.cons_append, rim, trail_cut]
      exact List.perm_append_comm

private theorem change_order {E F : List (V × V)} (h : E.Perm F) (hc : clean p E) :
    clean p F :=
  fun e he f hf => hc e (h.mem_iff.mpr he) f (h.mem_iff.mpr hf)

private theorem change_tri_order {E F : List (V × V)} {σ : ℝ}
    (h : E.Perm F) (ht : Tri p E σ) : Tri p F σ := by
  obtain ⟨T,sz,ok,val⟩ := ht
  exact ⟨T,sz.trans h.length_eq,ok,fun w hw =>
    ((h.map (fun e : V × V => w e.1 e.2)).sum_eq).symm.trans (val w hw)⟩

private theorem normalize_rim (inj : Function.Injective fun i => (p i).1)
    (s : List V) (len : 3 ≤ s.length) (nd : s.Nodup) :
    ∃ a v b m, (rim s).Perm (border a v b m) ∧ s.length = m.length+3 ∧
      (v::a::b::m).Nodup ∧ ∀ z ∈ a::b::m, (p v).1 < (p z).1 := by
  classical
  have ns : s.toFinset.Nonempty := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil s (show s ≠ [] by rintro rfl; simp at len)
    exact ⟨v,List.mem_toFinset.mpr hv⟩
  obtain ⟨v,hv,minimal⟩ := s.toFinset.exists_min_image (fun i => (p i).1) ns
  obtain ⟨q,t,eq⟩ := List.append_of_mem (List.mem_toFinset.mp hv)
  have rot : (rim s).Perm (rim (v::(t++q))) := by
    rw [eq]; exact rim_rotate q (v::t)
  have seq : s.Perm (v::(t++q)) := by rw [eq]; exact List.perm_append_comm
  have l2 := seq.length_eq
  obtain ⟨b,m,a,h⟩ : ∃ b m a, t++q = b::(m++[a]) := by
    have sz : 2 ≤ (t++q).length := by simp only [List.length_cons] at l2; omega
    generalize t++q = u at sz ⊢
    cases u with
    | nil => simp at sz
    | cons c u =>
      cases u using List.reverseRecOn with
      | nil => simp at sz
      | append_singleton l d _ => exact ⟨c,l,d,rfl⟩
  rw [h] at seq rot l2
  have pr : s.Perm (v::a::b::m) :=
    seq.trans (by simpa only [List.append_nil,List.cons_append] using
      (List.perm_middle (a := a) (l₁ := b::m) (l₂ := [])).cons v)
  have nd' := pr.nodup_iff.mp nd
  refine ⟨a,v,b,m,?_,by simp at l2; omega,nd',?_⟩
  · have r := rim_rotate (v::b::m) [a]
    simpa [rim,trail,border] using rot.trans r
  · intro z hz
    have zs := pr.mem_iff.mpr (List.mem_cons_of_mem _ hz)
    exact lt_of_le_of_ne (minimal z (List.mem_toFinset.mpr zs)) (fun e =>
      (List.nodup_cons.mp nd').1 (inj e ▸ hz))

private theorem seg_swap {x y z : Pt} (h : seg x y z) : seg y x z := by
  obtain ⟨t,ht,hu,rfl⟩ := h
  exact ⟨1-t,by linarith,by linarith,by ext <;> dsimp <;> ring⟩

private theorem seg_from (x y : Pt) : seg x y x :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

private theorem zero_turn_seg {v a b : Pt} (hb : v.1 < b.1) (ha : b.1 ≤ a.1)
    (eq : turn a v b = 0) : seg v a b := by
  let t := (b.1-v.1)/(a.1-v.1)
  have pos := sub_pos.mpr (hb.trans_le ha)
  refine ⟨t,div_nonneg (by linarith) pos.le, (div_le_iff₀ pos).mpr (by linarith),?_⟩
  unfold turn at eq
  ext <;> dsimp [t] <;> field_simp <;> linarith

private theorem corner_turn {v a b : V} {m : List V}
    (inj : Function.Injective fun i => (p i).1)
    (nd : (v::a::b::m).Nodup) (low : ∀ z ∈ a::b::m, (p v).1 < (p z).1)
    (cl : clean p (border a v b m)) : turn (p a) (p v) (p b) ≠ 0 := by
  intro eq
  have va := low a (by simp)
  have vb := low b (by simp)
  have ab : p a ≠ p b := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      (List.mem_cons.mpr (.inl (inj (congrArg Prod.fst h))))
  have av : p a ≠ p v := fun h => va.ne (congrArg Prod.fst h.symm)
  have bv : p b ≠ p v := fun h => vb.ne (congrArg Prod.fst h.symm)
  have diff : (a,v) ≠ (v,b) := fun h => av (congrArg p (congrArg Prod.fst h))
  have ha : (a,v) ∈ border a v b m := by simp [border]
  have hb : (v,b) ∈ border a v b m := by simp [border]
  rcases le_total (p b).1 (p a).1 with h | h
  · have q := cl _ ha _ hb diff (p b) (seg_swap (zero_turn_seg vb h eq))
      (seg_swap (seg_from ..))
    exact q.elim ab.symm bv
  · have e : turn (p b) (p v) (p a) = 0 := by unfold turn at *; linarith
    have q := cl _ hb _ ha diff.symm (p a) (zero_turn_seg va h e) (seg_from ..)
    exact q.elim av ab

/-- Cramer's rule in the two directions based at v. -/
private lemma barrier_coords (v a b x : Pt) (hd : turn v a b ≠ 0) :
    ∃ i j : ℝ, x = mix v a b i j := by
  refine ⟨turn v x b / turn v a b, turn v a x / turn v a b, Prod.ext ?_ ?_⟩ <;>
    simp only [mix] <;> field_simp <;> unfold turn <;> ring

private lemma barrier_unique {v a b : Pt} (hd : turn v a b ≠ 0) {i j k l : ℝ}
    (e : mix v a b i j = mix v a b k l) : i = k ∧ j = l := by
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  simp only [mix] at h₁ h₂
  constructor
  · apply mul_right_cancel₀ hd
    unfold turn
    linear_combination (b.2 - v.2) * h₁ - (b.1 - v.1) * h₂
  · apply mul_right_cancel₀ hd
    unfold turn
    linear_combination (a.1 - v.1) * h₂ - (a.2 - v.2) * h₁

/-- Moving from (s,t) to (i,j), the first coordinate vanishes on the side
when its relative decrease is at least that of the second coordinate. -/
private lemma barrier_clip (s t i j : ℝ) (hs : 0 < s) (hst : s+t ≤ 1)
    (low : i+j ≤ s+t) (hi : i ≤ 0) (rel : i*t ≤ j*s) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (1-r)*s + r*i = 0 ∧
      0 ≤ (1-r)*t + r*j ∧ (1-r)*t + r*j ≤ 1 := by
  have d : 0 < s-i := by linarith
  let r := s / (s-i)
  have rp : 0 < r := div_pos hs d
  have ru : r ≤ 1 := (div_le_one d).mpr (by linarith)
  have z : (1-r)*s + r*i = 0 := by
    unfold r
    field_simp
    ring
  refine ⟨r, rp.le, ru, z, ?_, ?_⟩
  · have q : (1-r)*t + r*j = (j*s-i*t)/(s-i) := by
      unfold r
      field_simp
      ring
    rw [q]
    exact div_nonneg (sub_nonneg.mpr rel) d.le
  · linarith [mul_nonneg rp.le (sub_nonneg.mpr low)]

private lemma barrier_reverse {x y z : Pt} (h : seg x y z) : seg y x z := by
  obtain ⟨r, hr, hr', rfl⟩ := h
  refine ⟨1-r, by linarith, by linarith, Prod.ext ?_ ?_⟩ <;> dsimp <;> ring

/-- An endpoint no farther out than the hit either lies strictly between
the two rays, or is one of the two allowed vertices. -/
private lemma barrier_end (v a b x y : Pt) (hd : turn v a b ≠ 0)
    (avoidA : ∀ z, seg x y z → seg v a z → z = a ∧ (z = x ∨ z = y))
    (avoidB : ∀ z, seg x y z → seg v b z → z = b ∧ (z = x ∨ z = y))
    (s t i j k l p : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t ≤ 1)
    (hit : seg x y (mix v a b s t)) (hx : x = mix v a b i j) (hy : y = mix v a b k l)
    (hp : p ≤ 1) (es : s = (1-p)*i+p*k) (et : t = (1-p)*j+p*l)
    (low : i+j ≤ s+t) :
    (0 < i ∧ 0 < j) ∨ (i+j = 1 ∧ (x = a ∨ x = b)) := by
  have ea : a = mix v a b 1 0 := by simp [mix]
  have eb : b = mix v a b 0 1 := by simp [mix]
  have along (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      seg x y (mix v a b ((1-r)*s+r*i) ((1-r)*t+r*j)) := by
    obtain ⟨q, hq, hq', e⟩ := hit
    refine ⟨(1-r)*q, mul_nonneg (by linarith) hq, ?_, ?_⟩
    · nlinarith [mul_nonneg hr hq]
    calc
      _ = ((1-r)*(mix v a b s t).1 + r*(mix v a b i j).1,
           (1-r)*(mix v a b s t).2 + r*(mix v a b i j).2) := by
          apply Prod.ext <;> simp only [mix] <;> ring
      _ = _ := by rw [e, ← hx]; apply Prod.ext <;> dsimp <;> ring
  by_cases pos : 0 < i ∧ 0 < j
  · exact Or.inl pos
  right
  have side : (i ≤ 0 ∧ i*t ≤ j*s) ∨ (j ≤ 0 ∧ j*s ≤ i*t) := by
    rcases le_total (i*t) (j*s) with h | h
    · refine Or.inl ⟨?_, h⟩
      by_contra! hi
      have hj : j ≤ 0 := le_of_not_gt fun h' => pos ⟨hi,h'⟩
      exact (mul_pos hi ht).not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hj hs.le))
    · refine Or.inr ⟨?_, h⟩
      by_contra! hj
      have hi : i ≤ 0 := le_of_not_gt fun h' => pos ⟨h',hj⟩
      exact (mul_pos hj hs).not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hi ht.le))
  rcases side with ⟨hi, rel⟩ | ⟨hj, rel⟩
  · obtain ⟨r, hr, hr', z, q0, q1⟩ := barrier_clip s t i j hs hst low hi rel
    have e := along r hr hr'
    rw [z] at e
    obtain ⟨eq, ex | ey⟩ := avoidB _ e
      ⟨_, q0, q1, by apply Prod.ext <;> simp only [mix] <;> ring⟩
    · have b' := ex.symm.trans eq
      obtain ⟨e₁,e₂⟩ := barrier_unique hd (hx.symm.trans (b'.trans eb))
      exact ⟨by linarith, Or.inr b'⟩
    · have k0 := (barrier_unique hd (hy.symm.trans ((ey.symm.trans eq).trans eb))).1
      rw [k0, mul_zero, add_zero] at es
      exact False.elim (hs.not_ge (es.le.trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) hi)))
  · obtain ⟨r, hr, hr', z, q0, q1⟩ := barrier_clip t s j i ht (by linarith)
      (by linarith) hj rel
    have e := along r hr hr'
    rw [z] at e
    obtain ⟨eq, ex | ey⟩ := avoidA _ e
      ⟨_, q0, q1, by apply Prod.ext <;> simp only [mix] <;> ring⟩
    · have a' := ex.symm.trans eq
      obtain ⟨e₁,e₂⟩ := barrier_unique hd (hx.symm.trans (a'.trans ea))
      exact ⟨by linarith, Or.inl a'⟩
    · have l0 := (barrier_unique hd (hy.symm.trans ((ey.symm.trans eq).trans ea))).2
      rw [l0, mul_zero, add_zero] at et
      exact False.elim (ht.not_ge (et.le.trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) hj)))

theorem barrier (v a b x y : Pt) (ne : turn a v b ≠ 0)
    (avoidA : ∀ z, seg x y z → seg v a z → z = a ∧ (z = x ∨ z = y))
    (avoidB : ∀ z, seg x y z → seg v b z → z = b ∧ (z = x ∨ z = y))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t ≤ 1)
    (hit : seg x y (mix v a b s t))
    (notAB : ¬ ((x=a ∧ y=b) ∨ (x=b ∧ y=a))) :
    ∃ u w : ℝ, 0 < u ∧ 0 < w ∧ u+w ≤ s+t ∧
      (x = mix v a b u w ∨ y = mix v a b u w) := by
  have hd : turn v a b ≠ 0 := by
    rw [show turn v a b = -turn a v b by unfold turn; ring]
    exact neg_ne_zero.mpr ne
  obtain ⟨i,j,hx⟩ := barrier_coords v a b x hd
  obtain ⟨k,l,hy⟩ := barrier_coords v a b y hd
  obtain ⟨p, hp, hp', ep⟩ := hit
  have hit' : seg x y (mix v a b s t) := ⟨p,hp,hp',ep⟩
  have e : mix v a b s t = mix v a b ((1-p)*i+p*k) ((1-p)*j+p*l) := by
    rw [ep, hx, hy]
    apply Prod.ext <;> simp only [mix] <;> ring
  obtain ⟨es, et⟩ := barrier_unique hd e
  by_cases p0 : p = 0
  · subst p
    exact ⟨s,t,hs,ht,le_rfl,Or.inl (by simpa using ep.symm)⟩
  by_cases p1 : p = 1
  · subst p
    exact ⟨s,t,hs,ht,le_rfl,Or.inr (by simpa using ep.symm)⟩
  have pp : 0 < p := lt_of_le_of_ne hp (Ne.symm p0)
  have qq : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne hp' p1)
  have decomp : (1-p)*(i+j-(s+t)) + p*(k+l-(s+t)) = 0 := by linarith
  have left := barrier_end v a b x y hd avoidA avoidB s t i j k l p hs ht hst hit'
    hx hy hp' es et
  have right := barrier_end v a b y x hd
    (fun z hz h => (avoidA z (barrier_reverse hz) h).imp_right Or.symm)
    (fun z hz h => (avoidB z (barrier_reverse hz) h).imp_right Or.symm)
    s t k l i j (1-p) hs ht hst (barrier_reverse hit') hy hx (by linarith)
    (by linarith) (by linarith)
  by_cases lc : i+j ≤ s+t
  · rcases left lc with ⟨hi,hj⟩ | ⟨hl, xl⟩
    · exact ⟨i,j,hi,hj,lc,Or.inl hx⟩
    have rc : k+l ≤ s+t := by
      by_contra! h
      linarith [mul_pos pp (sub_pos.mpr h), mul_nonneg qq.le (show 0 ≤ i+j-(s+t) by linarith)]
    rcases right rc with ⟨hk,hl⟩ | ⟨_, yr⟩
    · exact ⟨k,l,hk,hl,rc,Or.inr hy⟩
    have same : x = y := by
      rcases xl with ex | ex <;> rcases yr with ey | ey <;> grind
    exact ⟨s,t,hs,ht,le_rfl,Or.inl (by
      rw [ep, ← same]
      apply Prod.ext <;> dsimp <;> ring)⟩
  · have rc : k+l < s+t := by
      by_contra! h
      linarith [mul_pos qq (sub_pos.mpr (lt_of_not_ge lc)), mul_nonneg pp.le (sub_nonneg.mpr h)]
    rcases right rc.le with ⟨hk,hl⟩ | ⟨h,_⟩
    · exact ⟨k,l,hk,hl,rc.le,Or.inr hy⟩
    · linarith

private lemma near_strict {x y z : Pt} (hz : seg x y z) (hx : z ≠ x) (hy : z ≠ y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = ((1-r)*x.1+r*y.1, (1-r)*x.2+r*y.2) := by
  obtain ⟨r, h₀, h₁, e⟩ := hz
  refine ⟨r, lt_of_le_of_ne h₀ ?_, lt_of_le_of_ne h₁ ?_, e⟩
  · rintro h
    subst r
    exact hx (by simpa using e)
  · rintro h
    subst r
    exact hy (by simpa using e)

private lemma near_off_sides {v a b z : Pt} (hd : turn v a b ≠ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hz : z = mix v a b s t) :
    ¬ seg v a z ∧ ¬ seg v b z := by
  constructor
  · rintro ⟨q, _, _, e⟩
    have h : z = mix v a b q 0 := by
      rw [e]
      apply Prod.ext <;> simp only [mix] <;> ring
    exact ht.ne' (barrier_unique hd (hz.symm.trans h)).2
  · rintro ⟨q, _, _, e⟩
    have h : z = mix v a b 0 q := by
      rw [e]
      apply Prod.ext <;> simp only [mix] <;> ring
    exact hs.ne' (barrier_unique hd (hz.symm.trans h)).1

theorem first_hit {V : Type} (p : V → Pt) (a v b : V) (m : List V)
    (ne : turn (p a) (p v) (p b) ≠ 0)
    (hit : ∃ w ∈ m, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t ≤ 1 ∧ p w = mix (p v) (p a) (p b) s t) :
    ∃ w ∈ m, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ p w = mix (p v) (p a) (p b) s t ∧
      ∀ z : Pt, seg (p v) (p w) z → z ≠ p v → z ≠ p w →
        (¬ seg (p v) (p a) z) ∧ (¬ seg (p v) (p b) z) ∧
        ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y ≤ 1 ∧ z = mix (p v) (p a) (p b) x y ∧
          ¬ ∃ q ∈ m, ∃ u r : ℝ, 0 < u ∧ 0 < r ∧ u+r ≤ x+y ∧
            p q = mix (p v) (p a) (p b) u r := by
  classical
  have hd : turn (p v) (p a) (p b) ≠ 0 := by
    rw [show turn (p v) (p a) (p b) = -turn (p a) (p v) (p b) by unfold turn; ring]
    exact neg_ne_zero.mpr ne
  choose S T coord using fun w : V => barrier_coords (p v) (p a) (p b) (p w) hd
  let W := m.toFinset.filter fun w => 0 < S w ∧ 0 < T w ∧ S w + T w ≤ 1
  have valid (q : V) (hq : q ∈ m) (u r : ℝ) (hu : 0 < u) (hr : 0 < r)
      (hur : u+r ≤ 1) (e : p q = mix (p v) (p a) (p b) u r) :
      q ∈ W ∧ S q + T q = u+r := by
    obtain ⟨eu, er⟩ := barrier_unique hd ((coord q).symm.trans e)
    refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, ?_⟩, by rw [eu, er]⟩
    rw [eu, er]
    exact ⟨hu, hr, hur⟩
  obtain ⟨q, hq, u, r, hu, hr, hur, e⟩ := hit
  have existsW : W.Nonempty := ⟨q, (valid q hq u r hu hr hur e).1⟩
  obtain ⟨w, hw, least⟩ := W.exists_min_image (fun k => S k + T k) existsW
  obtain ⟨wm, hs, ht, bound⟩ := Finset.mem_filter.mp hw
  refine ⟨w, List.mem_toFinset.mp wm, S w, T w, hs, ht, coord w, ?_⟩
  intro z hz nv nw
  obtain ⟨c, hc, hc', zc⟩ := near_strict hz nv nw
  have eq : z = mix (p v) (p a) (p b) (c*S w) (c*T w) := by
    rw [zc, coord w]
    apply Prod.ext <;> simp only [mix] <;> ring
  have lt : c*S w + c*T w < S w + T w := by
    rw [← mul_add]
    exact mul_lt_of_lt_one_left (add_pos hs ht) hc'
  have cs := mul_pos hc hs
  have ct := mul_pos hc ht
  obtain ⟨offA, offB⟩ := near_off_sides hd cs ct eq
  refine ⟨offA, offB, _, _, cs, ct, lt.le.trans bound, eq, ?_⟩
  rintro ⟨k, hk, i, j, hi, hj, hij, ek⟩
  obtain ⟨mem, score⟩ := valid k hk i j hi hj (hij.trans (lt.le.trans bound)) ek
  exact lt.not_ge ((least k mem).trans (score.le.trans hij))

theorem chord_hit (v a b z : Pt) (ne : turn a v b ≠ 0) (h : seg a b z)
    (ha : z ≠ a) (hb : z ≠ b) :
    ¬ seg v a z ∧ ¬ seg v b z ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t ≤ 1 ∧ z = mix v a b s t := by
  have hd : turn v a b ≠ 0 := by
    rw [show turn v a b = -turn a v b by unfold turn; ring]
    exact neg_ne_zero.mpr ne
  obtain ⟨r, hr, hr', e⟩ := near_strict h ha hb
  have eq : z = mix v a b (1-r) r := by
    rw [e]
    apply Prod.ext <;> simp only [mix] <;> ring
  have hs := sub_pos.mpr hr'
  obtain ⟨offA, offB⟩ := near_off_sides hd hs hr eq
  exact ⟨offA, offB, 1-r, r, hs, hr, by linarith, eq⟩

/- In coordinates (r,u) a rising edge crosses the ray u = 0, r ≤ 0 if its
intersection has nonpositive numerator. A vertex on the ray is classified
on the lower side, so the upward and downward crossings use the same rule. -/
private noncomputable def rayDet (u r : Pt → ℝ) (x y : Pt) : ℝ :=
  r x * u y - r y * u x

private def rayPass (u r : Pt → ℝ) (x y : Pt) : Prop :=
  u x ≤ 0 ∧ 0 < u y ∧ rayDet u r x y ≤ 0

open scoped Classical in
private noncomputable def raySign (u r : Pt → ℝ) (x y : Pt) : ℤ :=
  (if rayPass u r x y then 1 else 0) - (if rayPass u r y x then 1 else 0)

private lemma rayPass_bound {u r : Pt → ℝ} {x y z : Pt}
    (area : 0 < rayDet u r x y + rayDet u r y z + rayDet u r z x)
    (cross : rayPass u r x y) :
    raySign u r x y + raySign u r y z + raySign u r z x ≤ 0 := by
  obtain ⟨hx, hy, hd⟩ := cross
  have den : 0 < u y - u x := sub_pos.mpr (hx.trans_lt hy)
  have nyz : ¬rayPass u r y z := fun h => hy.not_ge h.1
  have nzx : ¬rayPass u r z x := fun h => h.2.1.not_ge hx
  have nxy : ¬rayPass u r y x := fun h => hy.not_ge h.1
  have xy : rayPass u r x y := ⟨hx, hy, hd⟩
  rcases le_or_gt (u z) 0 with hz | hz
  · have zy : rayPass u r z y := by
      refine ⟨hz, hy, nonpos_of_mul_nonpos_right ?_ den⟩
      calc
        _ = (u y - u z) * rayDet u r x y -
            u y * (rayDet u r x y + rayDet u r y z + rayDet u r z x) := by
          unfold rayDet
          ring
        _ ≤ 0 := sub_nonpos.mpr
          ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hz.trans hy.le)) hd).trans
            (mul_nonneg hy.le area.le))
    simp only [raySign, if_pos xy, if_neg nxy, if_neg nyz, if_pos zy, if_neg nzx]
    split <;> norm_num
  · have xz : rayPass u r x z := by
      refine ⟨hx, hz, nonpos_of_mul_nonpos_right ?_ den⟩
      calc
        _ = (u z - u x) * rayDet u r x y +
            u x * (rayDet u r x y + rayDet u r y z + rayDet u r z x) := by
          unfold rayDet
          ring
        _ ≤ 0 := add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.trans hz.le)) hd)
          (mul_nonpos_of_nonpos_of_nonneg hx area.le)
    simp only [raySign, if_pos xy, if_neg nxy, if_neg nyz, if_pos xz, if_neg nzx]
    split <;> norm_num

private lemma raySign_cycle (u r : Pt → ℝ) (x y z : Pt)
    (area : 0 < rayDet u r x y + rayDet u r y z + rayDet u r z x) :
    raySign u r x y + raySign u r y z + raySign u r z x ≤ 0 := by
  by_cases xy : rayPass u r x y
  · exact rayPass_bound area xy
  by_cases yz : rayPass u r y z
  · have h := rayPass_bound (z := x) (by linarith only [area]) yz
    omega
  by_cases zx : rayPass u r z x
  · have h := rayPass_bound (z := y) (by linarith only [area]) zx
    omega
  simp only [raySign, if_neg xy, if_neg yz, if_neg zx]
  split_ifs <;> norm_num

private lemma rayPass_param {u r : Pt → ℝ} {x y : Pt} (cross : rayPass u r x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1-s) * u x + s * u y = 0 ∧ (1-s) * r x + s * r y ≤ 0 := by
  obtain ⟨hx, hy, hd⟩ := cross
  have den : 0 < u y - u x := sub_pos.mpr (hx.trans_lt hy)
  let s := -u x / (u y - u x)
  have eq : s * (u y - u x) = -u x := div_mul_cancel₀ _ den.ne'
  refine ⟨s, div_nonneg (neg_nonneg.mpr hx) den.le, (div_le_one den).mpr (by linarith),
    by linarith only [eq], nonpos_of_mul_nonpos_right ?_ den⟩
  calc
    _ = rayDet u r x y := by
      unfold rayDet
      linear_combination (r y - r x) * eq
    _ ≤ 0 := hd

private lemma raySign_param {u r : Pt → ℝ} {x y : Pt} (hit : raySign u r x y ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1-s) * u x + s * u y = 0 ∧ (1-s) * r x + s * r y ≤ 0 := by
  by_cases xy : rayPass u r x y
  · exact rayPass_param xy
  have yx : rayPass u r y x := by
    by_contra hy
    exact hit (by simp [raySign, xy, hy])
  obtain ⟨s, lo, hi, h, g⟩ := rayPass_param yx
  exact ⟨1-s, sub_nonneg.mpr hi, by linarith, by linarith only [h], by linarith only [g]⟩

theorem ray_weight (a v b : Pt) (ha : v.1 < a.1) (hb : v.1 < b.1)
    (ne : turn a v b ≠ 0) :
    ∃ w : Pt → Pt → ℤ, (∀ x y, w x y = - w y x) ∧ w a b = 1 ∧
      (∀ x y z, turn a v b * turn x y z < 0 → w x y + w y z + w z x ≤ 0) ∧
      ∀ x y, v.1 < x.1 → v.1 < y.1 → w x y ≠ 0 →
        ∃ t : ℝ, 0 < t ∧ 2*t ≤ 1 ∧ seg x y (mix v a b t t) := by
  -- The median direction (X,Y) has X > 0. Use the first coordinate to
  -- measure progress on this line, and signed area to distinguish its sides.
  let X := a.1 - v.1 + (b.1 - v.1)
  let Y := a.2 - v.2 + (b.2 - v.2)
  let D := -turn a v b
  let u (x : Pt) := D * (X * (x.2-v.2) - Y * (x.1-v.1))
  let r (x : Pt) := 2 * (x.1-v.1) - X
  have hX : 0 < X := add_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hD : D ≠ 0 := neg_ne_zero.mpr ne
  refine ⟨raySign u r, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold raySign
    exact (neg_sub _ _).symm
  · have ua : u a = -(D^2) := by
      have e : X * (a.2-v.2) - Y * (a.1-v.1) = -D := by unfold X Y D turn; ring
      unfold u
      rw [e]
      ring
    have ub : u b = D^2 := by
      have e : X * (b.2-v.2) - Y * (b.1-v.1) = D := by unfold X Y D turn; ring
      unfold u
      rw [e, sq]
    have h : 0 < u b := ub.symm ▸ sq_pos_of_ne_zero hD
    have pass : rayPass u r a b := by
      refine ⟨ua.le.trans (neg_nonpos.mpr (sq_nonneg _)), h, le_of_eq ?_⟩
      rw [rayDet, ua, ub]
      unfold r X
      ring
    have rev : ¬ rayPass u r b a := fun g => h.not_ge g.1
    simp [raySign, pass, rev]
  · intro x y z neg
    apply raySign_cycle
    have orient : 0 < D * turn x y z := by
      rw [show D = -turn a v b from rfl, neg_mul]
      exact neg_pos.mpr neg
    calc
      0 < 2 * X * (D * turn x y z) := mul_pos (by positivity) orient
      _ = _ := by unfold rayDet r u turn; ring
  · intro x y hx hy hit
    obtain ⟨s, lo, hi, hu, hr⟩ := raySign_param hit
    let px := (1-s)*x.1+s*y.1
    let py := (1-s)*x.2+s*y.2
    have hp : v.1 < px := by
      rcases le_total x.1 y.1 with le | le
      · exact hx.trans_le (by unfold px; nlinarith only [mul_nonneg lo (sub_nonneg.mpr le)])
      · exact hy.trans_le (by unfold px; nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr le)])
    have upper : 2 * (px-v.1) ≤ X := by
      unfold r at hr
      unfold px
      linarith only [hr]
    have axis : X * (py-v.2) - Y * (px-v.1) = 0 := by
      apply (mul_eq_zero.mp (show D * (X * (py-v.2) - Y * (px-v.1)) = 0 from ?_)).resolve_left hD
      unfold px py
      unfold u at hu
      linarith only [hu]
    let t := (px-v.1)/X
    have ht : t * X = px-v.1 := div_mul_cancel₀ _ hX.ne'
    have ht' : t * Y = py-v.2 := by
      apply mul_left_cancel₀ hX.ne'
      linear_combination Y * ht - axis
    refine ⟨t, div_pos (sub_pos.mpr hp) hX, ?_, s, lo, hi, ?_⟩
    · exact (mul_le_mul_iff_left₀ hX).mp (by rw [mul_assoc, ht, one_mul]; exact upper)
    · apply Prod.ext
      · change v.1 + t*(a.1-v.1) + t*(b.1-v.1) = px
        unfold X at ht
        linarith only [ht]
      · change v.2 + t*(a.2-v.2) + t*(b.2-v.2) = py
        unfold Y at ht'
        linarith only [ht']

theorem add_clear {V : Type} (p : V → Pt) (E F : List (V × V)) (a b : V)
    (cl : clean p E) (sub : F ⊆ E) (startA : ∃ z, (a, z) ∈ E)
    (startB : ∃ z, (b, z) ∈ E)
    (free : ∀ e ∈ E, ∀ z, seg (p a) (p b) z → seg (p e.1) (p e.2) z →
      z = p a ∨ z = p b) : clean p ((a, b) :: F) := by
  have endpoint {e : V × V} (he : e ∈ E) {x : V} (start : ∃ y, (x, y) ∈ E)
      (hx : seg (p e.1) (p e.2) (p x)) : p x = p e.1 ∨ p x = p e.2 := by
    obtain ⟨y, hy⟩ := start
    by_cases h : e = (x, y)
    · subst e
      exact Or.inl rfl
    exact cl e he (x, y) hy h (p x) hx (seg_from ..)
  intro e he f hf hne z hz hz'
  rcases List.mem_cons.mp he with rfl | he
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact (hne rfl).elim
    exact free f (sub hf) z hz hz'
  rcases List.mem_cons.mp hf with rfl | hf
  · rcases free e (sub he) z hz' hz with rfl | rfl
    · exact endpoint (sub he) startA hz
    · exact endpoint (sub he) startB hz
  exact cl e (sub he) f (sub hf) hne z hz hz'

theorem split_tri {V : Type} (p : V → Pt) (a v b w : V) (l r : List V) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (eq : p w = mix (p v) (p a) (p b) s t)
    (left : Tri p (border w v b l) (turn (p w) (p v) (p b)))
    (right : Tri p (border a v w r) (turn (p a) (p v) (p w))) :
    Tri p (border a v b (l ++ w :: r)) (turn (p a) (p v) (p b)) := by
  obtain ⟨L, lenL, posL, costL⟩ := left
  obtain ⟨R, lenR, posR, costR⟩ := right
  refine ⟨L ++ R, ?_, ?_, ?_⟩
  · simp only [border, List.length_cons, List.length_append, trail_length] at lenL lenR ⊢
    omega
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · have scale : turn (p w) (p v) (p b) = s * turn (p a) (p v) (p b) := by
        rw [eq]
        simp only [turn, mix]
        ring
      have hpos := posL q h
      rw [scale, mul_assoc] at hpos
      exact pos_of_mul_pos_right hpos hs.le
    · have scale : turn (p a) (p v) (p w) = t * turn (p a) (p v) (p b) := by
        rw [eq]
        simp only [turn, mix]
        ring
      have hpos := posR q h
      rw [scale, mul_assoc] at hpos
      exact pos_of_mul_pos_right hpos ht.le
  · intro f hf
    rw [List.map_append, List.sum_append, ← costL f hf, ← costR f hf]
    simp only [cost, border, trail_cut, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append]
    linarith only [hf v w]

theorem clip_tri {V : Type} (p : V → Pt) (a v b : V) (m : List V)
    (ha : (p v).1 < (p a).1) (hb : (p v).1 < (p b).1)
    (ne : turn (p a) (p v) (p b) ≠ 0)
    (far : ∀ e ∈ trail b m a, (p v).1 < (p e.1).1 ∧ (p v).1 < (p e.2).1 ∧
      ∀ t : ℝ, 0 < t → 2*t ≤ 1 → ¬ seg (p e.1) (p e.2) (mix (p v) (p a) (p b) t t))
    (prev : ∃ σ, Tri p ((a,b)::trail b m a) σ) :
    Tri p (border a v b m) (turn (p a) (p v) (p b)) := by
  obtain ⟨σ, T, size, oriented, value⟩ := prev
  obtain ⟨w, skew, chord, reverse, hit⟩ := ray_weight (p a) (p v) (p b) ha hb ne
  let W (i j : V) := w (p i) (p j)
  have head (f : V → V → ℤ) (i j : V) (E : List (V × V)) :
      cost f ((i,j)::E) = f i j + cost f E := by simp [cost]
  have outside : cost W (trail b m a) = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    obtain ⟨left, right, miss⟩ := far e he
    by_contra h
    obtain ⟨t, lo, hi, hs⟩ := hit (p e.1) (p e.2) left right h
    exact miss t lo hi hs
  -- The old boundary has weight one, so some old face has positive weight.
  have positive : (T.map (fun _ => (0 : ℤ))).sum < (T.map (faceCost W)).sum := by
    rw [← value W (fun i j => skew (p i) (p j)), head, outside]
    simp [W, chord]
  obtain ⟨t, ht, hpos⟩ := List.exists_lt_of_sum_lt (fun _ => (0 : ℤ)) (faceCost W) positive
  let τ := turn (p a) (p v) (p b)
  let area (s : V × V × V) := turn (p s.1) (p s.2.1) (p s.2.2)
  have old : 0 < σ * area t := oriented t ht
  have aligned : 0 < τ * area t := by
    apply lt_of_le_of_ne _ (mul_ne_zero ne (right_ne_zero_of_mul old.ne')).symm
    exact le_of_not_gt fun neg =>
      hpos.not_ge (reverse (p t.1) (p t.2.1) (p t.2.2) neg)
  refine ⟨(a,v,b)::T, ?_, ?_, ?_⟩
  · simp only [border, List.length_cons] at size ⊢
    omega
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact mul_self_pos.mpr ne
    change 0 < τ * area s
    have hσ : 0 < σ * area s := oriented s hs
    apply pos_of_mul_pos_left _ (sq_nonneg (σ * area t))
    rw [show τ * area s * (σ * area t)^2 = (τ * area t) * (σ * area t) * (σ * area s) by ring]
    exact mul_pos (mul_pos aligned old) hσ
  · intro f hf
    rw [border, head, head, List.map_cons, List.sum_cons, ← value f hf, head]
    change f a v + (f v b + cost f (trail b m a)) =
      (f a v + f v b + f b a) + (f a b + cost f (trail b m a))
    rw [hf b a]
    omega

variable {V : Type} {p : V → Pt}

private theorem tail_inside {a b v : V} {m : List V} (e : V × V)
    (he : e ∈ trail b m a)
    (inj : Function.Injective fun i => (p i).1)
    (nd : (v::a::b::m).Nodup) (nm : m ≠ [])
    (low : ∀ z ∈ a::b::m, (p v).1 < (p z).1)
    (cl : clean p (border a v b m)) (ne : turn (p a) (p v) (p b) ≠ 0)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t ≤ 1)
    (hit : seg (p e.1) (p e.2) (mix (p v) (p a) (p b) s t)) :
    ∃ q ∈ m, ∃ u w : ℝ, 0 < u ∧ 0 < w ∧ u+w ≤ s+t ∧ p q = mix (p v) (p a) (p b) u w := by
  obtain ⟨hx,hy⟩ := tail_pair he
  have fx := low e.1 (List.mem_cons_of_mem _ hx)
  have fy := low e.2 (by simp only [List.mem_cons] at hy ⊢; tauto)
  have na : e.1 ≠ a := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ hx)
  have en : e ∈ border a v b m := by simp [border,he]
  have av : (a,v) ∈ border a v b m := by simp [border]
  have vb : (v,b) ∈ border a v b m := by simp [border]
  have ea : e ≠ (a,v) := by rintro rfl; exact lt_irrefl _ fy
  have eb : e ≠ (v,b) := by rintro rfl; exact lt_irrefl _ fx
  have nv {z} (u : z = p e.1 ∨ z = p e.2) : z ≠ p v := by
    rintro rfl
    exact u.elim (fun h => fx.ne (congrArg Prod.fst h)) (fun h => fy.ne (congrArg Prod.fst h))
  have sideA (z) (h : seg (p e.1) (p e.2) z) (g : seg (p v) (p a) z) :
      z = p a ∧ (z = p e.1 ∨ z = p e.2) := by
    have d := cl _ en _ av ea _ h (seg_swap g)
    exact ⟨(cl _ av _ en ea.symm _ (seg_swap g) h).resolve_right (nv d),d⟩
  have sideB (z) (h : seg (p e.1) (p e.2) z) (g : seg (p v) (p b) z) :
      z = p b ∧ (z = p e.1 ∨ z = p e.2) := by
    have d := cl _ en _ vb eb _ h g
    exact ⟨(cl _ vb _ en eb.symm _ g h).resolve_left (nv d),d⟩
  have ip : Function.Injective p := fun _ _ h => inj (congrArg Prod.fst h)
  have notAB : ¬ ((p e.1 = p a ∧ p e.2 = p b) ∨ (p e.1 = p b ∧ p e.2 = p a)) := by
    rintro (u|u)
    · exact na (ip u.1)
    have et : e = (b,a) := Prod.ext (ip u.1) (ip u.2)
    subst e
    cases m with
    | nil => contradiction
    | cons c l =>
      have cn : a ∉ b::c::l := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      have bn : b ∉ c::l := (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp nd).2).2).1
      simp only [trail,List.mem_cons] at he
      rcases he with h | h
      · have ca : a = c := congrArg Prod.snd h
        exact cn (by simp [ca])
      · exact bn (tail_pair h).1
  obtain ⟨u,w,hu,hw,huw,h⟩ :=
    barrier _ _ _ _ _ ne sideA sideB s t hs ht hst hit notAB
  have nonA : p a ≠ mix (p v) (p a) (p b) u w := by
    intro z
    have r := congrArg (turn (p v) (p a)) z
    apply (mul_ne_zero hw.ne' ne)
    unfold turn mix at *
    dsimp at r
    linarith only [r]
  have nonB : p b ≠ mix (p v) (p a) (p b) u w := by
    intro z
    have r := congrArg (turn (p v) (p b)) z
    apply (mul_ne_zero hu.ne' ne)
    unfold turn mix at *
    dsimp at r
    linarith only [r]
  rcases h with h|h
  · exact ⟨e.1,(List.mem_cons.mp hx).resolve_left (fun d => nonB (d ▸ h)),u,w,hu,hw,huw,h⟩
  · exact ⟨e.2,(List.mem_cons.mp hy).resolve_left (fun d => nonA (d ▸ h)),u,w,hu,hw,huw,h⟩

/-- Use the least first coordinate as the tip. A nonempty corner is split
    at the first vertex reached by a line parallel to the opposite chord.
    An empty corner can be removed, rotating the shorter polygon before
    applying induction. In each case retain the sign at the old tip. -/
private theorem triangulate {V : Type} (p : V → Pt)
    (inj : Function.Injective fun i => (p i).1)
    (n : ℕ) (a v b : V) (m : List V) (len : m.length = n)
    (nd : (v::a::b::m).Nodup)
    (low : ∀ z ∈ a::b::m, (p v).1 < (p z).1)
    (cl : clean p (border a v b m)) :
    Tri p (border a v b m) (turn (p a) (p v) (p b)) := by
  classical
  induction n using Nat.strong_induction_on generalizing a v b m with
  | h n ih =>
    have ne := corner_turn inj nd low cl
    have ha := low a (by simp)
    have hb := low b (by simp)
    by_cases nm : m = []
    · subst m
      exact ⟨[(a,v,b)], rfl, by simpa using ne,
        fun w _ => by simp [cost,faceCost,border,trail,add_assoc]⟩
    have blocked := fun e he => tail_inside e he inj nd nm low cl ne
    have start (z : V) (hz : z ∈ b::m) : ∃ u, (z,u) ∈ border a v b m := by
      obtain ⟨u,h⟩ := trail_start _ a hz
      exact ⟨u,by simp [border,h]⟩
    by_cases hit : ∃ w ∈ m, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t ≤ 1 ∧
        p w = mix (p v) (p a) (p b) s t
    · obtain ⟨w,wm,s,t,hs,ht,eq,early⟩ := first_hit p a v b m ne hit
      have free (e) (he : e ∈ border a v b m) (z : Pt)
          (hz : seg (p v) (p w) z) (h : seg (p e.1) (p e.2) z) :
          z = p v ∨ z = p w := by
        by_contra! bad
        obtain ⟨ra,rb,x,y,hx,hy,hxy,rfl,empty⟩ := early z hz bad.1 bad.2
        simp only [border,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · exact ra (seg_swap h)
        · exact rb h
        · exact empty (blocked e he x y hx hy hxy h)
      have sv : ∃ z, (v,z) ∈ border a v b m := ⟨b,by simp [border]⟩
      have sw := start w (List.mem_cons_of_mem _ wm)
      obtain ⟨l,r,rfl⟩ := List.append_of_mem wm
      have clL : clean p (border w v b l) := by
        apply add_clear p _ _ _ _ cl _ sw sv
        · intro e he z hz h
          exact (free e he z (seg_swap hz) h).symm
        · intro e he
          simp only [border,trail_cut,List.mem_cons,List.mem_append] at he ⊢
          tauto
      have clR : clean p (border a v w r) := by
        have h : clean p ((v,w)::(a,v)::trail w r a) := by
          apply add_clear p _ _ _ _ cl _ sv sw free
          intro e he
          simp only [border,trail_cut,List.mem_cons,List.mem_append] at he ⊢
          tauto
        exact change_order (List.Perm.swap _ _ _) h
      have nod : (v::w::a::b::(l++r)).Nodup := by
        have h := List.perm_middle (a := w) (l₁ := a::b::l) (l₂ := r)
        exact (h.cons v).nodup_iff.mp nd
      have left : (v::w::b::l).Nodup := by
        have h := (List.sublist_cons_of_sublist a
          (List.Sublist.cons_cons b (List.sublist_append_left l r)))
        exact nod.sublist (h.cons_cons w |>.cons_cons v)
      have right : (v::a::w::r).Nodup := by
        have h := (List.Perm.swap a w (b::(l++r))).cons v
        have h' : (v::a::w::b::(l++r)).Nodup := h.nodup_iff.mp nod
        exact h'.sublist ((((List.sublist_append_right l r).cons b).cons_cons w).cons_cons a |>.cons_cons v)
      have minL (z) (hz : z ∈ w::b::l) : (p v).1 < (p z).1 := by
        apply low
        simp only [List.mem_cons,List.mem_append] at hz ⊢
        tauto
      have minR (z) (hz : z ∈ a::w::r) : (p v).1 < (p z).1 := by
        apply low
        simp only [List.mem_cons,List.mem_append] at hz ⊢
        tauto
      simp only [List.length_append,List.length_cons] at len
      exact split_tri p a v b w l r s t hs ht eq
        (ih l.length (by omega) w v b l rfl left minL clL)
        (ih r.length (by omega) a v w r rfl right minR clR)
    · have clear (e) (he : e ∈ border a v b m) (z : Pt)
          (hz : seg (p a) (p b) z) (h : seg (p e.1) (p e.2) z) :
          z = p a ∨ z = p b := by
        by_contra! bad
        obtain ⟨ra,rb,s,t,hs,ht,hst,rfl⟩ := chord_hit _ _ _ _ ne hz bad.1 bad.2
        simp only [border,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · exact ra (seg_swap h)
        · exact rb h
        · obtain ⟨w,hw,u,q,hu,hq,total,eq⟩ := blocked e he s t hs ht hst h
          exact hit ⟨w,hw,u,q,hu,hq,total.trans hst,eq⟩
      have reduced : clean p ((a,b)::trail b m a) :=
        add_clear p _ _ a b cl (by intro e he; simp [border,he])
          ⟨v,by simp [border]⟩ (start b (by simp)) clear
      apply clip_tri p a v b m ha hb ne
      · intro e he
        obtain ⟨h1,h2⟩ := tail_pair he
        refine ⟨low _ (List.mem_cons_of_mem _ h1),low _ ?_,?_⟩
        · simp only [List.mem_cons] at h2 ⊢
          tauto
        · intro t ht ht' hz
          have le : t+t ≤ 1 := by linarith
          obtain ⟨w,hw,u,q,hu,hq,total,eq⟩ := blocked e he t t ht ht le hz
          exact hit ⟨w,hw,u,q,hu,hq,total.trans le,eq⟩
      · have size : 3 ≤ (a::b::m).length := by
          have := List.length_pos_of_ne_nil nm
          simp only [List.length_cons]; omega
        obtain ⟨i,j,k,l,perm,sz,nod,small⟩ :=
          normalize_rim inj _ size (List.nodup_cons.mp nd).2
        have smaller : l.length < n := by simp only [List.length_cons] at sz; omega
        have h := ih l.length smaller i j k l rfl nod small (change_order perm reduced)
        exact ⟨_, change_tri_order perm.symm h⟩

private theorem solve_all {V : Type} (p : V → Pt)
    (inj : Function.Injective fun i => (p i).1) : SimpleClaim p := by
  intro x l len nd cl
  obtain ⟨a,v,b,m,perm,_,nod,low⟩ := normalize_rim inj (x::l) (by simp; omega) nd
  have h := triangulate p inj m.length a v b m rfl nod low (change_order perm cl)
  exact ⟨_,change_tri_order perm.symm h⟩

open OMA.S_oeis_a288247

private lemma fin_trail {n : ℕ} {a : Fin n} {l : List (Fin n)}
    (h : List.finRange n = a :: l) :
    trail a l a = (List.finRange n).map (fun i => (i, nextVertex i)) := by
  have zipper (x y : Fin n) (t : List (Fin n)) :
      trail x t y = (x :: t).zip (t ++ [y]) := by
    induction t generalizing x with
    | nil => rfl
    | cons b t ih => simp [trail, ih]
  have rot : (a :: l).rotate 1 = l ++ [a] := by simp
  rw [zipper, ← rot, ← h]
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_zip, List.getElem_map, List.getElem_rotate]
  refine Prod.ext rfl (Fin.ext ?_)
  simp [nextVertex]

private lemma seg_mem {a b z : Pt} (hz : seg a b z) : z ∈ segment ℝ a b := by
  obtain ⟨s, hs, hs', rfl⟩ := hz
  exact ⟨1 - s, s, sub_nonneg.mpr hs', hs, sub_add_cancel _ _, rfl⟩

private lemma adjacent_meet {a b c d z : Pt}
    (hd : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0)
    (hs : seg a b z) (ht : seg c d z) (adj : b = c ∨ d = a) : z = a ∨ z = b := by
  obtain ⟨s, _, _, hs⟩ := hs
  obtain ⟨t, _, _, ht⟩ := ht
  obtain ⟨hx, hy⟩ := Prod.mk.inj (hs.symm.trans ht)
  rcases adj with rfl | rfl
  · have he : (s - 1) * ((b.1 - a.1) * (d.2 - b.2) - (b.2 - a.2) * (d.1 - b.1)) = 0 := by
      linear_combination (d.2 - b.2) * hx - (d.1 - b.1) * hy
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
    exact Or.inr (by simp [hs, h1])
  · have he : s * ((b.1 - d.1) * (d.2 - c.2) - (b.2 - d.2) * (d.1 - c.1)) = 0 := by
      linear_combination (d.2 - c.2) * hx - (d.1 - c.1) * hy
    have h0 := (mul_eq_zero.mp he).resolve_right hd
    exact Or.inl (by simp [hs, h0])

private lemma valid_clean {n : ℕ} (v : Fin n → ℤ × ℤ) (hv : Valid v) :
    clean (fun i => overReals (v i)) ((List.finRange n).map (fun i => (i, nextVertex i))) := by
  intro e he f hf hne z hz hz'
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have hd := hv.1 i j hij
  by_cases ha : nextVertex i = j ∨ nextVertex j = i
  · refine adjacent_meet ?_ hz hz' ?_
    · dsimp [det, overReals] at hd ⊢
      exact_mod_cast hd
    · exact ha.imp (congrArg (fun k => overReals (v k))) (congrArg (fun k => overReals (v k)))
  · push Not at ha
    exact False.elim (Set.disjoint_left.mp (hv.2 i j hij ha.1 ha.2) (seg_mem hz) (seg_mem hz'))

theorem finish (solver : ∀ {V : Type} (p : V → Pt), Function.Injective (fun i => (p i).1) →
    SimpleClaim p) : Poly.H1 := by
  intro n hn x y v hv
  let p (i : Fin n) := overReals (v i)
  have inj : Function.Injective (fun i => (p i).1) := by
    intro i j h
    apply x.injective
    apply Fin.ext
    simpa [p, v, point, overReals] using h
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_pos
    (show 0 < (List.finRange n).length by simp; omega)
  have hlen : 2 ≤ l.length := by
    have h := congrArg List.length hl
    simp at h
    omega
  have nodup : (a :: l).Nodup := hl ▸ List.nodup_finRange n
  have clean' : clean p (trail a l a) := by
    rw [fin_trail hl]
    exact valid_clean v hv
  obtain ⟨σ, T, len, orient, chain⟩ := solver p inj a l hlen nodup clean'
  rw [fin_trail hl] at len chain
  simp only [List.length_map, List.length_finRange] at len
  have indexed (m : ℕ) (hm : T.length = m) :
      ∃ f : Fin m → Fin n × Fin n × Fin n, List.ofFn f = T := by
    subst m
    exact ⟨T.get, List.ofFn_get T⟩
  obtain ⟨f, hf⟩ := indexed (n - 2) (by omega)
  rw [← hf] at orient chain
  let A (j : Fin (n - 2)) := (f j).1
  let B (j : Fin (n - 2)) := (f j).2.1
  let C (j : Fin (n - 2)) := (f j).2.2
  let area (j : Fin (n - 2)) := det (v (B j) - v (A j)) (v (C j) - v (A j))
  have pos (j : Fin (n - 2)) : 0 < σ * (area j : ℝ) := by
    have h := orient (f j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    simpa [area, det, A, B, C, p, overReals, turn] using h
  refine ⟨A, B, C, ?_, ?_⟩
  · change (∀ j, 0 < area j) ∨ ∀ j, area j < 0
    by_cases hs : 0 < σ
    · left
      intro j
      exact_mod_cast pos_of_mul_pos_right (pos j) hs.le
    · right
      intro j
      by_contra! hj
      exact (pos j).not_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (by exact_mod_cast hj))
  · intro w hw
    have h := chain w hw
    rw [cost, List.map_map, List.map_ofFn, Fin.sum_ofFn] at h
    rw [Fin.sum_univ_def]
    exact h

end EarChain

theorem part1 : Poly.H1 :=
  EarChain.finish EarChain.solve_all

/-!
# Minimum-area permutation polygons of orders 21 through 41

Credit for the integer test goes to @Deldor14. The order 22 example is
from @sashaMSU, Left to Solve board note 2549610. The remaining lists
were generated by a search adding and removing unit lattice triangles.
The four numerals give the two permutations and their inverses, in base
512 with the first entry in the units place.
-/

namespace SmallTable

open OMA.S_oeis_a288247

def Good (n : ℕ) : Prop :=
  ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def row (n x : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨x / 512 ^ i.val % 512 % n,Nat.mod_lt _ (NeZero.pos n)⟩

private theorem from_rows {n : ℕ} [NeZero n] (a b ia ib : ℕ)
    (hx : ∀ i, row n ia (row n a i)=i)
    (hy : ∀ i, row n ib (row n b i)=i)
    (pairs : let v := fun i : Fin n => (((row n a i).val+1:ℤ), ((row n b i).val+1:ℤ))
      (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2) : Good n := by
  let x := Equiv.ofBijective (row n a) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (show Function.LeftInverse (row n ia) (row n a) from hx)))
  let y := Equiv.ofBijective (row n b) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (show Function.LeftInverse (row n ib) (row n b) from hy)))
  exact ⟨x,y,pairs⟩

set_option maxHeartbeats 2400000 in
private theorem good21 : Good 21 := by
  apply from_rows 0x508048060d0103c1007058000c010483814040a0441813 0x7848080d018381007050040c020584418050a0401213 0x3000480413070182001058140e0d0602428040883c100a 0x3000480c020983820050382c020d060240811078201414
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good22 : Good 22 := by
  apply from_rows 0x2803008100a08058241c07030541a120503c0410060442600 0x2603010100a0a088302a0803050121003834020e0583c2400 0x14150082004040303412030781c1c100602c22120a0142600 0x1a0a0a8041e08010100c0e01840120c0382c22120a04c0a00
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good23 : Good 23 := by
  apply from_rows 0x10030301016050083404130a0242a100b044140e078300e12 0x41805048181c070103c06130a0282a110b040080b068200012 0x1c120b060000c08018101c020881414150084c20120a0341e16 0x1c120b0600010060704406150202826020804828050683c2c01
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good24 : Good 24 := by
  apply from_rows 0x58042e08050480e00068241c11078500c15060400a040b00c2602 0x50042807040340c000702c1e13080581217060440a040a80c2402 0xa80c100a008481806058341e070b84c1c14088240a04010002c10 0x40280615060040c0b0683c24070705c12130a0440a04010002c10
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good25 : Good 25 := by
  apply from_rows 0x120a83428040503c100c0480800070083806110285c3013058400c16 0x110a830280505034100b0480c000f0104008130305c3012038380216 0x5030002e15020601002090282c100184c1e11060040e1404838160d 0x5030002e1504010300a0600824160804c1e110181c28090702c020d
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good26 : Good 26 := by
  apply from_rows 0x260c0403c1a160286424180a82828040880c1c020b81c2009058180001 0x280e048481e170606422180b0282a040800c1a02098181607040140001 0x2410038501e0d0c84416050b0242a1801838081703008260c050200001 0x24100a03c1a1903858220b0a8601213028382e0302018040c050200001
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good27 : Good 27 := by
  apply from_rows 0x5428000b0041c0b07808180409064261a0682022050801812070c0282e03 0x5428010b018200e088201e0a09864241a058141a000600c0e040c0242e02 0x301c030085c34190683c12070985416110a0080a0a020181010000482c18 0x301c030085c3419078342615088501207058400412028581404030003008
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good28 : Good 28 := by
  apply from_rows 0x101022060085406160385c140f06040000d0284c34140d8381212040641618 0x80812030005408160405c1a11078480e100585034130d8300c0e028641418 0x38240400090502c0805010320e08018180f008440a0309860161a0a86c2e0d 0x38240400090502c0a04038200c0781022060580432130681406150c0683617
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good29 : Good 29 := by
  apply from_rows 0x140a8342413020680e100103c32080c0142e0a088240003070041606060702c1b 0x130a0242012008680a0f0003832070c0102e0b0882804060b00c1808068702a1b 0x200058220f06804361c0c06416140901c34030283014100a8101c170404c0c09 0x200058220f0681c021b0e06016190a0480605060283404080202a0e030242e13
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good30 : Good 30 := by
  apply from_rows 0x34060e8143003090082c1b0c8702617070342a0f0002002070a0301210058282204 0x36060e0142e030880826190c0681e1405024240d0001c02080e8401616070302a04 0x36120a0742619080541a070885c02040603c1c06018080a0a0407034000c058120b 0xe1b0e84828130c81002100a8342e060880c18020283c1c080507034000c058120b
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good31 : Good 31 := by
  apply from_rows 0x48060e0102802080b8000e10058581214078341805088183a180f06c2a190d04c3804 0x44060d0102402070a000101607078161a098401e050901838180e86418150b8283604 0x1c12010300c08080b8480a10010781614078701c0d0986822180a82818000e86c3216 0x480e09008400c080185008170782c3c0e0684c38050880834150c02818000e86c3216
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good32 : Good 32 := by
  apply from_rows 0x1820160d06040121603814021401064340f0a810360a0881826000b878301f090741c1c 0x1014120c0503c0c120200c00140086434110b020360e0982c2a070c0782e1f080741a1c 0x20180400068442405038601e140480c161a08004381b0e830321e0b8282c0e0f84c2a08 0x201804000684424070283c12140586020030d030021c0506c3a0e040643c170b07c2615
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good33 : Good 33 := by
  apply from_rows 0x30402c1a0c080242c070280428020c83c34150206c14110304c00170f880301e090741c1c 0x202824180a0781824040180028010c84034160406c1c13058540e180f8802e1e088741a1c 0x60381004000704426050406420150500c181b090043a1c0f034341f0c02c2e0f100502c09 0x60381004000704426080284014150606406120d834021d058703c0f048683e180b8802816
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good34 : Good 34 := by
  apply from_rows 0x1001030243c1f0583c141301050181210864401a088581a180a85c0e1d0283806100206c001c 0x1205040283c1f070441a17038601e141086840190584c0c1609054001d0203004100186c021c 0x26110e074100001040240c0503816160c0501e040d0181a150d8643c210487c0e030285c4001 0x26110e07410000104820160c03014140702c34040a86c320607878421f0b8344007018140209
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good35 : Good 35 := by
  apply from_rows 0x6c0c1c028540821060881e0b0c0382c080081c000d09024320a0a04426020e86840170f8782003 0x700c1b02850081a0506418090902c200700820000f0a8343c0e0b84c2c020f8744418108802203 0x683805018080e20110181a17020543c0b0483c14010c858201b0c0301c14090843e1d000202611 0x140602038340c22100703404058241e1e0505c0215080301c190b06c30120a0843e1d000202611
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good36 : Good 36 := by
  apply from_rows 0xf05c441c0d880201f0308c0a1d02054180f0d02c420e0c82002070003424090b0282811098083003 0xf868461e0e8842020030880a1c02044140c0a024300b0901c02080003c2a0d0d8382e130b0083203 0xd084221e0e08c30200f84c1e011101c2c0501824081d0a040141509018100e0606c3217000081a0b 0x108683c1c118803e180388802110280c12130203c2c1d05018101408054240c0706c3217000081a0b
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good37 : Good 37 := by
  apply from_rows 0x220908c0c2102864481801844401b0f03838130e87c0416068541e00040040e1405840120c0b8283404 0x230a0900c20028604417018403c160d82832110d0740413048481a0003804101c07054160f0f8304204 0x1d1109040190905c26150c0043c1c018401c080a08c3406068581e04038080a0b048843e000d844140c 0x221207402200186424080b84c2a1e0e0600c2308038281a0201c1a02028581e09058843e000d844140c
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good38 : Good 38 := by
  apply from_rows 0x1a200187c0e0a02800080203048260811030460f008382e090c0402c250e8903c150d02c38110c86c2821 0x18200107c100a030000a04038502a0911034461201844360e0e04c30250f0903a0f0b804340b0b0642021 0x180a0a85c00241102416050101c060f0883410010c868080e0a0484a160308020181086c3e1d11870261e 0x180a0a85c00241102c120f08814040d0380c321a070502401040402c250208030210d87c3a1c0988c0c1e
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good39 : Good 39 := by
  apply from_rows 0x780619010582617100902423028680c250e0983622108383e0d0a83c00080081c200b0c0243a0c050502204 0x7406180104c22140f08c20220286c0c240e0942e200f8283409090340007008202c0e1082c4c0f060642a04 0x58301e0e050261f088980a170a8684807100881e021087402090704820040400c0c0c0506436001288c160d 0x142c180f0700e140987c4c170d04404240a82402201103c421d020201c0303048200a0606436001288c160d
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good40 : Good 40 := by
  apply from_rows 0xe81840050e0102a0c07898161b070581001038001a12048283e1811894481a138644211110782810098082e03 0xf0183e050d810220a060741214058400e01040001e1506838421c1209c4a1a130644413118802e120b0083003 0x58781c0d0781c1225088184e230e03014100086842050185010040f86c2a200e84826190b8984822000083016 0x702c1a0f0382422061289c3c101183014010280c281c04010421a0a848261f0d8803a170c8984822000083016
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
private theorem good41 : Good 41 := by
  apply from_rows 0x220001002140100c46101201c38060c874261a060804e211406c2c1f0a898160e0b83c3c0d090280a08048604a11 0x22008180416018104611120383c0f0e07c301d0a0844e2014064261b09098120b0a830340a0682000050385c4a10 0x130a838021f108a0281608024341d090603602058441e240c81c00200503010170681806040f0700a261108c4a27 0x130a838021f108a02c140d074301b0802424190109016170883c40000e0780e0a060201a06018980822118944e05
  all_goals decide +kernel

theorem segment (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 41) : Good n := by
  interval_cases n
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41

end SmallTable

theorem part21 : Poly2.H1 := by
  intro n hn hi
  exact SmallTable.segment n hn hi

namespace RookTable

open OMA.S_oeis_a288247

def Good (n : ℕ) : Prop :=
  ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def row (n x : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨Nat.mod (Nat.mod (Nat.div x (Nat.pow 1024 i.val)) 1024) n,Nat.mod_lt _ (NeZero.pos n)⟩

private theorem from_rows {n : ℕ} [NeZero n] (a b ia ib : ℕ)
    (hx : ∀ i, row n ia (row n a i)=i)
    (hy : ∀ i, row n ib (row n b i)=i)
    (pairs : let v := fun i : Fin n => (((row n a i).val+1:ℤ), ((row n b i).val+1:ℤ))
      (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2) : Good n := by
  let x := Equiv.ofBijective (row n a) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (show Function.LeftInverse (row n ia) (row n a) from hx)))
  let y := Equiv.ofBijective (row n b) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (show Function.LeftInverse (row n ib) (row n b) from hy)))
  exact ⟨x,y,pairs⟩


def pack : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _+1, f => f 0 + 16777216 * pack (fun i => f i.succ)
variable {n : ℕ}
theorem pack_add (f g : Fin n → ℤ) :
    pack (fun i => f i + g i) = pack f + pack g := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (f g : Fin n → ℤ) :
    pack (fun i => f i - g i) = pack f - pack g := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_mul (c : ℤ) (f : Fin n → ℤ) :
    pack (fun i => c * f i) = c * pack f := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring

def off (i : Fin n) : ℕ := 24*i.val + 23

theorem packed_bit (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i ∧ f i < 16777216) :
    0 ≤ pack f ∧ ∀ i, ((pack f).toNat.testBit (off i) = true ↔ 8388608 ≤ f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    have h0 := h 0
    rw [pack]
    refine ⟨by omega, ?_⟩
    rw [show (f 0 + 16777216 * pack (fun i : Fin n => f i.succ)).toNat =
      (f 0).toNat + 16777216 * (pack (fun i : Fin n => f i.succ)).toNat by omega]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      rw [show (2:ℕ)^off (0 : Fin (n+1)) = 8388608 by rw [show off (0 : Fin (n+1)) = 23 by rfl]; decide]
      omega
    · rw [show off j.succ = 24 + off j by simp [off]; omega,
        ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
      rw [show (2:ℕ)^24 = 16777216 by decide,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega),zero_add]
      exact hq j

def fits (f : Fin n → ℤ) : Prop := ∀ j, -8388607 ≤ f j ∧ f j ≤ 8388607

-- 用绝对下标计算整列，避免逐层构造 Fin.succ 的复合函数。
def collect (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | m+1, i => f i + 16777216 * collect f m (i+1)

def dense (f : Fin n → ℤ) : ℤ :=
  collect (fun i => if h : i < n then f ⟨i,h⟩ else 0) n 0

theorem collect_eq (f : ℕ → ℤ) (m i : ℕ) :
    collect f m i = pack (fun j : Fin m => f (i+j.val)) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [collect, pack, ih]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_right_comm i 1, ← Nat.add_assoc]

theorem dense_eq (f : Fin n → ℤ) : dense f = pack f := by
  unfold dense
  rw [collect_eq]
  simp

def mask (n : ℕ) := (dense (fun _ : Fin n => 8388608)).toNat
def posBits (n : ℕ) (u : ℤ) := (dense (fun _ : Fin n => 8388607) + u).toNat
theorem bit_mask (i : Fin n) : (mask n).testBit (off i) = true := by
  unfold mask
  rw [dense_eq]
  exact ((packed_bit (fun _ : Fin n => 8388608) (by intro; decide)).2 i).2 le_rfl
theorem bit_pos (f : Fin n → ℤ) (h : fits f) (j : Fin n) :
    (posBits n (pack f)).testBit (off j) = true ↔ 0 < f j := by
  unfold posBits
  rw [dense_eq, ← pack_add, (packed_bit _ (fun i => by have := h i; omega)).2]
  omega
theorem bit_neg (f : Fin n → ℤ) (h : fits f) (j : Fin n) :
    (posBits n (-pack f)).testBit (off j) = true ↔ f j < 0 := by
  rw [← neg_one_mul, ← pack_mul, bit_pos _ (fun i => by have := h i; omega)]
  simp

def together (n : ℕ) (u v : ℤ) :=
  (posBits n u &&& posBits n v) ||| (posBits n (-u) &&& posBits n (-v))

theorem bit_together (f g : Fin n → ℤ) (hf : fits f) (hg : fits g) (j : Fin n) :
    (together n (pack f) (pack g)).testBit (off j) = true ↔ 0 < f j * g j := by
  simp only [together, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    bit_pos f hf, bit_pos g hg, bit_neg f hf, bit_neg g hg, mul_pos_iff]

def covers (n u : ℕ) : Prop := u &&& mask n = mask n
instance (n u : ℕ) : Decidable (covers n u) := inferInstanceAs (Decidable (u &&& mask n = mask n))

theorem covers_bit {u : ℕ} (h : covers n u) (j : Fin n) : u.testBit (off j) = true := by
  have := congrArg (fun x : ℕ => x.testBit (off j)) h
  simpa only [Nat.testBit_and, bit_mask, Bool.and_true] using this

abbrev Pt := ℤ × ℤ
def step (v : Fin n → Pt) (i : Fin n) := v (nextVertex i) - v i
def colD (v : Fin n → Pt) (i : Fin n) :=
  (step v i).1 * dense (fun j => (step v j).2) -
  (step v i).2 * dense (fun j => (step v j).1)
def colT (v : Fin n → Pt) (i : Fin n) :=
  dense (fun j => det (v j) (v (nextVertex j))) -
  ((v i).1 * dense (fun j => (step v j).2) - (v i).2 * dense (fun j => (step v j).1))
def colS (v : Fin n → Pt) (i : Fin n) :=
  ((step v i).2 * dense (fun j => (v j).1) - (step v i).1 * dense (fun j => (v j).2)) -
  det (v i) (step v i) * dense (fun _ : Fin n => 1)

def prev (i : Fin n) : Fin n :=
  ⟨(i.val+n-1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
theorem next_prev (i : Fin n) : nextVertex (prev i) = i := by
  apply Fin.ext
  change (((i.val + n - 1) % n + 1) % n) = i.val
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

def single (i : Fin n) := (2:ℕ)^off i
theorem single_bit (i j : Fin n) : (single i).testBit (off j) = true ↔ i = j := by
  rw [single,Nat.testBit_two_pow,decide_eq_true_eq]
  unfold off
  omega

def dirTest (v : Fin n → Pt) (i : Fin n) :=
  single i ||| posBits n (colD v i) ||| posBits n (-colD v i)
def segTest (v : Fin n → Pt) (i : Fin n) :=
  single i ||| single (prev i) ||| single (nextVertex i) |||
  together n (colT v i) (colT v i - colD v i) |||
  together n (colS v i) (colS v i - colD v i)

theorem det_bound (a b : Pt) (h : |a.1| ≤ 1024 ∧ |a.2| ≤ 1024)
    (k : |b.1| ≤ 1024 ∧ |b.2| ≤ 1024) : -8388607 ≤ det a b ∧ det a b ≤ 8388607 := by
  have prod (x y : ℤ) (hx : |x| ≤ 1024) (hy : |y| ≤ 1024) : |x*y| ≤ 1024*1024 := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by decide)
  have := abs_le.mp (prod _ _ h.1 k.2)
  have := abs_le.mp (prod _ _ h.2 k.1)
  unfold det
  omega

theorem verify (v : Fin n → Pt) (h : ∀ i, 0 ≤ (v i).1 ∧ (v i).1 ≤ 1024 ∧
    0 ≤ (v i).2 ∧ (v i).2 ≤ 1024)
    (check : ∀ i, covers n (dirTest v i) ∧ covers n (segTest v i)) :
    ∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  intro i j hij
  let d := fun k => det (step v i) (step v k)
  let t := fun k => det (v k - v i) (step v k)
  let s := fun k => det (v k - v i) (step v i)
  have hd : colD v i = pack d := by
    unfold colD d det
    simp only [dense_eq]
    rw [← pack_mul, ← pack_mul, ← pack_sub]
  have ht : colT v i = pack t := by
    unfold colT
    simp only [dense_eq]
    rw [← pack_mul, ← pack_mul, ← pack_sub, ← pack_sub]
    congr 1
    funext k
    simp only [t, step, det, Prod.fst_sub, Prod.snd_sub]
    ring
  have hs : colS v i = pack s := by
    unfold colS
    simp only [dense_eq]
    rw [← pack_mul, ← pack_mul, ← pack_mul, ← pack_sub, ← pack_sub]
    congr 1
    funext k
    simp only [s, det, Prod.fst_sub, Prod.snd_sub]
    ring
  have delta (x y : Fin n) : |(v x - v y).1| ≤ 1024 ∧ |(v x - v y).2| ≤ 1024 := by
    simp only [Prod.fst_sub, Prod.snd_sub, abs_le]
    have := h x
    have := h y
    omega
  have bd : fits d := fun k => det_bound _ _ (delta _ _) (delta _ _)
  have bt : fits t := fun k => det_bound _ _ (delta _ _) (delta _ _)
  have bs : fits s := fun k => det_bound _ _ (delta _ _) (delta _ _)
  have btd : fits (fun k => t k - d k) := by
    intro k
    change -8388607 ≤ t k - d k ∧ t k - d k ≤ 8388607
    rw [show t k - d k = det (v k - v (nextVertex i)) (step v k) by
      simp only [t, d, step, det, Prod.fst_sub, Prod.snd_sub]; ring]
    exact det_bound _ _ (delta _ _) (delta _ _)
  have bsd : fits (fun k => s k - d k) := by
    intro k
    change -8388607 ≤ s k - d k ∧ s k - d k ≤ 8388607
    rw [show s k - d k = det (v (nextVertex k) - v i) (step v i) by
      simp only [s, d, step, det, Prod.fst_sub, Prod.snd_sub]; ring]
    exact det_bound _ _ (delta _ _) (delta _ _)
  constructor
  · have a := covers_bit (check i).1 j
    simp only [dirTest, hd, Nat.testBit_or, Bool.or_eq_true, single_bit, bit_pos d bd,
      bit_neg d bd] at a
    change d j ≠ 0
    omega
  · intro hn hp
    have hprev : prev i ≠ j := by
      intro e
      exact hp (e ▸ next_prev i)
    have a := covers_bit (check i).2 j
    simp only [segTest, hd, ht, hs, ← pack_sub, Nat.testBit_or, Bool.or_eq_true,
      single_bit, hij, hn, hprev, false_or, bit_together _ _ bt btd,
      bit_together _ _ bs bsd] at a
    exact a

def scan (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && scan p n

theorem of_scan {p : ℕ → Bool} (k : ℕ) (h : scan p k = true) :
    ∀ x : ℕ, x < k → p x = true := by
  induction k with
  | zero => intro x hx; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro x hx
    by_cases b : x=k
    · exact b.symm ▸ h.1
    exact ih h.2 x (by omega)

def testFin {k : ℕ} (p : Fin k → Prop) [DecidablePred p] : Bool :=
  scan (fun i => if h : i < k then decide (p ⟨i,h⟩) else true) k

theorem of_testFin {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (h : testFin p = true) :
    ∀ i, p i := by
  intro i
  have r := of_scan k h i.val i.isLt
  simp only [dif_pos i.isLt, decide_eq_true_eq] at r
  exact r

def isum (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => p n + isum p n

theorem isum_eq (p : ℕ → ℤ) (k : ℕ) : isum p k = ∑ i ∈ Finset.range k, p i := by
  induction k with
  | zero => simp [isum]
  | succ k ih => rw [isum, ih, Finset.sum_range_succ, add_comm]

def areaTest (v : Fin n → Pt) : ℕ :=
  (isum (fun i => if h : i < n then det (v ⟨i,h⟩) (v (nextVertex ⟨i,h⟩)) else 0) n).natAbs

theorem from_area {v : Fin n → Pt} (h : areaTest v ≤ n-2) : twiceArea v ≤ n-2 := by
  unfold areaTest at h
  rw [isum_eq, ← Fin.sum_univ_eq_sum_range] at h
  simpa [twiceArea] using h


-- 两个无符号整数的差表示一整列行列式，打包后每一项只需一次掩码测试。
structure Delta where
  p : ℕ
  q : ℕ
def Delta.val (r : Delta) := (r.p : ℤ) - r.q
def Delta.sub (a b : Delta) : Delta := ⟨Nat.add a.p b.q, Nat.add a.q b.p⟩
theorem Delta.val_sub (a b : Delta) : (a.sub b).val = a.val - b.val := by
  simp only [Delta.val, Delta.sub, Nat.add_eq, Nat.cast_add]
  ring

def series (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, i => Nat.add (f i) (Nat.mul 16777216 (series f m (Nat.succ i)))

def column (f : Fin n → ℕ) : ℕ :=
  series (fun i => if h : i < n then f ⟨i,h⟩ else 0) n 0

theorem column_eq (f : Fin n → ℕ) :
    (column f : ℤ) = pack (fun i => (f i : ℤ)) := by
  have eq (g : ℕ → ℕ) (m i : ℕ) : (series g m i : ℤ) =
      collect (fun k => (g k : ℤ)) m i := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [series,collect,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,ih]
      rfl
  unfold column
  rw [eq,collect_eq]
  simp

def bias (n : ℕ) := column (fun _ : Fin n => 8388607)
def posD (n : ℕ) (u : Delta) := Nat.sub (Nat.add (bias n) u.p) u.q
def negD (n : ℕ) (u : Delta) := Nat.sub (Nat.add (bias n) u.q) u.p
theorem bias_eq (n : ℕ) : (bias n : ℤ) = dense (fun _ : Fin n => 8388607) := by
  unfold bias
  rw [column_eq,dense_eq]
  rfl
theorem posD_eq (n : ℕ) (u : Delta) : posD n u = posBits n u.val := by
  unfold posD posBits Delta.val
  rw [← bias_eq, Nat.add_eq, Nat.sub_eq]
  omega
theorem negD_eq (n : ℕ) (u : Delta) : negD n u = posBits n (-u.val) := by
  unfold negD posBits Delta.val
  rw [← bias_eq, Nat.add_eq, Nat.sub_eq]
  omega

def agreeD (n : ℕ) (a b : Delta) :=
  (posD n a &&& posD n b) ||| (negD n a &&& negD n b)

def vec (f g : Fin n → ℕ) (i : Fin n) : Pt := (f i,g i)
def wedge (f g : Fin n → ℕ) (i : Fin n) : Delta :=
  ⟨Nat.add (Nat.mul (g i) (column fun j => f (nextVertex j))) (Nat.mul (f i) (column g)),
   Nat.add (Nat.mul (f i) (column fun j => g (nextVertex j))) (Nat.mul (g i) (column f))⟩
def zD (f g : Fin n → ℕ) (i : Fin n) := (wedge f g i).sub (wedge f g (nextVertex i))
def zT (f g : Fin n → ℕ) (i : Fin n) : Delta :=
  let a := wedge f g i
  ⟨Nat.add a.p (column fun j => Nat.mul (f j) (g (nextVertex j))),
   Nat.add a.q (column fun j => Nat.mul (g j) (f (nextVertex j)))⟩
def zS (f g : Fin n → ℕ) (i : Fin n) : Delta :=
  let k := nextVertex i
  let r := column (fun _ : Fin n => 1)
  ⟨Nat.add (Nat.add (Nat.mul (g k) (column f)) (Nat.mul (f i) (column g))) (Nat.mul (Nat.mul (g i) (f k)) r),
   Nat.add (Nat.add (Nat.mul (f k) (column g)) (Nat.mul (g i) (column f))) (Nat.mul (Nat.mul (f i) (g k)) r)⟩

theorem zD_eq (f g : Fin n → ℕ) (i : Fin n) :
    (zD f g i).val = colD (vec f g) i := by
  simp only [zD,Delta.sub,wedge,Delta.val,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,
    column_eq,colD,step,vec,Prod.fst_sub,Prod.snd_sub,dense_eq,pack_sub]
  ring
theorem zT_eq (f g : Fin n → ℕ) (i : Fin n) :
    (zT f g i).val = colT (vec f g) i := by
  simp only [zT,wedge,Delta.val,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,
    column_eq,colT,step,vec,det,Prod.fst_sub,Prod.snd_sub,dense_eq,pack_sub]
  ring
theorem zS_eq (f g : Fin n → ℕ) (i : Fin n) :
    (zS f g i).val = colS (vec f g) i := by
  simp only [zS,Delta.val,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    column_eq,colS,step,vec,det,Prod.fst_sub,Prod.snd_sub,dense_eq]
  ring

def bitCheck (f g : Fin n → ℕ) (i : Fin n) : Bool :=
  let d := zD f g i
  let t := zT f g i
  let s := zS f g i
  let ok := single i ||| posD n d ||| negD n d
  let apart := single i ||| single (prev i) ||| single (nextVertex i) |||
    agreeD n t (t.sub d) ||| agreeD n s (s.sub d)
  Nat.beq (ok &&& mask n) (mask n) && Nat.beq (apart &&& mask n) (mask n)

theorem bitCheck_ok (f g : Fin n → ℕ) (i : Fin n) (h : bitCheck f g i=true) :
    covers n (dirTest (vec f g) i) ∧ covers n (segTest (vec f g) i) := by
  simp only [bitCheck,Bool.and_eq_true,Nat.beq_eq,agreeD,posD_eq,negD_eq,
    Delta.val_sub,zD_eq,zT_eq,zS_eq] at h
  exact h

def normRow (n s : ℕ) [NeZero n] (i : Fin n) := Nat.succ (row n s i).val

def checkAll (f g : Fin n → ℕ) :=
  scan (fun i => if h : i < n then bitCheck f g ⟨i,h⟩ else true) n

theorem checkAll_ok (f g : Fin n → ℕ) (h : checkAll f g = true) (i : Fin n) :
    covers n (dirTest (vec f g) i) ∧ covers n (segTest (vec f g) i) := by
  apply bitCheck_ok
  have b := of_scan n h i.val i.isLt
  simpa only [dif_pos i.isLt] using b


theorem compressed [NeZero n] (hn : n ≤ 1024) (a b ia ib : ℕ)
    (hx : testFin (fun i => row n ia (row n a i)=i) = true)
    (hy : testFin (fun i => row n ib (row n b i)=i) = true)
    (h : let v := fun i : Fin n => (((row n a i).val+1:ℤ), ((row n b i).val+1:ℤ))
         checkAll (normRow n a) (normRow n b) = true ∧ areaTest v ≤ n-2) :
    Good n := by
  apply from_rows a b ia ib (of_testFin _ hx) (of_testFin _ hy)
  exact ⟨verify (fun i : Fin n => (((row n a i).val+1:ℤ), ((row n b i).val+1:ℤ))) (by intro i; dsimp; have := (row n a i).isLt; have := (row n b i).isLt; omega) (by have hh := checkAll_ok _ _ h.1; unfold vec normRow at hh; simp only [Nat.cast_succ] at hh; exact hh), from_area h.2⟩


/-- Points from a hex stream. Each point is the one two places earlier plus a step: digit 0 repeats
the last two steps alternately, 1..13 is a small diagonal step, 14 and 15 give general steps.
Steps are biased by 1024. -/
def pts : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _, _, _, _, _, _, _, _ => []
  | f+1, s, m+1, a, b, c, d, u, v, w, z =>
    (Nat.sub (Nat.add a u) 1024, Nat.sub (Nat.add b v) 1024) :: pts f s m c d (Nat.sub (Nat.add a u) 1024) (Nat.sub (Nat.add b v) 1024) w z u v
  | f+1, s, 0, a, b, c, d, u, v, w, z =>
    let k := s/16
    match s%16 with
    | 0 => pts f (k/256) (k%256) a b c d u v w z
    | 14 =>
      let x := k%256/8+1008
      let y := x+k%8-4
      (Nat.sub (Nat.add a x) 1024, Nat.sub (Nat.add b y) 1024) :: pts f (k/256) 0 c d (Nat.sub (Nat.add a x) 1024) (Nat.sub (Nat.add b y) 1024) w z x y
    | 15 =>
      let x := k%16777216/2048
      let y := k%2048
      (Nat.sub (Nat.add a x) 1024, Nat.sub (Nat.add b y) 1024) :: pts f (k/16777216) 0 c d (Nat.sub (Nat.add a x) 1024) (Nat.sub (Nat.add b y) 1024) w z x y
    | e => (Nat.sub (Nat.add a e) 7, Nat.sub (Nat.add b e) 7) :: pts f k 0 c d (Nat.sub (Nat.add a e) 7) (Nat.sub (Nat.add b e) 7) w z (e+1017) (e+1017)

def enc : List ℕ → ℕ := List.foldr (fun x t => Nat.add x (Nat.mul 1024 t)) 0
def inv : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, x::l => Nat.add (Nat.mul i (Nat.pow 1024 x)) (inv (Nat.succ i) l)
def xs (n s : ℕ) := (pts (2*n) s 0 0 0 0 0 0 0 0 0).map Prod.fst
def ys (n s : ℕ) := (pts (2*n) s 0 0 0 0 0 0 0 0 0).map Prod.snd

class G (n : ℕ) : Prop where
  out : Good n

theorem G.of {n : ℕ} [NeZero n] (s : ℕ) (hn : n ≤ 1024 := by decide)
    (h : let a := enc (xs n s)
         let b := enc (ys n s)
         let v := fun i : Fin n => (((row n a i).val+1:ℤ), ((row n b i).val+1:ℤ))
         testFin (fun i => row n (inv 0 (xs n s)) (row n a i)=i) = true ∧
         testFin (fun i => row n (inv 0 (ys n s)) (row n b i)=i) = true ∧
         checkAll (normRow n a) (normRow n b) = true ∧ areaTest v ≤ n-2 := by decide +kernel) :
    G n := ⟨compressed hn _ _ _ _ h.1 h.2.1 h.2.2⟩

instance : G 42 := .of 0x265ee14e51f63ecf6ae20840af6de1f9bfaf208412f8d989faed8a6e1f2be7f43e33e208412f20440cf8d2e72e20ac12fbbe68ae1f8bebf62e203c0bf61f73e6f95e205410fb6e208c15fb
instance : G 43 := .of 0x82aec4e20dc1df4de55ec3ecbe0feb3e88e61f6bedf6ae20b414f61f43eaf09e20f417f3ee1f6bf1f20f416f65e0fe9be5de56e1f5bf1f7ee6b5e209415f66efee81aebae60aea2e8209c12f213c27f
instance : G 44 := .of 0xe2e61ce649ec2e55e20d413f65e29be46e56e1f43eff7ee6b5e209415f66ec6e8a9e20f41df86aebaeb2e1f7bedf6efe1f33e7f6bee35eebed06e1ce60aec2e820840ff214428f
instance : G 45 := .of 0xfce20b418f8dce942e61f43e8f42e210c21f6ae6bea6e1f7beef506e3ce672e20840ef20b412fd2e4de5de1f4bebfcae62ee96e1f5beef4de87ee207c15fa6e20540ef73e9be9de1f6be6fc6ebee1f83ebf20dc17f214428f
instance : G 46 := .of 0x1f4be9f604e202c0cf8de1ff3f8fa212422f20a417f1f33ecf65e20940efd2e81f5bf2f6def0eb2e20ac0ff8ae853e1f73ebfa2e3ae6bee1f5be9f63e53ec6e209416ff6e4ee6112e5165be65e5ee211422f210c22fc
instance : G 47 := .of 0xb86ae52023fef208c0df1f53eff55e211419f65e1f6bf1f9be5de56e1f5bf1f7ee6b5e209415f66ec6e820840cf211420f88ae51ce63534e5e1f73eff8d9c4e1f6beff0ce612eb2e820ac14f215c2bf
instance : G 49 := .of 0xb8d6e1f7bf1f55e1f43ebf820a412fece16e820840ef72e20ac12fbbe68ae1f8bebf62e1f73e6f95e20b421f1f83e9f95e202c09f10e9de20a41af1f4becf1ef3dcfb9e6de20dc1ff56e1f63ecf63ee9ba6e8a852edce8eae21642bfc
instance : G 50 := .of 0x1f13e1fbcedee8c4e8a16edfe6be8ae8baeb97ae61f33e6f5ae20fc1bf73ea7e1ee3def1f63e9f20d414f20e416f5de1edbe3fc8e9be1f4bf0f6d8e56e1f5bf1f7ee6b5e209415f66eaee86aebae60aebae820bc16f21742ef
instance : G 51 := .of 0xb8d6e1f7bf1f55e1f43ebf820a412fece16e820840ef72e20ac12fbbe68ae1f8bebf73e1f73e5f73e20b422f1f93ecf95e202c09f10e9de20a41af1f4becf1ef3dcfb9e6de20dc1ff56e1f63ecf61f43e8f6feeaba6e8a852edce8eae21642bfc
instance : G 52 := .of 0x51ce202c0cf8de206406f9d202c0af65e20940ef02ed8f2ecce1f13e3f210c20fc4e8aee06e26e5de20a413f36e8e2e72e20ac12fbbe68ae1f8bebf62e41e95e206412f1f63e3f95e204c0ff1f1bdaf9de211c2ef1f4becf1efbddfe1e5de1fec01f820cc19f214c2afd
instance : G 53 := .of 0x1f33ebf9de30e212422f1fbc01f1ef3e6f20f417f20d414fb3e1f93f6fa3e4fe6de1fc3fcf47e210c15f20ac0ff8ae853e1f73ebfa2e3ae6bee1f2be2fa5e209416ff6e3ee61534e22e61f2e4be43eb5e3fe26162053fef75e1f53f7f208410f8212424f21742ff
instance : G 54 := .of 0xc4e213c28f1f53ebf9d4e8d1f6beffe3e20240cf93e209408f1f6bedf6261f4be9f4ae20f41bf6be5ae95e1f2beaf1f6beaf20d414fa3e1f73f2f20dc11f9be1ebbe4f20dc12f9be1f63f2f56e1f5bf1f7ee6b5e209415f66ecee84ae20cc1cfa5e1f73e9f209c10f61f43eaf12ebae820dc1af219432f
instance : G 55 := .of 0x8bee06e1f5be9f6ffe65ef4e2ee8eae72e20ac12fbbe68ae1f8bebf73ea7e642e7be63e1f63e7f6be29ed7e213431f1f53edf1f03defe8e46e4eea3e20dc1ef46e1f33e6f61f53eaf204415f8de205c01fc5e1f53e7f53efde89ad4e820a412fc4ec213425f
instance : G 57 := .of 0x62ae20840ef208412f831ea3e14ebae63ee96e1f5beef4de87ee207c15fa6ea5e73e40e20a41df73e70e20ac1bf207c13f4ae1f3be0f1f63e6f20bc14f9c2e20a414f820e41cf56e91fcbf1f6be209c1af20e6be3de4be95e6208c13f4ce65434e61f63eef4ce219c33f208c12f
instance : G 58 := .of 0x62ae20840ef208412f831ea3e14ebae63ee96e1f5beef4de87ee207c15fa6ea5e73e40e20a41df73e70e20ac1bf207c13f4ae1f3be0f1f63e6f20bc14f9c2e20a414f820e41cf56eaebe1f5be4f6be209c1af20e6be3de4be95e6208c13f4ce65434e61f63eef4ce21a434f209413f

instance : G 467 := .of 0x72e090463330462423a064191320f1f6bebf2dd523f9be11e2d2fffe2734e9f4646261ce1230462f8a8208c11f8a8a8229452fcc4e210420fcce89255cadf264616463350463090463ce2b0464ce6464636514828ff29752ff32367ee9ece8c8a8a1662cff265d18f9de190ad6fc2e20ac13f295d29f3a0a8c8c330a8b0808a221c43f277ceffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 468 := .of 0x72e0b04632f0463533c064191320f1f63eafa2e62dad20f9be11e2d2f208c14f273ceaf46354ce624e63222d45cf8d820ec1df8b822644cfbcafce210c21f9255cadf2050461632f0463630f046161230464ce6363646463ce651dfbbff517ee8b8e4e8bce8b8a1662cff264d16f9de190ad6fdce872e20b414f295528f3c0a8b8b2f0a8b0a08a222444f272ce5fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 471 := .of 0x6ae0704633304635451543136064192322f12ea2e62dc523f9be11e2d2fdfe2714e5f3604e36ee822cc59f820a414f89abce20f41ef98bce8229452f9c9dce982554acf040461633304631504612704644e636463ce641dfbbff6163ac6f29ad36fa6e8208410f8b167ad2f267d1cf9de190ad6fc4e872e20840ef295528f360a8d8a8d8a8b330a8b0608a223446f2784f0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 472 := .of 0x72e3b04613462545338064191320f1f5be9f2dfd26f9be11b2cef208c14f273ceaf040464ce396e8228450f8a820a414fcbce20fc1ff89bcea9822e45cf89255cadf23f04626463090463ce270464ce6462646363641dfbbff62cee8bce0408a164accf26651af9de18f2d2fcae20bc15f296d2bf380a8b8a8c8a8d3a08a223446f2794f2fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 473 := .of 0x72e3504635205046134633a06419031ef1f7bedf2e0d28f9be11b2cefefe273ceaf26215ee8dce822644cf820a414f8bce89adce210c21fa8b8229c53fd92544aaf233046364620904630904612b046164646262641df3bef6163ac6f29ad36fe6e8c8c165acef26851ef9de18f2d2fbae209c11f296d2bf3a0a8b8a8d050a8c8b3408a223c47f2794f2fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 474 := .of 0x6ae6463545335046154530d04632a06419031ef1f6bebf2e0527f9be11b2cefffe2744ebf4646261ce2c6e8229452f8b820bc17f8bcec9210420f22ac55f9bce20f41efbce98248c93f4646364633b04630b046262270464ce646463646363651dfbbff6296e8ece8c8a8a164accf26751cf9de18f2d2fc2e20ac13f29752cf2a0a8b0d0a8b8a8d350a8b8a8b8a224c49f2744e8fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 478 := .of 0x72e3d04626312633a06418fb1df1f5be9f2e2d2af9be1182caf208c14f2754edf040464ce396e8228450f8d820a414fcb210c21fa8b8a822fc5ff89257cb1f23d046363646309046161270464ce6462646363641df3bef62cee8bce0408a162ac8f267d1ef9de18dacefcae20bc15f298d2ff3a0a8b8c8b8c3c08a223c47f27acf5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 479 := .of 0x72e090463350462423c06418e31af1f6bebf2e352bf9be1182cafffe2764eff4646261ce1231c65f8a8208c11f8a8a822ac55fcc4e210c21fcce892584b2f264616463370463090463ce2d0464ce64646365143285f29b537f32367ee9ece8c8a8a1622c7f268d20f9de18dacefc2e20ac13f299d31f3c0a8c8c350a8b0808a222c45f27acf5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 480 := .of 0x72e0b0463310463533e06418e31af1f63eafa2e62e0d28f9be1182caf208c14f276cf0f46354ce624e63222ec5ff8d820ec1df8b8227c4ffbcafce211422f92584b2f205046163310463630f046161250464ce6363646463ce651debbdf517ee8b8e4e8bce8b8a1622c7f267d1ef9de18dacefdce872e20b414f299530f3e0a8b8b310a8b0a08a223446f275cebfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 484 := .of 0x72e3d0461346254533a06418e31af1f5be9f2e5d2ef9be1152c6f208c14f276cf0f040464ce396e8229c53f8a820a414fcbce210420f89bcea9822fc5ff892584b2f24104626463090463ce290464ce6462646363641debbdf62cee8bce0408a160ac4f269522f9de18c2cafcae20bc15f29ad33f3a0a8b8a8c8a8d3c08a224448f27c4f8fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 485 := .of 0x72e3704635205046134633c06418d318f1f7bedf2e6d30f9be1152c6fefe276cf0f26215ee8dce8227c4ff820a414f8bce89aece211422fa8b822a454fd9256caff2330462630d04630904612d046164646262641de3bcf615fabef29ed3efe6e8c8c161ac6f26b526f9de18c2cafbae209c11f29ad33f3c0a8b8a8d050a8c8b3608a224c49f27c4f8fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 486 := .of 0x6ae6463545337046154530d04632c06418d318f1f6bebf2e652ff9be1152c6fffe2774f1f4646261ce2c6e822ac55f8b820bc17f8bcec9210c21f22c458f9bce20fc1ffbce9824ac97f4646364633d04630b046262290464ce646463646363651debbdf6296e8ece8c8a8a160ac4f26a524f9de18c2cafc2e20ac13f29b534f2c0a8b0d0a8b8a8d370a8b8a8b8a225c4bf2774eefbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 490 := .of 0x72e3f04626312633c06418cb17f1f5be9f2e8d32f9be1122c2f208c14f2784f3f040464ce396e8229c53f8d820a414fcb211422fa8b8a8231462f8925a4b6f23f046363646309046161290464ce6462646363641de3bcf62cee8bce0408a15eac0f26ad26f9de18aac6fcae20bc15f29cd37f3c0a8b8c8b8c3e08a224c49f27dcfbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 491 := .of 0x72e090463370462423e06418b314f1f6bebf2e9533f9be1122c2fffe2794f5f4646261ce1233468f8a8208c11f8a8a822c458fcc4e211422fcce8925acb7f264616463390463090463ce2f0464ce6464636513e27bf29f53ff32367ee9ece8c8a8a15e2bff26bd28f9de18aac6fc2e20ac13f29dd39f3e0a8c8c370a8b0808a223c47f27dcfbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 492 := .of 0x988ae523904636434ce1104633006418ab13f1f5be9f2ebd36f9be10f2bef208c14f27a4f7f040464ce296e822cc59f8b820ec1df89c8212c25fbce822cc59f89259cb5f23704636463110462622d0464ce646264631ddbbbf32aee8bce0408a15cabcf26c52af9de1892c2fcae20bc15f29ed3bf300a8b110a8bce8a8b390a8c224448f278cf1fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 496 := .of 0x72e3f0461346254533c06418b314f1f5be9f2ebd36f9be10f2bef208c14f279cf6f040464ce396e822b456f8a820a414fcbce210c21f89bcea98231462f8925acb7f24304626463090463ce2b0464ce6462646363641ddbbbf62cee8bce0408a15cabcf26c52af9de1892c2fcae20bc15f29ed3bf3c0a8b8a8c8a8d3e08a22544af27f4fefe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 497 := .of 0x72e3904635205046134633e06418a312f1f7bedf2ecd38f9be10f2befefe279cf6f26215ee8dce8229452f820a414f8bce89aece211c23fa8b822bc57fd92594b4f2350462630d04630904612f046164646262641dd3baf615bab6f2a2d46fe6e8c8c15dabef26e52ef9de1892c2fbae209c11f29ed3bf3e0a8b8a8d050a8c8b3808a225c4bf27f4fefe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 498 := .of 0x6ae6463545339046154530d04632e06418a312f1f6bebf2ec537f9be10f2befffe27a4f7f4646261ce2c6e822c458f8b820bc17f8bcec9211422f22dc5bf9bce210420fbce9824cc9bf4646364633f04630b0462622b0464ce646463646363651ddbbbf6296e8ece8c8a8a15cabcf26d52cf9de1892c2fc2e20ac13f29f53cf2e0a8b0d0a8b8a8d390a8b8a8b8a226c4df27a4f4fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 502 := .of 0x72e4104626312633e064189b11f1f5be9f2eed3af9be10c2baf208c14f27b4f9f040464ce396e822b456f8d820a414fcb211c23fa8b8a8232c65f8925ccbbf2410463636463090461612b0464ce6462646363641dd3baf62cee8bce0408a15aab8f26dd2ef9de187abefcae20bc15f2a0d3ff3e0a8b8c8b8c4008a225c4bf280d01fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 503 := .of 0x72e090463390462424006418830ef1f6bebf2ef53bf9be10c2bafffe27c4fbf4646261ce1234c6bf8a8208c11f8a8a822dc5bfcc4e211c23fcce8925d4bcf2646164633b0463090463ce310464ce64646365139271f2a3547f32367ee9ece8c8a8a15a2b7f26ed30f9de187abefc2e20ac13f2a1d41f400a8c8c390a8b0808a224c49f280d01fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 504 := .of 0x988ae523b04636434ce13046330064187b0df1f5be9f2f1d3ef9be1092b6f208c14f27d4fdf040464ce296e822dc5bf8c820ec1df89c8213426fbce822e45cf8925c4baf23904636463110461632f0464ce646264631dcbb9f32aee8bce0408a158ab4f26f532f9de1862bafcae20bc15f2a2d43f300a8b130a8bce8a8b3b0a8c22544af27bcf7fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 508 := .of 0x72e410461346254533e06418830ef1f5be9f2f1d3ef9be1092b6f208c14f27ccfcf040464ce396e822cc59f8a820a414fcbce211422f89bcea98232c65f8925d4bcf24504626463090463ce2d0464ce6462646363641dcbb9f62cee8bce0408a158ab4f26f532f9de1862bafcae20bc15f2a2d43f3e0a8b8a8c8a8d4008a22644cf282504fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 509 := .of 0x72e626463533b046134634006418730cf1f6bebf2f253ff9be1092b6fffe27d4fdf4646241ce4234c6bf8a8208c11f9bce89b22f45ef212424fb8bce8a210c21f924dc9df364646363410463070463ce310464ce6464636513726df2a554bf32367ee9ece8c8a8a1582b3f270534f9de1862bafc2e20ac13f2a3d45f400a8b8a8d3b0a8b8b8a8c225c4bf282504fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 510 := .of 0x6ae646354533b046154530d04633006418730cf1f6bebf2f253ff9be1092b6fffe27d4fdf4646261ce2c6e822dc5bf8b820bc17f8bcec9211c23f22f45ef9bce210c21fbce9824ec9ff4646364634104630b0462622d0464ce646463646363651dcbb9f6296e8ece8c8a8a158ab4f270534f9de1862bafc2e20ac13f2a3544f300a8b0d0a8b8a8d3b0a8b8a8b8a227c4ff27d4fafbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 514 := .of 0x72e43046263126340064186b0bf1f5be9f2f4d42f9be1062b2f208c14f27e4fff040464ce396e822cc59f8d820a414fcb212424fa8b8a8234468f8925f4c0f2430463636463090461612d0464ce6462646363641dc3b8f62cee8bce0408a156ab0f270d36f9de184ab6fcae20bc15f2a4d47f400a8b8c8b8c4208a226c4df283d07fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 515 := .of 0x72e0904633b04624242064185308f1f6bebf2f5543f9be1062b2fffe27f501f4646261ce123646ef8a8208c11f8a8a822f45efcc4e212424fcce8925fcc1f2646164633d0463090463ce330464ce64646365134267f2a754ff32367ee9ece8c8a8a1562aff271d38f9de184ab6fc2e20ac13f2a5d49f420a8c8c3b0a8b0808a225c4bf283d07fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 516 := .of 0x988ae523d04636434ce13046332064184b07f1f5be9f2f7d46f9be1032aef208c14f280503f040464ce296e822f45ef8c820ec1df89c8213c27fbce822fc5ff8925ecbff23b0463646311046163310464ce646264631dbbb7f32aee8bce0408a154aacf27253af9de1832b2fcae20bc15f2a6d4bf320a8b130a8bce8a8b3d0a8c22644cf27ecfdfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f

instance : G 520 := .of 0x72e4304613462545340064185308f1f5be9f2f7d46f9be1032aef208c14f27fd02f040464ce396e822e45cf8a820a414fcbce211c23f89bcea98234468f8925fcc1f24704626463090463ce2f0464ce6462646363641dbbb7f62cee8bce0408a154aacf27253af9de1832b2fcae20bc15f2a6d4bf400a8b8a8c8a8d4208a22744ef28550afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 521 := .of 0x72e626463533d0461346342064184306f1f6bebf2f8547f9be1032aefffe280503f4646241ce423646ef8a8208c11f9bce89b230c61f212c25fb8bce8a211422f924fca1f364646363430463070463ce330464ce64646365132263f2a9553f32367ee9ece8c8a8a1542abf27353cf9de1832b2fc2e20ac13f2a7d4df420a8b8a8d3d0a8b8b8a8c226c4df28550afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 522 := .of 0x6ae646354533d046154530d046332064184306f1f6bebf2f8547f9be1032aefffe280503f4646261ce2c6e822f45ef8b820bc17f8bcec9212424f230c61f9bce211422fbce98250ca3f4646364634304630b0462622f0464ce646463646363651dbbb7f6296e8ece8c8a8a154aacf27353cf9de1832b2fc2e20ac13f2a754cf320a8b0d0a8b8a8d3d0a8b8a8b8a228c51f280500fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 527 := .of 0x72e4104626423410f046336064183b05f1f7bedf2fbd4cf9be1002aafefe280503f463624b6e822d45af89b20e41cf213c27f98b9c8a8232c65f89260cc3f241046263130464ce330464ce616263641dabb5f61512a1f2acd5afd6e8c8b8a1532a9f275d42f9de181aaefbae209c11f2a9550f360a8b0f0a8d8b8a8c4008a227c4ff286d0dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 528 := .of 0x988ae523f04636434ce13046334064181b01f1f5be9f2fdd4ef9be0fd2a6f208c14f283509f040464ce296e8230c61f8c820ec1df89c8214428fbce8231462f892614c4f23d0463646311046163330464ce646264631dabb5f32aee8bce0408a150aa4f275542f9de1802aafcae20bc15f2aad53f340a8b130a8bce8a8b3f0a8c22744ef281d03fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 532 := .of 0x72e4104613461534a064181300f1f7bedf2fed50f9be0fd2a6fefe282d08f463523b6e822d45af8a820ec1df9ba9214428fbcea98232c65f89261cc5f24904630f0463ce330464ce616263641da3b4f6465d6e8c9b8a150aa4f277546f9de1802aafbae209c11f2abd55f4a0a8b8d8a8d4008a228450f281d03f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 533 := .of 0x72e4104613461534a064181300f1f7bedf2fed50f9be0fd2a6fefe282d08f463523b6e822d45af8a820ec1df9ba9214428fbcea98232c65f89261cc5f24904630f0463ce330464ce616263641da3b4f6465d6e8c9b8a150aa4f277546f9de1802aafbae209c11f2abd55f4a0a8b8d8a8d4008a228450f282504f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 539 := .of 0x72e43046264234111046336064180afff1f7bedf301d54f9be0fa2a2fefe283509f463624b6e822e45cf89b20ec1df214428f98b9c8a8234468f892634c8f243046263130464ce350464ce616263641d9bb3f614d299f2b0d62fd6e8c8b8a14f2a1f278d4af9de17eaa6fbae209c11f2ad558f360a8b110a8d8b8a8c4208a228c51f289d13fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 540 := .of 0x988ae524104636434ce1304633606417eafbf1f5be9f303d56f9be0f729ef208c14f28650ff040464ce296e8232464f8c820ec1df89c8214c29fbce8232c65f89263cc9f23f0463646311046163350464ce646264631d9bb3f32aee8bce0408a14ca9cf27854af9de17d2a2fcae20bc15f2aed5bf360a8b130a8bce8a8b410a8c228450f284d09fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 544 := .of 0x72e4304613461534c06417e2faf1f7bedf304d58f9be0f729efefe285d0ef463523b6e822ec5df8a820ec1df9ba9214c29fbcea98234468f892644caf24b04630f0463ce350464ce616263641d93b2f6465d6e8c9b8a14ca9cf27a54ef9de17d2a2fbae209c11f2afd5df4c0a8b8d8a8d4208a229452f284d09f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 545 := .of 0x72e4304613461534c06417e2faf1f7bedf304d58f9be0f729efefe285d0ef463523b6e822ec5df8a820ec1df9ba9214c29fbcea98234468f892644caf24b04630f0463ce350464ce616263641d93b2f6465d6e8c9b8a14ca9cf27a54ef9de17d2a2fbae209c11f2afd5df4c0a8b8d8a8d4208a229452f28550af920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 551 := .of 0x72e4504626423411104633806417daf9f1f7bedf307d5cf9be0f429afefe28650ff463624b6e822fc5ff89b20ec1df214c29f98b9c8a8235c6bf89265ccdf245046263130464ce370464ce616263641d8bb1f6149291f2b4d6afd6e8c8b8a14b299f27bd52f9de17ba9efbae209c11f2b1560f380a8b110a8d8b8a8c4408a229c53f28cd19fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 552 := .of 0x988ae523f0461346364631104633a06417baf5f1f5be9f309d5ef9be0f1296f208c14f289515f36432536dee922fc5ff9b820ec1df8bceabce216c2df98231462f89264ccbf243046364630f046262370461626463631d8bb1f32aee8b8c8a8b148a94f27b552f9de17a29afcae20bc15f2b2d63f3a0a8b110a8b8a8b8a8d3f0a8c229452f287d0ffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 556 := .of 0x72e4504613461534e06417b2f4f1f7bedf30ad60f9be0f1296fefe288d14f463523b6e8230460f8a820ec1df9ba921542afbcea98235c6bf89266ccff24d04630f0463ce370464ce616263641d83b0f6465d6e8c9b8a148a94f27d556f9de17a29afbae209c11f2b3d65f4e0a8b8d8a8d4408a22a454f287d0ff205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 557 := .of 0x72e4504613461534e06417b2f4f1f7bedf30ad60f9be0f1296fefe288d14f463523b6e8230460f8a820ec1df9ba921542afbcea98235c6bf89266ccff24d04630f0463ce370464ce616263641d83b0f6465d6e8c9b8a148a94f27d556f9de17a29afbae209c11f2b3d65f4e0a8b8d8a8d4408a22a454f288510f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 563 := .of 0x72e4704626423411104633a06417aaf3f1f7bedf30dd64f9be0ee292fefe289515f463624b6e8231462f89b20ec1df21542af98b9c8a823746ef892684d2f247046263130464ce390464ce616263641d7baff6145289f2b8d72fd6e8c8b8a147291f27ed5af9de178a96fbae209c11f2b5568f3a0a8b110a8d8b8a8c4608a22ac55f28fd1ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 568 := .of 0x72e470461346153500641782eef1f7bedf310d68f9be0eb28efefe28bd1af463523b6e8231c63f8a820ec1df9ba9215c2bfbcea9823746ef892694d4f24f04630f0463ce390464ce616263641d73aef6465d6e8c9b8a144a8cf28055ef9de177292fbae209c11f2b7d6df500a8b8d8a8d4608a22b456f28ad15f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 569 := .of 0x72e470461346153500641782eef1f7bedf310d68f9be0eb28efefe28bd1af463523b6e8231c63f8a820ec1df9ba9215c2bfbcea9823746ef892694d4f24f04630f0463ce390464ce616263641d73aef6465d6e8c9b8a144a8cf28055ef9de177292fbae209c11f2b7d6df500a8b8d8a8d4608a22b456f28b516f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 580 := .of 0x72e490461346153520641752e8f1f7bedf316d70f9be0e5286fefe28ed20f463523b6e8233466f8a820ec1df9ba921642cfbcea98238c71f8926bcd9f25104630f0463ce3b0464ce616263641d63acf6465d6e8c9b8a140a84f283566f9de17428afbae209c11f2bbd75f520a8b8d8a8d4808a22c458f28dd1bf205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 581 := .of 0x72e490461346153520641752e8f1f7bedf316d70f9be0e5286fefe28ed20f463523b6e8233466f8a820ec1df9ba921642cfbcea98238c71f8926bcd9f25104630f0463ce3b0464ce616263641d63acf6465d6e8c9b8a140a84f283566f9de17428afbae209c11f2bbd75f520a8b8d8a8d4808a22c458f28e51cf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 592 := .of 0x72e4b0461346153540641722e2f1f7bedf31cd78f9be0df27efefe291d26f463523b6e8234c69f8a820ec1df9ba9216c2dfbcea9823a474f8926e4def25304630f0463ce3d0464ce616263641d53aaf6465d6e8c9b8a13ca7cf28656ef9de171282fbae209c11f2bfd7df540a8b8d8a8d4a08a22d45af290d21f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 593 := .of 0x72e4b0461346153540641722e2f1f7bedf31cd78f9be0df27efefe291d26f463523b6e8234c69f8a820ec1df9ba9216c2dfbcea9823a474f8926e4def25304630f0463ce3d0464ce616263641d53aaf6465d6e8c9b8a13ca7cf28656ef9de171282fbae209c11f2bfd7df540a8b8d8a8d4a08a22d45af291522f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f

instance : G 322 := .of 0x72e1f0462526431260641b5b69f1f7bedf295cc4f9be166332fefe24e49ff26215ee8dce8212c25f8a820d41af89abce20b416fa8a8219432fa9235c6df21f0463150463ce11046164646262641ebbd7f64dee8c8c197b32f242cbaf9de1b4b36fbae209c11f264cc7f260a8d8a8c8c1e08a21742ef253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 323 := .of 0x72e1f04613464310f0463140641b6b6bf1f7bedf295cc4f9be166332fefe24d49df463624b6e8213c27f89b20e41cf20b416f98d4e89ac8216c2df89235c6df21904611b0464ce110464ce616263641ebbd7f6195329f268cd2fd6e8c8b8a197331f242cbaf9de1b4b36fbae209c11f2654c8f140a8b0f0a8d8a8a8d1e08a216c2df253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 324 := .of 0x988ae5219046134636463130463120641b4b67f1f5be9f297cc6f9be16332ef208c14f2504a3f36432536dee9212c25f9c820ec1df8bceabce20d41af98214c29f8923546cf21d046364630f046163110461626463631ebbd7f32aee8b8c8a8b194b2cf2424baf9de1b3332fcae20bc15f266ccbf120a8b130a8b8a8b8a8d190a8c21642cf24ec9dfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 327 := .of 0x72e6264632104613464311e0641b636af12ea2e62944c3f9be166332fdfe24d49df3604e36ee821ac35f820a414f89ad4e209412f98219432f8cabce8a89237c71f3646463613304610f04644e636463ce641ebbd7f6193b26f26acd6fa6e8208410f8b197b32f243cbcf9de1b4b36fc4e872e20840ef2654c8f1e0a8d8a8a8d210a8b8a8c21742ef253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 328 := .of 0x72e1b04636461346431280641b5368f1f7bedf298cc8f9be16332efefe24eca0f463624b6e8213c27f8ab20ec1df20bc17f98d4e89abce821642cf89236c6ff21904631d0463ce110464ce616263641eb3d6f63cee8c8b8a19532df2444bef9de1b3332fbae209c11f2674ccf280a8d8a8a8d8a8b1a08a21742ef2554aafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 329 := .of 0x72e1b04636461346431280641b5368f1f7bedf298cc8f9be16332efefe24eca0f463624b6e8213c27f8ab20ec1df20bc17f98d4e89abce821642cf89236c6ff21904631d0463ce110464ce616263641eb3d6f6193325f26acd6fd6e8c8b8a19532df2444bef9de1b3332fbae209c11f2674ccf280a8d8a8a8d8a8b1a08a21742ef2554aafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 330 := .of 0x72e1f0461346153280641b4366f1f7bedf298cc8f9be16332efefe24fca2f463523b6e8213c27f8a820ec1df9ba920bc17fbcea98219432f89237470f22704630f0463ce110464ce616263641eb3d6f6465d6e8c9b8a194b2cf2444bef9de1b3332fbae209c11f267ccdf280a8b8d8a8d1e08a21742ef2524a4fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 331 := .of 0x988ae52090463170463190463100641b3364f12ea2e62974c7f9be16332efdfe2504a3f361f73eef4ce219c35f8c4e8a8210420f8214428f8c4e8ccea924448af264616463170463110463ce64630f04644e6364644e1ea3d4f63567ee926dcdaf19c339f8b194b2cf2454c0f9de1b3332fc4e872e20840ef2684cef100a8b190a8b170a8b090a8c215c2bf2544a8fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 332 := .of 0x6ae25046354530d04625453120641b4366f12ea2e62974c7f9be16332efdfe24f4a1f3604e64321bc39f8c8a820cc19fbbcee4e214c29f9ad4e208c11f98238472f080463ce17046364630f0462631104644e636463ce1eabd5f437ee8a8208410f8b19532df2454c0f9de1b3332fc4e872e20840ef267ccdf120a8b8a8c0d0a8b8a8b2408a216c2df255cabfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 333 := .of 0x6ae07046354531b04616431200641b4366f12ea2e62974c7f9be16332efdfe24f4a1f361f6bedf27ee821cc39f8a8208c11f89abce209c13f9821742ef8bce209412f208410f98230c63f08046364632d0463ce1104644e6364644e1eb3d6f6193325f26b4d7f368ee9209c13f8b19532df2454c0f9de1b3332fc4e872e20840ef267ccdf200a8d8a8d1b0a8b8a8b0608a21742ef255cabfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 334 := .of 0x72e210462526431280641b2b63f1f7bedf29bcccf9be16032afefe2514a5f26215ee8dce8214428f8a820d41af89abce20bc17fa8a821ac35fa9238472f2210463150463ce13046164646262641eabd5f64dee8c8c193b2af245cc2f9de1b1b2efbae209c11f268ccff280a8d8a8c8c2008a218430f256cadfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 335 := .of 0x72e2104613464310f0463160641b3b65f1f7bedf29bcccf9be16032afefe2504a3f463624b6e821542af89b20e41cf20bc17f98d4e89ac8218430f89238472f21b04611b0464ce130464ce616263641eabd5f6191321f26ccdafd6e8c8b8a193329f245cc2f9de1b1b2efbae209c11f2694d0f160a8b0f0a8d8a8a8d2008a217c2ff256cadfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 336 := .of 0x988ae521b046134636463130463140641b1b61f1f5be9f29dccef9be15d326f208c14f2534a9f36432536dee9214428f9c820ec1df8bceabce20dc1bf9821642cf89237c71f21f046364630f046163130461626463631eabd5f32aee8b8c8a8b190b24f2454c2f9de1b032afcae20bc15f26acd3f140a8b130a8b8a8b8a8d1b0a8c21742ef251ca3fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 339 := .of 0x72e626463230461346431200641b3364f12ea2e629a4cbf9be16032afdfe2504a3f3604e36ee821c438f820a414f89ad4e209c13f9821ac35f8cabce8a8923a476f3646463613504611104644e636463ce641eabd5f618fb1ef26ecdefa6e8208410f8b193b2af246cc4f9de1b1b2efc4e872e20840ef2694d0f200a8d8a8a8d230a8b8a8c218430f256cadfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 340 := .of 0x72e1d046364613464312a0641b2362f1f7bedf29ecd0f9be15d326fefe251ca6f463624b6e821542af8ab20ec1df20c418f98d4e89abce8217c2ff89239474f21b04631d0463ce130464ce616263641ea3d4f63cee8c8b8a191325f2474c6f9de1b032afbae209c11f26b4d4f2a0a8d8a8a8d8a8b1c08a218430f2584b0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 341 := .of 0x72e1d046364613464312a0641b2362f1f7bedf29ecd0f9be15d326fefe251ca6f463624b6e821542af8ab20ec1df20c418f98d4e89abce8217c2ff89239474f21b04631d0463ce130464ce616263641ea3d4f618f31df26ecdefd6e8c8b8a191325f2474c6f9de1b032afbae209c11f26b4d4f2a0a8d8a8a8d8a8b1c08a218430f2584b0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 342 := .of 0x72e2104613461532a0641b1360f1f7bedf29ecd0f9be15d326fefe252ca8f463523b6e821542af8a820ec1df9ba920c418fbcea9821ac35f89239c75f22904630f0463ce130464ce616263641ea3d4f6465d6e8c9b8a190b24f2474c6f9de1b032afbae209c11f26bcd5f2a0a8b8d8a8d2008a218430f2554aafc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 343 := .of 0x72e62646463210461346431220641b1b61f12ea2e629d4cff9be15d326fdfe251ca6f361f73eef321ec3ff8a8f4e89ad4e20a414f98219432f8cad4e8a8923b478f3050463612f0463ce1504644e6364644e1ea3d4f63567ee9271ce2f198331f8b190b24f2484c8f9de1b032afc4e872e20840ef26c4d6f220a8d8a8a8d210a8b8a8a8c217c2ff2584b0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 344 := .of 0x6ae27046354530d04625453140641b1360f12ea2e629d4cff9be15d326fdfe2524a7f3604e64321d43cf8c8a820cc19fbbceece21642cf9ad4e208c11f9823ac77f080463ce19046364630f0462631304644e636463ce1e9bd3f437ee8a8208410f8b191325f2484c8f9de1b032afc4e872e20840ef26bcd5f140a8b8a8c0d0a8b8a8b2608a217c2ff258cb1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 345 := .of 0x6ae07046354531d04616431220641b1360f12ea2e629d4cff9be15d326fdfe2524a7f361f6bedf27ee821e43cf8a8208c11f89abce20a414f98218c31f8bce209c13f208410f98232c67f08046364632f0463ce1304644e6364644e1ea3d4f618f31df26f4dff368ee9209c13f8b191325f2484c8f9de1b032afc4e872e20840ef26bcd5f220a8d8a8d1d0a8b8a8b0608a218430f258cb1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 346 := .of 0x72e2304625264312a0641afb5df1f7bedf2a1cd4f9be15a322fefe2544abf26215ee8dce8215c2bf8a820d41af89abce20c418fa8a821c438fa923ac77f2230463150463ce15046164646262641e9bd3f64dee8c8c18fb22f248ccaf9de1aeb26fbae209c11f26ccd7f2a0a8d8a8c8c2208a219432f259cb3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 347 := .of 0x72e0904631f046242260641af35cf1f6bebf2a14d3f9be15a322fffe2554adf4646261ce1221444f8a8208c11f8a8a821a434fcc4e20b416fcce8923cc7bf264616463210463090463ce170464ce6464636517a2f3f26f4dff32367ee9ece8c8a8a18e31ff247cc8f9de1aeb26fc2e20ac13f26dcd9f260a8c8c1f0a8b0808a217c2ff259cb3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 348 := .of 0x988ae521d046134636463130463160641aeb5bf1f5be9f2a3cd6f9be15731ef208c14f2564aff36432536dee9215c2bf9c820ec1df8bceabce20e41cf98217c2ff8923a476f221046364630f046163150461626463631e9bd3f32aee8b8c8a8b18cb1cf2484caf9de1ad322fcae20bc15f26ecdbf160a8b130a8b8a8b8a8d1d0a8c218430f254ca9fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 351 := .of 0x72e0b04631b046353280641af35cf1f63eafa2e629ecd0f9be15a322f208c14f255caef46354ce624e63221e43ef8d820ec1df8b821742efbcafce20bc17f923cc7bf2050461631b0463630f0461610f0464ce6363646463ce651e9bd3f517ee8b8e4e8bce8b8a18e31ff246cc6f9de1aeb26fdce872e20b414f26d4d8f280a8b8b1b0a8b0a08a218430f2534a6f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 352 := .of 0x72e2304613461532c0641ae35af1f7bedf2a4cd8f9be15731efefe255caef463523b6e8216c2df8a820ec1df9ba920cc19fbcea9821c438f8923c47af22b04630f0463ce150464ce616263641e93d2f6465d6e8c9b8a18cb1cf24a4cef9de1ad322fbae209c11f26fcddf2c0a8b8d8a8d2208a219432f254ca9f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 353 := .of 0x72e2304613461532c0641ae35af1f7bedf2a4cd8f9be15731efefe255caef463523b6e8216c2df8a820ec1df9ba920cc19fbcea9821c438f8923c47af22b04630f0463ce150464ce616263641e93d2f6465d6e8c9b8a18cb1cf24a4cef9de1ad322fbae209c11f26fcddf2c0a8b8d8a8d2208a219432f2554aaf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 354 := .of 0x72e2304613461532c0641ae35af1f7bedf2a4cd8f9be15731efefe255caef463523b6e8216c2df8a820ec1df9ba920cc19fbcea9821c438f8923c47af22b04630f0463ce150464ce616263641e93d2f6465d6e8c9b8a18cb1cf24a4cef9de1ad322fbae209c11f26fcddf2c0a8b8d8a8d2208a219432f2584b0fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 355 := .of 0x72e070462531f046307046134521c0641ae35af12ea2e62a34d7f9be15731efdfe2554adf361f73eef2220442f8a8a8bce89a208410f208c11f21a434f9b8a8e4e20c418f9234c6bf264646264631f04630f04644e1704644e6364644e1e93d2f63567ee9275ceaf194329f8b18cb1cf24b4d0f9de1ad322fc4e872e20840ef2704def1c0a8c8a8d070a8b1f0a8b8c0608a218c31f25b4b6fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 356 := .of 0x6ae29046354530d04625453160641ae35af12ea2e62a34d7f9be15731efdfe2554adf3604e64321ec3ff8c8a820cc19fbbcef4e217c2ff9ad4e208c11f9823d47cf080463ce1b046364630f0462631504644e636463ce1e8bd1f437ee8a8208410f8b18d31df24b4d0f9de1ad322fc4e872e20840ef26fcddf160a8b8a8c0d0a8b8a8b2808a218c31f25bcb7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 357 := .of 0x988ae5129046354530f04635453120641adb59f1f6bebf2a74dbf9be15431afffe256cb0f46462545217430f8bce9cbfcee4ec4e9bcedce221c43f9823ec7ff2a046364636461050461636463110464ce646464ce631e8bd1f42c6e8a8c8a8a18ab18f24acd0f9de1abb1efc2e20ac13f2714e0f120a8b8a8b0f0a8b8a8b290a8d218c31f25bcb7feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 358 := .of 0x72e2504625264312c0641acb57f1f7bedf2a7cdcf9be15431afefe2574b1f26215ee8dce821742ef8a820d41af89abce20cc19fa8a821dc3bfa923d47cf2250463150463ce17046164646262641e8bd1f64dee8c8c18bb1af24bcd2f9de1abb1efbae209c11f270cdff2c0a8d8a8c8c2408a21a434f25ccb9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 359 := .of 0x72e09046321046242280641ac356f1f6bebf2a74dbf9be15431afffe2584b3f4646261ce1222c47f8a8208c11f8a8a821bc37fcc4e20bc17fcce8923f480f264616463230463090463ce190464ce646463651752e9f2734e7f32367ee9ece8c8a8a18a317f24acd0f9de1abb1efc2e20ac13f271ce1f280a8c8c210a8b0808a218c31f25ccb9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 360 := .of 0x988ae521f046134636463130463180641abb55f1f5be9f2a9cdef9be151316f208c14f2594b5f36432536dee921742ef9c820ec1df8bceabce20ec1df98219432f8923cc7bf223046364630f046163170461626463631e8bd1f32aee8b8c8a8b188b14f24b4d2f9de1aa31afcae20bc15f272ce3f180a8b130a8b8a8b8a8d1f0a8c219432f257caffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 363 := .of 0x6ae07046321046354515431240641ad358f12ea2e62a64dbf9be15431afdfe2564aff3604e36ee821f43ef820a414f89abce20ac15f98bce821bc37f9c9dce9823ec7ff040461632104631504611504644e636463ce641e8bd1f6187b0ef276ceefa6e8208410f8b18bb1af24ccd4f9de1abb1efc4e872e20840ef2714e0f240a8d8a8d8a8b210a8b0608a21a434f25d4bafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 364 := .of 0x72e2504613461532e0641ab354f1f7bedf2aace0f9be151316fefe258cb4f463523b6e8218430f8a820ec1df9ba920d41afbcea9821dc3bf8923ec7ff22d04630f0463ce170464ce616263641e83d0f6465d6e8c9b8a188b14f24d4d6f9de1aa31afbae209c11f273ce5f2e0a8b8d8a8d2408a21a434f257caff205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 365 := .of 0x72e2504613461532e0641ab354f1f7bedf2aace0f9be151316fefe258cb4f463523b6e8218430f8a820ec1df9ba920d41afbcea9821dc3bf8923ec7ff22d04630f0463ce170464ce616263641e83d0f6465d6e8c9b8a188b14f24d4d6f9de1aa31afbae209c11f273ce5f2e0a8b8d8a8d2408a21a434f2584b0f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 366 := .of 0x72e2504613461532e0641ab354f1f7bedf2aace0f9be151316fefe258cb4f463523b6e8218430f8a820ec1df9ba920d41afbcea9821dc3bf8923ec7ff22d04630f0463ce170464ce616263641e83d0f6465d6e8c9b8a188b14f24d4d6f9de1aa31afbae209c11f273ce5f2e0a8b8d8a8d2408a21a434f25b4b6fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 368 := .of 0x6ae2b046354530d04625453180641ab354f12ea2e62a94dff9be151316fdfe2584b3f3604e643220442f8c8a820cc19fbbcefce219432f9ad4e208c11f9823fc81f080463ce1d046364630f0462631704644e636463ce1e7bcff437ee8a8208410f8b189315f24e4d8f9de1aa31afc4e872e20840ef273ce5f180a8b8a8c0d0a8b8a8b2a08a219c33f25ecbdfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 369 := .of 0x988ae51270463545313046353160641aa352f1f6bebf2ad4e3f9be14e312fffe25a4b7f4646262544a9f1aa353f421a436f8b8cd20ec1dff4ebceece220440f98240c83f28046364630f04616363150464ce646464ce631e7bcff42c6e8a8c8a8a186b10f24dcd8f9de1a8b16fc2e20ac13f2754e8f160a8b8b130a8b8a8b270a8d21a434f25ecbdfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 370 := .of 0x72e2704625264312e0641a9b51f1f7bedf2adce4f9be14e312fefe25a4b7f26215ee8dce8218c31f8a820d41af89abce20d41afa8a821f43efa923fc81f2270463150463ce19046164646262641e7bcff64dee8c8c187b12f24ecdaf9de1a8b16fbae209c11f274ce7f2e0a8d8a8c8c2608a21b436f25fcbffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 371 := .of 0x72e090463230462422a0641a9350f1f6bebf2ad4e3f9be14e312fffe25b4b9f4646261ce122444af8a8208c11f8a8a821d43afcc4e20c418fcce89241c85f264616463250463090463ce1b0464ce646463651702dff2774eff32367ee9ece8c8a8a18630ff24dcd8f9de1a8b16fc2e20ac13f275ce9f2a0a8c8c230a8b0808a219c33f25fcbffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 372 := .of 0x988ae52210461346364631304631a0641a8b4ff1f5be9f2afce6f9be14b30ef208c14f25c4bbf36432536dee9218c31f9c820ec1df8bceabce20f41ef9821ac35f8923f480f225046364630f046163190461626463631e7bcff32aee8b8c8a8b184b0cf24e4daf9de1a7312fcae20bc15f276cebf1a0a8b130a8b8a8b8a8d210a8c21a434f25acb5fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 375 := .of 0x72e626463290461346431260641aa352f12ea2e62ac4e3f9be14e312fdfe2594b5f3604e36ee8220c41f820a414f89ad4e20b416f9821f43ef8cabce8a89241c85f3646463613b04611704644e636463ce641e7bcff6183b06f27acf6fa6e8208410f8b187b12f24fcdcf9de1a8b16fc4e872e20840ef2754e8f260a8d8a8a8d290a8b8a8c21b436f25fcbffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 376 := .of 0x72e270461346153300641a834ef1f7bedf2b0ce8f9be14b30efefe25bcbaf463523b6e8219c33f8a820ec1df9ba920dc1bfbcea9821f43ef89241484f22f04630f0463ce190464ce616263641e73cef6465d6e8c9b8a184b0cf2504def9de1a7312fbae209c11f277cedf300a8b8d8a8d2608a21b436f25acb5f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 377 := .of 0x72e270461346153300641a834ef1f7bedf2b0ce8f9be14b30efefe25bcbaf463523b6e8219c33f8a820ec1df9ba920dc1bfbcea9821f43ef89241484f22f04630f0463ce190464ce616263641e73cef6465d6e8c9b8a184b0cf2504def9de1a7312fbae209c11f277cedf300a8b8d8a8d2608a21b436f25b4b6f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f

instance : G 378 := .of 0x72e270461346153300641a834ef1f7bedf2b0ce8f9be14b30efefe25bcbaf463523b6e8219c33f8a820ec1df9ba920dc1bfbcea9821f43ef89241484f22f04630f0463ce190464ce616263641e73cef6465d6e8c9b8a184b0cf2504def9de1a7312fbae209c11f277cedf300a8b8d8a8d2608a21b436f25e4bcfc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 380 := .of 0x6ae2d046354530d046254531a0641a834ef12ea2e62af4e7f9be14b30efdfe25b4b9f3604e643221c45f8c8a820cc19fbbce208410f21ac35f9ad4e208c11f98242486f080463ce1f046364630f0462631904644e636463ce1e6bcdf437ee8a8208410f8b18530df2514e0f9de1a7312fc4e872e20840ef277cedf1a0a8b8a8c0d0a8b8a8b2c08a21ac35f261cc3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 381 := .of 0x72e2304636461346431320641a7b4df1f7bedf2b3cecf9be14830afefe25c4bbf463624b6e8219c33f8db20ec1df20e41cf98d4e89abce821c438f89241c85f22104631d046161190464ce6162631e6bcdf4227ccfaf188311f8c8b8a182b08f251ce2f9de1a5b0efbae209c11f279cf1f320a8d8a8a8d8a8b2208a21b436f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 382 := .of 0x72e290462526431300641a6b4bf1f7bedf2b3cecf9be14830afefe25d4bdf26215ee8dce821a434f8a820d41af89abce20dc1bfa8a8220c41fa9242486f2290463150463ce1b046164646262641e6bcdf64dee8c8c183b0af251ce2f9de1a5b0efbae209c11f278ceff300a8d8a8c8c2808a21c438f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 383 := .of 0x72e090463250462422c0641a634af1f6bebf2b34ebf9be14830afffe25e4bff4646261ce1225c4df8a8208c11f8a8a821ec3dfcc4e20cc19fcce8924448af264616463270463090463ce1d0464ce6464636516b2d5f27b4f7f32367ee9ece8c8a8a182307f250ce0f9de1a5b0efc2e20ac13f279cf1f2c0a8c8c250a8b0808a21ac35f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 384 := .of 0x988ae52230461346364631304631c0641a5b49f1f5be9f2b5ceef9be145306f208c14f25f4c1f36432536dee921a434f9c820ec1df8bceabce20fc1ff9821c438f89241c85f227046364630f0461631b0461626463631e6bcdf32aee8b8c8a8b180b04f2514e2f9de1a430afcae20bc15f27acf3f1c0a8b130a8b8a8b8a8d230a8c21b436f25dcbbfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 387 := .of 0x72e6264632b0461346431280641a734cf12ea2e62b24ebf9be14830afdfe25c4bbf3604e36ee8222444f820a414f89ad4e20bc17f98220c41f8cabce8a8924448af3646463613d04611904644e636463ce641e6bcdf617fafef27ecfefa6e8208410f8b183b0af252ce4f9de1a5b0efc4e872e20840ef2794f0f280a8d8a8a8d2b0a8b8a8c21c438f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 388 := .of 0x72e290461346153320641a5348f1f7bedf2b6cf0f9be145306fefe25ecc0f463523b6e821b436f8a820ec1df9ba920e41cfbcea98220c41f89243c89f23104630f0463ce1b0464ce616263641e63ccf6465d6e8c9b8a180b04f2534e6f9de1a430afbae209c11f27bcf5f320a8b8d8a8d2808a21c438f25dcbbf205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 389 := .of 0x72e290461346153320641a5348f1f7bedf2b6cf0f9be145306fefe25ecc0f463523b6e821b436f8a820ec1df9ba920e41cfbcea98220c41f89243c89f23104630f0463ce1b0464ce616263641e63ccf6465d6e8c9b8a180b04f2534e6f9de1a430afbae209c11f27bcf5f320a8b8d8a8d2808a21c438f25e4bcf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 390 := .of 0x72e290461346153320641a5348f1f7bedf2b6cf0f9be145306fefe25ecc0f463523b6e821b436f8a820ec1df9ba920e41cfbcea98220c41f89243c89f23104630f0463ce1b0464ce616263641e63ccf6465d6e8c9b8a180b04f2534e6f9de1a430afbae209c11f27bcf5f320a8b8d8a8d2808a21c438f2614c2fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 392 := .of 0x6ae2f046354530d046254531c0641a5348f12ea2e62b54eff9be145306fdfe25e4bff3604e643223448f8c8a820cc19fbbce208c11f21c438f9ad4e208c11f98244c8bf080463ce21046364630f0462631b04644e636463ce1e5bcbf437ee8a8208410f8b181305f2544e8f9de1a430afc4e872e20840ef27bcf5f1c0a8b8a8c0d0a8b8a8b2e08a21bc37f264cc9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 393 := .of 0x72e3504636431260641a5b49f1f53e8fb2e62b24e9f9be145306f209c16f25fcc2f3643164614e58ee8220c41fbd820a414f89abce20b416f223c47f8e4e89247490f26464612b04630f04616113046162636264644e64651e6bcdf6196e8f4e8a8d8a8b180303f2504e0f9de1a430aff4e862e20c416f27acf3f260a8d8a8b3408a21c438f25e4bcf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 394 := .of 0x72e2b0462526431320641a3b45f1f7bedf2b9cf4f9be142302fefe2604c3f26215ee8dce821bc37f8a820d41af89abce20e41cfa8a8222444fa9244c8bf22b0463150463ce1d046164646262641e5bcbf64dee8c8c17fb02f254ceaf9de1a2b06fbae209c11f27ccf7f320a8d8a8c8c2a08a21d43af265ccbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 395 := .of 0x72e090463270462422e0641a3344f1f6bebf2b94f3f9be142302fffe2614c5f4646261ce1227450f8a8208c11f8a8a8220440fcc4e20d41afcce89246c8ff264616463290463090463ce1f0464ce646463651662cbf27f4fff32367ee9ece8c8a8a17e2fff253ce8f9de1a2b06fc2e20ac13f27dcf9f2e0a8c8c270a8b0808a21bc37f265ccbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 396 := .of 0x988ae52250461346364631304631e0641a2b43f1f5be9f2bbcf6f9be13f2fef208c14f2624c7f36432536dee921bc37f9c820ec1df8bceabce210420f9821dc3bf8924448af229046364630f0461631d0461626463631e5bcbf32aee8b8c8a8b17cafcf2544eaf9de1a1302fcae20bc15f27ecfbf1e0a8b130a8b8a8b8a8d250a8c21c438f260cc1fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 399 := .of 0x72e6264632d04613464312a0641a4346f12ea2e62b84f3f9be142302fdfe25f4c1f3604e36ee8223c47f820a414f89ad4e20c418f98222444f8cabce8a89246c8ff3646463613f04611b04644e636463ce641e5bcbf617baf6f282d06fa6e8208410f8b17fb02f255cecf9de1a2b06fc4e872e20840ef27d4f8f2a0a8d8a8a8d2d0a8b8a8c21d43af265ccbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 400 := .of 0x72e35046134630904631e064199b31f12e6c3ee3e2b74f1f9be142302f06e209c15f266ccff36432524e6221444f9a9c8209c13f8bcea920cc19f22544af8cce89247c91f2646133046309046363ce1704616264626263651e5bcbf6296e8e4e8c8a8b1792f4f1f5bedf263d07f9de1a2b06fd4e2be4be820840ef28750cf1e0a8b090a8b8a8d3408a21cc39f260cc1fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 401 := .of 0x72e2904635205046134632e0641a2342f1f7bedf2bccf8f9be13f2fefefe261cc6f26215ee8dce821d43af820a414f8bce89adce20dc1bfa8b8220c41fd924548cf227046364620904630904611f046164646262641e53caf617baf6f282d06fe6e8c8c17dafef2564eef9de1a1302fbae209c11f27ecfbf2e0a8b8a8d050a8c8b2808a21dc3bf2674cefe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 402 := .of 0x9213426f8ae6229046164646313046354531a0641a033ef1f5be9f2becfaf9be13c2faf208c14f264cccf46461432bee821ac35f8bce8c820ec1df9d4e89b220c41f208410f924dc9df22f04630f0461636463190464ce64040631e53caf32aee8b8d8a8a17aaf8f255ceef9de19fafefcae20bc15f280cfff1a0a8b8a8b130a8b8a8a8d290a8c21cc39f2624c4fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 404 := .of 0x6ae31046354530d046254531e0641a2342f12ea2e62bb4f7f9be13f2fefdfe2614c5f3604e643224c4bf8c8a820cc19fbbce209412f21dc3bf9ad4e208c11f98247490f080463ce23046364630f0462631d04644e636463ce1e4bc9f437ee8a8208410f8b17d2fdf2574f0f9de1a1302fc4e872e20840ef27fcfdf1e0a8b8a8c0d0a8b8a8b3008a21cc39f267ccffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 405 := .of 0x988ae5131046354530f046354531a0641a1b41f1f6bebf2bf4fbf9be13c2fafffe262cc8f4646254521d43cf8bce9cb20bc17f208410fc9bdce226c4df98248c93f30046262630b0461636463190464ce646464ce631e4bc9f42c6e8a8c8a8a17aaf8f256cf0f9de19fafefc2e20ac13f281500f1a0a8b8a8b0f0a8b8a8b310a8d21cc39f267ccffeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 406 := .of 0x72e2d0462526431340641a0b3ff1f7bedf2bfcfcf9be13c2fafefe2634c9f26215ee8dce821d43af8a820d41af89abce20ec1dfa8a8223c47fa9247490f22d0463150463ce1f046164646262641e4bc9f64dee8c8c17bafaf257cf2f9de19fafefbae209c11f280cfff340a8d8a8c8c2c08a21e43cf268cd1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 407 := .of 0x72e09046329046242300641a033ef1f6bebf2bf4fbf9be13c2fafffe2644cbf4646261ce1228c53f8a8208c11f8a8a8221c43fcc4e20dc1bfcce89249494f2646164632b0463090463ce210464ce646463651612c1f283507f32367ee9ece8c8a8a17a2f7f256cf0f9de19fafefc2e20ac13f281d01f300a8c8c290a8b0808a21cc39f268cd1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 408 := .of 0x988ae52270461346364631304632006419fb3df1f5be9f2c1cfef9be1392f6f208c14f2654cdf36432536dee921d43af9c820ec1df8bceabce210c21f9821f43ef89246c8ff22b046364630f0461631f0461626463631e4bc9f32aee8b8c8a8b178af4f2574f2f9de19e2fafcae20bc15f282d03f200a8b130a8b8a8b8a8d270a8c21d43af263cc7fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 411 := .of 0x72e6264632f04613464312c0641a1340f12ea2e62be4fbf9be13c2fafdfe2624c7f3604e36ee822544af820a414f89ad4e20cc19f98223c47f8cabce8a89249494f3646463614104611d04644e636463ce641e4bc9f6177aeef286d0efa6e8208410f8b17bafaf258cf4f9de19fafefc4e872e20840ef281500f2c0a8d8a8a8d2f0a8b8a8c21e43cf268cd1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 412 := .of 0x72e37046134630f04631a064196b2bf12e6c3ee3e2bd4f9f9be13c2faf06e209c15f269cd5f36432524e6222446f9c9d8208c11f8bcea920d41af226c4df8cce8924a496f2646135046307046161631904616264626263651e4bc9f6296e8e4e8c8a8b1752ecf1f5bedf266d0ff9de19fafefd4e2be4be820840ef28b514f1a0a8b0f0a8b8a8d3608a21dc3bf263cc7fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 413 := .of 0x72e2b04635205046134633006419f33cf1f7bedf2c2d00f9be1392f6fefe264cccf26215ee8dce821ec3df820a414f8bce89adce20e41cfa8b8222444fd9247c91f2290463646209046309046121046164646262641e43c8f6177aeef286d0efe6e8c8c179af6f2594f6f9de19e2fafbae209c11f282d03f300a8b8a8d050a8c8b2a08a21ec3df26a4d4fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 414 := .of 0x9213c27f8ae622b046164646313046354531c06419d338f1f5be9f2c4d02f9be1362f2f208c14f267cd2f46461432bee821c438f8bce8c820ec1df9d4e89b222444f208c11f92504a2f23104630f04616364631b0464ce64040631e43c8f32aee8b8d8a8a176af0f258cf6f9de19caf6fcae20bc15f284d07f1c0a8b8a8b130a8b8a8a8d2b0a8c21dc3bf2654cafbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 416 := .of 0x6ae33046354530d046254532006419f33cf12ea2e62c14fff9be1392f6fdfe2644cbf3604e64322644ef8c8a820cc19fbbce209c13f21f43ef9ad4e208c11f98249c95f080463ce25046364630f0462631f04644e636463ce1e3bc7f437ee8a8208410f8b1792f5f25a4f8f9de19e2fafc4e872e20840ef283d05f200a8b8a8c0d0a8b8a8b3208a21dc3bf26acd5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 417 := .of 0x6ae070463545329046134612e06419f33cf12ea2e62c14fff9be1392f6fdfe2644cbf361f6bedf27ee822744ef8a8208c11f89abce20dc1bf98221c43f8bce20c418f208410f9823ec7ff08046364633b0463ce1f04644e6364644e1e43c8f61772edf28750ff368ee9209c13f8b1792f5f25a4f8f9de19e2fafc4e872e20840ef283d05f2e0a8d8a8d290a8b8a8b0608a21e43cf26acd5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 418 := .of 0x72e390463090461346320064195328f12e6c3ee3e2c04fdf9be1392f6f06e209c15f26b4d8f3643251ce6224c4bf9a9b8c89a209c13f20a414f228450f8cce8924ec9ff264613104630d0462644e1b04616264626264651e43c8f528ee8ece8c8a8b1732e8f1f5bedf268513f9de19e2fafd4e2be4be820840ef28d518f200a8b8a8d090a8b3808a21e43cf2654cafdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 419 := .of 0x72e0904632b0462423206419d338f1f6bebf2c5503f9be1362f2fffe2674d1f4646261ce122a456f8a8208c11f8a8a8223446fcc4e20e41cfcce8924bc99f2646164632d0463090463ce230464ce6464636515c2b7f28750ff32367ee9ece8c8a8a1762eff259cf8f9de19caf6fc2e20ac13f285d09f320a8c8c2b0a8b0808a21dc3bf26bcd7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 420 := .of 0x988ae52290461346364631304632206419cb37f1f5be9f2c7d06f9be1332eef208c14f2684d3f36432536dee921ec3df9c820ec1df8bceabce211422f98220c41f89249494f22d046364630f046163210461626463631e3bc7f32aee8b8c8a8b174aecf25a4faf9de19b2f2fcae20bc15f286d0bf220a8b130a8b8a8b8a8d290a8c21e43cf266ccdfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f

instance : G 423 := .of 0x72e6264633104613464312e06419e33af12ea2e62c4503f9be1362f2fdfe2654cdf3604e36ee8226c4df820a414f89ad4e20d41af9822544af8cabce8a8924bc99f3646463614304611f04644e636463ce641e3bc7f6173ae6f28ad16fa6e8208410f8b177af2f25bcfcf9de19caf6fc4e872e20840ef285508f2e0a8d8a8a8d310a8b8a8c21f43ef26bcd7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 424 := .of 0x72e39046134630b046320064193b25f12e6c3ee3e2c3501f9be1362f2f06e209c15f26ccdbf36432524e6221444f9cce9b820a414f8bcea920dc1bf228450f8cce8924cc9bf264613704630904626264611704616264626263651e3bc7f6296e8e4e8c8a8b1712e4f1f5bedf269d17f9de19caf6fd4e2be4be820840ef28f51cf200a8b0b0a8b8a8d3808a21ec3df266ccdfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 425 := .of 0x72e2d04635205046134633206419c336f1f7bedf2c8d08f9be1332eefefe267cd2f26215ee8dce8220440f820a414f8bce89adce20ec1dfa8b8223c47fd924a496f22b0463646209046309046123046164646262641e33c6f6173ae6f28ad16fe6e8c8c175aeef25c4fef9de19b2f2fbae209c11f286d0bf320a8b8a8d050a8c8b2c08a21fc3ff26d4dafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 426 := .of 0x988ae512f046354533806419cb37f1f63eafa2e62c5d04f9be1332eef208c14f2684d3f46354ce624e3226c4ff8a8211c23f8bcea220c41fad20fc1ffc9824bc99f461612704636463130463ce1d0464ce6363646463ce651e33c6f63659ee8e4e9bce8b8a1742ebf25a4faf9de19b2f2fdce872e20b414f28750cf380a8b8a8b2f0a8d21e43cf265ccbfe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 428 := .of 0x6ae35046354530d046254532206419c336f12ea2e62c7507f9be1332eefdfe2674d1f3604e643227c51f8c8a820cc19fbbce20a414f220c41f9ad4e208c11f9824c49af080463ce27046364630f0462632104644e636463ce1e2bc5f437ee8a8208410f8b1752edf25d500f9de19b2f2fc4e872e20840ef287d0df220a8b8a8c0d0a8b8a8b3408a21ec3df26dcdbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 430 := .of 0x72e35046243530f046354531e06419bb35f1f5be9f2cad0af9be1302eaf208c14f2694d5f040464ce396e8220440f8c8bc20d41af209412fb9bdcea9228c51f8924d49cf23104626463630d046262631d0464ce6462646363641e33c6f62cee8bce0408a172ae8f25bcfef9de199aeefcae20bc15f288d0ff1e0a8b8a8b0f0a8b8b8c3408a21fc3ff26ecddfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 431 := .of 0x72e3104613464310f04632606419bb35f1f7bedf2cbd0cf9be1302eafefe2684d3f463624b6e8221442f89b20e41cf20fc1ff98d4e89ac8224448f8924c49af22b04611b0464ce230464ce616263641e2bc5f61712e1f28cd1afd6e8c8b8a1732e9f25dd02f9de199aeefbae209c11f289510f260a8b0f0a8d8a8a8d3008a21fc3ff26ecddfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 432 := .of 0x988ae522b04613463646313046324064199b31f1f5be9f2cdd0ef9be12d2e6f208c14f26b4d9f36432536dee9220440f9c820ec1df8bceabce211c23f98222444f8924bc99f22f046364630f046163230461626463631e2bc5f32aee8b8c8a8b170ae4f25d502f9de1982eafcae20bc15f28ad13f240a8b130a8b8a8b8a8d2b0a8c21f43ef269cd3fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 435 := .of 0x72e0b0463290463533606419a332f1f63eafa2e62c8d08f9be1302eaf208c14f26acd8f46354ce624e632228c53f8d820ec1df8b8221c43fbcafce20f41ef924e49ef205046163290463630f0461611d0464ce6363646463ce651e2bc5f517ee8b8e4e8bce8b8a1722e7f25bcfef9de199aeefdce872e20b414f289510f360a8b8b290a8b0a08a21f43ef2684d0f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 436 := .of 0x72e2d046364613464313a06419a332f1f7bedf2ced10f9be12d2e6fefe269cd6f463624b6e8221442f8ab20ec1df210420f98d4e89abce8223c47f8924d49cf22b04631d0463ce230464ce616263641e23c4f63cee8c8b8a1712e5f25f506f9de1982eafbae209c11f28b514f3a0a8d8a8a8d8a8b2c08a220440f2704e0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 437 := .of 0x72e2d046364613464313a06419a332f1f7bedf2ced10f9be12d2e6fefe269cd6f463624b6e8221442f8ab20ec1df210420f98d4e89abce8223c47f8924d49cf22b04631d0463ce230464ce616263641e23c4f616f2ddf28ed1efd6e8c8b8a1712e5f25f506f9de1982eafbae209c11f28b514f3a0a8d8a8a8d8a8b2c08a220440f2704e0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 438 := .of 0x9214c29f8ae622f046164646313046354532006419732cf1f5be9f2d0d12f9be12a2e2f208c14f26dcdef46461432bee821f43ef8bce8c820ec1df9d4e89b22544af209c13f92554acf23504630f04616364631f0464ce64040631e23c4f32aee8b8d8a8a16eae0f25ed06f9de196ae6fcae20bc15f28cd17f200a8b8a8b130a8b8a8a8d2f0a8c21fc3ff26b4d6fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 440 := .of 0x6ae37046354530d0462545324064199330f12ea2e62cd50ff9be12d2e6fdfe26a4d7f3604e643229454f8c8a820cc19fbbce20ac15f222444f9ad4e208c11f9824ec9ff080463ce29046364630f0462632304644e636463ce1e1bc3f437ee8a8208410f8b1712e5f260508f9de1982eafc4e872e20840ef28bd15f240a8b8a8c0d0a8b8a8b3608a21fc3ff270ce1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 442 := .of 0x72e3504613464310d046326064190b1ff42e6a3ee3e2cc50df9be12d2e6f06e208c13f26fce1f3644e434e6eee9221442f8ca20cc19f20f41ef98d4e89a22544af8cce8924ec9ff26461470463612104644e62626363651e23c4f6396e8d4e8c4e8b16bad9f1f6beff26e523f9de1982eafd4e2be6be8d2e294d27f260a8b0d0a8d8a8a8d3408a220c41f26b4d6fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 443 := .of 0x72e3304613464310f046328064198b2ff1f7bedf2d1d14f9be12a2e2fefe26b4d9f463624b6e8222c45f89b20e41cf210420f98d4e89ac8225c4bf8924ec9ff22d04611b0464ce250464ce616263641e1bc3f616d2d9f290d22fd6e8c8b8a16f2e1f260d0af9de196ae6fbae209c11f28d518f280a8b0f0a8d8a8a8d3208a220c41f271ce3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 444 := .of 0x988ae522d04613463646313046326064196b2bf1f5be9f2d3d16f9be1272def208c14f26e4dff36432536dee9221c43f9c820ec1df8bceabce212424f98223c47f8924e49ef231046364630f046163250461626463631e1bc3f32aee8b8c8a8b16cadcf26050af9de1952e2fcae20bc15f28ed1bf260a8b130a8b8a8b8a8d2d0a8c220440f26ccd9fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 447 := .of 0x6ae0704632f0463545154313206419832ef12ea2e62d0513f9be12a2e2fdfe26b4d9f3604e36ee8229c53f820a414f89abce20e41cf98bce822644cf9c9dce982504a2f040461632f04631504612304644e636463ce641e1bc3f616bad6f292d26fa6e8208410f8b16fae2f261d0cf9de196ae6fc4e872e20840ef28d518f320a8d8a8d8a8b2f0a8b0608a221442f2724e4fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 448 := .of 0x72e2f046364613464313c06419732cf1f7bedf2d4d18f9be1272defefe26ccdcf463624b6e8222c45f8ab20ec1df210c21f98d4e89abce822544af8924fca1f22d04631d0463ce250464ce616263641e13c2f63cee8c8b8a16d2ddf26250ef9de1952e2fbae209c11f28f51cf3c0a8d8a8a8d8a8b2e08a221442f2734e6fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 449 := .of 0x72e2f046364613464313c06419732cf1f7bedf2d4d18f9be1272defefe26ccdcf463624b6e8222c45f8ab20ec1df210c21f98d4e89abce822544af8924fca1f22d04631d0463ce250464ce616263641e13c2f616b2d5f292d26fd6e8c8b8a16d2ddf26250ef9de1952e2fbae209c11f28f51cf3c0a8d8a8a8d8a8b2e08a221442f2734e6fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 450 := .of 0x921542af8ae62310461646463130463545322064194326f1f5be9f2d6d1af9be1242daf208c14f270ce4f46461432bee8220c41f8bce8c820ec1df9d4e89b226c4df20a414f9257cb1f23704630f0461636463210464ce64040631e13c2f32aee8b8d8a8a16aad8f261d0ef9de193adefcae20bc15f290d1ff220a8b8a8b130a8b8a8a8d310a8c220c41f26e4dcfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 454 := .of 0x72e3504613464311104632606418db19f22e6c3ee3e2d2515f9be1272def06e208c13f272ce7f36464624e5229454f8bc20ec1df210420f98d4e89a22544af8cce89250ca3f26461490462622304644e63ce6263651e13c2f6296e8e4e8a8a8b1672d0f1f6beff27152bf9de1952e2fd4e2be4be8f2e299530f260a8b110a8d8a8a8d3408a221442f26e4dcfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 455 := .of 0x72e0904633104624238064194326f1f6bebf2d751bf9be1242dafffe2704e3f4646261ce122ec5ff8a8208c11f8a8a8227c4ffcc4e20fc1ffcce892534a8f264616463330463090463ce290464ce6464636514d299f293527f32367ee9ece8c8a8a16a2d7f262d10f9de193adefc2e20ac13f291d21f380a8c8c310a8b0808a220c41f274ce9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 456 := .of 0x988ae522f04613463646313046328064193b25f1f5be9f2d9d1ef9be1212d6f208c14f2714e5f36432536dee9223446f9c820ec1df8bceabce212c25f9822544af89250ca3f233046364630f046163270461626463631e0bc1f32aee8b8c8a8b168ad4f263512f9de1922dafcae20bc15f292d23f280a8b130a8b8a8b8a8d2f0a8c221442f26fcdffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 459 := .of 0x6ae0704633104635451543134064195328f12ea2e62d651bf9be1242dafdfe26e4dff3604e36ee822b456f820a414f89abce20ec1df98bce8227c4ff9c9dce98252ca7f040461633104631504612504644e636463ce641e0bc1f6167acef296d2efa6e8208410f8b16badaf264d14f9de193adefc4e872e20840ef291520f340a8d8a8d8a8b310a8b0608a222444f2754eafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 460 := .of 0x72e3f046243423406418b314f1ae6bbee3e2d5519f9be1242daf06e209c15f2754ecf3545361ce522a456f8da208c11f9a9b20ec1dfa822cc59f9cce892544aaf2646139046363090461612304616261646363651e0bc1f6296e8ece8b8a8b1652ccf1f5bedf272d2ff9de193adefd4e2be53e8fae29b534f340a8c8b8c3e08a221c43f26fcdffdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 461 := .of 0x72e33046352050461346338064193324f1f7bedf2dad20f9be1212d6fefe270ce4f26215ee8dce8224c49f820a414f8bce89adce210420fa8b8228450fd9251ca5f2310463646209046309046129046164646262641e03c0f6167acef296d2efe6e8c8c169ad6f265516f9de1922dafbae209c11f292d23f380a8b8a8d050a8c8b3208a222c45f2764ecfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 462 := .of 0x6ae6463545333046154530d046328064193324f1f6bebf2da51ff9be1212d6fffe2714e5f4646261ce2c6e8227c4ff8b820bc17f8bcec920fc1ff229452f9bce20ec1dfbce98246c8ff4646364633904630b046262250464ce646463646363651e0bc1f6296e8ece8c8a8a168ad4f264514f9de1922dafc2e20ac13f293524f280a8b0d0a8b8a8d330a8b8a8b8a223c47f2714e2fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 466 := .of 0x72e3704613464310f04632a06418ab13f2ae6bbee3e2d851df9be1212d6f06e208c13f275cedf36241ce6fee9223446f8ca20e41cf210c21f98d4e89a226c4df8cce892534a8f264614b0463612504644e64ce646363651e03c0f6396e8ece8c8b163ac9f1f6beff274533f9de1922dafd4e2be53e8eae29cd37f2a0a8b0f0a8d8a8a8d3608a222c45f2714e2fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f

instance : G 106 := .of 0x72e050463631e8bcef61e6224c2ef9be1d53c6faee208412f211424f362524e6465eea20fc1ffa98b8a8d8920c41af2644e62ce644e63ce646516296e8a8e4e8c8b1e5bcdf1f73f0f20fc2ef9de1ec3cafcce8b9e21fc3cfb8b0408ac4e216c2dfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 109 := .of 0x6ae646462040641ea3d2f12ea2e6228433f9be1d23c2fdfe219435f1f5bebf165218431f1ee3ddf9c9bce050a8d4e9820c41af0604604e4ce651544e666e98920ac15f1debc0f20dc2cf9de1eabc6fc4e872e20840ef21e43af040a8c8a8ad21e43cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 112 := .of 0x6ae63646462531e73cbf61e6227c32f9be1d23c2faee208412f212c27f352624e6465eeb20fc1ff9b8a8a8c8b9820cc1bf463644e6463ce644e63ce646516296e8a8e4e8c8b1e3bc9f1f73f0f211432f9de1eabc6fcce8b9e221c40fb8c8a8a8bd4e218c31fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 115 := .of 0x72e646363646463641e8bcff12ea2e622b437f9be1cf3befdfe219435f1f5bebf564219c34f1eebdef9c4e8b9a9c8b8c8920dc1df26363644e63ce6544e454544e666e98920ac15f1dcbbcf20f430f9de1e93c2fc4e872e20840ef22043efa8b8a8a8b8b8abce21f43efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 117 := .of 0x72e62646364634ce11e9bd1f1f7bedf22fc3cf9be1cc3bafefe21a437f36462496e8c8c4eb89b8c8b8c8a8920dc1df3646262636362124e53642224c4af1e03c1f8c8a8b1dabb8f20fc32f9de1e7bbefbae209c11f222442fd9b8a8b8a8cc4e220c41fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 118 := .of 0x6ae070463511e5bc8f61e622ac36f9be1cf3befaee208412f21442af362524e64666ea20f41efa98b8c8a8c4e9820e41ef46463ce636403044e63ce644ce54549ee8a8e4e9c8b1e13c4f1f73f0f212c36f9de1e93c2fcce8b9e224445fd8b0608ad4e21a434fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 119 := .of 0x72e626464626463621e53c7f22b434f9be1cf3bef2ceb5e95e6208412f215c2df1f6bedf545209414f8d9a9b8a8a8d4e8a8920e41ef3070464ce6361634e44e344ee8a8209c13f1e0bc3f1f73f0f86de4de21bc46f9de1e93c2fd9e223443fc8b8a8c8a8a8cd4e219432f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 120 := .of 0x988ae52646463646253641e6bcbf1f7bedf232c40f9be1c93b6fefe21d43df4636214ee8fce8bce8b8a8bcebc4ea920f420f2646364646362ce63623ce4ce3c6e8c8b8a1d93b5f211436f9de1e63bafbae209c11f223444fa8b8c8a8b8a8a8cd4e21b436fe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 121 := .of 0x6ae050463646364641e73ccf12ea2e622e43bf9be1cc3bafdfe21c43bf1f63ecf36321ac36f1ed3dbf9c4e8a8b9c8c8c4e9820f420f464616362624e653ce454524e68ee98920a414f1dabb8f210c34f9de1e7bbefc4e872e20840ef222442fa8a8b8a8b0408ac4e221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 122 := .of 0x988ae516464635452631e73ccf1f6bebf23243ff9be1c93b6fffe21b439f36364646ceec98bce8a8c89ad4e9820ec1ff040464ce646363ce634e636444e62cee8a8a8b8b1d8bb4f210434f9de1e63bafc2e20ac13f223444fb8c8a8b8a8a8ddce21ac35fe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 123 := .of 0x988ae51646463545363541e7bcdf1f7bedf232c40f9be1c93b6fefe21bc3af364625216c2ef1ecbdaf9c4eb98b9bcead4e9820ec1ff0404636463634e64ce62633ce43c6e8c8a8b1d93b5f211436f9de1e63bafbae209c11f223444fa8b8b8a8b8a8a8ddce221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 124 := .of 0x988ae516464635452631e73ccf1f6bebf23243ff9be1c93b6fffe21b439f36364646ceec98bce8a8c89ad4e9820ec1ff040464ce646363ce634e636444e62cee8a8a8b8b1d8bb4f210434f9de1e63bafc2e20ac13f223444fb8c8a8b8a8a8ddce221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 125 := .of 0x988ae516464635452631e73ccf1f6bebf23243ff9be1c93b6fffe21b439f36364646ceec98bce8a8c89ad4e9820ec1ff040464ce646363ce634e636444e61d6bacf226c4efd6e8a8a8b8b1d8bb4f210434f9de1e63bafc2e20ac13f223444fb8c8a8b8a8a8ddce221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 126 := .of 0x988ae51646462545254521e63caf1f7bedf235c44f9be1c63b2fefe21dc3ef354525bee8bce9a9c9a9c9a9c4e9820f420f46462646264626164ce62633ce43c6e8c8a8b1d73b1f212c3af9de1e4bb6fbae209c11f225448fc8a8c8a8c8a8a8de4e21cc39fe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 127 := .of 0x72e646264626362621e4bc7f12ea2e623143ff9be1c93b6fdfe21a437f3604e67eea20bc17f8a8a8b8b8a8c8a8a8920f420f4ce646264636463644e632432ce56596e8208410f9b1d93b5f212438f9de1e63bafc4e872e20840ef223c45fc8c8b9c8a8c8ad4e222444feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 128 := .of 0x988ae51646463545363631e5bc9f1f6bebf235443f9be1c63b2fffe21cc3cf36364646ceecbce8b8b8c89bd4e9820fc21f040464ce636364ce63634e6344e4562cee8a8a8b8b1d6bb0f211c38f9de1e4bb6fc2e20ac13f225448fb9b8b8a8b8a8a8ddce21c438fe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 129 := .of 0x72e64636431646462431e63caf1f7bedf235c44f9be1c63b2fefe21d43df3646246ee8e4e8bceba8c9c89cbce8c8920ec1ff263050461646364ce6244e3ce542228c52f1dc3b9f8c8a8b1d6bb0f212c3af9de1e4bb6fbae209c11f225c49fb9c8a8a8d8a8b8adce223c47fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 130 := .of 0x988ae51646463545363631e5bc9f1f6bebf235443f9be1c63b2fffe21cc3cf36364646ceecbce8b8b8c89bd4e9820fc21f040464ce636364ce63634e6344e4562cee8a8a8b8b1d6bb0f211c38f9de1e4bb6fc2e20ac13f225448fb9b8b8a8b8a8a8ddce222c45fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 131 := .of 0x988ae51646463545363631e5bc9f1f6bebf235443f9be1c63b2fffe21cc3cf36364646ceecbce8b8b8c89bd4e9820fc21f040464ce636364ce63634e6344e4561d4ba8f228c52fd6e8a8a8b8b1d6bb0f211c38f9de1e4bb6fc2e20ac13f225448fb9b8b8a8b8a8a8ddce222c45fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 132 := .of 0x72e0904636364321e5bc9f1f7bedf235c44f9be1c63b2fefe21dc3ef36462434e6208c13f9c4e8bceb98b9d8cce89211c25f26461626164646264ce626334e327ee8d4e8c8a8b1d6bb0f212c3af9de1e4bb6fbae209c11f225c49fc8a8b8b0808ae4e220c41fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 133 := .of 0x6ae07046364646364641e43c6f12ea2e6234443f9be1c63b2fdfe21f441f1f63ecf36321dc3cf1ea3d5f9c4e8a8b9d8b8f4e98212426f06040502624e652ce454524e68ee98920a414f1d6bb0f213c3cf9de1e4bb6fc4e872e20840ef22644afa8a8b8a8a8b0608ad4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 134 := .of 0x988ae520504636432531e03bdf231438f9be1c33aefc6e20bc19f219c35f46364625454ee8209c13f9c4ecb989bce8dce89211424f26464636462644e636264623ce4ce1c6e8a8c8a8b8a1dabb7f1f3be9f217443f9de1e33b2f20bc14f22cc56fb8c8a8b050a8ce4e21dc3bfcfe95e202c09f7be1fabeefd8c4e879ed4e9beb9e65e141e95e200c05f06e56ece20b415f
instance : G 135 := .of 0x988ae520504630a0641e3bc5f1f7bedf238c48f9be1c33aefefe220443f46362121a435f1eabd6f8bce8208c11f8c8db921442af261630704624e63626324e43c6e8c8b8a1d53adf21443ef9de1e33b2fbae209c11f22744cf0a0a8b050a8ce4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 136 := .of 0x72e0904636364621e43c6f02ea2e6233c42f9be1c63b2fefe21fc42f464ce324e346209c15f9cce8bce8b9c4e8a8da9213428f263ce646363646463ce64ce63ce64654ce63629ee8a8e4e8bce8a1d6bb0f212c3af9de1e4bb6fcce872e209410f225c49fc8a8b9b0808aece21e43cfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 137 := .of 0x9c8ae6164636353646463521e33c4f1f7bedf238c48f9be1c33aefefe21f441f46364624e4208412f8cce8bcd4e8b8b8bce98212c27f46405036464636461634e1d1ba2f229c54f35327ee8e4e8a8b8a1d4bacf21443ef9de1e33b2fbae209c11f227c4dfc9b8a8a050b8a8de4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 138 := .of 0x72e630704613463621e3bc5f1f7bedf238c48f9be1c33aefefe21fc42f36462434e5208c13f8c4e9b8bceb98dceba8b89212426f3644e09046364626229453f1d33a5f626334e327ee8d4e8c8a8b1d4bacf21443ef9de1e33b2fbae209c11f227c4dfc8b8a8d070a8bfce21ec3df20340bf8de972e205c05fd4e8a2eebbeb9e2ae6ae6c7e6de45666ec20ac14f
instance : G 139 := .of 0x9cce8ae626464630504635364641e33c4f12ea2e6237447f9be1c33aefdfe220443f361f73eef4ce208c13f8c4e8a8b8b8dce8c4ea921442af264636464626361f7beff643ce44e363567ee922dc5af1dc3b9f8b1d4bacf215440f9de1e33b2fc4e872e20840ef22844efa8a8b9b050a8b8a8a8cd4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 140 := .of 0x364636464626464621ed3d8f9ddce98abce8a8a8b8b97ae63126254520504621e43c6f1f6bebf23b44bf9be1c03aafffe220443f35364646ceebbce213428f263634e63643ce62cee8a8a8b8b1d2ba8f214c40f9de1e1baefc2e20ac13f229450fc050a8c8a8c8cdbd4e21fc3ffe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 141 := .of 0x72e6362642341646462631e33c4f1f7bedf23bc4cf9be1c03aafefe220443f3646246ee8d4e8cceba8d4ed98b9bce8a8b89210c23f36364646309046362622a455f1d23a3f63ce34e43c6e8c8a8b1d33a9f215c42f9de1e1baefbae209c11f229450fb8c8a8a8d8b8a8c8b208410f226c4dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 142 := .of 0x72e6464624354316464631e53c8f1f7bedf238c48f9be1c33aefefe21e43ff36462634e6208c13fccce8c4ec98bce8b9a9d89211424f26264630704626264ce6263636534e6296e8d4e8c8a8b1d4bacf21443ef9de1e33b2fbae209c11f227c4dfb8a8a8d8a8b8c8a8a208410f221443fafeabeb2e65e4ce5ae208c0ffece88ae42eb5e63e47ee64666e46c4e20b415f
instance : G 143 := .of 0x72e6362642341646462631e33c4f1f7bedf23bc4cf9be1c03aafefe220443f3646246ee8d4e8cceba8d4ed98b9bce8a8b89210c23f3636464630904636264ce63ce641ccb98f22e45df63d6e8c8a8b1d33a9f215c42f9de1e1baefbae209c11f229450fb8c8a8a8d8b8a8c8b208410f226c4dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 144 := .of 0x988ae520704636431040641e33c4f1f7bedf23bc4cf9be1c03aafefe220c44f46352634e5209414f8fcea9abcecdce8a8921442af44e646463090463ce63622f45ff1ce39bf24e32367ee9d4e8c8b8a1d23a7f215c42f9de1e1baefbae209c11f22a452f040a8d8a8b070a8cf4e21f43ef20340bf8de972e205c05fd4e8a2eebbeb9e2ae6ae6c7e6de45666ec20ac14f
instance : G 145 := .of 0x988ae516464630d04631e1bc1f12ea2e623a44bf9be1c03aafdfe221c46f1f5bebf561208c13f8cce8a8a8cce8c4e9d4e98215c2df04046364616462ce61651ce454544e522cc5af1d23a5f98920ac15f1d23a7f216c44f9de1e1baefc4e872e20840ef22ac53fb0d0a8b8a8a8ddce225c4bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 146 := .of 0x988ae51070463646354521e2bc3f1f6bebf23b44bf9be1c03aafffe221c46f4646254534e5208c13f8d4e9bce9bcebdce9c98214c2bf46164646364636464616164ce63632ce51cf39df22dc5cf96e8d4e8a8c8a8a1d23a7f214c40f9de1e1baefc2e20ac13f229c51fc8a8b8a8b070a8dfce21f43ef20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 147 := .of 0x988ae520504630e0641e0bbff1f7bedf23ec50f9be1bd3a6fefe223449f463621c6e8bce8a8a8208c11f8dceb9217430f2646463070461f73eef636214e3246c6e922bc56f1d7bb0f8b8a1d03a3f217446f9de1e03aafbae209c11f22c456f0e0a8b050a8ce4e22744efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 148 := .of 0x72e050463536462521debbaf23243af9be1c33aef04edde8de5a6e820e41cf21c43af46353ce22ce644e620ec1ffac4e8a8a8c9bab9cceb9211c25f264626362646364ce6362ce63646264623ce619ee8c4e8dce8cce8b8a1d9bb5f1f23e4f656e975e25e22445bf9de1e33b2f20ac12f22cc56fc8c8a8b8b0408a208410f21fc3ffbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 149 := .of 0x988ae520504630e0641e0bbff1f7bedf23ec50f9be1bd3a6fefe223449f46354524e4209414f820e41cf8b9a9da9217430f2644e620b0463ce644e1cbb96f22d45bf32367ee9e4e8a8b8a1d03a3f217446f9de1e03aafbae209c11f22c456f0e0a8b050a8ce4e22744efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 150 := .of 0x988ae5207046364316463631e03bef1f5be9f240c52f9be1ba3a2f208c14f224c4cf040464ce24ee8209c13f8d8b8bcec9cbce8f4e8921442af205046307046362ce62652ce65328ee8bce0408a1ceba0f216c46f9de1deba6fcae20bc15f22cc57fb9b8a8d8a8b070a8cf4e223446fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 151 := .of 0x72e050463646364635364631e03bef1f73ecfa2e623c44df9be1bd3a6fffe22444bf1426462ce220b418f8c8bce8b8bcebbce8c4e9ab9213c29f44e6463646364636364644e6461f7beff24e56528ee8dce8a8c8d1d0ba4f216444f9de1e03aafd4e872e20a412f22bc55fb8a8b8b8a8b8a8b0408aece228450feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 152 := .of 0x988ae52070463530504621dfbbdf1f53e8fbae623cc4cf9be1ba3a2f209c16f22544df2346254516e8210420f98ac4e8a8b9b8e4ed9213428f264646263644e64644e64616264644e24e62dee8a8c8a8c1ceba0f215c44f9de1deba6ffce85ae20c416f22c456fc050a8b8b070a8cf4e225c4efa5e4ae873efde81f73ecfa8baed8b4ee8e1e1ff3f6f73e205410f5ee1f5bedfbce20b415f
instance : G 153 := .of 0x988ae51050463070462040641debbbf1f7bedf241c54f9be1ba3a2fefe22544df264ce44ec6e8bce050a8208410f8c4e8ca8217c31f46164630904614e646414e64263646c6ebbce8c1ce39ff218c4af9de1deba6fbae209c11f22e45af040a8c070a8b050a8dece228c51feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 154 := .of 0x72e0d04630504611dfbbdf02ea2e623cc4ef9be1bd3a6fefe22444bf262124e63566e8210420fa98ece8dce8a8ccea9217c31f26463ce64646307046164644e63ce651ce54548ee8b8e4e9c8c1d03a3f217446f9de1e03aafcce872e209410f22c456fd050a8b0c08a208410f222c45fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 155 := .of 0x72e0d04626432531dd3b7f239444f9be1bd3a6fb6e209c15f21dc3df4646254534e620a416f9c4e9abbce9a9fce8d8921642ef26105046205046363ce6464ce63636524e6196e8d4e8a8c8a8a1d5badf1f5bedf21b44df9de1e03aaf209c10f230c5efb8c8a8c0c08a208c11f22a454f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 156 := .of 0x988ae520704626464613463641debbbf1f5be9f243c56f9be1b739ef208c14f22644ff36432536eee9d9b8c89ac4eba8f4e8921642ef2070462050462634e6464631ce3236aee9b8c8a8b1cc39bf21844af9de1dd3a2fcae20bc15f22f45cfa8b8a8d8a8a8c070a8cfce224c49fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 157 := .of 0x72e090463630504621debbbf1f53e8f7ae6240c54f9be1ba3a2f209c16f225c4ef2345262634e520c41af8dba9d8c8b9c8e4e8921642ef26464616363616261646464ce61ce6524e6196e8d4e8c8c8a8c1ce39ff215c44f9de1deba6fbce89ae20c416f22cc57fc050a8b8b0808afce229c53feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 158 := .of 0x988ae510504636463523463040641d8baff62e67becbe240c54f9be1ba3a2f1eefee227c51f143536e820bc17f9c4e8bce9ad98bce8ece98214c2bf06046364616464636462ce14e44e536354ce6208412f9bad1ca396f1f7bf1f226464f9de1deba6fbce43e93e8b2e23646af040a8b8a8c8b8a8b050a8dece222c45fe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 159 := .of 0x72e0b046352636263541debbbf02ea2e623fc52f9be1ba3a2fefe224c4cf252324e56ee820f41ef9b8a8b9a9b8dce9ccec921542cf2646164646364636364636164644e63ce641ce6465a6e8e4e9c8c1ceba0f218c4af9de1deba6fcce872e209410f22dc59fa8b8c8b8c8b0a08a208c11f223c47f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 160 := .of 0x72e0f046242040641df3bcf02ea2e623fc52f9be1ba3a2fefe224c4cf264ce62ce64296e8211c23f8a8a8dcecace4e89217430f2646463ce0504630504616463624e626514e6296e8a8dce8bce8c1ceba0f218c4af9de1deba6fcce872e209410f22dc59f040a8c8c0e08a209412f224448fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 161 := .of 0x72e63090463530704631dabb2f23d44af9be1ba3a2faee208c13f220442f36462434e4209c15f8c8208410f9b8f4eba8bbce921642ef3644e05046363070463ce626263636514e6296e8d4e8c8a8b1d3ba9f1f6beff21d452f9de1deba6f208c0ef232461fb070a8b8b090a8b209412f22bc57f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 162 := .of 0x988ae5107046354530a0641dd3b8f1f5be9f246c5af9be1b439af208c14f227c52f36432536eee9d9d8a8c4eabcec4e208410f98215c2df08046364636463ce62ce6464630ce3236aee9b8c8a8b1ca397f219c4ef9de1dbb9efcae20bc15f231460f0a0a8b8a8b070a8dfce22644cfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 163 := .of 0x72e0f046352646263641dcbb7f12ea2e6243457f9be1b739efdfe226c50f34ce1f7beff56ee820ec1df9b050a8b8f4e9e4ed9216c2ff26464610504636464ce6463644e6364623746ff1c4b88f0ce547ee8208c11f8b1cdb9ef21b450f9de1dd3a2fc4e872e20840ef22f45cfa8b8c8a8c8b0e08a209412f22b456fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 164 := .of 0x988ae5209046353635124631debbbf1f53e8fc2e6242453f9be1b439af209c16f22644ff30704626ed20f41ef8bcea90408b9208c11fa9215c2df207040503050463ce624e6463ce1ce61e6e070a8b1ca397f218c4cf9de1dbb9ef208410f852e20c416f230c5ffb8a8d050b090a8c208410f229452fa6e9200c05f5ee8d0e204c01f6aee5ee1f73eef13ecbedce73e51ee0ea3e17e77e57eece20b415f
instance : G 165 := .of 0x988ae5262070463536462040641dc3b6f1f5be9f246c5af9be1b439af208c14f228c54f3545263236e820ac15f8f4e8a8bceab9208410f9abce9216c2ff30904636364646264616264636314e32aee8b8c8a8b1cab98f219c4ef9de1dbb9efcae20bc15f230c5ff040a8c8a8b8b070a8c8c209412f22bc57feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 166 := .of 0x72e0d04630904621d63aaf52e693ed3e240453f9be1ba3a2f16efee229454f35141f6bedf57ee8210c21f9208c11f8b9a9cce8cce89219434f2646164644e62090463ce6163640ce61ccb98f231463f34e68ee9209c13f8d8b1ca396f1f7bf1f226c65f9de1deba6fc4e3be7be8c2e23646afc090a8b0c08a208410f223446f20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 167 := .of 0x72e09046364635364635364641dc3b6f1f6bebf24745bf9be1b439afffe228453f4646261ce120dc1df8c8b8bce8b8bcecc4ebcceb9217430f264616463646363646363634e646463651c5389f233467f32367ee9ece8c8a8a1ca397f21ac50f9de1dbb9efc2e20ac13f231c61fa8a8b8b8a8b8b8a8b0808a208c11f22cc59fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 168 := .of 0x988ae52070464ce346305046364641dbbb5f1f5be9f249c5ef9be1b1396f208c14f229455f040464ce296e8208c11f8c8ece8bcec8cce98f4e89216c2ff20704636463050463634e6462640ce3236aee9bce0408a1c8393f21b452f9de1da39afcae20bc15f233464fa8a8b050a8b8a8bce070a8c208c11f227c4ffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 169 := .of 0x6ae0d04630704631d83adf23e44af9be1b739efaee1ee8a820fc1ff222446f35453ce52ce56420cc1bf8c8208410f9c4e9a9cce9c98218c33f4616463ce6463070463ce6462ce636414e1246aee1ccb9af235469fdce8cce8a8b1d23a6f1f0be1f646dee21ec56f9de1dd3a2f20ac12f234c66fb070a8b0c08a208410f22bc57fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 170 := .of 0x988ae520904613463646364321dd3b8f1f53e8fc2e6245457f9be1b1396f209c16f227c52f3070461eed210420f8bce9bce8bce89d98fce89216c2ff20504616464636463646464ce624e64644e14e51e6e070a8b1c8393f21a450f9de1da39af208410f852e20c416f232c63fc8a8b8a8b8a8d090a8c208c11f22ac55fa6e9200c05f5ee8d0e204c01f6aee5ee1f73eef13ecbedce73e51ee0ea3e17e77e57eece20b415f
instance : G 171 := .of 0x988ae51090463100641d8baef61e6245c5af9be1b439afaee208412f223448f35261ce64320fc21f820bc17f8c8abdce9821c43af040463ce630b046105044e651f7beff427ee8a8ece8c8b1cfba1f1f73f0f22045af9de1dbb9efcce8b9e235c68f100a8b090a8d208c11f225c4bf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 172 := .of 0x9cce8ae620b04635453080641d2ba3f62e673ee3e245459f9be1b439af06e209c15f22dc5df15234634e620f420fad8c8bce9208c11f9abce9218c33f44e0704636463616164ce62646263636504e6296e8d4e8a8c8d1c538cf1f5bedf22ac6ff9de1dbb9efd4e2be9be8b2e23b474f080a8b8a8b0b0a8c209412f226c4dfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 173 := .of 0x72e0f0463646242040641dabb3f1f6bebf24a45ff9be1b1396fffe229c56f4646261ce120dc1df8c4e8a8a8bce8c4eccceccce89219c35f26461646164636464636464634e646463651c2b84f23546bf32367ee9ece8c8a8a1c8393f21c454f9de1da39afc2e20ac13f233c65f040a8c8c8a8b0e08a209412f22e45cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 174 := .of 0x72e0504610704613463060641dabb3f1f7bedf24ac60f9be1b1396fefe229455f463621223447f1da3b5f8fce8209412f8bce89b208410fbce98dce89219c35f2150463050463ce636264ce04e6465d6e8c9b8a1c8b94f21d456f9de1da39afbae209c11f233c65f060a8b8a8d070a8d0408a20ac15f227c4ff20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 175 := .of 0x72e070463646361346431646364641dbbb5f12ea2e624945ff9be1b1396fdfe227c52f3604e366e8210420f8bce89ad4ed98b8bceac8cce89218432f264616364630d046364644e636404e3ce3568ee9238c70f1d03a1f8b1c8b94f21e458f9de1da39afc4e872e20840ef234466fa8a8b8a8d8a8a8d8b8a8b0608a209c13f22e45cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 176 := .of 0x988ae510904631104631da3b2f12ea2e624945ff9be1b1396fdfe229455f3504e54320cc1bf8c4e820bc17f8c9a9dce9821d43cf040463ce630b04616463ce63641f73eef3ce6437ee8a8208410f8b1c9395f21e458f9de1da39afc4e872e20840ef234466fb110a8b090a8d208c11f22d45afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 177 := .of 0x9cce987ae520b046354530a0641da3b2f1f5be9f24cc62f9be1ae392f208c14f22ac58f36462434eee8d8d9dce8bceb20a414fc4e921a436f2090463646364646162ce646463631f7beff3246c6e9b8c8a8b1c638ff21cc56f9de1d8b96fcae20bc15f235468f0a0a8b8a8b0b0a8c209412f22f45efeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 178 := .of 0x72e0f046364646362641d3ba5f62e60ce208c0ff6246c5cf9be1b439af2ee20a416f22ac57f3416461f73eef646212c27fca8b9d4e8c8a8209412f8921ac37f2070463ce6364646364634e64646160ce640ce518ee8a8209412f8a8d8b1c7390f1f53ecf22846af9de1dbb9efbce80aefce8b2e239470fa8c8b8a8a8b0e08a209412f229c53fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 179 := .of 0x9cce8ae620b04625453646463621d2ba3f2ae6aaebbe24745cf9be1b1396f2ee20ac17f22cc5bf354316461f73f0fa212c25f8b8c9c9c8a820a414fd9218c33f20b04626361636462626364ce6363ce0ce62fee8a8d8a8b1c5b8df1f4bebf229c6ef9de1da39afdde53e6ae8eae23ac73fc8b8a8a8b8a8c0b0a8c209c13f22d45afeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 180 := .of 0x988ae520b0461530b04631d1ba1f52e693edbe248c5ef9be1b1396f0ee208412f22e45ef364ce234e620bc19f9c8208c11f8b89af4e8dcce9218432f26109046307046162ce640406304e538ee8d4e8bce8b1c438af1f73f0f22bc72f9de1da39afcce33e7be8c2e23c476fb0b0a8b8d0a08a209c13fc822d45afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 181 := .of 0x988ae520b0463530b04631d9bb1f1f63eafbae624945df9be1ae392f208c14f22b459f3643253634e620f420fad9f4e8b8f4eadcce9219c35f261050463630504616264ce6163624e651f73eef6196e8d4e8b8c8a8b1c638ff21cc56f9de1d8b96ff4e85ae20b414f235468f22fc5ef1d33a7f0b0a8b8b0b0a8c209412f22ec5dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 182 := .of 0x72e0f04636461345164631d23a2f62e62ce20ac13f6249c60f9be1b1396f0ee208412f22dc5df36241ce58ee820cc19f9c89abce89bbce9f4e8e4e89219c35f26464610504630b0462634e6204e34e644e465c6e8ece9c8b1c3b89f1f73f0f22bc72f9de1da39afbce81f6bebfdce8b2e23d478fb8a8d8a8d8a8b0e08a209412f22e45cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 183 := .of 0x9cce8ae626209046354510a0641d7badf1f5be9f24fc66f9be1ab38ef208c14f22d45df354526324ee820a414f8cce8f4e89abce9209c13f9ac4e921ac37f30b04630b0461644e6464631f7beff324ce6c6e9b8c8a8b1c438bf21e45af9de1d7392fcae20bc15f23746cf0a0a8d8a8b090a8c8c20a414f230460feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 184 := .of 0x72e0b046164613464316364641d0b9ff42e6a3ee3e24b461f9be1ae392f06e208c13f22fc61f3644e324e6f6e9209412f8b89ad4ec98bce89ac4e8e4e8921a436f264646113046364644e6361636404e63567ee9e4e8c4e8b1c1384f1f6beff22dc77f9de1d8b96fd4e2be6be8d2e23f47cfa8a8b8d8a8a8d8a8d0a08a20b416f22ac55fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 185 := .of 0x988ae520d04624262080641d13a0f52e673ecbe24cc64f9be1ae392f1ee209414f22f460f36362136e820ec1df8cce8a8b8abac4e20bc17f89219c35f20d04636464626461623746ff1c5b8af644e62636304e4ce3208412f8c8b8b1c3388f1f63eef22c474f9de1d8b96fbce43e9be8c2e23d478f080a050c0c08a20ac15fc822ec5dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 186 := .of 0x72e0b04616464ce3464316463541d1ba1f52e693edbe24bc62f9be1ae392f0ee208412f22e45ef364ce534e620d41cf9bcea98d4e98b98bce89ac4e8e4e89219434f2646461090463090463634e64040630ce538ee8d4e8bce8b1c2386f1f73f0f22d476f9de1d8b96fcce33e7be8c2e23e47afa8b8a8d8a8a8bce8a8d0808a20b416fa822fc5ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 187 := .of 0x72e1104630a0641d3ba4f246454f9be1ae392fb6e208c13f8a8a22644ef4ce62ce534e64641212c27f8208c11f8c4e8a8a8ccebda921dc3df26164624e64630704634e6164ce05036464651f7beff6196e8a8a8d4e8dce8bce1ccb9bf46461f6beff222c61f9de1d8b96f20bc14f23ac72f0a0a8b1008a20a414f229c53f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 188 := .of 0x72e11046363646253621cfb9df52e61ce20ac13f624bc62f9be1ae392f1ee20a416f22fc61f3536261f5bebf27ee8213426f8b8b8abc9b8c820c418fa921bc39f20b046163636264636462644e6464644e04e624ce66ee920ac15f8c8b8b1c2386f1f53ecf22c474f9de1d8b96fcce81f6bebfece8c2e23e47afc8b8c8a8b8b1008a20a414f22fc5ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 189 := .of 0x988ae52646462642341120641d8baff1f5be9f252c6af9be1a838af208c14f22c45bf0604636ceed213c27fe4e98b9c8a8c4e89219c35f264646263150464ce62ce63631f73eef41c6e8b0608a1c2387f21fc5ef9de1d5b8efcae20bc15f239470f120a8d8b8a8c8a8a8c20ac15f231c63feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 190 := .of 0x72e1304630704621d3ba4f247456f9be1ae392f04eddeb5e520c41af8a227450f36433ce424e6157ee8213426fa208410f8208c11f9d8a8da921ec3ff263ce610704630904634e62ce63050462651f7beff61a6e8d8e4e8cce8a8b1cbb99f461f33e8f94de25e22ec77f9de1d8b96f20ac12f23ac72fc070a8b1208a20b416f22a454fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 191 := .of 0x988ae520d0463050463626464631ce39af4ae67bed3e24f467f9be1ab38ef16e209c15f231c65f451621208412f8c8a8a8b89adce920bc17f8921ec3ff20b0463646464ce6403044e63626363641f73eef6465d6e8c9d8a1c0382f1f5bedf22e479f9de1d7392fc4e3be93e8cae24047efb8a8a8c8b050a8b0d0a8c20a414f230460feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 192 := .of 0x988ae520f0462100641d63aaf1f6bebf25346bf9be1a838afffe22e45ff4646264634e220f420f820ac15f8a8208c11f8cced9222c47f2646109046209046164ce646464ce6363651f63ecf6196e8d4e8a8c8a8a1c2387f220c60f9de1d5b8efc2e20ac13f239c71f100a8c0f0a8c20bc17f22c458fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 193 := .of 0x72e0f0461346431080641cfb9df42e69bee3e24e465f9be1ab38ef06e209414f230c63f46463514e6c6e1d9bb4f22844ff20c418fbc4ebce98d4e89af4e8e4e8921ac37f264646113046164604e64ce641f73eef52568ee9f4e8b8a8a1beb7ff1f63eef22f47bf9de1d7392fd4e2be73e8d2e241c81f080a8d8a8a8d0e08a20a414f231462fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 194 := .of 0x72e1104613461060641d83aef1f63eafbae624c461f9be1ab38efb6e34e620fc21f228452f36433ce62ce625a6e821542afb98bce89adcebcea8fce8921b438f2050463ce1304644e61f5bebf6364641f7beff619ee8c8dce8cce8a8b1c9394f1efbe1f8d4e224465f9de1d7392ff4e85ae20b414f23746cf060a8d8a8d1008a20ac15f231462fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 195 := .of 0x72e1104630b04621d23a1f24a45af9be1ab38ef04edde95e520e41ef8a228452f15633ce634e63556e8213c27fbc4e8f4e8f4e9a9e4e8921ec3ff2646463ce05046305046164646160ce6363651f73eef2543aee8b8d4e8cce1cdb9cf234467fd1c9b95f461f13e4f96de25e23047bf9de1d7392f20ac12f23cc76fc0b0a8b1008a20a414f231462fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 196 := .of 0x72e110463630904631d23a1f24a45af9be1ab38ef04eddeb5e520c41af8a228c53f36433ce324e6166eea214c29f8208c11f8b9f4e8d8ccea9220442f264616105046363070462634e62ce630704631f73eef61a6e8d8e4e8cce8a8b1c9b95f461f33e8f94de25e23047bf9de1d7392f20ac12f23cc76fb090a8b8b1008a20bc17f22bc57fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 197 := .of 0x988ae520f0462100641d1ba0f24e460f9be1a838afb6e209c15f229454f4646264634e220f420f820ac15f8a8208c11f8cced9222c47f2646109046209046164ce646464ce6363651f63ecf6196e8d4e8a8c8a8a1c7b91f1f5bedf225c69f9de1d5b8ef209c10f23ec7af100a8c0f0a8c20bc17f233c67f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 198 := .of 0x988ae520d0464ce3463070463040641d43a6f1f5be9f258c72f9be1a2382f208c14f230c64f040464ce296e820a414f8c8208410f8bcec8dce9820bc17f8921d43cf20d046364630704636164ce646264631f63ecf32aee8bce0408a1beb80f222c66f9de1d2b86fcae20bc15f23cc77f040a8b070a8b8a8bce0d0a8c20bc17f22f45efbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 199 := .of 0x72e1304630c0641d0b9ef24c45cf9be1a838afb6e208c13f8a8a229454f4ce62ce534e64641212c27f820a414f8dce8a8a8ccebda9220c43f26164624e6464630904634e6164ce05036464651f6bedf6196e8a8a8d4e8dce8bce1c8b93f46461f6beff225c69f9de1d5b8ef20bc14f23ec7af0c0a8b1208a20b416f22cc59f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 200 := .of 0x72e15040503060641d0b9ef24d45ef9be1a838afaee36e820e41cf8a229c55f36433ce324e616beea214c29f8b8b920a414f8d8ccea9221c45f26461610904050305040302ce630704651f6bedf6196e8d8e4e8cce8a8b1c8392f461f23e4f6c6e22646af9de1d5b8ef20ac12f23ec7af060a050b1408a20c418f22d45afbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 201 := .of 0x988ae520d04636323620e0641d4ba7f1f6bebf259473f9be1a2382fffe22fc62f4646254520a416f820a414f9ab9dceb8b820bc17f8921e43ef20b046363610b046164ce646464ce631f5bebf42c6e8a8c8a8a1beb80f223c68f9de1d2b86fc2e20ac13f23d478f0e0a8c050b0d0a8c20bc17f234c69feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 202 := .of 0x72e0704620904630b046364641d3ba5f02ea2e6254c6ef9be1a5386fefe230463f464ce224e545209c15f8f4e920b416f9209c13f8a8a8ccea9223c49f264644e0b04630b046364634e64ce63ce64651f5bebf64649ee8a8e4e9bce8a1c0383f223466f9de1d438afcce872e209410f23c476fa8a8b0b0a8b090a8c0608a20c418f22ec5dfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f

instance : G 203 := .of 0x72e0504630b046134630c0641d3ba5f1f6bebf259473f9be1a2382fffe230c64f4646241ce420f420f8a8f4e9bce89b20a414fd4eb8cce8921ec3ff26462620f0463050463ce64ce646463651b636bf23f47ff32367ee9ece8c8a8a1be37ff223c68f9de1d2b86fc2e20ac13f23dc79f0c0a8b8a8d0b0a8b0408a20bc17f235c6bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 204 := .of 0x6ae1304635234630a0641d43a6f1f6bebf259473f9be1a2382fffe230463f464625452ce620fc21f9f4e9cbacceb820d41af8c4e98220442f464610d046364626305046164ce646464ce6364651f5bebf518ee8dce8a8c8a8a1be37ff223c68f9de1d2b86fc2e20ac13f23dc79f0a0a8b8a8c8b1208a20d41af230c61fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 205 := .of 0x72e110462090463080641cc396f4ae693ecbe255c70f9be1a5386f1eefee23446af261f4be9f44e212c27f8a8a8b8fce8a8c4e820ac15fa9222c47f209046164646205046262ce646162631f53eaf653641c037ff23ec7ef44e67ee920bc17fac1bc37af1f7bf1f230c80f9de1d438afbce43e7be8cae244486f080a8b090a8c1008a20a414f234468fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 206 := .of 0x72e0b046134643105046252060641cdb99f42e6220ac13f6255c70f9be1a5386f0eef6e232c67f3504e5fee8209c13f9a9adeced98d4e89ac4e8e4e8921bc39f26464611504630704624e634e651f63ecf44e565c6e8208410f9b1bc37af06e231c82f9de1d438afbce81f6bebfc8d2e244486f060a8c8c050a8d8a8a8d0a08a20c418f234468fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 207 := .of 0x72e0504620b0463100641d2ba3f1f63eaf7ae6259475f9be1a2382f208c14f232467f4636260ce644ce20c41af8211c23f8dce8a8d8a8dced9223c49f205046263ce6464630f0464ce6364ce64644e651f5bebf417ee8a8fce8c8b8a1be37ff222c66f9de1d2b86fd89ae20b414f23d478f100a8b0b0a8c0408a20c418f22fc5ff920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 208 := .of 0x72e13046132530a0641cd398f52e673ecbe255c70f9be1a5386f1ee209414f233468f3534261f73eef6beea21642cf8b9a9ac4e89f4e8209412f8921ec3ff2070461050463636463090461644e6263641f63ecf3ce351bb375f243c88f96e8209412f9c8b8b1bc37af1f63eef230c80f9de1d438afbce43e9be8c2e244486f0a0a8b8c8d1208a20c418f22dc5bf20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 209 := .of 0x72e130461346431080641cd398f0ae6caebbe256470f9be1a2382f2ee20ac17f233468f3050461f63ecf5f6e8212424fd8bcea8c4e89adce820ac15f8921ec3ff20904610904626307046162644e64ce63ce1f63ecf517ee820a414f050a8b1bb378f1f4bebf231482f9de1d2b86fdde53e4ae8208c0ff245488f080a8d8a8a8d1208a20c418f22ec5df204c0df204c0ff70e7be75e50e73e20840df67becbe4cec2eb3e63e54ce697e07ee4e20ac14f
instance : G 210 := .of 0x988ae520f0463140641ca392f4ae673ed3e258473f9be1a2382f16e20a416f23646ef4635234634e620fc21fad820bc17f820a414f9da922444af2610904630b0461610504ce63631f53eaf44e1bee8d4e8a8c8b8a1b9b75f1f53ecf232c85f9de1d2b86fc4e3be9be8cae246c8bf140a8b0f0a8c20b416f234c69fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 211 := .of 0x72e11046263100641cdb98f253466f9be1a2382faee26e820f41ef8a22cc5bf36461f63ecf34534208412f8216c2df8b9a9c4e8a8209412fb9223c49f2070463ce646463620d0462ce644e646364651f5bebf415ee8b8a820a414f8a8b1c438af461f13e2f6d6e229472f9de1d2b86f20ac12f242c82f100a8b8c1008a20c418f22fc5ff920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 212 := .of 0x72e15046305046350403641c9b91f5ae66bed3e258473f9be1a2382f16e209c15f236c6ff46132334e620ec1ff9b8b8b9c8c4e820d41afaccec9221c45f264610d04636461070363ce6364040631f5bebf44e365c6e8d4e9c8d8a1b9b75f1f5bedf232c85f9de1d2b86fc4e3bea3e8bae246c8bfa070b050a8b1408a20c418f22f45ef203c0cf8de972e1fcbf4f208c10fdce8a2eebbe90e39e69eedee3ce4565eec20b415f
instance : G 213 := .of 0x72e1104624231050463060641cab93f62e62ce20b414f6258c74f9be1a2382f06e208412f235c6df36241ce58ee8211c23f9ece89abd4ea8a8208c11f9e4e8921e43ef26464610904630b0463050462ce62634e1f5bebf544ce1b9371f245c8cfcee8ece9c8b1b9374f1f73f0f233c87f9de1d2b86fbce81f63eafdce8b2e24748cf060a8b050a8d8c8c1008a20c418f235c6bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 214 := .of 0x72e646462530b0462420e0641ca392f42e69bedbe257c72f9be1a2382f0ee208c13f23646ef46461634e27ee8218c31f8a8a820b416fcbd4ea8dcce921bc39f26264630d04630f0461ce6263611f5bebf4ce365cee8d4e9d8a8a1b9374f1f6beff233486f9de1d2b86fcce33e73e8d2e24748cf0e0a8c8c0b0a8b8c8a8a20cc19f231462fd6ecee821e93e84be208c10fa8c9e40e8de201406f8b1f7bf1f3ce636fce20b415f
instance : G 215 := .of 0x988ae510f046354530f04631c9390f4ae673ed3e25b477f9be19f37ef16e20a416f236c6ff4536264634e520ec1ff8ac20bc17f9bce820a414fdcec4e9821fc41f4646109046364630b04644e610304ce631f4be9f317ee8d4e8a8c8b8a1b7b71f1f53ecf234489f9de1d1382fc4e3be9be8cae248c8ff23a473f1c8b92f0f0a8b8a8b0f0a8d20bc17f23646cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 216 := .of 0x72e1704630904635364641d039ef1f63eafa2e625cc78f9be19c37af208c14f234c6cf46354ce624e632212426f8b8b8208c11f8208c11fbdafceb922544cf205046161070463070462636264ce6363646463ce651f4be9f517ee8b8e4e8bce8b8a1ba377f225c6ef9de1cfb7efdce872e20b414f241480fa8a8b8b090a8b1608a20d41af233c67fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 217 := .of 0x9e4e8ae6211046354530f04631d0b9ff1f63eafbae625b475f9be19c37af208c14f23446bf3646263234e620f420f9d820a414f8bce820bc17fcddce9221c45f2610b046364630904616264ce6163624e651f43e8f6196e8d4e8b8c8a8b1ba377f225c6ef9de1cfb7eff4e85ae20b414f241480f23bc76f1c738ff0f0a8b8a8b110a8c20c418f237c6ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 218 := .of 0x988ae520504620b0463120641d039ef1f5be9f25ec7af9be19c37af208c14f234c6cf4635263634e220a416f8e4e820d41af820b416f8abccea9228452f264620d04630d046164ce63640703651f4be9f6196e8d4e8b8c8b8a1ba377f225c6ef9de1cfb7efcae20bc15f241480f120a8b0b0a8c050a8c20e41cf238470f201c0af75e20840af72e6464ce22ea3eb5e9a2e6a9e9be1f83f4f205c06f6de200406f20a413f
instance : G 219 := .of 0x72e17046305046353060641d039ef1f63eafa2e625cc78f9be19c37af208c14f234c6cf46354ce624e632212426f8c4e8b8ece8208c11fbdafced922444af20504616107046305046363646164ce6363646463ce651f4be9f517ee8b8e4e8bce8b8a1ba377f225c6ef9de1cfb7efdce872e20b414f241480f060a8b8b050a8b1608a20d41af232464f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 220 := .of 0x72e0b046253050462420e0641c9b91f5ae673ecbe25bc78f9be19f37ef1ee208c13f236c6ff4636261f73eef2bee8218c31f8a8a8ececbd4ea8209412fd921ec3ff207046264630704630f0461ce62636463ce1f53eaf51b5b6af247c90f96e8209412f8c8b8a1b8b73f1f6beff233c88f9de1d1382fbce43e9be8bae247c8df0e0a8c8c050a8b8c0a08a20dc1bf230c61f20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 221 := .of 0x988ae520504620b0463120641cb393f25946ef9be19c37afbee20ac17f22f460f4635263634e220a416f8e4e820d41af820b416f8abccea9228452f264620d04630d046164ce63640703651f4be9f6196e8d4e8b8c8b8a1c0382f1f4bebf22b478f9de1cfb7ef20ac12f246c8af120a8b0b0a8c050a8c20e41cf239c73f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 222 := .of 0x72e1b0461346364646364641d0b9ff1f6bebf25f47bf9be19c37afffe233c6af4646254524e58ee8210c21f9d4e9bceb9c4e213426f8d8922544cf2611b04636464636464ce646464ce636464651f4be9f6196e8e4e8a8c8a8a1ba377f226c70f9de1cfb7efc2e20ac13f241c81fa8a8b8a8a8b8a8d1a08a20f41ef236c6ef207412f73ea8e64ce644e20840ef66be208c0ef64ce62696e1ee3de209c12f20a413f
instance : G 223 := .of 0x988ae52130463530f0463641cf39cf1f63eafbae625e479f9be199376f208c14f235c6ef35452622e45df1cfb9ef634e520fc21f820e41cfcb920d41af9de4e9222c47f2610d0463630f0463644e6163624e651f43e8f6196e8d4e8b8c8a8b1b8373f227472f9de1ce37aff4e85ae20b414f243484fa8b0f0a8b8b130a8c20d41af239472fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 224 := .of 0x72e150464ce24620e0641c838ef3ae693ed3e25e47bf9be19c37af16e209414f238472f46361334e6bee9214428f8a8bceb8dce9820d41af8cce89221c45f264610f04636464620b0464ce61634e63644e1f4be9f62c6e8d4e8d8b8a1b636ef1f63eef235c8df9de1cfb7efc4e3be7be8dae24a492f0e0a8c8a8bce1408a20dc1bf232464f203c0cf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666e1f7bf0f20ac14f20b415f
instance : G 225 := .of 0x72e17046364310e0641c8b8ff62e624e20ac13f625dc7af9be19c37af1ee208c13f237c71f16321f53eaf6cee9211c23f8a8dce89abced4ef4e820c418f89222c47f20b0461050463090463ce6464644e6164644e644e1f43e8f63567ee920b416f8b8d1b6b6ff1f6beff23548cf9de1cfb7efcce81f6bebfe4e8b2e249c91f0e0a8d8a8b1608a20d41af232c65f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 226 := .of 0x72e1504636323630e0641c5b89f0ae6c3ee3e26047df9be199376f06e20a416f23ac77f4636462434e6211424f9208c11f8bcbdceb820d41af8cce89223448f264610d0407030704616464ce636263ce63651f43e8f6196e8d4e8c8a8b8a1b2b67f1f53ecf238493f9de1ce37afd4e2be4be8208c0ff24dc99f0e0a070b1408a20dc1bf23546afdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 227 := .of 0x72e09046307046242160641cd398f1f6bebf265483f9be196372fffe237471f4646261ce1212426f8a820bc17f8a8a8208410fcc4ef4ecce89222c47f2646164630904630d0463ce646464ce646463651ac357f24748ff32367ee9ece8c8a8a1b636ff229c78f9de1ccb76fc2e20ac13f245c89f160a8c8c070a8b0808a20dc1bf23bc77fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 228 := .of 0x988ae52130464ce4352100641c738cf5ae673ecbe261c80f9be199376f1ee208c13f239474f46352336e8218c31f8a8b9ba9dce89210420f89222446f2110463646364620d0461ce62636364ce1f4be9f63208c13f8c8b8a1b536cf1f6beff236c90f9de1ce37afbce43e9be8bae24b494f100a8c8b8bce1208a20e41cfc8239472fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 229 := .of 0x988ae511304635453120641ce39af1f63eafbae626147df9be196372f208c14f236c70f364622e45df1cf39df53634e5210422f820d41afabcec20d41afe4ec4e98223c49f464610d046364630d0461644e6163624e651f3be7f6196e8d4e8b8c8a8b1b636ff228c76f9de1ccb76ff4e85ae20b414f245488f120a8b8a8b130a8d20dc1bf23ac75fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 230 := .of 0x72e1904636431646463060641c6b8bf42e634e20bc15f625fc7cf9be199376f1ee209c15f239c75f4646131f63ecf5bee8212c25f9b8c4e89bbcecce20a414f820ac15f8922444af209046109046307046262646461ce6464644e63ce651f43e8f6296e820a414f8d8a8a1b4b6bf1f5bedf236c90f9de1ce37afdce81f5be9fd4e8d2e24bc95f060a8b8a8a8d8a8b1808a20e41cf233c67f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 231 := .of 0x72e19046305046352080641c6b8bf42e644e20ac13f626047df9be199376f26e208c13f239c75f35121f53eaf596e821542af9c8a8b8dce9208c11f920c418fbce9225c4df20b04610704636464626364616464644e6362644e64ce651f3be7f537ee820b416f8d8b1b5b6df1f6beff23648ff9de1ce37afd4e81f6bebfc4e8d2e24ac93f080a8c8b050a8b1808a20e41cf234468f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 232 := .of 0x72e646462530f046242100641c5b89f42e69bedbe260c7ef9be199376f0ee208c13f23ac77f46461634e27ee821a434f8a8a820e41cfcbdcea8ddce921ec3ff2626463110463110461ce62636164ce1f43e8f62cee8d4e8d8a8a1b3b69f1f6beff237c92f9de1ce37afcce33e73e8d2e24cc97f100a8c8c0f0a8b8c8a8a20ec1df235c6bfd6ecee821e93e84be208c10fa8c9e40e8de201406f8b1f7bf1f3ce636fce20b415f
instance : G 233 := .of 0x988ae521304631504631c3b85f32e67bed3e264483f9be196372f16e20b418f23cc7bf4646162634e120fc21f8d820ec1df820a414f8cce8ad9229c55f44e64610904630f0461626164636263631f33e6f317ee8d4e8c8d8a8a1b1b65f1f43eaf238c95f9de1ccb76fc4e3be93e8e2e24ec9bf23f47df1c3b88f150a8b130a8c20d41af23ac75fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 234 := .of 0x988ae521504624262070463060641c5388f5ae673ecbe264c84f9be196372f1ee208c13f23b478f46362136e8212424f8f4e8a8b8abae4e211c23f89223c49f2150463646462050463050461ce62636364ce1f43e8f63208c13f8c8b8a1b3368f1f6beff238494f9de1ccb76fbce43e9be8bae24d498f060a8b070a050c1408a20ec1dfc823ac75fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 235 := .of 0x988ae52150463530f046364641cc396f1f63eafbae6264481f9be19336ef208c14f238c74f354526231463f1ccb98f634e5211424f820e41cfcb920ec1df9dece922544cf2610f0463630f046364644e6163624e651f33e6f6196e8d4e8b8c8a8b1b436bf22a47af9de1cb372ff4e85ae20b414f24748cfa8a8b0f0a8b8b150a8c20e41cf23c478fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 236 := .of 0x72e1504626463120641c7b8cf25f476f9be196372faee0ee8210c21f8a232c67f36461f6bedf54542f6e8219432f8c8a8208c11f9a9fceb922ac57f2050463ce09046263110462ce644e6463636464651f3be7f519ee8a8a8209c13f8a8b1bc37af461efbdff6eee22f482f9de1ccb76f20ac12f24ac92f120a8b8a8c1408a20f41ef23646cfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 237 := .of 0x3646107046364611d8baff9fce98b8a8a8f4ed4ec4e89ae530b0462621361160641c5388f0ae6bbedbe263c82f9be196372f0ee20a416f23b478f040463524e621fc41f98229454f160464ce6164ce6263651f4be9f4ce1c6e8e4e8b0408a1b1364f1f53ecf239496f9de1ccb76fcce33e53e8208c0ff24f49cf160a8d8b8c8c0a08a209c13fbdce23b476fcee45edbe4fe46e9a3e208c0df8ae11ea5eaee52ce21e20b40ef6de1f73f4fd0eaaec8e1fb3faf200c09f20bc16f
instance : G 238 := .of 0x72e170464ce2462100641c3b85f2ae63ce20d418f6264481f9be19336ef1ee20ac17f23cc7bf354536261f73eef5c6e821ac35fba9bce98e4e98f4e820c418f8922444af20b04610704636464620d04644e64ce64624e1f3be7f44e17ee8209412f8c8b8a8b1b0362f1f4bebf239c98f9de1cb372ff4e81f43e6fcce8eae25049ef100a8c8a8bce1608a20e41cf23746efe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 239 := .of 0x72e09046309046242180641ca392f1f6bebf26b48bf9be19036afffe23a477f4646261ce1213c29f8a820bc17f8a8a8209c13fcc4efcecce8922544cf2646164630b04630d0463ce050464ce646463651a734df24b497f32367ee9ece8c8a8a1b2367f22cc80f9de1c9b6efc2e20ac13f249c91f180a8c8c090a8b0808a20ec1df23ec7dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 240 := .of 0x988ae52646463110463180641ca392f1f6bebf26b48bf9be19036afffe23a477f4646264634e2210c23f8d820d41af820fc1ff8c4ed922ec5ff264631104630d0461616464ce646464ce6363651f23e4f6196e8d4e8a8c8a8a1b2367f22cc80f9de1c9b6efc2e20ac13f249c91f180a8b110a8b8a8a8c20fc1ff238470fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 241 := .of 0x6ae190462523463120641cab93f12ea2e626a48bf9be19036afdfe238c74f351f73eef3212c27f8a8f4e8bce9a9aece20bc17f8d8f4e9822644ef060461610d0463646463050463ce0504644e6364644e1f23e4f63567ee924fc9ef1ba375f8b1b2b68f22ec84f9de1c9b6efc4e872e20840ef24a492f120a8b8a8c8c1808a20ec1df23f47efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 242 := .of 0x72e63531304644e1464630e0641c4386f5ae66bed3e267487f9be19336ef16e209c15f23c47af46162434e6219434f9d4e89b8e4ea820dc1bf8a8b8bece921f440f363544e0d04620704630d0463ce63640503644e1f43e8f62c6e8d4e8c8d8a1b0362f1f5bedf23a499f9de1cb372fc4e3bea3e8bae25049ef0e0a8b8a8a8c4e130a8b20ec1dfba236c6df203c0cf8de972e1fcbf4f208c10fdce8a2eebbe90e39e69eedee3ce4565eec20b415f
instance : G 243 := .of 0x72e0704630f0463160641c5387f19e626b48df9be19036afc6e20b418f23546cf04046261ce641213c29f820ec1df820bc17f8a8b8e4ebce922cc5bf2646462644e0b04630f04616464ce64644e6363ce641f2be5f54ce8ee8a8ece8c0408a1b8372f1f43eaf230c87f9de1c9b6efd820840df24ec9af160a8b0f0a8b0608a20ec1df238c71f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 244 := .of 0x72e05046313046134630c0641c638af59ed3e26147ff9be199376f16e56209414f23a476f4646241f63ecf5c6e821742ef9bce89b20ec1dfd4ec8dce89226c4ff2646463611504630b04634e646364ce64644e651f3be7f61afb5ef24e49df65a6e820a414f9c8a8a1b3368f1f63eef89237491f9de1ce37afc4e3bec1e24d498f0c0a8b8a8d130a8b0408a20fc1ff23bc7afbde6be8de4aecae614e20ac13f208c11f852e58e46deabe5eec6e364666e46bce20cc18f
instance : G 245 := .of 0x72e170463531a0641c8b8ff1f6bebf26e48ff9be18d366fffe23bc7af4646261ce121542cf8a820bc17f8b820a414f8cceccce208410f9226c4ff264616461090463630b0463ce070464ce646463651a4347f24d49bf32367ee9ece8c8a8a1b0363f22e484f9de1c836afc2e20ac13f24bc95f1a0a8b8b1608a20ec1df240480fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 246 := .of 0x72e110461346434ce160641c4386f0ae6d2ebbe268488f9be19036af2ee20a416f23c47af04046351f73eef621442af920ec1dfc8f4e98d4e89ac4e820ac15f89223c49f20904610b04630f046164634e0502634e1f3be7f518ee8209412f8b0408a1af360f1f53ecf23a49af9de1c9b6efdde53e42e8208c0ff2514a0f160a8bce8a8a8d0e08a20f41efa823ec7dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 247 := .of 0x988ae520904630904630f04630c0641c838ef12ea2e626d48ff9be18d366fdfe23b479f361f73eef4ce21442af8a8b820d41af8209c13f8c4e8ccea922f460f2646164630904630d0462644e0704644e6364644e1f13e2f63567ee9251ca2f1b8371f8b1b0b64f230488f9de1c836afc4e872e20840ef24c496f0c0a8b0f0a8b090a8b090a8c20ec1df23f47efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 248 := .of 0x2070463610b046364641d8baff8dcebce8209c13f8acce98b9208c11fbce8ae09046353420904636434ce100641c3384f42e634e20bc15f6268c88f9be19036af1ee209c15f23d47cf4646151f63ecf5bee821b436f98228c53f100461ce6464644e63ce651f3be7f6296e820a414f8d8a8a1aeb5ff1f5bedf23b49cf9de1c9b6efdce81f5be9fd4e8d2e251ca1f100a8bce8a8b090a8c8b8b0608a208410fa208c11f237c6ff205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 249 := .of 0x72e1b04636431100641c037ef2ae644e20cc17f6269c8af9be19036af1f7bf1f20a416f240482f040461324e68ee9214c29f8f4e89cbcedce210420f8e4e89227c51f26464611104630b0461050464ce63ce624e64651f2be5f4ce1c6e8e4e8d0408a1ac35af1f53ecf23d4a0f9de1c9b6efcce81f4be7fc4e8eae2544a6f100a8d8a8b1a08a20f41ef238470f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 250 := .of 0x2090463630b046364641d93b0f8dcebce820b416f8bd4e20a414fc4e8ae0b0463530b04636434ce050463080641c2b83f5ae673ecbe26ac8cf9be19036af1ee208c13f23dc7df4636251f73eef4bee8214428f8ece98228452f060463070461ce62636463ce1f33e6f51abb56f251ca4f96e8209412f8c8b8a1aeb5ff1f6beff23b49cf9de1c9b6efbce43e9be8bae251ca1f080a8b050a8bce8a8b0b0a8b8b0808afcea209412f237c6ff20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 251 := .of 0x72e0904630f046242160641c738cf1f6bebf271493f9be18a362fffe23d47df4646261ce121542cf8a8208c11f8a8a820e41cfcc4ef4ecce89228c53f264616463110463090463ce070464ce646463651a2343f24f49ff32367ee9ece8c8a8a1ae35ff22fc88f9de1c6b66fc2e20ac13f24dc99f160a8c8c0f0a8b0808a20fc1ff241c83fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 252 := .of 0x988ae521104636434ce130463060641c6b8bf1f5be9f273c96f9be18735ef208c14f23e47ff040464ce296e820e41cf8c820ec1df89c8208c11fbce820ec1df89227c51f20f0463646311046163050464ce646264631f1be3f32aee8bce0408a1acb5cf23048af9de1c5362fcae20bc15f24ec9bf060a8b130a8bce8a8b110a8c210420f23cc79fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 253 := .of 0x6ae1b0462523463140641c7b8df12ea2e6270493f9be18a362fdfe23bc7af351f73eef321442af8a8f4e8bce9a9af4e20d41af8d8f4e98228c53f060461610f0463646463050463ce0704644e6364644e1f13e2f63567ee9253ca6f1b636df8b1aeb60f231c8cf9de1c6b66fc4e872e20840ef24e49af140a8b8a8c8c1a08a20fc1ff242484fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 254 := .of 0x2070463610b046364641d73acf8e4ebce8209c13f8acce98b9208c11fbce8ae09046353420904636434ce120641c1b81f42e634e20bc15f626bc8cf9be18d366f1ee209c15f23ec7ff4646151f63ecf5bee821cc39f9822a456f120461ce6464644e63ce1f33e6f536596e820a414f9d8a8a1ac35af1f5bedf23cca0f9de1c836afdce81f5be9fd4e8d2e2544a6f120a8bce8a8b090a8c8b8b0608a208410fa208c11f239472f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 255 := .of 0x988ae5219046134630d0463060641c6b8bf1f6bebf274497f9be18735efffe23dc7ef464626237c70f1c6b8cf420e41ef8c820a414fdbcefce98214c29f8922a456f21d046309046163050464ce646464ce631f13e2f42c6e8a8c8a8a1acb5cf23148cf9de1c5362fc2e20ac13f24f49cf060a8b0d0a8b8a8d190a8c210c21f242484fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 256 := .of 0x988ae5219046134630d0463060641c6b8bf1f6bebf274497f9be18735efffe23dc7ef464626237c70f1c6b8cf420e41ef8c820a414fdbcefce98214c29f8922a456f21d046309046163050464ce646464ce631f13e2f42c6e8a8c8a8a1acb5cf23148cf9de1c5362fc2e20ac13f24f49cf060a8b0d0a8b8a8d190a8c210c21f23bc77fb6e203c0dfa6e7be50e206405fc8cae32e7ae89be5201406f55e666e562ce6208410f20bc16f
instance : G 257 := .of 0x72e190463531c0641c5b89f1f6bebf274497f9be18735efffe23ec80f4646261ce1216c2ff8a820bc17f8b820bc17f8cceccce208c11f9229454f2646164610b0463630b0463ce090464ce6464636519f33df2514a3f32367ee9ece8c8a8a1ac35bf23148cf9de1c5362fc2e20ac13f24fc9df1c0a8b8b1808a20fc1ff243486fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 258 := .of 0x988ae521b04630d04630a0641c5b89f1f6bebf274497f9be18735efffe23ec80f4646264634e2212426f8c4e820cc19f8211c23f8cced9233468f264611304630d04636461646464ce646464ce6363651f0be1f6196e8d4e8a8c8a8a1ac35bf23148cf9de1c5362fc2e20ac13f24fc9df0a0a8b0d0a8b1b0a8c211422f23cc79fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 259 := .of 0x988ae520904630b04630f04630e0641c5388f12ea2e6273497f9be18735efdfe23e47ff361f73eef4ce215c2df8a8b820d41af820b416f8c4e8ccea9232466f2646164630b04630d0462644e0904644e6364644e1f03e0f63567ee9255caaf1b4369f8b1acb5cf233490f9de1c5362fc4e872e20840ef25049ef0e0a8b0f0a8b0b0a8b090a8c20fc1ff242484fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 260 := .of 0x264621debbbf98c8a8a2e346264610d0462523463160641c037ef5ae66bed3e270493f9be18a362f16e209c15f240482f46162534e620f420f9210420fbbcefcea8a820cc19f98227450f10046364646311046163ce63640503644e1f2be5f62c6e8d4e8c8d8a1aa356f1f5bedf23eca5f9de1c6b66fc4e3bea3e8bae2564aaf160a8b8a8c8c0d0a8d8a8c20fc1ffab23a474f203c0cf8de972e1fcbf4f208c10fdce8a2eebbe90e39e69eedee3ce4565eec20b415f
instance : G 261 := .of 0x30f04631dbbb5f98ad4e20cc19f9c88ae54530d046242646463150463060641c5388f1f6bebf27749bf9be18435afffe23f481f4646264320e41ef8c8210420f8c4ec922e45ef2646311046163050464ce646464ce631f13e2f42c6e8a8c8a8a1aab58f232c90f9de1c3b5efc2e20ac13f2514a0f060a8b150a8b8a8a8c8c0d0a8b20bc17fadce243c87feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 262 := .of 0x988ae511904631a0641bb374f4ae673ee3e272495f9be18735ef06e20b418f24548cf461523462ce5212c27f8dad820bc17f8211c23f9c4ea8231c65f464611304630b0405016464ce646264626364651f13e2f518ee8dce8a8c8d8a1a6b4ff1f43eaf2414abf9de1c5362fd4e2be9be8cae259cb1f1a0a8b190a8d210c21f23d47afdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 263 := .of 0x72e09046311046242180641c4386f1f6bebf27749bf9be18435afffe240483f4646261ce1216c2ff8a8208c11f8a8a820fc1ffcc4efcecce8922b458f264616463130463090463ce090464ce6464636519d339f2534a7f32367ee9ece8c8a8a1aa357f232c90f9de1c3b5efc2e20ac13f251ca1f180a8c8c110a8b0808a210c21f244c89fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f

instance : G 264 := .of 0x988ae521304636434ce130463080641c3b85f1f5be9f279c9ef9be181356f208c14f241485f040464ce296e820fc1ff8c820ec1df89c8209412fbce8210420f8922a456f2110463646311046163070464ce646264631f0be1f32aee8bce0408a1a8b54f233492f9de1c235afcae20bc15f252ca3f080a8b130a8bce8a8b130a8c211422f23fc7ffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 266 := .of 0x988ae51190463150463080641c3b85f12ea2e627649bf9be18435afdfe23fc82f3604e24521442af8c9210420f820ec1df8a8dcea8233c69f040463ce0f0463110461630704644e636463ce1efbdff437ee8a8208410f8b1ab359f234c94f9de1c3b5efc4e872e20840ef251ca1f080a8b150a8b190a8d210c21f243c87fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 267 := .of 0x988ae52150463643253110463080641c4386f1f6bebf27a49ff9be181356fffe240483f4646254520fc21f8c920d41afb9208c11fa9bce8211c23f8922b458f21304636464610d046163070464ce646464ce631f03e0f42c6e8a8c8a8a1a8b54f234494f9de1c235afc2e20ac13f2534a4f080a8b110a8b8c8a8b150a8c211422f24548afeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 268 := .of 0x72e635213046354531c0641bab73f12e6c3ee3e275499f9be18435af06e209c15f245c8df3643251ce621442af9a920ec1df8bce8210420fa9208c11fa9bece922444af3636111046364630f0463ce05046162646252641f13e2f52568ee9ece8c8a8b1a4b4bf1f5bedf242caff9de1c3b5efd4e2be4be820840ef25bcb5f1c0a8b8a8b130a8cab210420f23fc7ffdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 269 := .of 0x72e626463531304613463180641c3384f1f6bebf27a49ff9be181356fffe241485f4646241ce4216c2ff8a8208c11f9bce89b211422f208410fb8bce8aece9225c4df364646363190463070463ce090464ce6464636519b335f2554abf32367ee9ece8c8a8a1a8353f234494f9de1c235afc2e20ac13f253ca5f180a8b8a8d130a8b8b8a8c211c23f24648cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 270 := .of 0x988ae521d04630d04630c0641c2b83f1f6bebf27a49ff9be181356fffe241c86f4646264634e2213c29f8c4e820cc19f8213426f8cced923646ef264611504630d04636461050464ce646464ce6363651efbdff6196e8d4e8a8c8a8a1a8353f234494f9de1c235afc2e20ac13f253ca5f0c0a8b0d0a8b1d0a8c212424f23fc7ffbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 271 := .of 0x72e07046243530d0463531e0641c3384f12ea2e627949ff9be181356fdfe240483f361f73eef2215c2df8a820d41af8b820cc19fab209412fbd4ea9e4e89226c4ff26464626463630d0463630d0463ce0904644e6364644e1efbdff63567ee9259cb2f1b0361f8b1a8b54f236498f9de1c235afc4e872e20840ef2544a6f1e0a8b8b0d0a8b8b8c0608a211422f24648cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 273 := .of 0x988ae511904635342420d0463080641c2b83f1f6bebf27d4a3f9be17e352fffe241c86f4646254520fc21f8c920a414fbafcea8b9b8215c2bf9822cc5bf1a04636364630b046163070464ce646464ce631f03e0f42c6e8a8c8a8a1a6b50f235c98f9de1c0b56fc2e20ac13f2554a8f080a8b0d0a8c8c8b8b190a8d212424f246c8dfeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 274 := .of 0x72e63531b046309046354530a0641b9370f1ae6bbee3e27849df9be181356f06e209c15f247490f3545361ce4213c29f8c8bcea209c13f9214c29f9ac4eb9b20bc17f922544cf363644e1704630904636463610504616261646363651f03e0f6296e8ece8b8a8b1a3348f1f5bedf2444b3f9de1c235afd4e2be53e8fae25d4b8f0a0a8b8a8b090a8b1b0a8b8b212424f241482fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 275 := .of 0x72e0504631704613463180641c1b81f1f6bebf27d4a3f9be17e352fffe242c88f4646241ce4218432f8a8f4e9bce89b213426f208410fb8cce8922dc5df26462621b0463050463ce0b0464ce6464636519832ff2574aff32367ee9ece8c8a8a1a634ff235c98f9de1c0b56fc2e20ac13f255ca9f180a8b8a8d170a8b0408a211c23f247c8ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 276 := .of 0x988ae52631b04631e0641c1380f1f6bebf27d4a3f9be17e352fffe243489f4646264234e621542cf9d820d41af821742ef89c9237c71f11b04630d046161070464ce646464ce6363651ef3def6196e8d4e8a8c8a8a1a634ff235c98f9de1c0b56fc2e20ac13f255ca9f1e0a8b1b0a8b8c212c25f241482fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 278 := .of 0x988ae511b04631504630a0641c0b7ff12ea2e627c4a3f9be17e352fdfe242c88f3504e543215c2df8c8210420f8210420f9a9dce98236c6ff040463ce110463110461630904644e636463ce1eebddf437ee8a8208410f8b1a7351f237c9cf9de1c0b56fc4e872e20840ef255ca9f0a0a8b150a8b1b0a8d211c23f246c8dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 279 := .of 0x988ae521704636432521e0641c1380f1f6bebf2804a7f9be17b34efffe243489f46462545210422f8d920d41afba209412fa9bce8213426f8922dc5df21504636464630f046161070464ce646464ce631ef3def42c6e8a8c8a8a1a4b4cf23749cf9de1bf352fc2e20ac13f2574acf1e0a8c8c8a8b170a8c212424f248490feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 280 := .of 0x72e05046311046134631e0641b7b6df12e6c3ee3e27b4a1f9be17e352f06e209c15f248c93f3646241ce4215c2df8a820ec1df9bce89b20ec1df209c13fb8cce8922cc5bf26462621504630f0463ce07046162646262641efbdff52568ee9ece8c8a8b1a0b43f1f5bedf245cb7f9de1c0b56fd4e2be4be820840ef25fcbdf1e0a8b8a8d110a8b0408a212424f242c85fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 281 := .of 0x72e1d046353200641bfb7df1f6bebf2804a7f9be17b34efffe244c8cf4646261ce1219c35f8a820bc17f8b820ec1df8cceccce209c13f922e45ef2646164610f0463630b0463ce0d0464ce64646365195329f2594b3f32367ee9ece8c8a8a1a434bf23749cf9de1bf352fc2e20ac13f257cadf200a8b8b1c08a211c23f249492fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 283 := .of 0x72e07046243530f046353200641c037ef12ea2e627f4a7f9be17b34efdfe243489f361f73eef2217430f8a820d41af8b820e41cfab209c13fbdcea9e4e89228c53f26464626463630f0463630d0463ce0b04644e6364644e1eebddf63567ee925dcbaf1ac359f8b1a4b4cf2394a0f9de1bf352fc4e872e20840ef2584aef200a8b8b0f0a8b8b8c0608a212424f249492fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 284 := .of 0x72e635317046134631e0641bf37cf1f5be9f282caaf9be17834af208c14f245c8ef040464ce296e8210420f8d820d41af8bcec9209c13f214428f8b89fce9227c51f1631d04630d046161070464ce6462646363641ef3def62cee8bce0408a1a2b48f237c9ef9de1bdb4efcae20bc15f258caff1e0a8b8a8d170a8b8b213c27f244488fe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 285 := .of 0x72e646463110461346431220641bfb7df1f7bedf283cacf9be17834afefe24448bf463624b6e820f41ef8ab20ec1df20a414f98d4e89a20fc1ff8c4e8922dc5df264632d0463ce0b0464ce6152531efbdff4225ccbaf1a8351f8c8b8a1a2b48f239ca2f9de1bdb4efbae209c11f259cb1f220a8d8a8a8d110a8b9a9a212424f24ac95fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 286 := .of 0x72e635317046134631e0641bf37cf1f5be9f282caaf9be17834af208c14f245c8ef040464ce296e8210420f8d820d41af8bcec9209c13f214428f8b89fce9227c51f1631d04630d046161070464ce6462646363641ef3def62cee8bce0408a1a2b48f237c9ef9de1bdb4efcae20bc15f258caff1e0a8b8a8d170a8b8b213c27f24ac95fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 287 := .of 0x72e09046311046242200641be37af1f6bebf2834abf9be17834afffe24648ff4646261ce1219c35f8a820bc17f8a8a820fc1ffcc4e209c13fcce8922f460f2646164631304630d0463ce0d0464ce64646365193325f25b4b7f32367ee9ece8c8a8a1a2347f238ca0f9de1bdb4efc2e20ac13f259cb1f200a8c8c110a8b0808a212c25f24ac95fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 288 := .of 0x988ae521704636434ce1104630e0641bdb79f1f5be9f285caef9be175346f208c14f247491f040464ce296e8213426f8b820ec1df89c820a414fbce8213426f8922f460f21504636463110462620b0464ce646264631eebddf32aee8bce0408a1a0b44f2394a2f9de1bc34afcae20bc15f25acb3f0e0a8b110a8bce8a8b170a8c213426f245c8bfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 290 := .of 0x988ae511d04631504630c0641bdb79f12ea2e62824abf9be17834afdfe245c8ef3604e245217430f8c9210420f8211c23f8a8dcea8239c75f040463ce130463110461630b04644e636463ce1edbdbf437ee8a8208410f8b1a3349f23aca4f9de1bdb4efc4e872e20840ef259cb1f0c0a8b150a8b1d0a8d212c25f249c93fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 291 := .of 0x988ae52190463643252200641be37af1f6bebf2864aff9be175346fffe24648ff46462545211c25f8d920d41afba209c13fa9bce8214c29f89230462f21704636464630f046161090464ce646464ce631ee3dcf42c6e8a8c8a8a1a0b44f23a4a4f9de1bc34afc2e20ac13f25b4b4f200a8c8c8a8b190a8c213426f24b496feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 292 := .of 0x72e2304636464613463120641b4b67f12e6c3ee3e2814a9f9be17834af06e209c15f24bc99f3643251ce6217430f9a9c4e8bce89ad4eece217c2ff8cce89232c67f264611b04630904636463ce09046162646262641eebddf52568ee9ece8c8a8b19cb3bf1f5bedf248cbff9de1bdb4efd4e2be4be820840ef263cc5f120a8b8a8d8a8a8b2208a213426f245c8bfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 293 := .of 0x72e6264635317046134631c0641bd378f1f6bebf2864aff9be175346fffe247491f4646241ce4219c35f8a8208c11f9bce89b214428f209412fb8bce8afce9229c55f3646463631d0463070463ce0d0464ce64646365191321f25d4bbf32367ee9ece8c8a8a1a0343f23a4a4f9de1bc34afc2e20ac13f25bcb5f1c0a8b8a8d170a8b8b8a8c213c27f24c498fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 294 := .of 0x988ae522104630d0463100641bcb77f1f6bebf2864aff9be175346fffe247c92f4646254334e6216c2ff9c4e820cc19f8219432f9ab923c47af44e1d04630d04636461090464ce646464ce6363651edbdbf6196e8d4e8a8c8a8a1a0343f23a4a4f9de1bc34afc2e20ac13f25bcb5f100a8b0d0a8b210a8c214428f245c8bfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 295 := .of 0x72e626464631904613464311a0641bdb79f12ea2e62854aff9be175346fdfe245c8ef361f73eef3218c33f8a8f4e89ad4e208410f98213426f8cad4e8a89231464f305046361270463ce0d04644e6364644e1ee3dcf63567ee9261cc2f1a8351f8b1a0b44f23c4a8f9de1bc34afc4e872e20840ef25c4b6f1a0a8d8a8a8d190a8b8a8a8c213c27f24c498fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 297 := .of 0x988ae511d0463525234630b04630c0641bcb77f1f6bebf2894b3f9be172342fffe247c92f46462545212c27f8c9208c11fbbce208c11fa8a8b9218c31f98231c65f1e04636463646463070461630b0464ce646464ce631ee3dcf42c6e8a8c8a8a19eb40f23bca8f9de1bab46fc2e20ac13f25d4b8f0c0a8b0b0a8b8a8c8c8b1d0a8d214428f24cc99feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 298 := .of 0x72e2504636464613463120641b3364f12e6c3ee3e2844adf9be175346f06e209c15f24d49cf3643251ce6217430f9d9c8bce89ad4eece219432f8cce8923446af264611d046309046361610904616264626264651ee3dcf528ee8ece8c8a8b19b338f1f5bedf24a4c3f9de1bc34afd4e2be4be820840ef2654c8f120a8b8a8d8a8a8b2408a214428f24748efdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 299 := .of 0x72e1b04613464310f0463100641bcb77f1f7bedf289cb4f9be172342fefe247491f463624b6e8210c21f89b20e41cf20a414f98d4e89ac8213c27f89230c63f21504611b0464ce0d0464ce616263641edbdbf619d339f260cc2fd6e8c8b8a19f341f23ccaaf9de1bab46fbae209c11f25d4b8f100a8b0f0a8d8a8a8d1a08a214c29f24dc9bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 300 := .of 0x988ae521904636434ce1304630e0641bab73f1f5be9f28bcb6f9be16f33ef208c14f24a497f040464ce296e8214428f8c820ec1df89c820ac15fbce8214c29f89231c65f21704636463110461630d0464ce646264631edbdbf32aee8bce0408a19cb3cf23c4aaf9de1b9342fcae20bc15f25ecbbf0e0a8b130a8bce8a8b190a8c214428f248c91fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 303 := .of 0x988ae521b04636432531104630e0641bb374f1f6bebf28c4b7f9be16f33efffe249495f4646254521442af8c920d41afb920a414fa9bce821642cf89232c67f21904636464610d0461630d0464ce646464ce631ed3daf42c6e8a8c8a8a19cb3cf23d4acf9de1b9342fc2e20ac13f25f4bcf0e0a8b110a8b8c8a8b1b0a8c214428f24e49cfeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 304 := .of 0x72e1b0461346153240641ba372f1f7bedf28ccb8f9be16f33efefe249c96f463523b6e8210c21f8a820ec1df9ba920ac15fbcea9821642cf89232466f22304630f0463ce0d0464ce616263641ed3daf6465d6e8c9b8a19cb3cf23e4aef9de1b9342fbae209c11f25fcbdf240a8b8d8a8d1a08a21542af248c91f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 305 := .of 0x72e1b0461346153240641ba372f1f7bedf28ccb8f9be16f33efefe249c96f463523b6e8210c21f8a820ec1df9ba920ac15fbcea9821642cf89232466f22304630f0463ce0d0464ce616263641ed3daf6465d6e8c9b8a19cb3cf23e4aef9de1b9342fbae209c11f25fcbdf240a8b8d8a8d1a08a21542af249492f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 306 := .of 0x72e1b0461346153240641ba372f1f7bedf28ccb8f9be16f33efefe249c96f463523b6e8210c21f8a820ec1df9ba920ac15fbcea9821642cf89232466f22304630f0463ce0d0464ce616263641ed3daf6465d6e8c9b8a19cb3cf23e4aef9de1b9342fbae209c11f25fcbdf240a8b8d8a8d1a08a21542af24c498fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 307 := .of 0x72e626464631b04613464311c0641bab73f12ea2e628b4b7f9be16f33efdfe248c94f361f73eef321a436f8a8f4e89ad4e208c11f98214c29f8cad4e8a89233c69f305046361290463ce0f04644e6364644e1ed3daf63567ee9265ccaf1a4349f8b19cb3cf23f4b0f9de1b9342fc4e872e20840ef2604bef1c0a8d8a8a8d1b0a8b8a8a8c214c29f24f49efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 308 := .of 0x6ae21046354530d046254530e0641ba372f12ea2e628b4b7f9be16f33efdfe249495f3604e346218c33f9c8a820cc19fabced4e213426f9ad4ef4e98233468f060463ce15046364630f0462630d04644e636463ce1ecbd9f437ee8a8208410f8b19d33df23f4b0f9de1b9342fc4e872e20840ef25fcbdf0e0a8b8a8c0d0a8b8a8b2008a214c29f24fc9ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 309 := .of 0x72e1704636461346431260641b9b71f1f7bedf28fcbcf9be16c33afefe24a497f463624b6e8212424f8ab20ec1df20b416f98d4e89abce8213426f89232c67f21504631d0463ce0f0464ce6162631ecbd9f42264ccaf1a0341f8c8b8a19ab38f23fcb2f9de1b7b3efbae209c11f261cc1f260a8d8a8a8d8a8b1608a21542af250ca1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 310 := .of 0x72e23046243421e0641b0b5ff1ae6bbee3e28a4b5f9be16f33ef06e209c15f24fca1f3545361ce5218432f8da20a414f9a9b209412fa8217c2ff9cce8923446af264611d0463630b0461610b04616261646363651ed3daf6296e8ece8b8a8b197330f1f5bedf24d4cbf9de1b9342fd4e2be53e8fae2694d0f1e0a8c8b8c2208a21542af24a494fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 311 := .of 0x72e09046319046242200641b836ef1f6bebf28f4bbf9be16c33afffe24c49bf4646261ce121cc3bf8a8208c11f8a8a8215c2bfcc4e209c13fcce8923546cf2646164631b0463090463ce110464ce64646365189311f2634c7f32367ee9ece8c8a8a19a337f23ecb0f9de1b7b3efc2e20ac13f261cc1f200a8c8c190a8b0808a214c29f250ca1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 312 := .of 0x988ae521b04636434ce130463100641b7b6df1f5be9f291cbef9be169336f208c14f24d49df040464ce296e8215c2bf8c820ec1df89c820b416fbce821642cf8923446af21904636463110461630f0464ce646264631ecbd9f32aee8bce0408a198b34f23f4b2f9de1b633afcae20bc15f262cc3f100a8b130a8bce8a8b1b0a8c21542af24bc97fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 315 := .of 0x988ae521d0463643253110463100641b836ef1f6bebf2924bff9be169336fffe24c49bf46462545215c2df8c920d41afb920ac15fa9bce8217c2ff8923546cf21b04636464610d0461630f0464ce646464ce631ec3d8f42c6e8a8c8a8a198b34f2404b4f9de1b633afc2e20ac13f2634c4f100a8b110a8b8c8a8b1d0a8c21542af2514a2feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 316 := .of 0x72e1d0461346153260641b736cf1f7bedf292cc0f9be169336fefe24cc9cf463523b6e8212424f8a820ec1df9ba920b416fbcea98217c2ff89234c6bf22504630f0463ce0f0464ce616263641ec3d8f6465d6e8c9b8a198b34f2414b6f9de1b633afbae209c11f263cc5f260a8b8d8a8d1c08a21642cf24bc97f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 317 := .of 0x72e1d0461346153260641b736cf1f7bedf292cc0f9be169336fefe24cc9cf463523b6e8212424f8a820ec1df9ba920b416fbcea98217c2ff89234c6bf22504630f0463ce0f0464ce616263641ec3d8f6465d6e8c9b8a198b34f2414b6f9de1b633afbae209c11f263cc5f260a8b8d8a8d1c08a21642cf24c498f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 318 := .of 0x72e1d0461346153260641b736cf1f7bedf292cc0f9be169336fefe24cc9cf463523b6e8212424f8a820ec1df9ba920b416fbcea98217c2ff89234c6bf22504630f0463ce0f0464ce616263641ec3d8f6465d6e8c9b8a198b34f2414b6f9de1b633afbae209c11f263cc5f260a8b8d8a8d1c08a21642cf24f49efc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 319 := .of 0x988ae520904631504631904630e0641b636af12ea2e62914bff9be169336fdfe24d49df361f73eef4ce218432f8c4e8a8210420f8212c25f8c4e8ccea9241484f264616463150463110463ce64630d04644e6364644e1eb3d6f63567ee9269cd2f1a0341f8b198b34f2424b8f9de1b633afc4e872e20840ef2644c6f0e0a8b190a8b150a8b090a8c214c29f2514a2fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 320 := .of 0x6ae23046354530d04625453100641b736cf12ea2e62914bff9be169336fdfe24c49bf3604e64321a436f8c8a820cc19fbbcedce213426f9ad4e208c11f98235c6df080463ce15046364630f0462630f04644e636463ce1ebbd7f437ee8a8208410f8b199335f2424b8f9de1b633afc4e872e20840ef263cc5f100a8b8a8c0d0a8b8a8b2208a215c2bf252ca5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 321 := .of 0x72e1904636461346431280641b6b6bf1f7bedf295cc4f9be166332fefe24d49df463624b6e8212424f8db20ec1df20bc17f98d4e89abce8214c29f8923546cf21704631d0461610f0464ce6162631ebbd7f42268cd2f19c339f8c8b8a196b30f242cbaf9de1b4b36fbae209c11f265cc9f280a8d8a8a8d8a8b1808a21642cf253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f

set_option maxHeartbeats 3200000 in
private theorem good56 : Good 56 := by
  apply compressed (by decide) 0x740a0781207011080260900109c2e084130ac140c4150d01a0d4190bc180b0170941607c0d0c00f0dc100d80e0cc0c0b40b08c320a81b0a0290880901006008050000301c08 0x74090781307012088290a0110a83208c140b4150cc160d81b0d41a0bc190b0180941707c0c0c00e0dc0f0d00d0c40b0ac0a0842e09c10090260800800805000040040301807 0x5c1508c2504c0e09c190842c0441f0a40d0280b0b4300742f03c090ac3106c350dc3303024088200781c098280a8340c816060140681204036020000040601007008050b803 0x5c2508c1509c2c04c190840e0a41f0442d0c02f0340a0740b0ac3103c0906c350dc33090220801e070260a02a0d0320b80c058180501a048100d80800001018040080700c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good59 : Good 59 := by
  apply compressed (by decide) 0x1702c190301c0ac000942c0a4320b4240740e0840f0d0100dc150e8140cc130a012088110680d0600308005098060e00a0e4090d80808c0707c270c4350582e0c02a0bc1e0101b00801 0x170301b0341e0bc0b0a8300b8350c42707c0f08c100d8110e4160e8150cc140a013088120680e0600208004098050e0090dc080d00708406074240b432028290b0250ac1c00c1900400 0x2504c1509c110282908c3002c07014080bc320d4060c421030170cc2e03c1f0ac19034040b4360081d0e01b0e8090982408820078280a82c070370e4140481003816060030680100034 0x2509c1504c290c01108c0a0bc320d43102c0701433020210b8170180c0ac1f03c190b436034040e01d0081b0e826090220801e0a02a0b01c0dc390d009050120400e0581800c1a00400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good60 : Good 60 := by
  apply compressed (by decide) 0x7c0c09415080140842909c040a833088160b8170c8180e01b0e41d0d81c0bc1a0a019098100c4120d4130ec110e80f0d00e0c00d090370b41e0ac2c08c0b0180900c0700008004020140a 0x7c0b094160801508c2c0ac140b437090170c0180d0190e81c0ec1e0d81d0bc1b0a01a0980f0c4110d4120e4100e00e0c80d0b80c088330a81309c290840a0100800406000070080301409 0x641709c290402506c150c02b0741308c2d03c0c034310d0210cc1f0e41102c2f0d4370ec0e098240a0220802a0b02e0e0360681c0601e058140483a0280002004018090043201c0200c05 0x9c29064170c02506c2b040150742d08c130c4340cc0f030210341f0e42f0d41102c370ec2609028088200a82c0b8380d8320381a0701807816050120e80a0000801006004090080301c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good61 : Good 61 := by
  apply compressed (by decide) 0x1d0481f04c220ac000a02c09c23054310583505c3806c390683406426060200501e0182901c2e02032024360283b0303c044100e80f0dc0e0cc0d0942a0c01c0b42f0900b084050080300404 0x1d04c21050240bc120b4300a8250583305c370603a0703906c3406826064200541e014290182e01c32020360243b02c3c0400f0e00e0d40d0c40c08c270b0110a02b0880a07c040000200403 0x16060130a82c0441a0b82803c1c0c00b0201e024340dc0c080350cc26034070c838014240e8220f00a0ac2909c250b42f0c4230e43b0541404810038170181906c1d07c21010000080300436 0x160602c0a8130b81a044280c01c03c340dc1e0d40b0203308009030260c838034070e824014220f02b0a4270942d0bc3108c390ec3602815050120400e05c060641b0741f084040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good62 : Good 62 := by
  apply compressed (by decide) 0x7c06094090ac0f0800e0600d064260c41e0c821074000882a0cc1a0402e0443804c390583c054340502d0482c02c3d0303b0283a0203001c1c0dc2f0a02405c270d8230d42906c050080300404 0x7c05094080ac100800f0600e06c290d4230d8270900d0a02f0dc1c044300483a0503b05c3c058340542d04c2c0283d02c390243801c2e0181a0cc2a0881d030210c81e0c426064040000200403 0x6020058140882403c0901c1e0a42f0c412038260701a0e42a0180d028320ec0c0202b0b8370f4300b410014280cc3502c2107c1d08c1b094270e0360d017064150e8130443c01000008030042c 0x602008824058140a42f0c41e03c0901c260a8120701a0e40e0c82b0b8060ec2d0c00d028370f408030280cc10014350841f0742306c2509c380d8340b00b05c190543a04c110f0040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good63 : Good 63 := by
  apply compressed (by decide) 0x1d0481f04c220ac000a02c0dc2708c150c4160d0170e81b0ec1a0e01909818080140780601c290202e024320283502c390343e0443c0403603c33038250a83d0c01c0b42f0900c084050080300404 0x1d04c21050240bc120b4300f42a094160cc170d8180f01c0ec1b0e01a0981908015078050182901c2e0203202435028390303e0403a03c34038310342309c370b0110a02b0880b07c040000200403 0x16030140ac2d060290d4120682f0401c0c40b0201e024360e40d080370d027038070cc3a014250f0230f80a0b02a0a0260b8300c8240ec3d054130440f05c060641b0741f08422010000080300438 0x160d42d0ac14060290302f068120c41c040360e41e0dc0b0203408009034270cc3a038070f025014230f82c0a8280982e0c0320903b0f4380281504c1103c170181906c1d07c21088040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good64 : Good 64 := by
  apply compressed (by decide) 0x78060b8110901006825000220982c0c0280b42006c1207c140cc150dc170ec180f8160e8130bc080d00a0e00b0f00d0fc0f0f40e0e40c0d40908407074230c82b0d8310a81909c29070050080300404 0x78050b8120901107029040270a8310d82b0c82307413084150d4160e4180f4190f8170e8140bc070d0090e00a0f00c0fc0e0ec0d0dc0b0cc0807c0606c200b4280c02c0980f08825068040000200403 0x642505c1b09c230541d0a40b04c1f0ac0d028330843d0c434030090183201c350e03b03836044300b43f03c050bc39020260a0240a82c0882e0f03a06016068140701e048200403e010000080300437 0x642509c1b05c230a41d054330ac1f04c310d00b0843d0340a0c8350e00c0d8090183b0c0070b40e0443f0bc3903c05098280902a0b0220b83c0e837020180581a0501c07812080100f8040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good65 : Good 65 := by
  apply compressed (by decide) 0x190341b0381f08c2a0b4240d42b000360c420040250442e0483704c3a05c400582c054290501c03c1a00c1e010320183b01c3f0303c02c390283002427020220e03e0d0180f4280cc2f098210141d00801 0x190381d03c210982f0cc280f4340343e0e022044270483004c390503c0604005c2c058290541c0401a0081e00c320143b0183f02c3a028370242e0202501c200c4360ac0c0d4240b42a08c1f0101b00400 0x280600c024160682a0500d0b0340dc0b01c1c0cc120182e0e4260d83a09008040050c0380ec0e010320f01e008220f8201000a0a427094230ac2d0bc310843d0fc17054130440f0641b00c1d07c0100035 0x28060340dc2a068160b0330500c024360e41c0342e0e81201c2602c06090380c03b04008014320f00e0101e0f822008201002909c2508c2b0b42f0c4210f43f0d40a05c1504c1103c1906c030741f00400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good66 : Good 66 := by
  apply compressed (by decide) 0x741107c1208c2e000270ac340bc29090140a0150d8170e4190f81b1041a0f4180e8160801307806088070c4080d4090f00b0fc101000f0ec0e0e00d0a80c0982c0cc370c01c0b4320940a084050080300404 0x741208413094320442d0c0370cc2c098150a8160e0180ec1a1001c1041b0f4190e8170801407805088060c4070d4080f00a0fc0f0f80e0e40d0d80c0a00b090290bc340ac1009c2e08c0907c040000200403 0xac170642d0a41b054270bc1303031074380340807c0b0dc3c0240e0e4110d8330e80f01c350f421014250fc231040a0b02a0b8280c0260c8340903e100180581404810068060701e0802201000008030043b 0xac2d064170a41b0bc27054310e0130740c0dc3c07c39034080e83602c3303811024350f40f01c210fc25014231042c0a82e0a030098320d0240f8400ec0a06016050120401a0181c07820088040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good67 : Good 67 := by
  apply compressed (by decide) 0x1800c220142603823034200301902c1a0782f0902e0001f0c0290c42c0941b03c3a0543f058420503e04c3b048350442d0402701c340203d02440028410183c0101d0a8330e4170c8380a0360ac370841c00801 0x18008220102603c2303820034190301c084370ac3602c280e0320e4330a81d0403c0584105c420543e0503b04c350482d044270183401c3d020400243f0143a00c1b0942c0c40a0a43007c2e0902f0781a00400 0x240481409822058100802802c080100607818030090b42f0d0320702c0140d0b8070683e0ac330f04000c3a0c035038020a8360e0420282509c230841f0741b0a43d0ec390dc1305417064110fc0f1040100031 0x24098140482205828080100b42f0d032078180b02e02c08010060700c0cc2b024300683e034050f0400d43a01c030a836038020e0420942708c2107c1d06c290f43b0e4370c40a04c1505c190443f03c4100400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good68 : Good 68 := by
  apply compressed (by decide) 0x741207c130882b000280b0310e03209c2305433058390603d06c400683c0642905c200501e0182601c2e020340243a028410304203c430443f0403b03835034250a8370f8360c01c0b42f0900b084050080300404 0x7413084140902f0482d0c0360f8370a8250583505c3b0643f0704006c3c06829060200541e014260182e01c340203a0244102c42038430403d03c39034330302309c320e0310b0110a02b0880a07c040000200403 0x601a0702e0580d0c02c0501e0c8390380c048200d0380e80b020220243b0f80f0a83c0dc24040070d83f014281042610c0a0bc2d0ac310a4330d4271004205c15064130441b0181d07c2108c2501000008030043d 0x601a0702e0c0390582c0c81e0500d0e03a0d0200480e0303b0f8220f00b020370a80903c240d83f04007104280142610c2f0b42b0c4290cc3509c401083d028170541904c1106c060741f08423094040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good69 : Good 69 := by
  apply compressed (by decide) 0x1c01c3e0284305841054370503404c230401d03c1e0942a09c000ac36098330b43507c11088120c0170e4180f4191001a1100e1080d0fc0c0ec0b0c809090080843a0c4380a43c0bc2c06c2e0a020018020100300405 0x1c0183e0244305c410583705434050230441d040200a02e0b00f0bc3c0a4380c43a08412090130c8180ec190fc1a1081b1100d1000c0f40b0e40a0c0080880707c350b433098360ac270382a0941e0140000c0200404 0x1d1001b0f81f064420840c05c1008c0e0f02e0a83a0b01503c2502c080ac0a0bc32034070c42d0cc130e027044060a4340d8440241e080220903f0f43b0e4260a0370d41c06818058410501210c05000030080400430 0x1d1001f0f81b084420642e08c2a05c2c0f00c0403a038250ac150bc3203c3102c080b4330280d01c270e0130a434044060d84407820088240fc3d0ec39098280dc350c0090701a0601610414048430140000c0200404
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good70 : Good 70 := by
  apply compressed (by decide) 0xac160dc1e0d01d0a81c098310302e0c8390b0400b42707c3a0883f08c43090420843b080380683d06c45064410603c05c290c0440bc3e0d8250cc350a015028130100503c0800c100001101c120080d018010240b03814 0xac150dc1f0d01e0a81d0a035070330d83e0bc440c0290803c08c4109045094420883b084380643d068430603f05c3a058270b4400b0390c81b0b831098140201200803028050040f0001001c110100d0240602c0c03813 0x901c0b82c088360c01a098200a8320e02810c190584105c390f01d06c3a0d4371143f078150d03d0602d0bc310ac290cc421003e0942708c2107c4405000048080280c03c010183b0081300c0e0240504011034070100b 0xb8360902c0c01c08838098320a8200682810c390f0410e819058350dc170741b1143f0d03d078150b42f0c42b0a433108400f83b0602509c230841f11014000120200a030010180200c0f014130240403807040110340b
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good71 : Good 71 := by
  apply compressed (by decide) 0x1e044210482404c270c82b0002f0e0330b4280542c05c3a0603d06440068440704306c41058200501f00c2201025014350183901c3e028450404603c420383f0343c0302e02c2a0c0370ec34074310d829024260202300801 0x1e0482304c26050290d831044340ec370c02a0582e0603c0643f0684206c46074430704105c200541f0082200c2501035014390183e0244503c44038400343d0303a02c2c028280b4330e02f0402b0c8270202401c2100400 0x180682e0b0160a8300501c0c81202c340783b030070800a0e83f0200d0f0100e4360f80e0183810004088420082411028098460242d0ac2f0c4330d4290dc27104431141905c1504c1103c1b014030741f08423094010003d 0x2e068180b0300a8160c81c050340ec120780b0e83f0803c030070f8390283603410020381000e01842088041102400828098460b42b0bc310cc350a43709c4110c450f40906417054130440f06c0500c1d07c2108c2500400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good72 : Good 72 := by
  apply compressed (by decide) 0x7406090070d4081000910c17108130781207c260ac000a02c0dc270d02e0d8200502305431058380603c0643f0684506c44040460444703c410383e0343a0303302c25028220ec320e42a0f4300702d0bc29084050080300404 0x7405090060d4071000810c181081407813084290bc120b4300f42a0e4320ec22054250583305c3a0643e0684106c470704403c46040450383f0343c0303802c3102823024200d82e0d0270dc2c044280ac2607c040000200403 0x701e088200fc3d068410901802c2603c16034280cc2f10c310500e0a80a01c30020340dc0c018350c838048450b0100142e0e43b11c0908423094270f8290ac2d0f03a0741f06c1905c1504c111004211046010000080300436 0x881e070200fc3d09041068260cc180bc280c41602c0f10c0d0a830050340dc0e0d40a01c320e008030060b0450482e0e4100143b11c2108c2509c3e0a42b0b43c0e8360241d07c1b06417054130444010844118040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good73 : Good 73 := by
  apply compressed (by decide) 0x1e020200242502c410583a0503504c2e0441d048210bc260c4000b4320e42c09c380a0220543b05c3e064430684606c4706042034440404803c45038400303d028240ac3c0a8300fc37070330d8290d02301c1f0180200c0400405 0x1e01c20020250284105c3a054350502e0481f04c230d0290d8110cc370fc300a83c0ac240583d060400684506c4807047064420304403c46038430343e02c3b024220a03809c2c0e4320402d0c4260bc210181d014000080300404 0x1c088240681e098201081803c28058120a8400c42e0380b0f809030320d4100dc3c0cc3004c110282d0bc36110140202c0e046018480e80d08c2509c210a4410ac3f0f4390ec1d06c1907c1710c151144701c050000200c0400434 0x240881c0981e06820108280c4180a82e0584003c120c8350f8370cc0e02c300243c030100b42f0d8130440a1102c0e014020460e8480182309427084291042b0fc3d0e43b0d00d0741b0641f05c430544511c07014000080300404
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good74 : Good 74 := by
  apply compressed (by decide) 0x781108412090130a4400c4000b4320e4410ec2e1082a054380683c06c47070480642f0602805c25058200501f0182201c270203002c3503c46040490383e0343a0302c114340fc440f4370cc1d0d8430ac0a0980908c050080300404 0x781208c13098140ac430d8110cc370f4440fc341142c0583a06c3e07049074480682f064280602505c200541f014220182701c30028350384603c470343c0303802c2a1082e0ec410e4320b4100c4400a40909008084040000200403 0x68300c81c04c10028390f0420441803c340ec160f4360380b078120343e104200b83a0fc140243810c2c088070a8450142411c2809849030310cc350bc2d0ac290dc27110461201b0741905c1507c080182108c25010000080300440 0xc8300681c0e43c108130400a0ec340f4180443603c160f8410783a0fc0e02c200b8120343810c140242c088450a80711c2401428098490c4330d42f0b42b0a43709c44118481000c06c1d064170541f0200608423094040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good75 : Good 75 := by
  apply compressed (by decide) 0x1e044220482504c290c82f000330e03b100390b82a0543a05842060450704606c30068280642105c200501f00c23010260142d0183501c3f02043028490304a0404703c440383c0342c0c43e120410f437074340d82b02c270242400801 0x1e0482404c270502b0d834044370f4411203e0c42c0583c05c4406447074460703006c2806821060200541f0082300c260102d014350183f01c430244902c4a03c45038420343a0302a0b8391003b0e0330402f0c829028250202200400 0x180680d058320d014070360303d0780e02c120f8380f03f02807080081004303c301083b088100183a1102e0102411802098480b02a0a04a024330c42f0b4350ac370e429114471241705413044190141b00c1d07c2108c2509c0100041 0x180683d0d03205836070140f80d0783c0fc38030120380b1004308042028070ec300200f0883a110100182e1182401048098020b02a0a04a0cc310bc2d0d42b0dc390a44511c491040905c1504c110640506c030741f084230942700400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good76 : Good 76 := by
  apply compressed (by decide) 0x940c09c150881408416090180a42f0b4010c03e0d43d0d8400dc2a0683f074460784907c4a0704306c3c0642e05c2804034044380484704c4b03c48038410342c0ec450e8420e4440cc200c4320ac0b0980a08c0901006008050000301c08 0x940b09c160881508c17098190ac320c4140cc440e4420e8450ec2c06c410784807c4b0804a074430703c0682e0602803c34040380444704849038460343f0302a0dc400d83d0d43e0c0130b42f0a40a090090840800805000040040301807 0x782e0c01c08032058120b014068380d03c0e82a05c1504c220dc390ec240440e03c3d100280fc1803436104261240b12c4302447114100bc310cc2d0ac350a44209c441204607c2108c250741b0644a0300a020000040601007008050f803 0xc02e078320801c0e03c0b03a0d016068120502a0dc390ec2205c1504c240f4400fc110382803c3610418034261244312c0b114470242f0c4330b42b0d42910827110481183e0401f084230941d06c191280c0280800001018040080700c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good77 : Good 77 := by
  apply compressed (by decide) 0x1e044210482404c290c82f000330e03b100390fc2e0a8150e81611c1c12c1b1181a10c190c01809c170801407c0308804094050a0060b4070d408108091100c1280d130101240f0f00e0b0311143e120410f437074340d82b02c260282300801 0x1e0482304c260502b0d834044370f4411203e114310b0160f0171241d12c1c1181b10c1a0c01909c180801507c0208803094040a0050b4060d407108081100b1280c1300f11c0e0e80d0a82e0fc391003b0e0330402f0c829028240242100400 0x170d4190540d0dc3303c1b0c41d0303f0f40e02c13100390f8410280707c08108450402f1103c084110183b118230b40409448008271282b0a44c024360d0320c02e0b0380e82a11c4912c16050120601a014030701e08022090260a00100043 0x170d4190dc3f054330f41b0c41d1000d03c3e10439030130380b1084507c44028070f02f020100843b11811018230b44809404128270082b0a44c0d8340c8300b82c0e03a0a8471244b10c0905814048180680500c1c07820088240982800400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good78 : Good 78 := by
  apply compressed (by decide) 0x840609c070b0080d00a0e8190bc1809817090140801508c160a0310002e0c83710439100380b42906843070490784c0744806c3b0303f034420384603c4a0444d04c4b048450402b0c03d1103e11c3c0d81f0cc350a80b09409088050080300404 0x840509c060b0070d0090e81a0bc19098180901508816094170a835050330d83c11c3e1103d0c02b06c450744b07c4c078480703b02c3f03042034460384a0404d048490444303c290b43810039104370c8130b8310a00a08c08080040000200403 0x68280601c0a82603c1e058110b0200cc31088100480e090450c8300d00d0284702c350e01310c360bc49050090b83912c4101c3f0ec051343d0302909c2b0942d110421003a0f03e0641706c150741f0842302046018481284c010000080300437 0x68280a81c060260cc1e0b0310582003c11088320c0340904504012038350e0470d80d0282f10c0b04c490b8390500912c410ec3f01c3d134050a4270ac250b444108400e83c0f8370301905c1b0541d07c2108c08118061204a130040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good79 : Good 79 := by
  apply compressed (by decide) 0x210482304c260502a0542f0f0330f83a000430f4360c0180d41a1141b1241d1301f1341e0d01c0b4190a417090160880309c040ac050b8060ec07110091200c128111381012c0f11c0e0dc0d0c839104460fc20108381003102c2c028280202500801 0x2104c25050280542c05831100381083f04846104390c8190dc1b11c1c12c1e138201341f0d01d0b41a0a418090170880209c030ac040b8050ec06110081200b128101300f1240e1140d0d40c0c0360f4430e8110f8330f02f0282a0242601c2300400 0x190cc3505c1b0dc1d0540e0e41f1000b03c09034430fc45084420400a04c3e0ec31110110203d118230bc06094480b40409c4a0082b130291380c0d0320d8300e03a0b83c0b02a11c4912c4d06818058140481c01c050780308022090260a00100041 0x350cc190dc1b05c1d0e4400541f038430fc451080b03c090840d0f8440ec1004c310283d11811020230bc48094060b44a09c041302b00829138340c8360c0380e82e0f02c0a8471244b134410301a0601605012070070141e00c20088240982800400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good80 : Good 80 := by
  apply compressed (by decide) 0x9c080e40a1080b1240c12c1c11819110160f81508835010310d82f0a4340a83c0ac2305c26060300683d06c41074450784807c4d0804c04c4e0504f0484a044470404303c3f0383203428024250b8400b4380b0330ec370843a09007008050000100c06 0x9c070e4091080a1240b12c1d1181a110170f8160903a054370ec330b0380b4400b825060280643206c3f070430784707c4a0804f0844c0484e04c4d044480404503c410383d0343003026020230ac3c0a8340a42f0d8310503508806000040040200c05 0x80220982411c1e12428070450a8430684b0b010060410b83602c081340e0283b0f838030160f0300e81103c0d0d4370e41413c32048070d03f0242509c290ac460b42f110310cc421002108c1f0741b06417054481284c04c4e018000103d0040500803 0x98220802411c281241e0a845070430b04b068360b841060100ec3e134380f00b0200e0e83002816030350dc390440f0343213c140d03f04807094270a42b1182d0bc440c433108400f4090842307c1d06c1905c151204a1301313806000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good81 : Good 81 := by
  apply compressed (by decide) 0x210482404c270502a0542e05c3211047000401203d0d83f0dc330643c0784c07c4a074450703106c2d06828060230582200c250102b0142f0183801c3b02041030460384d0444e0403e03c350e8430e442140201244f12c340343002c2c028290242600801 0x2104c26050290542c058300603412c4f04849140420e4430e8350683e07c4e0804a07845074310702d06c280642305c220082500c2b0102f014380183b01c4102c460344d0404c03c3c038330dc3f0d83d1201110047110320302e0282a024270202400400 0xf030180683802c36034411101c0d04504810078420f8161003a08013044220f43f0500a0f0460c808090480c0060984a0102e130020a04e0b02a1400e0dc390d4330c42f0ec2d11c2b1244b1344f064170541b0241d01c0500c1f08423094270a40100043 0x411103806818114361080f0301c0d00b0f8400780d0483a040160803d0fc2204c110f0460500a0c848090080c04a098061302e0104e0a0020b02a140370e4350cc310bc3b0b4470ac4912c4d13c430381905c1506c09074070140307c2108c2509c2900400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good82 : Good 82 := by
  apply compressed (by decide) 0x900c0940e0b00f0c41112412138131401e12c1d11c1c108190cc180983b0a83c0ac35010320d8410d03d09c1a0b41b10c1f1182012821134221441713c161301512014114100bc0d0a4400e0440e8230dc390c03f0b83e0a00b0180900c0700008004020140a 0x900b0940d0b00e0c41012411138121401f12c1e11c1d1081a0cc190a03e0b83f0c039060370e8440e0400a41b0bc1c11420120211302213c231441613415128141181310c0f0b40c09c3d0d0410d8170c8350ac3c0a83b0980a0100800406000070080301409 0x8c45084470941f10c271241d1042906c140ac3f0c8160380c0c0380e81304015044330d8310f43412c0f0640d0b44d0dc3905c0b0bc3b13c5104824098280a844108400b02e0f83c088200781c118481281a1304e060500280002004018090043501c0200c05 0x8c45094470842710c1f124291041d0ac3206c3f050300e03a0580e030330d8310d013040150f41112c370b4390644d03c0d0bc3b05c0b13c51090260a02a110421002c0b83e0f035048220801e070461204a0684c138181400a0000801006004090080301c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good83 : Good 83 := by
  apply compressed (by decide) 0x210482404c270502c05831110460d84700040120390f8350c81d0e81e1281f1481c1341b1141a0c0190b4180a81708c1508803094040a0050ac060bc070dc080ec091040c1080e14411130100f00f0d03810c3d140201244f0fc4e12c330342e02c290282600801 0x2104c26050290542e05c3312c4e0fc4f048491403d10c380d01e0f01f130201481d1341c1141b0c01a0b4190a81808c1608802094030a0040ac050bc060dc070ec081040b1080d144101280f0e80e0c8350f83912011100470d846110310302c028270242400400 0x390640f0300a0dc170243b03443118480d4490441b0744402c410401507c3d1081208447100130203f1283308c060c44c0942f01027138020a4500b42b1480e0e83c0f8380d8340c8300b84b0b04d13c51060160501a01c1c014030782008824098280a80100045 0x3906443118480dc3b124171100f0300a0d4091041b0740d11c111083d07c15040400840b0483f128130203308c4c0c4060942f13827010500a4020b42b1483a0f03e0e0360d0320c02e12c2c1344f144450381805814068070700500c1e08022090260a02a00400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good84 : Good 84 := by
  apply compressed (by decide) 0x90080e8090f4180b81708c160943f0ac400b4370c034010290e041098190a81a0cc1c1141d1201e12c1f13c21140201301b0f80b1180c1240d1380e1481014c1514414134131281211c110d40f0b00a0a0440f0310e4220d83b0c8430bc4209c07008050000100c06 0x90070e8080f4190b81808c1709c420bc430c83b0d839058310f0440a01a0b01b0d41d11c1e1281f1342014422140211301c0f80a1180b1240c1380d1480f14c1413c1312c1212011114100cc0e0a809098410e0290d0150c0370b4400ac3f09406000040040200c05 0x842307c2f0c4250742d0cc1b09c35064290dc12028080f8461202b13c110305103c3f1100d05c420e40b040430244d1141511c3b1001301c3d1245312c0e0c02e0c8340d8380b03a0f04e1304a0801e0701a0602205824098280a8141405201800010410040500803 0x84230c42f07c250cc2d0743509c1b0dc290643e118480480a0202b13c3f1105110811030430e40f05c451000d11c4d02c3b024150403d1241301c5312c300b8320d0360e02c0e83c1384c12841038200781c0681808816090260a02a0505014806000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good85 : Good 85 := by
  apply compressed (by decide) 0x260502404c23054290582c05c300603406837108461203d1240010c4a0ec380743f084540804d07c3c078330702f06c280642700c2a0102d014310183501c40020440244e0285204053048410443a0f85112c221404513c4c11c3903c36038320342e0302b02c2500801 0x2605424050250582b05c2e060320643606c3911c4c13c451401312c510f83a07841088540844d0803c07c330742f07028068270082a00c2d01031014350184001c440204e0245203c530443f040380ec4a10c121243d120461083703834034300302c02c290282300400 0x380681c0501103c1e0d80e04c3e1044303444040200fc45060220e815108340f4160303c1180a090480c8080984a0c0060a04c0102a1382e0b05400852140120e4370d4330ec310bc470b44912c4d13c531441905c1b02c0901c0500c1d07c2108c2509c290ac0100040 0x380681c0f84110c1e0d8440fc140440f1140e1082004c0d0e8220603d040340543c11816030480900a0c84a098080c04c0a0061382a0102e0b05414052008390dc350cc3b0c42f11c2d1244b1344f14c51100120641706c0b02407014030741f08423094270a42b00400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good86 : Good 86 := by
  apply compressed (by decide) 0xa41609c15098170b0180bc190c81a0d41b0e04013447138450004a13c390743c0783f07c460904408c3d088360842d0802b0702a0183001c3302042038490485104c5505048044410403e03c3b150500944c14c4b148430e80d0dc0c0d00b0c40a0b8090a0050080300404 0xa41709c160a0180b8190c41a0d01b0dc1c0e8431484b14c4c054501503b0783e07c4108048094440903d08c360882d0842b0742a014300183301c4203449044510485504c460403f03c3c0383913c4a0504513847134400e00c0d40b0c80a0bc090b008098040000200403 0x801704c11088160fc4311414048400901e110381083604026070460e81a0d03c0600f0f847034321240b0a04b0242a134070c04f0b82c1540514c51054370d4330c42f0e43b0f42d1204a1304e140541481f084230741b064250380c02808018270a42b010000080300441 0x803f10c450884005c130444211016090380481e05036118260e8100703c0d01a0f8470600f124320344b0a00b1342a0244f0c0070b82c1545114c050dc350cc310bc390ec3d0b4481284c13850150521041507c2108c1d06c190940e0300a0200609c290ac040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good87 : Good 87 := by
  apply compressed (by decide) 0x2304c25050280542b05830064351103b1203d1184100047130390d81b0f81f1402014c211581e0e81d0cc1c0bc1a0b01809817090030a4040b8050c4060d007108081140d12c0f1441215411148101000e0e03c1504e088491344313c3f128370303202c2d0282a0242700801 0x23050270542a0582d05c32068371283f13c431344904c4e1503c0e01c1002014821154221581f0e81e0cc1d0bc1b0b01909818090020a4030b8040c4050d006108071140c12c0e1441114c101400f0f80d0d83913047048411183d1203b1103502c300282b024280202500400 0x3906c130ec190743d0341203c4307c0b04049110470844b03823118170303f12014128371081502841130250d40809c4e0cc2901831140040ac520082f1502d158110e83c0f8380d83410032134300b84f144531541c06818078160800901c0500c22090260a02a0b00100045 0x390ec4306c3d074191244411c1307c4b1180d0480f0840b120230403f1281703842030370504113015028250d44e09c080cc2914031018520ac041502f0082d1583a0f03e0e0360d0400c84d0c02e13c5114c55114110701a0601e05820024070140308824098280a82c00400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good88 : Good 88 := by
  apply compressed (by decide) 0x98150a0160ac170b8180c8190d81a0e8480fc4e114001284f11c400ec201102115424148230f8220e41f0dc1e0cc1d0bc1c0a41b09c060b0070c4080d4091040a12410144131581415c12118110f44312c5414025130531084d0f00f0e00e0d00d0c00c0b40b0a8050080300404 0x98160a8170b4180c0190d01a0e01b0f04d10853130151405412c430f4211182215c25148240f8230e4200dc1f0cc1e0bc1d0a41c09c050b0060c4070d408104091240f144121581315411110100ec4011c4f128141144e0fc480e80e0d80d0c80c0b80b0ac0a0a0040000200403 0x741f0f4160483b08415110480401305c4508c4a10c1b11c3f0601109442124390640f1044b0dc0d0d44d09c0b0cc4f0a4090c45101c2b14c050bc550b4570503c0e8380f8400d8340c8300b84c13850148541581e0801c068220380c0280801824098280a82c010000080300446 0xf41f074441203b08445058121284710c1508c1005c3f04c1b1084909418044391044b0640f0dc4d0d40d09c4f0cc0b0a4510c40914c2b01c550bc050b4570f03a0e03e100360d0320c02e1304e140521505611814078200701a0880e0300a02006090260a02a0b0040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good89 : Good 89 := by
  apply compressed (by decide) 0x270582905c2c06030064330743807c3d1384314047130001544f1183e088231082515c2412c210ec200dc1e0d01c0bc1b0a81a0a0060b4070c4080d8090e40a0f00b1040c1140d1281315815110141004914c581444d09854120520fc120e8110d4100c80f0b80e0ac050080300404 0x2705c2b0602e06432068350783a0803f148481504d14416160531244008c241102615c2512c220ec210dc1f0d01d0bc1c0a81b0a0050b4060c4070d8080e4090f00a1040b1140c1281215814108130f84613c55130470545010c4e0f4110e0100cc0f0c00e0b00d0a4040000200403 0x160f41d1141205c10054491104b050470ec1f06011120430841b1283f08c1903c42130250e40d09c4e0dc2902c35140090ac520cc070b454014311582f160130f83c100410e8381343613c340c83014453154570701a0780e0300a0200608022090260a02a0b02e010000080300446 0x450f41d058491104b11c1205c10120150ec1f10c4a050180843f0441b08c421301903c250e44e09c0d0dc291403502c520ac090cc540b407158310142f1603e0f0401043a0e04d0d84f0d0320c05114c5515c4604c1c0681e0380c028080182008824098280a82c0b8040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good90 : Good 90 := by
  apply compressed (by decide) 0x98150a4160b4170c0180d0190dc1a0e83f138450004a13c47100521043b07046084570905508c510883e0803807c330782c0742806c270182a01c2e02031024350284902c4d044580505904c480483d1105610c4b150500944c14c420f0100e40f0d80e0c80d0bc0c0ac050080300404 0x98160ac170bc180c8190d81a0e41b0f04214c4c054501504b10c561103d0744808859094550905108c3e084380803307c2c07828070270142a0182e01c3102035024490284d0405804c57048460443b104521004713c4a050451383f0e80f0dc0e0d00d0c00c0b40b0a4040000200403 0x78200f8180f015044440e81411c4b08812058480901c118401281905c1010c45130380680f1084d0343613c0b098510d0090a05301c2a154320142c15c300b85904c3d0ec390fc370d4330c4410bc4e14052150561601f0741b0840e0300a0200608c2509c290ac2d010000080300449 0xf820078440f04712c180e848054110884a11814090400581c048431144c06417040381084d0680f13c36034510980b0d0530a0091542a01c3215c2c014300b8590f43b0e43f0dc350cc311042f1385014854158581241307c1d06c210380c0280801823094270a42b0b4040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good91 : Good 91 := by
  apply compressed (by decide) 0x25054280582b05c2e060310643606c391083f000431204b1404913c3e0e820128211482215c230f41f0dc1e0d01d0bc1c09c1a098030a4040b0050c8060d407100081140914c0f15811168141641315012130100f0411544e1605113447090441183b03838034330303002c2d0282a00801 0x250582a05c2d0603006433068380703b1184405447134511604e154410f0211302215023164240f4200dc1f0d01e0bc1d09c1b098020a4030b0040c8050d406100071140814c0e158101681315c12148111280f0e83e13c491404b120430503f10839034360303102c2e0282b0242800400 0x1f074130f4210541b08c3f04847114140441912041118490400d0940e1284d05827130440ec17030431380a0e4500a4370202b148060d4540102d158020bc580cc311680f0f03e100420e8380d83413c3214453154571641e0701a080180880b0240701403090260a02a0b02e0c0010004b 0x1f0f447074211143f08c1b12013054461244104819050111284d0944c0400d11027038160ec4313817030500e40a0a4371482b020540d4061582d010580bc020cc311683c0f8401083a0e0360d04f0c85114c5515c5912c0f0781c068200602202c0901c0500c24098280a82c0b83000400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good92 : Good 92 := by
  apply compressed (by decide) 0xa8190b01a0bc1b0c81c0d81d0e41e0f0441444b148490104e14c3d08040084430884a090590a04609c3a098350943008c2d07c2b02033024370284102c480304d048550585a0605b05c4c054450504204c3f160540a45015c4f158470f8110ec100e00f0d00e0c40d0b807008050000100c06 0xa81a0b81b0c41c0d01d0e01e0ec1f0f8471584f15c50064541603f084420884508c4c0945b0a4460a03a09c35098300902d0802b01c3302037024410284802c4d044550545a05c590584a0504304c400483d14c4e060491484b144440f0100e40f0d80e0c80d0bc0c0b006000040040200c05 0x88240f819054130981811c4b13416050480a020130401282a0483c0784e1081c0b044068111184f03c3a1440d0b8530e00b0c0550243615c070d0590c85b05c3d0ec390dc3f0d44110c450cc501485415858168230842507c1d06c270400e0300a020290ac2d0bc3101800010490040500803 0xf8240884712c4d098480641504c4a130180a040050200582a1383c10812078440b01c1184f068111443a03c530b80d0e0550c00b15c36024590d0070c85b0f43b0e4370fc35104431143314052150561605a1241708c210941f0741b09c100380c028080a42b0b42f0c406000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good93 : Good 93 := by
  apply compressed (by decide) 0x270582a05c2d060300643506c390703d1384314047130001544f1183e0784207c570805a0944b0904108c3a0883608433074290682800c2b0102e014310183401c380203c024450284a02c560445b0545c0505904c4404840124531605113426150481483f0403b03c37038320342f0302c00801 0x2705c2c0602f06432068370703b0743f148481504d14416160531244007c44080590845c0984b094410903a08c36088330782906c280082b00c2e01031014340183801c3c020450244a028560405b0505a04c57048420443e1184f1544c11c15140431383d03c3903835034300302d02c2a00400 0x1c0784006813108201240f0500d0484d1204f0444b0f8220540e1304709018138440f01603046140260283a14828020381502a0d8060b0560102e160020c05a0d032170100fc3d0ec390dc4110c450d45114c33154571645b0741b0641707c0b024070140308423094270a42b0b42f0c4010004a 0x400781c108490682004c4d1204f12c0f0500d130120f82211c4e0441509044038180f04614016030261483a02828150380202a0d8560b0061602e0105a0c0020d0321703f0f43b0e4371044311435144530cc5515c5916c4a0401d06c1905c1f02c0901c0500c2108c2509c290ac2d0bc3100400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good94 : Good 94 := by
  apply compressed (by decide) 0xa8190b01a0bc1b0c81c0d41d0e41e0f04412c511085212404138530f42310c24128251642815427104260e8220e0210cc200b41f0ac080c0090d80a1000b1180c1340d1680e170141741816c1713016114150fc5815029140571205613c470f8130ec120dc110d0100c40f0b807008050000100c06 0xa81a0b81b0c41c0d01d0dc1e0ec1f0f84713c561205714019150580fc24114251302616c2915428104270e8230e0220cc210b4200ac070c0080d8091000a1180b1340c1680d1701317417164161281510c140f45313818124521085112c440f0120e4110d4100c80f0bc0e0b006000040040200c05 0x8c25084271041a058140fc191204c1381704c490a41f13c4312c150482b074501144d0f42d06c1111c5103c3b14c390342f1540b0dc5702431164070d45b0cc5d060400f83c108441183a0e0360d052150561605a170220801e070240400e0300a020260a02a0b02e0c032018000104a0040500803 0x8c2510427084481304e0fc49068160504b13c190a44304c1f05c4d1402b11412074150f42d11c5106c1114c3b03c391542f034570dc0b164310245b0d4070cc5d1003e0f042110460e8380d83414854158581685c12818088200781c090100380c02808098280a82c0b8300c806000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good95 : Good 95 := by
  apply compressed (by decide) 0x26054290582c05c300643306c380703b1104c1044d1280013c56138451003c084550885908c5c0903f0803907c36078310742f068280602700c2a0102d014340183701c42020460244b028580405d0505e04c5b048570443e10c4914c5a150251405211c511203d03c3a03835034320302e02c2b00801 0x260582b05c2e06032068350703a0743d1205111c52140151505a14c4910c3e0885708c5b0905e0943f084390803607c310782f06c28064270082a00c2d01034014370184201c460204b0245803c5d04c5c04859044550403c100451385613c141284d1044c1103b03838034330303002c2c0282900400 0x1e0804007014108220684a11013054100381112c49138500904d0580d03c261205105c2813c470f818030461480a0f0540a83a0202c158060e0580d8040b85a00830170340c85e0483f104431143d0ec390dc531543515c331645b1741f0741b0642102c0901c0500c23094270a42b0b42f0c4010004c 0x400801e1084a07022110140684b1244e1404d04c150400e090111205113c260580d11c2803c170f84614818030540f00a0a83a1582c020580e0060d85a0b80417030008340c85e0fc4110c450f43b0e43714c550d4570cc5916c5d1301207c1d06c190840b024070140308c2509c290ac2d0bc3100400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good96 : Good 96 := by
  apply compressed (by decide) 0xa4170ac180b8190c41a0d81b0e81c0f44b108511204d000441484a10c3e09047094580985b09c5e08c5c0883b084370803407c2f0782c0742a0183201c35020390244102854040550485904c5f0585d0545a05049044401184e15c4c14c4f0a056114500fc0f0f00e0e00d0cc0c0c00b0b4050080300404 0xa4180b4190c01a0cc1b0e01c0f01d0fc501145613c5305c4c15c4e11840094490985a09c5d0a05e0905c08c3b08837084340802f07c2c0782a014320183501c39020410245403c55044590485f0545b0505804c470403e10c4a1484413448058511084b0f40e0e80d0d80c0c40b0b80a0ac040000200403 0x88400803e1081e0904405c12098280544b1401005018138161484a0704f118190444c124510a81a03c4814c0d0f0550b00b0e8570b83802430164070d85b014341743217c1310443114470fc3d0ec390dc350cc54158581685c1782107c1d08c2506c270380c02808018290ac2d0bc3101000008030044d 0x88401083e080440901e12c5009828138170485213c4a0544c04018118140704914416064110a84814c1a03c550f00d0b0570e80b0b838164300245b0d807174340143217c4110c4511c3f0f43b0e4370d433150561605a1705e134130841f074230941b09c0e0300a020060a42b0b42f0c4040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good97 : Good 97 := by
  apply compressed (by decide) 0x2705c2a0602d0643106c350783a13c3e1384610c0011c51158501143b0884008c580905d0945e0845c0803807c3407430070290682800c2b0102e014320183601c390203f024440284a02c4d0405704c5b054600585f0505a048420443d12054164261544c1244b1484114c3c03c37038330342f0302c00801 0x270602c0642f068330703707c3c14c411484b1241713055164541203d08c420905a0945f0985e0885c0843808034078300742906c280082b00c2e01032014360183901c3f020440244a0284d03c570485b050600545d04c58044400403b11450158161444710c461383e13c3a03835034310302d02c2a00400 0x1e07042110400801a04c460884d0441402c0d1384c15453090100382603c1513c5212c2814418030480a8540580a128560b03e0202e1603c018301683a01032170020d05e0e0361801210c4511c491043f0f4570ec391643716c5d17c1d07c1b0841905c230240701403094270a42b0b42f0c4330d40100050 0x1e1104207040080461341a088131384c154530441402c0d0904f148261444b0400e0542803c48150180a80c128560580a0b03e1602e0203c168300183a170320105e0d0020e0361804311447124410fc3d15c3b0e4590dc5b1745f140120741f06c210641708c0901c0500c2509c290ac2d0bc310cc3500400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good98 : Good 98 := by
  apply compressed (by decide) 0xa8190b41a0c01b0cc1c0d81d0e81e0f84c10c52124041385312c44158450fc20164261702717c2818025108240f4230e4220c4210b01f0ac080b8090d00a0dc0b0ec0c1280d1340e1541417418184171781616c15104481684713c58150291405711851100130f0120e0110d4100c80f0bc07008050000100c06 0xa81a0bc1b0c81c0d41d0e01e0f01f1005111857140191505813c47168481042116c27178281842918026108250f4240e4230c4220b0200ac070b8080d0090dc0a0ec0b1280c1340d154131741717c1617015164140fc451584412c53138181245210c4c0f8120e8110d8100cc0f0c00e0b406000040040200c05 0x8c4110c210944507c1b11c180504b09c1713852048150644f0a4541342b1441c068131284c14c3f07411124550f40f0b4570ec0d0bc5902c3116c090e45d01c3317c370d46105842110461003e0f03a0e0480d8561605a1705e1802408820078260400e0300a020280a82c0b8300c83401800010500040500803 0x10c4108c450942111c4b07c4e1481b09c4f0601415051134170a4120642b0544a130530701a04c3f12455074110f4570b40f0ec590bc0d16c3102c5d0e40917c3301c370d46110844118400f83c0e83812036158581685c1786014016090220801e098100380c028080a02a0b02e0c0320d006000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good99 : Good 99 := by
  apply compressed (by decide) 0x2d0642b0602a0682f06c3207035074390783c08842164560004d1484712c5a13843090460944a09c550a0620984008c3f084380803007c2e00c33010360143a0183d01c41020490244f0285c02c5f048600546105c570584c0504804c451445e14c50160291505b174440443e0403b03c3703834034310302c00801 0x2d0682b0642c06c3107034074370783b07c3e08c441745b060541605014c5e14445094480984c0a0570a46209c400903f08838084300802e0083300c360103a0143d0184101c490204f0245c0285f0446005061058550544a04c46048431385a12c471481713456164420403c03c3903835034320302f02c2a00400 0x40080220901603c260404a1441307850108110544d05c140a0491381c12c440a81a130460600e120520b03e0f00c0b854028301583a02032160060d05a0103817036188021805e0484110c3f114470f4530ec390dc5515c5916c5d1845f07c1d0841b064230340b0240701403094270a42b0b42f0c4330d4010004f 0x40080220904a144261401603c4d108100784e12c131244c0a017044440541c0a8460501a120520600e0b03e0f0540b80c158300283a160320205a0d00617038010361885e18002104430fc4511c3d14c3b0e437154571645b1746117c4f0481f0742106c1908c0d02c0901c0500c2509c290ac2d0bc310cc3500400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good100 : Good 100 := by
  apply compressed (by decide) 0xb41b0c01c0cc1d0dc1e0ec1f0fc471504e1544c14404120561002110c2212c231742a1842b17029118280f8270e8260d8250c4240bc200b8080d0090e00a0f00b1100c1240d13c0e1600f17810180151881a18c1917c1813417114161085b1405714c2c168521644a104140f4130e4120d4110c807008050000100c06 0xb41c0c81d0d41e0e41f0f4201044a164521685315c1b1405b10822114231342417c2b18c2c1702a118290f8280e8270d8260c4250bc210b8070d0080e0090f00a1100b1240c13c0d1600e1780f1801418819184181741712c1610c1510056120511301a1544e150470fc130ec120dc110cc100c006000040040200c05 0x842311c2507c2712445060130442905850154570541214c170ac560745412c100b4511604306c2f1341903c4f164410343116c3f02c331743d0243517c070ec610e43718c1411848110421003e0f03a1284c138381685c17860188220801e0701a0900e0300a020260a02a0b02e0c0320d03601800010520040500803 0x11c23084251242707c451405515c2914c1804c1115056058510ac1212c15074580b417040431342f06c4f1641903c4116c310343f1743302c3d17c35024610ec070e43718c4612044108400f83c0e84a1304e0e05a1705e1806214814088200781c068240380c02808098280a82c0b8300c8340d806000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good101 : Good 101 := by
  apply compressed (by decide) 0x2d06c2f070320743607839088401305900055168531345813841090440944809c540a8620ac4b0a4470a03e0983d08c3c084350803007c2e01c33020370243a0283f02c4503049034520385d03c600506106463068640605605c4a05846054431445c1405717c2c16c5e13c4204c3b0483804434040310180200c0400405 0x2d07031074340783807c3b08c4213c5e06c5b17c571405c14443094460984a0a0560ac640b04b0a8470a43e09c3d0903c08835084300802e0183301c370203a0243f0284502c49030520345d0386004c61060630646205c5405848054440504113858134531681a154591304004839044360403203c2f014000080300404 0x20088480902604c100a01604455160520501e1584a1502a05c1503c5114c591181c0b04c1101a0b84e0600e1405a0c0421003e030321700a0d05e0f0080d8600183a188381901211c491144312c411344f0fc5b0f43b0e45d17c6118c2108c1f0741b064250340b0240709c290ac2d0bc310cc350dc050000200c0400457 0x480882009026154580a05215813040161504a0441e0502a14453164170540f1184c0b01c1104e0b81a1405a0600e0c0421003e170320305e0d00a0f0600d8081883a01838190471244510c4b1044d13c3f16c3d0ec391745f1846315c120842307c1d06c190940d02c0901c270a42b0b42f0c4330d437014000080300404
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good102 : Good 102 := by
  apply compressed (by decide) 0xc01d0c81e0d41f0e0200ec210f82210c5613c0414c5c15c4d1102411c25128261482c1782d1842e1902b12c2a108290fc280f0270cc230c4080d8090e40a1040b1200c1380d1440e1640f17410188161941c18c1b1801a1501913018124171185016c5f1602f1545a11415100140f4130e8120dc110d007008050000100c06 0xc01e0d01f0dc200e8210f422100231145a1541d1605f16c501182512426130271502d1802e18c2f1902c12c2b1082a0fc290f0280cc240c4070d8080e4091040a1200b1380c1440d1640e1740f188151941b1841a17819148181281711c161104d15c5c14c1c13c5610c140f8130ec120e0110d4100c806000040040200c05 0x944508c2711c21058490a45405c120ac1514c5804c1f1544b0b41815c2f1481d10c4d06c3113c1904451164410cc0f0fc5b0343d1740b0d45f02437184070ec630e465050461204a110421003e0f04c138500e85a1705e1806219024088200781c068260400e0300a020280a82c0b8300c8340d83801800010560040500803 0x944511c2708c49150210a41614c580ac5505c1215c4b0541f0b45204c2f0604d10c1d13c3106c5116419044410cc5b0fc0f1743d0345f0d40b18437024630ec070e4651184812844108400f83c1304e1403a1685c178601886415814090220801e0701a098100380c028080a02a0b02e0c0320d0360e006000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good103 : Good 103 := by
  apply compressed (by decide) 0x2c0642f0683206c35070380743b0783e07c42084451604b1484f0005316461168460904c09c5e0a8660a4630a04a098430943f08c390882e0802d00c3001033014360183c01c41020490244d0285102c550305f03462054640606005c4e0584817465170570ac541585016c470504404c400483d0443a0403703c340383100801 0x2c0683106c34070370743a0783d07c40080440884716c50158540645717065174480944e0a0600ac660a8630a44a09c430983f0903908c2e0842d0083000c33010360143c0184101c490204d024510285502c5f030620506405c5e0584c0544616861164530604f1484b1604504c420483e0443b0403803c35038320342f00400 0x4606020110221381e09048064170444d13c550581309814140530a0121481c0a84a150420b01a0404c1580e100580b80c0f85a02830170080f05e01832180040d062008361903a0e0660544711443124410fc4b0f43b15c391645b1745f184631941f0741b0840f0340b024070140308c2509c290ac2d0bc310cc350dc0100051 0x461382011022060480901e1344f1541905c111405309852058130a0540504a0a81c048420b04c1581a040581000e0b85a0f80c170300285e0f00818032018620d004190360083a0e06611c4510c491043f12c3d0ec570e45916c5d17c6118c651441507c1d06c2103c0d02c0901c0500c23094270a42b0b42f0c4330d43700400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good104 : Good 104 := by
  apply compressed (by decide) 0xbc1c0c81d0d41e0e01f0f420104211104c1645316804144561345b1142312024140291842b1902d1882c12c2a108280f8270ec260d8250c4220c0080cc090e40a0f00b1000c1240d1380e1500f174101941619c1b1981a18c19148181281711c601542e1705817c571784f1181510c140fc130e8120dc110d007008050000100c06 0xbc1d0d01e0dc1f0e8200fc2110c221184f1785717c1c1605c1546011c24128251482a18c2c1982e1882d12c2b108290f8280ec270d8260c4230c0070cc080e4090f00a1000b1240c1380d1500e1740f1941519c1a190191841814017120161145b1341b15851168531644c11014104130f4120e0110d4100c806000040040200c05 0x942309c490844712c1a054130a4171485716416050540642b1601f1544d0482d14c5a1141d0bc4f06c111445b03c43174310344117c330fc0b0d4610243d18c070dc650ec3919c181204612844130421003e0f04e1403a1705e1806219066090220801e070260400e0300a020280a82c0b8300c8340d83801800010560040500803 0x944909c2312c470845215c590a4540681504c551601714c2b0504d0581f1682d064121144f0bc1d1445b06c111744303c3117c41034330fc610d40b18c3d024650dc070ec3919c481184a1104c108400f83c138500e85c17860188641985606024088200781c098100380c028080a02a0b02e0c0320d0360e006000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good105 : Good 105 := by
  apply compressed (by decide) 0x2e064300683406c370703a0743d0784207c471484f00053164551684d12022130271802b18c2c1982a1742912c2811426104250f8240ec230d4210c4200bc030cc040e0051000610c0711808144091600a1700b1840c1900d19c141a0181941718816138151285017c5b0b45e15c541584904c440483f0443c0403903c360383200801 0x2e0683206c36070390743c0783f07c440804915854064571785b17c5012823138281882c1942d1982b1742a12c2911427104260f8250ec240d4220c4210bc020cc030e0041000510c061180714408160091700a1840b1900c19c131a01718c1618015130141204d168550605914c4f14847048420443d0403a03c37038340343000400 0x1f084490742312c1b0944d0541211c2705053154290440f15010158590ac16160191484f11417038511682d10c0c0bc5c104310283f178080f46001833188040ec640d4020e4660dc6804c4a1304811844138421003e0f0500e83816c5d17c6118c6519c1e0701a060200340b024070140308824098280a82c0b8300c8340d80100057 0x1f0844912c230744d0941b14c5511c27150150482915859050580440f0ac520404f0581911451168170382d10c5c0bc0c104311783f028600f40818833018640ec040d4660e4020dc681284c120461104e108400f83c1403a0e05b1745f184631946715c130781c068180800d02c0901c0500c22090260a02a0b02e0c0320d03600400
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good107 : Good 107 := by
  apply compressed (by decide) 0x300683206c35070380743b0783f07c42080460844b0884f180551885e00067184581402c1502d1742e14c2b1382a1282911c2810c270f8260e4250d8240cc230c4060f00710008114091240a1300b15c0c16415170161a0690645f0605605c5216c651a8630bc661686414414134131201211011104100f40f0e80e0dc0d0d0050080300404 0x3006c34070370743a0783d07c4108044084480884d08c511905a198630686a1945b1482d1582e17c2f14c2c1382b1282a11c2910c280f8270e4260d8250cc240c4050f0061000711408124091300a15c0b16414170151a0690605d05c54058501606119c5e064621546013c1312c1211811108100fc0f0ec0e0e00d0d40c0c8040000200403 0x1b09025148180701606855144570885412c27074170a4500ac201584d1241e0544f1604704c2d168450bc1110c5c0c40f1045e034331803f02c35188090f46401c3b198050e4680dc6a0644a1304e12046110421003e0f03a0e05916c5d17c6118c6519c6908c2107c260a014048100380c028080182a0b02e0c0320d036010000080300453 0x520902506c5514457150180701612c1a08827140560a41d0ac4d05c201244f1601e054471682d04c450bc5c10c110c45e1040f180330343f1883502c640f4091983b01c680e4050dc6a1284c1384811844108400f83c0e8381645b1745f18463194671a453064230841f09828050120400e0300a020060a82c0b8300c8340d8040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good108 : Good 108 := by
  apply compressed (by decide) 0xc01b0c81c0d81d0e41e0f01f10422118231242413861150631480017c681885813c26154281702e1802d14c2c1302b11c2a11029100270f4250d4210cc200c4060dc070e8080fc091080a1140b1280c1340d1580e174161a4181a81a1781915c171445b1986b1902f16867164651401512c141201310c120f8110ec100e00f0d0050080300404 0xc01c0d01d0e01e0ec1f0f82010c231202412c2514065164671681b1906b1985b1442715c291782f1802e14c2d1302c11c2b1102a100280f4260d4220cc210c4050dc060e8070fc08108091140a1280b1340c1580d174151a4171a819170181541613c581886817c1a1486315061138141241311812104110f0100e40f0d80e0c8040000200403 0x6823094540581b05019160531684b1542109c4d070170545207c2913c5912457074131445b0ac470442d1740f1145f0bc4303431184410cc0b0fc6302435194070dc670f4050ec690e46b0604c12848118441084e100500f85c178600f03a18864198681a8220802407826048100380c02808018280a82c0b8300c8340d838010000080300456 0x150230941a16053168550581b0504b0644d09c21148571641c13c2907c15124171445b074130ac471742d0445f1140f0bc4318431034410cc630fc0b19435024670dc070f4690ec050e46b1304a1204611042138401403e1705e1803c0e862190661a06a15818088200901e098120400e0300a020060a02a0b02e0c0320d0360e0040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good110 : Good 110 := by
  apply compressed (by decide) 0xcc1d0d41e0e01f0ec200f82110422114231202412c2513c6216c0017c6818c59140281542c1602d1782e1a8311b4301502f1382b1302a11829108270d8260d0060e4070f0080fc091100a1240b14c0c1580d1740e194171a41c1b01b1801a1681915c181485c19c6b190321846614416134151281411c1310c12100110f4100e80f0dc050080300404 0xcc1e0dc1f0e8200f4211002210c2311c241282513426144661841d1906b19c5c1482915c2d1682e1802f1b0321b431150301382c1302b1182a108280d8270d0050e4060f0070fc08110091240a14c0b1580c1740d194161a41b1a81a1781916018154171405918c6817c1c16c6213c1512c141201311412104110f8100ec0f0e00e0d4040000200403 0x124250684b09c5606c160a4191545a05c2315c4d0ac1c164211504f07c2d144470bc1d0545316c4504c43174110c45f03c41184330343f18c0b0d4650243719c070e4690143d1ac3b1b418128481184c1385011042100520f83c1705e18062190661a06a1b026090220801e0a014048100380c028080182a0b02e0c0320d0360e03a010000080300458 0x1244b1582509c1a1545a0a45706c161644d064230ac5405c4f070211442d07c470bc5316c1d054451744304c5f0c4111844103c3318c3f034650d40b19c37024690e4071ac3d0143b1b44a120461304e14044108401483e0f05c1786018864198681a86c16018098240882007828050120400e0300a020060a82c0b8300c8340d8380e8040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good111 : Good 111 := by
  apply compressed (by decide) 0x33074350783807c3b08040084430884808c4c180521840017462168531342a1542d1642f1a0301ac311902e1442c0ac4b0a4470a04409c410983e09436090340183901c3c0203f024460284902c50030540345c0385f03c690406c05c6e0706d06c6a0685b064570604f1585e19c630c86616065138161281511414108130f4120e8110dc050080300404 0x330783707c3a0803d084420884508c4a0904e194581981d18c671785613c2b15c2e16c301a8311b4321902f1442d0b04b0a8470a4440a04109c3e0983609434014390183c01c3f02046024490285002c540305c0345f0386903c6c0586e06c6b06868064590605505c4d14c5a1885d0706114860130151201410c13100120ec110e0100d4040000200403 0x240882613c200a05105c140484d0585a1745f0a81816c2c0785914c13070191542e1605e12c300681115c601200f0c86211834034441900b108660d840024381a0070e86a0143e1b03c1b815138501484c1504a1245611c4510c410fc3d18463194671a46b1b4230841f0741b094100380c02808018270a42b0b42f0c4330d4370e43b01000008030045c 0x2413c26088510a0201685d17c4d16c17050120a8590582c14c180785e154580702e0641312c3015c6006811120620c80f1183419044034661080b0d8401a0380246a0e8071b03e0143c1b84e14052130541284915847114431043f0f46118c6519c691ac6d1701508c2107c1d06c250400e0300a0200609c290ac2d0bc310cc350dc390ec040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good113 : Good 113 := by
  apply compressed (by decide) 0x33074350783807c3b0803e084410884408c480904d16c521840017462168531382b15c2d1a02f1ac311b830194640b84c0b0490a8450a4420a03f09c3909836094340183c01c470204b024510285402c580305c0345f0386903c6c0406f060700706d06c6a06859064501585e19c630c8661546013c17128161181510c14100130f4120e8110dc050080300404 0x330783707c3a0803d084400884308c460904a0944f180551981d18c67178561402c1642e1a8301b4321b831194640bc4c0b4490ac450a8420a43f0a03909c36098340143c0184701c4b02051024540285802c5c0305f034690386c03c6f05c7006c6b06868064570604e14c5a1885d070611485b134161201511014104130f8120ec110e0100d4040000200403 0x240984f08828144200a853064161344c0605a174140b01a16c2e17c59078301541b054321605e0d01c04c571804a0d811120620e00f11864034441980b108680243a1a8071006c0143e1b83c1c0171404e1484b1504915847114431043f0f46118c6519c691ac6d1bc230841f07425048100380c02808018270a42b0b42f0c4330d4370e43b01000008030045c 0x240984f14428088530a8201685d1344c16c190585f0b0590602e0501a15430078581783206c150d0571801c04c4a0d862120110e0641180f19844034681080b1a83a0246c100071b83e0143c1c0501385212c541245611c4510c410fc3d18463194671a46b1b46f1701708c2107c1d094120400e0300a0200609c290ac2d0bc310cc350dc390ec040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good114 : Good 114 := by
  apply compressed (by decide) 0xcc1d0d81e0e41f0f0200fc2110c2311c2412825134521840017462168531805413827164281a0291ac2a1bc311b8301442f12c2e1202d1102c1002b0dc260d4220d0060e8070f408108091180a1600b1700c17c0d1940e1a40f1b0171c01c1c41b1b41a1a81916c1814057190561786718c321985513c16130151241411413104120f8110ec100e0050080300404 0xcc1e0e01f0ec200f8211042211424124251302613c551981d18c6717856190571402816c291a82a1b42b1c4321b8311443012c2f1202e1102d1002c0dc270d4230d0050e8060f40710808118091600a1700b17c0c1940d1a40e1b0161c01b1bc1a1ac191a018164171385418053168621741c18452134151281411c1310c120fc110f0100e40f0d8040000200403 0x942713c4d08c29144210ac53060150b41b05c5c17c590bc191743107c5b154330701a050581686012c1d04c57184111246303c47194350344519c3702c431a4090e46b01c3b1b4051046f0fc3d1c4161384c1284811844108501485415840188641983e1a06a1b06e1c026090220801e0a0120400e0300a020060a82c0b8300c8340d8380e83c01000008030045e 0x13c270944d1442908c530ac211705f0b459174180541b0bc5b05c311541907c331605a1801c0681412c571841d04c63124111944703c3519c45034371a44302c6b0e4091b43b01c6f104050fc3d1c44e1304a1204611042140521505610062190660f8681a86c1b87017816098240882007828048100380c028080182a0b02e0c0320d0360e03a0f0040000200403
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good116 : Good 116 := by
  apply compressed (by decide) 0xe8220e0210dc230f4241002510c261182712828134291402a1546617c0418c6c19c5e1582c16430188321c4351b834170331503114c2f12c2e11c2d0f02b0ec080f8091040a1100b1240c1380d1440e1680f17410180111a4121b4131c01c1c8201cc1f1901e16c1d160611ac6f1a0361946a15c1b1481a13c19130181201711416108150fc140e407008050000100c06 0xe8230e0220e4240fc251082611427120281302913c2a1482b15c6a194211a06f1ac611602d16c31190331cc361b835170341503214c3012c2f11c2e0f02c0ec070f808104091100a1240b1380c1440d1680e1740f180101a4111b4121c01b1c81f1c41e1881d1641c1585e19c6c18c2017c661541a1401913418128171181610c15100140f4130dc06000040040200c05 0x9427144290704f0ac5a074180b41b1645e0642316c530782f174580c44d084331541f05c5717c4b124150d46104c3718c1111c650e40f114670343b1a40b0f46b0243f1b4431047301c711bc1a1404e130521285412046110561086018864198681a86c1b8721c026090220802805814048100380c028080a82c0b8300c8340d8380e83c0f840018000105c0040500803 0x14427094291684f0ac1c1645e0b45b074181745306c231602f0641e0c44d154330845717c1f05c4b124610d41518c3704c6511c110e4671140f1a43b0346b0f40b1b43f02443104731bc7101c501384c1484a15048118441584218062190661a06a1b06e1c8701701a09824088200a016050120400e0300a0202a0b02e0c0320d0360e03a0f03e10006000040040200c05
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good272 : Good 272 := by
  apply compressed (by decide) 0x2446023c5f2386124c6225863264642706527c6628867294682a0692ac6a2b86b2c46c2d06d2dc6e2ec6f2f87330c753207632c7733878344793507a35c7b3687c3747d3807e38c7f398803a4813b0823bc833c8843d50801505424ff3d8863e4873f0884048a4108c3908b3788931c8531074304722e871250702481725c18268192741a2801b28c1c2981d2a41e2b01f2bc202c8212d4222e0232f0242fc253082631827324283302933c2a3482b3542c3602d36c2e3842f39c303a8313b4323c0333cc343e8353f4364003741c3842c394385943c5e4185d40c5c3f85b3ec5a3e1024348d4290c3dc583d0573c4563b8553ac543a053394523885137c503704f3644e3584d34c4c3404b3344a3284931448300472f4462e4452d8442cc432c0422b4412a84029c3f2903e2843d2783c26c3b2603a25416240150400904c0a02c0c0100d00003020020440101c0e0480f01814 0x2446123c6024062254632606426c6527866284672906829c692a86a2b46b2c06c2cc6d2d86e2e46f2f470300743147632877334783407934c7a3587b3647c3707d37c7e3887f394803a0813ac823b8833c4843d0853dd0c17d0a435023e0873ec883f88940c8b4188d3908c3788a31c8631075304732e872250712481625c1726818274192801a28c1b2981c2a41d2b01e2bc1f2c8202d4212e0222f0232fc243082531826324273302833c293482a3542b3602c36c2d3842e39c2f3a8303b4313c0323cc333e8343f4354003641c3742c384385843c5d4105c4045b3f05a3e4593d8ff4245e415083d4573c8563bc553b0543a4533985238c51380503744f3684e35c4d3504c3444b3384a32c493204830c472f8462ec452dc442d0432c4422b8412ac402a03f2943e2883d27c3c2703b2643a2583924c152381403805048070240a00c0b0000403402040010180c0440f02013 0x19467164561a45731cca1ac63320bd1845a2fc6d3185f1bcc11747130c5b154c532c531cccd1447533c4f1dcd11347934c4b1ecd5124bb35c471f4d9114b936c431fcdd1048137c3f20ce10f48538c3b21ce50e48939c3722ce92dc8d0d4b53ac8f2cc33244ed0c4933bcb10bc953c42d25cf30ac993d42926cf709c9d3e42527cfb08ca13f42128cff07ca54041d29d0306ca9414192ad0705caf424ad43c154350b160bc2e8be2e0c0308c42d8cc338d0348d4358d8368dc378e0388e4398e83a8b43b0b22c0ae3b8f03c8f43d8f83e8fc3f90040904419084290e43064188601785c19854148501384c1284811844108400f83c0e8380d8340c8300b82c0a82809824088200781c068181a06a1b06e1c0721d0761e07a1f07e20082210862208a2308e24092250962609a2709e280a2290a62a0aa2b016050000440301c13008040300e03c1004809014013240d028080180b 0x1946731cca1a4c8164561acbd15c632fcc61846d168c11bc5f30c71174c532c5b154cd1cc5333c75144d11dc4f34c79134d51ec4b35cbb124d91f44736cb9114dd1fc4337c81104e120c3f38c850f4e521c3b39c890e4e922c372dc8d3acb50d48f2cced244333bc930c4b13c4950bcf325c2d3d4990acf726c293e49d09cfb27c253f4a108cff28c21404a507d0329c1d414a906d072ac19424af05cad43d0b434152f0ba2f8b8300c2310b6330ce340d2350d6360da370de380e2390e63a0ea2d0ec2c8b02b8ee3c0f23d0f63e0fa3f0fe40102411064210a4390c32458190621805e17066150521404e1304a12046110421003e0f03a0e0360d0320c02e0b02a0a026090220801e0701a060681a86c1b8701c8741d8781e87c1f88020884218882288c2389024894258982689c278a0288a4298a82a8ac058140001100c0700813024040300e03c01040050480a034080180b
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good282 : Good 282 := by
  apply compressed (by decide) 0x24c622446124063254642606526c662786728468294692a06a2ac6b2b86c2c46d2d06e2dc6f2e8702f471300723107331c7432875334763407734c78358793647a3707b37c7c3887d3947e3a07f3ac803b8813c4823d0833dc843e914401153f90a01d0742d163ec863fc87418884448e38c8d3808c30c8b2908a2708925885250182641927c1a2881b2981c2a41d2b01e2bc1f2c8202d4212e0222ec232f82430425314263202732c28338293442a3502b35c2c3682d3742e3982f3a4303b0313bc323c8333d4343e035408364143742438434394405c4486044c5f4205e4045d3f51943c8f4310e40d18411173f05b3e45a3d8593cc583c0573b4563a85539c5439053384523785136c503604f3544e3484d33c4c3304b3244a31849308482fc472f0462e4452d8442cc432c0422b4412a84029c3f28c3e2803d2743c2683b25c3a248170140b0500d03c0a0080600c1101015048090380004c0c0041002016 0x24c63244622486425c6526866274672806828c6929c6a2a86b2b46c2c06d2cc6e2d86f2e4702f0712fc723087331874324753307633c7734878354793607a36c7b3787c3847d3907e39c7f3a8803b4813c0823cc833d8843e4853f1174111840d0e1850c43d193f487404884208944c8f38c8e3808d30c8c2908b2708a25886250172641827c192881a2981b2a41c2b01d2bc1e2c81f2d4202e0212ec222f82330424314253202632c2733828344293502a35c2b3682c3742d3982e3a42f3b0303bc313c8323d4333e034408354143642437434384405b4485f4445e4185d3fc5c3ed1642c6041d0a3f915401143e85a3dc593d0583c4573b8563ac553a054394533885237c51370503644f3584e34c4d3404c3344b3284a31c4931048300472f4462e8452dc442d0432c4422b8412ac402a03f2943e2843d2783c26c3b2603a254392401600c0803409028070000500410008140480b03c0404c0e0181103015 0x1905e170c8338d01ac6d3046f18c601c461324cc1cc69328c31d45d17c7719ccf314cd1945b31cd11647934c571ecd51547d35c531fcd91448136c4f20cdd1348537c4b2fce1124bd38c4721ce51148939c4322ce91048d3ac3f23ced0f4913bc3b24cf10e4953cc3725cf52ec35264f70cc9b3e431274fb0bc9f3f42d284ff0aca3404292950309ca7414252a50708cab424b9084ad42c1f2bd0d074b743c1b2c511064b544cb34641745d15188c02f8bc2e8b82d8c2310c62d0d2350d6360da370de380e2390e63a0ea3b0ee3c0f23d0f63e0fa3f0fe40102411064210a4310e44112451184586c1a8681986e1685815854148501384c1284811844108400f83c0e8380d8340c8300b82c0a82809824088200781c068181c0721d0761e07a1f07e20082210862208a2308e24092250962609a2709e280a2290a62a0aa2b0ae2c0b2058000281301409030020440704804050100200132c0e0540b0340f00c06 0x320ce340641785c3046d1ac6f324cc1c4ca18c601ccc3184691d4cf334773145d19c5f31cd11945b34c79164d51ec5735c7d154d91fc5336c81144dd20c4f37c85134e12fc4b38cbd124e521c4739c89114e922c433ac8d104ed23c3f3bc910f4f124c3b3cc950e4f525c372ecf7264353e49b0ccfb274313f49f0bcff2842d404a30ad0329429414a709d072a425424ab08cb942cad0850d2bc1f43cb7075112c41b44cb5064b34651545c17300be2f0ba2e0b6308c4318b4348d4358d8368dc378e0388e4398e83a8ec3b8f03c8f43d8f83e8fc3f90040904419084290c43910449144611632c621b06a1a0661b85a16056150521404e1304a12046110421003e0f03a0e0360d0320c02e0b02a0a026090220801e0701a060701c8741d8781e87c1f88020884218882288c2389024894258982689c278a0288a4298a82a8ac2b8b02c8160000a014090080c01c0404c01020110481404003038060540b0340f
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good296 : Good 296 := by
  apply compressed (by decide) 0x268682706927c6a2886b2946c2a06d2ac6e2b86f2c4702d0712dc722e8732f4743007530c7631877324783307933c7a34c7c35c7d3687e3747f3808038c81398823a8843b4863c4873d4883e0893ec8a3f88b4048c4108d41c8e4288f4351c4451d0211a47915438914489345c9748c983d8963c8953b8943a4923589034885298832747b26c192801a28c1b2a41c2b01d2bc1e2c81f2d4202e0212ec222f823304243102531c263282733428340293502a3602b36c2c3782d3842e3902f39c303ac313c0323d0333e4343f0353fc3640837414384203942c3a44c3b46c3c0f5240f92618d2719d25199191951419110461222651f485164810f1890c185091810617d0317900174fd170fa16cf7168f3164ef160ec15ce8158e5154e2150df14cdc148d9144d5140d113cce138cb134c8130c512cc2128bf124bc120b911cb6118b3114b0110ad10caa108a7104a4100a10fc9e060130480c0380d0500103c000180a01c090100b0081100c150141604017 0x268692786a2846b2906c29c6d2a86e2b46f2c0702cc712d8722e4732f0742fc7530876314773207832c793387a3447b3547d3647e3707f37c8038881394823a0833b0853bc873cc883dc893e88a3f48b4008c40c8d4188e4248f4309043d20459211a11f48918440924509446498494993d8973c8963b8953a4933589134886298842747c26c182801928c1a2a41b2b01c2bc1d2c81e2d41f2e0202ec212f822304233102431c25328263342734028350293602a36c2b3782c3842d3902e39c2f3ac303c0313d0323e4333f0343fc3540836414374203842c3944c3a46c3b0f1240f5261892719923195171911218d0e4551e19d1a475114710d1850a1810717d0417901174fe170fb16cf8168f5164f1160ed15cea158e6154e3150e014cdd148da144d7140d313ccf138cc134c9130c612cc3128c0124bd120ba11cb7118b4114b1110ae10cab108a8104a5100a20fc9f0f89c05c1103c040240604c010380001c0c0280b0200d0081200c140141504016 0x1c0721b87433c6618c61190d7368dc1dcd81b067344623586a1e4d336c68180d53745e1ecdf1707d3845a1fce3160813945620ce7150853a45221ceb140cd3b489138cb3bc8b130c93c44a234f331c4823cf5118913dc4424cf9108953ec4025cfd0f8993fcc50f09b404c30e89d40c3827d050d8a141c3428d090c8a542c3029d0d0b8a943c2c2ad110a8ad44c282bd15098b145c242cd19088b546c202dd1d078c147c1c2e521068bb48c182fd252f527194ce340cc328c8348c6350c4378e0388e4398e83a8ec3b8f0308f2300f43d8f83e8fc3f9002f902411064210a4310e44112451164611a4711e48122491261bc6d1ac691c45f1745b16457154531444f1344b12447114431043f0f43b0e4370d4330c42f0b42b0a427094230841f0741b064731d4761e07a1f07e20082210862208a2308e24092250962609a2709e280a2290a62a0aa2b0ae2c0b22d0b62e0ba2f0170000201011058150180103c13048140200c028d902c0d00c09014070400e 0x1c07233c741b8d7368dc3606618c611dc64344d61b0db19cd31e46a188d537468180df1ec5e3847d170e31fc5a39481160e720c563a485150eb21c523b4cd140893bccb1388b3c4c9130f32344a31cf523c483dc91118f924c443ec95108fd25c403fc990f8c54049b0f0c340c9d0e90527c3841ca10d90928c3442ca50c90d29c3043ca90b9112ac2c44cad0a9152bc2845cb1099192cc2446cb50891d2dc2047cc1079212e41c48cbb069252fc182f527338d0330ca320d2318d4310de380e2390e63a0ea3b0ee3c0c23c8c03d0f63e0fa3f0fe400be40904419084290c4391044914459184691c4792048924498d91946f1b46b1a47117c5d16c5915c5514c5113c4d12c4911c4510c410fc3d0ec390dc350cc310bc2d0ac2909c2508c2107c1d06c191cc751d8781e87c1f88020884218882288c2389024894258982689c278a0288a4298a82a8ac2b8b02c8b42d8b82e8bc05c000080404406058010540f0200c0280b04c090341200c14014070400e
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good302 : Good 302 := by
  apply compressed (by decide) 0x2746a27c6b2886c2946d2a06e2ac6f2b8702c4712d0722dc732e8742f4753007630c7731878324793307a33c7b3487c3587e3687f374803808138c82398833a4843b0853c0863d0883dc8a3ec8b3f88c4048d4108e41c8f42890434914409244d2245d23021204911b45094460964749a4a49b3f0993e0983cc973bc9536493354892a4872807d2781928c1a2981b2b01c2bc1d2c81e2d41f2e0202ec212f822304233102431c2532826334273402834c2935c2a36c2b3782c3842d3902e39c2f3a8303b4313c4323d4333e8343fc3540836414374203842c394383a4443b4643c4843d4a83e4b0644b4691a12b19d1f1991a19516479282712549d1c4991518d121890f1850c1810917d061790317500170fd16cf9168f6164f2160ee15ceb158e8154e5150e214cdf148dc144d8140d413cd1138ce134cb130c812cc5128c2124bf120bc11cb9118b6114b3110b010cad108aa104a7100a40fca1060130480c0380d0500103c000180a01c090100b0081100c150141604017 0x2746b2846c2906d29c6e2a86f2b4702c0712cc722d8732e4742f0752fc7630877314783207932c7a3387b3447c3507d3607f3708037c8138882394833a0843ac853b8863c8873d8893e48b3f48c4008d40c8e4188f424904309143c924489345526471271a9254a11e458954689747c9b4ac9c3f09a3e0993cc983bc96364943548a2a4882807e2781828c192981a2b01b2bc1c2c81d2d41e2e01f2ec202f821304223102331c2432825334263402734c2835c2936c2a3782b3842c3902d39c2e3a82f3b4303c4313d4323e8333fc3440835414364203742c38438394443a4643b4843c4a83d4b0634b46819d291991d195181911446d241a52048d1748913189101850d1810a17d071790417501170fe16cfb168f7164f4160f015cec158e9154e6150e314ce0148dd144da140d613cd2138cf134cc130c912cc6128c3124c0120bd11cba118b7114b4110b110cae108ab104a8100a50fca20f89f05c1103c040240604c010380001c0c0280b0200d0081200c140141504016 0x1cc751c07734c6819463198db378e01e4dc1b869354643686c1ecd737c6a188d9384601f4e31787f3945c204e7168833a458214eb158873b454224ef148d13c48b140cf3cc4e234f53344c23cf732c4a244f9120933ec46254fd110973fc42265011009b40c3e275053243c27d0731c3a285090e0a342c362950d0d0a743c322a5110c0ab44c2e2b5150b0af45c2a2c5190a0b346c262d51d090b747c222e521080bb48c1e31525070bd49c1a2fd29060c34acc14b467348d4340ce330d6328d8320e2390e63a0ea3b0ee3c0f2318f4310f63e0fa3f0fe4010241106309084290c4391044914459184691c4792048924499284a92c1c8711bc6d1ac741845f1745b16457154531444f1344b12447114431043f0f43b0e4370d4330c42f0b42b0a427094230841f0741b064761e07a1f07e20082210862208a2308e24092250962609a2709e280a2290a62a0aa2b0ae2c0b22d0b62e0ba2f0be300170000201011058150180103c13048140200c028dd02c0d00c09014070400e 0x1cc7534c771c0db378e037068194631e466354da1b8df1a4d71ec6c190d93846a188e31f4603947f178e72045c3a483168eb214583b487158ef224543c4d11488b3cccf140f52344e334f723c4c32cf92444a3ec93120fd254463fc97111012644240c9b101052743e3250727c3c31d092843a42ca30e10d2943643ca70d1112a43244cab0c1152b42e45caf0b1192c42a46cb30a11d2d42647cb7091212e42248cbb081253141e49cbd071292fc1a4acc3060c14b4d2350d0338cc358ca360c8388e4398e83a8ec3b8f03c8c63d0c43d8f83e8fc3f90040904418c24210a4310e44112451164611a4711e48122491264a12a4b0dd19c721c46f1b46b1d06117c5d16c5915c5514c5113c4d12c4911c4510c410fc3d0ec390dc350cc310bc2d0ac2909c2508c2107c1d06c191d8781e87c1f88020884218882288c2389024894258982689c278a0288a4298a82a8ac2b8b02c8b42d8b82e8bc2f8c005c000080404406058010540f0200c0280b04c090341200c14014070400e
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good314 : Good 314 := by
  apply compressed (by decide) 0x2786a2846b2906c29c6d2a86e2b46f2c0702cc712d8722e4732f0742fc7530876314773207832c793387a3447b3507c35c7d3687e3747f384803908139c823a8833b4843c0853d0873dc893ec8a3f88b4048c4108d41c8e4288f434904409144c924593147127019244a1324a93345c9446c954789948c9b4dc9c3fc9a3f0983e0973cc96380932dc882808627c1428815294162a0172ac182b8192c41a2d01b2e81c2f41d3001e30c1f31820324213302233c2334824354253602636c2737828388293942a3a02b3ac2c3b82d3c42e3d42f3e83040831414324203342c344383544436450374683847c394883a4983b4b43c4bc634c0684e0694e467494664806547464465364b9354b09d4a52b4853446062454614486043c5f4305e4245d4185c40c5b4005a3f4593e4583d8573c8563bc553b0543a4533985238c5137c503704f3644e3584d34c4c3404b3344a3284931c4831047304462f8452ec442e0432d4422c8412bc402b03f2a43e2983d28c1303c0c034080440400c090081003805028070000b00412 0x2786b28c6c2986d2a46e2b06f2bc702c8712d4722e0732ec742f875304763107731c78328793347a3407b34c7c3587d3647e3707f37c8038c81398823a4833b0843bc853c8863d8883e48a3f48b4008c40c8d4188e4248f4309043c914489245493461344852b1a9294b1354b93646495474964809a4949c4e49d3fc9b3f0993e0983cc97380942dc892808727c1328814294152a0162ac172b8182c4192d01a2e81b2f41c3001d30c1e3181f324203302133c2234823354243602536c263782738828394293a02a3ac2b3b82c3c42d3d42e3e82f40830414314203242c334383444435450364683747c38488394983a4b43b4bc624c0674e0684dc6648c654786446c6345d334a9324a06949127471314586144c604405f4345e4285d41c5c4105b4045a3f8593ec583dc573d0563c0553b4543a85339c5239051384503744f3684e35c4d3504c3444b3384a32c493204831447308462fc452f0442e4432d8422cc412c0402b43f2a83e29c3d2903c28412034080280304002004060000f0380702c090100c01411 0x1c4733646819860388e43a8751dc671e465188e318ce53a07b1bce636c7d1846d1fcdd1ace937c811a45f384eb174833b45b214ef164873c457224f31548b3d453234f71448f3e44f35cfb134d53f49112cd33fc4924d0134447255031149741443265071049b4243f2750b0f49f434cf0eca143c3928d110dca544c3529d150cca945c312ad190bcad46c2d2bd1d0acb147c292cd2109cb548c252dd2508cb949c213352907cbb4ac1d2f52d06cbf4bc193053105cc34cc153153504cc74dccb32539190d8368d6370d4348d0378e0338ec3b8f03c8f43d8f83e8fc3f8cc400ca40904419084290c4391044914459184691c4792048924499284a92c4b9304c9344d9381c8741c06e1b06a1d85e1705a16056150521404e1304a12046110421003e0f03a0e0360d0320c02e0b02a0a026090220801e0701a06016050781e87c1f88020884218882288c2389024894258982689c278a0288a4298a82a8ac2b8b02c8b42d8b82e8bc2f8c0308c4318c804800034080440703c10008050280e010e70180c02c0900403 0x364731c4e2390ea1a066180751dce31e4e53a067398651887b36c631bc7d3a4dd1fc6d37c611ac81384eb1a45f3b483174ef2145b3c487164f3224573d48b154f7234533e48f144fb35c4f3f4d5134913fcd312d0124c4934503254474149711507264434249b1050b2743f4349f0f4cf43ca10ed1128c3944ca50dd1529c3545ca90cd192ac3146cad0bd1d2bc2d47cb10ad212cc2948cb509d252dc2549cb908d29334214acbb07d2d2f41d4bcbf06d31304194ccc305d35314154dcc704ccb32539360da358dc350d2340de380ce3b0ee3c0f23d0f63e0fa3f0fe3310032902411064210a4310e44112451164611a4711e48122491264a12a4b12e4c1324d1364e0e7190721d0701b86c1a8761785c1685815854148501384c1284811844108400f83c0e8380d8340c8300b82c0a82809824088200781c06818058141e07a1f07e20082210862208a2308e24092250962609a2709e280a2290a62a0aa2b0ae2c0b22d0b62e0ba2f0be300c2310c6320120000d02007044020140f010100180a004030380c02c09
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good48 : Good 48 := by
  apply compressed (by decide) 0x902609c2a094060b8290bc2005c1f0b41b0b0050a004088150302b03c0b0840e05808004070000d048090701a0741e028140601108c1004c0206403 0x94280a82f098060b4290b81e0501d0b0190ac0509c0406c110281f030090600b04007004080000f0540d08420088230381707013090120580206803 0x9c2908c210682c0a01f0b42e0ac2f0141d05c260900a02c0d0880c00407094150700800c0f01804064160401b06009038140482a0801e0000204c11 0xb0270a4230842d0a02e07c2b0bc050280b0340c068260900707401088170200303c25018040701504009038190581b060120502a0801e0000204c11
  all_goals decide +kernel


end RookTable

set_option maxHeartbeats 2000000 in
theorem part223241 : Poly22324.H1 := by
  intro n hn h a b
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a rfl).elim | exact (b rfl).elim

set_option maxHeartbeats 2000000 in
theorem part223242 : Poly22324.H2 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (b (by decide)).elim | exact (c (by decide)).elim

set_option maxHeartbeats 2000000 in
theorem part223243 : Poly22324.H3 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (b (by decide)).elim | exact (c (by decide)).elim | exact (e (by decide)).elim | exact (f (by decide)).elim

set_option maxHeartbeats 2000000 in
theorem part2232441 : Poly223244.H1 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (c (by decide)).elim

set_option maxHeartbeats 2000000 in
theorem part2232442 : Poly223244.H2 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (c (by decide)).elim

set_option maxHeartbeats 2000000 in
theorem part2232443 : Poly223244.H3 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (b (by decide)).elim | exact (c (by decide)).elim

set_option maxHeartbeats 3600000 in
theorem part22324441 : Poly2232444.H1 := by
  intro n hn h hex
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (hex (by decide)).elim

set_option maxHeartbeats 3600000 in
theorem part22324442 : Poly2232444.H2 := by
  intro n hn h hex
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out

set_option maxHeartbeats 3600000 in
theorem part22324443 : Poly2232444.H3 := by
  intro n hn h hex hskip
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (hex (by decide)).elim | exact (hskip (by decide)).elim

set_option maxHeartbeats 3600000 in
theorem part223244441 : Poly22324444.H1 := by
  intro n hn
  change RookTable.Good n
  rcases hn with rfl | hr | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RookTable.good56
  · obtain ⟨hl,hu⟩ := hr
    interval_cases n
    · exact RookTable.good59
    · exact RookTable.good60
    · exact RookTable.good61
    · exact RookTable.good62
    · exact RookTable.good63
    · exact RookTable.good64
    · exact RookTable.good65
    · exact RookTable.good66
    · exact RookTable.good67
    · exact RookTable.good68
    · exact RookTable.good69
    · exact RookTable.good70
    · exact RookTable.good71
    · exact RookTable.good72
    · exact RookTable.good73
    · exact RookTable.good74
    · exact RookTable.good75
    · exact RookTable.good76
    · exact RookTable.good77
    · exact RookTable.good78
    · exact RookTable.good79
    · exact RookTable.good80
    · exact RookTable.good81
    · exact RookTable.good82
    · exact RookTable.good83
    · exact RookTable.good84
    · exact RookTable.good85
    · exact RookTable.good86
    · exact RookTable.good87
    · exact RookTable.good88
    · exact RookTable.good89
    · exact RookTable.good90
    · exact RookTable.good91
    · exact RookTable.good92
    · exact RookTable.good93
    · exact RookTable.good94
    · exact RookTable.good95
    · exact RookTable.good96
    · exact RookTable.good97
    · exact RookTable.good98
    · exact RookTable.good99
    · exact RookTable.good100
    · exact RookTable.good101
    · exact RookTable.good102
    · exact RookTable.good103
    · exact RookTable.good104
    · exact RookTable.good105
  · exact RookTable.good107
  · exact RookTable.good108
  · exact RookTable.good110
  · exact RookTable.good111
  · exact RookTable.good113
  · exact RookTable.good114
  · exact RookTable.good116
  · exact RookTable.good272
  · exact RookTable.good282
  · exact RookTable.good296
  · exact RookTable.good302
  · exact RookTable.good314

theorem part223244442 : Poly22324444.H2 := by
  intro n hn
  subst n
  exact RookTable.good48

namespace Strip
structure L where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def L.ev (u : L) (x y z : ℤ) := u.a + u.b*x + u.c*y + u.d*z
def L.add (u v : L) : L := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def L.sub (u v : L) : L := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩
def L.nonneg (u : L) : Bool := decide (0≤u.a ∧ 0≤u.b ∧ 0≤u.c ∧ 0≤u.d)
def L.ne (u v : L) : Bool :=
  if u.a<v.a then (v.sub u).nonneg else decide (v.a<u.a) && (u.sub v).nonneg

structure Pt (α : Type) where
  t : α
  h : α
  deriving DecidableEq
structure Ed (α : Type) where
  i : α
  j : α
  p : Pt α
  q : Pt α
def Pt.ev (a : Pt L) (x y z : ℤ) : Pt ℤ := ⟨a.t.ev x y z,a.h.ev x y z⟩
def Ed.ev (u : Ed L) (x y z : ℤ) : Ed ℤ :=
  ⟨u.i.ev x y z,u.j.ev x y z,u.p.ev x y z,u.q.ev x y z⟩
def Pt.minus (a b : Pt L) : Pt L := ⟨a.t.sub b.t,a.h.sub b.h⟩
def Pt.diff (a b : Pt ℤ) : Pt ℤ := ⟨a.t-b.t,a.h-b.h⟩
def cross (a b : Pt ℤ) := a.t*b.h-a.h*b.t

@[simp] theorem evalSub (a b : L) (x y z : ℤ) :
    (a.sub b).ev x y z=a.ev x y z-b.ev x y z := by unfold L.sub L.ev;dsimp;ring

@[simp] theorem evalAdd (a b : L) (x y z : ℤ) :
    (a.add b).ev x y z=a.ev x y z+b.ev x y z := by unfold L.add L.ev;dsimp;ring

@[simp] theorem evalMinus (a b : Pt L) (x y z : ℤ) :
    (a.minus b).ev x y z=(a.ev x y z).diff (b.ev x y z) := by
  simp [Pt.ev,Pt.minus,Pt.diff]

theorem L.bound {u : L} {x y z : ℤ} (h : u.nonneg=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : u.a≤u.ev x y z := by
  obtain ⟨_,b,c,d⟩:=of_decide_eq_true h
  unfold ev
  linarith only [mul_nonneg b hx,mul_nonneg c hy,mul_nonneg d hz]

theorem L.zero {u : L} {x y z : ℤ} (h : u.nonneg=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤u.ev x y z :=
  (show 0≤u.a from (of_decide_eq_true h).1).trans (bound h hx hy hz)

theorem L.distinct {u v : L} {x y z : ℤ} (h : u.ne v=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : u.ev x y z ≠ v.ev x y z := by
  unfold ne at h
  split at h
  · have j:=bound h hx hy hz
    rw [evalSub] at j
    simp only [sub] at j
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have j:=bound h.2 hx hy hz
  rw [evalSub] at j
  simp only [sub] at j
  omega

def posCross (u v : Pt L) : Bool :=
  decide (0<u.t.a*v.h.a-u.h.a*v.t.a ∧
          0≤u.t.a*v.h.b-u.h.a*v.t.b+u.t.b*v.h.a-u.h.b*v.t.a ∧
          0≤u.t.a*v.h.c-u.h.a*v.t.c+u.t.c*v.h.a-u.h.c*v.t.a ∧
          0≤u.t.a*v.h.d-u.h.a*v.t.d+u.t.d*v.h.a-u.h.d*v.t.a ∧
          0≤u.t.b*v.h.b-u.h.b*v.t.b ∧
          0≤u.t.b*v.h.c-u.h.b*v.t.c+u.t.c*v.h.b-u.h.c*v.t.b ∧
          0≤u.t.b*v.h.d-u.h.b*v.t.d+u.t.d*v.h.b-u.h.d*v.t.b ∧
          0≤u.t.c*v.h.c-u.h.c*v.t.c ∧
          0≤u.t.c*v.h.d-u.h.c*v.t.d+u.t.d*v.h.c-u.h.d*v.t.c ∧
          0≤u.t.d*v.h.d-u.h.d*v.t.d)

theorem posCross_sound {u v : Pt L} {x y z : ℤ} (h : posCross u v=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0<cross (u.ev x y z) (v.ev x y z) := by
  unfold posCross at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=of_decide_eq_true h
  unfold cross Pt.ev L.ev
  dsimp
  linarith only [h0,mul_nonneg h1 (show 0≤x by positivity),
    mul_nonneg h2 (show 0≤y by positivity),
    mul_nonneg h3 (show 0≤z by positivity),
    mul_nonneg h4 (show 0≤x*x by positivity),
    mul_nonneg h5 (show 0≤x*y by positivity),
    mul_nonneg h6 (show 0≤x*z by positivity),
    mul_nonneg h7 (show 0≤y*y by positivity),
    mul_nonneg h8 (show 0≤y*z by positivity),
    mul_nonneg h9 (show 0≤z*z by positivity)]

structure Aff where
  a : ℤ
  b : ℤ
  c : ℤ
structure Frame where
  many : Bool
  ed : Ed Aff

def Aff.val (u : Aff) (k p : ℕ) : ℤ := u.a + u.b*k + u.c*p
def Frame.val (f : Frame) (k p : ℕ) : Ed ℤ :=
  ⟨f.ed.i.val k p,f.ed.j.val k p,
    ⟨f.ed.p.t.val k p,f.ed.p.h.val k p⟩,⟨f.ed.q.t.val k p,f.ed.q.h.val k p⟩⟩
def Frame.size (f : Frame) (k : ℕ) := if f.many then k+1 else 1
def Frame.rows (f : Frame) (k : ℕ) : List (Ed ℤ) := (List.range (f.size k)).map (f.val k)
def edges (fs : List Frame) (k : ℕ) : List (Ed ℤ) := fs.flatMap fun f => f.rows k
def area (fs : List Frame) (k : ℕ) : ℤ := ((edges fs k).map fun e => cross e.p e.q).sum

def Bounds (n : ℕ) (u : Ed ℤ) : Prop :=
  0≤u.i ∧ u.i<n ∧ (u.j=u.i+1 ∨ (u.i+1=n ∧ u.j=0)) ∧ u.j<n ∧
  1≤u.p.t ∧ u.p.t≤n ∧ 1≤u.p.t+u.p.h ∧ u.p.t+u.p.h≤n

def Side (a b : Ed ℤ) : Prop :=
  0 < cross (a.q.diff a.p) (b.p.diff a.p) * cross (a.q.diff a.p) (b.q.diff a.p)

def Pair (a b : Ed ℤ) : Prop :=
  a.i ≠ b.i ∧ a.p.t ≠ b.p.t ∧ a.p.t+a.p.h ≠ b.p.t+b.p.h ∧
  cross (a.q.diff a.p) (b.q.diff b.p) ≠ 0 ∧
  (a.j=b.i → a.q=b.p) ∧ (b.j=a.i → b.q=a.p) ∧
  (a.j=b.i ∨ b.j=a.i ∨ Side a b ∨ Side b a)

def sideTest (a b : Ed L) : Bool :=
  let u := a.q.minus a.p
  let v := b.p.minus a.p
  let w := b.q.minus a.p
  (posCross u v && posCross u w) || (posCross v u && posCross w u)

theorem swap (u v : Pt ℤ) : cross u v = -cross v u := by unfold cross; ring

theorem side_sound {a b : Ed L} {x y z : ℤ} (h : sideTest a b=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : Side (a.ev x y z) (b.ev x y z) := by
  simp only [sideTest,Bool.or_eq_true,Bool.and_eq_true] at h
  simp only [Side,Ed.ev]
  rcases h with ⟨s,t⟩|⟨s,t⟩
  · simpa only [evalMinus] using mul_pos (posCross_sound s hx hy hz) (posCross_sound t hx hy hz)
  have e:=mul_pos (posCross_sound s hx hy hz) (posCross_sound t hx hy hz)
  rw [swap,swap _ ((a.q.minus a.p).ev x y z),neg_mul_neg] at e
  simpa only [evalMinus] using e

def Aff.lin (a : Aff) (k p : L) : L :=
  ⟨a.a+a.b*k.a+a.c*p.a,a.b*k.b+a.c*p.b,a.b*k.c+a.c*p.c,a.b*k.d+a.c*p.d⟩

def Frame.lin (f : Frame) (k p : L) : Ed L :=
  ⟨f.ed.i.lin k p,f.ed.j.lin k p,
    ⟨f.ed.p.t.lin k p,f.ed.p.h.lin k p⟩,⟨f.ed.q.t.lin k p,f.ed.q.h.lin k p⟩⟩

theorem eval_lin {k p : L} {x y z : ℤ} {K P : ℕ} (a : Aff)
    (hk : k.ev x y z = K) (hp : p.ev x y z = P) :
    (a.lin k p).ev x y z = a.val K P := by
  unfold Aff.val
  rw [← hk,← hp]
  simp only [Aff.lin,L.ev]
  ring

theorem eval_frame {k p : L} {x y z : ℤ} {K P : ℕ} (a : Frame)
    (hk : k.ev x y z = K) (hp : p.ev x y z = P) :
    (a.lin k p).ev x y z = a.val K P := by
  simp only [Frame.lin,Ed.ev,Pt.ev,Frame.val,eval_lin _ hk hp]


def O : L := ⟨0,0,0,0⟩
def X : L := ⟨0,1,0,0⟩
def XY : L := ⟨0,1,1,0⟩
def XY1 : L := ⟨1,1,1,0⟩
def XYZ1 : L := ⟨1,1,1,1⟩


def posThin (u v : Pt L) : Bool :=
  decide (0<u.t.a*v.h.a-u.h.a*v.t.a ∧
          0≤u.t.a*v.h.b-u.h.a*v.t.b+u.t.b*v.h.a-u.h.b*v.t.a ∧
          0≤u.t.b*v.h.b-u.h.b*v.t.b)

theorem posThin_sound {u v : Pt L} {x : ℤ} (h : posThin u v=true)
    (hx : 0≤x) : 0<cross (u.ev x 0 0) (v.ev x 0 0) := by
  obtain ⟨h0,h1,h2⟩:=of_decide_eq_true h
  simp [cross,Pt.ev,L.ev]
  linarith only [h0,mul_nonneg h1 hx,mul_nonneg h2 (show 0≤x*x by positivity)]

def sideThin (a b : Ed L) : Bool :=
  let u := a.q.minus a.p
  let v := b.p.minus a.p
  let w := b.q.minus a.p
  (posThin u v && posThin u w) || (posThin v u && posThin w u)


theorem sideThin_sound {a b : Ed L} {x : ℤ} (h : sideThin a b=true)
    (hx : 0≤x) : Side (a.ev x 0 0) (b.ev x 0 0) := by
  simp only [sideThin,Bool.or_eq_true,Bool.and_eq_true] at h
  simp only [Side,Ed.ev]
  rcases h with ⟨s,t⟩|⟨s,t⟩
  · simpa only [evalMinus] using mul_pos (posThin_sound s hx) (posThin_sound t hx)
  have e:=mul_pos (posThin_sound s hx) (posThin_sound t hx)
  rw [swap,swap _ ((a.q.minus a.p).ev x 0 0),neg_mul_neg] at e
  simpa only [evalMinus] using e

-- 对常规行，先把仿射系数平移到自然数范围。
-- 行列式的正负等价于两个自然数和的大小关系。
def liftN (x : ℤ) := (x+2048).toNat
def fitsL (u : L) : Bool := decide (-2048≤u.a ∧ -2048≤u.b)
def fitsP (p : Pt L) : Bool := fitsL p.t && fitsL p.h
def fitsE (u : Ed L) : Bool :=
  fitsL u.i && fitsL u.j && fitsL (u.p.t.add u.p.h) && fitsP u.p && fitsP u.q

def sepN (u v : L) : Bool :=
  if Nat.ble (Nat.add (liftN u.a) 1) (liftN v.a) then Nat.ble (liftN u.b) (liftN v.b)
  else Nat.ble (Nat.add (liftN v.a) 1) (liftN u.a) && Nat.ble (liftN v.b) (liftN u.b)

theorem sepN_ok {u v : L} {x : ℤ} (hu : fitsL u = true) (hv : fitsL v = true)
    (h : sepN u v=true) (hx : 0≤x) : u.ev x 0 0 ≠ v.ev x 0 0 := by
  simp only [fitsL,decide_eq_true_eq] at hu hv
  simp only [sepN,Nat.ble_eq,liftN,Nat.add_eq] at h
  split at h
  · simp only [Nat.ble_eq] at h
    simp [L.ev]
    linarith [mul_le_mul_of_nonneg_right (show u.b ≤ v.b by omega) hx,
      show u.a < v.a by omega]
  · simp only [Bool.and_eq_true,Nat.ble_eq] at h
    simp [L.ev]
    linarith [mul_le_mul_of_nonneg_right (show v.b ≤ u.b by omega) hx,
      show v.a < u.a by omega]

def plusD (a b c d : Pt L) (s t : L → ℤ) :=
  Nat.add (Nat.add (Nat.mul (liftN (s b.t)) (liftN (t d.h))) (Nat.mul (liftN (s a.t)) (liftN (t c.h))))
    (Nat.add (Nat.mul (liftN (s b.h)) (liftN (t c.t))) (Nat.mul (liftN (s a.h)) (liftN (t d.t))))

def coeff (a b c d : Pt L) (s t : L → ℤ) : ℤ :=
  (s b.t-s a.t)*(t d.h-t c.h) - (s b.h-s a.h)*(t d.t-t c.t)

theorem plusD_eq (a b c d : Pt L) (s t : L → ℤ)
    (hs : ∀ u, fitsL u=true → -2048≤ s u) (ht : ∀ u, fitsL u=true → -2048≤ t u)
    (ha : fitsP a=true) (hb : fitsP b=true) (hc : fitsP c=true) (hd : fitsP d=true) :
    (plusD a b c d s t : ℤ) - plusD b a c d s t = coeff a b c d s t := by
  simp only [fitsP,Bool.and_eq_true] at ha hb hc hd
  have hs' (u : L) (h : fitsL u=true) : (liftN (s u) : ℤ)=s u+2048 :=
    Int.toNat_of_nonneg (by have := hs u h; omega)
  have ht' (u : L) (h : fitsL u=true) : (liftN (t u) : ℤ)=t u+2048 :=
    Int.toNat_of_nonneg (by have := ht u h; omega)
  simp only [plusD, Nat.add_eq,Nat.mul_eq,Nat.cast_add, Nat.cast_mul, hs' _ ha.1, hs' _ ha.2, hs' _ hb.1,
    hs' _ hb.2, ht' _ hc.1, ht' _ hc.2, ht' _ hd.1, ht' _ hd.2, coeff]
  ring

def dp (a b c d : Pt L) : Bool :=
  Nat.ble (Nat.add (plusD b a c d L.a L.a) (1)) (plusD a b c d L.a L.a) &&
  Nat.ble (plusD b a c d L.b L.b) (plusD a b c d L.b L.b) &&
  Nat.ble (Nat.add (plusD b a c d L.a L.b) (plusD b a c d L.b L.a))
    (Nat.add (plusD a b c d L.a L.b) (plusD a b c d L.b L.a))

theorem dp_ok {a b c d : Pt L} (ha : fitsP a=true) (hb : fitsP b=true)
    (hc : fitsP c=true) (hd : fitsP d=true) (h : dp a b c d=true) :
    posThin (b.minus a) (d.minus c)=true := by
  have A : ∀ u, fitsL u=true → -2048≤u.a := fun _ h => (of_decide_eq_true h).1
  have B : ∀ u, fitsL u=true → -2048≤u.b := fun _ h => (of_decide_eq_true h).2
  have eq := fun s t hs ht => plusD_eq a b c d s t hs ht ha hb hc hd
  have h1 := eq L.a L.a A A
  have h2 := eq L.b L.b B B
  have h3 := eq L.a L.b A B
  have h4 := eq L.b L.a B A
  simp only [dp,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at h
  unfold posThin
  apply decide_eq_true
  simp only [coeff] at h1 h2 h3 h4
  simp only [Pt.minus,L.sub]
  omega

def slopeN (a b : Ed L) : Bool :=
  (dp a.p a.q a.p b.p && dp a.p a.q a.p b.q) ||
  (dp a.p b.p a.p a.q && dp a.p b.q a.p a.q)

theorem slopeN_ok {a b : Ed L} (ha : fitsP a.p=true) (hb : fitsP a.q=true)
    (hc : fitsP b.p=true) (hd : fitsP b.q=true) (h : slopeN a b=true) :
    sideThin a b=true := by
  simp only [slopeN,sideThin,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  rcases h with ⟨u,v⟩ | ⟨u,v⟩
  · exact .inl ⟨dp_ok ha hb ha hc u,dp_ok ha hb ha hd v⟩
  · exact .inr ⟨dp_ok ha hc ha hb u,dp_ok ha hd ha hb v⟩

def fastPair (a b : Ed L) : Bool :=
  fitsE a && fitsE b && sepN a.i b.i && sepN a.p.t b.p.t &&
  sepN (a.p.t.add a.p.h) (b.p.t.add b.p.h) &&
  (dp a.p a.q b.p b.q || dp b.p b.q a.p a.q) &&
  ((sepN a.j b.i && sepN b.j a.i && (slopeN a b || slopeN b a)) ||
   (decide (a.j=b.i ∧ a.q=b.p) && sepN b.j a.i) ||
   (decide (b.j=a.i ∧ b.q=a.p) && sepN a.j b.i))

theorem fastPair_ok {a b : Ed L} {x : ℤ} (h : fastPair a b=true)
    (hx : 0≤x) : Pair (a.ev x 0 0) (b.ev x 0 0) := by
  simp only [fastPair,fitsE,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ai,aj⟩,ay⟩,ap⟩,aq⟩,⟨⟨⟨⟨bi,bj⟩,by'⟩,bp⟩,bq⟩⟩,i⟩,t⟩,s⟩,d⟩,g⟩:=h
  refine ⟨sepN_ok ai bi i hx,sepN_ok (Bool.and_eq_true _ _ |>.mp ap).1
    (Bool.and_eq_true _ _ |>.mp bp).1 t hx,?_,?_,?_⟩
  · simpa only [Ed.ev,Pt.ev,evalAdd] using sepN_ok ay by' s hx
  · simp only [Ed.ev]
    rcases d with d|d
    · simpa only [evalMinus] using (posThin_sound (dp_ok ap aq bp bq d) hx).ne'
    rw [swap]
    exact neg_ne_zero.mpr (by simpa only [evalMinus] using (posThin_sound (dp_ok bp bq ap aq d) hx).ne')
  simp only [Ed.ev]
  rcases g with (⟨⟨e,f⟩,g⟩|⟨⟨e,p⟩,f⟩)|⟨⟨f,p⟩,e⟩
  · refine ⟨fun he => (sepN_ok aj bi e hx he).elim,fun hf => (sepN_ok bj ai f hx hf).elim,
      .inr (.inr ?_)⟩
    exact g.imp (fun r => sideThin_sound (slopeN_ok ap aq bp bq r) hx)
      (fun r => sideThin_sound (slopeN_ok bp bq ap aq r) hx)
  · exact ⟨fun _ => by rw [p],fun hf => (sepN_ok bj ai f hx hf).elim, .inl (by rw [e])⟩
  · exact ⟨fun he => (sepN_ok aj bi e hx he).elim,fun _ => by rw [p], .inr (.inl (by rw [f]))⟩

def fitsL4 (u : L) : Bool := decide (-2048≤u.a ∧ -2048≤u.b ∧ -2048≤u.c ∧ -2048≤u.d)
def fitsP4 (p : Pt L) : Bool := fitsL4 p.t && fitsL4 p.h
def fitsE4 (u : Ed L) : Bool :=
  fitsL4 u.i && fitsL4 u.j && fitsL4 (u.p.t.add u.p.h) && fitsP4 u.p && fitsP4 u.q

def sepN4 (u v : L) : Bool :=
  if Nat.ble (Nat.add (liftN u.a) 1) (liftN v.a) then
    Nat.ble (liftN u.b) (liftN v.b) && Nat.ble (liftN u.c) (liftN v.c) && Nat.ble (liftN u.d) (liftN v.d)
  else Nat.ble (Nat.add (liftN v.a) 1) (liftN u.a) && Nat.ble (liftN v.b) (liftN u.b) &&
    Nat.ble (liftN v.c) (liftN u.c) && Nat.ble (liftN v.d) (liftN u.d)

theorem sepN4_ok {u v : L} {x y z : ℤ} (hu : fitsL4 u = true) (hv : fitsL4 v = true)
    (h : sepN4 u v=true) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : u.ev x y z ≠ v.ev x y z := by
  simp only [fitsL4,decide_eq_true_eq] at hu hv
  simp only [sepN4,Nat.ble_eq,liftN,Nat.add_eq] at h
  split at h
  · simp only [Bool.and_eq_true,Nat.ble_eq] at h
    simp [L.ev]
    linarith [mul_le_mul_of_nonneg_right (show u.b ≤ v.b by omega) hx,
      mul_le_mul_of_nonneg_right (show u.c ≤ v.c by omega) hy,
      mul_le_mul_of_nonneg_right (show u.d ≤ v.d by omega) hz,
      show u.a < v.a by omega]
  · simp only [Bool.and_eq_true,Nat.ble_eq] at h
    simp [L.ev]
    linarith [mul_le_mul_of_nonneg_right (show v.b ≤ u.b by omega) hx,
      mul_le_mul_of_nonneg_right (show v.c ≤ u.c by omega) hy,
      mul_le_mul_of_nonneg_right (show v.d ≤ u.d by omega) hz,
      show v.a < u.a by omega]

theorem plusD_eq4 (a b c d : Pt L) (s t : L → ℤ)
    (hs : ∀ u, fitsL4 u=true → -2048≤ s u) (ht : ∀ u, fitsL4 u=true → -2048≤ t u)
    (ha : fitsP4 a=true) (hb : fitsP4 b=true) (hc : fitsP4 c=true) (hd : fitsP4 d=true) :
    (plusD a b c d s t : ℤ) - plusD b a c d s t = coeff a b c d s t := by
  simp only [fitsP4,Bool.and_eq_true] at ha hb hc hd
  have hs' (u : L) (h : fitsL4 u=true) : (liftN (s u) : ℤ)=s u+2048 :=
    Int.toNat_of_nonneg (by have := hs u h; omega)
  have ht' (u : L) (h : fitsL4 u=true) : (liftN (t u) : ℤ)=t u+2048 :=
    Int.toNat_of_nonneg (by have := ht u h; omega)
  simp only [plusD, Nat.add_eq,Nat.mul_eq,Nat.cast_add, Nat.cast_mul, hs' _ ha.1, hs' _ ha.2, hs' _ hb.1,
    hs' _ hb.2, ht' _ hc.1, ht' _ hc.2, ht' _ hd.1, ht' _ hd.2, coeff]
  ring

def dp4 (a b c d : Pt L) : Bool :=
  Nat.ble (Nat.succ (plusD b a c d L.a L.a)) (plusD a b c d L.a L.a) &&
  Nat.ble (Nat.add (plusD b a c d L.a L.b) (plusD b a c d L.b L.a)) (Nat.add (plusD a b c d L.a L.b) (plusD a b c d L.b L.a)) &&
  Nat.ble (Nat.add (plusD b a c d L.a L.c) (plusD b a c d L.c L.a)) (Nat.add (plusD a b c d L.a L.c) (plusD a b c d L.c L.a)) &&
  Nat.ble (Nat.add (plusD b a c d L.a L.d) (plusD b a c d L.d L.a)) (Nat.add (plusD a b c d L.a L.d) (plusD a b c d L.d L.a)) &&
  Nat.ble (plusD b a c d L.b L.b) (plusD a b c d L.b L.b) &&
  Nat.ble (Nat.add (plusD b a c d L.b L.c) (plusD b a c d L.c L.b)) (Nat.add (plusD a b c d L.b L.c) (plusD a b c d L.c L.b)) &&
  Nat.ble (Nat.add (plusD b a c d L.b L.d) (plusD b a c d L.d L.b)) (Nat.add (plusD a b c d L.b L.d) (plusD a b c d L.d L.b)) &&
  Nat.ble (plusD b a c d L.c L.c) (plusD a b c d L.c L.c) &&
  Nat.ble (Nat.add (plusD b a c d L.c L.d) (plusD b a c d L.d L.c)) (Nat.add (plusD a b c d L.c L.d) (plusD a b c d L.d L.c)) &&
  Nat.ble (plusD b a c d L.d L.d) (plusD a b c d L.d L.d)

set_option maxHeartbeats 1200000 in
theorem dp4_ok {a b c d : Pt L} (ha : fitsP4 a=true) (hb : fitsP4 b=true)
    (hc : fitsP4 c=true) (hd : fitsP4 d=true) (h : dp4 a b c d=true) :
    posCross (b.minus a) (d.minus c)=true := by
  have A : ∀ u, fitsL4 u=true → -2048≤u.a := fun _ h => (of_decide_eq_true h).1
  have B : ∀ u, fitsL4 u=true → -2048≤u.b := fun _ h => (of_decide_eq_true h).2.1
  have C : ∀ u, fitsL4 u=true → -2048≤u.c := fun _ h => (of_decide_eq_true h).2.2.1
  have D : ∀ u, fitsL4 u=true → -2048≤u.d := fun _ h => (of_decide_eq_true h).2.2.2
  have eq := fun s t hs ht => plusD_eq4 a b c d s t hs ht ha hb hc hd
  have haa := eq L.a L.a A A
  have hab := eq L.a L.b A B
  have hac := eq L.a L.c A C
  have had := eq L.a L.d A D
  have hba := eq L.b L.a B A
  have hbb := eq L.b L.b B B
  have hbc := eq L.b L.c B C
  have hbd := eq L.b L.d B D
  have hca := eq L.c L.a C A
  have hcb := eq L.c L.b C B
  have hcc := eq L.c L.c C C
  have hcd := eq L.c L.d C D
  have hda := eq L.d L.a D A
  have hdb := eq L.d L.b D B
  have hdc := eq L.d L.c D C
  have hdd := eq L.d L.d D D
  simp only [dp4,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at h
  unfold posCross
  apply decide_eq_true
  simp only [coeff] at haa hab hac had hba hbb hbc hbd hca hcb hcc hcd hda hdb hdc hdd
  simp only [Pt.minus,L.sub]
  omega

def slopeN4 (a b : Ed L) : Bool :=
  (dp4 a.p a.q a.p b.p && dp4 a.p a.q a.p b.q) ||
  (dp4 a.p b.p a.p a.q && dp4 a.p b.q a.p a.q)

theorem slopeN4_ok {a b : Ed L} (ha : fitsP4 a.p=true) (hb : fitsP4 a.q=true)
    (hc : fitsP4 b.p=true) (hd : fitsP4 b.q=true) (h : slopeN4 a b=true) :
    sideTest a b=true := by
  simp only [slopeN4,sideTest,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  rcases h with ⟨u,v⟩ | ⟨u,v⟩
  · exact .inl ⟨dp4_ok ha hb ha hc u,dp4_ok ha hb ha hd v⟩
  · exact .inr ⟨dp4_ok ha hc ha hb u,dp4_ok ha hd ha hb v⟩

def fastPair4 (a b : Ed L) : Bool :=
  fitsE4 a && fitsE4 b && sepN4 a.i b.i && sepN4 a.p.t b.p.t &&
  sepN4 (a.p.t.add a.p.h) (b.p.t.add b.p.h) &&
  (dp4 a.p a.q b.p b.q || dp4 b.p b.q a.p a.q) &&
  ((sepN4 a.j b.i && sepN4 b.j a.i && (slopeN4 a b || slopeN4 b a)) ||
   (decide (a.j=b.i ∧ a.q=b.p) && sepN4 b.j a.i) ||
   (decide (b.j=a.i ∧ b.q=a.p) && sepN4 a.j b.i))

theorem fastPair4_ok {a b : Ed L} {x y z : ℤ} (h : fastPair4 a b=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : Pair (a.ev x y z) (b.ev x y z) := by
  simp only [fastPair4,fitsE4,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ai,aj⟩,ay⟩,ap⟩,aq⟩,⟨⟨⟨⟨bi,bj⟩,by'⟩,bp⟩,bq⟩⟩,i⟩,t⟩,s⟩,d⟩,g⟩:=h
  refine ⟨sepN4_ok ai bi i hx hy hz,sepN4_ok (Bool.and_eq_true _ _ |>.mp ap).1
    (Bool.and_eq_true _ _ |>.mp bp).1 t hx hy hz,?_,?_,?_⟩
  · simpa only [Ed.ev,Pt.ev,evalAdd] using sepN4_ok ay by' s hx hy hz
  · simp only [Ed.ev]
    rcases d with d|d
    · simpa only [evalMinus] using (posCross_sound (dp4_ok ap aq bp bq d) hx hy hz).ne'
    rw [swap]
    exact neg_ne_zero.mpr (by simpa only [evalMinus] using (posCross_sound (dp4_ok bp bq ap aq d) hx hy hz).ne')
  simp only [Ed.ev]
  rcases g with (⟨⟨e,f⟩,g⟩|⟨⟨e,p⟩,f⟩)|⟨⟨f,p⟩,e⟩
  · refine ⟨fun he => (sepN4_ok aj bi e hx hy hz he).elim,fun hf => (sepN4_ok bj ai f hx hy hz hf).elim,
      .inr (.inr ?_)⟩
    exact g.imp (fun r => side_sound (slopeN4_ok ap aq bp bq r) hx hy hz)
      (fun r => side_sound (slopeN4_ok bp bq ap aq r) hx hy hz)
  · exact ⟨fun _ => by rw [p],fun hf => (sepN4_ok bj ai f hx hy hz hf).elim, .inl (by rw [e])⟩
  · exact ⟨fun he => (sepN4_ok aj bi e hx hy hz he).elim,fun _ => by rw [p], .inr (.inl (by rw [f]))⟩

def quick (a b : Frame) (k p q : L) : Bool :=
  fastPair4 (a.lin k p) (b.lin k q)

def L.xLo (u : L) : L := ⟨u.a,0,u.c,u.d⟩
def L.xHi (u : L) : L := ⟨u.a+u.b,u.b,u.c,u.d⟩
def L.yLo (u : L) : L := ⟨u.a,u.b,0,u.d⟩
def L.yHi (u : L) : L := ⟨u.a+u.c,u.b,u.c,u.d⟩

def cone (a b : Frame) (k p q : L) : Bool :=
  quick a b k p q ||
  (quick a b k.xLo p.xLo q.xLo && quick a b k.xHi p.xHi q.xHi) ||
  (quick a b k.yLo p.yLo q.yLo && quick a b k.yHi p.yHi q.yHi)

theorem quick_sound {a b : Frame} {k p q : L} {x y z : ℤ} {K P Q : ℕ}
    (h : quick a b k p q=true) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hk : k.ev x y z=K) (hp : p.ev x y z=P) (hq : q.ev x y z=Q) :
    Pair (a.val K P) (b.val K Q) := by
  have u:=fastPair4_ok h hx hy hz
  rw [eval_frame a hk hp,eval_frame b hk hq] at u
  exact u

theorem cone_sound {a b : Frame} {k p q : L} {x y z : ℤ} {K P Q : ℕ}
    (h : cone a b k p q=true) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hk : k.ev x y z=K) (hp : p.ev x y z=P) (hq : q.ev x y z=Q) :
    Pair (a.val K P) (b.val K Q) := by
  simp only [cone,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (h|⟨lo,hi⟩)|⟨lo,hi⟩
  · exact quick_sound h hx hy hz hk hp hq
  · by_cases e : x=0
    · subst x
      exact quick_sound lo hx hy hz (by simpa [L.xLo,L.ev] using hk)
        (by simpa [L.xLo,L.ev] using hp) (by simpa [L.xLo,L.ev] using hq)
    apply quick_sound hi (show 0≤x-1 by omega) hy hz
    all_goals simp only [L.ev,L.xHi] at hk hp hq ⊢;linarith
  by_cases e : y=0
  · subst y
    exact quick_sound lo hx hy hz (by simpa [L.yLo,L.ev] using hk)
      (by simpa [L.yLo,L.ev] using hp) (by simpa [L.yLo,L.ev] using hq)
  apply quick_sound hi hx (show 0≤y-1 by omega) hz
  all_goals simp only [L.ev,L.yHi] at hk hp hq ⊢;linarith

def Aff.simple (a : Aff) (g : ℕ) : L :=
  ⟨if g=0 then a.a else a.a+a.b*g,a.b,0,0⟩
def Frame.simple (a : Frame) (g : ℕ) : Ed L :=
  ⟨a.ed.i.simple g,a.ed.j.simple g,
  ⟨a.ed.p.t.simple g,a.ed.p.h.simple g⟩,⟨a.ed.q.t.simple g,a.ed.q.h.simple g⟩⟩
theorem eval_simple (a : Frame) {g K : ℕ} (_h : g≤K) :
    (a.simple g).ev (K-g) 0 0 = a.val K 0 := by
  have E : ∀ f : Aff, (f.simple g).ev (K-g) 0 0 = f.val K 0 := by
    intro f
    by_cases u : g=0
    · simp [Aff.simple,L.ev,Aff.val,u]
    simp [Aff.simple,L.ev,Aff.val,u]
    ring
  simp only [Frame.simple,Ed.ev,Pt.ev,Frame.val,E]

def across (a b : Frame) (guard : ℕ) : Bool :=
  if a.many then
    if b.many then cone a b XY X X &&
      (cone a b XYZ1 X XY1 && cone a b XYZ1 XY1 X)
    else cone a b XY X O
  else if b.many then cone a b XY O X
  else fastPair (a.simple guard) (b.simple guard)

theorem across_sound {a b : Frame} {G K P Q : ℕ}
    (h : across a b G=true) (hg : G≤K) (hp : P<a.size K) (hq : Q<b.size K) :
    Pair (a.val K P) (b.val K Q) := by
  simp only [across,Frame.size] at h hp hq
  split at h <;> rename_i ha <;> simp only [ha,↓reduceIte,Bool.false_eq_true] at hp
  · split at h <;> rename_i hb <;> simp only [hb,↓reduceIte,Bool.false_eq_true] at hq
    · simp only [Bool.and_eq_true] at h
      rcases lt_trichotomy P Q with l|l|l
      · apply cone_sound h.2.1 (Int.natCast_nonneg P) (show (0:ℤ)≤Q-P-1 by omega)
          (show (0:ℤ)≤K-Q by omega)
        all_goals simp [XYZ1,XY1,X,L.ev] <;> omega
      · apply cone_sound h.1 (Int.natCast_nonneg P) (show (0:ℤ)≤K-P by omega) (le_refl 0)
        all_goals simp [XY,X,L.ev] <;> omega
      apply cone_sound h.2.2 (Int.natCast_nonneg Q) (show (0:ℤ)≤P-Q-1 by omega)
          (show (0:ℤ)≤K-P by omega)
      all_goals simp [XYZ1,XY1,X,L.ev] <;> omega
    apply cone_sound h (Int.natCast_nonneg P) (show (0:ℤ)≤K-P by omega) (le_refl 0)
    all_goals simp [XY,X,O,L.ev] <;> omega
  split at h <;> rename_i hb <;> simp only [hb,↓reduceIte,Bool.false_eq_true] at hq
  · apply cone_sound h (Int.natCast_nonneg Q) (show (0:ℤ)≤K-Q by omega) (le_refl 0)
    all_goals simp [XY,X,O,L.ev] <;> omega

  have e:=fastPair_ok h (show (0:ℤ)≤K-G by omega)
  rw [eval_simple a hg,eval_simple b hg] at e
  have p : P=0:=by omega
  have q : Q=0:=by omega
  rwa [p,q]

def oneL : L := ⟨1,0,0,0⟩
def boundsTest (n : L) (u : Ed L) : Bool :=
  let v := u.p.t.add u.p.h
  u.i.nonneg && ((n.sub (u.i.add oneL)).nonneg &&
    (decide (u.j=u.i.add oneL ∨ (u.i.add oneL=n ∧ u.j=O)) &&
    ((n.sub (u.j.add oneL)).nonneg &&
    ((u.p.t.sub oneL).nonneg && ((n.sub u.p.t).nonneg &&
    ((v.sub oneL).nonneg && (n.sub v).nonneg))))))

theorem bounds_sound {n : L} {u : Ed L} {x y z : ℤ} {N : ℕ} (h : boundsTest n u=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (e : n.ev x y z=N) :
    Bounds N (u.ev x y z) := by
  simp only [boundsTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,j,d,l,a,b,c,f⟩:=h
  have E : oneL.ev x y z=1 := by simp [oneL,L.ev]
  have F : O.ev x y z=0 := by simp [O,L.ev]
  have H := fun {v : L} (t : v.nonneg=true) => L.zero t hx hy hz
  have J:=H j
  have Lb:=H l
  have A:=H a
  have B:=H b
  have C:=H c
  have D:=H f
  simp only [evalAdd,evalSub,E,e] at J Lb A B C D
  simp only [Bounds,Ed.ev,Pt.ev]
  refine ⟨H i,by omega,?_,by omega,by omega,by omega,by omega,by omega⟩
  rcases d with d|⟨d,r⟩
  · left;rw [d,evalAdd,E]
  right
  rw [← E,← evalAdd,d,e,r,F]
  exact ⟨rfl,rfl⟩

def single (a : Frame) (base step : ℕ) : Bool :=
  if a.many then boundsTest ⟨base,step,step,0⟩ (a.lin XY X) &&
    cone a a XYZ1 X XY1
  else boundsTest ⟨base,step,0,0⟩ (a.lin X O)

theorem single_bounds {a : Frame} {B S K P : ℕ}
    (h : single a B S=true) (hp : P<a.size K) :
    Bounds (B+S*K) (a.val K P) := by
  unfold single at h
  unfold Frame.size at hp
  split at h <;> rename_i ha <;> simp only [ha,↓reduceIte,Bool.false_eq_true] at hp
  · have D := bounds_sound (Bool.and_eq_true _ _ |>.mp h).1 (Int.natCast_nonneg P)
      (show (0:ℤ)≤K-P by omega) (le_refl 0)
      (N:=B+S*K) (by simp [L.ev];ring)
    rwa [eval_frame a (K:=K) (P:=P) (by simp [XY,L.ev]) (by simp [X,L.ev])] at D
  have D := bounds_sound h (Int.natCast_nonneg K) (le_refl 0) (le_refl 0)
    (N:=B+S*K) (by simp [L.ev])
  rwa [eval_frame a (K:=K) (P:=P) (by simp [X,L.ev]) (by simp [O,L.ev];omega)] at D

theorem pw_range {R : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ i j : ℕ, i<j → j<n → R i j) : (List.range n).Pairwise R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.pairwise_append]
    refine ⟨ih (fun i j l e => h i j l (by omega)),by simp,?_⟩
    simp only [List.mem_range,List.mem_singleton]
    rintro a l b rfl
    exact h a _ l (by omega)

theorem one_group {a : Frame} {B S : ℕ}
    (h : single a B S=true) (K : ℕ) : (a.rows K).Pairwise Pair := by
  rw [Frame.rows,List.pairwise_map]
  apply pw_range
  intro P Q l r
  unfold single at h
  unfold Frame.size at r
  split at h <;> rename_i ha <;> simp only [ha,↓reduceIte,Bool.false_eq_true] at r
  · have c := (Bool.and_eq_true _ _ |>.mp h).2
    apply cone_sound c (Int.natCast_nonneg P) (show (0:ℤ)≤Q-P-1 by omega)
      (show (0:ℤ)≤K-Q by omega)
    all_goals simp [XYZ1,XY1,X,L.ev] <;> omega
  omega

def scan (G : ℕ) : ℕ → List Frame → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,a::t => (t.all fun b => across a b G) && scan G n t

def Whole (G : ℕ) (fs : List Frame) : Prop :=
  fs.Pairwise fun a b => across a b G=true

theorem join {G : ℕ} {fs : List Frame} (n : ℕ) (t : scan G n fs=true)
    (h : Whole G (fs.drop n)) : Whole G fs := by
  induction n generalizing fs with
  | zero => simpa using h
  | succ n ih =>
    cases fs with
    | nil => simp [Whole]
    | cons a fs =>
      simp only [scan,Bool.and_eq_true,List.all_eq_true] at t
      exact List.pairwise_cons.mpr ⟨t.1,ih t.2 h⟩

theorem joinAt {G : ℕ} {fs : List Frame} (offset n : ℕ)
    (t : scan G n (fs.drop offset)=true)
    (h : Whole G (fs.drop (offset+n))) : Whole G (fs.drop offset) := by
  apply join n t
  rwa [List.drop_drop]

theorem checked_pairs {G B S K : ℕ} {fs : List Frame}
    (w : Whole G fs) (h : (fs.all fun a => single a B S)=true) (g : G≤K) :
    (edges fs K).Pairwise Pair := by
  refine List.pairwise_flatMap.mpr ⟨fun a ha =>
    one_group (List.all_eq_true.mp h a ha) K,?_⟩
  apply List.Pairwise.imp _ w
  intro a b d u hu v hv
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hu
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hv
  exact across_sound d g (List.mem_range.mp hp) (List.mem_range.mp hq)

theorem checked_bounds {B S K : ℕ} {fs : List Frame}
    (h : (fs.all fun a => single a B S)=true) :
    ∀ u ∈ edges fs K, Bounds (B+S*K) u := by
  intro u hu
  obtain ⟨a,ha,hu⟩:=List.mem_flatMap.mp hu
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hu
  exact single_bounds (List.all_eq_true.mp h a ha) (List.mem_range.mp hp)

theorem edge_length (fs : List Frame) (K : ℕ) :
    (edges fs K).length=fs.length+(fs.filter Frame.many).length*K := by
  induction fs with
  | nil => simp [edges]
  | cons a fs ih =>
    change (a.rows K ++ edges fs K).length = _
    rw [List.length_append,ih]
    by_cases h : a.many <;>
      simp [Frame.rows,Frame.size,h,add_mul] <;> omega

end Strip

namespace Strip


-- The determinant in (t,h) is also the determinant in (x,y)=(t,t+h).
-- A sum of products of affine terms over p=0,...,n-1, multiplied by six.
private def areaProd (u v : Aff) (k n : ℕ) : ℤ :=
  let m := (n : ℤ)
  let a := (u.a + u.b*k)
  let b := (v.a + v.b*k)
  6*m*a*b + 3*m*(m-1)*(a*v.c + b*u.c) + m*(m-1)*(2*m-1)*u.c*v.c

private theorem areaProd_succ (u v : Aff) (k n : ℕ) :
    areaProd u v k (n+1) = areaProd u v k n + 6*u.val k n*v.val k n := by
  simp only [areaProd, Aff.val, Nat.cast_add, Nat.cast_one]
  ring

private theorem area_row (f : Frame) (k n : ℕ) :
    6 * (((List.range n).map (f.val k)).map (fun e => cross e.p e.q)).sum =
      areaProd f.ed.p.t f.ed.q.h k n - areaProd f.ed.p.h f.ed.q.t k n := by
  induction n with
  | zero => simp [areaProd]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, mul_add, ih,
      areaProd_succ, areaProd_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Frame.val, cross]
    ring

private def areaTerm (f : Frame) (u v : Aff) (k : ℕ) :=
  areaProd u v k (f.size k)

private theorem area_cons_six (f : Frame) (fs : List Frame) (k : ℕ) :
    6 * area (f::fs) k =
      areaTerm f f.ed.p.t f.ed.q.h k - areaTerm f f.ed.p.h f.ed.q.t k + 6 * area fs k := by
  simp only [area, edges, List.flatMap_cons, List.map_append, List.sum_append,
    mul_add, Frame.rows, area_row, areaTerm]

-- Six times the cubic interpolating u,v,w,z at 0,1,2,3.
private def areaBlend (k u v w z : ℤ) : ℤ :=
  -(k-1)*(k-2)*(k-3)*u + 3*k*(k-2)*(k-3)*v - 3*k*(k-1)*(k-3)*w + k*(k-1)*(k-2)*z

set_option maxHeartbeats 800000 in
private theorem areaTerm_interp (f : Frame) (u v : Aff) (k : ℕ) :
    6 * areaTerm f u v k =
      areaBlend k (areaTerm f u v 0) (areaTerm f u v 1)
        (areaTerm f u v 2) (areaTerm f u v 3) := by
  cases h : f.many <;> simp [areaTerm, areaProd, Frame.size, h, areaBlend] <;> ring

private theorem area_interp (fs : List Frame) (k : ℕ) :
    6 * (6 * area fs k) =
      areaBlend k (6 * area fs 0) (6 * area fs 1) (6 * area fs 2) (6 * area fs 3) := by
  induction fs with
  | nil => simp [area, edges, areaBlend]
  | cons f fs ih =>
    simp only [area_cons_six]
    rw [mul_add, mul_sub, ih, areaTerm_interp, areaTerm_interp]
    unfold areaBlend
    ring

def areaTest (fs : List Frame) (base step : ℕ) : Bool :=
  decide (area fs 0 = (base:ℤ)-2 ∧ area fs 1 = (base:ℤ)+step-2 ∧
    area fs 2 = (base:ℤ)+step*2-2 ∧ area fs 3 = (base:ℤ)+step*3-2)

theorem area_sound {fs : List Frame} {base step : ℕ}
    (h : areaTest fs base step = true) (k : ℕ) :
    area fs k = (base:ℤ)+step*k-2 := by
  unfold areaTest at h
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true h
  have hs := area_interp fs k
  rw [h0,h1,h2,h3] at hs
  unfold areaBlend at hs
  apply mul_left_cancel₀ (by decide : (36:ℤ) ≠ 0)
  linear_combination hs

end Strip


namespace Strip

open OMA.S_oeis_a288247

private theorem pair_flip {a b : Ed ℤ} (h : Pair a b) : Pair b a := by
  obtain ⟨i,x,y,d,p,q,u⟩ := h
  refine ⟨i.symm,x.symm,y.symm,?_,q,p,?_⟩
  · have eq : cross (b.q.diff b.p) (a.q.diff a.p) = -cross (a.q.diff a.p) (b.q.diff b.p) := by
      unfold cross
      ring
    rw [eq]
    exact neg_ne_zero.mpr d
  · tauto

private def xy (p : Pt ℤ) : ℤ × ℤ := (p.t,p.t+p.h)

private theorem xy_det (p q : Pt ℤ) : det (xy p) (xy q) = cross p q := by
  simp only [det, xy, cross]
  ring

private theorem xy_diff (p q : Pt ℤ) : xy p - xy q = xy (p.diff q) := by
  apply Prod.ext
  · rfl
  · simp only [Prod.snd_sub, xy, Pt.diff]
    ring

private theorem pair_integer (a b : Ed ℤ) (h : Pair a b) :
    let u := xy a.q - xy a.p
    let z := xy b.q - xy b.p
    let w := xy b.p - xy a.p
    let D := det u z
    let T := det w z
    let S := det w u
    D ≠ 0 ∧ (a.j ≠ b.i → b.j ≠ a.i → 0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  simp only [xy_diff, xy_det]
  obtain ⟨_,_,_,d,_,_,cases⟩ := h
  refine ⟨d, ?_⟩
  intro hij hji
  rcases cases with hab|hba|f|g
  · exact (hij hab).elim
  · exact (hji hba).elim
  · right
    unfold Side cross Pt.diff at f
    unfold cross Pt.diff
    convert f using 1
    ring
  · left
    unfold Side cross Pt.diff at g
    unfold cross Pt.diff
    convert g using 1
    ring

private theorem row_ends {n : ℕ} (a : Ed ℤ) (h : Bounds n a) (i : Fin n)
    (hi : a.i = i.val) : a.j = (nextVertex i).val := by
  change a.j = (↑((i.val+1)%n) : ℤ)
  obtain ⟨_,_,c,hj,_⟩ := h
  rcases c with c|⟨c,d⟩
  · rw [Nat.mod_eq_of_lt (by omega : i.val+1<n)]
    omega
  · rw [show i.val+1=n by omega, Nat.mod_self]
    omega

private theorem make_perm {n : ℕ} (f : Fin n → ℤ)
    (bd : ∀ i, 1 ≤ f i ∧ f i ≤ n) (sep : ∀ i j, i ≠ j → f i ≠ f j) :
    ∃ x : Equiv.Perm (Fin n), ∀ i, (↑(x i).val : ℤ)+1 = f i := by
  let g : Fin n → Fin n := fun i => ⟨(f i - 1).toNat, by have := bd i; omega⟩
  have hg (i) : (↑(g i).val : ℤ)+1 = f i := by
    have := bd i
    dsimp [g]
    omega
  have hi : Function.Injective g := by
    intro i j h
    by_contra hn
    apply sep i j hn
    rw [← hg i, ← hg j, h]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),hg⟩

private theorem assemble_ordered {n : ℕ} (hn : 20<n) (g : Fin n → Ed ℤ)
    (bd : ∀ i, Bounds n (g i)) (ord : ∀ i, (g i).i = i.val)
    (pr : ∀ i j, i ≠ j → Pair (g i) (g j))
    (ar : ∑ i, cross (g i).p (g i).q = (n:ℤ)-2) : RookTable.Good n := by
  have finish (i) : (g i).j = (nextVertex i).val := row_ends (g i) (bd i) i (ord i)
  have link (i) : (g i).q = (g (nextVertex i)).p := by
    have hi : i ≠ nextVertex i := by
      intro h
      have hh := congrArg Fin.val h
      change i.val = (i.val+1)%n at hh
      by_cases hlt : i.val+1<n
      · rw [Nat.mod_eq_of_lt hlt] at hh
        omega
      · rw [show i.val+1=n by omega, Nat.mod_self] at hh
        omega
    apply (pr i _ hi).2.2.2.2.1
    rw [finish,ord]
  obtain ⟨x,hx⟩ := make_perm (fun i => (g i).p.t)
    (fun i => ⟨(bd i).2.2.2.2.1,(bd i).2.2.2.2.2.1⟩)
    (fun i j h => (pr i j h).2.1)
  obtain ⟨y,hy⟩ := make_perm (fun i => (g i).p.t+(g i).p.h)
    (fun i => (bd i).2.2.2.2.2.2)
    (fun i j h => (pr i j h).2.2.1)
  have hp (i) : point x y i = xy (g i).p := Prod.ext (hx i) (hy i)
  have hq (i) : point x y (nextVertex i) = xy (g i).q := by rw [hp,link]
  refine ⟨x,y,?_,?_⟩
  · intro i j h
    have hit := pair_integer _ _ (pr i j h)
    rw [finish,finish,ord,ord] at hit
    simp only [hq,hp] at *
    exact ⟨hit.1,fun u v => hit.2 (by exact_mod_cast (Fin.val_inj.not.mpr u))
      (by exact_mod_cast (Fin.val_inj.not.mpr v))⟩
  · unfold twiceArea
    have eq (i) : det (point x y i) (point x y (nextVertex i)) =
        cross (g i).p (g i).q := by rw [hq,hp,xy_det]
    simp only [eq,ar]
    omega

private theorem assemble_unordered {n : ℕ} (hn : 20<n) (g : Fin n → Ed ℤ)
    (bd : ∀ i, Bounds n (g i))
    (pr : ∀ i j, i ≠ j → Pair (g i) (g j))
    (ar : ∑ i, cross (g i).p (g i).q = (n:ℤ)-2) : RookTable.Good n := by
  let f : Fin n → Fin n := fun i => ⟨(g i).i.toNat,by have := (bd i).2.1; omega⟩
  have hf (i) : (↑(f i).val : ℤ) = (g i).i := Int.toNat_of_nonneg (bd i).1
  have inj : Function.Injective f := by
    intro i j h
    by_contra hij
    apply (pr i j hij).1
    rw [← hf i, ← hf j, h]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine assemble_ordered hn (fun i => g (e.symm i)) (fun i => bd _) ?_
    (fun i j h => pr _ _ (e.symm.injective.ne h)) ?_
  · intro i
    rw [← hf]
    change (↑(e (e.symm i)).val : ℤ) = _
    rw [e.apply_symm_apply]
  · exact (e.symm.sum_comp (fun i => cross (g i).p (g i).q)).trans ar

theorem assemble {n : ℕ} (hn : 20<n) (es : List (Ed ℤ))
    (len : es.length=n) (bd : ∀ u ∈ es, Bounds n u) (pr : es.Pairwise Pair)
    (ar : (es.map fun e => cross e.p e.q).sum=(n:ℤ)-2) : RookTable.Good n := by
  subst n
  refine assemble_unordered hn es.get (fun i => bd _ (es.get_mem i)) ?_ ?_
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact List.pairwise_iff_get.mp pr i j h
    · exact pair_flip (List.pairwise_iff_get.mp pr j i h)
  · have eq := List.map_ofFn (f:=es.get) (g:=fun e => cross e.p e.q)
    rw [List.ofFn_get] at eq
    rw [eq,List.sum_ofFn] at ar
    exact ar

end Strip

namespace Strip
theorem realize {fs : List Frame} {G B S : ℕ}
    (c : Whole G fs)
    (len : fs.length=B) (step : (fs.filter Frame.many).length=S)
    (h : (fs.all fun a => single a B S)=true) (ha : areaTest fs B S=true)
    (hb : 20<B) (K : ℕ) (g : G≤K) :
    RookTable.Good (B+S*K) := by
  apply assemble (n:=B+S*K) (by omega) (edges fs K)
  · rw [edge_length,len,step]
  · exact checked_bounds h
  · exact checked_pairs c h g
  · simpa only [area,Nat.cast_add,Nat.cast_mul] using area_sound ha K

theorem doneAt {G N : ℕ} {fs : List Frame} (e : fs.length=N) :
    Whole G (fs.drop N) := by
  simp [Whole,← e]

-- 每个仿射式用 17 位表示，依次存放常数项、参数 k 和 p 的系数。
def decodeAff (w : ℕ) : Aff :=
  ⟨((w%512:ℕ):ℤ)-128, ((w/512%32:ℕ):ℤ)-8, ((w/16384%8:ℕ):ℤ)-2⟩

def decodeFrame (w : ℕ) : Frame :=
  let u (i : ℕ) := decodeAff (w / 2^(1+17*i))
  ⟨decide (w%2=1),⟨u 0,u 1,⟨u 2,u 3⟩,⟨u 4,u 5⟩⟩⟩

def f218x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939ea907f484c2425d212c,
  0x241fd2962907e4e7aa4261212e]

def f218x24 : List Frame := List.map decodeFrame [0x241f939f6907f4a58a42652130,0x241fd2964907e4e7da42692132,0x241f939fc907f4a592426d2134,0x241fd2966907e4e7f242712136,0x241f93a02907f4a59a42752138,0x241fd2968907e4e80a4279213a,0x241f93a08907f4a5a2427d213c,0x241fd296a907e4e8224281213e,0x241f93a0e907f4a5aa42852140,0x241fd296c907e4e83a42892142,0x241faba14907f6a5b4428e2145,0x241fda96e907eae85442922147,0x241f9461a907f4b5ba52952948,0x241fd2d70907e5186a5299294a,0x241f94620907f4b5c2529d294c,0x241fd2d72907e5188252a1294e,0x241f94626907f4b5ca52a52950,0x241fd2d74907e5189a52a92952,0x241f9462c907f4b5d252ad2954,0x241fd2d76907e518b252b12956,0x241f94634907f4b5da52b52958,0x241fd2d78907e518d252b9295a,0x241f9463a907f4b5e252bd295c,
  0x241fd2d7a907e518ea52c1295e]

def f218x48 : List Frame := List.map decodeFrame [0x241f94640907f4b5ea52c52960,0x241fd2d7c907e5190252c92962,0x241f94646907f4b5f252cd2964,0x241fd2d7e907e5191a52d12966,0x241f9464c907f4b5fa52d52968,0x241fd2d80907e5193252d9296a,0x241f94652907f4b60252dd296c,0x241fd2d82907e5194a52e1296e,0x241f94658907f4b60a52e52970,0x241fd2d84907e5196252e92972,0x241f9465e907f4b61252ed2974,0x241fd2d86907e5197a52f12976,0x241f94664907f4b61a52f52978,0x241fd2d88907e5199252f9297a,0x241f9466a907f4b62252fd297c,0x241fd2d8a907e519aa5301297e,0x241f94670907f4b62a53052980,0x241fd2d8c907e519c253092982,0x241f94676907f4b632530d2984,0x241fd2d8e907e519da53112986,0x241fac67e907f6b63c53162989,0x241fdad90907eb19fc531a298b,0x241f95284907f4c642631d318c,
  0x241f55296907e54a126321318e]

def f218x72 : List Frame := List.map decodeFrame [0x241f152a4907d54a5a63253190,0x241ed5292907c54a9263293192,0x241f152a6907b54a4a632d3194,0x241ed52a2907c54a9a63313196,0x2316d39e4907b54a8a63353198,0x241f152a88c5b4e7926339319a,0x241f95286907c54aa2633d319c,0x241fd3194907e54a1a6341319e,0x241f9528e907f4c652634531a0,0x241fd3196907e54a3a634931a2,0x241f952ae907f4c65a634d31a4,0x241fd3198907e54aba635131a6,0x241f952b4907f4c662635531a8,0x241fd319a907e54ad2635931aa,0x2420152b2907f4c66a635d31ac,0x241fd3192908054aca636131ae,0x2420152ac907f4c64a636531b0,0x241fd2960908054ab2636931b2,0x24201529a907f4a582636d31b4,0x241fd295e908054a6a637131b6,0x242015294907f4a57a637531b8,0x241fd295c908054a52637931ba,0x24201528c907f4a572637d31bc,
  0x241fd295a908054a32638131be]

def f218x96 : List Frame := List.map decodeFrame [0x24202c67c907f69568738439c1,0x241fda5589080b19f0738839c3,0x242014674907f49562738d39c4,0x241fd25569080519d2739139c6,0x242014668907f4955a739539c8,0x241fd25549080519a2739939ca,0x242014662907f49552739d39cc,0x241fd255290805198a73a139ce,0x24201465c907f4954a73a539d0,0x241fd255090805197273a939d2,0x242014656907f4954273ad39d4,0x241fd254e90805195a73b139d6,0x242014650907f4953a73b539d8,0x241fd254c90805194273b939da,0x24201464a907f4953273bd39dc,0x241fd254a90805192a73c139de,0x242014644907f4952a73c539e0,0x241fd254890805191273c939e2,0x24201463e907f4952273cd39e4,0x241fd25469080518fa73d139e6,0x242014638907f4951a73d539e8,0x241fd25449080518e273d939ea,0x242014632907f4951273dd39ec,
  0x241fd25429080518ca73e139ee]

def f218x120 : List Frame := List.map decodeFrame [0x24201462a907f4950a73e539f0,0x241fd25409080518aa73e939f2,0x242014624907f4950273ed39f4,0x241fd253e90805189273f139f6,0x24201461e907f494fa73f539f8,0x241fd253c90805187a73f939fa,0x242014618907f494f273fd39fc,0x241fd253a908051862740139fe,0x24202ba12907f684e884044201,0x241fda1389080ae84884084203,0x242013a00907f484e2840d4204,0x241fd213690804e80284114206,0x2420139fa907f484da84154208,0x241fd213490804e7ea8419420a,0x2420139f4907f484d2841d420c,0x241fd213290804e7d28421420e,0x2420139ee907f484ca84254210,0x2420539d090804e7ba84294212,0x2420139f090814e742842d4214,0x2420539d690804e7c284314216,0x242013a0690814e75a84354218,0x2420539d890804e81a8439421a,0x242013a0c90814e762843d421c,
  0x2420539da90804e8328441421e]

def f218x144 : List Frame := List.map decodeFrame [0x24201462e90814e76a84454220,0x2420539dc9080518ba84494222,0x24201466e90814e772844d4224,0x2420539e09080519ba84514226,0x24201467890814e78284554228,0x2420539e29080519e28459422a,0x2420952b090814e78a845d422c,0x2420539de908254ac28461422e,0x2420952aa90814e77a84654230,0x2420539d4908254aaa84694232,0x24209528a90814e752846d4234,0x2420539d2908254a2a84714236,0x24209528290814e74a84754238,0x2421152a0908254a0a8479423a,0x242155298908454a82847d423c,0x263192110908554a628481423e,0x24211529e98c64844284854240,0x242155288908454a7a84894242,0x24211529c908554a22848d4244,0x2420d5290908454a7284914246,0x242095280908354a4284954248,0x2420539ce908254a028499424a,0x2420ac67a90816d738949c4a4d,
  0x24205b5cc9082b19e894a04a4f]

def f218x168 : List Frame := List.map decodeFrame [0x24209467290814d73294a54a50,0x2420535ca9082519ca94a94a52,0x24209466c90814d72a94ad4a54,0x2420535c89082519b294b14a56,0x24209466690814d72294b54a58,0x2420535c690825199a94b94a5a,0x24209466090814d71a94bd4a5c,0x2420535c490825198294c14a5e,0x24209465a90814d71294c54a60,0x2420535c290825196a94c94a62,0x24209465490814d70a94cd4a64,0x2420535c090825195294d14a66,0x24209464e90814d70294d54a68,0x2420535be90825193a94d94a6a,0x24209464890814d6fa94dd4a6c,0x2420535bc90825192294e14a6e,0x24209464290814d6f294e54a70,0x2420535ba90825190a94e94a72,0x24209463c90814d6ea94ed4a74,0x2420535b89082518f294f14a76,0x24209463690814d6e294f54a78,0x2420535b69082518da94f94a7a,0x24209463090814d6da94fd4a7c,
  0x2420535b49082518c295014a7e]

def f218x192 : List Frame := List.map decodeFrame [0x24209462890814d6d295054a80,0x2420535b29082518a295094a82,0x24209462290814d6ca950d4a84,0x2420535b090825188a95114a86,0x24209461c90814d6c295154a88,0x2420535ae90825187295194a8a,0x24209461690814d6ba951d4a8c,0x2420535ac90825185a95214a8e,0x2420aba1090816c6b0a5245291,0x24205b1aa9082ae840a5285293,0x242093a0a90814c6aaa52d5294,0x2420531a890824e82aa5315296,0x242093a0490814c6a2a5355298,0x2420531a690824e812a539529a,0x2420939fe90814c69aa53d529c,0x2420531a490824e7faa541529e,0x2420939f890814c692a54552a0,0x2420531a290824e7e2a54952a2,0x2420939f290814c68aa54d52a4,0x2420531a090824e7caa55152a6,0x2420939e690814c682a55552a8,0x24205319c90824e79aa55952aa,0x2420139e890814c672a55d52ac,
  0x24205319e90804e7a2a56152ae]

def f218x216 : List Frame := List.map decodeFrame [0x2420139ec90814c67aa56552b0,
  0x241fd212e90804e7b2420152b2]

def f218 : List Frame := f218x0 ++ f218x24 ++ f218x48 ++ f218x72 ++ f218x96 ++ f218x120 ++ f218x144 ++ f218x168 ++ f218x192 ++ f218x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check218 : Whole 9 f218 := by
  change Whole 9 (f218.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 7
  · decide +kernel
  apply joinAt 31 4
  · decide +kernel
  apply joinAt 35 5
  · decide +kernel
  apply joinAt 40 7
  · decide +kernel
  apply joinAt 47 8
  · decide +kernel
  apply joinAt 55 8
  · decide +kernel
  apply joinAt 63 6
  · decide +kernel
  apply joinAt 69 7
  · decide +kernel
  apply joinAt 76 9
  · decide +kernel
  apply joinAt 85 10
  · decide +kernel
  apply joinAt 95 8
  · decide +kernel
  apply joinAt 103 12
  · decide +kernel
  apply joinAt 115 13
  · decide +kernel
  apply joinAt 128 12
  · decide +kernel
  apply joinAt 140 19
  · decide +kernel
  apply joinAt 159 25
  · decide +kernel
  apply joinAt 184 34
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family218 (k : ℕ) (hg : 9≤k) : RookTable.Good (218+12*k) := by
  refine realize check218 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel

def f236x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f93a02907f484c2425d212c,
  0x241fd296e907e4e80a4261212e]

def f236x24 : List Frame := List.map decodeFrame [0x241f93a08907f4a5ba42652130,0x241fd2970907e4e82242692132,0x241f93a0e907f4a5c2426d2134,0x241fd2972907e4e83a42712136,0x241f93a14907f4a5ca42752138,0x241fd2974907e4e8524279213a,0x241f93a1a907f4a5d2427d213c,0x241fd2976907e4e86a4281213e,0x241f93a22907f4a5da42852140,0x241fd2978907e4e88a42892142,0x241f93a28907f4a5e2428d2144,0x241fd297a907e4e8a242912146,0x241faba30907f6a5ec42962149,0x241fda97c907eae8c4429a214b,0x241f94636907f4b5f2529d294c,0x241fd2d7e907e518da52a1294e,0x241f9463c907f4b5fa52a52950,0x241fd2d80907e518f252a92952,0x241f94642907f4b60252ad2954,0x241fd2d82907e5190a52b12956,0x241f94648907f4b60a52b52958,0x241fd2d84907e5192252b9295a,0x241f9464e907f4b61252bd295c,
  0x241fd2d86907e5193a52c1295e]

def f236x48 : List Frame := List.map decodeFrame [0x241f94654907f4b61a52c52960,0x241fd2d88907e5195252c92962,0x241f94660907f4b62252cd2964,0x241fd2d8a907e5198252d12966,0x241f9466c907f4b62a52d52968,0x241fd2d8c907e519b252d9296a,0x241f94672907f4b63252dd296c,0x241fd2d8e907e519ca52e1296e,0x241f94678907f4b63a52e52970,0x241fd2d90907e519e252e92972,0x241f9467e907f4b64252ed2974,0x241fd2d92907e519fa52f12976,0x241f94684907f4b64a52f52978,0x241fd2d94907e51a1252f9297a,0x241f9468a907f4b65252fd297c,0x241fd2d96907e51a2a5301297e,0x241f94690907f4b65a53052980,0x241fd2d98907e51a4253092982,0x241f94696907f4b662530d2984,0x241fd2d9a907e51a5a53112986,0x241f9469c907f4b66a53152988,0x241fd2d9c907e51a725319298a,0x241fac6a2907f6b674531e298d,
  0x241fdad9e907eb1a8c5322298f]

def f236x72 : List Frame := List.map decodeFrame [0x241f952a8907f4c67a63253190,0x241f552ba907e54aa263293192,0x241f152c8907d54aea632d3194,0x241ed52b6907c54b2263313196,0x241f152ca907b54ada63353198,0x241ed52c6907c54b2a6339319a,0x2316139f6907b54b1a633d319c,0x241f152cc8c584e7da6341319e,0x241f952aa907c54b32634531a0,0x241fd31a2907e54aaa634931a2,0x241f952b2907f4c68a634d31a4,0x241fd31a4907e54aca635131a6,0x241f952d8907f4c692635531a8,0x241fd31a6907e54b62635931aa,0x2420152d6907f4c69a635d31ac,0x241fd31a0908054b5a636131ae,0x2420152d2907f4c682636531b0,0x241fd296c908054b4a636931b2,0x2420152ce907f4a5b2636d31b4,0x241fd296a908054b3a637131b6,0x2420152be907f4a5aa637531b8,0x241fd2968908054afa637931ba,0x2420152b8907f4a5a2637d31bc,
  0x241fd2966908054ae2638131be]

def f236x96 : List Frame := List.map decodeFrame [0x2420152b0907f4a59a638531c0,0x241fd2964908054ac2638931c2,0x24202c6a0907f69590738c39c5,0x241fda5629080b1a80739039c7,0x24201468e907f4958a739539c8,0x241fd2560908051a3a739939ca,0x242014688907f49582739d39cc,0x241fd255e908051a2273a139ce,0x242014682907f4957a73a539d0,0x241fd255c908051a0a73a939d2,0x24201467c907f4957273ad39d4,0x241fd255a9080519f273b139d6,0x242014676907f4956a73b539d8,0x241fd25589080519da73b939da,0x242014670907f4956273bd39dc,0x241fd25569080519c273c139de,0x24201466a907f4955a73c539e0,0x241fd25549080519aa73c939e2,0x242014664907f4955273cd39e4,0x241fd255290805199273d139e6,0x24201465e907f4954a73d539e8,0x241fd255090805197a73d939ea,0x242014658907f4954273dd39ec,
  0x241fd254e90805196273e139ee]

def f236x120 : List Frame := List.map decodeFrame [0x242014652907f4953a73e539f0,0x241fd254c90805194a73e939f2,0x24201464c907f4953273ed39f4,0x241fd254a90805193273f139f6,0x242014646907f4952a73f539f8,0x241fd254890805191a73f939fa,0x242014640907f4952273fd39fc,0x241fd2546908051902740139fe,0x24201463a907f4951a74053a00,0x241fd25449080518ea74093a02,0x242014634907f49512740d3a04,0x241fd25429080518d274113a06,0x24202ba2e907f6850884144209,0x241fda1409080ae8b88418420b,0x242013a26907f48502841d420c,0x241fd213e90804e89a8421420e,0x242013a20907f484fa84254210,0x241fd213c90804e88284294212,0x242013a18907f484f2842d4214,0x241fd213a90804e86284314216,0x242013a12907f484ea84354218,0x241fd213890804e84a8439421a,0x242013a0c907f484e2843d421c,
  0x241fd213690804e8328441421e]

def f236x144 : List Frame := List.map decodeFrame [0x242013a06907f484da84454220,0x241fd213490804e81a84494222,0x242013a00907f484d2844d4224,0x241fd213290804e80284514226,0x2420139fa907f484ca84554228,0x2420531b490804e7ea8459422a,0x2420139fc90814c6d2845d422c,0x2420531b890804e7f28461422e,0x242013a1c90814c6e284654230,0x2420535ca90804e87284694232,0x242013a2a90814d72a846d4234,0x2420535cc90804e8aa84714236,0x24201465690814d73284754238,0x2420535ce90805195a8479423a,0x24201465a90814d73a847d423c,0x2420539e690805196a8481423e,0x24201466290814e79a84854240,0x2420539ec90805198a84894242,0x24201466690814e7b2848d4244,0x2420539ee90805199a84914246,0x24201469490814e7ba84954248,0x2420539f0908051a528499424a,0x24201469a90814e7c2849d424c,
  0x2420539f2908051a6a84a1424e]

def f236x168 : List Frame := List.map decodeFrame [0x2420152d090814e7ca84a54250,0x2420539f4908054b4284a94252,0x2420952d490814e7d284ad4254,0x2420539ea908254b5284b14256,0x2420952ae90814e7aa84b54258,0x2420539e8908254aba84b9425a,0x2420952a690814e7a284bd425c,0x2421152c4908254a9a84c1425e,0x2421552bc908454b1284c54260,0x263312110908554af284c94262,0x2421152c298cc4844284cd4264,0x2421552ac908454b0a84d14266,0x2421152c0908554ab284d54268,0x2420d52b4908454b0284d9426a,0x2420952a4908354ad284dd426c,0x2420539e4908254a9284e1426e,0x2420ac69e90816d79094e44a71,0x24205b5e29082b1a7894e84a73,0x24209469890814d78a94ed4a74,0x2420535e0908251a6294f14a76,0x24209469290814d78294f54a78,0x2420535de908251a4a94f94a7a,0x24209468c90814d77a94fd4a7c,
  0x2420535dc908251a3295014a7e]

def f236x192 : List Frame := List.map decodeFrame [0x24209468690814d77295054a80,0x2420535da908251a1a95094a82,0x24209468090814d76a950d4a84,0x2420535d8908251a0295114a86,0x24209467a90814d76295154a88,0x2420535d69082519ea95194a8a,0x24209467490814d75a951d4a8c,0x2420535d49082519d295214a8e,0x24209466e90814d75295254a90,0x2420535d29082519ba95294a92,0x24209466890814d74a952d4a94,0x2420535d09082519a295314a96,0x24209465c90814d74295354a98,0x2420535c890825197295394a9a,0x24209465090814d722953d4a9c,0x2420535c690825194295414a9e,0x24209464a90814d71a95454aa0,0x2420535c490825192a95494aa2,0x24209464490814d712954d4aa4,0x2420535c290825191295514aa6,0x24209463e90814d70a95554aa8,0x2420535c09082518fa95594aaa,0x24209463890814d702955d4aac,
  0x2420535be9082518e295614aae]

def f236x216 : List Frame := List.map decodeFrame [0x24209463290814d6fa95654ab0,0x2420535bc9082518ca95694ab2,0x2420aba2c90816c6f0a56c52b5,0x24205b1ba9082ae8b0a57052b7,0x242093a2490814c6eaa57552b8,0x2420531b690824e892a57952ba,0x242093a1e90814c6daa57d52bc,0x2420531b290824e87aa58152be,0x242093a1690814c6caa58552c0,0x2420531b090824e85aa58952c2,0x242093a1090814c6c2a58d52c4,0x2420531ae90824e842a59152c6,0x242093a0a90814c6baa59552c8,0x2420531ac90824e82aa59952ca,0x242093a0490814c6b2a59d52cc,0x2420531aa90824e812a5a152ce,0x2420939fe90814c6aaa5a552d0,0x2420531a890824e7faa5a952d2,0x2420139f890814c6a2a5ad52d4,
  0x241fd212e90804e7e2420152d6]

def f236 : List Frame := f236x0 ++ f236x24 ++ f236x48 ++ f236x72 ++ f236x96 ++ f236x120 ++ f236x144 ++ f236x168 ++ f236x192 ++ f236x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check236 : Whole 18 f236 := by
  change Whole 18 (f236.drop 0)
  apply joinAt 0 5
  · decide +kernel
  apply joinAt 5 5
  · decide +kernel
  apply joinAt 10 6
  · decide +kernel
  apply joinAt 16 6
  · decide +kernel
  apply joinAt 22 6
  · decide +kernel
  apply joinAt 28 6
  · decide +kernel
  apply joinAt 34 3
  · decide +kernel
  apply joinAt 37 5
  · decide +kernel
  apply joinAt 42 7
  · decide +kernel
  apply joinAt 49 7
  · decide +kernel
  apply joinAt 56 7
  · decide +kernel
  apply joinAt 63 7
  · decide +kernel
  apply joinAt 70 5
  · decide +kernel
  apply joinAt 75 8
  · decide +kernel
  apply joinAt 83 9
  · decide +kernel
  apply joinAt 92 7
  · decide +kernel
  apply joinAt 99 8
  · decide +kernel
  apply joinAt 107 10
  · decide +kernel
  apply joinAt 117 11
  · decide +kernel
  apply joinAt 128 9
  · decide +kernel
  apply joinAt 137 14
  · decide +kernel
  apply joinAt 151 17
  · decide +kernel
  apply joinAt 168 20
  · decide +kernel
  apply joinAt 188 48
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family236 (k : ℕ) (hg : 18≤k) : RookTable.Good (236+12*k) := by
  refine realize check236 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel


theorem evenSeries (n : ℕ) (h : (n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) : RookTable.Good n := by
  rcases h with h|h
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 9≤k ∧ n=218+12*k := ⟨(n-218)/12,by omega⟩
    rw [e]
    exact family218 k g
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 18≤k ∧ n=236+12*k := ⟨(n-236)/12,by omega⟩
    rw [e]
    exact family236 k g


def f225x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939f6907f484c2425d212c,
  0x241fd2968907e4e7da4261212e]

def f225x24 : List Frame := List.map decodeFrame [0x241f939fc907f4a5a242652130,0x241fd296a907e4e7f242692132,0x241f93a02907f4a5aa426d2134,0x241fd296c907e4e80a42712136,0x241f93a08907f4a5b242752138,0x241fd296e907e4e8224279213a,0x241f93a0e907f4a5ba427d213c,0x241fd2970907e4e83a4281213e,0x241f93a16907f4a5c242852140,0x241fd2972907e4e85a42892142,0x241f93a1c907f4a5ca428d2144,0x241fd2974907e4e87242912146,0x241faba24907f6a5d442962149,0x241fda976907eae894429a214b,0x241f9462a907f4b5da529d294c,0x241fd2d78907e518aa52a1294e,0x241f94630907f4b5e252a52950,0x241fd2d7a907e518c252a92952,0x241f94636907f4b5ea52ad2954,0x241fd2d7c907e518da52b12956,0x241f9463c907f4b5f252b52958,0x241fd2d7e907e518f252b9295a,0x241f94642907f4b5fa52bd295c,
  0x241fd2d80907e5190a52c1295e]

def f225x48 : List Frame := List.map decodeFrame [0x241f9464e907f4b60252c52960,0x241fd2d82907e5193a52c92962,0x241f94654907f4b60a52cd2964,0x241fd2d84907e5195252d12966,0x241f94660907f4b61252d52968,0x241fd2d86907e5198252d9296a,0x241f94666907f4b61a52dd296c,0x241fd2d88907e5199a52e1296e,0x241f9466c907f4b62252e52970,0x241fd2d8a907e519b252e92972,0x241f94672907f4b62a52ed2974,0x241fd2d8c907e519ca52f12976,0x241f94678907f4b63252f52978,0x241fd2d8e907e519e252f9297a,0x241f9467e907f4b63a52fd297c,0x241fd2d90907e519fa5301297e,0x241f94684907f4b64253052980,0x241fd2d92907e51a1253092982,0x241fac68a907f6b64c530e2985,0x241fdad94907eb1a2c53122987,0x241f95290907f4c65263153188,0x241f552a2907e54a426319318a,0x241f152b0907d54a8a631d318c,
  0x241ed529e907c54ac26321318e]

def f225x72 : List Frame := List.map decodeFrame [0x241f152b2907b54a7a63253190,0x241ed52ae907c54aca63293192,0x2316939ea907b54aba632d3194,0x241f152b48c5a4e7aa63313196,0x241f95292907c54ad263353198,0x241fd3198907e54a4a6339319a,0x241f9529a907f4c662633d319c,0x241fd319a907e54a6a6341319e,0x241f952c0907f4c66a634531a0,0x241fd319e907e54b02634931a2,0x2420152c2907f4c67a634d31a4,0x241fd319c908054b0a635131a6,0x2420152ba907f4c672635531a8,0x2420152b8908054aea635931aa,0x241fd3196908054ae2635d31ac,0x2420152b6907f4c65a636131ae,0x241fd2966908054ada636531b0,0x2420152a6907f4a59a636931b2,0x241fd2964908054a9a636d31b4,0x2420152a0907f4a592637131b6,0x241fd2962908054a82637531b8,0x242015298907f4a58a637931ba,0x241fd2960908054a62637d31bc,
  0x24202c688907f69580738039bf]

def f225x96 : List Frame := List.map decodeFrame [0x241fda55e9080b1a20738439c1,0x242014676907f4957a738939c2,0x241fd255c9080519da738d39c4,0x242014670907f49572739139c6,0x241fd255a9080519c2739539c8,0x24201466a907f4956a739939ca,0x241fd25589080519aa739d39cc,0x242014664907f4956273a139ce,0x241fd255690805199273a539d0,0x24201465e907f4955a73a939d2,0x241fd255490805197a73ad39d4,0x242014658907f4955273b139d6,0x241fd255290805196273b539d8,0x242014652907f4954a73b939da,0x241fd255090805194a73bd39dc,0x24201464c907f4954273c139de,0x241fd254e90805193273c539e0,0x242014646907f4953a73c939e2,0x241fd254c90805191a73cd39e4,0x242014640907f4953273d139e6,0x241fd254a90805190273d539e8,0x24201463a907f4952a73d939ea,0x241fd25489080518ea73dd39ec,
  0x242014634907f4952273e139ee]

def f225x120 : List Frame := List.map decodeFrame [0x241fd25469080518d273e539f0,0x24201462e907f4951a73e939f2,0x241fd25449080518ba73ed39f4,0x242014628907f4951273f139f6,0x241fd25429080518a273f539f8,0x24202ba22907f6850883f841fb,0x241fda1409080ae88883fc41fd,0x242013a1a907f48502840141fe,0x241fd213e90804e86a84054200,0x242013a14907f484fa84094202,0x241fd213c90804e852840d4204,0x242013a0c907f484f284114206,0x241fd213a90804e83284154208,0x242013a06907f484ea8419420a,0x241fd213890804e81a841d420c,0x242013a00907f484e28421420e,0x241fd213690804e80284254210,0x2420139fa907f484da84294212,0x241fd213490804e7ea842d4214,0x2420139f4907f484d284314216,0x241fd213290804e7d284354218,0x2420139ee907f484ca8439421a,0x2420531ac90804e7ba843d421c,
  0x2420139f090814c6b28441421e]

def f225x144 : List Frame := List.map decodeFrame [0x2420531b090804e7c284454220,0x242013a1090814c6c284494222,0x2420535c290804e842844d4224,0x242013a1e90814d70a84514226,0x2420535c490804e87a84554228,0x24201464490814d7128459422a,0x2420535c6908051912845d422c,0x24201464890814d71a8461422e,0x2420539da90805192284654230,0x24201465690814e76a84694232,0x2420539e090805195a846d4234,0x24201465a90814e78284714236,0x2420539e290805196a84754238,0x24201467c90814e78a8479423a,0x2420539e49080519f2847d423c,0x24201468290814e7928481423e,0x2420539e6908051a0a84854240,0x2420152be90814e79a84894242,0x2420539e8908054afa848d4244,0x2420952bc90814e7a284914246,0x2420539de908254af284954248,0x24209529690814e77a8499424a,0x2420539dc908254a5a849d424c,
  0x24209528e90814e77284a1424e]

def f225x168 : List Frame := List.map decodeFrame [0x2421152ac908254a3a84a54250,0x2421552a4908454ab284a94252,0x263212110908554a9284ad4254,0x2421152aa98c84844284b14256,0x242155294908454aaa84b54258,0x2421152a8908554a5284b9425a,0x2420d529c908454aa284bd425c,0x24209528c908354a7284c1425e,0x2420539d8908254a3284c54260,0x2420ac68690816d76094c84a63,0x24205b5d69082b1a1894cc4a65,0x24209468090814d75a94d14a66,0x2420535d4908251a0294d54a68,0x24209467a90814d75294d94a6a,0x2420535d29082519ea94dd4a6c,0x24209467490814d74a94e14a6e,0x2420535d09082519d294e54a70,0x24209466e90814d74294e94a72,0x2420535ce9082519ba94ed4a74,0x24209466890814d73a94f14a76,0x2420535cc9082519a294f54a78,0x24209466290814d73294f94a7a,0x2420535ca90825198a94fd4a7c,
  0x24209465c90814d72a95014a7e]

def f225x192 : List Frame := List.map decodeFrame [0x2420535c890825197295054a80,0x24209465090814d72295094a82,0x2420535c0908251942950d4a84,0x24209464a90814d70295114a86,0x2420535be90825192a95154a88,0x24209463e90814d6fa95194a8a,0x2420535bc9082518fa951d4a8c,0x24209463890814d6f295214a8e,0x2420535ba9082518e295254a90,0x24209463290814d6ea95294a92,0x2420535b89082518ca952d4a94,0x24209462c90814d6e295314a96,0x2420535b69082518b295354a98,0x24209462690814d6da95394a9a,0x2420535b490825189a953d4a9c,0x2420aba2090816c6d0a540529f,0x24205b1b29082ae880a54452a1,0x242093a1890814c6caa54952a2,0x2420531ae90824e862a54d52a4,0x242093a1290814c6baa55152a6,0x2420531aa90824e84aa55552a8,0x242093a0a90814c6aaa55952aa,0x2420531a890824e82aa55d52ac,
  0x242093a0490814c6a2a56152ae]

def f225x216 : List Frame := List.map decodeFrame [0x2420531a690824e812a56552b0,0x2420939fe90814c69aa56952b2,0x2420531a490824e7faa56d52b4,0x2420939f890814c692a57152b6,0x2420531a290824e7e2a57552b8,0x2420939f290814c68aa57952ba,0x2420531a090824e7caa57d52bc,0x2420139ec90814c682a58152be,
  0x241fd212e90804e7b2420152c0]

def f225 : List Frame := f225x0 ++ f225x24 ++ f225x48 ++ f225x72 ++ f225x96 ++ f225x120 ++ f225x144 ++ f225x168 ++ f225x192 ++ f225x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check225 : Whole 17 f225 := by
  change Whole 17 (f225.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 6
  · decide +kernel
  apply joinAt 30 6
  · decide +kernel
  apply joinAt 36 3
  · decide +kernel
  apply joinAt 39 7
  · decide +kernel
  apply joinAt 46 7
  · decide +kernel
  apply joinAt 53 8
  · decide +kernel
  apply joinAt 61 6
  · decide +kernel
  apply joinAt 67 7
  · decide +kernel
  apply joinAt 74 9
  · decide +kernel
  apply joinAt 83 9
  · decide +kernel
  apply joinAt 92 7
  · decide +kernel
  apply joinAt 99 11
  · decide +kernel
  apply joinAt 110 12
  · decide +kernel
  apply joinAt 122 10
  · decide +kernel
  apply joinAt 132 15
  · decide +kernel
  apply joinAt 147 19
  · decide +kernel
  apply joinAt 166 25
  · decide +kernel
  apply joinAt 191 34
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family225 (k : ℕ) (hg : 17≤k) : RookTable.Good (225+12*k) := by
  refine realize check225 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel

def f231x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939fa907f484c2425d212c,
  0x241fd296c907e4e7ea4261212e]

def f231x24 : List Frame := List.map decodeFrame [0x241f93a04907f4a5b242652130,0x241fd296e907e4e81242692132,0x241f93a0a907f4a5ba426d2134,0x241fd2970907e4e82a42712136,0x241f93a12907f4a5c242752138,0x241fd2972907e4e84a4279213a,0x241f93a18907f4a5ca427d213c,0x241fd2974907e4e8624281213e,0x241faba1e907f6a5d442862141,0x241fda976907eae87c428a2143,0x241f94624907f4b5da528d2944,0x241fd2d78907e5189252912946,0x241f9462a907f4b5e252952948,0x241fd2d7a907e518aa5299294a,0x241f94630907f4b5ea529d294c,0x241fd2d7c907e518c252a1294e,0x241f94636907f4b5f252a52950,0x241fd2d7e907e518da52a92952,0x241f9463c907f4b5fa52ad2954,0x241fd2d80907e518f252b12956,0x241f94642907f4b60252b52958,0x241fd2d82907e5190a52b9295a,0x241f94648907f4b60a52bd295c,
  0x241fd2d84907e5192252c1295e]

def f231x48 : List Frame := List.map decodeFrame [0x241f94654907f4b61252c52960,0x241fd2d86907e5195252c92962,0x241f9465a907f4b61a52cd2964,0x241fd2d88907e5196a52d12966,0x241f94660907f4b62252d52968,0x241fd2d8a907e5198252d9296a,0x241f9466c907f4b62a52dd296c,0x241fd2d8c907e519b252e1296e,0x241f94672907f4b63252e52970,0x241fd2d8e907e519ca52e92972,0x241f94678907f4b63a52ed2974,0x241fd2d90907e519e252f12976,0x241f9467e907f4b64252f52978,0x241fd2d92907e519fa52f9297a,0x241f94684907f4b64a52fd297c,0x241fd2d94907e51a125301297e,0x241f9468a907f4b65253052980,0x241fd2d96907e51a2a53092982,0x241f94690907f4b65a530d2984,0x241fd2d98907e51a4253112986,0x241fac696907f6b66453162989,0x241fdad9a907eb1a5c531a298b,0x241f9529c907f4c66a631d318c,
  0x241f552ae907e54a726321318e]

def f231x72 : List Frame := List.map decodeFrame [0x241f152bc907d54aba63253190,0x241ed52aa907c54af263293192,0x241f152be907b54aaa632d3194,0x241ed52ba907c54afa63313196,0x2316539f0907b54aea63353198,0x241f152c08c594e7c26339319a,0x241f9529e907c54b02633d319c,0x241fd319e907e54a7a6341319e,0x241f952a6907f4c67a634531a0,0x241fd31a0907e54a9a634931a2,0x241f952c6907f4c682634d31a4,0x241fd31a2907e54b1a635131a6,0x2420152ce907f4c68a635531a8,0x2420152cc908054b3a635931aa,0x241fd319c908054b32635d31ac,0x2420152ca907f4c672636131ae,0x241fd296a908054b2a636531b0,0x2420152c4907f4a5aa636931b2,0x241fd2968908054b12636d31b4,0x2420152b2907f4a5a2637131b6,0x241fd2966908054aca637531b8,0x2420152ac907f4a59a637931ba,0x241fd2964908054ab2637d31bc,
  0x2420152a4907f4a592638131be]

def f231x96 : List Frame := List.map decodeFrame [0x241fd2962908054a92638531c0,0x24202c694907f69588738839c3,0x241fda5609080b1a50738c39c5,0x242014688907f49582739139c6,0x241fd255e908051a22739539c8,0x242014682907f4957a739939ca,0x241fd255c908051a0a739d39cc,0x24201467c907f4957273a139ce,0x241fd255a9080519f273a539d0,0x242014676907f4956a73a939d2,0x241fd25589080519da73ad39d4,0x242014670907f4956273b139d6,0x241fd25569080519c273b539d8,0x24201466a907f4955a73b939da,0x241fd25549080519aa73bd39dc,0x242014664907f4955273c139de,0x241fd255290805199273c539e0,0x24201465e907f4954a73c939e2,0x241fd255090805197a73cd39e4,0x242014658907f4954273d139e6,0x241fd254e90805196273d539e8,0x242014652907f4953a73d939ea,0x241fd254c90805194a73dd39ec,
  0x24201464c907f4953273e139ee]

def f231x120 : List Frame := List.map decodeFrame [0x241fd254a90805193273e539f0,0x242014646907f4952a73e939f2,0x241fd254890805191a73ed39f4,0x242014640907f4952273f139f6,0x241fd254690805190273f539f8,0x24201463a907f4951a73f939fa,0x241fd25449080518ea73fd39fc,0x242014634907f49512740139fe,0x241fd25429080518d274053a00,0x24201462e907f4950a74093a02,0x241fd25409080518ba740d3a04,0x242014628907f4950274113a06,0x241fd253e9080518a274153a08,0x242014622907f494fa74193a0a,0x241fd253c90805188a741d3a0c,0x24202ba1c907f684f08420420f,0x241fda13a9080ae87084244211,0x242013a10907f484ea84294212,0x241fd213890804e842842d4214,0x242013a08907f484e284314216,0x241fd213690804e82284354218,0x242013a02907f484da8439421a,0x241fd213490804e80a843d421c,
  0x2420139fc907f484d28441421e]

def f231x144 : List Frame := List.map decodeFrame [0x241fd213290804e7f284454220,0x2420139f4907f484ca84494222,0x2420535c090804e7d2844d4224,0x2420139f890814d70284514226,0x2420535c290804e7e284554228,0x2420139fe90814d70a8459422a,0x2420535c490804e7fa845d422c,0x242013a0c90814d7128461422e,0x2420535ca90804e83284654230,0x242013a1690814d72a84694232,0x2420535cc90804e85a846d4234,0x24201464a90814d73284714236,0x2420535ce90805192a84754238,0x24201464e90814d73a8479423a,0x2420539e290805193a847d423c,0x24201466290814e78a8481423e,0x2420539e890805198a84854240,0x24201466690814e7a284894242,0x2420539ea90805199a848d4244,0x24201468e90814e7aa84914246,0x2420539ec908051a3a84954248,0x2420152c890814e7b28499424a,0x2420539ee908054b22849d424c,
  0x2420952c290814e7ba84a1424e]

def f231x168 : List Frame := List.map decodeFrame [0x2420539e6908254b0a84a54250,0x2420952a290814e79a84a94252,0x2420539e4908254a8a84ad4254,0x24209529a90814e79284b14256,0x2421152b8908254a6a84b54258,0x2421552b0908454ae284b9425a,0x263292110908554ac284bd425c,0x2421152b698ca4844284c1425e,0x2421552a0908454ada84c54260,0x2421152b4908554a8284c94262,0x2420d52a8908454ad284cd4264,0x242095298908354aa284d14266,0x2420539e0908254a6284d54268,0x2420ac69290816d78094d84a6b,0x24205b5de9082b1a4894dc4a6d,0x24209468c90814d77a94e14a6e,0x2420535dc908251a3294e54a70,0x24209468690814d77294e94a72,0x2420535da908251a1a94ed4a74,0x24209468090814d76a94f14a76,0x2420535d8908251a0294f54a78,0x24209467a90814d76294f94a7a,0x2420535d69082519ea94fd4a7c,
  0x24209467490814d75a95014a7e]

def f231x192 : List Frame := List.map decodeFrame [0x2420535d49082519d295054a80,0x24209466e90814d75295094a82,0x2420535d29082519ba950d4a84,0x24209466890814d74a95114a86,0x2420535d09082519a295154a88,0x24209465c90814d74295194a8a,0x2420535c8908251972951d4a8c,0x24209465690814d72295214a8e,0x2420535c690825195a95254a90,0x24209465090814d71a95294a92,0x2420535be908251942952d4a94,0x24209464490814d6fa95314a96,0x2420535bc90825191295354a98,0x24209463e90814d6f295394a9a,0x2420535ba9082518fa953d4a9c,0x24209463890814d6ea95414a9e,0x2420535b89082518e295454aa0,0x24209463290814d6e295494aa2,0x2420535b69082518ca954d4aa4,0x24209462c90814d6da95514aa6,0x2420535b49082518b295554aa8,0x24209462690814d6d295594aaa,0x2420535b290825189a955d4aac,
  0x24209462090814d6ca95614aae]

def f231x216 : List Frame := List.map decodeFrame [0x2420535b090825188295654ab0,0x2420aba1a90816c6c0a56852b3,0x24205b1ae9082ae868a56c52b5,0x242093a1490814c6baa57152b6,0x2420531ac90824e852a57552b8,0x242093a0e90814c6b2a57952ba,0x2420531aa90824e83aa57d52bc,0x242093a0690814c6aaa58152be,0x2420531a890824e81aa58552c0,0x242093a0090814c6a2a58952c2,0x2420531a690824e802a58d52c4,0x2420939f690814c69aa59152c6,0x2420531a490824e7daa59552c8,0x2420139f290814c692a59952ca,
  0x241fd212e90804e7ca420152cc]

def f231 : List Frame := f231x0 ++ f231x24 ++ f231x48 ++ f231x72 ++ f231x96 ++ f231x120 ++ f231x144 ++ f231x168 ++ f231x192 ++ f231x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check231 : Whole 21 f231 := by
  change Whole 21 (f231.drop 0)
  apply joinAt 0 5
  · decide +kernel
  apply joinAt 5 6
  · decide +kernel
  apply joinAt 11 6
  · decide +kernel
  apply joinAt 17 6
  · decide +kernel
  apply joinAt 23 6
  · decide +kernel
  apply joinAt 29 4
  · decide +kernel
  apply joinAt 33 5
  · decide +kernel
  apply joinAt 38 7
  · decide +kernel
  apply joinAt 45 7
  · decide +kernel
  apply joinAt 52 7
  · decide +kernel
  apply joinAt 59 8
  · decide +kernel
  apply joinAt 67 5
  · decide +kernel
  apply joinAt 72 8
  · decide +kernel
  apply joinAt 80 9
  · decide +kernel
  apply joinAt 89 8
  · decide +kernel
  apply joinAt 97 7
  · decide +kernel
  apply joinAt 104 11
  · decide +kernel
  apply joinAt 115 12
  · decide +kernel
  apply joinAt 127 10
  · decide +kernel
  apply joinAt 137 15
  · decide +kernel
  apply joinAt 152 19
  · decide +kernel
  apply joinAt 171 24
  · decide +kernel
  apply joinAt 195 36
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family231 (k : ℕ) (hg : 21≤k) : RookTable.Good (231+12*k) := by
  refine realize check231 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel


theorem oddSeries (n : ℕ) (h : (n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) : RookTable.Good n := by
  rcases h with h|h
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 17≤k ∧ n=225+12*k := ⟨(n-225)/12,by omega⟩
    rw [e]
    exact family225 k g
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 21≤k ∧ n=231+12*k := ⟨(n-231)/12,by omega⟩
    rw [e]
    exact family231 k g


def f205x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939de907f484c2425d212c,
  0x241fd295c907e4e77a4261212e]

def f205x24 : List Frame := List.map decodeFrame [0x241f939e8907f4a57242652130,0x241fd295e907e4e7a242692132,0x241f939ee907f4a57a426d2134,0x241fd2960907e4e7ba42712136,0x241f939f4907f4a58242752138,0x241fd2962907e4e7d24279213a,0x241f939fa907f4a58a427d213c,0x241fd2964907e4e7ea4281213e,0x241f93a00907f4a59242852140,0x241fd2966907e4e80242892142,0x241f93a06907f4a59a428d2144,0x241fd2968907e4e81a42912146,0x241f93a0c907f4a5a242952148,0x241fd296a907e4e8324299214a,0x241faba16907f6a5ac429e214d,0x241fda96c907eae85c42a2214f,0x241f9461e907f4b5b252a52950,0x241fd2d6e907e5187a52a92952,0x241f94624907f4b5ba52ad2954,0x241fd2d70907e5189252b12956,0x241f9462a907f4b5c252b52958,0x241fd2d72907e518aa52b9295a,0x241f94630907f4b5ca52bd295c,
  0x241fd2d74907e518c252c1295e]

def f205x48 : List Frame := List.map decodeFrame [0x241f94636907f4b5d252c52960,0x241fd2d76907e518da52c92962,0x241f9463c907f4b5da52cd2964,0x241fd2d78907e518f252d12966,0x241f94642907f4b5e252d52968,0x241fd2d7a907e5190a52d9296a,0x241f94648907f4b5ea52dd296c,0x241fd2d7c907e5192252e1296e,0x241f9464e907f4b5f252e52970,0x241fd2d7e907e5193a52e92972,0x241f94654907f4b5fa52ed2974,0x241fd2d80907e5195252f12976,0x241f9465a907f4b60252f52978,0x241fd2d82907e5196a52f9297a,0x241f94660907f4b60a52fd297c,0x241fd2d84907e519825301297e,0x241fac666907f6b61453062981,0x241fdad86907eb199c530a2983,0x241f9526c907f4c61a630d3184,0x241f5527e907e549b263113186,0x241f1528c907d549fa63153188,0x241ed527a907c54a326319318a,0x241f1528e907b549ea631d318c,
  0x241ed528a907c54a3a6321318e]

def f205x72 : List Frame := List.map decodeFrame [0x2317539d8907b54a2a63253190,0x241f152908c5d4e76263293192,0x241f9526e907c54a42632d3194,0x241fd318a907e549ba63313196,0x241f95276907f4c62a63353198,0x241fd318c907e549da6339319a,0x241fd318e907f4c632633d319c,0x241f9529a907f4c63a6341319e,0x241fd3192907e54a6a634531a0,0x242015298907f4c64a634931a2,0x241fd3190908054a62634d31a4,0x242015294907f4c642635131a6,0x241fd3188908054a52635531a8,0x242015292907f4c622635931aa,0x241fd295a908054a4a635d31ac,0x242015282907f4a56a636131ae,0x241fd2958908054a0a636531b0,0x24201527c907f4a562636931b2,0x241fd29569080549f2636d31b4,0x242015274907f4a55a637131b6,0x241fd29549080549d2637531b8,0x24202c664907f69550737839bb,0x241fda5529080b1990737c39bd,
  0x242014652907f4954a738139be]

def f205x96 : List Frame := List.map decodeFrame [0x241fd255090805194a738539c0,0x24201464c907f49542738939c2,0x241fd254e908051932738d39c4,0x242014646907f4953a739139c6,0x241fd254c90805191a739539c8,0x242014640907f49532739939ca,0x241fd254a908051902739d39cc,0x24201463a907f4952a73a139ce,0x241fd25489080518ea73a539d0,0x242014634907f4952273a939d2,0x241fd25469080518d273ad39d4,0x24201462e907f4951a73b139d6,0x241fd25449080518ba73b539d8,0x242014628907f4951273b939da,0x241fd25429080518a273bd39dc,0x242014622907f4950a73c139de,0x241fd254090805188a73c539e0,0x24201461c907f4950273c939e2,0x241fd253e90805187273cd39e4,0x24202ba14907f684f883d041e7,0x241fda13c9080ae85083d441e9,0x242013a0e907f484f283d941ea,0x241fd213a90804e83a83dd41ec,
  0x242013a04907f484ea83e141ee]

def f205x120 : List Frame := List.map decodeFrame [0x241fd213890804e81283e541f0,0x2420139fe907f484e283e941f2,0x241fd213690804e7fa83ed41f4,0x2420139f2907f484da83f141f6,0x241fd213490804e7ca83f541f8,0x2420139ec907f484d283f941fa,0x241fd213290804e7b283fd41fc,0x2420139e2907f484ca840141fe,0x2420539c490804e78a84054200,0x2420139e690814e71284094202,0x2420539ca90804e79a840d4204,0x2420139f890814e72a84114206,0x2420539cc90804e7e284154208,0x242013a0a90814e7328419420a,0x2420539ce90804e82a841d420c,0x242013a1090814e73a8421420e,0x2420539d090804e84284254210,0x24201461890814e74284294212,0x2420539d2908051862842d4214,0x24201465890814e74a84314216,0x2420539d490805196284354218,0x24201465e90814e7528439421a,0x2420539d690805197a843d421c,
  0x24209529690814e75a8441421e]

def f205x144 : List Frame := List.map decodeFrame [0x2420539c8908254a5a84454220,0x24209527290814e72284494222,0x2420539c69082549ca844d4224,0x24209526a90814e71a84514226,0x2421152889082549aa84554228,0x242155280908454a228459422a,0x263092110908554a02845d422c,0x24211528698c2484428461422e,0x242155270908454a1a84654230,0x2421152849085549c284694232,0x2420d5278908454a12846d4234,0x2420952689083549e284714236,0x2420539c29082549a284754238,0x2420ac66290816d70894784a3b,0x24205b5c09082b1988947c4a3d,0x24209465c90814d70294814a3e,0x2420535be90825197294854a40,0x24209465690814d6fa94894a42,0x2420535bc90825195a948d4a44,0x24209465090814d6f294914a46,0x2420535ba90825194294954a48,0x24209464a90814d6ea94994a4a,0x2420535b890825192a949d4a4c,
  0x24209464490814d6e294a14a4e]

def f205x168 : List Frame := List.map decodeFrame [0x2420535b690825191294a54a50,0x24209463e90814d6da94a94a52,0x2420535b49082518fa94ad4a54,0x24209463890814d6d294b14a56,0x2420535b29082518e294b54a58,0x24209463290814d6ca94b94a5a,0x2420535b09082518ca94bd4a5c,0x24209462c90814d6c294c14a5e,0x2420535ae9082518b294c54a60,0x24209462690814d6ba94c94a62,0x2420535ac90825189a94cd4a64,0x24209462090814d6b294d14a66,0x2420535aa90825188294d54a68,0x24209461a90814d6aa94d94a6a,0x2420535a890825186a94dd4a6c,0x2420aba1290816c6a0a4e0526f,0x24205b1a69082ae848a4e45271,0x242093a0890814c69aa4e95272,0x2420531a490824e822a4ed5274,0x242093a0290814c692a4f15276,0x2420531a290824e80aa4f55278,0x2420939fc90814c68aa4f9527a,0x2420531a090824e7f2a4fd527c,
  0x2420939f690814c682a501527e]

def f205x192 : List Frame := List.map decodeFrame [0x24205319e90824e7daa5055280,0x2420939f090814c67aa5095282,0x24205319c90824e7c2a50d5284,0x2420939ea90814c672a5115286,0x24205319a90824e7aaa5155288,0x2420939e490814c66aa519528a,0x24205319890824e792a51d528c,0x2420939da90814c662a521528e,0x24205319490824e76aa5255290,0x2420139dc90814c652a5295292,0x24205319690804e772a52d5294,0x2420139e090814c65aa5315296,
  0x241fd212e90804e78242015298]

def f205 : List Frame := f205x0 ++ f205x24 ++ f205x48 ++ f205x72 ++ f205x96 ++ f205x120 ++ f205x144 ++ f205x168 ++ f205x192

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check205 : Whole 5 f205 := by
  change Whole 5 (f205.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 7
  · decide +kernel
  apply joinAt 19 7
  · decide +kernel
  apply joinAt 26 7
  · decide +kernel
  apply joinAt 33 6
  · decide +kernel
  apply joinAt 39 6
  · decide +kernel
  apply joinAt 45 8
  · decide +kernel
  apply joinAt 53 9
  · decide +kernel
  apply joinAt 62 6
  · decide +kernel
  apply joinAt 68 10
  · decide +kernel
  apply joinAt 78 11
  · decide +kernel
  apply joinAt 89 8
  · decide +kernel
  apply joinAt 97 13
  · decide +kernel
  apply joinAt 110 11
  · decide +kernel
  apply joinAt 121 17
  · decide +kernel
  apply joinAt 138 21
  · decide +kernel
  apply joinAt 159 46
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family205 (k : ℕ) (hg : 5≤k) : RookTable.Good (205+12*k) := by
  refine realize check205 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel

def f235x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939fc907f484c2425d212c,
  0x241fd2966907e4e7f24261212e]

def f235x24 : List Frame := List.map decodeFrame [0x241f93a06907f4a59a42652130,0x241fd2968907e4e81a42692132,0x241f93a0c907f4a5a2426d2134,0x241fd296a907e4e83242712136,0x241f93a12907f4a5aa42752138,0x241fd296c907e4e84a4279213a,0x241f93a18907f4a5b2427d213c,0x241fd296e907e4e8624281213e,0x241f93a1e907f4a5ba42852140,0x241fd2970907e4e87a42892142,0x241f93a24907f4a5c2428d2144,0x241fd2972907e4e89242912146,0x241faba2c907f6a5cc42962149,0x241fda974907eae8b4429a214b,0x241f94632907f4b5d2529d294c,0x241fd2d76907e518ca52a1294e,0x241f94638907f4b5da52a52950,0x241fd2d78907e518e252a92952,0x241f9463e907f4b5e252ad2954,0x241fd2d7a907e518fa52b12956,0x241f94644907f4b5ea52b52958,0x241fd2d7c907e5191252b9295a,0x241f9464c907f4b5f252bd295c,
  0x241fd2d7e907e5193252c1295e]

def f235x48 : List Frame := List.map decodeFrame [0x241f94652907f4b5fa52c52960,0x241fd2d80907e5194a52c92962,0x241f94658907f4b60252cd2964,0x241fd2d82907e5196252d12966,0x241f9465e907f4b60a52d52968,0x241fd2d84907e5197a52d9296a,0x241f94664907f4b61252dd296c,0x241fd2d86907e5199252e1296e,0x241f9466a907f4b61a52e52970,0x241fd2d88907e519aa52e92972,0x241f94670907f4b62252ed2974,0x241fd2d8a907e519c252f12976,0x241f94676907f4b62a52f52978,0x241fd2d8c907e519da52f9297a,0x241f9467c907f4b63252fd297c,0x241fd2d8e907e519f25301297e,0x241f94682907f4b63a53052980,0x241fd2d90907e51a0a53092982,0x241f94688907f4b642530d2984,0x241fd2d92907e51a2253112986,0x241f9468e907f4b64a53152988,0x241fd2d94907e51a3a5319298a,0x241f94694907f4b652531d298c,
  0x241fd2d96907e51a525321298e]

def f235x72 : List Frame := List.map decodeFrame [0x241f9469a907f4b65a53252990,0x241fd2d98907e51a6a53292992,0x241fac6a2907f6b664532e2995,0x241fdad9a907eb1a8c53322997,0x241f952a8907f4c66a63353198,0x241f552ba907e54aa26339319a,0x241f152c8907d54aea633d319c,0x241ed52b6907c54b226341319e,0x241f152ca907b54ada634531a0,0x241ed52c6907c54b2a634931a2,0x2316139f6907b54b1a634d31a4,0x241f152cc8c584e7da635131a6,0x241f952aa907c54b32635531a8,0x241fd319e907e54aaa635931aa,0x241f952b2907f4c67a635d31ac,0x241fd31a0907e54aca636131ae,0x241fd31a2907f4c682636531b0,0x241f952d6907f4c68a636931b2,0x241fd31a6907e54b5a636d31b4,0x2420152d4907f4c69a637131b6,0x241fd31a4908054b52637531b8,0x2420152d0907f4c692637931ba,0x241fd319c908054b42637d31bc,
  0x2420152ce907f4c672638131be]

def f235x96 : List Frame := List.map decodeFrame [0x241fd2964908054b3a638531c0,0x2420152be907f4a592638931c2,0x241fd2962908054afa638d31c4,0x2420152b8907f4a58a639131c6,0x241fd2960908054ae2639531c8,0x2420152b0907f4a582639931ca,0x241fd295e908054ac2639d31cc,0x24202c6a0907f6957873a039cf,0x241fda55c9080b1a8073a439d1,0x242014698907f4957273a939d2,0x241fd255a908051a6273ad39d4,0x242014692907f4956a73b139d6,0x241fd2558908051a4a73b539d8,0x242014680907f4956273b939da,0x241fd2556908051a0273bd39dc,0x24201467a907f4955a73c139de,0x241fd25549080519ea73c539e0,0x242014674907f4955273c939e2,0x241fd25529080519d273cd39e4,0x24201466e907f4954a73d139e6,0x241fd25509080519ba73d539e8,0x242014668907f4954273d939ea,0x241fd254e9080519a273dd39ec,
  0x242014662907f4953a73e139ee]

def f235x120 : List Frame := List.map decodeFrame [0x241fd254c90805198a73e539f0,0x24201465c907f4953273e939f2,0x241fd254a90805197273ed39f4,0x242014656907f4952a73f139f6,0x241fd254890805195a73f539f8,0x242014650907f4952273f939fa,0x241fd254690805194273fd39fc,0x24201464a907f4951a740139fe,0x241fd254490805192a74053a00,0x242014642907f4951274093a02,0x241fd254290805190a740d3a04,0x24201463c907f4950a74113a06,0x241fd25409080518f274153a08,0x242014636907f4950274193a0a,0x241fd253e9080518da741d3a0c,0x242014630907f494fa74213a0e,0x241fd253c9080518c274253a10,0x24202ba2a907f684f084284213,0x241fda13a9080ae8a8842c4215,0x242013a22907f484ea84314216,0x241fd213890804e88a84354218,0x242013a1c907f484e28439421a,0x241fd213690804e872843d421c,
  0x242013a10907f484da8441421e]

def f235x144 : List Frame := List.map decodeFrame [0x241fd213490804e84284454220,0x242013a0a907f484d284494222,0x241fd213290804e82a844d4224,0x242013a00907f484ca84514226,0x2420539e290804e80284554228,0x242013a0490814e78a8459422a,0x2420539e890804e812845d422c,0x242013a1690814e7a28461422e,0x2420539ea90804e85a84654230,0x242013a2690814e7aa84694232,0x2420539ec90804e89a846d4234,0x24201464690814e7b284714236,0x2420539ee90805191a84754238,0x24201468690814e7ba8479423a,0x2420539f0908051a1a847d423c,0x24201468c90814e7c28481423e,0x2420539f2908051a3284854240,0x24201469c90814e7ca84894242,0x2420539f4908051a72848d4244,0x2420952d290814e7d284914246,0x2420539e6908254b4a84954248,0x2420952ae90814e79a8499424a,0x2420539e4908254aba849d424c,
  0x2420952a690814e79284a1424e]

def f235x168 : List Frame := List.map decodeFrame [0x2421152c4908254a9a84a54250,0x2421552bc908454b1284a94252,0x263312110908554af284ad4254,0x2421152c298cc4844284b14256,0x2421552ac908454b0a84b54258,0x2421152c0908554ab284b9425a,0x2420d52b4908454b0284bd425c,0x2420952a4908354ad284c1425e,0x2420539e0908254a9284c54260,0x2420ac69e90816d78094c84a63,0x24205b5de9082b1a7894cc4a65,0x24209469690814d77a94d14a66,0x2420535dc908251a5a94d54a68,0x24209469090814d77294d94a6a,0x2420535da908251a4294dd4a6c,0x24209468a90814d76a94e14a6e,0x2420535d8908251a2a94e54a70,0x24209468490814d76294e94a72,0x2420535d6908251a1294ed4a74,0x24209467e90814d75a94f14a76,0x2420535d49082519fa94f54a78,0x24209467890814d75294f94a7a,0x2420535d29082519e294fd4a7c,
  0x24209467290814d74a95014a7e]

def f235x192 : List Frame := List.map decodeFrame [0x2420535d09082519ca95054a80,0x24209466c90814d74295094a82,0x2420535ce9082519b2950d4a84,0x24209466690814d73a95114a86,0x2420535cc90825199a95154a88,0x24209466090814d73295194a8a,0x2420535ca908251982951d4a8c,0x24209465a90814d72a95214a8e,0x2420535c890825196a95254a90,0x24209465490814d72295294a92,0x2420535c6908251952952d4a94,0x24209464e90814d71a95314a96,0x2420535c490825193a95354a98,0x24209464890814d71295394a9a,0x2420535c2908251922953d4a9c,0x24209464090814d70a95414a9e,0x2420535c090825190295454aa0,0x24209463a90814d70295494aa2,0x2420535be9082518ea954d4aa4,0x24209463490814d6fa95514aa6,0x2420535bc9082518d295554aa8,0x24209462e90814d6f295594aaa,0x2420535ba9082518ba955d4aac,
  0x2420aba2890816c6e8a56052af]

def f235x216 : List Frame := List.map decodeFrame [0x24205b1b89082ae8a0a56452b1,0x242093a2090814c6e2a56952b2,0x2420531b690824e882a56d52b4,0x242093a1a90814c6daa57152b6,0x2420531b490824e86aa57552b8,0x242093a1490814c6d2a57952ba,0x2420531b290824e852a57d52bc,0x242093a0e90814c6caa58152be,0x2420531b090824e83aa58552c0,0x242093a0890814c6c2a58952c2,0x2420531ae90824e822a58d52c4,0x242093a0290814c6baa59152c6,0x2420531ac90824e80aa59552c8,0x2420939f890814c6b2a59952ca,0x2420531a890824e7e2a59d52cc,0x2420139fa90814c6a2a5a152ce,0x2420531aa90804e7eaa5a552d0,0x2420139fe90814c6aaa5a952d2,
  0x241fd212e90804e7fa420152d4]

def f235 : List Frame := f235x0 ++ f235x24 ++ f235x48 ++ f235x72 ++ f235x96 ++ f235x120 ++ f235x144 ++ f235x168 ++ f235x192 ++ f235x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check235 : Whole 11 f235 := by
  change Whole 11 (f235.drop 0)
  apply joinAt 0 5
  · decide +kernel
  apply joinAt 5 5
  · decide +kernel
  apply joinAt 10 6
  · decide +kernel
  apply joinAt 16 6
  · decide +kernel
  apply joinAt 22 6
  · decide +kernel
  apply joinAt 28 6
  · decide +kernel
  apply joinAt 34 3
  · decide +kernel
  apply joinAt 37 5
  · decide +kernel
  apply joinAt 42 7
  · decide +kernel
  apply joinAt 49 7
  · decide +kernel
  apply joinAt 56 7
  · decide +kernel
  apply joinAt 63 8
  · decide +kernel
  apply joinAt 71 5
  · decide +kernel
  apply joinAt 76 8
  · decide +kernel
  apply joinAt 84 9
  · decide +kernel
  apply joinAt 93 9
  · decide +kernel
  apply joinAt 102 7
  · decide +kernel
  apply joinAt 109 11
  · decide +kernel
  apply joinAt 120 12
  · decide +kernel
  apply joinAt 132 10
  · decide +kernel
  apply joinAt 142 15
  · decide +kernel
  apply joinAt 157 19
  · decide +kernel
  apply joinAt 176 24
  · decide +kernel
  apply joinAt 200 35
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family235 (k : ℕ) (hg : 11≤k) : RookTable.Good (235+12*k) := by
  refine realize check235 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel


theorem oneSeries (n : ℕ) (h : (n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) : RookTable.Good n := by
  rcases h with h|h
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 5≤k ∧ n=205+12*k := ⟨(n-205)/12,by omega⟩
    rw [e]
    exact family205 k g
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 11≤k ∧ n=235+12*k := ⟨(n-235)/12,by omega⟩
    rw [e]
    exact family235 k g


def f220x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939f4907f484c2425d212c,
  0x241fd2968907e4e7d24261212e]

def f220x24 : List Frame := List.map decodeFrame [0x241f939fa907f4a5a242652130,0x241fd296a907e4e7ea42692132,0x241f93a00907f4a5aa426d2134,0x241fd296c907e4e80242712136,0x241f93a06907f4a5b242752138,0x241fd296e907e4e81a4279213a,0x241f93a0c907f4a5ba427d213c,0x241fd2970907e4e8324281213e,0x241faba12907f6a5c442862141,0x241fda972907eae84c428a2143,0x241f9461a907f4b5ca528d2944,0x241fd2d74907e5186a52912946,0x241f94620907f4b5d252952948,0x241fd2d76907e518825299294a,0x241f9462c907f4b5da529d294c,0x241fd2d78907e518b252a1294e,0x241f94632907f4b5e252a52950,0x241fd2d7a907e518ca52a92952,0x241f94638907f4b5ea52ad2954,0x241fd2d7c907e518e252b12956,0x241f94644907f4b5f252b52958,0x241fd2d7e907e5191252b9295a,0x241f9464a907f4b5fa52bd295c,
  0x241fd2d80907e5192a52c1295e]

def f220x48 : List Frame := List.map decodeFrame [0x241f94650907f4b60252c52960,0x241fd2d82907e5194252c92962,0x241f94656907f4b60a52cd2964,0x241fd2d84907e5195a52d12966,0x241f9465c907f4b61252d52968,0x241fd2d86907e5197252d9296a,0x241f94662907f4b61a52dd296c,0x241fd2d88907e5198a52e1296e,0x241f94668907f4b62252e52970,0x241fd2d8a907e519a252e92972,0x241f9466e907f4b62a52ed2974,0x241fd2d8c907e519ba52f12976,0x241f94674907f4b63252f52978,0x241fd2d8e907e519d252f9297a,0x241f9467a907f4b63a52fd297c,0x241fd2d90907e519ea5301297e,0x241f94680907f4b64253052980,0x241fd2d92907e51a0253092982,0x241fac686907f6b64c530e2985,0x241fdad94907eb1a1c53122987,0x241f9528c907f4c65263153188,0x241f552a0907e54a326319318a,0x241f152b2907d54a82631d318c,
  0x241ed52ae907c54aca6321318e]

def f220x72 : List Frame := List.map decodeFrame [0x2316939ea907b54aba63253190,0x241f152b48c5a4e7aa63293192,0x241f9528e907c54ad2632d3194,0x241fd3198907e54a3a63313196,0x241f95294907f4c66263353198,0x241fd319a907e54a526339319a,0x241f9529c907f4c66a633d319c,0x241fd319c907e54a726341319e,0x241f952a6907f4c672634531a0,0x241fd319e907e54a9a634931a2,0x2420152b8907f4c67a634d31a4,0x241fd3196908054ae2635131a6,0x2420152b6907f4c65a635531a8,0x241fd2966908054ada635931aa,0x2420152b0907f4a59a635d31ac,0x241fd2964908054ac2636131ae,0x2420152a8907f4a592636531b0,0x241fd2962908054aa2636931b2,0x24201529e907f4a58a636d31b4,0x241fd2960908054a7a637131b6,0x242015292907f4a582637531b8,0x241fd295e908054a4a637931ba,0x24202c684907f69578737c39bd,
  0x241fda55c9080b1a10738039bf]

def f220x96 : List Frame := List.map decodeFrame [0x242014672907f49572738539c0,0x241fd255a9080519ca738939c2,0x24201466c907f4956a738d39c4,0x241fd25589080519b2739139c6,0x242014666907f49562739539c8,0x241fd255690805199a739939ca,0x242014660907f4955a739d39cc,0x241fd255490805198273a139ce,0x24201465a907f4955273a539d0,0x241fd255290805196a73a939d2,0x242014654907f4954a73ad39d4,0x241fd255090805195273b139d6,0x24201464e907f4954273b539d8,0x241fd254e90805193a73b939da,0x242014648907f4953a73bd39dc,0x241fd254c90805192273c139de,0x242014642907f4953273c539e0,0x241fd254a90805190a73c939e2,0x24201463c907f4952a73cd39e4,0x241fd25489080518f273d139e6,0x242014636907f4952273d539e8,0x241fd25469080518da73d939ea,0x242014630907f4951a73dd39ec,
  0x241fd25449080518c273e139ee]

def f220x120 : List Frame := List.map decodeFrame [0x24201462a907f4951273e539f0,0x241fd25429080518aa73e939f2,0x242014624907f4950a73ed39f4,0x241fd254090805189273f139f6,0x24201461e907f4950273f539f8,0x241fd253e90805187a73f939fa,0x242014618907f494fa73fd39fc,0x241fd253c908051862740139fe,0x24202ba10907f684f084044201,0x241fda13a9080ae84084084203,0x242013a0a907f484ea840d4204,0x241fd213890804e82a84114206,0x242013a04907f484e284154208,0x241fd213690804e8128419420a,0x2420139fe907f484da841d420c,0x241fd213490804e7fa8421420e,0x2420139f8907f484d284254210,0x241fd213290804e7e284294212,0x2420139ee907f484ca842d4214,0x2420535b290804e7ba84314216,0x2420139f290814d6ca84354218,0x2420535b490804e7ca8439421a,0x24201461490814d6d2843d421c,
  0x2420535b69080518528441421e]

def f220x144 : List Frame := List.map decodeFrame [0x24201462290814d6da84454220,0x2420535bc90805188a84494222,0x24201462690814d6f2844d4224,0x2420535be90805189a84514226,0x24201463a90814d6fa84554228,0x2420535c09080518ea8459422a,0x24201463e90814d702845d422c,0x2420539dc9080518fa8461422e,0x24201467890814e77284654230,0x2420539e49080519e284694232,0x24201467e90814e792846d4234,0x2420539e69080519fa84714236,0x24201529690814e79a84754238,0x2420539e8908054a5a8479423a,0x2420952a290814e7a2847d423c,0x2420539e2908254a8a8481423e,0x24209529890814e78a84854240,0x2420539e0908254a6284894242,0x24209529090814e782848d4244,0x2420539de908254a4284914246,0x24209528a90814e77a84954248,0x2421152ac908254a2a8499424a,0x2421552a4908454ab2849d424c,
  0x263212110908554a9284a1424e]

def f220x168 : List Frame := List.map decodeFrame [0x2421152aa98c84844284a54250,0x2420d529a908454aaa84a94252,0x242095288908354a6a84ad4254,0x2420539da908254a2284b14256,0x2420ac68290816d76894b44a59,0x24205b5d89082b1a0894b84a5b,0x24209467c90814d76294bd4a5c,0x2420535d69082519f294c14a5e,0x24209467690814d75a94c54a60,0x2420535d49082519da94c94a62,0x24209467090814d75294cd4a64,0x2420535d29082519c294d14a66,0x24209466a90814d74a94d54a68,0x2420535d09082519aa94d94a6a,0x24209466490814d74294dd4a6c,0x2420535ce90825199294e14a6e,0x24209465e90814d73a94e54a70,0x2420535cc90825197a94e94a72,0x24209465890814d73294ed4a74,0x2420535ca90825196294f14a76,0x24209465290814d72a94f54a78,0x2420535c890825194a94f94a7a,0x24209464c90814d72294fd4a7c,
  0x2420535c690825193295014a7e]

def f220x192 : List Frame := List.map decodeFrame [0x24209464690814d71a95054a80,0x2420535c490825191a95094a82,0x24209464090814d712950d4a84,0x2420535c290825190295114a86,0x24209463490814d70a95154a88,0x2420535ba9082518d295194a8a,0x24209462e90814d6ea951d4a8c,0x2420535b89082518ba95214a8e,0x24209462890814d6e295254a90,0x2420535b09082518a295294a92,0x24209461c90814d6c2952d4a94,0x2420535ae90825187295314a96,0x24209461690814d6ba95354a98,0x2420535ac90825185a95394a9a,0x2420aba0e90816c6b0a53c529d,0x24205b1aa9082ae838a540529f,0x242093a0890814c6aaa54552a0,0x2420531a890824e822a54952a2,0x242093a0290814c6a2a54d52a4,0x2420531a690824e80aa55152a6,0x2420939fc90814c69aa55552a8,0x2420531a490824e7f2a55952aa,0x2420939f690814c692a55d52ac,
  0x2420531a290824e7daa56152ae]

def f220x216 : List Frame := List.map decodeFrame [0x2420939f090814c68aa56552b0,0x2420531a090824e7c2a56952b2,0x2420139ec90814c682a56d52b4,
  0x241fd212e90804e7b2420152b6]

def f220 : List Frame := f220x0 ++ f220x24 ++ f220x48 ++ f220x72 ++ f220x96 ++ f220x120 ++ f220x144 ++ f220x168 ++ f220x192 ++ f220x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check220 : Whole 32 f220 := by
  change Whole 32 (f220.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 6
  · decide +kernel
  apply joinAt 30 3
  · decide +kernel
  apply joinAt 33 5
  · decide +kernel
  apply joinAt 38 7
  · decide +kernel
  apply joinAt 45 7
  · decide +kernel
  apply joinAt 52 8
  · decide +kernel
  apply joinAt 60 7
  · decide +kernel
  apply joinAt 67 7
  · decide +kernel
  apply joinAt 74 9
  · decide +kernel
  apply joinAt 83 10
  · decide +kernel
  apply joinAt 93 7
  · decide +kernel
  apply joinAt 100 11
  · decide +kernel
  apply joinAt 111 13
  · decide +kernel
  apply joinAt 124 11
  · decide +kernel
  apply joinAt 135 17
  · decide +kernel
  apply joinAt 152 21
  · decide +kernel
  apply joinAt 173 47
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family220 (k : ℕ) (hg : 32≤k) : RookTable.Good (220+12*k) := by
  refine realize check220 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel

def f221x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939f4907f484c2425d212c,
  0x241fd2968907e4e7d24261212e]

def f221x24 : List Frame := List.map decodeFrame [0x241f939fa907f4a5a242652130,0x241fd296a907e4e7ea42692132,0x241f93a00907f4a5aa426d2134,0x241fd296c907e4e80242712136,0x241f93a06907f4a5b242752138,0x241fd296e907e4e81a4279213a,0x241f93a0c907f4a5ba427d213c,0x241fd2970907e4e8324281213e,0x241faba12907f6a5c442862141,0x241fda972907eae84c428a2143,0x241f9461a907f4b5ca528d2944,0x241fd2d74907e5186a52912946,0x241f94620907f4b5d252952948,0x241fd2d76907e518825299294a,0x241f9462c907f4b5da529d294c,0x241fd2d78907e518b252a1294e,0x241f94632907f4b5e252a52950,0x241fd2d7a907e518ca52a92952,0x241f94638907f4b5ea52ad2954,0x241fd2d7c907e518e252b12956,0x241f94644907f4b5f252b52958,0x241fd2d7e907e5191252b9295a,0x241f9464a907f4b5fa52bd295c,
  0x241fd2d80907e5192a52c1295e]

def f221x48 : List Frame := List.map decodeFrame [0x241f94650907f4b60252c52960,0x241fd2d82907e5194252c92962,0x241f94656907f4b60a52cd2964,0x241fd2d84907e5195a52d12966,0x241f9465c907f4b61252d52968,0x241fd2d86907e5197252d9296a,0x241f94662907f4b61a52dd296c,0x241fd2d88907e5198a52e1296e,0x241f94668907f4b62252e52970,0x241fd2d8a907e519a252e92972,0x241f9466e907f4b62a52ed2974,0x241fd2d8c907e519ba52f12976,0x241f94674907f4b63252f52978,0x241fd2d8e907e519d252f9297a,0x241f9467a907f4b63a52fd297c,0x241fd2d90907e519ea5301297e,0x241f94680907f4b64253052980,0x241fd2d92907e51a0253092982,0x241fac686907f6b64c530e2985,0x241fdad94907eb1a1c53122987,0x241f9528c907f4c65263153188,0x241f552a0907e54a326319318a,0x241f152b2907d54a82631d318c,
  0x241ed52ae907c54aca6321318e]

def f221x72 : List Frame := List.map decodeFrame [0x2316939ea907b54aba63253190,0x241f152b48c5a4e7aa63293192,0x241f9528e907c54ad2632d3194,0x241fd3198907e54a3a63313196,0x241f95294907f4c66263353198,0x241fd319a907e54a526339319a,0x241f9529c907f4c66a633d319c,0x241fd319c907e54a726341319e,0x241f952a6907f4c672634531a0,0x241fd319e907e54a9a634931a2,0x2420152ba907f4c67a634d31a4,0x2420152b8908054aea635131a6,0x241fd3196908054ae2635531a8,0x2420152b6907f4c65a635931aa,0x241fd2966908054ada635d31ac,0x2420152b0907f4a59a636131ae,0x241fd2964908054ac2636531b0,0x2420152a8907f4a592636931b2,0x241fd2962908054aa2636d31b4,0x24201529e907f4a58a637131b6,0x241fd2960908054a7a637531b8,0x242015292907f4a582637931ba,0x241fd295e908054a4a637d31bc,
  0x24202c684907f69578738039bf]

def f221x96 : List Frame := List.map decodeFrame [0x241fda55c9080b1a10738439c1,0x242014672907f49572738939c2,0x241fd255a9080519ca738d39c4,0x24201466c907f4956a739139c6,0x241fd25589080519b2739539c8,0x242014666907f49562739939ca,0x241fd255690805199a739d39cc,0x242014660907f4955a73a139ce,0x241fd255490805198273a539d0,0x24201465a907f4955273a939d2,0x241fd255290805196a73ad39d4,0x242014654907f4954a73b139d6,0x241fd255090805195273b539d8,0x24201464e907f4954273b939da,0x241fd254e90805193a73bd39dc,0x242014648907f4953a73c139de,0x241fd254c90805192273c539e0,0x242014642907f4953273c939e2,0x241fd254a90805190a73cd39e4,0x24201463c907f4952a73d139e6,0x241fd25489080518f273d539e8,0x242014636907f4952273d939ea,0x241fd25469080518da73dd39ec,
  0x242014630907f4951a73e139ee]

def f221x120 : List Frame := List.map decodeFrame [0x241fd25449080518c273e539f0,0x24201462a907f4951273e939f2,0x241fd25429080518aa73ed39f4,0x242014624907f4950a73f139f6,0x241fd254090805189273f539f8,0x24201461e907f4950273f939fa,0x241fd253e90805187a73fd39fc,0x242014618907f494fa740139fe,0x241fd253c90805186274053a00,0x24202ba10907f684f084084203,0x241fda13a9080ae840840c4205,0x242013a0a907f484ea84114206,0x241fd213890804e82a84154208,0x242013a04907f484e28419420a,0x241fd213690804e812841d420c,0x2420139fe907f484da8421420e,0x241fd213490804e7fa84254210,0x2420139f8907f484d284294212,0x241fd213290804e7e2842d4214,0x2420139ee907f484ca84314216,0x2420535b290804e7ba84354218,0x2420139f290814d6ca8439421a,0x2420535b490804e7ca843d421c,
  0x24201461490814d6d28441421e]

def f221x144 : List Frame := List.map decodeFrame [0x2420535b690805185284454220,0x24201462290814d6da84494222,0x2420535bc90805188a844d4224,0x24201462690814d6f284514226,0x2420535be90805189a84554228,0x24201463a90814d6fa8459422a,0x2420535c09080518ea845d422c,0x24201463e90814d7028461422e,0x2420539dc9080518fa84654230,0x24201467890814e77284694232,0x2420539e49080519e2846d4234,0x24201467e90814e79284714236,0x2420539e69080519fa84754238,0x24201529690814e79a8479423a,0x2420539e8908054a5a847d423c,0x2420952a290814e7a28481423e,0x2420539e2908254a8a84854240,0x24209529890814e78a84894242,0x2420539e0908254a62848d4244,0x24209529090814e78284914246,0x2420539de908254a4284954248,0x24209528a90814e77a8499424a,0x2421152ac908254a2a849d424c,
  0x2421552a4908454ab284a1424e]

def f221x168 : List Frame := List.map decodeFrame [0x263212110908554a9284a54250,0x2421152aa98c84844284a94252,0x2420d529a908454aaa84ad4254,0x242095288908354a6a84b14256,0x2420539da908254a2284b54258,0x2420ac68290816d76894b84a5b,0x24205b5d89082b1a0894bc4a5d,0x24209467c90814d76294c14a5e,0x2420535d69082519f294c54a60,0x24209467690814d75a94c94a62,0x2420535d49082519da94cd4a64,0x24209467090814d75294d14a66,0x2420535d29082519c294d54a68,0x24209466a90814d74a94d94a6a,0x2420535d09082519aa94dd4a6c,0x24209466490814d74294e14a6e,0x2420535ce90825199294e54a70,0x24209465e90814d73a94e94a72,0x2420535cc90825197a94ed4a74,0x24209465890814d73294f14a76,0x2420535ca90825196294f54a78,0x24209465290814d72a94f94a7a,0x2420535c890825194a94fd4a7c,
  0x24209464c90814d72295014a7e]

def f221x192 : List Frame := List.map decodeFrame [0x2420535c690825193295054a80,0x24209464690814d71a95094a82,0x2420535c490825191a950d4a84,0x24209464090814d71295114a86,0x2420535c290825190295154a88,0x24209463490814d70a95194a8a,0x2420535ba9082518d2951d4a8c,0x24209462e90814d6ea95214a8e,0x2420535b89082518ba95254a90,0x24209462890814d6e295294a92,0x2420535b09082518a2952d4a94,0x24209461c90814d6c295314a96,0x2420535ae90825187295354a98,0x24209461690814d6ba95394a9a,0x2420535ac90825185a953d4a9c,0x2420aba0e90816c6b0a540529f,0x24205b1aa9082ae838a54452a1,0x242093a0890814c6aaa54952a2,0x2420531a890824e822a54d52a4,0x242093a0290814c6a2a55152a6,0x2420531a690824e80aa55552a8,0x2420939fc90814c69aa55952aa,0x2420531a490824e7f2a55d52ac,
  0x2420939f690814c692a56152ae]

def f221x216 : List Frame := List.map decodeFrame [0x2420531a290824e7daa56552b0,0x2420939f090814c68aa56952b2,0x2420531a090824e7c2a56d52b4,0x2420139ec90814c682a57152b6,
  0x241fd212e90804e7b2420152b8]

def f221 : List Frame := f221x0 ++ f221x24 ++ f221x48 ++ f221x72 ++ f221x96 ++ f221x120 ++ f221x144 ++ f221x168 ++ f221x192 ++ f221x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check221 : Whole 32 f221 := by
  change Whole 32 (f221.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 6
  · decide +kernel
  apply joinAt 30 3
  · decide +kernel
  apply joinAt 33 5
  · decide +kernel
  apply joinAt 38 7
  · decide +kernel
  apply joinAt 45 7
  · decide +kernel
  apply joinAt 52 8
  · decide +kernel
  apply joinAt 60 6
  · decide +kernel
  apply joinAt 66 5
  · decide +kernel
  apply joinAt 71 9
  · decide +kernel
  apply joinAt 80 9
  · decide +kernel
  apply joinAt 89 7
  · decide +kernel
  apply joinAt 96 9
  · decide +kernel
  apply joinAt 105 12
  · decide +kernel
  apply joinAt 117 12
  · decide +kernel
  apply joinAt 129 12
  · decide +kernel
  apply joinAt 141 19
  · decide +kernel
  apply joinAt 160 24
  · decide +kernel
  apply joinAt 184 37
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family221 (k : ℕ) (hg : 32≤k) : RookTable.Good (221+12*k) := by
  refine realize check221 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel


theorem shortSeries (n : ℕ) (h : (n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) : RookTable.Good n := by
  rcases h with h|h
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 32≤k ∧ n=220+12*k := ⟨(n-220)/12,by omega⟩
    rw [e]
    exact family220 k g
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 32≤k ∧ n=221+12*k := ⟨(n-221)/12,by omega⟩
    rw [e]
    exact family221 k g


def f214x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939ee907f484c2425d212c,
  0x241fd2968907e4e7ba4261212e]

def f214x24 : List Frame := List.map decodeFrame [0x241f939f4907f4a5a242652130,0x241fd296a907e4e7d242692132,0x241f939fa907f4a5aa426d2134,0x241fd296c907e4e7ea42712136,0x241f93a00907f4a5b242752138,0x241fd296e907e4e8024279213a,0x241f93a06907f4a5ba427d213c,0x241fd2970907e4e81a4281213e,0x241f93a0c907f4a5c242852140,0x241fd2972907e4e83242892142,0x241f93a12907f4a5ca428d2144,0x241fd2974907e4e84a42912146,0x241faba18907f6a5d442962149,0x241fda976907eae864429a214b,0x241f94622907f4b5da529d294c,0x241fd2d78907e5188a52a1294e,0x241f9462c907f4b5e252a52950,0x241fd2d7a907e518b252a92952,0x241f94632907f4b5ea52ad2954,0x241fd2d7c907e518ca52b12956,0x241f9463e907f4b5f252b52958,0x241fd2d7e907e518fa52b9295a,0x241f94644907f4b5fa52bd295c,
  0x241fd2d80907e5191252c1295e]

def f214x48 : List Frame := List.map decodeFrame [0x241f9464a907f4b60252c52960,0x241fd2d82907e5192a52c92962,0x241f94650907f4b60a52cd2964,0x241fd2d84907e5194252d12966,0x241f94656907f4b61252d52968,0x241fd2d86907e5195a52d9296a,0x241f9465c907f4b61a52dd296c,0x241fd2d88907e5197252e1296e,0x241f94662907f4b62252e52970,0x241fd2d8a907e5198a52e92972,0x241f94668907f4b62a52ed2974,0x241fd2d8c907e519a252f12976,0x241f9466e907f4b63252f52978,0x241fd2d8e907e519ba52f9297a,0x241f94674907f4b63a52fd297c,0x241fd2d90907e519d25301297e,0x241fac67a907f6b64453062981,0x241fdad92907eb19ec530a2983,0x241f95280907f4c64a630d3184,0x241f55294907e54a0263113186,0x241f152a6907d54a5263153188,0x241ed52a2907c54a9a6319318a,0x2316d39e4907b54a8a631d318c,
  0x241f152a88c5b4e7926321318e]

def f214x72 : List Frame := List.map decodeFrame [0x241f95282907c54aa263253190,0x241fd3196907e54a0a63293192,0x241f9528c907f4c65a632d3194,0x241fd3198907e54a3263313196,0x241f95296907f4c66263353198,0x241fd319a907e54a5a6339319a,0x2420152ac907f4c66a633d319c,0x241fd3194908054ab26341319e,0x2420152aa907f4c652634531a0,0x241fd2966908054aaa634931a2,0x2420152a4907f4a59a634d31a4,0x241fd2964908054a92635131a6,0x24201529a907f4a592635531a8,0x241fd2962908054a6a635931aa,0x242015290907f4a58a635d31ac,0x241fd2960908054a42636131ae,0x24201528a907f4a582636531b0,0x241fd295e908054a2a636931b2,0x242015284907f4a57a636d31b4,0x241fd295c908054a12637131b6,0x24202c678907f69570737439b9,0x241fda55a9080b19e0737839bb,0x242014666907f4956a737d39bc,
  0x241fd255890805199a738139be]

def f214x96 : List Frame := List.map decodeFrame [0x242014660907f49562738539c0,0x241fd2556908051982738939c2,0x24201465a907f4955a738d39c4,0x241fd255490805196a739139c6,0x242014654907f49552739539c8,0x241fd2552908051952739939ca,0x24201464e907f4954a739d39cc,0x241fd255090805193a73a139ce,0x242014648907f4954273a539d0,0x241fd254e90805192273a939d2,0x242014642907f4953a73ad39d4,0x241fd254c90805190a73b139d6,0x24201463c907f4953273b539d8,0x241fd254a9080518f273b939da,0x242014636907f4952a73bd39dc,0x241fd25489080518da73c139de,0x242014630907f4952273c539e0,0x241fd25469080518c273c939e2,0x24201462a907f4951a73cd39e4,0x241fd25449080518aa73d139e6,0x242014624907f4951273d539e8,0x241fd254290805189273d939ea,0x24201461c907f4950a73dd39ec,
  0x241fd254090805187273e139ee]

def f214x120 : List Frame := List.map decodeFrame [0x24202ba16907f6850083e441f1,0x241fda13e9080ae85883e841f3,0x242013a10907f484fa83ed41f4,0x241fd213c90804e84283f141f6,0x242013a0a907f484f283f541f8,0x241fd213a90804e82a83f941fa,0x242013a04907f484ea83fd41fc,0x241fd213890804e812840141fe,0x2420139fe907f484e284054200,0x241fd213690804e7fa84094202,0x2420139f8907f484da840d4204,0x241fd213490804e7e284114206,0x2420139f2907f484d284154208,0x241fd213290804e7ca8419420a,0x2420139e8907f484ca841d420c,0x2420535ae90804e7a28421420e,0x2420139ec90814d6ba84254210,0x2420535b490804e7b284294212,0x24201461a90814d6d2842d4214,0x2420535b690805186a84314216,0x24201462090814d6da84354218,0x2420535b89080518828439421a,0x24201462690814d6e2843d421c,
  0x2420539d290805189a8441421e]

def f214x144 : List Frame := List.map decodeFrame [0x24201463490814e74a84454220,0x2420539d89080518d284494222,0x24201463890814e762844d4224,0x2420539da9080518e284514226,0x24201466c90814e76a84554228,0x2420539dc9080519b28459422a,0x24201467290814e772845d422c,0x2420539de9080519ca8461422e,0x24201528690814e77a84654230,0x2420539e0908054a1a84694232,0x24201529c90814e782846d4234,0x2420539e2908054a7284714236,0x24209529290814e78a84754238,0x2420539d6908254a4a8479423a,0x24209528890814e75a847d423c,0x2420539d4908254a228481423e,0x24209527e90814e75284854240,0x2421152a09082549fa84894242,0x242155298908454a82848d4244,0x263192110908554a6284914246,0x24211529e98c64844284954248,0x2420d528e908454a7a8499424a,0x24209527c908354a3a849d424c,
  0x2420539d09082549f284a1424e]

def f214x168 : List Frame := List.map decodeFrame [0x2420ac67690816d74094a44a51,0x24205b5ce9082b19d894a84a53,0x24209467090814d73a94ad4a54,0x2420535cc9082519c294b14a56,0x24209466a90814d73294b54a58,0x2420535ca9082519aa94b94a5a,0x24209466490814d72a94bd4a5c,0x2420535c890825199294c14a5e,0x24209465e90814d72294c54a60,0x2420535c690825197a94c94a62,0x24209465890814d71a94cd4a64,0x2420535c490825196294d14a66,0x24209465290814d71294d54a68,0x2420535c290825194a94d94a6a,0x24209464c90814d70a94dd4a6c,0x2420535c090825193294e14a6e,0x24209464690814d70294e54a70,0x2420535be90825191a94e94a72,0x24209464090814d6fa94ed4a74,0x2420535bc90825190294f14a76,0x24209463a90814d6f294f54a78,0x2420535ba9082518ea94f94a7a,0x24209462e90814d6ea94fd4a7c,
  0x2420535b29082518ba95014a7e]

def f214x192 : List Frame := List.map decodeFrame [0x24209462890814d6ca95054a80,0x2420535b09082518a295094a82,0x24209461e90814d6c2950d4a84,0x2420535ac90825187a95114a86,0x2420aba1490816c6b0a5145289,0x24205b1aa9082ae850a518528b,0x242093a0e90814c6aaa51d528c,0x2420531a890824e83aa521528e,0x242093a0890814c6a2a5255290,0x2420531a690824e822a5295292,0x242093a0290814c69aa52d5294,0x2420531a490824e80aa5315296,0x2420939fc90814c692a5355298,0x2420531a290824e7f2a539529a,0x2420939f690814c68aa53d529c,0x2420531a090824e7daa541529e,0x2420939f090814c682a54552a0,0x24205319e90824e7c2a54952a2,0x2420939ea90814c67aa54d52a4,0x24205319c90824e7aaa55152a6,0x2420139e690814c672a55552a8,
  0x241fd212e90804e79a420152aa]

def f214 : List Frame := f214x0 ++ f214x24 ++ f214x48 ++ f214x72 ++ f214x96 ++ f214x120 ++ f214x144 ++ f214x168 ++ f214x192

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check214 : Whole 26 f214 := by
  change Whole 26 (f214.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 7
  · decide +kernel
  apply joinAt 31 5
  · decide +kernel
  apply joinAt 36 4
  · decide +kernel
  apply joinAt 40 7
  · decide +kernel
  apply joinAt 47 8
  · decide +kernel
  apply joinAt 55 8
  · decide +kernel
  apply joinAt 63 5
  · decide +kernel
  apply joinAt 68 9
  · decide +kernel
  apply joinAt 77 10
  · decide +kernel
  apply joinAt 87 7
  · decide +kernel
  apply joinAt 94 11
  · decide +kernel
  apply joinAt 105 13
  · decide +kernel
  apply joinAt 118 11
  · decide +kernel
  apply joinAt 129 17
  · decide +kernel
  apply joinAt 146 22
  · decide +kernel
  apply joinAt 168 46
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family214 (k : ℕ) (hg : 26≤k) : RookTable.Good (214+12*k) := by
  refine realize check214 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel

def f215x0 : List Frame := List.map decodeFrame [0x242112112907f484ba42052100,0x24205212290844844a42092102,0x24215210490814848a420d2104,0x24209211a90854841242112106,0x24201212890824846a42152108,0x2421121029080484a24219210a,0x24205211e90844840a421d210c,0x24209211490814847a4221210e,0x24201212690824845242252110,0x241fd212c90804849a42292112,0x241f9210a907f484b2422d2114,0x241fd2124907e4842a42312116,0x241f92108907f4849242352118,0x241fd210e907e484224239211a,0x241f92106907f4843a423d211c,0x241f52116907e4841a4241211e,0x241ed2120907d4845a42452120,0x241f1211c907b4848242492122,0x241e5212a907c48472424d2124,0x241f521189079484aa42512126,0x241f9210c907d4846242552128,0x241fd2130907e484324259212a,0x241f939ee907f484c2425d212c,
  0x241fd2966907e4e7ba4261212e]

def f215x24 : List Frame := List.map decodeFrame [0x241f939f4907f4a59a42652130,0x241fd2968907e4e7d242692132,0x241f939fa907f4a5a2426d2134,0x241fd296a907e4e7ea42712136,0x241f93a00907f4a5aa42752138,0x241fd296c907e4e8024279213a,0x241f93a06907f4a5b2427d213c,0x241fd296e907e4e81a4281213e,0x241faba0c907f6a5bc42862141,0x241fda970907eae834428a2143,0x241f94612907f4b5c2528d2944,0x241fd2d72907e5184a52912946,0x241f94618907f4b5ca52952948,0x241fd2d74907e518625299294a,0x241f94624907f4b5d2529d294c,0x241fd2d76907e5189252a1294e,0x241f9462a907f4b5da52a52950,0x241fd2d78907e518aa52a92952,0x241f94630907f4b5e252ad2954,0x241fd2d7a907e518c252b12956,0x241f9463c907f4b5ea52b52958,0x241fd2d7c907e518f252b9295a,0x241f94642907f4b5f252bd295c,
  0x241fd2d7e907e5190a52c1295e]

def f215x48 : List Frame := List.map decodeFrame [0x241f94648907f4b5fa52c52960,0x241fd2d80907e5192252c92962,0x241f9464e907f4b60252cd2964,0x241fd2d82907e5193a52d12966,0x241f94654907f4b60a52d52968,0x241fd2d84907e5195252d9296a,0x241f9465a907f4b61252dd296c,0x241fd2d86907e5196a52e1296e,0x241f94660907f4b61a52e52970,0x241fd2d88907e5198252e92972,0x241f94666907f4b62252ed2974,0x241fd2d8a907e5199a52f12976,0x241f9466c907f4b62a52f52978,0x241fd2d8c907e519b252f9297a,0x241f94674907f4b63252fd297c,0x241fd2d8e907e519d25301297e,0x241fac67a907f6b63c53062981,0x241fdad90907eb19ec530a2983,0x241f95280907f4c642630d3184,0x241f55294907e54a0263113186,0x241f152a6907d54a5263153188,0x241ed52a2907c54a9a6319318a,0x2316d39e4907b54a8a631d318c,
  0x241f152a88c5b4e7926321318e]

def f215x72 : List Frame := List.map decodeFrame [0x241f95282907c54aa263253190,0x241fd3194907e54a0a63293192,0x241f95288907f4c652632d3194,0x241fd3196907e54a2263313196,0x241f95290907f4c65a63353198,0x241fd3198907e54a426339319a,0x241f9529a907f4c662633d319c,0x241fd319a907e54a6a6341319e,0x2420152ae907f4c66a634531a0,0x2420152ac908054aba634931a2,0x241fd3192908054ab2634d31a4,0x2420152aa907f4c64a635131a6,0x241fd2964908054aaa635531a8,0x2420152a4907f4a592635931aa,0x241fd2962908054a92635d31ac,0x24201529c907f4a58a636131ae,0x241fd2960908054a72636531b0,0x242015292907f4a582636931b2,0x241fd295e908054a4a636d31b4,0x242015286907f4a57a637131b6,0x241fd295c908054a1a637531b8,0x24202c678907f69570737839bb,0x241fda55a9080b19e0737c39bd,
  0x24201466a907f4956a738139be]

def f215x96 : List Frame := List.map decodeFrame [0x241fd25589080519aa738539c0,0x242014664907f49562738939c2,0x241fd2556908051992738d39c4,0x24201465e907f4955a739139c6,0x241fd255490805197a739539c8,0x242014658907f49552739939ca,0x241fd2552908051962739d39cc,0x242014652907f4954a73a139ce,0x241fd255090805194a73a539d0,0x24201464c907f4954273a939d2,0x241fd254e90805193273ad39d4,0x242014646907f4953a73b139d6,0x241fd254c90805191a73b539d8,0x242014640907f4953273b939da,0x241fd254a90805190273bd39dc,0x24201463a907f4952a73c139de,0x241fd25489080518ea73c539e0,0x242014634907f4952273c939e2,0x241fd25469080518d273cd39e4,0x24201462e907f4951a73d139e6,0x241fd25449080518ba73d539e8,0x242014628907f4951273d939ea,0x241fd25429080518a273dd39ec,
  0x242014622907f4950a73e139ee]

def f215x120 : List Frame := List.map decodeFrame [0x241fd254090805188a73e539f0,0x24201461c907f4950273e939f2,0x241fd253e90805187273ed39f4,0x242014616907f494fa73f139f6,0x241fd253c90805185a73f539f8,0x24202ba0a907f684f083f841fb,0x241fda13a9080ae82883fc41fd,0x242013a04907f484ea840141fe,0x241fd213890804e81284054200,0x2420139fe907f484e284094202,0x241fd213690804e7fa840d4204,0x2420139f8907f484da84114206,0x241fd213490804e7e284154208,0x2420139f2907f484d28419420a,0x241fd213290804e7ca841d420c,0x2420139e8907f484ca8421420e,0x2420535ae90804e7a284254210,0x2420139ec90814d6ba84294212,0x2420535b090804e7b2842d4214,0x24201461090814d6c284314216,0x2420535b290805184284354218,0x24201461a90814d6ca8439421a,0x2420535b890805186a843d421c,
  0x24201461e90814d6e28441421e]

def f215x144 : List Frame := List.map decodeFrame [0x2420535ba90805187a84454220,0x24201463290814d6ea84494222,0x2420535bc9080518ca844d4224,0x24201463690814d6f284514226,0x2420539d69080518da84554228,0x24201466e90814e75a8459422a,0x2420539de9080519ba845d422c,0x24201467290814e77a8461422e,0x2420539e09080519ca84654230,0x24201528a90814e78284694232,0x2420539e2908054a2a846d4234,0x24209529690814e78a84714236,0x2420539dc908254a5a84754238,0x24209528c90814e7728479423a,0x2420539da908254a32847d423c,0x24209528490814e76a8481423e,0x2420539d8908254a1284854240,0x24209527e90814e76284894242,0x2421152a09082549fa848d4244,0x242155298908454a8284914246,0x263192110908554a6284954248,0x24211529e98c6484428499424a,0x2420d528e908454a7a849d424c,
  0x24209527c908354a3a84a1424e]

def f215x168 : List Frame := List.map decodeFrame [0x2420539d49082549f284a54250,0x2420ac67690816d75094a84a53,0x24205b5d29082b19d894ac4a55,0x24209467090814d74a94b14a56,0x2420535d09082519c294b54a58,0x24209466890814d74294b94a5a,0x2420535ce9082519a294bd4a5c,0x24209466290814d73a94c14a5e,0x2420535cc90825198a94c54a60,0x24209465c90814d73294c94a62,0x2420535ca90825197294cd4a64,0x24209465690814d72a94d14a66,0x2420535c890825195a94d54a68,0x24209465090814d72294d94a6a,0x2420535c690825194294dd4a6c,0x24209464a90814d71a94e14a6e,0x2420535c490825192a94e54a70,0x24209464490814d71294e94a72,0x2420535c290825191294ed4a74,0x24209463e90814d70a94f14a76,0x2420535c09082518fa94f54a78,0x24209463890814d70294f94a7a,0x2420535be9082518e294fd4a7c,
  0x24209462c90814d6fa95014a7e]

def f215x192 : List Frame := List.map decodeFrame [0x2420535b69082518b295054a80,0x24209462690814d6da95094a82,0x2420535b490825189a950d4a84,0x24209462090814d6d295114a86,0x2420535ac90825188295154a88,0x24209461490814d6b295194a8a,0x2420535aa908251852951d4a8c,0x24209460e90814d6aa95214a8e,0x2420535a890825183a95254a90,0x2420aba0890816c6a0a5285293,0x24205b1a69082ae820a52c5295,0x242093a0290814c69aa5315296,0x2420531a490824e80aa5355298,0x2420939fc90814c692a539529a,0x2420531a290824e7f2a53d529c,0x2420939f690814c68aa541529e,0x2420531a090824e7daa54552a0,0x2420939f090814c682a54952a2,0x24205319e90824e7c2a54d52a4,0x2420939ea90814c67aa55152a6,0x24205319c90824e7aaa55552a8,0x2420139e690814c672a55952aa,
  0x241fd212e90804e79a420152ac]

def f215 : List Frame := f215x0 ++ f215x24 ++ f215x48 ++ f215x72 ++ f215x96 ++ f215x120 ++ f215x144 ++ f215x168 ++ f215x192

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check215 : Whole 30 f215 := by
  change Whole 30 (f215.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 7
  · decide +kernel
  apply joinAt 31 4
  · decide +kernel
  apply joinAt 35 7
  · decide +kernel
  apply joinAt 42 7
  · decide +kernel
  apply joinAt 49 8
  · decide +kernel
  apply joinAt 57 7
  · decide +kernel
  apply joinAt 64 5
  · decide +kernel
  apply joinAt 69 9
  · decide +kernel
  apply joinAt 78 10
  · decide +kernel
  apply joinAt 88 7
  · decide +kernel
  apply joinAt 95 11
  · decide +kernel
  apply joinAt 106 13
  · decide +kernel
  apply joinAt 119 11
  · decide +kernel
  apply joinAt 130 17
  · decide +kernel
  apply joinAt 147 22
  · decide +kernel
  apply joinAt 169 46
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family215 (k : ℕ) (hg : 30≤k) : RookTable.Good (215+12*k) := by
  refine realize check215 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel


theorem secondSeries (n : ℕ) (h : (n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) : RookTable.Good n := by
  rcases h with h|h
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 26≤k ∧ n=214+12*k := ⟨(n-214)/12,by omega⟩
    rw [e]
    exact family214 k g
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 30≤k ∧ n=215+12*k := ⟨(n-215)/12,by omega⟩
    rw [e]
    exact family215 k g


def f222x0 : List Frame := List.map decodeFrame [0x242012124907f484ba42052100,0x24201212290804849242092102,0x24209210c90804848a420d2104,0x241fd212c90824843242112106,0x242012106907f484b242152108,0x24219211490804841a4219210a,0x24209210a908648452421d210c,0x24205210890824842a4221210e,0x24201210290814842242252110,0x241fd211e90804840a42292112,0x242012104907f4847a422d2114,0x241fd212890804841242312116,0x241f92110907f484a242352118,0x241fd212a907e484424239211a,0x241f92116907f484aa423d211c,0x241f5210e907e4845a4241211e,0x241f92118907d4843a42452120,0x241f12126907e4846242492122,0x241f9211c907c4849a424d2124,0x241f52120907e4847242512126,0x241f9211a907d4848242552128,0x241fd2130907e4846a4259212a,0x241f939f6907f484c2425d212c,
  0x241fd2968907e4e7da4261212e]

def f222x24 : List Frame := List.map decodeFrame [0x241f939fc907f4a5a242652130,0x241fd296a907e4e7f242692132,0x241f93a02907f4a5aa426d2134,0x241fd296c907e4e80a42712136,0x241f93a08907f4a5b242752138,0x241fd296e907e4e8224279213a,0x241f93a0e907f4a5ba427d213c,0x241fd2970907e4e83a4281213e,0x241f93a14907f4a5c242852140,0x241fd2972907e4e85242892142,0x241f93a1a907f4a5ca428d2144,0x241fd2974907e4e86a42912146,0x241faba20907f6a5d442962149,0x241fda976907eae884429a214b,0x241f9462c907f4b5da529d294c,0x241fd2d78907e518b252a1294e,0x241f94632907f4b5e252a52950,0x241fd2d7a907e518ca52a92952,0x241f9463e907f4b5ea52ad2954,0x241fd2d7c907e518fa52b12956,0x241f94646907f4b5f252b52958,0x241fd2d7e907e5191a52b9295a,0x241f9464c907f4b5fa52bd295c,
  0x241fd2d80907e5193252c1295e]

def f222x48 : List Frame := List.map decodeFrame [0x241f94652907f4b60252c52960,0x241fd2d82907e5194a52c92962,0x241f94658907f4b60a52cd2964,0x241fd2d84907e5196252d12966,0x241f9465e907f4b61252d52968,0x241fd2d86907e5197a52d9296a,0x241f94664907f4b61a52dd296c,0x241fd2d88907e5199252e1296e,0x241f9466a907f4b62252e52970,0x241fd2d8a907e519aa52e92972,0x241f94670907f4b62a52ed2974,0x241fd2d8c907e519c252f12976,0x241f94676907f4b63252f52978,0x241fd2d8e907e519da52f9297a,0x241f9467c907f4b63a52fd297c,0x241fd2d90907e519f25301297e,0x241f94682907f4b64253052980,0x241fd2d92907e51a0a53092982,0x241fac688907f6b64c530e2985,0x241fdad94907eb1a2453122987,0x241f9528e907f4c65263153188,0x241f552a2907e54a3a6319318a,0x241f152b4907d54a8a631d318c,
  0x241ed52b0907c54ad26321318e]

def f222x72 : List Frame := List.map decodeFrame [0x2316939ec907b54ac263253190,0x241f152b68c5a4e7b263293192,0x241f95290907c54ada632d3194,0x241fd3198907e54a4263313196,0x241f95296907f4c66263353198,0x241fd319a907e54a5a6339319a,0x241f9529e907f4c66a633d319c,0x241fd319e907e54a7a6341319e,0x241f952a8907f4c67a634531a0,0x241fd31a0907e54aa2634931a2,0x2420152bc907f4c682634d31a4,0x241fd319c908054af2635131a6,0x2420152ba907f4c672635531a8,0x241fd3196908054aea635931aa,0x2420152b8907f4c65a635d31ac,0x241fd2966908054ae2636131ae,0x2420152b2907f4a59a636531b0,0x241fd2964908054aca636931b2,0x2420152aa907f4a592636d31b4,0x241fd2962908054aaa637131b6,0x2420152a0907f4a58a637531b8,0x241fd2960908054a82637931ba,0x242015294907f4a582637d31bc,
  0x241fd295e908054a52638131be]

def f222x96 : List Frame := List.map decodeFrame [0x24202c686907f69578738439c1,0x241fda55c9080b1a18738839c3,0x242014674907f49572738d39c4,0x241fd255a9080519d2739139c6,0x24201466e907f4956a739539c8,0x241fd25589080519ba739939ca,0x242014668907f49562739d39cc,0x241fd25569080519a273a139ce,0x242014662907f4955a73a539d0,0x241fd255490805198a73a939d2,0x24201465c907f4955273ad39d4,0x241fd255290805197273b139d6,0x242014656907f4954a73b539d8,0x241fd255090805195a73b939da,0x242014650907f4954273bd39dc,0x241fd254e90805194273c139de,0x24201464a907f4953a73c539e0,0x241fd254c90805192a73c939e2,0x242014644907f4953273cd39e4,0x241fd254a90805191273d139e6,0x24201463c907f4952a73d539e8,0x241fd25489080518f273d939ea,0x242014636907f4952273dd39ec,
  0x241fd25469080518da73e139ee]

def f222x120 : List Frame := List.map decodeFrame [0x242014630907f4951a73e539f0,0x241fd25449080518c273e939f2,0x24201462a907f4951273ed39f4,0x241fd25429080518aa73f139f6,0x242014624907f4950a73f539f8,0x241fd254090805189273f939fa,0x24202ba1e907f6850083fc41fd,0x241fda13e9080ae878840041ff,0x242013a18907f484fa84054200,0x241fd213c90804e86284094202,0x242013a12907f484f2840d4204,0x241fd213a90804e84a84114206,0x242013a0c907f484ea84154208,0x241fd213890804e8328419420a,0x242013a06907f484e2841d420c,0x241fd213690804e81a8421420e,0x242013a00907f484da84254210,0x241fd213490804e80284294212,0x2420139fa907f484d2842d4214,0x241fd213290804e7ea84314216,0x2420139f0907f484ca84354218,0x2420535b490804e7c28439421a,0x2420139f490814d6d2843d421c,
  0x2420535b690804e7d28441421e]

def f222x144 : List Frame := List.map decodeFrame [0x24201462290814d6da84454220,0x2420535b890805188a84494222,0x24201462690814d6e2844d4224,0x2420535be90805189a84514226,0x24201463490814d6fa84554228,0x2420539da9080518d28459422a,0x24201463890814e76a845d422c,0x2420539e09080518e28461422e,0x24201464090814e78284654230,0x2420539e490805190284694232,0x24201467a90814e792846d4234,0x2420539e69080519ea84714236,0x24201468090814e79a84754238,0x2420539e8908051a028479423a,0x24201529890814e7a2847d423c,0x2420539ea908054a628481423e,0x2420952a490814e7aa84854240,0x2420539e2908254a9284894242,0x24209529a90814e78a848d4244,0x2420539de908254a6a84914246,0x24209529290814e77a84954248,0x2420539dc908254a4a8499424a,0x24209528c90814e772849d424c,
  0x2421152ae908254a3284a1424e]

def f222x168 : List Frame := List.map decodeFrame [0x2421552a6908454aba84a54250,0x263212112908554a9a84a94252,0x2421152ac98c84844a84ad4254,0x2420d529c908454ab284b14256,0x24209528a908354a7284b54258,0x2420539d8908254a2a84b9425a,0x2420ac68490816d76094bc4a5d,0x24205b5d69082b1a1094c04a5f,0x24209467e90814d75a94c54a60,0x2420535d49082519fa94c94a62,0x24209467890814d75294cd4a64,0x2420535d29082519e294d14a66,0x24209467290814d74a94d54a68,0x2420535d09082519ca94d94a6a,0x24209466c90814d74294dd4a6c,0x2420535ce9082519b294e14a6e,0x24209466690814d73a94e54a70,0x2420535cc90825199a94e94a72,0x24209466090814d73294ed4a74,0x2420535ca90825198294f14a76,0x24209465a90814d72a94f54a78,0x2420535c890825196a94f94a7a,0x24209465490814d72294fd4a7c,
  0x2420535c690825195295014a7e]

def f222x192 : List Frame := List.map decodeFrame [0x24209464e90814d71a95054a80,0x2420535c490825193a95094a82,0x24209464890814d712950d4a84,0x2420535c290825192295114a86,0x24209464290814d70a95154a88,0x2420535c090825190a95194a8a,0x24209463a90814d702951d4a8c,0x2420535bc9082518ea95214a8e,0x24209462e90814d6f295254a90,0x2420535ba9082518ba95294a92,0x24209462890814d6ea952d4a94,0x2420535b29082518a295314a96,0x2420aba1c90816c6c8a5345299,0x24205b1b09082ae870a538529b,0x242093a1690814c6c2a53d529c,0x2420531ae90824e85aa541529e,0x242093a1090814c6baa54552a0,0x2420531ac90824e842a54952a2,0x242093a0a90814c6b2a54d52a4,0x2420531aa90824e82aa55152a6,0x242093a0490814c6aaa55552a8,0x2420531a890824e812a55952aa,0x2420939fe90814c6a2a55d52ac,
  0x2420531a690824e7faa56152ae]

def f222x216 : List Frame := List.map decodeFrame [0x2420939f890814c69aa56552b0,0x2420531a490824e7e2a56952b2,0x2420939f290814c692a56d52b4,0x2420531a290824e7caa57152b6,0x2420139ee90814c68aa57552b8,
  0x241fd212e90804e7ba420152ba]

def f222 : List Frame := f222x0 ++ f222x24 ++ f222x48 ++ f222x72 ++ f222x96 ++ f222x120 ++ f222x144 ++ f222x168 ++ f222x192 ++ f222x216

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check222 : Whole 26 f222 := by
  change Whole 26 (f222.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 6
  · decide +kernel
  apply joinAt 30 6
  · decide +kernel
  apply joinAt 36 4
  · decide +kernel
  apply joinAt 40 7
  · decide +kernel
  apply joinAt 47 7
  · decide +kernel
  apply joinAt 54 8
  · decide +kernel
  apply joinAt 62 5
  · decide +kernel
  apply joinAt 67 7
  · decide +kernel
  apply joinAt 74 9
  · decide +kernel
  apply joinAt 83 10
  · decide +kernel
  apply joinAt 93 7
  · decide +kernel
  apply joinAt 100 11
  · decide +kernel
  apply joinAt 111 12
  · decide +kernel
  apply joinAt 123 11
  · decide +kernel
  apply joinAt 134 16
  · decide +kernel
  apply joinAt 150 21
  · decide +kernel
  apply joinAt 171 33
  · decide +kernel
  apply joinAt 204 18
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family222 (k : ℕ) (hg : 26≤k) : RookTable.Good (222+12*k) := by
  refine realize check222 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel

def f216x0 : List Frame := List.map decodeFrame [0x242012120907f484ba42052100,0x241fd212c90804848242092102,0x242012110907f484b2420d2104,0x241fd212a90804844242112106,0x24201210a907f484aa42152108,0x241fd212890804842a4219210a,0x242012104907f484a2421d210c,0x2420521069080484124221210e,0x24219211290814841a42252110,0x24209210890864844a42292112,0x242012102908248422422d2114,0x241fd212490804840a42312116,0x241f92116907f4849242352118,0x241fd2126907e4845a4239211a,0x241f9211a907f4849a423d211c,0x241f92118907e4846a4241211e,0x241f1210e907e4846242452120,0x241f52114907c4843a42492122,0x241f9211c907d48452424d2124,0x241f52122907e4847242512126,0x241f9211e907d4848a42552128,0x241fd2130907e4847a4259212a,0x241f939ec907f484c2425d212c,
  0x241fd2964907e4e7b24261212e]

def f216x24 : List Frame := List.map decodeFrame [0x241f939f6907f4a59242652130,0x241fd2966907e4e7da42692132,0x241f939fc907f4a59a426d2134,0x241fd2968907e4e7f242712136,0x241f93a02907f4a5a242752138,0x241fd296a907e4e80a4279213a,0x241f93a08907f4a5aa427d213c,0x241fd296c907e4e8224281213e,0x241faba0e907f6a5b442862141,0x241fda96e907eae83c428a2143,0x241f9461a907f4b5ba528d2944,0x241fd2d70907e5186a52912946,0x241f94620907f4b5c252952948,0x241fd2d72907e518825299294a,0x241f94628907f4b5ca529d294c,0x241fd2d74907e518a252a1294e,0x241f9462e907f4b5d252a52950,0x241fd2d76907e518ba52a92952,0x241f94636907f4b5da52ad2954,0x241fd2d78907e518da52b12956,0x241f9463c907f4b5e252b52958,0x241fd2d7a907e518f252b9295a,0x241f94642907f4b5ea52bd295c,
  0x241fd2d7c907e5190a52c1295e]

def f216x48 : List Frame := List.map decodeFrame [0x241f94648907f4b5f252c52960,0x241fd2d7e907e5192252c92962,0x241f9464e907f4b5fa52cd2964,0x241fd2d80907e5193a52d12966,0x241f94654907f4b60252d52968,0x241fd2d82907e5195252d9296a,0x241f9465a907f4b60a52dd296c,0x241fd2d84907e5196a52e1296e,0x241f94660907f4b61252e52970,0x241fd2d86907e5198252e92972,0x241f94666907f4b61a52ed2974,0x241fd2d88907e5199a52f12976,0x241f9466c907f4b62252f52978,0x241fd2d8a907e519b252f9297a,0x241f94672907f4b62a52fd297c,0x241fd2d8c907e519ca5301297e,0x241fac67a907f6b63453062981,0x241fdad8e907eb19ec530a2983,0x241f95280907f4c63a630d3184,0x241f55298907e54a0263113186,0x241f152ae907d54a6263153188,0x241ed52aa907c54aba6319318a,0x2316939e6907b54aaa631d318c,
  0x241f152b08c5a4e79a6321318e]

def f216x72 : List Frame := List.map decodeFrame [0x241f95282907c54ac263253190,0x241fd3192907e54a0a63293192,0x241f9528a907f4c64a632d3194,0x241fd3194907e54a2a63313196,0x241f95290907f4c65263353198,0x241fd3196907e54a426339319a,0x241f9529a907f4c65a633d319c,0x241fd3198907e54a6a6341319e,0x241f952a2907f4c662634531a0,0x241fd319a907e54a8a634931a2,0x2420152ac907f4c66a634d31a4,0x241fd3190908054ab2635131a6,0x2420152a4907f4c642635531a8,0x241fd2962908054a92635931aa,0x24201529c907f4a58a635d31ac,0x241fd2960908054a72636131ae,0x242015294907f4a582636531b0,0x241fd295e908054a52636931b2,0x24201528e907f4a57a636d31b4,0x241fd295c908054a3a637131b6,0x242015284907f4a572637531b8,0x241fd295a908054a12637931ba,0x24202c678907f69568737c39bd,
  0x241fda5589080b19e0738039bf]

def f216x96 : List Frame := List.map decodeFrame [0x242014670907f49562738539c0,0x241fd25569080519c2738939c2,0x242014664907f4955a738d39c4,0x241fd2554908051992739139c6,0x24201465e907f49552739539c8,0x241fd255290805197a739939ca,0x242014658907f4954a739d39cc,0x241fd255090805196273a139ce,0x242014652907f4954273a539d0,0x241fd254e90805194a73a939d2,0x24201464c907f4953a73ad39d4,0x241fd254c90805193273b139d6,0x242014646907f4953273b539d8,0x241fd254a90805191a73b939da,0x242014640907f4952a73bd39dc,0x241fd254890805190273c139de,0x24201463a907f4952273c539e0,0x241fd25469080518ea73c939e2,0x242014634907f4951a73cd39e4,0x241fd25449080518d273d139e6,0x24201462c907f4951273d539e8,0x241fd25429080518b273d939ea,0x242014626907f4950a73dd39ec,
  0x241fd254090805189a73e139ee]

def f216x120 : List Frame := List.map decodeFrame [0x24201461e907f4950273e539f0,0x241fd253e90805187a73e939f2,0x242014618907f494fa73ed39f4,0x241fd253c90805186273f139f6,0x242014612907f494f273f539f8,0x241fd253a90805184a73f939fa,0x24202ba0c907f684e883fc41fd,0x241fda1389080ae830840041ff,0x242013a06907f484e284054200,0x241fd213690804e81a84094202,0x242013a00907f484da840d4204,0x241fd213490804e80284114206,0x2420139fa907f484d284154208,0x241fd213290804e7ea8419420a,0x2420139f0907f484ca841d420c,0x2420535ac90804e7c28421420e,0x2420139f490814d6b284254210,0x2420535ae90804e7d284294212,0x24201461090814d6ba842d4214,0x2420535b090805184284314216,0x24201461490814d6c284354218,0x2420539d29080518528439421a,0x24201462290814e74a843d421c,
  0x2420539d890805188a8441421e]

def f216x144 : List Frame := List.map decodeFrame [0x24201463090814e76284454220,0x2420539da9080518c284494222,0x24201466a90814e76a844d4224,0x2420539dc9080519aa84514226,0x24201467490814e77284554228,0x2420539e09080519d28459422a,0x24201528890814e782845d422c,0x2420539e4908054a228461422e,0x24209529e90814e79284654230,0x2420539e2908254a7a84694232,0x24209529690814e78a846d4234,0x2420539de908254a5a84714236,0x24209528c90814e77a84754238,0x2420539d6908254a328479423a,0x24209528690814e75a847d423c,0x2420539d4908254a1a8481423e,0x24209527e90814e75284854240,0x2421152a89082549fa84894242,0x2421552a0908454aa2848d4244,0x26321210c908554a8284914246,0x2421152a698c84843284954248,0x2420d5292908454a9a8499424a,0x24209527c908354a4a849d424c,
  0x2420539d09082549f284a1424e]

def f216x168 : List Frame := List.map decodeFrame [0x2420ac67690816d74094a44a51,0x24205b5ce9082b19d894a84a53,0x24209466e90814d73a94ad4a54,0x2420535cc9082519ba94b14a56,0x24209466890814d73294b54a58,0x2420535ca9082519a294b94a5a,0x24209466290814d72a94bd4a5c,0x2420535c890825198a94c14a5e,0x24209465c90814d72294c54a60,0x2420535c690825197294c94a62,0x24209465690814d71a94cd4a64,0x2420535c490825195a94d14a66,0x24209465090814d71294d54a68,0x2420535c290825194294d94a6a,0x24209464a90814d70a94dd4a6c,0x2420535c090825192a94e14a6e,0x24209464490814d70294e54a70,0x2420535be90825191294e94a72,0x24209463e90814d6fa94ed4a74,0x2420535bc9082518fa94f14a76,0x24209463890814d6f294f54a78,0x2420535ba9082518e294f94a7a,0x24209463290814d6ea94fd4a7c,
  0x2420535b89082518ca95014a7e]

def f216x192 : List Frame := List.map decodeFrame [0x24209462a90814d6e295054a80,0x2420535b69082518aa95094a82,0x24209462490814d6da950d4a84,0x2420535b490825189295114a86,0x24209461c90814d6d295154a88,0x2420535b290825187295194a8a,0x24209461690814d6ca951d4a8c,0x2420535aa90825185a95214a8e,0x2420aba0a90816c6a8a5245291,0x24205b1a89082ae828a5285293,0x242093a0490814c6a2a52d5294,0x2420531a690824e812a5315296,0x2420939fe90814c69aa5355298,0x2420531a490824e7faa539529a,0x2420939f890814c692a53d529c,0x2420531a290824e7e2a541529e,0x2420939f290814c68aa54552a0,0x2420531a090824e7caa54952a2,0x2420939e890814c682a54d52a4,0x24205319c90824e7a2a55152a6,0x2420139ea90814c672a55552a8,0x24205319e90804e7aaa55952aa,0x2420139ee90814c67aa55d52ac,
  0x241fd212e90804e7ba420152ae]

def f216 : List Frame := f216x0 ++ f216x24 ++ f216x48 ++ f216x72 ++ f216x96 ++ f216x120 ++ f216x144 ++ f216x168 ++ f216x192

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem check216 : Whole 29 f216 := by
  change Whole 29 (f216.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 7
  · decide +kernel
  apply joinAt 31 4
  · decide +kernel
  apply joinAt 35 7
  · decide +kernel
  apply joinAt 42 7
  · decide +kernel
  apply joinAt 49 8
  · decide +kernel
  apply joinAt 57 7
  · decide +kernel
  apply joinAt 64 5
  · decide +kernel
  apply joinAt 69 9
  · decide +kernel
  apply joinAt 78 10
  · decide +kernel
  apply joinAt 88 7
  · decide +kernel
  apply joinAt 95 9
  · decide +kernel
  apply joinAt 104 12
  · decide +kernel
  apply joinAt 116 11
  · decide +kernel
  apply joinAt 127 14
  · decide +kernel
  apply joinAt 141 20
  · decide +kernel
  apply joinAt 161 29
  · decide +kernel
  apply joinAt 190 26
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem family216 (k : ℕ) (hg : 29≤k) : RookTable.Good (216+12*k) := by
  refine realize check216 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel


theorem lastSeries (n : ℕ) (h : (n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) : RookTable.Good n := by
  rcases h with h|h
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 26≤k ∧ n=222+12*k := ⟨(n-222)/12,by omega⟩
    rw [e]
    exact family222 k g
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 29≤k ∧ n=216+12*k := ⟨(n-216)/12,by omega⟩
    rw [e]
    exact family216 k g


end Strip

theorem part221 : Poly22.H1 := by
  intro n h
  exact Strip.evenSeries n h

theorem part222 : Poly22.H2 := by
  intro n h
  exact Strip.oddSeries n h

theorem part2231 : Poly223.H1 := by
  intro n h
  exact Strip.oneSeries n h

theorem part22321 : Poly2232.H1 := by
  intro n h
  exact Strip.shortSeries n h

theorem part22322 : Poly2232.H2 := by
  intro n h
  exact Strip.secondSeries n h

theorem part22323 : Poly2232.H3 := by
  intro n h
  exact Strip.lastSeries n h

theorem OMA.solution : type_of% @OMA.S_oeis_a288247.main :=
  (Poly.main part1 (Poly2.main part21 (Poly22.main part221 part222 (Poly223.main part2231 (Poly2232.main part22321 part22322 part22323 (Poly22324.main part223241 part223242 part223243 (Poly223244.main part2232441 part2232442 part2232443 (Poly2232444.main part22324441 part22324442 part22324443 (Poly22324444.main part223244441 part223244442)))))))))
