import OMAStatements.S_mo_137884_c2

open OMA.S_mo_137884_c2
open scoped InnerProductSpace RealInnerProductSpace Pointwise
open Module

noncomputable section

namespace Prism137884

abbrev Form := E3 →L[ℝ] ℝ
abbrev proj (v : E3) := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto

-- 三个支撑泛函及沿着三条棱的相邻顶点。
structure Corner (S : Set E3) (x : E3) where
  f : Fin 3 → Form
  y : Fin 3 → E3
  mem : x ∈ S
  next_mem : ∀ i, y i ∈ S
  bound : ∀ i, ∀ z ∈ S, f i z ≤ f i x
  diag : ∀ i, 0 < f i (x - y i)
  off : ∀ i j, i ≠ j → f i (x - y j) = 0

namespace Corner

variable {S : Set E3} {x : E3} (C : Corner S x)

def coord : E3 →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun i => (C.f i).toLinearMap

def liftVec (w : Fin 3 → ℝ) : E3 :=
  ∑ i, (w i / C.f i (x - C.y i)) • (x - C.y i)

lemma coord_lift (w : Fin 3 → ℝ) : C.coord (C.liftVec w) = w := by
  funext i
  change C.f i (∑ j, (w j / C.f j (x - C.y j)) • (x - C.y j)) = w i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (C.diag i).ne']
  · intro j _ hji
    rw [map_smul, C.off i j hji.symm, smul_zero]
  · simp

lemma inj : Function.Injective C.coord := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
  · exact fun w => ⟨C.liftVec w, C.coord_lift w⟩
  · simp [E3, finrank_euclideanSpace]

lemma resolve (z : E3) :
    ∑ i, (C.f i z / C.f i (x - C.y i)) • (x - C.y i) = z :=
  C.inj (C.coord_lift (C.coord z))

include C

lemma full : (interior (convexHull ℝ S)).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  apply top_unique
  intro z _
  rw [← C.resolve z]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ C.mem (C.next_mem i))

lemma bound_hull (i : Fin 3) {z : E3} (hz : z ∈ convexHull ℝ S) : C.f i z ≤ C.f i x :=
  convexHull_min (s := S) (t := {w | C.f i w ≤ C.f i x}) (C.bound i)
    (convex_halfSpace_le (C.f i).isLinear _) hz

lemma mem_hull : x ∈ convexHull ℝ S := subset_convexHull ℝ S C.mem

lemma face_span (i : Fin 3) :
    vectorSpan ℝ ((C.f i).toExposed (convexHull ℝ S)) = (C.f i).toLinearMap.ker := by
  apply le_antisymm
  · rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change C.f i (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)
  · intro z hz
    change C.f i z = 0 at hz
    rw [← C.resolve z]
    apply Submodule.sum_mem
    intro j _
    by_cases hij : i = j
    · subst j
      rw [hz, zero_div, zero_smul]
      exact Submodule.zero_mem _
    apply Submodule.smul_mem
    have eq := C.off i j hij
    rw [map_sub, sub_eq_zero] at eq
    exact vsub_mem_vectorSpan ℝ ⟨C.mem_hull, fun _ h => C.bound_hull i h⟩
      ⟨subset_convexHull ℝ S (C.next_mem j), fun _ h => (C.bound_hull i h).trans_eq eq⟩

lemma ne_zero {v : E3} (hv : ¬ ParallelToFace (convexHull ℝ S) v) (i : Fin 3) :
    C.f i v ≠ 0 := by
  intro he
  apply hv
  refine ⟨(C.f i).toExposed (convexHull ℝ S), ⟨ContinuousLinearMap.toExposed.isExposed, ?_⟩, ?_⟩
  · rw [C.face_span]
    have sur : Function.Surjective (C.f i).toLinearMap := by
      intro a
      exact ⟨C.liftVec (fun _ => a), congrFun (C.coord_lift (fun _ => a)) i⟩
    have e := (C.f i).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_self, finrank_euclideanSpace_fin] at e
    omega
  · rw [C.face_span]
    exact he

end Corner

lemma same_proj {v x z : E3} (e : proj v z = proj v x) : ∃ t : ℝ, t • v = z - x := by
  have h : proj v (z - x) = 0 := by rw [map_sub, e, sub_self]
  unfold proj at h
  rwa [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
    Submodule.mem_span_singleton] at h

namespace Corner
variable {S : Set E3} {x : E3} (C : Corner S x) {v : E3}

def Mixed (v : E3) : Prop :=
  (∃ i, 0 < C.f i v) ∧ (∃ i, C.f i v < 0)

lemma rigid (hm : C.Mixed v) {z : E3} (hz : z ∈ convexHull ℝ S)
    (e : proj v z = proj v x) : z = x := by
  obtain ⟨t, ht⟩ := same_proj e
  have h (i : Fin 3) : t * C.f i v ≤ 0 := by
    rw [← smul_eq_mul, ← map_smul, ht, map_sub]
    exact sub_nonpos.mpr (C.bound_hull i hz)
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hm
  rcases lt_trichotomy t 0 with hn | he | hp
  · exact False.elim ((h j).not_gt (mul_pos_of_neg_of_neg hn hj))
  · rw [he, zero_smul] at ht
    exact sub_eq_zero.mp ht.symm
  · exact False.elim ((h i).not_gt (mul_pos hp hi))

lemma extreme (hm : C.Mixed v) :
    proj v x ∈ (shadow (convexHull ℝ S) v).extremePoints ℝ := by
  refine ⟨⟨x, C.mem_hull, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
  have h : a • z + b • w = x := by
    apply C.rigid hm ((convex_convexHull ℝ S) hz hw ha.le hb.le hab)
    rw [map_add, map_smul, map_smul]
    exact he
  suffices z = x by rw [this]
  apply C.inj
  funext i
  change C.f i z = C.f i x
  apply le_antisymm (C.bound_hull i hz)
  by_contra! lt
  have eq := congrArg (C.f i) h
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at eq
  have strict := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt ha)
    (mul_le_mul_of_nonneg_left (C.bound_hull i hw) hb.le)
  rw [eq, ← add_mul, hab, one_mul] at strict
  exact lt_irrefl _ strict

lemma next_ne (hv : ¬ ParallelToFace (convexHull ℝ S) v) (i : Fin 3) :
    proj v (C.y i) ≠ proj v x := by
  intro he
  obtain ⟨t, ht⟩ := same_proj he.symm
  obtain ⟨j, hj⟩ := exists_ne i
  have eq := C.off j i hj
  rw [← ht, map_smul, smul_eq_mul] at eq
  have h0 := (mul_eq_zero.mp eq).resolve_right (C.ne_zero hv j)
  rw [h0, zero_smul] at ht
  have d := C.diag i
  rw [← ht, map_zero] at d
  exact lt_irrefl _ d

-- 若沿投影直线的一个方向使三个泛函都增大，则原顶点的像
-- 是三个相邻顶点的像的凸组合，不可能是极点。
lemma no_positive (hv : ¬ ParallelToFace (convexHull ℝ S) v)
    (he : proj v x ∈ (shadow (convexHull ℝ S) v).extremePoints ℝ)
    (u : E3) (hu : proj v u = 0) (hp : ∀ i, 0 < C.f i u) : False := by
  let a := fun i => C.f i u / C.f i (x - C.y i)
  let A := ∑ i, a i
  have ha (i) : 0 < a i := div_pos (hp i) (C.diag i)
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have eq : ∑ i, a i • (proj v x - proj v (C.y i)) = 0 := by
    have e := congrArg (proj v) (C.resolve u)
    rw [hu, map_sum] at e
    simpa only [a, map_smul, map_sub] using e
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_zero] at eq
  let t := fun i => A⁻¹ * a i
  have ht : ∑ i, t i = 1 := by
    unfold t
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hA.ne'
  have hx : ∑ i, t i • proj v (C.y i) = proj v x := by
    simp only [t, mul_smul, ← Finset.smul_sum, ← eq]
    exact inv_smul_smul₀ hA.ne' _
  have hc : Convex ℝ (shadow (convexHull ℝ S) v) :=
    (convex_convexHull ℝ S).linear_image (proj v).toLinearMap
  have hs := (hc.mem_extremePoints_iff_convex_sdiff.mp he).2
  have hy (i : Fin 3) (_ : i ∈ Finset.univ) :
      proj v (C.y i) ∈ shadow (convexHull ℝ S) v \ {proj v x} :=
    ⟨⟨C.y i, subset_convexHull ℝ S (C.next_mem i), rfl⟩, C.next_ne hv i⟩
  have h := hs.sum_mem (fun i _ => (mul_pos (inv_pos.mpr hA) (ha i)).le) ht hy
  rw [hx] at h
  exact h.2 rfl

lemma mixed_of_extreme (hv : ¬ ParallelToFace (convexHull ℝ S) v)
    (he : proj v x ∈ (shadow (convexHull ℝ S) v).extremePoints ℝ) : C.Mixed v := by
  have h0 : proj v v = 0 := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero v
  constructor
  · by_contra! hn
    apply C.no_positive hv he (-v) (by rw [map_neg, h0, neg_zero])
    intro i
    rw [map_neg, neg_pos]
    exact lt_of_le_of_ne (hn i) (C.ne_zero hv i)
  · by_contra! hn
    exact C.no_positive hv he v h0 fun i => lt_of_le_of_ne (hn i) (C.ne_zero hv i).symm

end Corner

-- 底面取抛物线上的 m+1 个点，两个高度用 Bool 标记。
def pt (p : ℕ × Bool) : E3 :=
  !₂[(p.1 : ℝ), (p.1 : ℝ) ^ 2, if p.2 then (1 : ℝ) else 0]

lemma pt_inj : Function.Injective pt := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have h₀ := congrArg (fun z : E3 => z 0) h
  have h₂ := congrArg (fun z : E3 => z 2) h
  change (i : ℝ) = j at h₀
  have e : i = j := by exact_mod_cast h₀
  subst j
  cases b <;> cases c
  · rfl
  · change (0 : ℝ) = 1 at h₂
    norm_num at h₂
  · change (1 : ℝ) = 0 at h₂
    norm_num at h₂
  · rfl

def indices (m : ℕ) : Finset (ℕ × Bool) :=
  Finset.range (m+1) ×ˢ Finset.univ

@[simp] lemma mem_indices {m i : ℕ} {b : Bool} : (i,b) ∈ indices m ↔ i ≤ m := by
  simp [indices]

def verts (m : ℕ) := pt '' (indices m : Set (ℕ × Bool))

lemma pt_mem {m i : ℕ} (hi : i ≤ m) (b : Bool) : pt (i,b) ∈ verts m :=
  ⟨(i,b), mem_indices.mpr hi, rfl⟩

def edge (i : ℕ) : Form :=
  (2 * (i : ℝ) + 1) • EuclideanSpace.proj 0 - EuclideanSpace.proj 1

def cap (m : ℕ) : Form :=
  EuclideanSpace.proj 1 - (m : ℝ) • EuclideanSpace.proj 0

def level (b : Bool) : Form :=
  if b then EuclideanSpace.proj 2 else -EuclideanSpace.proj 2

lemma edge_eval (i : ℕ) (z : E3) : edge i z = (2 * (i : ℝ) + 1) * z 0 - z 1 := rfl
lemma cap_eval (m : ℕ) (z : E3) : cap m z = z 1 - (m : ℝ) * z 0 := rfl

def Side (m i k : ℕ) (L : Form) : Prop :=
  ∀ j, j ≤ m → ∀ b c : Bool, L (pt (j,b)) ≤ L (pt (i,c)) ∧
    (L (pt (j,b)) = L (pt (i,c)) ↔ j = i ∨ j = k)

lemma Side.flip {m i k : ℕ} {L : Form} (h : Side m i k L) (hk : k ≤ m) :
    Side m k i L := by
  intro j hj b c
  rw [(h k hk c c).2.mpr (Or.inr rfl), or_comm]
  exact h j hj b c

lemma edge_side (m i : ℕ) : Side m i (i+1) (edge i) := by
  intro j _ b c
  change (2 * (i : ℝ) + 1) * j - (j : ℝ)^2 ≤ (2 * (i : ℝ) + 1) * i - (i : ℝ)^2 ∧
    ((2 * (i : ℝ) + 1) * j - (j : ℝ)^2 = (2 * (i : ℝ) + 1) * i - (i : ℝ)^2 ↔
      j = i ∨ j = i+1)
  by_cases he : j = i ∨ j = i+1
  · rcases he with rfl | rfl
    · simp
    · push_cast
      exact ⟨le_of_eq (by ring), iff_of_true (by ring) (Or.inr rfl)⟩
  have hp : 0 < ((j : ℝ) - i) * ((j : ℝ) - (i+1)) := by
    rcases (show j < i ∨ i+1 < j by omega) with h | h
    · have lt : (j : ℝ) < i := by exact_mod_cast h
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have lt : (i : ℝ) + 1 < j := by exact_mod_cast h
      exact mul_pos (by linarith) (by linarith)
  exact ⟨by linarith, iff_of_false (by linarith) he⟩

lemma cap_side (m : ℕ) : Side m 0 m (cap m) := by
  intro j hj b c
  change (j : ℝ)^2 - (m : ℝ) * j ≤ (↑(0 : ℕ) : ℝ)^2 - (m : ℝ) * (↑(0 : ℕ) : ℝ) ∧
    ((j : ℝ)^2 - (m : ℝ) * j = (↑(0 : ℕ) : ℝ)^2 - (m : ℝ) * (↑(0 : ℕ) : ℝ) ↔ j = 0 ∨ j = m)
  rw [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  by_cases he : j = 0 ∨ j = m
  · rcases he with rfl | rfl <;> simp [pow_two]
  have lt : (j : ℝ) < m := by exact_mod_cast (show j < m by omega)
  have pos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h := mul_lt_mul_of_pos_right lt pos
  exact ⟨by linarith, iff_of_false (by linarith) he⟩

def prev (m i : ℕ) := if i = 0 then m else i-1
def nextIdx (m i : ℕ) := if i = m then 0 else i+1
def left (m i : ℕ) : Form := if i = 0 then cap m else edge (i-1)
def right (m i : ℕ) : Form := if i = m then cap m else edge i

lemma left_side {m i : ℕ} (hi : i ≤ m) : Side m i (prev m i) (left m i) := by
  cases i with
  | zero => simpa [prev, left] using cap_side m
  | succ i => simpa [prev, left] using (edge_side m i).flip hi

lemma right_side (m i : ℕ) : Side m i (nextIdx m i) (right m i) := by
  by_cases hi : i = m
  · subst i
    simpa [nextIdx, right] using (cap_side m).flip le_rfl
  · simpa [nextIdx, right, hi] using edge_side m i

lemma level_pt (i j : ℕ) (b c : Bool) :
    level b (pt (j,c)) ≤ level b (pt (i,b)) ∧
      (level b (pt (j,c)) = level b (pt (i,b)) ↔ c = b) := by
  have up (r : ℕ) (d : Bool) : level true (pt (r,d)) = if d then (1 : ℝ) else 0 := rfl
  have down (r : ℕ) (d : Bool) : level false (pt (r,d)) = -(if d then (1 : ℝ) else 0) := rfl
  cases b <;> cases c <;> norm_num [up, down]

def normals (m i : ℕ) (b : Bool) : Fin 3 → Form :=
  ![left m i, right m i, level b]

def corner {m i : ℕ} (hm : 2 ≤ m) (hi : i ≤ m) (b : Bool) :
    Corner (verts m) (pt (i,b)) := by
  have hp : prev m i ≤ m := by unfold prev; split <;> omega
  have hn : nextIdx m i ≤ m := by unfold nextIdx; split <;> omega
  have hnp : nextIdx m i ≠ i ∧ nextIdx m i ≠ prev m i := by
    unfold nextIdx prev
    split_ifs <;> omega
  have hpn : prev m i ≠ i ∧ prev m i ≠ nextIdx m i := by
    unfold nextIdx prev
    split_ifs <;> omega
  have hl := left_side hi
  have hr := right_side m i
  refine {
    f := normals m i b
    y := ![pt (nextIdx m i,b), pt (prev m i,b), pt (i,!b)]
    mem := pt_mem hi b
    next_mem := ?_
    bound := ?_
    diag := ?_
    off := ?_
  }
  · intro u
    fin_cases u
    · exact pt_mem hn b
    · exact pt_mem hp b
    · exact pt_mem hi (!b)
  · rintro u _ ⟨⟨j,c⟩, hj, rfl⟩
    have hj' : j ≤ m := mem_indices.mp hj
    fin_cases u
    · exact (hl j hj' c b).1
    · exact (hr j hj' c b).1
    · exact (level_pt i j b c).1
  · intro u
    rw [map_sub, sub_pos]
    fin_cases u
    · exact lt_of_le_of_ne (hl _ hn b b).1 (fun e =>
        (hl _ hn b b).2.mp e |>.elim hnp.1 hnp.2)
    · exact lt_of_le_of_ne (hr _ hp b b).1 (fun e =>
        (hr _ hp b b).2.mp e |>.elim hpn.1 hpn.2)
    · exact lt_of_le_of_ne (level_pt i i b (!b)).1 (fun e =>
        Bool.not_ne_self b ((level_pt i i b (!b)).2.mp e))
  · intro u w huw
    rw [map_sub, sub_eq_zero, eq_comm]
    fin_cases u <;> fin_cases w <;> try exact (huw rfl).elim
    · exact (hl _ hp b b).2.mpr (Or.inr rfl)
    · exact (hl _ hi (!b) b).2.mpr (Or.inl rfl)
    · exact (hr _ hn b b).2.mpr (Or.inr rfl)
    · exact (hr _ hi (!b) b).2.mpr (Or.inl rfl)
    · exact (level_pt i _ b b).2.mpr rfl
    · exact (level_pt i _ b b).2.mpr rfl

-- 可见性只取决于三个支撑泛函在投影方向上的符号。
def pos (a : ℝ) : Bool := decide (0 < a)

lemma pos_true {a : ℝ} : pos a = true ↔ 0 < a := decide_eq_true_iff

lemma pos_false {a : ℝ} (h : a ≠ 0) : pos a = false ↔ a < 0 := by
  simp only [pos, decide_eq_false_iff_not, not_lt]
  exact ⟨fun ha => lt_of_le_of_ne ha h, le_of_lt⟩

def mark (a b c : Bool) : Bool := (a || b || c) && (!a || !b || !c)

lemma mark_iff (a b c : Bool) :
    mark a b c = true ↔ (a = true ∨ b = true ∨ c = true) ∧
      (a = false ∨ b = false ∨ c = false) := by
  cases a <;> cases b <;> cases c <;> decide

lemma triple (p : Fin 3 → Prop) : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

lemma mark_corner {S : Set E3} {x v : E3} (C : Corner S x)
    (hv : ¬ ParallelToFace (convexHull ℝ S) v) :
    mark (pos (C.f 0 v)) (pos (C.f 1 v)) (pos (C.f 2 v)) = true ↔ C.Mixed v := by
  rw [mark_iff, Corner.Mixed, triple, triple, pos_true, pos_true, pos_true,
    pos_false (C.ne_zero hv 0), pos_false (C.ne_zero hv 1), pos_false (C.ne_zero hv 2)]

def lit (m : ℕ) (v : E3) (p : ℕ × Bool) : Bool :=
  mark (pos (left m p.1 v)) (pos (right m p.1 v)) (pos (level p.2 v))

def visible (m : ℕ) (v : E3) := (indices m).filter fun p => lit m v p = true

lemma marked {m i : ℕ} (hm : 2 ≤ m) (hi : i ≤ m) (b : Bool) {v : E3}
    (hv : ¬ ParallelToFace (convexHull ℝ (verts m)) v) :
    lit m v (i,b) = true ↔ (corner hm hi b).Mixed v :=
  mark_corner (corner hm hi b) hv

lemma vertex_count {m : ℕ} (hm : 2 ≤ m) {v : E3}
    (hv : ¬ ParallelToFace (convexHull ℝ (verts m)) v) :
    ((shadow (convexHull ℝ (verts m)) v).extremePoints ℝ).ncard = (visible m v).card := by
  let g := fun p => proj v (pt p)
  have heq : (shadow (convexHull ℝ (verts m)) v).extremePoints ℝ =
      g '' (visible m v : Set (ℕ × Bool)) := by
    apply Set.Subset.antisymm
    · intro z hz
      have he : z ∈ (convexHull ℝ (proj v '' verts m)).extremePoints ℝ := by
        change z ∈ (convexHull ℝ ((proj v).toLinearMap '' verts m)).extremePoints ℝ
        rw [← (proj v).toLinearMap.image_convexHull]
        exact hz
      obtain ⟨_, ⟨⟨i,b⟩, hi, rfl⟩, rfl⟩ := extremePoints_convexHull_subset he
      have hi' := mem_indices.mp hi
      exact ⟨(i,b), Finset.mem_filter.mpr ⟨hi, (marked hm hi' b hv).mpr
        ((corner hm hi' b).mixed_of_extreme hv hz)⟩, rfl⟩
    · rintro _ ⟨⟨i,b⟩, h, rfl⟩
      obtain ⟨hi, h⟩ := Finset.mem_filter.mp h
      have hi' := mem_indices.mp hi
      exact (corner hm hi' b).extreme ((marked hm hi' b hv).mp h)
  have hinj : Set.InjOn g (visible m v : Set (ℕ × Bool)) := by
    rintro ⟨i,b⟩ h ⟨j,c⟩ h' e
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp h
    have hi' := mem_indices.mp hi
    have hj := mem_indices.mp (Finset.mem_filter.mp h').1
    apply pt_inj
    exact ((corner hm hi' b).rigid ((marked hm hi' b hv).mp h)
      (subset_convexHull ℝ _ (pt_mem hj c)) e.symm).symm
  rw [heq, hinj.ncard_image, Set.ncard_coe_finset]

-- 一对上下顶点通常贡献一个极点，两侧符号相反时贡献两个。
def turn (a b : Bool) : ℕ := if a = b then 0 else 1

lemma pair_count (a b c : Bool) :
    (if mark a b c then 1 else 0) + (if mark a b (!c) then 1 else 0) = 1 + turn a b := by
  cases a <;> cases b <;> cases c <;> decide

lemma opposite {v : E3} (h : level true v ≠ 0) :
    pos (level false v) = !(pos (level true v)) := by
  change pos (-(v 2)) = !(pos (v 2))
  change v 2 ≠ 0 at h
  have flip (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  rw [Bool.eq_iff_iff, flip, pos_true, neg_pos, pos_false h]

lemma tally (m : ℕ) (v : E3) (h : level true v ≠ 0) :
    (visible m v).card = m + 1 +
      ∑ i ∈ Finset.range (m+1), turn (pos (left m i v)) (pos (right m i v)) := by
  unfold visible indices
  rw [Finset.card_filter, Finset.sum_product]
  calc
    _ = ∑ i ∈ Finset.range (m+1), (1 + turn (pos (left m i v)) (pos (right m i v))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      simp only [lit, opposite h]
      exact pair_count _ _ _
    _ = _ := by rw [Finset.sum_add_distrib]; simp

lemma turn_add (a b c : Bool) (h : a = c → a = b) :
    turn a b + turn b c = turn a c := by
  cases a <;> cases b <;> cases c <;> simp_all [turn]

lemma between_signs {a b c : ℝ} (h : a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a)
    (he : pos a = pos c) : pos a = pos b := by
  rw [Bool.eq_iff_iff, pos_true, pos_true] at he ⊢
  rcases h with ⟨ab, bc⟩ | ⟨cb, ba⟩
  · exact ⟨fun ha => ha.trans_le ab, fun hb => he.mpr (hb.trans_le bc)⟩
  · exact ⟨fun ha => (he.mp ha).trans_le cb, fun hb => hb.trans_le ba⟩

-- 抛物线链的边斜率单调，因而链上的符号至多变化一次。
lemma chain (v : E3) (n : ℕ) :
    ∑ i ∈ Finset.range n, turn (pos (edge i v)) (pos (edge (i+1) v)) =
      turn (pos (edge 0 v)) (pos (edge n v)) := by
  induction n with
  | zero => simp [turn]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    apply turn_add
    intro he
    refine between_signs ?_ he
    simp only [edge_eval, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    rcases le_total 0 (v 0) with h | h
    · left
      constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h]
    · right
      constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h]

lemma three_turns (a b c : Bool) (h : ¬(a = b ∧ b = c)) :
    turn a b + turn c a + turn b c = 2 := by
  cases a <;> cases b <;> cases c <;> simp_all [turn]

lemma closing (v : E3) (n : ℕ) (hc : cap (n+1) v ≠ 0) :
    ¬ (pos (edge 0 v) = pos (edge n v) ∧ pos (edge n v) = pos (cap (n+1) v)) := by
  rintro ⟨e, f⟩
  have eq : edge 0 v + edge n v + 2 * cap (n+1) v = 0 := by
    simp only [edge_eval, cap_eval, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    ring
  rcases lt_or_gt_of_ne hc with hn | hp
  · have h := (pos_false hc).mpr hn
    have ha : ¬ 0 < edge 0 v := by rw [← pos_true, e, f, h]; decide
    have hb : ¬ 0 < edge n v := by rw [← pos_true, f, h]; decide
    linarith
  · have h := pos_true.mpr hp
    have ha := pos_true.mp (e.trans (f.trans h))
    have hb := pos_true.mp (f.trans h)
    linarith

lemma turn_sum (v : E3) (n : ℕ) (hc : cap (n+1) v ≠ 0) :
    ∑ i ∈ Finset.range (n+1+1), turn (pos (left (n+1) i v)) (pos (right (n+1) i v)) = 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range n, turn (pos (left (n+1) (i+1) v))
      (pos (right (n+1) (i+1) v)) = turn (pos (edge 0 v)) (pos (edge n v)) := by
    rw [← chain v n]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≠ n := (Finset.mem_range.mp hi).ne
    simp [left, right, hin]
  rw [h]
  simpa [left, right] using three_turns _ _ _ (closing v n hc)

theorem prism (m : ℕ) (hm : 2 ≤ m) :
    IsEquiprojective (m+3) (convexHull ℝ (verts m)) := by
  have hi : 0 ≤ m := Nat.zero_le _
  let C := corner hm hi true
  constructor
  · exact ⟨⟨verts m, (indices m).finite_toSet.image pt, rfl⟩, C.full⟩
  intro v _ hv
  have hl : level true v ≠ 0 := C.ne_zero hv 2
  have hc : cap m v ≠ 0 := C.ne_zero hv 0
  rw [vertex_count hm hv, tally m v hl]
  cases m with
  | zero => omega
  | succ n => rw [turn_sum v n hc]

end Prism137884

theorem OMA.solution : type_of% @OMA.S_mo_137884_c2.main := by
  intro k hk
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 2 ≤ m ∧ k = m + 3 := ⟨k-3, by omega, by omega⟩
  exact ⟨_, Prism137884.prism m hm⟩
