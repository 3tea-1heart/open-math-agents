import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.LinearAlgebra.Unitriangular.Basic ===
section
section
noncomputable section
namespace OAI.LinearAlgebra
public structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0
namespace Unitriangular
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}
public instance : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩
@[simp] theorem diag_one_simp (u : Unitriangular n R) (i : Fin n) : u.toMatrix i i = 1 := u.diag_one i
theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl
 theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)
theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  apply Unitriangular.ext; intro i j
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']
public abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
public def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']
theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : ofUpper f i j = f ⟨(i, j), h⟩ :=
  dif_pos h
public def upperEquiv : Unitriangular n R ≃ (UpperIndex n → R) where
  toFun x ij := x ij.val.1 ij.val.2
  invFun := ofUpper
  left_inv _ := ext_lt (fun _ _ h => ofUpper_apply _ h)
  right_inv _ := funext (fun ij => ofUpper_apply _ ij.property)
@[simp] theorem upperEquiv_apply (x : Unitriangular n R) (ij) :
    upperEquiv x ij = x ij.val.1 ij.val.2 := rfl
public instance : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩
theorem one_apply (i j) : (1 : Unitriangular n R) i j = if i = j then 1 else 0 :=
  Matrix.one_apply
theorem one_apply_ne {i j} (h : i ≠ j) : (1 : Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h
theorem toMatrix_one : (1 : Unitriangular n R).toMatrix = 1 := rfl
public instance : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }
theorem toMatrix_mul (x y : Unitriangular n R) : (x * y).toMatrix = x.toMatrix * y.toMatrix := rfl
theorem mul_apply (x y : Unitriangular n R) (i j) :
    (x * y) i j = ∑ k, x i k * y k j := rfl
public instance : Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)
public instance : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩
public instance : Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩
public def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin
theorem actVec_apply (x : Unitriangular n R) (v) (i) :
    x.actVec v i = ∑ j, x i j * v j := rfl
@[simp] theorem actVec_one (v) : (1 : Unitriangular n R).actVec v = v := by
  simp [actVec, toMatrix_one]
@[simp] theorem actVec_mul (x y : Unitriangular n R) (v) :
    (x * y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec, toMatrix_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
public def leadingBlock (h : m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1 : Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x * y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this, mul_zero]
theorem leadingBlock_apply (h : m ≤ n) (x : Unitriangular n R) (i j) :
    leadingBlock h x i j = x (i.castLE h) (j.castLE h) := rfl
@[simp] theorem leadingBlock_self (x : Unitriangular n R) : leadingBlock (Nat.le_refl n) x = x := rfl
@[simp] theorem leadingBlock_leadingBlock (h : k ≤ m) (h' : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (leadingBlock h' x) = leadingBlock (h.trans h') x := rfl
theorem leadingBlock_succ_apply (x : Unitriangular (n + 1) R) (i j) :
    leadingBlock (Nat.le_succ n) x i j = x i.castSucc j.castSucc := rfl
section Column
public def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)
theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl
@[simp] theorem lastCol_one : (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne
theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
    (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol := by
  funext i
  rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
  rfl
theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z i j) h
public def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]
@[simp] theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]
@[simp] theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]
@[simp] theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  Unitriangular.ext fun _ _ => snoc_cast ..
@[simp] theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..
@[simp] theorem snoc_lastCol (x : Unitriangular (n + 1) R) :
    (leadingBlock (Nat.le_succ n) x).snoc x.lastCol = x :=
  ext_lastCol (leadingBlock_snoc ..) (lastCol_snoc ..)
theorem snoc_mul_snoc (x y : Unitriangular n R) (v w) :
    x.snoc v * y.snoc w = (x * y).snoc (x.actVec w + v) := by
  apply ext_lastCol <;> simp [lastCol_mul]
@[simp] theorem snoc_zero : (1 : Unitriangular n R).snoc 0 = 1 := by
  apply ext_lastCol <;> simp
theorem leadingBlock_surjective (h : m ≤ n) :
    Function.Surjective (leadingBlock h : Unitriangular n R → Unitriangular m R) := by
  induction n, h using Nat.le_induction with
  | base => exact fun x => ⟨x, rfl⟩
  | succ n h ih =>
    intro x
    obtain ⟨x, rfl⟩ := ih x
    exact ⟨x.snoc 0, by rw [← leadingBlock_leadingBlock h (Nat.le_succ n), leadingBlock_snoc]⟩
end Column
theorem exists_inv (x : Unitriangular n R) : ∃ y, y * x = 1 := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy]⟩
public instance : Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec
theorem lastCol_inv (x : Unitriangular (n + 1) R) :
    x⁻¹.lastCol = -(leadingBlock (Nat.le_succ n) x)⁻¹.actVec x.lastCol := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_inv, ← lastCol_mul, inv_mul_cancel, lastCol_one]
theorem snoc_inv (x : Unitriangular n R) (v) :
    (x.snoc v)⁻¹ = x⁻¹.snoc (-x⁻¹.actVec v) := by
  apply ext_lastCol <;> simp [lastCol_inv]
public def lastColumnHom : Multiplicative (Fin n → R) →* Unitriangular (n + 1) R where
  toFun v := (1 : Unitriangular n R).snoc v.toAdd
  map_one' := snoc_zero
  map_mul' v w := by rw [snoc_mul_snoc, one_mul, actVec_one, add_comm w.toAdd]; rfl
theorem lastColumnHom_apply (v : Multiplicative (Fin n → R)) :
    lastColumnHom v = (1 : Unitriangular n R).snoc v.toAdd := rfl
theorem lastColumnHom_mul (v) (x : Unitriangular (n + 1) R) :
    lastColumnHom v * x = (leadingBlock (Nat.le_succ n) x).snoc (x.lastCol + v.toAdd) := by
  apply ext_lastCol <;> simp [lastColumnHom_apply, lastCol_mul]
theorem lastColumnHom_injective : Function.Injective (lastColumnHom (n := n) (R := R)) := by
  intro v w e
  have := congrArg lastCol e
  rw [lastColumnHom_apply, lastColumnHom_apply, lastCol_snoc, lastCol_snoc] at this
  exact Multiplicative.toAdd.injective this
theorem lastColumnHom_range (x : Unitriangular (n + 1) R) :
    (∃ v, lastColumnHom v = x) ↔ leadingBlock (Nat.le_succ n) x = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact leadingBlock_snoc ..
  · intro h
    exact ⟨Multiplicative.ofAdd x.lastCol,
      (show (1 : Unitriangular n R).snoc x.lastCol = x by rw [← h, snoc_lastCol])⟩
theorem mul_lastColumnHom (x : Unitriangular (n + 1) R) (v) :
    x * lastColumnHom v = lastColumnHom
      (Multiplicative.ofAdd ((leadingBlock (Nat.le_succ n) x).actVec v.toAdd)) * x := by
  rw [lastColumnHom_mul]
  apply ext_lastCol
  · simp [lastColumnHom_apply]
  · rw [lastCol_mul, lastColumnHom_apply, lastCol_snoc, lastCol_snoc]
    exact add_comm _ _
section Map
public def map (f : R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
    below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply, mul_apply, map_sum, map_mul]
@[simp] theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    map f x i j = f (x i j) := rfl
@[simp] theorem map_id (x : Unitriangular n R) : map (RingHom.id R) x = x := rfl
theorem map_comp (g : S →+* T) (f : R →+* S) (x : Unitriangular n R) :
    map (g.comp f) x = map g (map f x) := rfl
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) :=
  fun _ _ e => ext fun i j => hf (congrArg (fun z : Unitriangular n S => z i j) e)
theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := by
  intro y
  choose u hu using fun ij => hf (upperEquiv y ij)
  refine ⟨ofUpper u, ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply u h, hu, upperEquiv_apply]
@[simp] theorem leadingBlock_map (f : R →+* S) (h : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (map f x) = map f (leadingBlock h x) := rfl
@[simp] theorem lastCol_map (f : R →+* S) (x : Unitriangular (n + 1) R) :
    (map f x).lastCol = f ∘ x.lastCol := rfl
@[simp] theorem map_snoc (f : R →+* S) (x : Unitriangular n R) (v) :
    map f (x.snoc v) = (map f x).snoc (f ∘ v) := by
  apply ext_lastCol <;> simp
theorem actVec_map (f : R →+* S) (x : Unitriangular n R) (v) :
    (map f x).actVec (f ∘ v) = f ∘ x.actVec v := by
  funext i
  simp [actVec_apply]
theorem upperEquiv_one : upperEquiv (1 : Unitriangular n R) = 0 :=
  _root_.funext fun i => one_apply_ne i.property.ne
theorem ofUpper_upperEquiv (g : Unitriangular n R) : ofUpper (upperEquiv g) = g :=
  upperEquiv.symm_apply_apply g
theorem ofUpper_zero : ofUpper (0 : UpperIndex n → R) = 1 := by
  rw [← upperEquiv_one, ofUpper_upperEquiv]
theorem map_ofUpper (φ : R →+* S) (x : UpperIndex n → R) :
    map φ (ofUpper x) = ofUpper (φ ∘ x) :=
  ext_lt fun _ _ hij => by simp [ofUpper_apply _ hij]
theorem upperEquiv_map (φ : R →+* S) (g : Unitriangular n R) :
    upperEquiv (map φ g) = φ ∘ upperEquiv g := rfl
theorem exists_map (f : R →+* S) {g : Unitriangular n S} (hg : ∀ i j, g i j ∈ Set.range f) :
    ∃ g₀ : Unitriangular n R, map f g₀ = g := by
  choose a ha using hg
  refine ⟨ofUpper (fun i => a i.val.1 i.val.2), ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply _ h]
  exact ha i j
variable {σ : Type*} [SetLike σ R] [SubringClass σ R]
theorem exists_subtype (s : σ) {g : Unitriangular n R} (hg : ∀ i j, g i j ∈ s) :
    ∃ g₀ : Unitriangular n s, map (SubringClass.subtype s) g₀ = g :=
  exists_map _ fun i j => ⟨⟨_, hg i j⟩, rfl⟩
end Map
section Scale
public def scale (a : R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _ * (1 : Unitriangular n R) i j = _
    rw [one_apply_ne h.ne, mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h, zero_mul, mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h', mul_zero]
    rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
      mul_mul_mul_comm]
theorem scale_apply (a : R) (x : Unitriangular n R) (i j) :
    scale a x i j = a ^ (j.val - i.val) * x i j := rfl
theorem scale_mul (a b : R) (x : Unitriangular n R) : scale (a * b) x = scale a (scale b x) :=
  Unitriangular.ext fun i j => by rw [scale_apply, scale_apply, scale_apply, mul_pow, mul_assoc]
@[simp] theorem scale_one (x : Unitriangular n R) : scale 1 x = x :=
  Unitriangular.ext fun i j => by rw [scale_apply, one_pow, one_mul]
@[simp] theorem scale_zero (x : Unitriangular n R) : scale 0 x = 1 :=
  ext_lt fun i j h => by
    rw [scale_apply, zero_pow (by omega : j.val - i.val ≠ 0), zero_mul, one_apply_ne h.ne]
theorem leadingBlock_scale (h : m ≤ n) (a : R) (x : Unitriangular n R) :
    leadingBlock h (scale a x) = scale a (leadingBlock h x) := rfl
theorem map_scale (f : R →+* S) (a : R) (x : Unitriangular n R) :
    map f (scale a x) = scale (f a) (map f x) :=
  Unitriangular.ext fun i j => by simp only [map_apply, scale_apply, map_mul, map_pow]
end Scale
section Block
public def blockDiagonal (x : Unitriangular m R) (y : Unitriangular n R) : Unitriangular (m + n) R where
  toMatrix := Matrix.of fun i j =>
    Fin.addCases
      (fun i => Fin.addCases (x i) (fun _ => 0) j)
      (fun i => Fin.addCases (fun _ => 0) (y i) j) i
  diag_one i := by induction i using Fin.addCases <;> simp
  below_diag_zero {i j} hij := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    · exact x.below_diag_zero hij
    · exact y.below_diag_zero (by simpa using hij)
variable (x : Unitriangular m R) (y : Unitriangular n R)
@[simp] theorem blockDiagonal_left_left (i j : Fin m) :
    blockDiagonal x y (i.castAdd n) (j.castAdd n) = x i j := by simp [blockDiagonal]
@[simp] theorem blockDiagonal_left_right (i : Fin m) (j : Fin n) :
    blockDiagonal x y (i.castAdd n) (j.natAdd m) = 0 := by simp [blockDiagonal]
@[simp] theorem blockDiagonal_right_left (i : Fin n) (j : Fin m) :
    blockDiagonal x y (i.natAdd m) (j.castAdd n) = 0 := by simp [blockDiagonal]
@[simp] theorem blockDiagonal_right_right (i j : Fin n) :
    blockDiagonal x y (i.natAdd m) (j.natAdd m) = y i j := by simp [blockDiagonal]
theorem blockDiagonal_mul (x' : Unitriangular m R) (y' : Unitriangular n R) :
    blockDiagonal (x * x') (y * y') = blockDiagonal x y * blockDiagonal x' y' := by
  apply Unitriangular.ext; intro i j
  rw [mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [mul_apply]
@[simp] theorem blockDiagonal_one : blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R) = 1 := by
  apply mul_left_cancel (a := blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R))
  rw [← blockDiagonal_mul, mul_one, mul_one, mul_one]
theorem map_blockDiagonal (f : R →+* S) : map f (blockDiagonal x y) = blockDiagonal (map f x) (map f y) := by
  apply Unitriangular.ext; intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
theorem blockDiagonal_inj {x x' : Unitriangular m R} {y y' : Unitriangular n R} :
    blockDiagonal x y = blockDiagonal x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨ext fun i j => ?_, ext fun i j => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← blockDiagonal_left_left x y i j, h, blockDiagonal_left_left]
  · rw [← blockDiagonal_right_right x y i j, h, blockDiagonal_right_right]
theorem leadingBlock_blockDiagonal : leadingBlock (Nat.le_add_right m n) (blockDiagonal x y) = x :=
  Unitriangular.ext fun i j => blockDiagonal_left_left x y i j
theorem leadingBlock_blockDiagonal_add (h : k ≤ n) :
    leadingBlock (Nat.add_le_add_left h m) (blockDiagonal x y) = blockDiagonal x (leadingBlock h y) := by
  have hl (i : Fin m) :
      (i.castAdd k).castLE (Nat.add_le_add_left h m) = i.castAdd n := rfl
  have hr (i : Fin k) :
      (i.natAdd m).castLE (Nat.add_le_add_left h m) = (i.castLE h).natAdd m := rfl
  apply Unitriangular.ext; intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingBlock_apply, hl, hr, blockDiagonal_left_left, blockDiagonal_left_right,
      blockDiagonal_right_left, blockDiagonal_right_right]
end Block
end Unitriangular
end OAI.LinearAlgebra
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem mat_inv_simp [DecidableEq m] (G : Coord m n K) : G.mat * G.inv = 1 := G.mat_inv
@[simp] theorem inv_mat_simp [DecidableEq n] (G : Coord m n K) : G.inv * G.mat = 1 := G.inv_mat
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Decode ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]
public def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Core ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
variable {ι κ τ G V B K : Type}
public def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)
public def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))
public def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h
public def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι
public def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailSplit ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
variable {I X Y F : Type} {n : ℕ}
public def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x
public def HasSplit [Field F] [Fintype X]
    (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Data ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open NumberField Filter
open Fintype (card)
open Real (exp log)
public structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) (Label : Type := Fin σ.N) extends LooseProbeData K σ Label where
  D : Type
  Minus : Type
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  R : Label → Fin σ.n → Matrix D D ℤ
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) : |(R i j y x : ℝ)| ≤ exp (σ.zeta * h i / (4 * σ.n))
namespace Data
public instance inst_OAI_NumberTheory_ABC_Cost_Data_finD_0 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → Fintype self.D := @OAI.NumberTheory.ABC.Cost.Data.finD
public instance inst_OAI_NumberTheory_ABC_Cost_Data_decD_1 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → DecidableEq self.D := @OAI.NumberTheory.ABC.Cost.Data.decD
public instance inst_OAI_NumberTheory_ABC_Cost_Data_inhD_2 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.Cost.Data K σ Label), Nonempty self.D := @OAI.NumberTheory.ABC.Cost.Data.inhD
public instance inst_OAI_NumberTheory_ABC_Cost_Data_finMinus_3 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → Fintype self.Minus := @OAI.NumberTheory.ABC.Cost.Data.finMinus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_decMinus_4 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → DecidableEq self.Minus := @OAI.NumberTheory.ABC.Cost.Data.decMinus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_inhMinus_5 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.Cost.Data K σ Label), Nonempty self.Minus := @OAI.NumberTheory.ABC.Cost.Data.inhMinus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_finPlus_6 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → Fintype self.Plus := @OAI.NumberTheory.ABC.Cost.Data.finPlus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_decPlus_7 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → DecidableEq self.Plus := @OAI.NumberTheory.ABC.Cost.Data.decPlus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_inhPlus_8 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.Cost.Data K σ Label), Nonempty self.Plus := @OAI.NumberTheory.ABC.Cost.Data.inhPlus
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public noncomputable def restrict {L L' : Type} (d : Data K σ L) (f : L' → L) : Data K σ L' where
  toLooseProbeData := d.toLooseProbeData.restrict f
  R i := d.R (f i)
  det_ne i := d.det_ne (f i)
  small i := d.small (f i)
  __ := d
public structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      (Transport.red p (d.R i j)))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_finV_0 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → Fintype self.V := @OAI.NumberTheory.ABC.Cost.Data.Residue.finV
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_finB_1 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → Fintype self.B := @OAI.NumberTheory.ABC.Cost.Data.Residue.finB
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_decV_2 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → DecidableEq self.V := @OAI.NumberTheory.ABC.Cost.Data.Residue.decV
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_decB_3 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → DecidableEq self.B := @OAI.NumberTheory.ABC.Cost.Data.Residue.decB
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_inhV_4 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {d : OAI.NumberTheory.ABC.Cost.Data K σ} {p : ℕ} [inst_2 : Fact (Nat.Prime p)] (self : d.Residue p), Nonempty self.V := @OAI.NumberTheory.ABC.Cost.Data.Residue.inhV
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_inhB_5 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {d : OAI.NumberTheory.ABC.Cost.Data K σ} {p : ℕ} [inst_2 : Fact (Nat.Prime p)] (self : d.Residue p), Nonempty self.B := @OAI.NumberTheory.ABC.Cost.Data.Residue.inhB
variable (d : Data K σ)
public def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e
public def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i
end Data
public def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), (∀ i, d.Wins i) → d.Tall h₀ → ¬d.Decodable
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Assembly.Spec ===
section
section
namespace OAI.NumberTheory.ABC.Assembly
public def Spec : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    seed.GivesProbes K → ∀ h₀ : ℝ, ∃ d : Cost.Data K σ, (∀ i, d.Wins i) ∧ d.Tall h₀ ∧ d.Decodable
end OAI.NumberTheory.ABC.Assembly
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Bonus ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
public def Bonus (s cs : Finset Plane) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {I X : Type} [Fintype I] [Nonempty I] [Finite X]
    {L : Layout Plane X} {t : I → X → K} {b : ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) →
    ((b + Flat.width cs * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i, t i)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusAct ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]
public def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.MarkedTensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
variable {S X R R' : Type}
public def wave (L : Layout S X) (M : S) (m : ℕ) : Layout S (Fin m × (Fin m → X)) :=
  (Layout.atom M _).prod (L.pow m)
public def markedTensor [CommMonoid R] (m : ℕ) (U C : X → R)
    (z : Fin m × (Fin m → X)) : R :=
  ∏ j, (if j = z.1 then C else U) (z.2 j)
lemma wave_supp {L : Layout S X} {M : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) : (wave L M m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hM))
    ((L.supp_pow _).trans hL))
lemma markedTensor_eq_mul_prod_erase [CommMonoid R] (m : ℕ) (U C : X → R)
    (k : Fin m) (x : Fin m → X) :
    markedTensor m U C (k,x) = C (x k) * ∏ j ∈ Finset.univ.erase k, U (x j) := by
  unfold markedTensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [if_neg (Finset.mem_erase.mp hj).1])
lemma markedTensor_map [CommMonoid R] [CommMonoid R'] {F : Type*} [FunLike F R R']
    [MonoidHomClass F R R'] (f : F) (m : ℕ) (U C : X → R) :
    f ∘ markedTensor m U C = markedTensor m (f ∘ U) (f ∘ C) := by
  funext ⟨k,x⟩
  simp only [Function.comp_apply, markedTensor_eq_mul_prod_erase, map_mul, map_prod]
lemma markedTensor_sub [CommRing R] (m : ℕ) (U C C' : X → R) :
    markedTensor m U (C - C') = markedTensor m U C - markedTensor m U C' := by
  funext ⟨k,x⟩
  simp only [Pi.sub_apply, markedTensor_eq_mul_prod_erase, sub_mul]
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
variable {S X R : Type}
public abbrev FocusIdx (m : ℕ) (X : Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m
public def focal (L : Layout S X) (M A T : S) (m : ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)
public def focus [CommMonoidWithZero R] (m : ℕ) (U C : X → R)
    (y : FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0
lemma focus_map [CommMonoidWithZero R] {R' : Type} [CommMonoidWithZero R']
    {F : Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
    (f : F) (m : ℕ) (U C : X → R) :
    f ∘ focus m U C = focus m (f ∘ U) (f ∘ C) := by
  funext y
  rw [Function.comp_apply, focus, focus]
  split
  · exact congrFun (markedTensor_map ..) _
  · exact map_zero _
lemma FocusIdx.wire_supp {A T : S} {s : Set S} (hA : A ∈ s) (hT : T ∈ s) :
    (Layout.wire A T X).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hA))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)))
lemma focal_supp {L : Layout S X} {M A T : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hA : A ∈ s) (hT : T ∈ s) :
    (focal L M A T m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    (wave_supp _ hL hM) (FocusIdx.wire_supp hA hT))
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.UpperDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
public structure UpperPrice (F : Type) [Field F] where
  Cheap {X : Type} [Finite X] (L : Layout Plane X) (T : X → F) (b : ℝ) : Prop
  mono' {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b b' : ℝ} :
    Cheap L T b → b ≤ b' → Cheap L T b'
  zero {X : Type} [Finite X] (L : Layout Plane X) (b : ℝ) :
    Cheap L 0 b
  tmul' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b c : ℝ} :
    Cheap L T b → Cheap M U c → Cheap (L.prod M) (tmul T U) (b+c)
  res' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b : ℝ} :
    Cheap L T b → L.Res T M U → Cheap M U b
  sum {X I : Type} [Finite X] [Fintype I] {L : Layout Plane X} {T : I → X → F}
      {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {b : ℝ} :
    (∀ i, Cheap L (T i) b) →
      Cheap L (∑ i, T i) (b + Flat.width s * Real.log (Fintype.card I))
  tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
      {L : ∀ i, Layout Plane (X i)} {T : ∀ i, X i → F} {b : I → ℝ} :
    (∀ i, Cheap (L i) (T i) (b i)) → Cheap (Layout.pi L) (tpi T) (∑ i, b i)
  wire (a b : Plane) (X : Type) [Finite X] :
    Cheap (Layout.wire a b X) (wire X F) (dist a b * Real.log (Nat.card X))
namespace UpperPrice
variable {F : Type} [Field F] (R : UpperPrice F)
public def HasMid (w : ℝ) (n : ℕ) : Prop :=
  ∀ {X I : Type} [Finite X] {L : Layout I X} {a b : I → Plane} {T : X → F} {u v : ℝ},
    R.Cheap (L.map a) T u → R.Cheap (L.map b) T v →
    ∀ {s : Finset Plane}, s.Nonempty → (L.map b).supp ⊆ s →
    Flat.width s ≤ w → Nat.card X ≤ n →
    R.Cheap (L.map ((2:ℝ)⁻¹ • a + (2:ℝ)⁻¹ • b)) T
      ((u + v + Flat.width s * Real.log 2)/2)
open NumberField
public structure Recovers (w : ℝ) (n : ℕ) {K : Type} [Field K] [NumberField K]
    (H : ColdPrice K) (red : 𝓞 K →+* F)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) : Prop where
  mid : R.HasMid w n
  reduce {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → 𝓞 K} {c : ℝ}
    (h : H.val M (algebraMap _ K ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
  recover {Y : Type} [Finite Y] [Nonempty Y] {a b : Plane} {c : ℝ}
    (h : R.Cheap (L.prod (Layout.wire a b Y))
      (tmul (red ∘ T) (OAI.NumberTheory.Transcendence.Tensor.wire Y F)) c)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (ha : a ∈ s) (hb : b ∈ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X * (Nat.card Y)^2 ≤ n) :
    H.val L (algebraMap _ K ∘ T) + (↑(dist a b * Real.log (Nat.card Y)) : WithBot ℝ)
      ≤ ↑(c + Flat.width s * Real.log 2 + 1)
end UpperPrice
open NumberField Filter
public def Recovery {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
      ∃ R : UpperPrice (ZMod p), R.Recovers w (p^D) H red L T
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
public def HasTest {k : Type} [Field k] {X H : Type} [Finite X] [Fintype H]
    (R : UpperPrice k) (A T : Plane) (B V : Type) [Finite B] [Fintype V]
    (L : Layout Plane (X × H)) (U C : X × H → k) (err : ℝ) : Prop :=
  ∃ (f : X × H → B → V → k) (g : X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err
public def Activation : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (_hm : 2 ≤ m)
    (_hA : A ∈ s) (_hM : M ∈ s) (_hT : T ∈ s)
    (_hBonus : Bonus s {A, M, T})
    (_hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (_hL : L.supp ⊆ s)
    (_hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (_hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (_hFee : 0 ≤ fee)
    (_hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (_hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (_hw : Flat.width s ≤ widthBudget)
    (_hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (_hTest : HasTest R A T B V L (red ∘ U) (red ∘ C) err),
    c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B) ≤
      fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) +
      2 * Flat.width s * Real.log 2 + 1
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Scene ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
public structure Scene where
  g : ℝ
  t : ℝ
  gone : 1 ≤ g
  th : t ∈ Set.Icc (-1) 1
namespace Scene
public def pt (x y : ℝ) : Plane := !₂[x, y]
variable (s : Scene)
public def A (_s : Scene) : Plane := pt (-1) 0
public def L : Plane := pt 0 s.t
public def M : Plane := pt 1 s.t
public def T : Plane := pt (1 + s.g) 0
public def sites : Finset Plane := {s.A, s.L, s.M, s.T}
@[simp] lemma A_mem : s.A ∈ s.sites := by simp [sites]
@[simp] lemma L_mem : s.L ∈ s.sites := by simp [sites]
@[simp] lemma M_mem : s.M ∈ s.sites := by simp [sites]
@[simp] lemma T_mem : s.T ∈ s.sites := by simp [sites]
lemma sites_nonempty : s.sites.Nonempty := ⟨_, s.A_mem⟩
public def L0 (_s : Scene) : Plane := pt 0 0
public def M0 (_s : Scene) : Plane := pt 1 0
public def flat : Scene := ⟨s.g, 0, s.gone, by constructor <;> norm_num⟩
public def flip : Scene := ⟨s.g, -s.t, s.gone, by
  constructor <;> linarith only [s.th.1, s.th.2]⟩
lemma mid_L :
    (1 / 2 : ℝ) • s.L + (1 / 2 : ℝ) • s.flip.L = s.flat.L := by
  ext i
  fin_cases i <;> simp [L, pt, flat, flip]
lemma mid_M :
    (1 / 2 : ℝ) • s.M + (1 / 2 : ℝ) • s.flip.M = s.flat.M := by
  ext i
  fin_cases i <;> norm_num [M, pt, flat, flip]
lemma dist_pt (x y x' y' : ℝ) :
    dist (pt x y) (pt x' y') = Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq]
lemma dist_AT : dist s.A s.T = 2 + s.g := by
  rw [A, T, dist_pt, sub_self, pow_two (0 : ℝ), zero_mul, add_zero,
      show 1 + s.g - -1 = 2 + s.g by ring]
  exact Real.sqrt_sq (by linarith only [s.gone])
lemma dist_LM : dist s.L s.M = 1 := by
  rw [L, M, dist_pt]
  simp
lemma dist_AL0 : dist s.A s.L0 = 1 := by
  rw [A, L0, dist_pt]
  simp
lemma dist_M0T : dist s.M0 s.T = s.g := by
  rw [M0, T, dist_pt]
  simp [Real.sqrt_sq (show 0 ≤ s.g from zero_le_one.trans s.gone)]
lemma dist_AL : dist s.A s.L = Real.sqrt (1 + s.t ^ 2) := by
  rw [A, L, dist_pt]
  simp
lemma dist_MT : dist s.M s.T = Real.sqrt (s.g ^ 2 + s.t ^ 2) := by
  rw [M, T, dist_pt]
  simp
lemma dist_AM : dist s.A s.M = Real.sqrt (4 + s.t ^ 2) := by
  rw [A, M, dist_pt]
  norm_num
lemma dist_flip_AL : dist s.flip.A s.flip.L = dist s.A s.L := by
  rw [dist_AL, dist_AL]
  simp [flip]
lemma dist_flip_MT : dist s.flip.M s.flip.T = dist s.M s.T := by
  rw [dist_MT, dist_MT]
  simp [flip]
lemma gap {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + b ^ 2) - a ∈ Set.Icc 0 (b ^ 2 / (2 * a)) := by
  constructor
  · rw [sub_nonneg]
    exact (Real.sqrt_sq ha.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · refine (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr ?_
    linarith only [sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2) - a),
      Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)]
lemma al : dist s.A s.L - 1 ∈ Set.Icc 0 (s.t ^ 2 / 2) := by
  rw [dist_AL]
  simpa using gap (b := s.t) zero_lt_one
lemma mt : dist s.M s.T - s.g ∈ Set.Icc 0 (s.t ^ 2 / (2 * s.g)) := by
  rw [dist_MT]
  exact gap (zero_lt_one.trans_le s.gone)
lemma mt' : (dist s.M s.T - s.g) * s.g ≤ s.t ^ 2 / 2 := by
  have := s.mt.2
  rw [← div_div, le_div_iff₀ (zero_lt_one.trans_le s.gone)] at this
  exact this
lemma am : 2 + s.t ^ 2 / 5 ≤ dist s.A s.M := by
  rw [dist_AM]
  refine Real.le_sqrt_of_sq_le ?_
  have h : s.t ^ 2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr s.th.1) (sub_nonneg.mpr s.th.2)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s.t), sq_nonneg s.t]
public def ofScale (S : ℝ) (hS : 1 ≤ S) : Scene :=
  have hs : 1 ≤ S ^ 40 := one_le_pow₀ hS
  ⟨S ^ 20, 1 / S ^ 40, one_le_pow₀ hS,
    (show 0 ≤ 1 / S ^ 40 from by positivity).trans' (by norm_num),
    (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩
end Scene
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Stack ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public def Scale.scene (σ : Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 10) σ.hS)
namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
public abbrev MinusN := Fin σ.n → d.Minus
public abbrev PlusN := Fin σ.n → d.Plus
public abbrev DN := Fin σ.n → d.D
public abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col
public abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN
public abbrev X := d.Base × d.Row
public def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
public def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)
public abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
public def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
    else 0
public def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0
public def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0
public def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)
public def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))
public def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)
lemma layout_supp : d.layout.supp ⊆ σ.scene.sites := by
  unfold layout baseLayout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp
lemma stack_apply (z : d.Blocks) (a x i l y c b r) :
    d.stack z ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
      else 0 := rfl
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : A)) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, apply_ite f, map_mul, map_prod,
    map_intCast, map_zero]
end Cost.Data
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Cost.MarkedSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)
public def markingCost (σ : Scale) : ℝ :=
  1 + (Flat.width σ.scene.sites + 1) * 300 / σ.zeta
public def intercept (σ : Scale) : ℝ :=
  σ.n * σ.B + log σ.N + log σ.S + σ.n * (σ.cmask * σ.B)
public def threshold (σ : Scale) : ℝ :=
  (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) / σ.zeta
public def MarkedBound : Prop :=
  ∀ {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (H : ColdPrice K) (i : Fin σ.N),
    d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
    H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1)) ≤
      H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar →
    ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
      H.val (wave d.layout σ.scene.M m)
          (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
        ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Function
variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}
public def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl
theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl
theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl
theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl
theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]
theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]
theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl
theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl
theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl
theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
public def piKVecMulti : MultilinearMap R (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc]
theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl
public def piKroneckerMulti : MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]
theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
public def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul
theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl
theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i, Finite (μ i)]
public def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]
variable {E : Type*} [AddCommMonoid E] [Module R E]
public def piKVecLift : MultilinearMap R (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f : MultilinearMap R (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]
theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)
theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Tail ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.MatrixApprox (piKronecker)
variable {I D b V A C F : Type} [Field F] {n : ℕ}
public def tail (β : ℝ) (f g : Fin n → Matrix V b F) :
    Matrix (Fin n → V) (Fin n → b) F :=
  ∑ J : Finset (Fin n) with β * n < J.card,
    piKronecker (J.piecewise (f - g) g)
public abbrev TailIdx (n : ℕ) (I D b V : Type) :=
  (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)
public def tailTensor (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F) :
    TailIdx n I D b V → F :=
  fun (a, x, (i, y), v) =>
    (∏ j, R i j (y j) (x j)) *
      tail β (fun j => f (m (x j))) (fun j => g i j (l (y j))) v a
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailSpec ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)
public def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.RestoreSpec ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open NumberField
public def TestSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    ∀ i : Fin σ.N,
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U i.val) (r.red ∘ d.C i)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.StackBoundInterface ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Data
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P
end Data
public def BoundSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K), d.Decodable →
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.GroupDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra
variable {s : ℕ} {R : Type*} [CommRing R]
public abbrev G (s : ℕ) (R : Type*) [CommRing R] := Unitriangular (s+1) R
 public structure Root (s : ℕ) where
  i : Fin (s+1)
  j : Fin (s+1)
  lt : i < j
  deriving DecidableEq
theorem Root.ext {x y : Root s} (h1 : x.i = y.i) (h2 : x.j = y.j) : x = y := by cases x; cases y; cases h1; cases h2; rfl
theorem Root.ext_iff {x y : Root s} : x = y ↔ x.i = y.i ∧ x.j = y.j := by cases x; cases y; simp
public instance : Fintype (Root s) := Fintype.ofInjective
  (fun r => (r.i, r.j)) (fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Root.simple (i : Fin s) : Root s :=
  ⟨i.castSucc, i.succ, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩
public def Root.top (s : ℕ) [NeZero s] : Root s :=
  ⟨0, Fin.last _, Fin.mk_lt_mk.mpr (NeZero.pos _)⟩
public def Root.step (r : Root s) : ℕ := r.j.val - r.i.val
public def entry (g : G s R) (r : Root s) : R :=
  g r.i r.j
public def G.ofEntry (f : Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1, ij.val.2, ij.property⟩
public def Root.elem (r : Root s) (x : R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply, if_neg h, add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl, rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne l.ne',
      Matrix.single_apply, if_neg h, add_zero]
public def simple (i : Fin s) (x : R) : G s R := (Root.simple i).elem x
public def central (s : ℕ) [NeZero s] (x : R) : G s R := (Root.top s).elem x
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Packet ===
section
section
namespace OAI.NumberTheory.ABC.Decoder
public structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1
public instance inst_OAI_NumberTheory_ABC_Decoder_Packet_finV_0 : {G : Type} → {p : ℕ} → [inst : Fact (Nat.Prime p)] → (self : OAI.NumberTheory.ABC.Decoder.Packet G p) → Fintype self.V := @OAI.NumberTheory.ABC.Decoder.Packet.finV
public instance inst_OAI_NumberTheory_ABC_Decoder_Packet_finB_1 : {G : Type} → {p : ℕ} → [inst : Fact (Nat.Prime p)] → (self : OAI.NumberTheory.ABC.Decoder.Packet G p) → Fintype self.B := @OAI.NumberTheory.ABC.Decoder.Packet.finB
public instance inst_OAI_NumberTheory_ABC_Decoder_Packet_inhV_2 : ∀ {G : Type} {p : ℕ} [inst : Fact (Nat.Prime p)] (self : OAI.NumberTheory.ABC.Decoder.Packet G p), Nonempty self.V := @OAI.NumberTheory.ABC.Decoder.Packet.inhV
public instance inst_OAI_NumberTheory_ABC_Decoder_Packet_inhB_3 : ∀ {G : Type} {p : ℕ} [inst : Fact (Nat.Prime p)] (self : OAI.NumberTheory.ABC.Decoder.Packet G p), Nonempty self.B := @OAI.NumberTheory.ABC.Decoder.Packet.inhB
public instance inst_OAI_NumberTheory_ABC_Decoder_Packet_decV_4 : {G : Type} → {p : ℕ} → [inst : Fact (Nat.Prime p)] → (self : OAI.NumberTheory.ABC.Decoder.Packet G p) → DecidableEq self.V := @OAI.NumberTheory.ABC.Decoder.Packet.decV
public instance inst_OAI_NumberTheory_ABC_Decoder_Packet_decB_5 : {G : Type} → {p : ℕ} → [inst : Fact (Nat.Prime p)] → (self : OAI.NumberTheory.ABC.Decoder.Packet G p) → DecidableEq self.B := @OAI.NumberTheory.ABC.Decoder.Packet.decB
public abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketStrong ===
section
section
namespace OAI.NumberTheory.ABC.Decoder
open Polynomial
public structure Packet.Strong {s p : ℕ} [Fact p.Prime] (P : Packet (G s ℤ) p)
    (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (s : ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * s^2 * q * p^s + 1)^(s^3)
  line : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (s : ℝ)^3) → (s : ℝ)^3 ≤ σ * q →
    ∃ B : G s ℤ → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (s : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ (g : G s ℤ) (i : Fin s) (t : ℤ) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
          (∀ v, (w v).eval (t : ZMod p) = P.F (g * simple i t) v b) ∧
          ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (x : ZMod p) (w v)).coeff h) ∈ B (g * simple i x)
public def PacketSys.Strong {s : ℕ} (P : PacketSys (G s ℤ))
    (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P p).Strong a q
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Moments ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype
public structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2
public def SignsStatement : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → (∃ b : ℕ, Q = 2 ^ b) → ∀ (J : Type) [Fintype J] (n : ℕ),
    card J ≤ Q → Q ^ 2 ∣ n →
    ∃ A : Fin n → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Statement ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt Filter
public structure Polarization {I J : Type} [Fintype J] [DecidableEq I]
    (A : I → J → ℤ) (p s : ℕ) [Fact p.Prime] (D d : ℝ) where
  T : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one : T 1 = 1
  deg (f) (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} : Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j, (A i j : W p s (ZMod p)) * z j) r (T f) (T g)
public def PolarStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        ((s : ℝ) * q * (p : ℝ) ^ (s - 1)))
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Spec ===
section
section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Polar Filter
public def Packet.Robust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))
public def Spec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).Robust a q
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open Decoder Real
public def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊
public structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)
namespace Box
variable {s : ℕ} {L : ℝ}
public def equivCoord : Box s L ≃ ((r : Root s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩
public instance : Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm
public instance : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩
public def val (g : Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val
end Box
public def wordLength (s : ℕ) : ℕ := (s + 1) ^ 2 * 8 ^ s
public structure BoxTheorems : Prop where
  wordLength_le {s : ℕ} (hs : 1000 ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2)
  log_card {s : ℕ} {L : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L
  match_central {s : ℕ} [NeZero s] {L : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) (y : ℤ) (hy : |(y : ℝ)| ≤ exp (L / 2)) :
    Match (fun g : Box s L => g.val) (fun g => central s y * g.val)
      (exp (-L / (16 * s)))
  match_mul {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (g : Box s L) :
    Match (fun u : Box s L' => g.val * u.val) (fun u => u.val)
      (exp (-L / (16 * s)))
  exists_word {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (u : Box s L') :
    ∃ F : ℕ → G s ℤ, F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp (2 * L) ∧
        F (k + 1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j : ℝ)| ≤ exp (L / 4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j)
          (exp (-L / (16 * s)))
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]
public def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))
public structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ
public def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ
public structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ
public structure Shuttle (P : PacketSys G) (x : ι → G) (y : κ → G) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionSpec ===
section
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
public def Spec : Prop :=
  ∀ {s : ℕ} {a R L : ℝ}, 10^6 ≤ s → 0 < a → a ≤ 1 / 4 →
    (s : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
    ∀ (j : ℕ) {L' : ℝ}, L' = (1 + 1 / (8 * (s : ℝ))) ^ j * L →
      ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
        ∃ D : ℕ, D ≤ q ^ e ∧
          Shuttle P (fun g : Box s L => g.val) (fun g : Box s L' => g.val)
            ((q : ℝ) * L' * Real.exp L) (Real.exp (-L / (64 * (s : ℝ)))) D
end OAI.NumberTheory.ABC.Transport.Expansion
end

namespace OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  OAI.NumberTheory.ABC.HeightPrice.HasPrice → OAI.NumberTheory.ABC.Cost.NoTransport

def H2 : Prop :=
  OAI.NumberTheory.ABC.Polar.SignsStatement ∧
    OAI.NumberTheory.ABC.Polar.PolarStatement ∧
    OAI.NumberTheory.ABC.Decoder.Spec

def H3 : Prop :=
  OAI.NumberTheory.ABC.Transport.BoxTheorems ∧
    OAI.NumberTheory.ABC.Transport.Expansion.Spec

def H4 : Prop :=
  (OAI.NumberTheory.ABC.Polar.SignsStatement ∧
    OAI.NumberTheory.ABC.Polar.PolarStatement ∧
    OAI.NumberTheory.ABC.Decoder.Spec) →
  (OAI.NumberTheory.ABC.Transport.BoxTheorems ∧
    OAI.NumberTheory.ABC.Transport.Expansion.Spec) →
  OAI.NumberTheory.ABC.Cost.NoTransport → OAI.NumberTheory.ABC.FiniteObstruction

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 :=
  fun h1 h2 h3 h4 hPrice => h4 h2 h3 (h1 hPrice)

end OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
