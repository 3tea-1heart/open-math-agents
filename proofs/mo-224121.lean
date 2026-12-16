import OMAStatements.S_mo_224121

namespace OMA.Hidden
open Matrix ComplexOrder
abbrev M := Nat → Nat → Int

def da (i : Nat) : Int := if i=0 then 1 else if i=1 then 17 else if i=2 then 31 else 25
def ia (i : Nat) : Int := if i=0 then 13175 else if i=1 then 775 else if i=2 then 425 else 527

def u (i : Nat) : Int := if i=1 then 17*249999+31000 else if i=2 then 31*249999-17000 else 6250025
def p (i : Nat) : Int := u i * ia i
def y (i : Nat) : Int := u i * da i
def z (i : Nat) : Int := if i=1 then y 3-y 2 else if i=2 then y 1-y 3 else y 2-y 1
def d : Int := 6250025
def s : Int := 13175*d
def g : Int := p 1 + p 2 + p 3
def h : Int := y 1 + y 2 + y 3
def E : Int := s*(g*h-9*s*d)
def scale : Int := E*100000000*d*d

def A : M := fun i j => if i=j then 10*scale*da i else 0
def B (i j : Nat) : Int :=
  if i=0 then (if j=0 then E*100000*d*d else z j*E*100*d)
  else if j=0 then z i*E*100*d
  else 25*(h*p i*p j-3*s*d*(p i+p j)+g*s*d)*100000000*d*d + z i*z j*E

def mul (X Y : M) : M := fun i j => X i 0*Y 0 j+X i 1*Y 1 j+X i 2*Y 2 j+X i 3*Y 3 j
def add (X Y : M) : M := fun i j => X i j+Y i j
def store (X : M) : M :=
  let a := X 0 0; let b := X 0 1; let c := X 0 2; let d := X 0 3
  let e := X 1 0; let f := X 1 1; let g := X 1 2; let h := X 1 3
  let i := X 2 0; let j := X 2 1; let k := X 2 2; let l := X 2 3
  let m := X 3 0; let n := X 3 1; let o := X 3 2; let p := X 3 3
  fun x y => match x,y with
  | 0,0 => a | 0,1 => b | 0,2 => c | 0,_ => d
  | 1,0 => e | 1,1 => f | 1,2 => g | 1,_ => h
  | 2,0 => i | 2,1 => j | 2,2 => k | 2,_ => l
  | _,0 => m | _,1 => n | _,2 => o | _,_ => p

def pw (X : M) : Nat → M
  | 0 => fun i j => if i=j then 1 else 0
  | k+1 => store (mul (pw X k) X)

def det3 (X : M) (i j k : Nat) : Int :=
  X 1 i*(X 2 j*X 3 k-X 2 k*X 3 j)-X 1 j*(X 2 i*X 3 k-X 2 k*X 3 i)+X 1 k*(X 2 i*X 3 j-X 2 j*X 3 i)
def det (X : M) : Int := X 0 0*det3 X 1 2 3-X 0 1*det3 X 0 2 3+X 0 2*det3 X 0 1 3-X 0 3*det3 X 0 1 2

def L : M := add (add (add (pw A 40) (pw (mul (mul (mul A B) B) A) 10)) (pw (mul (mul (mul B A) A) B) 10)) (pw B 40)
def S : M := add (pw A 20) (pw B 20)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem found : det L < det S ^ 2 := by decide

def ip (x y : Nat → Int) : Int :=
  let c := mul B (fun i _ => y i)
  x 0*c 0 0+x 1*c 1 0+x 2*c 2 0+x 3*c 3 0

def basis (j i : Nat) : Int := if i=j then 1 else 0
def subproj (x y : Nat → Int) : Nat → Int :=
  let uu := ip y y
  let uv := ip y x
  fun i => uu*x i-uv*y i

def U : M :=
  let v0 := basis 0
  let v1 := subproj (basis 1) v0
  let v2 := subproj (subproj (basis 2) v0) v1
  let v3 := subproj (subproj (subproj (basis 3) v0) v1) v2
  fun i j => if j=0 then v0 i else if j=1 then v1 i else if j=2 then v2 i else v3 i

def G : M := mul (mul (fun i j => U j i) B) U

theorem uInvertible : det U ≠ 0 := by decide
theorem diagonalCheck : ∀ i j : Fin 4, G i j = (if i=j then G i i else 0) := by decide
theorem positiveCheck : ∀ i : Fin 4, 0 < G i i := by decide
theorem aCheck : ∀ i : Fin 4, 0 < A i i := by decide

def mat (X : M) : Matrix (Fin 4) (Fin 4) ℂ := fun i j => (X i j : ℂ)

lemma mat_mul (X Y : M) : mat (mul X Y) = mat X * mat Y := by
  ext i j
  simp [mat, mul, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

lemma mat_add (X Y : M) : mat (add X Y) = mat X + mat Y := by
  ext i j
  simp [mat, add]

lemma mat_store (X : M) : mat (store X) = mat X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mat_pw (X : M) (k : Nat) : mat (pw X k) = mat X ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, pw, Matrix.one_apply]
  | succ k ih => rw [pw, mat_store, mat_mul, ih, pow_succ]

lemma mat_det (X : M) : (mat X).det = (det X : ℂ) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply,
    mat, det, det3, Int.cast_mul, Int.cast_add, Int.cast_sub]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.le_def, Fin.castSucc, Fin.succ] <;> ring

lemma mat_trans (X : M) : mat (fun i j => X j i) = (mat X)ᴴ := by
  ext i j
  simp [mat, Matrix.conjTranspose_apply]

lemma cast_positive (x : ℤ) (hx : 0 < x) : (0 : ℂ) < (x : ℂ) := by
  apply Complex.pos_iff.mpr
  exact ⟨by exact_mod_cast hx, by simp⟩

lemma pos_a : (mat A).PosDef := by
  have hd : mat A = diagonal (fun i : Fin 4 => (A i i : ℂ)) := by
    ext i j
    by_cases hi : i=j
    · subst j; simp [mat]
    · have hv : i.val ≠ j.val := fun h => hi (Fin.ext h)
      simp [mat, A, Matrix.diagonal_apply_ne _ hi, hv]
  rw [hd]
  exact Matrix.PosDef.diagonal (fun i => cast_positive _ (aCheck i))

lemma pos_b : (mat B).PosDef := by
  have hU : IsUnit (mat U) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, mat_det]
    exact_mod_cast uInvertible
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff hU).mp
  change ((mat U)ᴴ * mat B * mat U).PosDef
  rw [← mat_trans, ← mat_mul, ← mat_mul]
  change (mat G).PosDef
  have hd : mat G = diagonal (fun i : Fin 4 => (G i i : ℂ)) := by
    ext i j
    change (G i j : ℂ) = _
    rw [diagonalCheck i j]
    by_cases h : i=j <;> simp [h, Matrix.diagonal_apply]
  rw [hd]
  exact Matrix.PosDef.diagonal (fun i => cast_positive _ (positiveCheck i))
end OMA.Hidden

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224121.main) := by
  intro h
  open OMA.Hidden in
  have hh := (h 4 (mat A) (mat B) pos_a pos_b 10 (by decide)).1
  open OMA.Hidden in
  have hh' : (((mat S).det)^2).re ≤ (mat L).det.re := by
    simpa only [S,L,mat_add,mat_mul,mat_pw] using hh
  open OMA.Hidden in
  rw [mat_det, mat_det, ← Int.cast_pow, Complex.intCast_re, Complex.intCast_re] at hh'
  exact (not_le_of_gt OMA.Hidden.found) (by exact_mod_cast hh')