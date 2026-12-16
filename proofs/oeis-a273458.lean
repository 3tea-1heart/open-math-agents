import OMAStatements.S_oeis_a273458
import Mathlib

namespace OMA.ThreeReduction
open Matrix
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def Gram (A P : Mat) := Pᵀ * A * P
def tr (A : Mat) : ℤ := A 0 0 + A 1 1 + A 2 2
def Pos (A : Mat) : Prop := ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)

theorem gramColumn (A P : Mat) (i j : Fin 3) : Gram A P i j = (fun k => P k i) ⬝ᵥ (A *ᵥ fun k => P k j) := by
  simp only [Gram,Matrix.mul_apply,transpose_apply,dotProduct,mulVec,Fin.sum_univ_three]
  ring

theorem diagPositive (A P : Mat) (hA : Pos A) (hP : P.det ^ 2 = 1) (i : Fin 3) : 0 < Gram A P i i := by
  rw [gramColumn]
  apply hA
  intro h
  have hh : P.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i (fun k => congrFun h k)
  rw [hh] at hP
  norm_num at hP

theorem minGram (A : Mat) (hA : Pos A) :
    ∃ P : Mat, P.det^2=1 ∧ ∀ T : Mat, T.det = 1 → tr (Gram A P) ≤ tr (Gram (Gram A P) T) := by
  classical
  have hex : ∃ n : ℕ, ∃ P : Mat, P.det^2=1 ∧ (tr (Gram A P)).toNat = n :=
    ⟨(tr (Gram A 1)).toNat,1,by simp,rfl⟩
  obtain ⟨P,hP,hp⟩ := Nat.find_spec hex
  refine ⟨P,hP,?_⟩
  intro T hT
  have hPT : (P*T).det^2=1 := by simp [det_mul,hP,hT]
  have ht := Nat.find_min' hex (show ∃ R : Mat, R.det^2=1 ∧ (tr (Gram A R)).toNat = _ from ⟨P*T,hPT,rfl⟩)
  rw [← hp] at ht
  have hh (R : Mat) (hR : R.det^2=1) : 0 ≤ tr (Gram A R) := by
    unfold tr
    linarith [diagPositive A R hA hR 0,diagPositive A R hA hR 1,diagPositive A R hA hR 2]
  rw [show Gram (Gram A P) T = Gram A (P*T) by simp [Gram,transpose_mul,mul_assoc]]
  have h₁ := Int.toNat_of_nonneg (hh P hP)
  have h₂ := Int.toNat_of_nonneg (hh (P*T) hPT)
  omega

def replace (i j k : Fin 3) (t u : ℤ) : Mat :=
  (1 : Mat).updateCol i (fun l => (1 : Mat) l i + t * (1 : Mat) l j + u * (1 : Mat) l k)

theorem detReplace (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (t u : ℤ) : (replace i j k t u).det = 1 := by
  let R : Mat := (1 : Mat).updateCol i (fun l => (1 : Mat) l i + t • (1 : Mat) l j)
  have hR : R.det = 1 := by dsimp only [R]; rw [det_updateCol_add_smul_self _ hij,det_one]
  have h : replace i j k t u = R.updateCol i (fun l => R l i + u • R l k) := by
    ext l m
    by_cases hm : m = i
    · subst m; simp [replace,R,Ne.symm hik]
    · simp [replace,R,hm]
  rw [h,det_updateCol_add_smul_self _ hik,hR]

theorem traceReplace (B : Mat) (hB : Bᵀ = B) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t u : ℤ) :
    tr (Gram B (replace i j k t u)) = tr B + t^2*B j j + u^2*B k k + 2*t*B i j + 2*u*B i k + 2*t*u*B j k := by
  have hsym (p q : Fin 3) : B q p = B p q := congrFun (congrFun hB p) q
  have hs10 := hsym 0 1
  have hs20 := hsym 0 2
  have hs21 := hsym 1 2
  simp only [tr,gramColumn,dotProduct,mulVec,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim |
    (simp [replace,Matrix.one_apply,hs10,hs20,hs21]; ring)

theorem tripleBound (a b x y z : ℤ) (hxyz : x*y*z < 0)
    (hm : ∀ t u : ℤ, 0 ≤ t^2*a+u^2*b+2*t*y+2*u*z+2*t*u*x) :
    2*(|x|+|y|+|z|) ≤ a+b := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  all_goals simp only [abs_of_nonneg,abs_of_neg,lt_of_not_ge,hx,hy,hz,not_false_eq_true]
  all_goals first
    | linarith only [hm 1 1]
    | linarith only [hm 1 (-1)]
    | linarith only [hm (-1) 1]
    | linarith only [hm (-1) (-1)]
    | exact (not_lt_of_ge (show 0 ≤ x*y*z by positivity) hxyz).elim
    | have H := mul_nonneg (mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -y by omega)) (show 0 ≤ z by omega); nlinarith only [H,hxyz]
    | have H := mul_nonneg (mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ y by omega)) (show 0 ≤ -z by omega); nlinarith only [H,hxyz]
    | have H := mul_nonneg (mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ -y by omega)) (show 0 ≤ -z by omega); nlinarith only [H,hxyz]

theorem coeffBounds (B : Mat) (hb : Bᵀ = B)
    (ht : ∀ T : Mat, T.det = 1 → tr B ≤ tr (Gram B T)) :
    (∀ i j : Fin 3, i ≠ j → 2*|B i j| ≤ B j j) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → B j k * B i j * B i k < 0 →
      2*(|B j k|+|B i j|+|B i k|) ≤ B j j+B k k) := by
  have cmp (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t u : ℤ) :
      0 ≤ t^2*B j j + u^2*B k k + 2*t*B i j + 2*u*B i k + 2*t*u*B j k := by
    have e := ht (replace i j k t u) (detReplace i j k hij hik t u)
    rw [traceReplace B hb i j k hij hik hjk] at e
    linarith
  refine ⟨?_,?_⟩
  · intro i j hij
    have hex : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    obtain ⟨k,hik,hjk⟩ := hex
    have e₁ := cmp i j k hij hik hjk 1 0
    have e₂ := cmp i j k hij hik hjk (-1) 0
    rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (by norm_num : (0:ℤ) ≤ 2),max_le_iff]
    norm_num at e₁ e₂
    omega
  · intro i j k hij hik hjk h
    exact tripleBound _ _ _ _ _ h (cmp i j k hij hik hjk)

theorem reducedBound (a b c x y z : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : 2*|x| ≤ a) (hy : 2*|y| ≤ a) (hz : 2*|z| ≤ b)
    (hs : x*y*z < 0 → 2*(|x|+|y|+|z|) ≤ a+b) :
    a*b*c ≤ 4*(a*b*c + 2*x*y*z - a*z^2 - b*y^2 - c*x^2) := by
  have hb : 0 ≤ b := by omega
  have hc : 0 ≤ c := by omega
  have hxx : 4*x^2 ≤ a*(2*|x|) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*|x| by positivity),sq_abs x]
  have hyy : 4*y^2 ≤ a*(2*|y|) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2*|y| by positivity),sq_abs y]
  have hzz : 4*z^2 ≤ b*(2*|z|) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*|z| by positivity),sq_abs z]
  have he1 := mul_le_mul_of_nonneg_left hxx hc
  have he2 := mul_le_mul_of_nonneg_left hyy hb
  have he3 := mul_le_mul_of_nonneg_left hzz ha.le
  by_cases h : x*y*z < 0
  · have hYZ : (2*|y|)*(2*|z|) ≤ a*b := mul_le_mul hy hz (by positivity) ha.le
    have hprod := mul_le_mul_of_nonneg_left hYZ (show 0 ≤ 2*|x| by positivity)
    have habs : |x| * |y| * |z| = -(x*y*z) := by rw [← abs_mul,← abs_mul,abs_of_neg h]
    have hsum := mul_le_mul_of_nonneg_left (hs h) (show 0 ≤ a*b by positivity)
    have eab : a*b*(a+b) ≤ 2*(a*b*c) := by nlinarith [mul_le_mul_of_nonneg_left (show a+b ≤ 2*c by omega) (show 0 ≤ a*b by positivity)]
    have eac : c*a*(2*|x|) ≤ a*b*c := by nlinarith [mul_le_mul_of_nonneg_left (show 2*|x| ≤ b by omega) (show 0 ≤ c*a by positivity)]
    nlinarith only [he1,he2,he3,hprod,habs,hsum,eab,eac]
  · have hxb := mul_le_mul_of_nonneg_left (show 2*|x| ≤ b by omega) (show 0 ≤ c*a by positivity)
    have hyc := mul_le_mul_of_nonneg_left (show 2*|y| ≤ c by omega) (show 0 ≤ b*a by positivity)
    have hzc := mul_le_mul_of_nonneg_left (show 2*|z| ≤ c by omega) (show 0 ≤ a*b by positivity)
    nlinarith only [he1,he2,he3,hxb,hyc,hzc,h]

theorem reducedIdentity (a b c x y z : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : 2*|x| ≤ a) (hy : 2*|y| ≤ a) (hz : 2*|z| ≤ b)
    (hs : x*y*z < 0 → 2*(|x|+|y|+|z|) ≤ a+b)
    (hd : a*b*c + 2*x*y*z - a*z^2 - b*y^2 - c*x^2 = 1) :
    a=1 ∧ b=1 ∧ c=1 ∧ x=0 ∧ y=0 ∧ z=0 := by
  have h := reducedBound a b c x y z ha hab hbc hx hy hz hs
  rw [hd] at h
  have ha' : a=1 := by
    by_contra H
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    have hc2 : 2 ≤ c := by omega
    have hab4 : 4 ≤ a*b := by nlinarith [mul_le_mul ha2 hb2 (by norm_num : (0:ℤ) ≤ 2) (by omega : 0 ≤ a)]
    have := mul_le_mul hab4 hc2 (show (0:ℤ) ≤ 2 by norm_num) (show 0 ≤ a*b by positivity)
    linarith
  have hxx : x=0 := by have := abs_le.mp (show |x| ≤ 0 by omega); omega
  have hyy : y=0 := by have := abs_le.mp (show |y| ≤ 0 by omega); omega
  subst a x y
  norm_num at hd
  have hb' : b=1 := by
    by_contra H
    have hb2 : 2 ≤ b := by omega
    have hc2 : 2 ≤ c := by omega
    have e := mul_le_mul hb2 hc2 (show (0:ℤ) ≤ 2 by norm_num) (show 0 ≤ b by omega)
    have e' := mul_le_mul hz (show 2*|z| ≤ c by omega) (show 0 ≤ 2*|z| by positivity) (show 0 ≤ b by omega)
    nlinarith [e,e',sq_abs z]
  have hzz : z=0 := by have := abs_le.mp (show |z| ≤ 0 by omega); omega
  subst b z
  norm_num at hd ⊢
  exact hd

theorem reducedMatrix (B : Mat) (hb : Bᵀ = B) (hdet : B.det=1) (hpos : ∀ i, 0 < B i i)
    (hpair : ∀ i j : Fin 3, i ≠ j → 2*|B i j| ≤ B j j)
    (htriple : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → B j k * B i j * B i k < 0 →
      2*(|B j k|+|B i j|+|B i k|) ≤ B j j+B k k) : B=1 := by
  have sym (p q : Fin 3) : B q p = B p q := congrFun (congrFun hb p) q
  have dh (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      B i i*B j j*B k k+2*B i j*B i k*B j k-B i i*(B j k)^2-B j j*(B i k)^2-B k k*(B i j)^2=B.det := by
    have h0 : (⟨0,by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1,by decide⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2,by decide⟩ : Fin 3) = 2 := rfl
    have h10 := sym 0 1
    have h20 := sym 0 2
    have h21 := sym 1 2
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim |
      (simp only [h0,h1,h2,det_fin_three,h10,h20,h21]; ring)
  have go (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hij' : B i i ≤ B j j) (hjk' : B j j ≤ B k k) : B=1 := by
    have he := dh i j k hij hik hjk
    rw [hdet] at he
    have hx := hpair j i hij.symm
    have hy := hpair k i hik.symm
    have hz := hpair k j hjk.symm
    rw [sym i j] at hx
    rw [sym i k] at hy
    rw [sym j k] at hz
    obtain ⟨hi,hj,hk,hx,hy,hz⟩ := reducedIdentity _ _ _ _ _ _ (hpos i) hij' hjk' hx hy hz (by
      intro hh
      have h' : B i j * B k i * B k j < 0 := by rw [sym i k,sym j k]; exact hh
      have h' := htriple k i j hik.symm hjk.symm hij h'
      rw [sym i k,sym j k] at h'
      linarith) he
    have enum (l : Fin 3) : l=i ∨ l=j ∨ l=k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | decide
    have hrx := sym i j
    have hry := sym i k
    have hrz := sym j k
    ext p q
    rcases enum p with rfl|rfl|rfl <;> rcases enum q with rfl|rfl|rfl <;>
      simp [hi,hj,hk,hx,hy,hz,hrx,hry,hrz,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  by_cases h01 : B 0 0 ≤ B 1 1 <;> by_cases h02 : B 0 0 ≤ B 2 2 <;> by_cases h12 : B 1 1 ≤ B 2 2
  all_goals first
    | exact go 0 1 2 (by decide) (by decide) (by decide) (by omega) (by omega)
    | exact go 0 2 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    | exact go 1 0 2 (by decide) (by decide) (by decide) (by omega) (by omega)
    | exact go 1 2 0 (by decide) (by decide) (by decide) (by omega) (by omega)
    | exact go 2 0 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    | exact go 2 1 0 (by decide) (by decide) (by decide) (by omega) (by omega)

def Prim (a b c : ℤ) : Prop := ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1

theorem primFromGram (A P : Mat) (hP : P.det^2=1) (h : Gram A P = 1) :
    ∃ x y z : ℤ, x^2+y^2+z^2=A 2 2 ∧ Prim x y z := by
  have hp : IsUnit P.det := IsUnit.of_mul_eq_one _ (by simpa [pow_two] using hP)
  have hp1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hp
  have he : (P⁻¹)ᵀ * P⁻¹ = A := calc
    _ = (P⁻¹)ᵀ * Gram A P * P⁻¹ := by rw [h,mul_one]
    _ = (P*P⁻¹)ᵀ * A * (P*P⁻¹) := by simp [Gram,transpose_mul,mul_assoc]
    _ = A := by simp [hp1]
  let Q := P⁻¹
  have hnorm : Q 0 2 ^ 2 + Q 1 2 ^ 2 + Q 2 2 ^ 2 = A 2 2 := by
    have e : (Qᵀ * Q) 2 2 = A 2 2 := congrFun (congrFun he 2) 2
    simp only [Matrix.mul_apply,transpose_apply,Fin.sum_univ_three] at e
    nlinarith only [e]
  refine ⟨Q 0 2,Q 1 2,Q 2 2,hnorm,?_⟩
  intro d dx dy dz
  have e : (P*Q) 2 2 = 1 := by rw [show P*Q=1 from hp1]; simp
  simp only [mul_apply,Fin.sum_univ_three] at e
  rw [← e]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right dx _) (dvd_mul_of_dvd_right dy _)) (dvd_mul_of_dvd_right dz _)

set_option maxHeartbeats 4000000 in
theorem paramMatrix (n : ℕ) (a b : ℤ) (ha : 0 < a) (hd : 0 < a*n-1)
    (hdiv : a*n-1 ∣ 1+n*b^2) : ∃ A : Mat, Aᵀ=A ∧ A.det=1 ∧ Pos A ∧ A 2 2=n := by
  obtain ⟨c,hc⟩ := hdiv
  let A : Mat := !![a,b,1;b,c,0;1,0,n]
  refine ⟨A,?_,?_,?_,rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [A,det_fin_three]
    linear_combination -hc
  · intro w hw
    let x := w 0
    let y := w 1
    let z := w 2
    let q := w ⬝ᵥ (A *ᵥ w)
    let d := a*n-1
    change 0 < q
    have e : a*d*q = d*(a*x+b*y+z)^2+a*y^2+(b*y-d*z)^2 := by
      dsimp only [q,x,y,z,d]
      simp only [dotProduct,mulVec,Fin.sum_univ_three]
      change a*(a*n-1)*(w 0*(a*w 0+b*w 1+1*w 2)+w 1*(b*w 0+c*w 1+0*w 2)+w 2*(1*w 0+0*w 1+n*w 2)) = _
      linear_combination -(a*w 1^2)*hc
    have had : 0 < a*d := mul_pos ha hd
    have h1 : 0 ≤ d*(a*x+b*y+z)^2 := mul_nonneg hd.le (sq_nonneg _)
    have h2 : 0 ≤ a*y^2 := mul_nonneg ha.le (sq_nonneg _)
    have h3 : 0 ≤ (b*y-d*z)^2 := sq_nonneg _
    by_contra! hq
    have hn := mul_nonpos_of_nonneg_of_nonpos had.le hq
    have e1 : d*(a*x+b*y+z)^2 = 0 := by linarith
    have e2 : a*y^2 = 0 := by linarith
    have e3 : (b*y-d*z)^2 = 0 := by linarith
    have hy : y=0 := by simpa [ha.ne'] using e2
    have hz : z=0 := by simpa [hy,show d ≠ 0 from hd.ne'] using e3
    have hx : x=0 := by simpa [hy,hz,ha.ne',show d ≠ 0 from hd.ne'] using e1
    apply hw
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

theorem primFromParam (n : ℕ) (a b : ℤ) (ha : 0 < a) (hd : 0 < a*n-1)
    (hdiv : a*n-1 ∣ 1+n*b^2) : ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ Prim x y z := by
  obtain ⟨A,hA,hdet,hpos,hn⟩ := paramMatrix n a b ha hd hdiv
  obtain ⟨P,hP,hmin⟩ := minGram A hpos
  have hs : (Gram A P)ᵀ = Gram A P := by simp [Gram,transpose_mul,hA,mul_assoc]
  have hd : (Gram A P).det = 1 := by simp [Gram,det_mul,hdet,← pow_two,hP]
  obtain ⟨hpair,htriple⟩ := coeffBounds _ hs hmin
  have hG := reducedMatrix _ hs hd (diagPositive A P hpos hP) hpair htriple
  simpa only [hn] using primFromGram A P hP hG

theorem modJ {k : ℕ} {a b : ℤ} (h : (k : ℤ) ∣ a-b) : jacobiSym a k = jacobiSym b k :=
  jacobiSym.mod_left' (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))

theorem modOne {p m : ℕ} (hp : p % 4 = 1) (hm : m % 2 = 1) : jacobiSym (m : ℤ) p = jacobiSym (p : ℤ) m :=
  (jacobiSym.quadratic_reciprocity_one_mod_four hp (Nat.odd_iff.mpr hm)).symm

theorem negJ {p : ℕ} (hp : p % 4 = 1) (u : ℤ) : jacobiSym (-u) p = jacobiSym u p := by
  have hop : Odd p := Nat.odd_iff.mpr (by omega)
  rw [show -u=(-1)*u by ring,jacobiSym.mul_left,jacobiSym.at_neg_one hop,ZMod.χ₄_nat_one_mod_four hp,one_mul]

theorem jRoot {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hj : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n*b^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  have hr' : r ^ 2 = -(n : ZMod p) := by simpa [pow_two] using hr.symm
  let v := r / (n : ZMod p)
  have hv : 1 + (n : ZMod p)*v^2 = 0 := by
    simp only [v,div_pow,hr']
    field_simp
    ring
  refine ⟨(v.val : ℤ),(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  simpa only [ZMod.natCast_val,ZMod.cast_id',id] using hv

theorem makeParam (n p j : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hd : (n : ℤ) ∣ (j : ℤ)*p+1) (hj : jacobiSym (-(n : ℤ)) p = 1)
    (hJ : j=1 ∨ j=2 ∧ n % 2=1 ∧ p % 2=1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a*n-1 ∧ a*n-1 ∣ 1+n*b^2 := by
  obtain ⟨a,ha⟩ := hd
  have hn0 : (n : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg (fun u : ℤ => (u : ZMod p)) ha
    push_cast at hh
    simp [h] at hh
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero hh
  obtain ⟨b,hb⟩ := jRoot hp hn0 hj
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hJ' : (0 : ℤ) < j := by omega
  have hpos := mul_pos hJ' hp'
  have he : a*n-1 = (j : ℤ)*p := by linarith
  have ha' : 0 < a := by
    by_contra! H
    linarith [mul_nonpos_of_nonpos_of_nonneg H hn'.le]
  suffices H : ∃ v : ℤ, ((j : ℤ)*p) ∣ 1+n*v^2 by
    obtain ⟨v,hv⟩ := H
    exact ⟨a,v,ha',by linarith,he ▸ hv⟩
  rcases hJ with hJ | ⟨hJ,hnodd,hpodd⟩
  · exact ⟨b,by simpa [hJ] using hb⟩
  · let v := if b % 2 = 1 then b else b + p
    have hv : v % 2 = 1 := by dsimp [v]; split <;> omega
    have hvp : (p : ℤ) ∣ 1+n*v^2 := by
      dsimp [v]
      split
      · exact hb
      · have he' : 1+(n : ℤ)*(b+p)^2 = (1+n*b^2)+p*((n : ℤ)*(2*b+p)) := by ring
        rw [he']
        exact dvd_add hb (dvd_mul_right _ _)
    have ho : Odd v := Int.odd_iff.mpr hv
    have hnodd' : Odd (n : ℤ) := Int.odd_iff.mpr (by omega)
    have hv2 : (2 : ℤ) ∣ 1+(n : ℤ)*v^2 := even_iff_two_dvd.mp (odd_one.add_odd (hnodd'.mul ho.pow))
    have hcop : IsCoprime (2 : ℤ) p := ⟨-((p : ℤ)/2),1,by omega⟩
    exact ⟨v,by simpa [hJ] using hcop.mul_dvd hv2 hvp⟩

theorem primeJ1 {n : ℕ} (h : n % 4 = 1) : ∃ p : ℕ, p.Prime ∧ ((n : ℤ) ∣ (p : ℤ)+1) ∧ jacobiSym (-(n : ℤ)) p = 1 := by
  have hc : IsCoprime (2*(n : ℤ)-1) ((4*n : ℕ) : ℤ) := by
    refine ⟨2*(n : ℤ)-1,1-(n : ℤ),?_⟩
    push_cast
    ring
  obtain ⟨p,-,hp,hm⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (show 4*n ≠ 0 by omega) hc
  obtain ⟨d,hd⟩ := Int.ModEq.dvd hm.symm
  push_cast at hd
  have hnp : (n : ℤ) ∣ (p : ℤ)+1 := ⟨4*d+2,by linear_combination hd⟩
  have hp4 : p % 4 = 1 := by
    have e : (p : ℤ) = 2*(n : ℤ)-1+4*((n : ℤ)*d) := by linarith
    omega
  refine ⟨p,hp,hnp,?_⟩
  rw [negJ hp4,modOne hp4 (by omega),modJ (show (n : ℤ) ∣ (p : ℤ)-(-1) by simpa using hnp),
    jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_one_mod_four h]

theorem primeJ2 {n : ℕ} (h : n % 4 = 2) : ∃ p : ℕ, p.Prime ∧ ((n : ℤ) ∣ (p : ℤ)+1) ∧ jacobiSym (-(n : ℤ)) p = 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=4*k+2 := ⟨n/4,by omega⟩
  let n := 4*k+2
  let m := 2*k+1
  have hn : n = 2*m := by dsimp [n,m]; omega
  have hm : m=2*k+1 := rfl
  have hk : n = 4*k+2 := rfl
  have hc : IsCoprime ((n : ℤ)-1) ((4*n : ℕ) : ℤ) := by
    refine ⟨(n : ℤ)-1,-(k : ℤ),?_⟩
    rw [hk]
    push_cast
    ring
  obtain ⟨p,-,hp,hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (show 4*n ≠ 0 by omega) hc
  obtain ⟨d,hd⟩ := Int.ModEq.dvd hpmod.symm
  push_cast at hd
  have hnp : (n : ℤ) ∣ (p : ℤ)+1 := ⟨4*d+1,by linear_combination hd⟩
  have hp8 : (p : ℤ) % 8 = (4*(k : ℤ)+1) % 8 := by
    have e : (p : ℤ) = 4*(k : ℤ)+1+8*((m : ℤ)*d) := by
      have en : (n : ℤ) = 2*(m : ℤ) := by omega
      have ek : (n : ℤ) = 4*(k : ℤ)+2 := by omega
      linear_combination hd+4*d*en+ek
    omega
  have hp4 : p % 4 = 1 := by omega
  have hmp : (m : ℤ) ∣ (p : ℤ)-(-1) := by
    obtain ⟨d,hd⟩ := hnp
    refine ⟨2*d,?_⟩
    have en : (n : ℤ) = 2*(m : ℤ) := by omega
    linear_combination hd+d*en
  change ∃ p : ℕ, p.Prime ∧ ((n : ℤ) ∣ (p : ℤ)+1) ∧ jacobiSym (-(n : ℤ)) p = 1
  refine ⟨p,hp,hnp,?_⟩
  rw [negJ hp4,show (n : ℤ) = 2*(m : ℤ) by omega,jacobiSym.mul_left,modOne hp4 (by omega),
    modJ hmp,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
    jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four]
  have hm2 : m % 2 = 1 := by omega
  by_cases hk' : k % 2 = 0
  · simp [hm2,show p % 2 = 1 by omega,show p % 8 = 1 by omega,show m % 4 = 1 by omega]
  · simp [hm2,show p % 2 = 1 by omega,show p % 8 = 5 by omega,show m % 4 = 3 by omega]

theorem param3 {n : ℕ} (h : n % 8 = 3) : ∃ a b : ℤ, 0 < a ∧ 0 < a*n-1 ∧ a*n-1 ∣ 1+n*b^2 := by
  let k := n/8
  let r := 4*k+1
  have hn : n=8*k+3 := by dsimp [k]; omega
  have hr : r=4*k+1 := rfl
  have hc : IsCoprime (r : ℤ) ((4*n : ℕ) : ℤ) := by
    refine ⟨8*(k : ℤ)+1,-(k : ℤ),?_⟩
    rw [hn,hr]
    push_cast
    ring
  obtain ⟨p,-,hp,hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (show 4*n ≠ 0 by omega) hc
  obtain ⟨d,hd⟩ := Int.ModEq.dvd hpmod.symm
  push_cast at hd
  have hp4 : p % 4 = 1 := by
    have eq : (p : ℤ) = (r : ℤ)+4*((n : ℤ)*d) := by linarith
    omega
  have hd' : (n : ℤ) ∣ (2 : ℤ)*p+1 := by
    refine ⟨8*d+1,?_⟩
    have hnr : (n : ℤ) = 2*(r : ℤ)+1 := by omega
    linear_combination 2*hd-hnr
  have hj2 : jacobiSym 2 n = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h,show n % 2 = 1 by omega]
  have hjneg : jacobiSym (-1) n = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four (by omega)]
  have hj : jacobiSym (-(n : ℤ)) p = 1 := by
    rw [negJ hp4,modOne hp4 (by omega)]
    have e : jacobiSym 2 n * jacobiSym (p : ℤ) n = jacobiSym (-1) n := by
      rw [← jacobiSym.mul_left]
      apply modJ
      simpa using hd'
    rw [hj2,hjneg] at e
    linarith
  exact makeParam n p 2 (by omega) hp (by simpa using hd') hj (Or.inr ⟨rfl,by omega,by omega⟩)

theorem threePrim (n : ℕ) (h4 : n%4 ≠ 0) (h8 : n%8 ≠ 7) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ Prim x y z := by
  have H : ∃ a b : ℤ, 0 < a ∧ 0 < a*n-1 ∧ a*n-1 ∣ 1+n*b^2 := by
    rcases (by omega : n%4=1 ∨ n%4=2 ∨ n%8=3) with h|h|h
    · obtain ⟨p,hp,hd,hj⟩ := primeJ1 h
      exact makeParam n p 1 (by omega) hp (by simpa using hd) hj (Or.inl rfl)
    · obtain ⟨p,hp,hd,hj⟩ := primeJ2 h
      exact makeParam n p 1 (by omega) hp (by simpa using hd) hj (Or.inl rfl)
    · exact param3 h
  obtain ⟨a,b,ha,hd,hdiv⟩ := H
  exact primFromParam n a b ha hd hdiv

def Forbidden (n : ℕ) : Prop := ∃ a b : ℕ, n=4^a*(8*b+7)

theorem three (n : ℕ) (h : ¬ Forbidden n) : ∃ a b c : ℤ, a^2+b^2+c^2=n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact ⟨0,0,0,by norm_num⟩
    by_cases h4 : n%4=0
    · obtain ⟨m,rfl⟩ : ∃ m, n=4*m := ⟨n/4,by omega⟩
      have hm : ¬ Forbidden m := by
        rintro ⟨k,l,rfl⟩
        exact h ⟨k+1,l,by rw [pow_succ']; ring⟩
      obtain ⟨a,b,c,he⟩ := ih m (by omega) hm
      exact ⟨2*a,2*b,2*c,by push_cast; linear_combination 4*he⟩
    · have h8 : n%8 ≠ 7 := by intro E; exact h ⟨0,n/8,by simp; omega⟩
      obtain ⟨a,b,c,he,-⟩ := threePrim n h4 h8
      exact ⟨a,b,c,he⟩

end OMA.ThreeReduction

namespace OMA.CubeFour
open OMA.ThreeReduction

def Ordered (n s : ℤ) : Prop :=
  ∃ x y z w : ℤ, x^2+y^2+z^2+w^2=n ∧ 0≤y ∧ y≤x ∧ |z|≤x ∧ |z|≤|w| ∧ x-y+z+w=s

def Goal (n : ℕ) : Prop := ∃ m : ℕ, Ordered n ((m : ℤ)^3)

theorem scale (n s k : ℤ) (hk : 0 ≤ k) (h : Ordered n s) : Ordered (k^2*n) (k*s) := by
  obtain ⟨x,y,z,w,he,hy,hyx,hzx,hzw,hs⟩ := h
  refine ⟨k*x,k*y,k*z,k*w,?_,mul_nonneg hk hy,mul_le_mul_of_nonneg_left hyx hk,?_,?_,?_⟩
  · linear_combination k^2*he
  · rw [abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hzx hk
  · rw [abs_mul,abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hzw hk
  · linear_combination k*hs

theorem arrange (x b c d n s : ℤ) (he : x^2+b^2+c^2+d^2=n) (hs : x+b+c+d=s)
    (hb : |b|≤x) (hc : |c|≤x) (hd : -d≤x) (hd' : d≤0) : Ordered n s := by
  by_cases h : |b|≤|c|
  · exact ⟨x,-d,b,c,by linear_combination he,by omega,hd,hb,h,by omega⟩
  · exact ⟨x,-d,c,b,by linear_combination he,by omega,hd,hc,by omega,by omega⟩

theorem transform (n s a b c : ℤ) (h : s^2+a^2+b^2+c^2=4*n)
    (ha : a % 2 = b % 2) (hb : b % 2 = c % 2) (hp : (s+a+b+c) % 4 = 0) :
    ∃ x u v w : ℤ, 4*x=s+a+b+c ∧ 4*u=s+a-b-c ∧ 4*v=s-a+b-c ∧ 4*w=s-a-b+c ∧
      x^2+u^2+v^2+w^2=n := by
  let x := (s+a+b+c)/4
  let u := (s+a-b-c)/4
  let v := (s-a+b-c)/4
  let w := (s-a-b+c)/4
  have hx : 4*x=s+a+b+c := by dsimp [x]; omega
  have hu : 4*u=s+a-b-c := by dsimp [u]; omega
  have hv : 4*v=s-a+b-c := by dsimp [v]; omega
  have hw : 4*w=s-a-b+c := by dsimp [w]; omega
  refine ⟨x,u,v,w,hx,hu,hv,hw,?_⟩
  have e : 16*(x^2+u^2+v^2+w^2)=(4*x)^2+(4*u)^2+(4*v)^2+(4*w)^2 := by ring
  rw [hx,hu,hv,hw] at e
  nlinarith [e,h]

theorem bounds (n s a b c : ℤ) (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hn : s^2 < n) (h : s^2+a^2+b^2+c^2=4*n) : s < a := by
  by_contra! H
  have h1 : a^2 ≤ s^2 := by nlinarith [mul_nonneg (show 0 ≤ s-a by omega) (show 0 ≤ s+a by omega)]
  have h2 : b^2 ≤ s^2 := by nlinarith [mul_nonneg (show 0 ≤ s-b by omega) (show 0 ≤ s+b by omega)]
  have h3 : c^2 ≤ s^2 := by nlinarith [mul_nonneg (show 0 ≤ s-c by omega) (show 0 ≤ s+c by omega)]
  omega

theorem positive (n s a b c : ℤ) (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) (hn : s^2 < n)
    (h : s^2+a^2+b^2+c^2=4*n) (hao : a % 2 = b % 2) (hbo : b % 2 = c % 2)
    (hp : (s+a+b+c) % 4 = 0) : Ordered n s := by
  obtain ⟨x,u,v,w,hx,hu,hv,hw,hsum⟩ := transform n s a b c h hao hbo hp
  have := bounds n s a b c ha hb hc hs hn h
  exact arrange x u v w n s hsum (by omega)
    (abs_le.mpr ⟨by omega,by omega⟩) (abs_le.mpr ⟨by omega,by omega⟩) (by omega) (by omega)

theorem negative (n s a b c : ℤ)
    (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) (hn : s^2 < n)
    (h : s^2+a^2+b^2+c^2=4*n) (ho : a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1)
    (hp : (s-a-b-c) % 4 = 0) (hg : c ≤ s ∨ b+c+s ≤ a) : Ordered n s := by
  obtain ⟨hoa,hob,hoc⟩ := ho
  have h' : s^2+a^2+b^2+(-c)^2=4*n := by nlinarith [h]
  obtain ⟨x,u,v,w,hx,hu,hv,hw,hsum⟩ := transform n s a b (-c) h' (by omega) (by omega) (by omega)
  have hu' : |u| ≤ x := abs_le.mpr ⟨by omega,by omega⟩
  have hv' : |v| ≤ x := abs_le.mpr ⟨by omega,by omega⟩
  by_cases hcs : c ≤ s
  · have := bounds n s a b c ha hb hc hs hn h
    exact arrange x u v w n s hsum (by omega) hu' hv' (by omega) (by omega)
  · have hg' : b+c+s ≤ a := by omega
    have hu0 : |u| ≤ |w| := by
      rw [abs_of_nonpos (show w ≤ 0 by omega)]
      exact abs_le.mpr ⟨by omega,by omega⟩
    exact ⟨x,-v,u,w,by linear_combination hsum,by omega,by omega,hu',hu0,by omega⟩

def Rep (n s a b c : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ s^2+a^2+b^2+c^2=4*n

def Bad (s a b c : ℤ) : Prop :=
  s < a ∧ s < b ∧ s < c ∧ a < b+c+s ∧ b < c+a+s ∧ c < a+b+s ∧ (s+a+b+c) % 4 = 2

theorem badSorted (n s a b c : ℤ) (ha : b ≤ a) (hb : c ≤ b) (hs : 0 ≤ s) (hn : s^2 < n)
    (h : Rep n s a b c) (hso : s % 2 = 1) (hno : ¬ Ordered n s) : Bad s a b c := by
  obtain ⟨_,_,hc,ha',hb',hc',h⟩ := h
  have hp : (s+a+b+c) % 4 ≠ 0 := fun hh => hno (positive n s a b c ha hb hc hs hn h (by omega) (by omega) hh)
  have hp' : (s-a-b-c) % 4 = 0 := by omega
  have hg : ¬(c ≤ s ∨ b+c+s ≤ a) := fun hh => hno (negative n s a b c ha hb hc hs hn h ⟨ha',hb',hc'⟩ hp' hh)
  unfold Bad
  omega

theorem bad (n s a b c : ℤ) (hs : 0 ≤ s) (hn : s^2 < n) (h : Rep n s a b c)
    (hso : s % 2 = 1) (hno : ¬ Ordered n s) : Bad s a b c := by
  have go (a' b' c' : ℤ) (h₁ : b' ≤ a') (h₂ : c' ≤ b') (h : Rep n s a' b' c') : Bad s a' b' c' :=
    badSorted n s a' b' c' h₁ h₂ hs hn h hso hno
  obtain ⟨ha,hb,hc,hoa,hob,hoc,h⟩ := h
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c
  all_goals first
    | exact go a b c (by omega) (by omega) ⟨ha,hb,hc,hoa,hob,hoc,h⟩
    | have H := go a c b (by omega) (by omega) ⟨ha,hc,hb,hoa,hoc,hob,by linear_combination h⟩; unfold Bad at *; omega
    | have H := go b a c (by omega) (by omega) ⟨hb,ha,hc,hob,hoa,hoc,by linear_combination h⟩; unfold Bad at *; omega
    | have H := go b c a (by omega) (by omega) ⟨hb,hc,ha,hob,hoc,hoa,by linear_combination h⟩; unfold Bad at *; omega
    | have H := go c a b (by omega) (by omega) ⟨hc,ha,hb,hoc,hoa,hob,by linear_combination h⟩; unfold Bad at *; omega
    | have H := go c b a (by omega) (by omega) ⟨hc,hb,ha,hoc,hob,hoa,by linear_combination h⟩; unfold Bad at *; omega

theorem swapRep (n s a b c : ℤ) (h : Rep n s a b c) : Rep n s b a c := by
  obtain ⟨A,B,C,oa,ob,oc,e⟩ := h
  exact ⟨B,A,C,ob,oa,oc,by linear_combination e⟩

theorem cycleRep (n s a b c : ℤ) (h : Rep n s a b c) : Rep n s b c a := by
  obtain ⟨A,B,C,oa,ob,oc,e⟩ := h
  exact ⟨B,C,A,ob,oc,oa,by linear_combination e⟩

theorem rotateNorm (a b u v e : ℤ) (he : e=1 ∨ e = -1)
    (hu : 5*u=3*a+e*4*b) (hv : 5*v=4*a-e*3*b) : u^2+v^2=a^2+b^2 := by
  rcases he with rfl|rfl <;>
    have H : (5*u)^2+(5*v)^2=25*(a^2+b^2) := by rw [hu,hv]; ring
  all_goals nlinarith only [H]

theorem noPlus (n s : ℤ) (fail : ∀ a b c, Rep n s a b c → Bad s a b c) (a b c : ℤ)
    (h : Rep n s a b c) (hab : b ≤ a) : (3*a+4*b) % 5 ≠ 0 := by
  intro hdiv
  have hbad := fail a b c h
  obtain ⟨A,B,C,oa,ob,oc,e⟩ := h
  have hf := hbad.2.2.2.2.2.2
  let u := (3*a+4*b)/5
  let v := (4*a-3*b)/5
  have hu : 5*u=3*a+4*b := by dsimp [u]; omega
  have hv : 5*v=4*a-3*b := by dsimp [v]; omega
  have hn := rotateNorm a b u v 1 (Or.inl rfl) (by omega) (by omega)
  have B' := fail v u c ⟨by omega,by omega,C,by omega,by omega,oc,by nlinarith only [e,hn]⟩
  have HH := B'.2.2.2.2.2.2
  omega

theorem rotation (n s : ℤ) (fail : ∀ a b c, Rep n s a b c → Bad s a b c) (a b c : ℤ)
    (h : Rep n s a b c) (hab : b ≤ a) (hdiv : (3*a+4*b) % 5 = 0 ∨ (3*a-4*b) % 5 = 0) :
    ∃ u v : ℤ, Rep n s v u c ∧ 5*u=3*a-4*b ∧ 5*v=4*a+3*b ∧ u < v := by
  have hbad := fail a b c h
  obtain ⟨A,B,C,oa,ob,oc,e⟩ := h
  have hf := hbad.2.2.2.2.2.2
  have hdiv := hdiv.resolve_left (noPlus n s fail a b c ⟨A,B,C,oa,ob,oc,e⟩ hab)
  let u := (3*a-4*b)/5
  let v := (4*a+3*b)/5
  have hu : 5*u=3*a-4*b := by dsimp [u]; omega
  have hv : 5*v=4*a+3*b := by dsimp [v]; omega
  have hn := rotateNorm a b u v (-1) (Or.inr rfl) (by omega) (by omega)
  have hu' : 0 ≤ u := by
    by_contra! H
    have B' := fail v (-u) c ⟨by omega,by omega,C,by omega,by omega,oc,by nlinarith only [e,hn]⟩
    have HH := B'.2.2.2.2.2.2
    omega
  exact ⟨u,v,⟨by omega,hu',C,by omega,by omega,oc,by nlinarith only [e,hn]⟩,hu,hv,by omega⟩

theorem r5 (a : ℤ) : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega

theorem residues (a : ℤ) : a^2%5=0 ∨ a^2%5=1 ∨ a^2%5=4 := by
  rw [pow_two,Int.mul_emod]
  rcases r5 a with h|h|h|h|h <;> norm_num [h]

theorem oppositeRotate (a b : ℤ) (h : (a^2+b^2)%5=0) :
    (3*a+4*b)%5=0 ∨ (3*a-4*b)%5=0 := by
  simp only [Int.add_emod,pow_two,Int.mul_emod,Int.sub_emod,Int.emod_emod] at h ⊢
  rcases r5 a with ha|ha|ha|ha|ha <;> rcases r5 b with hb|hb|hb|hb|hb <;> norm_num [ha,hb] at h <;> norm_num [ha,hb]

theorem rotateTop (n s : ℤ) (fail : ∀ a b c, Rep n s a b c → Bad s a b c) (a b c : ℤ)
    (h : Rep n s a b c) (hab : b ≤ a) (hbc : c ≤ b) : (a^2+b^2)%5 ≠ 0 := by
  intro hdiv
  obtain ⟨u,v,h',hu,hv,-⟩ := rotation n s fail a b c h hab (oppositeRotate a b hdiv)
  have H := fail v u c h'
  unfold Bad at H
  omega

theorem pairRes (a b c : ℤ) (h : (a+b+c)%5=1 ∨ (a+b+c)%5=4)
    (ha : a=0 ∨ a=1 ∨ a=4) (hb : b=0 ∨ b=1 ∨ b=4) (hc : c=0 ∨ c=1 ∨ c=4)
    (ht : (a+b)%5 ≠ 0) (hza : ¬(a=0 ∧ c=0)) (hzb : ¬(b=0 ∧ c=0)) :
    (a+c)%5=0 ∧ (b+c)%5=0 := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> omega

theorem specialTriple (n s : ℤ) (fail : ∀ a b c, Rep n s a b c → Bad s a b c)
    (hmod : (4*n-s^2)%5=1 ∨ (4*n-s^2)%5=4) (a b c : ℤ) (h : Rep n s a b c) (cmin : c≤a ∧ c≤b) :
    (a^2+c^2)%5=0 ∧ (b^2+c^2)%5=0 := by
  have ht : (a^2+b^2)%5 ≠ 0 := by
    by_cases h' : b ≤ a
    · exact rotateTop n s fail a b c h h' cmin.2
    · simpa [add_comm] using rotateTop n s fail b a c (swapRep n s a b c h) (by omega) cmin.1
  have base (a b c : ℤ) (h : Rep n s a b c) (hab : b ≤ a) : ¬(a^2%5=0 ∧ b^2%5=0) := by
    rintro ⟨ha,hb⟩
    apply noPlus n s fail a b c h hab
    have self (x : ℤ) (hx : x^2%5=0) : x%5=0 := by
      rw [pow_two,Int.mul_emod] at hx
      rcases r5 x with h|h|h|h|h <;> norm_num [h] at hx <;> exact h
    have ha' := self a ha
    have hb' := self b hb
    omega
  have hza := base a c b (cycleRep n s b a c (swapRep n s a b c h)) cmin.1
  have hzb := base b c a (cycleRep n s a b c h) cmin.2
  have H := h.2.2.2.2.2.2
  have hh : ((a^2%5)+(b^2%5)+(c^2%5))%5=1 ∨ ((a^2%5)+(b^2%5)+(c^2%5))%5=4 := by
    have e : ((a^2%5)+(b^2%5)+(c^2%5))%5=(a^2+b^2+c^2)%5 := by simp only [Int.add_emod,Int.emod_emod]
    rw [e,show a^2+b^2+c^2=4*n-s^2 by linarith]
    exact hmod
  have H' := pairRes _ _ _ hh (residues a) (residues b) (residues c) (by rw [← Int.add_emod]; exact ht) hza hzb
  simpa only [← Int.add_emod] using H'

theorem stableMove (n s : ℤ) (fail : ∀ a b c, Rep n s a b c → Bad s a b c)
    (hmod : (4*n-s^2)%5=1 ∨ (4*n-s^2)%5=4) (a b c : ℤ) (h : Rep n s a b c) (hc : c≤a ∧ c≤b) :
    ∃ u v, (Rep n s v b u ∧ u≤v ∧ u≤b) ∧ 5*u=3*a-4*c := by
  have hp := (specialTriple n s fail hmod a b c h hc).1
  obtain ⟨u,v,hvu,hu,hv,huv⟩ := rotation n s fail a c b (cycleRep n s b a c (swapRep n s a b c h)) hc.1 (oppositeRotate a c hp)
  have he : (v^2+u^2)%5=0 := by
    have hz := hvu.2.2.2.2.2.2
    have hw := h.2.2.2.2.2.2
    have H : v^2+u^2 = a^2+c^2 := by linarith only [hz,hw]
    rwa [H]
  have hub : u ≤ b := by
    by_contra! hh
    exact rotateTop n s fail v u b hvu huv.le (by omega) he
  exact ⟨u,v,⟨cycleRep n s u v b (swapRep n s v u b hvu),huv.le,hub⟩,hu⟩

theorem axis (P : ℤ → ℤ → ℤ → Prop)
    (hswap : ∀ a b c, P a b c → P b a c)
    (hmove : ∀ a b c, P a b c → ∃ u v, P v b u ∧ 5*u = 3*a-4*c)
    (a b c : ℤ) (h : P a b c) : a = 3*c ∧ b = 3*c := by
  have H (k : ℕ) : ∀ a b c, P a b c → (5:ℤ)^k ∣ (a-3*c) ∧ (5:ℤ)^k ∣ (b-3*c) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step (a b c : ℤ) (h : P a b c) : (5:ℤ)^(k+1) ∣ (a-3*c) := by
        obtain ⟨u,v,huv,hu⟩ := hmove a b c h
        have e : 9*(a-3*c) = 5*((b-3*c)-(b-3*u)) := by omega
        have hd := dvd_sub (ih a b c h).2 (ih v b u huv).2
        have hd' : (5:ℤ)*5^k ∣ 9*(a-3*c) := by rw [e]; exact mul_dvd_mul_left 5 hd
        have hc : IsCoprime (5:ℤ) 9 := ⟨2,-1,by norm_num⟩
        apply (hc.pow_left (m := k+1)).dvd_of_dvd_mul_left
        simpa only [pow_succ'] using hd'
      intro a b c h
      exact ⟨step a b c h,step b a c (hswap a b c h)⟩
  have zero (x : ℤ) (h : ∀ k : ℕ, (5:ℤ)^k ∣ x) : x = 0 := by
    have hx : |x| < (5:ℤ)^(x.natAbs+1) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Nat.lt_succ_self _).trans (Nat.lt_pow_self (n := x.natAbs+1) (a := 5) (by decide))
    exact Int.eq_zero_of_abs_lt_dvd (h _) hx
  exact ⟨by have := zero (a-3*c) (fun k => (H k a b c h).1); omega,
    by have := zero (b-3*c) (fun k => (H k a b c h).2); omega⟩

theorem sqFour (x : ℤ) : x^2 % 4 = x % 2 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rw [pow_two,Int.mul_emod,show x%2=(x%4)%2 by omega]
  rcases h with h|h|h|h <;> norm_num [h]

theorem sqEight (x : ℤ) (h : x % 2 = 1) : x^2 % 8 = 1 := by
  have hh : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [pow_two,Int.mul_emod]
  rcases hh with hh|hh|hh|hh <;> norm_num [hh]

theorem makeRep (n s : ℤ) (hn : n % 2 = 1) (hs : s % 2 = 1) (a b c : ℤ)
    (he : a^2+b^2+c^2=4*n-s^2) (hp : Prim a b c) : Rep n s |a| |b| |c| ∧ Prim |a| |b| |c| := by
  have e : ((|a|%2)+(|b|%2)+(|c|%2))%4 = (4*n-s^2)%4 := by
    rw [← he]
    conv_rhs => rw [← sq_abs a,← sq_abs b,← sq_abs c]
    simp only [Int.add_emod,sqFour,Int.emod_emod]
  have hs' := sqEight s hs
  refine ⟨⟨abs_nonneg _,abs_nonneg _,abs_nonneg _,by omega,by omega,by omega,?_⟩,?_⟩
  · simpa only [sq_abs] using (show s^2+a^2+b^2+c^2=4*n by linarith)
  · intro d da db dc
    rw [Int.abs_eq_natAbs] at da db dc
    exact hp d (Int.dvd_natAbs.mp da) (Int.dvd_natAbs.mp db) (Int.dvd_natAbs.mp dc)

theorem oddOrdered (n s : ℤ) (hn : n%2=1) (hs : s%2=1) (hs0 : 0<s) (hns : s^2<n)
    (hm : (4*n-s^2)%5=1 ∨ (4*n-s^2)%5=4) : Ordered n s := by
  let q := (4*n-s^2).toNat
  have hq : (q : ℤ) = 4*n-s^2 := Int.toNat_of_nonneg (by nlinarith [sq_nonneg s])
  have hs8 := sqEight s hs
  obtain ⟨a,b,c,he,hp⟩ := threePrim q (by omega) (by omega)
  obtain ⟨h,hp⟩ := makeRep n s hn hs a b c (by rw [← hq]; exact he) hp
  generalize |a| = A, |b| = B, |c| = C at h hp
  by_contra hno
  have fail (a b c : ℤ) (h : Rep n s a b c) := bad n s a b c hs0.le hns h hs hno
  let P := fun a b c => Rep n s a b c ∧ c≤a ∧ c≤b
  have go (a b c : ℤ) (h : P a b c) (hp : Prim a b c) : False := by
    obtain ⟨ha,hb⟩ := axis P (fun a b c h => ⟨swapRep n s a b c h.1,h.2.2,h.2.1⟩)
      (fun a b c h => stableMove n s fail hm a b c h.1 h.2) a b c h
    have db := hp c ⟨3,by omega⟩ ⟨3,by omega⟩ (dvd_refl c)
    have := Int.le_of_dvd (by norm_num : (0:ℤ)<1) db
    have := (fail a b c h.1).2.2.1
    omega
  by_cases hAB : A ≤ B <;> by_cases hBC : B ≤ C <;> by_cases hAC : A ≤ C
  all_goals first
    | exact go A B C ⟨h,by omega,by omega⟩ hp
    | exact go B C A ⟨cycleRep n s A B C h,by omega,by omega⟩ (fun d e f g => hp d g e f)
    | exact go C A B ⟨cycleRep n s B C A (cycleRep n s A B C h),by omega,by omega⟩ (fun d e f g => hp d f g e)

theorem evenConstruction (n t a b c : ℤ) (hn : n % 2 = 0) (ht : 0≤t)
    (h : t^2+a^2+b^2+c^2=n) (hn' : 4*t^2<n)
    (ha : c≤a) (hb : c≤b) (hc : 0≤c) : Ordered n (2*t) := by
  have hp (u : ℤ) : u^2 % 2 = u % 2 := by
    rw [pow_two,Int.mul_emod]
    have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases hu with hu|hu <;> simp [hu]
  have hpar : (t+a+b+c) % 2 = 0 := by
    have hm := congrArg (fun u : ℤ => u % 2) h
    simp only [Int.add_emod,hp,Int.emod_emod,hn] at hm ⊢
    exact hm
  obtain ⟨x,u,v,w,hx,hu,hv,hw,hsum⟩ := transform n (2*t) (2*a) (2*b) (2*c) (by linear_combination 4*h) (by omega) (by omega) (by omega)
  have hneg : w≤0 := by
    by_contra! H
    have h1 : a^2 ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t-a by omega) (show 0 ≤ t+a by omega)]
    have h2 : b^2 ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t-b by omega) (show 0 ≤ t+b by omega)]
    have h3 : c^2 ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t-c by omega) (show 0 ≤ t+c by omega)]
    omega
  exact arrange x u v w n (2*t) hsum (by omega)
    (abs_le.mpr ⟨by omega,by omega⟩) (abs_le.mpr ⟨by omega,by omega⟩) (by omega) hneg

theorem evenOrdered (n t : ℤ) (hn : n % 2 = 0) (ht : 0≤t) (hn' : 4*t^2<n)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2=n-t^2) : Ordered n (2*t) := by
  obtain ⟨a,b,c,h⟩ := h
  have h' : t^2+|a|^2+|b|^2+|c|^2=n := by rw [sq_abs,sq_abs,sq_abs]; linarith
  have A := abs_nonneg a
  have B := abs_nonneg b
  have C := abs_nonneg c
  by_cases hab : |a|≤|b| <;> by_cases hbc : |b|≤|c| <;> by_cases hac : |a|≤|c|
  all_goals first
    | exact evenConstruction n t |a| |b| |c| hn ht h' hn' (by omega) (by omega) C
    | exact evenConstruction n t |b| |c| |a| hn ht (by linear_combination h') hn' (by omega) (by omega) A
    | exact evenConstruction n t |c| |a| |b| hn ht (by linear_combination h') hn' (by omega) (by omega) B

theorem evenGoal (n : ℕ) (hn : n%2=0) (h64 : n%64≠0) (hn' : 64<n) : Goal n := by
  have hz : (64 : ℤ) < (n : ℤ) := by exact_mod_cast hn'
  by_cases h : Forbidden n
  · obtain ⟨k,l,rfl⟩ := h
    have hk : k=1 ∨ k=2 := by
      by_cases hk : 3≤k
      · obtain ⟨j,rfl⟩ : ∃ j, k=3+j := ⟨k-3,by omega⟩
        exfalso
        apply h64
        exact Nat.mod_eq_zero_of_dvd ⟨4^j*(8*l+7),by rw [pow_add]; norm_num; ring⟩
      · interval_cases k <;> norm_num at hn ⊢ <;> omega
    have H : ∃ a b c : ℤ, a^2+b^2+c^2=(↑(4^k*(8*l+7) : ℕ) : ℤ)-4^2 := by
      rcases hk with rfl|rfl
      · obtain ⟨a,b,c,h,-⟩ := threePrim (8*l+3) (by omega) (by omega)
        refine ⟨2*a,2*b,2*c,?_⟩
        push_cast at h ⊢
        linear_combination 4*h
      · obtain ⟨a,b,c,h,-⟩ := threePrim (8*l+6) (by omega) (by omega)
        refine ⟨4*a,4*b,4*c,?_⟩
        push_cast at h ⊢
        linear_combination 16*h
    exact ⟨2,by simpa using evenOrdered _ 4 (by omega) (by norm_num) (by exact hz) H⟩
  · obtain ⟨a,b,c,he⟩ := three n h
    exact ⟨0,by simpa using evenOrdered (n : ℤ) 0 (by omega) (by norm_num) (by norm_num; omega) ⟨a,b,c,by simpa using he⟩⟩

def goodFast (n s : ℕ) : Bool :=
  (List.range (n.sqrt+1)).any fun a =>
    let c := (s-a)+(a-s)
    let V := 2*n-(a*a+c*c)
    decide (a*a+c*c ≤ 2*n) && (List.range ((V.sqrt-a)/2+1)).any fun y =>
      let b := a+2*y
      let d := (V-b*b).sqrt
      b*b+d*d == V && d%2 == c%2 && decide ((c-d)+(d-c) ≤ b+a)

theorem soundFast (n s : ℕ) (h : goodFast n s = true) : Ordered n s := by
  simp only [goodFast,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨a,-,hV,y,-,⟨hvd,hpd⟩,hbd⟩ := h
  let x : ℕ := a+y
  let b : ℕ := a+2*y
  let c : ℕ := (s-a)+(a-s)
  let V : ℕ := 2*n-(a*a+c*c)
  let d := (V-b*b).sqrt
  change a*a+c*c ≤ 2*n at hV
  change b*b+d*d=V at hvd
  change d%2=c%2 at hpd
  change (c-d)+(d-c)≤b+a at hbd
  have hv : ((V : ℕ) : ℤ) = 2*n-(a*a+c*c) := by dsimp [V]; omega
  have he : (a:ℤ)^2+(c:ℤ)^2+(b:ℤ)^2+(d:ℤ)^2=2*n := by
    have hcast : (b:ℤ)*(b:ℤ)+(d:ℤ)*(d:ℤ)=V := by exact_mod_cast hvd
    nlinarith only [hcast,hv]
  let C : ℤ := (s : ℤ)-a
  let z := (C-(d : ℤ))/2
  let w := (C+(d : ℤ))/2
  have hc : |C|=(c:ℤ) := by
    by_cases hsa : a ≤ s
    · rw [abs_of_nonneg (by dsimp [C]; omega)]
      dsimp [C,c]; omega
    · rw [abs_of_nonpos (by dsimp [C]; omega)]
      dsimp [C,c]; omega
  have hC : C^2 = (c:ℤ)^2 := by rw [← hc,sq_abs]
  have hz : 2*z=C-d := by
    dsimp [z]
    by_cases H : 0 ≤ C
    · rw [abs_of_nonneg H] at hc; omega
    · rw [abs_of_nonpos (by omega : C ≤ 0)] at hc; omega
  have hw : 2*w=C+d := by
    dsimp [w]
    by_cases H : 0 ≤ C
    · rw [abs_of_nonneg H] at hc; omega
    · rw [abs_of_nonpos (by omega : C ≤ 0)] at hc; omega
  have he' : (x:ℤ)^2+(y:ℤ)^2+z^2+w^2=n := by
    have hz' : (2*z)^2=(C-d)^2 := by rw [hz]
    have hw' : (2*w)^2=(C+d)^2 := by rw [hw]
    simp only [x,b,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
    nlinarith only [he,hC,hz',hw']
  have hxy : (y:ℤ) ≤ x := by dsimp [x]; omega
  have hsum : (x:ℤ)-y+z+w=s := by dsimp [x,C] at *; omega
  have hbnd : ((c:ℤ)-(d:ℤ) ≤ 2*(x:ℤ)) ∧ ((d:ℤ)-(c:ℤ) ≤ 2*(x:ℤ)) := by dsimp [x,b] at *; omega
  by_cases H : 0 ≤ C
  · have hzw : |z|≤|w| := by rw [abs_of_nonneg (by omega : 0≤w)]; exact abs_le.mpr ⟨by omega,by omega⟩
    rw [abs_of_nonneg H] at hc
    exact ⟨x,y,z,w,he',by positivity,hxy,abs_le.mpr ⟨by omega,by omega⟩,hzw,hsum⟩
  · have hwz : |w|≤|z| := by rw [abs_of_nonpos (by omega : z≤0)]; exact abs_le.mpr ⟨by omega,by omega⟩
    rw [abs_of_nonpos (by omega : C≤0)] at hc
    exact ⟨x,y,w,z,by linear_combination he',by positivity,hxy,abs_le.mpr ⟨by omega,by omega⟩,hwz,by omega⟩

def test (n : ℕ) : Bool :=
  if n % 2 = 0 then goodFast n 0 || goodFast n 8 else goodFast n 1 || goodFast n 27 || goodFast n 125

theorem soundTest (n : ℕ) (h : test n = true) : Goal n := by
  unfold test at h
  split at h
  · simp only [Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,by simpa using soundFast n 0 h⟩
    · exact ⟨2,by norm_num; exact soundFast n 8 h⟩
  · rcases (by simpa [Bool.or_eq_true,or_assoc] using h : goodFast n 1 = true ∨ goodFast n 27 = true ∨ goodFast n 125 = true) with h|h|h
    · exact ⟨1,by simpa using soundFast n 1 h⟩
    · exact ⟨3,by norm_num; exact soundFast n 27 h⟩
    · exact ⟨5,by norm_num; exact soundFast n 125 h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem small : ∀ j : Fin 8, (List.range 100).all (fun k => test (100*j.val+k)) = true := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem other : ∀ j : Fin 16, (List.range 100).all (fun k => test (10*(100*j.val+k)+1) && test (10*(100*j.val+k)+9)) = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem lowGoal (n : ℕ) (h : n<800) : Goal n := by
  apply soundTest
  have H := List.all_eq_true.mp (small ⟨n/100,by omega⟩) (n%100) (List.mem_range.mpr (by omega))
  simpa only [show 100*(n/100)+n%100=n by omega] using H

theorem midGoal (n : ℕ) (hn : n ≤ 15625) (h : n%10=1 ∨ n%10=9) : Goal n := by
  let m := n/10
  have H := List.all_eq_true.mp (other ⟨m/100,by dsimp [m]; omega⟩) (m%100) (List.mem_range.mpr (by omega))
  have H' : (test (10*m+1) && test (10*m+9)) = true := by simpa only [show 100*(m/100)+m%100=m by omega] using H
  simp only [Bool.and_eq_true] at H'
  apply soundTest
  rcases h with h|h
  · rw [show n=10*m+1 by dsimp [m]; omega]; exact H'.1
  · rw [show n=10*m+9 by dsimp [m]; omega]; exact H'.2

theorem oddGoal (n : ℕ) (h : n%2=1) : Goal n := by
  by_cases hlo : n<800
  · exact lowGoal n hlo
  by_cases hmid : n%10=1 ∨ n%10=9
  · by_cases H : n ≤ 15625
    · exact midGoal n H hmid
    · refine ⟨5,?_⟩
      norm_num
      apply oddOrdered _ _ (by omega) (by norm_num) (by norm_num) (by norm_num; omega)
      omega
  · have hcases : n%5=0 ∨ n%5=2 ∨ n%5=3 := by omega
    rcases hcases with hh|hh|hh
    · refine ⟨1,?_⟩
      norm_num
      exact oddOrdered _ _ (by omega) (by norm_num) (by norm_num) (by norm_num; omega) (by omega)
    · refine ⟨3,?_⟩
      norm_num
      exact oddOrdered _ _ (by omega) (by norm_num) (by norm_num) (by norm_num; omega) (by omega)
    · refine ⟨1,?_⟩
      norm_num
      exact oddOrdered _ _ (by omega) (by norm_num) (by norm_num) (by norm_num; omega) (by omega)

theorem allGoal (n : ℕ) : Goal n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n<800
    · exact lowGoal n h
    by_cases h64 : n%64=0
    · let j := n/64
      have hnj : n=64*j := by dsimp [j]; omega
      obtain ⟨m,hm⟩ := ih j (by dsimp [j]; omega)
      refine ⟨2*m,?_⟩
      have H := scale (j : ℤ) ((m : ℤ)^3) 8 (by norm_num) hm
      rw [hnj]
      push_cast
      convert H using 1 <;> ring
    · by_cases h2 : n%2=0
      · exact evenGoal n h2 h64 (by omega)
      · exact oddGoal n (by omega)

end OMA.CubeFour

theorem OMA.solution : type_of% @OMA.S_oeis_a273458.main := by
  intro n
  obtain ⟨m,x,y,z,w,h,hy,hyx,hzx,hzw,hs⟩ := OMA.CubeFour.allGoal n
  exact ⟨x,y,z,w,h,hy,hyx,hzx,hzw,m,hs⟩