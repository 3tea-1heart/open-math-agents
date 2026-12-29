import OMAStatements.S_oeis_a396563
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! # Cauchy–Binet over a finite ordered intermediate index

An injective selection of columns has a unique increasing enumeration
and a permutation. Noninjective selections have repeated columns.
-/

namespace Conjectures.StirlingMinors
open Finset Matrix Function Equiv Classical
noncomputable section

abbrev Selection (l m : ℕ) := {s : Finset (Fin l) // s.card=m}

def index {l m : ℕ} (s : Selection l m) : Fin m ↪o Fin l := s.val.orderEmbOfFin s.property

private def enumerate {l m : ℕ} (q : Selection l m × Perm (Fin m)) :
    {f : Fin m → Fin l // Injective f} :=
  ⟨fun i => index q.1 (q.2 i),(index q.1).injective.comp q.2.injective⟩

private theorem enum_image {l m : ℕ} (s : Selection l m) (p : Perm (Fin m)) :
    univ.image ((enumerate (s,p)).val)=s.val := by
  change univ.image ((index s) ∘ p)=s.val
  rw [← image_image,image_univ_equiv]
  exact image_orderEmbOfFin_univ _ _

private theorem enumeration {l m : ℕ} : Bijective (@enumerate l m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨s,p⟩ ⟨t,q⟩ eq
    have same := congrArg (fun a : {f : Fin m → Fin l // Injective f} => univ.image a.val) eq
    rw [enum_image,enum_image] at same
    have st : s=t := Subtype.ext same
    subst t
    congr 1
    apply Equiv.ext
    intro i
    exact (index s).injective (congrFun (congrArg Subtype.val eq) i)
  · rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin l))]
    simp [Selection,Fintype.card_perm,Nat.descFactorial_eq_factorial_mul_choose,mul_comm]

private theorem det_expand {m l : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin l) (Fin m) R) :
    (A*B).det=∑ f : Fin m → Fin l,(A.submatrix id f).det*(∏ i,B (f i) i) := by
  simp only [det_apply',mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib]
  simp only [submatrix_apply,id_eq];ring

theorem cauchy_binet {m l : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin l) (Fin m) R) :
    (A*B).det=∑ s : Selection l m,(A.submatrix id (index s)).det*(B.submatrix (index s) id).det := by
  let w (f : Fin m → Fin l) := (A.submatrix id f).det*(∏ i,B (f i) i)
  have vanish (f : Fin m → Fin l) (h : ¬Injective f) : w f=0 := by
    simp only [Injective] at h
    push_neg at h
    obtain ⟨i,j,hij,ne⟩:=h
    have de : (A.submatrix id f).det=0 := det_zero_of_column_eq ne (fun _ => by simp [hij])
    simp [w,de]
  rw [det_expand]
  change (∑ f,w f)=_
  calc
    _ = ∑ f ∈ univ.filter Injective,w f := (sum_subset (filter_subset _ _) (fun f _ h => vanish f (by simpa using h))).symm
    _ = ∑ f : {f : Fin m → Fin l // Injective f}, w f := by rw [← Finset.sum_subtype_eq_sum_filter];simp
    _ = ∑ q : Selection l m × Perm (Fin m), w (enumerate q).val :=
      (Fintype.sum_equiv (Equiv.ofBijective enumerate enumeration) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro s _
      rw [det_apply' (B.submatrix _ _),mul_sum]
      apply sum_congr rfl
      intro p _
      have de := det_permute' p (A.submatrix id (index s))
      change (A.submatrix id (fun i => index s (p i))).det * _ = _
      change (A.submatrix id (fun i => index s (p i))).det = _ at de
      rw [de]
      simp only [enumerate,submatrix_apply,id_eq]
      ring

/-! Increasing m-subsets of [1,n+m] correspond exactly to chains
n ≥ j₁ ≥ ⋯ ≥ jₘ ≥ 0 via sₜ = n+t−jₜ. -/

open scoped fwdDiff
export OMA.S_oeis_a396563 (Chain square original height node spread piece summand prediction)

private theorem slack {m l : ℕ} (e : Fin m ↪o Fin l) :
    Monotone (fun i : Fin m => ((e i).val:ℤ)-i.val) := by
  cases m with
  | zero => intro i;exact Fin.elim0 i
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h : (e i.castSucc).val < (e i.succ).val := e.strictMono i.castSucc_lt_succ
    simp only [Fin.val_succ,Fin.val_castSucc]
    omega

private theorem bounds {m n : ℕ} (e : Fin m ↪o Fin (n+m)) (i : Fin m) :
    i.val ≤ (e i).val ∧ (e i).val ≤ n+i.val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have lo := slack e (Fin.zero_le i)
    have hi := slack e (Fin.le_last i)
    simp only [Fin.val_zero,Fin.val_last] at lo hi
    omega

def toChain {m n : ℕ} (s : Selection (n+m) m) : Chain n m :=
  ⟨fun i => ⟨n+i.val-(index s i).val,by have:=bounds (index s) i;omega⟩,
   fun i j ij => by
     have h:=slack (index s) ij
     dsimp only at h
     change n+j.val-(index s j).val ≤ n+i.val-(index s i).val
     omega⟩

def nodeIndex {m n : ℕ} (a : Chain n m) : Fin m ↪o Fin (n+m) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨n+i.val-(a.val i).val,by have:=i.isLt;omega⟩)
    (by intro i j ij
        have d : (a.val j).val ≤ (a.val i).val := a.property ij.le
        have b:=(a.val i).isLt
        change n+i.val-(a.val i).val < n+j.val-(a.val j).val
        have lt : i.val<j.val := ij
        omega)

def fromChain {m n : ℕ} (a : Chain n m) : Selection (n+m) m :=
  ⟨univ.image (nodeIndex a),by rw [card_image_of_injective _ (nodeIndex a).injective,card_univ,Fintype.card_fin]⟩

theorem index_fromChain {m n : ℕ} (a : Chain n m) :
    index (fromChain a)=nodeIndex a :=
  (orderEmbOfFin_unique' (fromChain a).property
    (f:=nodeIndex a) (fun i => mem_image_of_mem _ (mem_univ i))).symm

def chainEquiv (n m : ℕ) : Selection (n+m) m ≃ Chain n m where
  toFun := toChain
  invFun := fromChain
  left_inv s := by
    apply Subtype.ext
    change univ.image (nodeIndex (toChain s))=s.val
    have eq : (nodeIndex (toChain s) : Fin m → Fin (n+m))=(index s : Fin m → Fin (n+m)) := by
      funext i;apply Fin.ext
      change n+i.val-(n+i.val-(index s i).val)=(index s i).val
      have:=bounds (index s) i;omega
    rw [eq];exact image_orderEmbOfFin_univ _ _
  right_inv a := by
    apply Subtype.ext;funext i;apply Fin.ext
    change n+i.val-(index (fromChain a) i).val=(a.val i).val
    rw [index_fromChain]
    change n+i.val-(n+i.val-(a.val i).val)=(a.val i).val
    have:=(a.val i).isLt;omega

theorem index_node {m n : ℕ} (s : Selection (n+m) m) (i : Fin m) :
    (index s i).val=n+i.val-((chainEquiv n m s).val i).val := by
  change (index s i).val=n+i.val-(n+i.val-(index s i).val)
  have:=bounds (index s) i;omega

/-! # Complementary corner minors of triangular inverse matrices

Augment the chosen columns by identity columns. Expanding along those
columns gives both corner minors, with the sign of the block interchange.
-/
section
variable {R : Type*} [CommRing R]

/-- Insert m identity columns after a ordinary columns. -/
private def border (L a m : ℕ) (u : ℕ → ℕ → R) : Matrix (Fin L) (Fin L) R :=
  of fun i j => if j.val<a then u i.val j.val else if j.val<a+m then
    (if i.val+a=j.val then 1 else 0) else u i.val (j.val-m)

private theorem border_det (k m a : ℕ) (ha : a≤k) (u : ℕ → ℕ → R) :
    (border (k+m) a m u).det=(-1:R)^(a*m)*(square k (fun i j => u (m+i) j)).det := by
  induction m generalizing u with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,one_mul,Nat.zero_add]
    congr 1;ext i j;simp [border,square]; omega
  | succ m ih =>
    change (border ((k+m)+1) a (m+1) u).det=_
    let col : Fin (k+m+1) := ⟨a,by omega⟩
    rw [det_succ_column _ col,sum_eq_single (0:Fin (k+m+1))]
    · have e : (border ((k+m)+1) a (m+1) u).submatrix (0:Fin ((k+m)+1)).succAbove col.succAbove =
          border (k+m) a m (fun i j => u (i+1) j) := by
        ext i j
        by_cases hj : j.val<a
        · have hh : j.castSucc<col := hj
          simp [border,Fin.succAbove_of_castSucc_lt _ _ hh,hj]
        · have hh : col≤j.castSucc := le_of_not_gt hj
          have nh : ¬j.val+1<a := by omega
          have eq : i.val+1+a=j.val+1 ↔ i.val+a=j.val := by omega
          simp [border,Fin.succAbove_of_le_castSucc _ _ hh,hj,nh,eq,
            ← Nat.add_assoc a m 1,Nat.add_sub_add_right]
      rw [e,ih]
      have ee : square k (fun i j => u (m+i+1) j)=square k (fun i j => u (m+1+i) j) := by
        congr 1;funext i j;congr 1;omega
      rw [ee]
      have he : a<a+(m+1) := by omega
      simp only [border,of_apply,col,Fin.val_zero,Nat.zero_add,lt_irrefl,if_false,he,if_true,mul_one,Nat.mul_succ,pow_add]
      ring
    · intro i _ h
      have nz : i.val ≠ 0 := fun h' => h (Fin.ext h')
      have ne : i.val+a ≠ a := by omega
      simp [border,col,ne,nz]
    · simp

theorem complementary_corners (m k : ℕ) (T U : ℕ → ℕ → R)
    (hT : (square (m+k) T).det=1) (inv : square (m+k) T * square (m+k) U=1) :
    (square k (fun i j => T (m+i) j)).det=
      (-1:R)^(m*k)*(square m (fun i j => U (k+i) j)).det := by
  let L:=m+k
  have h : square L T * border L m k U=border L 0 m T := by
    ext i j
    by_cases hj : j.val<m
    · have e := congrFun (congrFun inv i) j
      simpa only [Matrix.mul_apply,square,border,of_apply,hj,Nat.not_lt_zero,Nat.zero_add,Nat.add_zero,if_false,if_true,
        Matrix.one_apply,Fin.ext_iff] using e
    · let c : Fin L := ⟨j.val-m,by have:=j.isLt;omega⟩
      have hiff (x : Fin L) : x.val+m=j.val ↔ x=c := by
        rw [Fin.ext_iff];dsimp [c];omega
      have lt : j.val<m+k := j.isLt
      simp [mul_apply,border,square,hj,lt,hiff,c]
  have l : (border L 0 m T).det=(square k (fun i j => T (m+i) j)).det := by
    have aux (a : ℕ) (ha : a=k+m) : (border a 0 m T).det=(square k (fun i j => T (m+i) j)).det := by
      subst a; simpa using border_det k m 0 (Nat.zero_le k) T
    exact aux L (Nat.add_comm m k)
  rw [←l,←h,det_mul,hT,one_mul]
  exact border_det m k m le_rfl U

end

/-! # Signed Stirling coefficients and their inverse

The coefficients of the falling factorial polynomial are signed Stirling
numbers of the first kind. Taking finite differences at zero extracts
the coefficient of each binomial polynomial, yielding a triangular inverse.
-/

def signedFirst (r j : ℕ) : ℚ := (-1:ℚ)^(r+j)*r.stirlingFirst j
def diffWeight (h s : ℕ) : ℚ := (-1:ℚ)^(h-s)*h.choose s
def second (r h : ℕ) : ℚ := (∑ s∈range (h+1),diffWeight h s*(s:ℚ)^r)/h.factorial

theorem first_zero {r j : ℕ} (h : r<j) : signedFirst r j=0 := by
  simp [signedFirst,Nat.stirlingFirst_eq_zero_of_lt h]

theorem first_diag (r : ℕ) : signedFirst r r=1 := by simp [signedFirst,Nat.stirlingFirst_self,pow_add,← mul_pow]

theorem first_rec (r j : ℕ) : signedFirst (r+1) (j+1)=signedFirst r j-(r:ℚ)*signedFirst r (j+1) := by
  simp only [signedFirst,Nat.stirlingFirst_succ_succ,Nat.cast_add,Nat.cast_mul,
    show r+1+(j+1)=(r+j)+2 by omega,Nat.add_assoc r j 1,pow_succ,pow_add]
  ring

private theorem falling_step (x r : ℕ) :
    (x.descFactorial (r+1):ℚ)=((x:ℚ)-r)*(x.descFactorial r:ℚ) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  by_cases h : r≤x
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)];simp

theorem evaluate_first (r x : ℕ) :
    (∑ j∈range (r+1),signedFirst r j*(x:ℚ)^j)=x.descFactorial r := by
  induction r with
  | zero => simp [signedFirst]
  | succ r ih =>
    rw [sum_range_succ']
    simp only [first_rec,pow_succ,sub_mul,sum_sub_distrib]
    have z : signedFirst (r+1) 0=0 := by simp [signedFirst]
    rw [z,zero_mul,add_zero,falling_step]
    have hsum : (∑ j∈range (r+1), signedFirst r j*(x:ℚ)^j*x)=x.descFactorial r*(x:ℚ) := by rw [← sum_mul,ih]
    have tail : (∑ j∈range (r+1),signedFirst r (j+1)*(x:ℚ)^(j+1))=
        (∑ j∈range (r+1),signedFirst r j*(x:ℚ)^j)-signedFirst r 0 := by
      have h := sum_range_succ' (fun j => signedFirst r j*(x:ℚ)^j) (r+1)
      rw [sum_range_succ,first_zero (by omega),zero_mul,add_zero,pow_zero,mul_one] at h
      linarith
    have zeroTerm : (r:ℚ)*signedFirst r 0=0 := by cases r <;> simp [signedFirst]
    have hz : (∑ j∈range (r+1), signedFirst r j*((x:ℚ)^j*x))=x.descFactorial r*(x:ℚ) := by simpa [mul_assoc] using hsum
    rw [hz]
    simp_rw [mul_assoc (r:ℚ),← pow_succ]
    rw [←mul_sum,tail,ih]
    linear_combination zeroTerm

theorem evaluate_first_range {r L : ℕ} (hr : r<L) (x : ℕ) :
    (∑ j∈range L,signedFirst r j*(x:ℚ)^j)=x.descFactorial r := by
  rw [←evaluate_first r x]
  apply (sum_subset (range_mono hr) (fun j _ hj => ?_)).symm
  rw [first_zero (by simpa using hj),zero_mul]

theorem difference_choose (r h : ℕ) :
    (∑ s∈range (h+1),diffWeight h s*(s.choose r:ℚ))=if h=r then 1 else 0 := by
  have e:=fwdDiff_iter_choose_zero r h
  rw [fwdDiff_iter_eq_sum_shift] at e
  simp only [nsmul_one,zero_add,zsmul_eq_mul] at e
  unfold diffWeight
  exact_mod_cast e

theorem second_zero {r h : ℕ} (hr : r<h) : second r h=0 := by
  have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R:=ℚ) hr) 0
  rw [fwdDiff_iter_eq_sum_shift] at e
  simp only [nsmul_one,zero_add,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Pi.zero_apply] at e
  simp [second,diffWeight,e]

theorem orthogonal {r L : ℕ} (hr : r<L) (h : ℕ) :
    (∑ j∈range L,signedFirst r j*second j h)=if r=h then 1 else 0 := by
  let F : ℕ → ℕ → ℚ := fun j s => diffWeight h s*(signedFirst r j*(s:ℚ)^j)
  calc
    _ = (∑ j∈range L,∑ s∈range (h+1), F j s)/h.factorial := by
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      rw [second,mul_div_assoc',mul_sum]
      congr 1
      apply sum_congr rfl
      intro s _;dsimp [F];ring
    _ = (∑ s∈range (h+1), diffWeight h s*(s.descFactorial r:ℚ))/h.factorial := by
      rw [sum_comm];congr 1;apply sum_congr rfl;intro s _
      dsimp [F];rw [←mul_sum,evaluate_first_range hr]
    _ = (r.factorial:ℚ)*(∑ s∈range (h+1),diffWeight h s*(s.choose r:ℚ))/h.factorial := by
      simp_rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_left_comm (diffWeight h _)]
      rw [mul_sum]
    _ = _ := by rw [difference_choose];by_cases hh : r=h <;> simp [hh,Ne.symm,eq_comm,Nat.factorial_ne_zero]

/-! Complementary minors exchange the shifted first-kind determinant for
a determinant of finite differences of powers of order m. -/

def signedBlock (n i j : ℕ) := signedFirst (n+i+1) (n+j+1)
def secondBlock (n i j : ℕ) := second (n+i+1) (n+j+1)

theorem triangular_block (n L : ℕ) : (square L (signedBlock n)).det=1 := by
  rw [det_of_isLowerTriangular]
  · simp [square,signedBlock,first_diag]
  · intro i j hij
    apply first_zero
    change i.val<j.val at hij
    omega

theorem inverse_block (n L : ℕ) : square L (signedBlock n)*square L (secondBlock n)=1 := by
  ext i j
  let f (v : ℕ) := signedFirst (n+i+1) v*second v (n+j+1)
  have big:=orthogonal (r:=n+i.val+1) (L:=(n+1)+L) (by have:=i.isLt;omega) (n+j.val+1)
  change (∑ v∈range ((n+1)+L), f v)=_ at big
  rw [sum_range_add] at big
  have small : (∑ v∈range (n+1), f v)=0 := by
    apply sum_eq_zero;intro v hv
    have lt:=mem_range.mp hv
    simp [f,second_zero (show v<n+j.val+1 by omega)]
  rw [small,zero_add] at big
  rw [mul_apply,one_apply]
  simp only [square,signedBlock,secondBlock,of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun v => signedFirst (n+i.val+1) (n+v+1)*second (n+v+1) (n+j.val+1)) L]
  simpa only [f,square,signedBlock,secondBlock,of_apply,Nat.add_right_cancel_iff,Nat.add_left_cancel_iff,Fin.val_inj,
    Nat.add_right_comm n 1] using big

private theorem signs (i j n m : ℕ) :
    signedFirst (n+(m+i)+1) (n+j+1) =
      ((-1:ℚ)^m*(-1:ℚ)^i)*(-1:ℚ)^j*((n+m+i+1).stirlingFirst (n+j+1):ℚ) := by
  unfold signedFirst
  rw [show n+(m+i)+1+(n+j+1)=(n+n)+(m+i+j)+2 by omega]
  simp only [pow_add,←mul_pow,neg_mul_neg,one_mul,one_pow]
  ring_nf

private theorem scale {r : ℕ} (u v : Fin r → ℚ) (A : Matrix (Fin r) (Fin r) ℚ) :
    (of (fun i j => u i*(v j*A i j))).det=(∏ i,u i)*(∏ j,v j)*A.det := by
  let B := of (fun i j => v j*A i j)
  change (of (fun i j => u i*B i j)).det=_
  rw [det_mul_column u B,mul_assoc]
  exact congrArg ((∏ i,u i)*·) (det_mul_row v A)

theorem sign_removal (n k m : ℕ) :
    (square k (fun i j => signedBlock n (m+i) j)).det=(-1:ℚ)^(m*k)*original n k m := by
  let A := square k (fun i j => ((n+m+i+1).stirlingFirst (n+j+1):ℚ))
  let v (i : Fin k) : ℚ := (-1:ℚ)^i.val
  have e : square k (fun i j => signedBlock n (m+i) j)=
      of (fun i j : Fin k => (-1:ℚ)^m*v i * (v j*A i j)) := by
    ext i j;simpa only [square,signedBlock,A,v,of_apply,mul_assoc] using signs i j n m
  rw [e,scale (fun i => (-1:ℚ)^m*v i) v A,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,←pow_mul,mul_assoc _ (∏ i,v i) (∏ i,v i),←prod_mul_distrib]
  simp [v,←mul_pow,A,original]

theorem original_as_second (n k m : ℕ) :
    original n k m=(square m (fun i j => secondBlock n (k+i) j)).det := by
  have e:=complementary_corners m k (signedBlock n) (secondBlock n)
    (triangular_block n _) (inverse_block n _)
  rw [sign_removal] at e
  exact mul_left_cancel₀ (by positivity : (-1:ℚ)^(m*k) ≠ 0) e

/-! A Vandermonde determinant with falling instead of ordinary powers,
written in descending column order. The change of basis is triangular
with unit diagonal. -/

def delta {m : ℕ} (v : Fin m → ℚ) : ℚ := ∏ i : Fin m,∏ j∈Ioi i,(v j-v i)

def fallingMatrix {m : ℕ} (t : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  of fun i j => ((t i).descFactorial j.rev.val:ℚ)

theorem falling_determinant {m : ℕ} (t : Fin m → ℕ) :
    (fallingMatrix t).det=∏ i : Fin m,∏ j∈Ioi i,((t i:ℚ)-(t j:ℚ)) := by
  let P := projVandermonde (fun _ : Fin m => (1:ℚ)) (fun i => (t i:ℚ))
  let V : Matrix (Fin m) (Fin m) ℚ := of fun i j => signedFirst j.rev.val i.rev.val
  have eq : P*V=fallingMatrix t := by
    ext i j
    rw [mul_apply]
    simp only [P,V,projVandermonde,rectVandermonde,of_apply,one_pow,one_mul,fallingMatrix]
    have rr := Equiv.sum_comp (Fin.revPerm (n:=m)) (fun x : Fin m => signedFirst j.rev.val x.val*(t i:ℚ)^x.val)
    simp only [Fin.revPerm_apply] at rr
    simp_rw [mul_comm ((t i:ℚ)^_)]
    rw [rr,Fin.sum_univ_eq_sum_range (fun v => signedFirst j.rev.val v*(t i:ℚ)^v) m,evaluate_first_range j.rev.isLt]
  have hv : V.det=1 := by
    rw [det_of_isLowerTriangular]
    · simp [V,first_diag]
    · intro i j hij
      exact first_zero (show j.rev.val < i.rev.val from Fin.rev_lt_rev.mpr hij)
  rw [←eq,det_mul,hv,mul_one,det_projVandermonde]
  simp

theorem complement_falling_det {m L : ℕ} (s : Fin m → ℕ) (hs : ∀ i,s i≤L) :
    (fallingMatrix (fun i => L-s i)).det=delta (fun i => (s i:ℚ)) := by
  rw [falling_determinant,delta]
  apply prod_congr rfl;intro i _
  apply prod_congr rfl;intro j _
  rw [Nat.cast_sub (hs i),Nat.cast_sub (hs j)];ring

/-! The finite difference matrix factors through the evaluation nodes
1,…,n+m. Both selected minors are explicit Vandermonde determinants. -/

def powerMatrix (n k m : ℕ) : Matrix (Fin m) (Fin (n+m)) ℚ :=
  of fun i t => ((t.val+1:ℕ):ℚ)^(n+k+i.val+1)

def differenceMatrix (n m : ℕ) : Matrix (Fin (n+m)) (Fin m) ℚ :=
  of fun t j => diffWeight (n+j.val+1) (t.val+1)/((n+j.val+1).factorial:ℚ)

theorem second_factor (n k m : ℕ) :
    square m (fun i j => secondBlock n (k+i) j)=powerMatrix n k m*differenceMatrix n m := by
  ext i j
  let h:=n+j.val+1
  let r:=n+k+i.val+1
  let f (s : ℕ) := diffWeight h s*(s:ℚ)^r
  have hl : h ≤ n+m := by dsimp [h];have:=j.isLt;omega
  have zero : f 0=0 := by simp [f,r]
  have add : (∑ s∈range (n+m+1),f s)=∑ s∈range (h+1),f s := by
    apply (sum_subset (range_mono (by omega)) (fun s _ hs => ?_)).symm
    have lt : h<s := by simp only [mem_range,not_lt] at hs;omega
    simp [f,diffWeight,Nat.choose_eq_zero_of_lt lt]
  rw [sum_range_succ',zero,add_zero] at add
  rw [mul_apply]
  simp only [square,of_apply,secondBlock,powerMatrix,differenceMatrix,second]
  rw [show n+(k+i.val)+1=n+k+i.val+1 by omega]
  change (∑ s∈range (h+1),f s)/(h.factorial:ℚ)=
    ∑ t : Fin (n+m),((t.val+1:ℕ):ℚ)^r*(diffWeight h (t.val+1)/(h.factorial:ℚ))
  rw [←add,sum_div,Fin.sum_univ_eq_sum_range (fun t => ((t+1:ℕ):ℚ)^r*(diffWeight h (t+1)/(h.factorial:ℚ))) (n+m)]
  apply sum_congr rfl;intro s _;dsimp [f];ring

theorem power_minor (n k m : ℕ) (e : Fin m → Fin (n+m)) :
    ((powerMatrix n k m).submatrix id e).det=
      (∏ i : Fin m,((e i).val+1:ℚ)^(n+k+1))*delta (fun i => (e i).val+1) := by
  let s (i : Fin m) : ℚ := (e i).val+1
  have eq : (powerMatrix n k m).submatrix id e=of (fun i j : Fin m =>
      s j^(n+k+1)*(vandermonde s).transpose i j) := by
    ext i j
    simp only [powerMatrix,submatrix_apply,id_eq,of_apply,s,Nat.cast_add,Nat.cast_one,transpose_apply,vandermonde_apply]
    rw [←pow_add];congr 1;omega
  rw [eq,det_mul_row,det_transpose,det_vandermonde]
  rfl

theorem parity_shift (h s : ℕ) (lt : s≤h) :
    (-1:ℚ)^(h-s)=(-1:ℚ)^h*(-1:ℚ)^s := by
  nth_rw 2 [← Nat.sub_add_cancel lt]
  rw [pow_add,mul_assoc,←mul_pow];simp

theorem difference_entry {L h s : ℕ} (hh : h≤L) (hs : s≤L) :
    diffWeight h s/(h.factorial:ℚ) =
      ((-1:ℚ)^s/((s.factorial:ℚ)*(L-s).factorial))*
      ((-1:ℚ)^h*((L-s).descFactorial (L-h):ℚ)) := by
  by_cases sh : s≤h
  · have fst : (h.choose s:ℚ)*s.factorial*(h-s).factorial=h.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial sh
    have d : L-h≤L-s := by omega
    have snd : ((h-s).factorial:ℚ)*(L-s).descFactorial (L-h)=(L-s).factorial := by
      have e:=Nat.factorial_mul_descFactorial d
      rw [show L-s-(L-h)=h-s by omega] at e
      exact_mod_cast e
    rw [diffWeight,parity_shift h s sh]
    field_simp
    linear_combination -(h.choose s:ℚ)*(s.factorial:ℚ)*snd
      + ((L-s).descFactorial (L-h):ℚ)*fst
  · have gt : L-s<L-h := by omega
    simp [diffWeight,Nat.choose_eq_zero_of_lt (lt_of_not_ge sh),Nat.descFactorial_eq_zero_iff_lt.mpr gt]

theorem difference_minor (n m : ℕ) (e : Fin m → Fin (n+m)) :
    ((differenceMatrix n m).submatrix e id).det=
      (∏ i : Fin m,(-1:ℚ)^((e i).val+1)/((((e i).val+1).factorial:ℚ)*(n+m-((e i).val+1)).factorial))*
      (∏ j : Fin m,(-1:ℚ)^(n+j.val+1))*delta (fun i => (e i).val+1) := by
  let L:=n+m
  let s (i : Fin m):ℕ:=(e i).val+1
  let t (i : Fin m):ℕ:=L-s i
  let h (j : Fin m):ℕ:=n+j.val+1
  let v (i : Fin m):ℚ:=(-1:ℚ)^(s i)/((s i).factorial*(t i).factorial:ℚ)
  let w (j : Fin m):ℚ:=(-1:ℚ)^(h j)
  have hs (i) : s i≤L := (e i).isLt
  have hh (j) : h j≤L := by dsimp [h,L];have:=j.isLt;omega
  have eq : (differenceMatrix n m).submatrix e id=
      of (fun i j => v i*(w j*fallingMatrix t i j)) := by
    ext i j
    have z:=difference_entry (hh j) (hs i)
    have je : L-h j=j.rev.val := by simp [L,h,Fin.val_rev];omega
    rw [je] at z
    exact z
  rw [eq,scale v w (fallingMatrix t),complement_falling_det s hs]
  simp only [s,v,t,L,w,h,Nat.cast_add,Nat.cast_one]

/-! # Kurkov's determinant of shifted unsigned Stirling numbers

The determinant of order k is expressed as an m-fold sum over weakly
decreasing indices between zero and n. All three parameters may be zero.
-/

private theorem node_eq {n m : ℕ} (a : Chain n m) (i : Fin m) :
    node a i=n+i.val-height a i+1 := by
  have h:=(a.val i).isLt;unfold node height;omega

private theorem node_index {n m : ℕ} (s : Selection (n+m) m) (i : Fin m) :
    (index s i).val+1=node (chainEquiv n m s) i := by
  rw [node_eq,index_node];rfl

private theorem delta_square {n m : ℕ} (a : Chain n m) :
    (delta (fun i => (node a i:ℚ)))^2=spread a := by
  unfold delta spread
  rw [← prod_pow]
  apply prod_congr rfl;intro i _
  rw [← prod_pow]
  apply prod_congr rfl;intro j _
  have h (x : Fin m) : height a x≤n+x.val+1 := by have:=(a.val x).isLt;unfold height;omega
  simp only [node,Nat.cast_sub (h _),Nat.cast_add,Nat.cast_one]
  ring

private theorem entry_product {n m : ℕ} (k : ℕ) (a : Chain n m) (i : Fin m) :
    ((node a i:ℚ)^(n+k+1)*
      ((-1:ℚ)^(node a i)/(((node a i).factorial:ℚ)*(n+m-node a i).factorial)))*
      (-1:ℚ)^(n+i.val+1)=(-1:ℚ)^(height a i)*piece k a i/((n+i.val).factorial:ℚ) := by
  have le : height a i≤n+i.val := by have:=(a.val i).isLt;unfold height;omega
  have pos := node_eq a i
  have tail : n+m-node a i=height a i+m-(i.val+1) := by have:=i.isLt;omega
  have sub : n+i.val+1-node a i=height a i := by omega
  have sign := parity_shift (n+i.val+1) (node a i) (by omega)
  rw [sub,mul_comm] at sign
  have f : ((n+i.val-height a i).factorial:ℚ)*(n+i.val).descFactorial (height a i)=(n+i.val).factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial le
  rw [sign,tail,piece,←f,pos,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have df : 0<(n+i.val).descFactorial (height a i) := Nat.descFactorial_pos.mpr le
  field_simp
  <;> ring

private theorem term_identification (n k m : ℕ) (s : Selection (n+m) m) :
    ((powerMatrix n k m).submatrix id (index s)).det*
      ((differenceMatrix n m).submatrix (index s) id).det=
        summand k (chainEquiv n m s)/(∏ i : Fin m,((n+i.val).factorial:ℚ)) := by
  let a:=chainEquiv n m s
  rw [power_minor,difference_minor]
  have nd (i : Fin m) : ((index s i).val:ℚ)+1=(node a i:ℚ) := by exact_mod_cast node_index s i
  simp only [nd,node_index]
  rw [mul_mul_mul_comm,←sq,delta_square,←mul_assoc,←prod_mul_distrib,←prod_mul_distrib]
  have e (i : Fin m) := entry_product k a i
  change (∏ i : Fin m, ((node a i:ℚ)^(n+k+1)*((-1:ℚ)^(node a i)/
    (((node a i).factorial:ℚ)*(n+m-node a i).factorial)))*(-1:ℚ)^(n+i.val+1))*spread a=_
  simp_rw [e]
  rw [prod_div_distrib,prod_mul_distrib,prod_pow_eq_pow_sum]
  unfold summand
  ring

theorem determinant_formula (n k m : ℕ) : original n k m=prediction n k m := by
  rw [original_as_second,second_factor,cauchy_binet,prediction,sum_div]
  apply Fintype.sum_equiv (chainEquiv n m)
  exact term_identification n k m

end
end Conjectures.StirlingMinors

theorem OMA.solution : type_of% @OMA.S_oeis_a396563.main := Conjectures.StirlingMinors.determinant_formula
