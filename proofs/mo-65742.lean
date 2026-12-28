import OMAStatements.S_mo_65742
import Mathlib

open OMA.S_mo_65742 PowerSeries Finset
noncomputable section
namespace Sol

abbrev S := PowerSeries ℚ
abbrev der := PowerSeries.derivative ℚ

lemma qs (n : ℕ) (f : ℕ → ℚ) : qSum n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [qSum, sum_range_succ, *]

lemma fac (n : ℕ) : natFact n = n.factorial := by
  induction n <;> simp [natFact, Nat.factorial, *]

lemma qp (a : ℚ) (n : ℕ) : qPow a n = a ^ n := by
  induction n <;> simp [qPow, pow_succ, *]

lemma sign (n : ℕ) : (if n % 2 = 0 then (1 : ℚ) else -1) = (-1 : ℚ)^n := by
  simp [neg_one_pow_eq_ite, Nat.even_iff]

lemma conv (f g : S) (n : ℕ) : coeff n (f*g) =
    ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

def cut (n : ℕ) (f : S) : TPoly n := fun i => coeff i.val f
variable (n : ℕ) (f g : S)

lemma cm : tpolyMul (cut n f) (cut n g) = cut n (f*g) := by
  funext k
  simp only [tpolyMul,cut,qs,conv]
  exact sum_congr rfl fun i hi => dif_pos (Nat.le_of_lt_succ (mem_range.mp hi))

lemma ca : tpolyAdd (cut n f) (cut n g) = cut n (f+g) := rfl

lemma co : tpolyOne n = cut n 1 := by
  funext i
  simp [cut, coeff_one, tpolyOne]

lemma cz : tpolyZero n = cut n 0 := rfl

lemma cp (m : ℕ) : tpolyPow (cut n f) m = cut n (f^m) := by
  induction m <;> simp only [tpolyPow, pow_zero, pow_succ, co, *, cm]

lemma cd : tpolyDeriv (cut (n+1) f) = cut n (der f) := by
  funext i
  simp [cut, tpolyDeriv, der, coeff_derivative, mul_comm]

lemma ct : tpolyTrunc (cut (n+1) f) = cut n f := rfl

def ex (x : ℚ) : S := rescale x (exp ℚ)

lemma ce (x : ℚ) : tpolyExp n x = cut n (ex x) := by
  funext i
  simp [cut, tpolyExp, ex, qp, fac, div_eq_mul_inv]

lemma e0 (x : ℚ) : constantCoeff (ex x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,ex,coeff_rescale]
  simp

lemma de (x : ℚ) : der (ex x) = ex x * C x := by
  ext i
  simp [ex,coeff_derivative,pow_succ,Nat.factorial_succ]
  field_simp

lemma ea (x y : ℚ) : ex (x+y) = ex x * ex y := (exp_mul_exp_eq_exp_add x y).symm

def T : S := mk (seriesInvCoeff toddDenomCoeff)
def B : S := mk toddDenomCoeff

lemma tb : T*B = 1 := by
  ext i
  cases i with
  | zero => simp [T,B,seriesInvCoeff,toddDenomCoeff,natFact]
  | succ i =>
    rw [conv, sum_range_succ, coeff_one, if_neg (by omega), add_comm]
    simp only [T,B,coeff_mk,Nat.sub_self]
    rw [seriesInvCoeff, qs, show toddDenomCoeff 0 = 1 by simp [toddDenomCoeff,natFact],
      mul_one, neg_add_eq_zero]
    exact sum_congr rfl fun j hj => dif_pos (mem_range.mp hj)

lemma xb : X*B = 1 - ex (-1) := by
  ext (_|i)
  · simp [e0]
  · simp [B,ex,toddDenomCoeff,fac,sign,pow_succ,div_eq_mul_inv]

lemma dt : X * der T = T - T^2 + X*T := by
  have h : T * (1 - ex (-1)) = X := by rw [← xb, mul_left_comm, tb, mul_one]
  have e := congrArg der h
  rw [Derivation.leibniz, map_sub, de, map_neg, Derivation.map_one_eq_zero, map_one,
    smul_eq_mul, smul_eq_mul, derivative_X] at e
  linear_combination T * e + (T - der T) * h

lemma rr (x : ℚ) : qBinomShift x n = coeff n (ex x * T^(n+1)) := by
  induction n with
  | zero => simp [qBinomShift,qProd,natFact,e0,T,seriesInvCoeff]
  | succ n ih =>
    have h : X * der (ex x * T^(n+1)) = C (n+1 : ℚ) * (ex x * T^(n+1)) +
        C (x + (n+1)) * (X * (ex x * T^(n+1))) - C (n+1 : ℚ) * (ex x * T^(n+2)) := by
      simp only [Derivation.leibniz,de,smul_eq_mul,derivative_pow,Nat.add_sub_cancel,map_add,
        map_natCast,map_one,Nat.cast_add,Nat.cast_one]
      linear_combination (n+1 : S) * ex x * T^n * dt
    replace h := congrArg (coeff (n+1)) h
    rw [coeff_succ_X_mul,der,coeff_derivative,map_sub,map_add,coeff_C_mul,coeff_C_mul,
      coeff_C_mul,coeff_succ_X_mul,← ih] at h
    have e : qBinomShift x (n+1) * (↑n + 1) = (x + (↑n + 1)) * qBinomShift x n := by
      simp only [qBinomShift, qProd, fac, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add,Nat.cast_one]
      field_simp
    apply mul_right_cancel₀ (by positivity : (↑n + 1 : ℚ) ≠ 0)
    linear_combination e - h

def ch : VirtualBundle → S
  | [] => 0
  | p::r => C p.1 * ex p.2 + ch r

lemma cch (E : VirtualBundle) : chernChar n E = cut n (ch E) := by
  induction E with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨a,m⟩ := p
    funext k
    simp [chernChar,tpolyAdd,tpolySmul,ih,ce,cut,ch]

lemma hr (E : VirtualBundle) (t : ℚ) :
    hilbertPoly n E t = coeff n (ch E * ex t * T^(n+1)) := by
  induction E with
  | nil => simp [hilbertPoly,ch]
  | cons p r ih =>
    rcases p with ⟨a,m⟩
    rw [hilbertPoly,ih,rr,ea,ch,add_mul,add_mul,map_add,← coeff_C_mul]
    congr 2
    ring

lemma todd : toddProj n = cut n (T^(n+1)) := by
  rw [toddProj,show toddLine n = cut n T by funext i; simp [cut,T,toddLine],cp]

lemma toddI : toddProjInv n = cut n (B^(n+1)) := by
  rw [toddProjInv,show toddDenom n = cut n B by funext i; simp [cut,B,toddDenom],cp]

lemma append (E F : VirtualBundle) : ch (E ++ F) = ch E + ch F := by
  induction E <;> simp [ch, *, add_assoc]

lemma tensor (E F : VirtualBundle) : ch (vbTensor E F) = ch E * ch F := by
  have h (p : ℚ × ℤ) : ch (F.map fun q => (p.1 * q.1, p.2 + q.2)) = C p.1 * ex p.2 * ch F := by
    induction F <;> simp [ch,ea, *] <;> ring
  induction E with
  | nil => simp [vbTensor,ch]
  | cons p r ih =>
    unfold vbTensor at *
    rw [List.flatMap_cons,append,ih,h,ch,add_mul]

lemma choose (m k : ℕ) : natChoose m k = m.choose k := by
  induction m generalizing k <;> cases k <;> simp [natChoose,Nat.choose, *]

lemma ranged (p : ℕ → ℚ × ℤ) (k : ℕ) : ch ((List.range k).map p) =
    ∑ i ∈ range k, C (p i).1 * ex (p i).2 := by
  induction k <;> simp [List.range_succ, append, ch, sum_range_succ, *]

lemma em (m : ℤ) (j : ℕ) : ex ((m - (j : ℤ) : ℤ) : ℚ) = ex m * ex (-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc,← ih,← ea]
    congr 1
    push_cast
    ring

lemma kos (m : ℤ) : ch (koszulRelation n m) = X^(n+1) * (B^(n+1) * ex m) := by
  rw [← mul_assoc,← mul_pow,xb,sub_eq_neg_add,add_pow,sum_mul,koszulRelation,ranged]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [sign,choose,map_mul,map_pow,map_neg,map_one,map_natCast,em,neg_pow,one_pow]
  ring

def lin (a : ℚ) : S := 1 + C a * X

lemma cl (a : ℚ) : tpolyLinear n a = cut n (lin a) := by
  funext i
  simp only [tpolyLinear,cut,lin,map_add,coeff_one,coeff_C_mul,coeff_X]
  split_ifs <;> first | omega | simp_all

def tot : List ℚ → S
  | [] => 1
  | a::r => lin a * tot r

def roots : List ℚ → S
  | [] => 0
  | a::r => ex a + roots r

lemma tc (r : List ℚ) : totalChern n r = cut n (tot r) := by
  induction r <;> simp only [totalChern,tot,co,cl, *,cm]

lemma rc (r : List ℚ) : chernCharOfRoots n r = cut n (roots r) := by
  induction r <;> simp only [chernCharOfRoots,roots,cz,ce, *,ca]

lemma ta (r s : List ℚ) : tot (r++s) = tot r * tot s := by
  induction r <;> simp [tot, *,mul_assoc]

lemma ra (r s : List ℚ) : roots (r++s) = roots r + roots s := by
  induction r <;> simp [roots, *,add_assoc]

lemma tz (r : List ℚ) : constantCoeff (tot r) = 1 := by
  induction r <;> simp [tot,lin, *]

lemma rz (r : List ℚ) : constantCoeff (roots r) = r.length := by
  induction r <;> simp [roots,e0, *,add_comm]

def logD (f : S) : S := mk fun i => (-1 : ℚ)^i * (↑(i+1).factorial : ℚ) * coeff (i+1) f

lemma lc : newtonLogDeriv (cut (n+1) f) = cut n (logD f) := by
  funext i
  simp [newtonLogDeriv,cut,logD,sign,fac]

lemma dl (a : ℚ) : der (lin a) = lin a * logD (ex a) := by
  ext (_|i) <;> simp [lin,logD,ex,add_mul,mul_assoc] <;> field_simp <;> ring

lemma newton (r : List ℚ) : der (tot r) = tot r * logD (roots r) := by
  have add (p q : S) : logD (p+q) = logD p + logD q := by
    ext i
    simp [logD,mul_add]
  induction r with
  | nil =>
    ext
    simp [tot,roots,logD]
  | cons a r ih =>
    rw [tot,roots,Derivation.leibniz,ih,dl,add,smul_eq_mul,smul_eq_mul]
    ring

lemma uniq (r s : List ℚ) (h : cut n (roots r) = cut n (roots s)) :
    cut n (tot r) = cut n (tot s) := by
  induction n with
  | zero =>
    funext i
    simp [cut,tz]
  | succ n ih =>
    have d := congrArg₂ tpolyMul (ih (congrArg tpolyTrunc h)) (congrArg newtonLogDeriv h)
    rw [lc,lc,cm,cm,← newton,← newton] at d
    funext i
    cases i using Fin.cases with
    | zero => simp [cut,tz]
    | succ k => simpa [cut,coeff_derivative,Nat.cast_add_one_ne_zero] using congrFun d k

lemma reverseN (r s : List ℚ) (hl : r.length = s.length)
    (h : cut n (tot r) = cut n (tot s)) : cut n (roots r) = cut n (roots s) := by
  funext k
  rcases k with ⟨_|i,hi⟩
  · simp [cut,rz,hl]
  cases n with
  | zero => omega
  | succ n =>
    have hd := congrArg tpolyDeriv h
    rw [cd,cd,newton,newton,← cm,← cm,
      show cut n (tot r) = cut n (tot s) from congrArg tpolyTrunc h] at hd
    have l := congrArg (tpolyMul (cut n (tot s)⁻¹)) hd
    simp only [cm,← mul_assoc,PowerSeries.inv_mul_cancel (tot s) (by simp [tz]),one_mul] at l
    simpa [cut,logD,Nat.factorial_ne_zero] using congrFun l ⟨i,by omega⟩

lemma uniqueP (a b : ℕ → ℚ)
    (h : ∀ t : ℚ, ∑ i ∈ range (n+1), a i * t^i = ∑ i ∈ range (n+1), b i * t^i)
    (i : ℕ) (hi : i ≤ n) : a i = b i := by
  have he : ∑ i ∈ range (n+1), Polynomial.monomial i (a i) =
      ∑ i ∈ range (n+1), Polynomial.monomial i (b i) :=
    Polynomial.funext fun t => by simpa [Polynomial.eval_finsetSum] using h t
  simpa [Polynomial.coeff_monomial,hi] using congrArg (Polynomial.coeff · i) he

def seq (E : VirtualBundle) (i : ℕ) : ℚ :=
  coeff (n-i) (ch E * T^(n+1)) / i.factorial

lemma expandH (E : VirtualBundle) (t : ℚ) :
    hilbertPoly n E t = ∑ i ∈ range (n+1), seq n E i * t^i := by
  rw [hr,mul_right_comm,mul_comm,conv]
  exact sum_congr rfl fun i _ => by simp [seq,ex]; ring

lemma recover (E : VirtualBundle) (a : ℕ → ℚ)
    (h : ∀ i ≤ n, seq n E i = a i) :
    chernChar n E = chernCharFromHilbert (fun i => a i.val) := by
  have e : (fun k : Fin (n+1) => (↑(natFact (n-k.val)) : ℚ) * a (n-k.val)) =
      cut n (ch E * T^(n+1)) := by
    funext k
    rw [← h _ (Nat.sub_le _ _),seq,fac,Nat.sub_sub_self k.is_le]
    exact mul_div_cancel₀ _ (by positivity)
  unfold chernCharFromHilbert
  dsimp only
  rw [e,toddI,cm,mul_assoc,← mul_pow,tb,one_pow,mul_one,cch]

lemma inv (E : VirtualBundle) (p : TPoly n)
    (h : ∀ t, hilbertPoly n E t = tpolyEval p t) :
    chernChar n E = chernCharFromHilbert p := by
  let a := fun i => if hi : i < n+1 then p ⟨i,hi⟩ else 0
  have e : (fun i : Fin (n+1) => a i.val) = p := funext fun i => dif_pos i.isLt
  rw [← e]
  refine recover n E a (uniqueP n _ _ fun t => ?_)
  rw [← expandH,h,tpolyEval,qs]
  exact sum_congr rfl fun i hi => by simp only [a,dif_pos (mem_range.mp hi),qp]

lemma hs (d : ℕ) : qBinomShift d n = (n+d).choose n := by
  have e : qProd n (fun j => (d : ℚ) + ↑(j+1 : ℕ)) = (d+1).ascFactorial n := by
    induction n with
    | zero => simp [qProd]
    | succ n ih =>
      rw [qProd,ih,Nat.ascFactorial_succ]
      push_cast
      ring
  rw [qBinomShift,e,fac,Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    mul_div_cancel_left₀ _ (by positivity),add_comm]

lemma hrr (E : VirtualBundle) (t : ℚ) :
    hilbertPoly n E t =
      tpolyMul (tpolyMul (chernChar n E) (tpolyExp n t)) (toddProj n)
        ⟨n, Nat.lt_succ_self n⟩ := by
  rw [hr,cch,ce,todd,cm,cm]
  rfl

end Sol
open Sol

theorem OMA.solution : type_of% @OMA.S_mo_65742.main := by
  refine ⟨hrr, ?_, ?_, ?_, ?_, ?_, ?_, inv, ?_⟩
  · intro n m t
    have k : chernChar n (koszulRelation n m) = tpolyZero n := by
      rw [cch,kos]
      funext i
      simp [cut,tpolyZero,coeff_X_pow_mul',Nat.not_le.mpr i.isLt]
    refine ⟨?_, k⟩
    rw [hr,kos]
    simp [mul_assoc,coeff_X_pow_mul']
  · intro n E F
    simp only [cch,Sol.append,tensor,ca,cm,and_self]
  · intro n r s
    simp only [tc,rc,ta,ra,ca,cm,and_self]
  · intro n r
    rw [tc,rc,cd,ct,lc,cm,newton]
  · intro n r s
    rw [tc,tc,rc,rc]
    exact ⟨uniq n r s, reverseN n r s⟩
  · intro n E F
    refine ⟨fun h => ?_, fun h t => by rw [hrr,hrr,h]⟩
    exact (recover n E _ (uniqueP n _ (seq n F) fun t => by rw [← expandH,← expandH,h])).trans
      (recover n F _ fun _ _ => rfl).symm
  · intro n D
    rw [cl,cp,show hilbertSeries n D = cut D (mk fun d => (n+d).choose n) by
      funext d; simp [hilbertSeries,hilbertPoly,hs,cut],cm,co]
    congr 1
    simpa [lin,mul_comm,← sub_eq_add_neg] using mk_add_choose_mul_one_sub_pow_eq_one ℚ n
