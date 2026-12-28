import OMAStatements.S_oeis_a224529

/-!
令 Y = U Z³。利用 s² = disc(Y) 和 q(Y,s,Z) w² = Z² 构造整数系数的幂级数。
沿 Uⁿ Z³ⁿ 取系数，两个导子给出的恒等式恰好导出题中的递推。
对于奇素数，把 q 的 (p-1)/2 次幂分为 A + s B。比较 s 和 -s 对应的解，
再结合 A、B 的支撑范围，便能在 Frobenius 展开中提取所需的系数。
-/

noncomputable section
namespace A224529
open MvPowerSeries
open OMA.S_oeis_a224529
variable {R : Type} [CommRing R]
def disc (x : R) := 1-14*x+57*x^2-106*x^3+90*x^4-16*x^5-19*x^6
def halfD (x : R) := -7*x+57*x^2-159*x^3+180*x^4-40*x^5-57*x^6
def pot (x : R) := 2*x-22*x^2+74*x^3-96*x^4+24*x^5+38*x^6
def c (x s : R) := 22*s-32*s*x-120*x^4+380*x^3-392*x^2+166*x-22
def d (x s : R) := -106*s*x^3+228*s*x^2-152*s*x+30*s-133*x^6+1328*x^5-2918*x^4+
  2896*x^3-1468*x^2+358*x-30
def q (x s z : R) := 4*z^3+(1-4*x)*z^2+c x s*z+d x s
def m (x s z : R) := -s+2*x^2-3*x+1+z
def t (x s z : R) := 22*s*x-15*s+80*x^4-256*x^3+266*x^2-113*x+15+
  (-4*s+8*x^2-8*x+3)*z-4*z^2

section
variable {A : Type} [CommRing A] [Algebra R A]
variable (D E : Derivation R A A) (x s z : A)
lemma derNum (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 :=
  D.map_natCast n
-- 两个多项式恒等式用来消去对 q 和 m 的微分。
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma connection (hs : s^2 = disc x)
    (dx : D x = x*s) (ds : D s = halfD x) (dz : D z = 0)
    (ex : E x = 0) (es : E s = 0) (ez : E z = z) :
    2*z*D (q x s z) = t x s z*E (q x s z) - 2*(2*z*m x s z + E (t x s z))*q x s z ∧
    4*z*D (m x s z) + 4*z*m x s z^2 - 2*z*t x s z - E (q x s z) = 4*z*pot x := by
  unfold disc at hs
  constructor
  · simp only [q,c,d,t,m,Derivation.leibniz, map_add,map_sub,map_neg, Derivation.leibniz_pow,
      derNum D 4, derNum D 22, derNum D 32, derNum D 120, derNum D 380, derNum D 392,
      derNum D 166, derNum D 106, derNum D 228, derNum D 152, derNum D 30, derNum D 133,
      derNum D 1328, derNum D 2918, derNum D 2896, derNum D 1468, derNum D 358, derNum E 4,
      derNum E 22, derNum E 32, derNum E 120, derNum E 380, derNum E 392, derNum E 166,
      derNum E 106, derNum E 228, derNum E 152, derNum E 30, derNum E 133, derNum E 1328,
      derNum E 2918, derNum E 2896, derNum E 1468, derNum E 358, derNum E 15, derNum E 80,
      derNum E 256, derNum E 266, derNum E 113, derNum E 8, derNum E 3,
      Derivation.map_one_eq_zero, smul_eq_mul, dx,ds,dz,ex,es,ez,halfD]
    norm_num
    linear_combination 2*z*(318*x^3 - 560*x^2 + 96*x*z + 278*x - 88*z - 15)*hs
  · simp only [q,c,d,t,m,pot,Derivation.leibniz, map_add,map_sub,map_neg, Derivation.leibniz_pow,
      derNum D 2, derNum D 3, derNum E 4, derNum E 22, derNum E 32, derNum E 120,
      derNum E 380, derNum E 392, derNum E 166, derNum E 106, derNum E 228, derNum E 152,
      derNum E 30, derNum E 133, derNum E 1328, derNum E 2918, derNum E 2896, derNum E 1468,
      derNum E 358,
      Derivation.map_one_eq_zero, smul_eq_mul, dx,ds,dz,ex,es,ez,halfD]
    norm_num
    linear_combination 4*z*hs
end

section
variable {A : Type} [CommRing A] [NoZeroDivisors A] [Algebra R A]
-- 右端在 E 的权为 l 的位置系数为零。
set_option maxHeartbeats 3000000 in
lemma period (D E : Derivation R A A) (z Q M T V w l : A)
    (dz : D z = 0) (em : E M = z) (dl : D l = 0)
    (hQ : Q ≠ 0) (hw : w ≠ 0) (h2 : (2:A) ≠ 0)
    (co : 2*z*D Q = T*E Q - 2*(2*z*M + E T)*Q)
    (cm : 4*z*D M + 4*z*M^2 - 2*z*T - E Q = 4*z*V)
    (dw : D (Q*w^2) = 0) (ew : E (Q*w^2) = 2*l*(Q*w^2))
    (comm : ∀ f, D (E f) = E (D f)) :
    ∃ f, 4*z*(D (D w)-V*w) = E f - l*f := by
  have h1 : D Q*w + 2*Q*D w = 0 := by
    apply mul_right_cancel₀ hw
    simp only [Derivation.leibniz, sq, smul_eq_mul] at dw
    linear_combination dw
  have h2' : E Q*w + 2*Q*E w = 2*l*Q*w := by
    apply mul_right_cancel₀ hw
    simp only [Derivation.leibniz, sq, smul_eq_mul] at ew
    linear_combination ew
  have h3 : 2*z*D w = 2*z*(M*w)+E (T*w)-l*(T*w) := by
    apply mul_left_cancel₀ (mul_ne_zero h2 hQ)
    simp only [Derivation.leibniz,smul_eq_mul]
    linear_combination 2*z*h1 - w*co - T*h2'
  have h4 : 4*z*D (M*w)-4*z*V*w = E ((2*M*T+2*Q)*w)-l*((2*M*T+2*Q)*w) := by
    simp only [Derivation.leibniz,smul_eq_mul,map_add,derNum E 2,em] at h3 ⊢
    linear_combination 2*M*h3 + w*cm - h2'
  have h5 := congrArg D h3
  change D _ = D _ at h5
  rw [map_sub,map_add,comm, D.leibniz l, D.leibniz (2*z), D.leibniz (2*z),
      D.leibniz 2, derNum,dz,dl] at h5
  refine ⟨2*D (T*w)+(2*M*T+2*Q)*w, ?_⟩
  rw [map_add,E.leibniz 2,derNum]
  simp only [smul_eq_mul] at h5 ⊢
  linear_combination 2*h5 + h4
end

abbrev S (R : Type) := MvPowerSeries Bool R
abbrev Idx := Bool →₀ ℕ
def ix (i j : ℕ) : Idx := Finsupp.single true i + Finsupp.single false j
@[simp] lemma iT (i j : ℕ) : ix i j true = i := by simp [ix]
@[simp] lemma iF (i j : ℕ) : ix i j false = j := by simp [ix]
@[simp] lemma iz : ix 0 0 = 0 := by simp [ix]
lemma i_ext {a b : Idx} (h : a true = b true) (g : a false = b false) : a=b :=
  Finsupp.ext (by rintro (_|_) <;> assumption)
def Z : S R := X false
def U : S R := X true
def Y : S R := U*Z^3
def th (i : Bool) : Derivation R (S R) (S R) := (X i : S R) • pderiv R i
def e : Derivation R (S R) (S R) := th false - (3:S R) • th true
lemma cth (i : Bool) (b : Idx) (f : S R) :
    coeff b (th i f) = (b i : R)*coeff b f := by
  change coeff b (monomial (Finsupp.single i 1) 1 * pderiv R i f) = _
  rw [coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pderiv, tsub_add_cancel_of_le h, Finsupp.tsub_apply, Finsupp.single_eq_same,
      ← Nat.cast_one (R:=R), ← Nat.cast_add, Nat.sub_add_cancel (by simpa using h i)]
    ring
  · have hi : b i = 0 := by
      by_contra! hi
      apply h
      exact Finsupp.single_le_iff.mpr (by omega)
    simp [hi]
lemma cn (n : ℕ) (b : Idx) (f : S R) :
    coeff b ((n:S R) * f) = (n : R)*coeff b f := by
  simpa using coeff_C_mul b f (n:R)
lemma ce (b : Idx) (f : S R) :
    coeff b (e f) = ((b false:R)-3*b true)*coeff b f := by
  change coeff b (th false f - 3*th true f) = _
  rw [map_sub, show (3:S R) = ((3:ℕ):S R) by norm_num,cn,cth,cth]
  push_cast
  ring
lemma ez : e (Z : S R) = Z := by
  simp [e,th,Z,smul_eq_mul]
lemma ty : th true (Y : S R) = Y := by
  simp [Y,th,U,Z,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul]
  ring
lemma ey : e (Y : S R) = 0 := by
  norm_num [e,Y,th,U,Z,pderiv_X,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul]
  ring
lemma tz : th true (Z : S R) = 0 := by simp [th,Z]
lemma ec (f : S R) : th true (e f) = e (th true f) := by
  ext b
  rw [cth,ce,ce,cth]
  ring

def oper (w : S R) := disc Y * th true (th true w) + halfD Y * th true w - pot Y * w
def line (r : ℕ) (w : S R) (i : ℕ) := coeff (ix i (3*i+r)) w
lemma stepZ (r i : ℕ) (f : S R) : line (r+1) (Z*f) i = line r f i := by
  unfold line Z
  rw [show ix i (3*i+(r+1)) = Finsupp.single false 1 + ix i (3*i+r) by
       apply i_ext <;> simp; omega, X_def,coeff_add_monomial_mul,one_mul]

set_option maxHeartbeats 3000000 in
lemma equation [IsDomain R] (s w : S R) (r : ℕ)
    (h2 : (2:R) ≠ 0) (hs : s^2 = disc Y) (hn : s ≠ 0) (hw : w ≠ 0)
    (hq : q Y s Z ≠ 0)
    (dw : th true (q Y s Z*w^2) = 0)
    (ew : e (q Y s Z*w^2) = 2*((r+1:ℕ):S R)*(q Y s Z*w^2)) (i : ℕ) :
    line r (oper w) i = 0 := by
  let D : Derivation R (S R) (S R) := s • th true
  have h2' : (2:S R) ≠ 0 := by
    intro h
    apply h2
    simpa [map_ofNat] using congrArg constantCoeff h
  have es : e s = 0 := by
    have h := congrArg (e (R:=R)) hs
    simp only [disc,Derivation.leibniz_pow,map_add,map_sub, Derivation.leibniz,
      Derivation.map_one_eq_zero,derNum (e (R:=R)) 14,derNum (e (R:=R)) 57,derNum (e (R:=R)) 106,derNum (e (R:=R)) 90,
      derNum (e (R:=R)) 16,derNum (e (R:=R)) 19,ey,smul_eq_mul,nsmul_eq_mul] at h
    norm_num at h
    exact (h.resolve_left h2').resolve_left hn
  have ds : D s = halfD Y := by
    have h := congrArg (th (R:=R) true) hs
    simp only [disc,Derivation.leibniz_pow,map_add,map_sub, Derivation.leibniz,
      Derivation.map_one_eq_zero,derNum (th (R:=R) true) 14,derNum (th (R:=R) true) 57,
      derNum (th (R:=R) true) 106,derNum (th (R:=R) true) 90,derNum (th (R:=R) true) 16,
      derNum (th (R:=R) true) 19,ty,smul_eq_mul,nsmul_eq_mul] at h
    norm_num at h
    apply mul_left_cancel₀ h2'
    change 2*(s*th true s) = _
    unfold halfD
    linear_combination h
  have dz : D Z = 0 := by simp [D,tz]
  have dx : D Y = Y*s := by simp [D,ty,mul_comm]
  have em : e (m Y s Z) = Z := by
    simp [m,Derivation.leibniz,derNum (e (R:=R)) 2,derNum (e (R:=R)) 3,Derivation.leibniz_pow,es,ey,ez]
  have comm : ∀ f, D (e f) = e (D f) := by
    intro f
    change s*th true (e f) = e (s*th true f)
    rw [ec,Derivation.leibniz,es,smul_zero,add_zero,smul_eq_mul]
  obtain ⟨co,cm⟩ := connection D e Y s Z hs dx ds dz ey es ez
  obtain ⟨f,hf⟩ := period D e Z (q Y s Z) (m Y s Z) (t Y s Z) (pot Y) w
    ((r+1:ℕ):S R) dz em (D.map_natCast _) hq hw h2' co cm (by change s*th true _ = 0; rw [dw,mul_zero]) ew comm
  have h : D (D w) - pot Y*w = oper w := by
    change s * th true (s * th true w) - _ = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    change s * th true s = _ at ds
    unfold oper
    rw [← hs,← ds]
    ring
  rw [h,mul_assoc] at hf
  have h' := congrArg (coeff (ix i (3*i+(r+1)))) hf
  rw [map_sub,ce,cn,show (4:S R) = ((4:ℕ):S R) by norm_num,cn] at h'
  simp only [iT,iF,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h'
  rw [← stepZ]
  apply (mul_eq_zero.mp (show 4*line (r+1) (Z*oper w) i = 0 from by
    unfold line
    linear_combination h')).resolve_left
  convert mul_ne_zero h2 h2 using 1
  norm_num

def rel (f : ℕ → R) (n : ℕ) : R := (n:R)^2*f n +
    (if 1 ≤ n then ((-14)*((n-1:ℕ):R)^2 + (-7)*((n-1:ℕ):R) - (2))*f (n-1) else 0) +
    (if 2 ≤ n then ((57)*((n-2:ℕ):R)^2 + (57)*((n-2:ℕ):R) - (-22))*f (n-2) else 0) +
    (if 3 ≤ n then ((-106)*((n-3:ℕ):R)^2 + (-159)*((n-3:ℕ):R) - (74))*f (n-3) else 0) +
    (if 4 ≤ n then ((90)*((n-4:ℕ):R)^2 + (180)*((n-4:ℕ):R) - (-96))*f (n-4) else 0) +
    (if 5 ≤ n then ((-16)*((n-5:ℕ):R)^2 + (-40)*((n-5:ℕ):R) - (24))*f (n-5) else 0) +
    (if 6 ≤ n then ((-19)*((n-6:ℕ):R)^2 + (-57)*((n-6:ℕ):R) - (38))*f (n-6) else 0)
lemma sh (r n k : ℕ) (w : S R) :
    line r (Y^k*w) n = if k ≤ n then line r w (n-k) else 0 := by
  unfold line Y U Z
  rw [mul_pow, ← pow_mul, X_pow_eq, X_pow_eq,monomial_mul_monomial,one_mul]
  split_ifs with h
  · rw [show ix n (3*n+r) = ix k (3*k)+ix (n-k) (3*(n-k)+r) by
          apply i_ext <;> simp <;> omega]
    unfold ix
    rw [coeff_add_monomial_mul,one_mul]
  · rw [coeff_monomial_mul,if_neg]
    intro hh
    exact h (by simpa using hh true)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma cr (r n : ℕ) (w : S R) : line r (oper w) n = rel (line r w) n := by
  have op : oper w = th true (th true w) +
    Y^1*((-14)*th true (th true w) + (-7)*th true w - (2)*w) +
    Y^2*((57)*th true (th true w) + (57)*th true w - (-22)*w) +
    Y^3*((-106)*th true (th true w) + (-159)*th true w - (74)*w) +
    Y^4*((90)*th true (th true w) + (180)*th true w - (-96)*w) +
    Y^5*((-16)*th true (th true w) + (-40)*th true w - (24)*w) +
    Y^6*((-19)*th true (th true w) + (-57)*th true w - (38)*w) := by
    unfold oper disc halfD pot
    ring
  have aux (K : ℕ) [K.AtLeastTwo] (f : S R) (b : Idx) :
      coeff b (OfNat.ofNat K * f) = (OfNat.ofNat K:R)*coeff b f := cn K b f
  rw [op]
  have la (f g : S R) : line r (f+g) n = line r f n + line r g n := map_add _ _ _
  simp only [la,sh]
  simp only [rel,line,map_add,map_sub,neg_mul,map_neg,aux 2,aux 7,aux 14,aux 22,aux 74,
    aux 96,aux 24,aux 38,aux 57,aux 106,aux 159,aux 90,aux 180,aux 16,aux 40,aux 19,
    cth,iT]
  ring_nf
lemma uniq [IsDomain R] (f g : ℕ → R) (h0 : f 0 = g 0) (n : ℕ)
    (hn : ∀ i, 0 < i → i ≤ n → (i:R) ≠ 0)
    (h : ∀ i, i ≤ n → rel f i = rel g i) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0' : n = 0
    · rwa [h0']
    have he := h n le_rfl
    have hz (i : ℕ) (hi : i < n) := ih i hi (fun j hj hji => hn j hj (by omega))
      (fun j hji => h j (by omega))
    unfold rel at he
    rw [hz (n-1) (by omega)] at he
    rw [hz (n-2) (by omega)] at he
    rw [hz (n-3) (by omega)] at he
    rw [hz (n-4) (by omega)] at he
    rw [hz (n-5) (by omega)] at he
    rw [hz (n-6) (by omega)] at he
    exact mul_left_cancel₀ (pow_ne_zero 2 (hn n (by omega) le_rfl))
      (by linear_combination he)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma ar (n : ℕ) : rel a n = 0 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [rel,a]
  | n+6 =>
    unfold rel
    rw [a]
    simp only [if_pos (show 1 ≤ n+6 by omega), if_pos (show 2 ≤ n+6 by omega),
      if_pos (show 3 ≤ n+6 by omega), if_pos (show 4 ≤ n+6 by omega),
      if_pos (show 5 ≤ n+6 by omega), if_pos (show 6 ≤ n+6 by omega)]
    rw [show n+6-1 = n+5 by omega]
    rw [show n+6-2 = n+4 by omega]
    rw [show n+6-3 = n+3 by omega]
    rw [show n+6-4 = n+2 by omega]
    rw [show n+6-5 = n+1 by omega]
    rw [show n+6-6 = n+0 by omega]
    push_cast
    have h0 : (n:ℚ)+6 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 h0)]
    ring

lemma inverse (r : S ℤ) (hr : constantCoeff r = 1) :
    ∃ u : S ℤ, r*u = 1 := by
  obtain ⟨a,rfl⟩ := isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff r) by rw [hr]; exact isUnit_one)
  exact ⟨↑a⁻¹, a.val_inv⟩
lemma quadratic (r g : S ℤ) (hr : constantCoeff r = 1) (hg : constantCoeff g = 0) :
    ∃ v : S ℤ, (g*v)*(r+g*v) = g := by
  obtain ⟨a,ha⟩ := inverse r hr
  have hs : PowerSeries.HasSubst (-g*a^2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hg])
  let f := (PowerSeries.substAlgHom (R:=ℤ) hs).toRingHom.comp
    (PowerSeries.map (Nat.castRingHom ℤ))
  have h := congrArg f PowerSeries.catalanSeries_sq_mul_X_add_one
  have hx : f PowerSeries.X = -g*a^2 := by simp [f,PowerSeries.substAlgHom_X]
  rw [map_add,map_mul,map_pow,map_one,hx] at h
  refine ⟨a*f PowerSeries.catalanSeries, ?_⟩
  linear_combination g*f PowerSeries.catalanSeries*ha - g*h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma model : ∃ s w : S ℤ, s^2 = disc Y ∧ constantCoeff s = 1 ∧
    q Y s Z*w^2 = Z^2 ∧ constantCoeff w = 1 ∧ ∃ k, (1+U*Z^2*Y^2)*w = 1+2*k := by
  let x := (Y:S ℤ)
  let z := (Z:S ℤ)
  let r := 1+x+x^3
  let b := -5*x^5-4*x^4+22*x^3-27*x^2+14*x-4
  have hx : constantCoeff x = 0 := by simp [x,Y,Z]
  have hz : constantCoeff z = 0 := by simp [z,Z]
  obtain ⟨v,hv⟩ := quadratic r (x*b) (by simp [r,hx]) (by simp [hx])
  let u := b*v
  let s := r+2*(x*u)
  have hds : s^2 = disc x := by
    unfold s u disc
    unfold r b at hv ⊢
    linear_combination 4*hv
  have hcs : constantCoeff s = 1 := by simp [s,r,hx,map_ofNat]
  let a4 := -16*u*x+11*u-38*x^3+100*x^2-106*x+39
  let a6 := -53*u*x^3+114*u*x^2-76*u*x+15*u-60*x^5+389*x^4-794*x^3+762*x^2-348*x+59
  let h := (U:S ℤ)*z^2*x^2
  let g := z-x+U*z^2*a4+U*z*a6
  have hc : constantCoeff h = 0 := by simp [h,hx]
  have hg : constantCoeff g = 0 := by simp [g,hz,hx]
  have hq : q x s z = z^2*((1+h)^2+4*g) := by
    unfold q c d s r h g a4 a6 x Y z
    ring
  obtain ⟨l,hl⟩ := quadratic (1+h) g (by simp [hc]) hg
  let j := (1+h)+2*(g*l)
  have hj : constantCoeff j = 1 := by simp [j,hc,hg,map_ofNat]
  obtain ⟨w,hw⟩ := inverse j hj
  have hw0 := congrArg constantCoeff hw
  rw [map_mul,hj,one_mul,map_one] at hw0
  refine ⟨s,w,hds,hcs,?_,hw0,?_⟩
  · have hj2 : (1+h)^2+4*g = j^2 := by unfold j; linear_combination -4*hl
    rw [hq,hj2,mul_assoc,← mul_pow,hw,one_pow,mul_one]
  · -- 保留模 2 的单位关系，后面用它处理偶素数。
    refine ⟨-(g*l*w), ?_⟩
    unfold j at hw
    change (1+h)*w = _
    linear_combination hw

set_option maxHeartbeats 3000000 in
lemma identify (s w : S ℤ) (hs : s^2 = disc Y) (hcs : constantCoeff s = 1)
    (hw : q Y s Z*w^2 = Z^2) (hcw : constantCoeff w = 1) (n : ℕ) :
    ((line 0 w n : ℤ) : ℚ) = a n := by
  have hn : s ≠ 0 := by intro h; simp [h] at hcs
  have hn' : w ≠ 0 := by intro h; simp [h] at hcw
  have hq : q Y s Z ≠ 0 := by
    intro h
    have hz : (Z:S ℤ) ≠ 0 := by
      intro hh
      have hh2 := coeff_index_single_self_X (R:=ℤ) false
      rw [← show (Z:S ℤ) = X false from rfl,hh,coeff_zero] at hh2
      contradiction
    rw [h,zero_mul] at hw
    exact pow_ne_zero 2 hz hw.symm
  have he (i : ℕ) : rel (line 0 w) i = 0 := by
    rw [← cr]
    exact equation s w 0 (by decide) hs hn hn' hq
      (by rw [hw,sq,Derivation.leibniz,tz]; simp)
      (by rw [hw,sq,Derivation.leibniz,ez]; simp [smul_eq_mul]; ring) i
  apply uniq (fun k => ((line 0 w k : ℤ) : ℚ)) a
  · simp [line,coeff_zero_eq_constantCoeff_apply,hcw,a]
  · intros i hi _
    exact_mod_cast hi.ne'
  · intros i _
    rw [ar]
    have h := congrArg (Int.castRingHom ℚ) (he i)
    simp only [rel,apply_ite (Int.castRingHom ℚ),map_add,map_mul,map_sub,map_neg,map_pow,
      map_natCast,map_ofNat,map_zero,Int.coe_castRingHom] at h
    exact h

lemma pair_of_mul (f g : S R) (b : Idx) (h : coeff b (f*g) ≠ 0) :
    ∃ i j, i+j=b ∧ coeff i f ≠ 0 ∧ coeff j g ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩,hij,h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,j,Finset.HasAntidiagonal.mem_antidiagonal.mp hij,left_ne_zero_of_mul h',right_ne_zero_of_mul h'⟩

-- 对指数 (i,j) 同时限制 j-3i 的下界与 2j-5i 的上界。
def cut (k : ℤ) (f : S R) : Prop := ∀ b, coeff b f ≠ 0 →
  3*b true ≤ b false ∧ 2*(b false:ℤ) - 5*b true ≤ k
section
variable {k l : ℤ} {f g : S R}
lemma cut.up (hf : cut k f) (h : k ≤ l) : cut l f :=
  fun b hb => ⟨(hf b hb).1, (hf b hb).2.trans h⟩
lemma cut.mul (hf : cut k f) (hg : cut l g) : cut (k+l) (f*g) := by
  intro b hb
  obtain ⟨i,j,rfl,hi,hj⟩ := pair_of_mul f g b hb
  specialize hf i hi
  specialize hg j hj
  simp only [Finsupp.add_apply]
  omega
lemma cut.add (hf : cut k f) (hg : cut l g) : cut (max k l) (f+g) := by
  intro b hb
  rw [map_add] at hb
  by_cases h : coeff b f = 0
  · rw [h,zero_add] at hb
    exact hg.up (le_max_right ..) b hb
  exact hf.up (le_max_left ..) b h
lemma cut.neg (hf : cut k f) : cut k (-f) := by
  intro b hb
  exact hf b (by simpa using hb)
lemma cut.sub (hf : cut k f) (hg : cut l g) : cut (max k l) (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma cut.one : cut 0 (1:S R) := by
  intro b hb
  simp [coeff_one] at hb
  rw [hb.1]
  simp
lemma cut.num (n : ℕ) [n.AtLeastTwo] : cut 0 (OfNat.ofNat n : S R) := by
  intro b hb
  by_cases h : b = 0
  · subst b; simp
  exfalso
  apply hb
  change coeff b ((n:ℕ):S R) = 0
  rw [← map_natCast (C (σ:=Bool) (R:=R)),coeff_C_of_ne_zero h]
lemma cut.pow (hf : cut k f) (n : ℕ) : cut (k*n) (f^n) := by
  induction n with
  | zero => simpa using (cut.one (R:=R))
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul hf).up (by push_cast; linarith)
lemma cut.z : cut 2 (Z:S R) := by
  intro b hb
  simp [Z,coeff_X] at hb
  rw [hb.1]
  simp
lemma cut.y : cut 1 (Y:S R) := by
  intro b hb
  rw [Y,U,Z,X_pow_eq,X_def,monomial_mul_monomial] at hb
  have he := eq_of_coeff_monomial_ne_zero hb
  subst b
  norm_num
end
def a0 (x z : R) := q x 0 z
def a1 (x z : R) := (22-32*x)*z-106*x^3+228*x^2-152*x+30
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma bd : cut 6 (a0 Y Z : S R) ∧ cut 3 (a1 Y Z : S R) ∧ cut 6 (disc Y : S R) := by
  simp only [a0,a1,q,c,d,disc,zero_mul,mul_zero,add_zero,sub_zero,zero_sub,← neg_mul]
  refine ⟨?_,?_,?_⟩
  · exact cut.up (cut.add (cut.add (cut.add (cut.mul (cut.num 4) (cut.pow cut.z 3)) (cut.mul (cut.sub cut.one (cut.mul (cut.num 4) cut.y)) (cut.pow cut.z 2))) (cut.mul (cut.sub (cut.add (cut.sub (cut.add (cut.mul (cut.neg (cut.num 120)) (cut.pow cut.y 4)) (cut.mul (cut.num 380) (cut.pow cut.y 3))) (cut.mul (cut.num 392) (cut.pow cut.y 2))) (cut.mul (cut.num 166) cut.y)) (cut.num 22)) cut.z)) (cut.sub (cut.add (cut.sub (cut.add (cut.sub (cut.add (cut.mul (cut.neg (cut.num 133)) (cut.pow cut.y 6)) (cut.mul (cut.num 1328) (cut.pow cut.y 5))) (cut.mul (cut.num 2918) (cut.pow cut.y 4))) (cut.mul (cut.num 2896) (cut.pow cut.y 3))) (cut.mul (cut.num 1468) (cut.pow cut.y 2))) (cut.mul (cut.num 358) cut.y)) (cut.num 30))) (by decide)
  · exact cut.up (cut.add (cut.sub (cut.add (cut.sub (cut.mul (cut.sub (cut.num 22) (cut.mul (cut.num 32) cut.y)) cut.z) (cut.mul (cut.num 106) (cut.pow cut.y 3))) (cut.mul (cut.num 228) (cut.pow cut.y 2))) (cut.mul (cut.num 152) cut.y)) (cut.num 30)) (by decide)
  · exact cut.up (cut.sub (cut.sub (cut.add (cut.sub (cut.add (cut.sub cut.one (cut.mul (cut.num 14) cut.y)) (cut.mul (cut.num 57) (cut.pow cut.y 2))) (cut.mul (cut.num 106) (cut.pow cut.y 3))) (cut.mul (cut.num 90) (cut.pow cut.y 4))) (cut.mul (cut.num 16) (cut.pow cut.y 5))) (cut.mul (cut.num 19) (cut.pow cut.y 6))) (by decide)

set_option maxHeartbeats 3000000 in
lemma decomp (s : S R) (hs : s^2 = disc Y) (n : ℕ) :
    ∃ A B, cut (6*n) A ∧ cut (6*n-3) B ∧
      q Y s Z^n = A+s*B ∧ q Y (-s) Z^n = A-s*B := by
  have h (u : S R) : q Y u Z = a0 Y Z + u*a1 Y Z := by unfold a0 a1 q c d; ring
  obtain ⟨h0,h1,h2⟩ := bd (R:=R)
  induction n with
  | zero =>
    refine ⟨1,0,by simpa using (cut.one (R:=R)),?_,by simp,by simp⟩
    intro b hb
    simp at hb
  | succ n ih =>
    obtain ⟨A,B,ha,hb,hp,hm⟩ := ih
    refine ⟨A*a0 Y Z+disc Y*B*a1 Y Z,A*a1 Y Z+B*a0 Y Z,?_,?_,?_,?_⟩
    · exact ((ha.mul h0).add ((h2.mul hb).mul h1)).up (by omega)
    · exact ((ha.mul h1).add (hb.mul h0)).up (by omega)
    · rw [pow_succ,hp,h,← hs]; ring
    · rw [pow_succ,hm,h,← hs]; ring

def onDiag (s : S R) := ∀ b, coeff b s ≠ 0 → b false = 3*b true
lemma diagonal (s : S ℤ) (hs : s^2 = disc Y) (hc : constantCoeff s = 1) : onDiag s := by
  have h := congrArg (e (R:=ℤ)) hs
  simp only [disc,Derivation.leibniz_pow,map_add,map_sub, Derivation.leibniz,
    Derivation.map_one_eq_zero,derNum (e (R:=ℤ)) 14,derNum (e (R:=ℤ)) 57,derNum (e (R:=ℤ)) 106,
    derNum (e (R:=ℤ)) 90,derNum (e (R:=ℤ)) 16,derNum (e (R:=ℤ)) 19,ey,smul_eq_mul,nsmul_eq_mul] at h
  have hn : s ≠ 0 := by intro h; simp [h] at hc
  have h2 : (2:S ℤ) ≠ 0 := by intro h; simpa [map_ofNat] using congrArg constantCoeff h
  norm_num [hn,h2] at h
  intro b hb
  have hh := ce b s
  rw [h,coeff_zero] at hh
  have hh' := (mul_eq_zero.mp hh.symm).resolve_right hb
  omega

lemma initial (s : S R) (hs : onDiag s) (hc : constantCoeff s = 1)
    (n : ℕ) (a : R) :
    line n (q Y (C a*s) Z ^ (n/2)) 0 = line n (q 0 (C a) Z ^ (n/2)) 0 := by
  let I := Ideal.span ({(U:S R)} : Set (S R))
  let f := Ideal.Quotient.mk I
  have hu : f U = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy : f Y = 0 := by simp [Y,hu]
  have hds : U ∣ s-1 := by
    rw [U,← pow_one (X true : S R),X_pow_dvd_iff]
    intro b hb
    rw [map_sub,sub_eq_zero]
    by_cases hh : b = 0
    · simp [hh,coeff_zero_eq_constantCoeff_apply,hc]
    rw [coeff_one,if_neg hh]
    by_contra h
    specialize hs b h
    exact hh (i_ext (by simp; omega) (by simp; omega))
  have hfs : f s = 1 := by
    have he : f (s-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr hds)
    simpa [sub_eq_zero] using he
  have hp : f (q Y (C a*s) Z ^ (n/2) - q 0 (C a) Z ^ (n/2)) = 0 := by
    simp only [q,c,d,map_sub,map_add,map_mul,map_pow,map_zero,hy,hfs,mul_one,sub_self]
  have he : (U:S R) ∣ q Y (C a*s) Z ^ (n/2) - q 0 (C a) Z ^ (n/2) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  rw [U,← pow_one (X true : S R),X_pow_dvd_iff] at he
  have hh := he (ix 0 (3*0+n)) (by simp)
  rw [map_sub] at hh
  exact sub_eq_zero.mp hh

lemma scalar (b : R) : cut 0 (C b : S R) := by
  intro i hi
  by_cases h : i = 0
  · subst i; simp
  exact (hi (coeff_C_of_ne_zero h b)).elim
lemma lead (b : R) (n : ℕ) : line n ((Z+C b)^n) 0 = 1 := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    rw [pow_succ',add_mul]
    have h0 : line (n+1) (C b*(Z+C b)^n) 0 = 0 := by
      by_contra h
      have hh := ((scalar b).mul ((cut.z.add (scalar b)).pow n)) _ h
      simp at hh
    rw [show ∀ f g : S R, line (n+1) (f+g) 0 = line (n+1) f 0 + line (n+1) g 0 from fun _ _ => map_add _ _ _]
    rw [stepZ,ih,h0,add_zero]
section
variable {p : ℕ} [hp : Fact p.Prime]
set_option maxHeartbeats 3000000 in
lemma fig (b t : ZMod p) (k : ℕ) (hk : k < p) :
    line (p-1) ((Z+C b)^(p-1)*(4*(Z+C b)+C t)^k) 0 = t^k := by
  induction k with
  | zero => simp [lead]
  | succ k ih =>
    let w := ((4*(Z+C b)+C t)^k:S (ZMod p))
    have hv : line (p-1) (Z^p*w) 0 = 0 := by
      rw [line,Z,X_pow_eq,coeff_monomial_mul,if_neg]
      intro h
      have hh := h false
      simp at hh
      have := hp.out.pos
      omega
    have hw : line (p-1) w 0 = 0 := by
      by_contra h
      have hh := ((((cut.num 4).mul (cut.z.add (scalar b))).add (scalar t)).pow k) _ h
      simp at hh
      omega
    have hf : (Z+C b : S (ZMod p))^p = Z^p+C b := by
      let : CharP (S (ZMod p)) p :=
        charP_of_injective_ringHom (f:=C) C_injective p
      rw [add_pow_char,← map_pow,ZMod.pow_card]
    have he : (Z+C b)^(p-1)*(4*(Z+C b)+C t)^(k+1) =
        4*(Z^p*w+C b*w)+C t*((Z+C b)^(p-1)*w) := by
      rw [← add_mul,← hf]
      have hs : (Z+C b : S (ZMod p))^p = (Z+C b)^(p-1)*(Z+C b) := by
        rw [← pow_succ,Nat.sub_add_cancel hp.out.one_le]
      rw [hs]
      unfold w
      rw [pow_succ]
      ring
    have h4 : (4:S (ZMod p)) = C (4:ZMod p) := by rw [map_ofNat]
    have hl (a : ZMod p) (f : S (ZMod p)) :
        line (p-1) (C a*f) 0 = a*line (p-1) f 0 := coeff_C_mul ..
    have ha (f g : S (ZMod p)) : line (p-1) (f+g) 0 = line (p-1) f 0 + line (p-1) g 0 :=
      map_add _ _ _
    rw [he,ha,h4,hl,ha,hv,hl,hw,hl]
    change _ + t*line (p-1) ((Z+C b)^(p-1)*(4*(Z+C b)+C t)^k) 0 = _
    rw [ih (by omega),pow_succ]
    ring
lemma split23 (ho : Odd p) (hj : jacobiSym p 23 = 1) :
    (-23:ZMod p)^(p/2) = 1 := by
  have h : legendreSym p (-23) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg 23 ho, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ho)]
    rw [jacobiSym.quadratic_reciprocity ho (show Odd 23 by decide),
      show (23:ℕ)/2 = 11 by decide,pow_mul] at hj
    rw [show ((23:ℕ):ℤ) = 23 by norm_num] at hj
    have e : ((-1:ℤ)^(p/2)) ^ 11 = (-1:ℤ)^(p/2) := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [e] at hj
    exact hj
  simpa [h] using (legendreSym.eq_pow p (-23)).symm

-- 由二次互反律，两支解具有相同的初值。递推在次数小于 p 时确定其余系数。
set_option maxHeartbeats 3000000 in
lemma agree (ho : Odd p) (hj : jacobiSym p 23 = 1) (s : S (ZMod p))
    (hs : s^2 = disc Y) (hc : constantCoeff s = 1) (hd : onDiag s)
    (n : ℕ) (hn : n < p) :
    line (p-1) (q Y s Z^(p/2)) n = line (p-1) (q Y (-s) Z^(p/2)) n := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp ho
  have pp := hp.out.two_le
  have hp' : 2*(p/2) = p-1 := by omega
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have plus : line (p-1) (q Y s Z^(p/2)) 0 = 1 := by
    have h := initial s hd hc (p-1) 1
    rw [show (p-1)/2 = p/2 by omega,map_one,one_mul] at h
    have he : (q 0 1 Z : S (ZMod p)) = (Z+C 0)^2*(4*(Z+C 0)+C 1) := by
      rw [map_zero,map_one]; unfold q c d; ring
    rw [h,he,mul_pow,← pow_mul,hp',fig 0 1 _ (by omega),one_pow]
  have minus : line (p-1) (q Y (-s) Z^(p/2)) 0 = 1 := by
    have h := initial s hd hc (p-1) (-1)
    rw [show (p-1)/2 = p/2 by omega,map_neg,map_one,neg_one_mul] at h
    have he : (q 0 (-1) Z : S (ZMod p)) = (Z+C 2)^2*(4*(Z+C 2)+C (-23)) := by
      simp only [map_neg,map_ofNat]; unfold q c d; ring
    rw [h,he,mul_pow,← pow_mul,hp',fig 2 (-23) _ (by omega),split23 ho hj]
  have sol (u : S (ZMod p)) (hu : u^2 = disc Y) (hu0 : u ≠ 0)
      (hu1 : line (p-1) (q Y u Z^(p/2)) 0 = 1) (i : ℕ) :
      rel (line (p-1) (q Y u Z^(p/2))) i = 0 := by
    have hw : q Y u Z^(p/2) ≠ 0 := by
      intro h
      simp [h,line] at hu1
    have hq : q Y u Z ≠ 0 := by
      intro h
      rw [h,zero_pow (show p/2 ≠ 0 by omega)] at hw
      contradiction
    have h0 : (p:S (ZMod p)) = 0 := by
      rw [← map_natCast (C (R:=ZMod p) (σ:=Bool)),ZMod.natCast_self,map_zero]
    have he : q Y u Z*(q Y u Z^(p/2))^2 = q Y u Z^p := by
      rw [← pow_mul,Nat.mul_comm,hp',← pow_succ',Nat.sub_add_cancel (by omega)]
    rw [← cr]
    apply equation u _ _ h2 hu hu0 hw hq
    · rw [he,Derivation.leibniz_pow,nsmul_eq_mul,h0,zero_mul]
    · rw [he,Derivation.leibniz_pow,nsmul_eq_mul,h0,zero_mul,Nat.sub_add_cancel (by omega),h0]
      ring
  have hsn : s ≠ 0 := by intro h; simp [h] at hc
  apply uniq _ _ (plus.trans minus.symm)
  · intro i hi hin
    exact fun hi0 => Nat.not_dvd_of_pos_of_lt hi (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hi0)
  · intro i _
    rw [sol s hs hsn plus,sol (-s) (by rw [neg_sq,hs]) (neg_ne_zero.mpr hsn) minus]

-- 先消掉 B 在 j = 3i+p-1 上的系数，再用次数界排除 A 中除首项以外的贡献。
set_option maxHeartbeats 3000000 in
lemma filterH (ho : Odd p) (hj : jacobiSym p 23 = 1) (s : S (ZMod p))
    (hs : s^2 = disc Y) (hc : constantCoeff s = 1) (hd : onDiag s) :
    ∀ b, coeff b (q Y s Z^(p/2)) ≠ 0 → p ∣ b true → p ∣ b false+1 → b = ix 0 (p-1) := by
  obtain ⟨A,B,hA,hB,eA,eB⟩ := decomp s hs (p/2)
  have hp2 := Nat.odd_iff.mp ho
  have pp := hp.out.two_le
  have zero (i : ℕ) (hi : i < p) : line (p-1) (s*B) i = 0 := by
    have h := agree ho hj s hs hc hd i hi
    rw [eA,eB,line,line,map_add,map_sub] at h
    have h2 : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    apply mul_left_cancel₀ h2
    unfold line
    linear_combination h
  have vanish (i : ℕ) : line (p-1) B i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra hn
      have hh := hB _ hn
      simp only [iF,iT] at hh
      have hi : i < p := by omega
      have hn' : line (p-1) ((s-1)*B) i ≠ 0 := by
        unfold line at *
        rw [sub_mul,one_mul,map_sub,zero i hi,zero_sub]
        exact neg_ne_zero.mpr hn
      obtain ⟨a,b,hab,ha,hb⟩ := pair_of_mul _ _ _ hn'
      have hna : a ≠ 0 := by
        intro h
        simp [h,coeff_zero_eq_constantCoeff_apply,hc] at ha
      rw [map_sub,coeff_one,if_neg hna,sub_zero] at ha
      have he := hd a ha
      have ht := DFunLike.congr_fun hab true
      have hf := DFunLike.congr_fun hab false
      simp only [Finsupp.add_apply,iT,iF] at ht hf
      have hat : a true ≠ 0 := by
        intro h
        exact hna (i_ext (by simpa) (by simp; omega))
      apply hb
      have hh' : b = ix (b true) (3*b true+(p-1)) := i_ext (by simp) (by simp; omega)
      exact hh'.symm ▸ ih (b true) (by omega)
  have off (i : Idx) (hi : coeff i B ≠ 0) : i false ≠ 3*i true + (p-1) := by
    intro he
    have heq : ix (i true) (3*i true+(p-1)) = i := i_ext (by simp) (by simp [he])
    have h := vanish (i true)
    rw [line,heq] at h
    exact hi h
  intro b hb ht hf
  rw [eA,map_add] at hb
  have key (hl : 3*b true ≤ b false) (hu : 2*b false ≤ 6*(p/2)+6*b true) :
      b false = 3*b true+(p-1) := by
    have hv := Nat.dvd_sub hf (dvd_mul_of_dvd_right ht 3)
    have he := Nat.le_of_dvd (show 0 < b false+1-3*b true by omega) hv
    by_contra hn
    have hw := Nat.dvd_sub hv (dvd_refl p)
    have := Nat.le_of_dvd (show 0 < b false+1-3*b true-p by omega) hw
    omega
  by_cases ha : coeff b A = 0
  · rw [ha,zero_add] at hb
    obtain ⟨a,i,h,ha',hi⟩ := pair_of_mul _ _ _ hb
    have he := hd a ha'
    have hh := hB i hi
    have ht' := DFunLike.congr_fun h true
    have hf' := DFunLike.congr_fun h false
    simp only [Finsupp.add_apply] at ht' hf'
    have := key (by omega) (by omega)
    exact (off i hi (by omega)).elim
  have hh := hA b ha
  have := key hh.1 (by omega)
  have hz : b true = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ht
    omega
  exact i_ext (by simp [hz]) (by simp; omega)

-- Frobenius 将第二个因子的指数乘以 p，故平移后的对角线上只有第一因子的指定剩余类有贡献。
set_option maxHeartbeats 3000000 in
lemma extract (H w : S (ZMod p))
    (hf : ∀ b, coeff b H ≠ 0 → p ∣ b true → p ∣ b false+1 → b = ix 0 (p-1))
    (n : ℕ) :
    coeff (ix 0 (p-1) + p • ix n (3*n)) (H*w^p) =
      coeff (ix 0 (p-1)) H * coeff (ix n (3*n)) w := by
  have hpow (b : Idx) : coeff b (w^p) = coeff b (expand p hp.out.ne_zero w) := by
    rw [← map_frobenius_expand p hp.out.ne_zero,coeff_map,frobenius_def,ZMod.pow_card]
  rw [coeff_mul, Finset.sum_eq_single_of_mem (ix 0 (p-1),p • ix n (3*n))
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
  · rw [hpow,coeff_expand_smul]
  rintro ⟨i,j⟩ hij hne
  change coeff i H * coeff j (w^p) = 0
  rw [hpow]
  by_contra hn
  have hd (u : Bool) : p ∣ j u := by
    by_contra hn'
    exact right_ne_zero_of_mul hn (coeff_expand_of_not_dvd p hp.out.ne_zero w hn')
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  change i+j = ix 0 (p-1) + p • ix n (3*n) at h
  have ht := DFunLike.congr_fun h true
  have hz := DFunLike.congr_fun h false
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,iT,iF,zero_add] at ht hz
  have ht' : p ∣ i true := (Nat.dvd_add_left (hd true)).mp (ht.symm ▸ dvd_mul_right p n)
  have hz' : p ∣ i false+1 := by
    apply (Nat.dvd_add_left (hd false)).mp
    rw [add_right_comm,hz,add_right_comm,Nat.sub_add_cancel hp.out.one_le]
    exact dvd_add (dvd_refl p) (dvd_mul_right _ _)
  have hi := hf i (left_ne_zero_of_mul hn) ht' hz'
  subst i
  exact hne (Prod.ext rfl (add_left_cancel h))

set_option maxHeartbeats 3000000 in
lemma odd_case (ho : Odd p) (hj : jacobiSym p 23 = 1) (s w : S (ZMod p))
    (hs : s^2 = disc Y) (hc : constantCoeff s = 1) (hd : onDiag s)
    (hw : q Y s Z*w^2 = Z^2) (hw0 : constantCoeff w = 1) (n : ℕ) :
    line 0 w (n*p) = line 0 w n := by
  have hmod := Nat.odd_iff.mp ho
  have he : q Y s Z^(p/2)*w^p = Z^(p-1)*w := by
    have hw' : w^p = (w^2)^(p/2)*w := by
      rw [← pow_mul,← pow_succ,show 2*(p/2)+1=p by omega]
    rw [hw',← mul_assoc,← mul_pow,hw,← pow_mul,show 2*(p/2)=p-1 by omega]
  have hh (k : ℕ) : line 0 w (k*p) =
      coeff (ix 0 (p-1)) (q Y s Z^(p/2)) * line 0 w k := by
    have h := extract _ w (filterH ho hj s hs hc hd) k
    rw [he,Z,X_pow_eq,show ix 0 (p-1) = Finsupp.single false (p-1) by simp [ix],
      coeff_add_monomial_mul,one_mul] at h
    rw [show p • ix k (3*k) = ix (k*p) (3*(k*p)) by
      apply i_ext <;> simp [Finsupp.smul_apply] <;> ring] at h
    simpa only [line,add_zero,ix,Finsupp.single_zero,zero_add,Z] using h
  have h0 := hh 0
  simp only [zero_mul,mul_zero,line,add_zero,iz,coeff_zero_eq_constantCoeff_apply,hw0,mul_one] at h0
  rw [hh,← h0,one_mul]
end

-- 模 2 时，单位的非常数项为 U³ Z⁸，它的正次幂都严格位于对角线下方。
set_option maxHeartbeats 3000000 in
lemma two_case (w : S (ZMod 2)) (hw : (1+U*Z^2*Y^2)*w = 1)
    (n : ℕ) (hn : 0 < n) : line 0 w n = 0 := by
  have van (i : ℕ) : ∀ b : Idx, b true = i → 3*b true ≤ b false → b ≠ 0 → coeff b w = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro b hb hle hne
      have he : w + U*Z^2*Y^2*w = 1 := by rw [add_mul,one_mul] at hw; exact hw
      have hc := congrArg (coeff b) he
      rw [map_add,coeff_one,if_neg hne] at hc
      by_contra hn'
      have hh : coeff b (U*Z^2*Y^2*w) ≠ 0 := by
        intro h
        exact hn' (by rwa [h,add_zero] at hc)
      obtain ⟨a,d,had,ha,hd⟩ := pair_of_mul _ _ _ hh
      rw [show (U*Z^2*Y^2:S (ZMod 2)) = U^3*Z^8 by unfold Y; ring,
        U,Z,X_pow_eq,X_pow_eq,monomial_mul_monomial] at ha
      have ha' := eq_of_coeff_monomial_ne_zero ha
      subst a
      have ht := DFunLike.congr_fun had true
      have hf := DFunLike.congr_fun had false
      simp at ht hf
      apply hd
      apply ih (d true) (by omega) d rfl (by omega)
      intro h
      simp [h] at hf ht
      omega
  exact van n _ (by simp) (by simp) (fun h => by
    have := DFunLike.congr_fun h true
    simp at this
    omega)

set_option maxHeartbeats 3000000 in
lemma congruence (p n : ℕ) (hp : p.Prime) (hj : jacobiSym p 23 = 1) (hn : 0 < n)
    (s w : S ℤ) (hs : s^2 = disc Y) (hc : constantCoeff s = 1)
    (hw : q Y s Z*w^2 = Z^2) (hw0 : constantCoeff w = 1)
    (hk : ∃ k, (1+U*Z^2*Y^2)*w = 1+2*k) :
    ((line 0 w (n*p) : ℤ) : ZMod p) = ((line 0 w n : ℤ) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let f : S ℤ →+* S (ZMod p) := MvPowerSeries.map (Int.castRingHom (ZMod p))
  change line 0 (f w) (n*p) = line 0 (f w) n
  have fu : f U = U := map_X _ _
  have fz : f Z = Z := map_X _ _
  have fy : f Y = Y := by simp only [Y,map_mul,map_pow,fu,fz]
  rcases hp.eq_two_or_odd with h|ho
  · subst p
    obtain ⟨k,hk⟩ := hk
    have hh := congrArg f hk
    have ht : (2:S (ZMod 2)) = 0 := by
      rw [← map_ofNat (C (σ:=Bool) (R:=ZMod 2)) 2,show (2:ZMod 2) = 0 from ZMod.natCast_self 2,map_zero]
    rw [map_mul,map_add,map_one,map_mul,map_mul,fu,map_pow,fz,map_pow,fy,
      map_add,map_one,map_mul,map_ofNat,ht,zero_mul,add_zero] at hh
    rw [two_case _ hh (n*2) (by omega),two_case _ hh n hn]
  · refine odd_case (Nat.odd_iff.mpr ho) hj (f s) (f w) ?_ ?_ ?_ ?_ ?_ n
    · simpa only [disc,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,fy] using congrArg f hs
    · simp [f,hc]
    · intro b hb
      exact diagonal s hs hc b (fun h => hb (by simp [f,h]))
    · simpa only [q,c,d,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,map_one,fy,fz]
        using congrArg f hw
    · simp [f,hw0]

end A224529

open A224529 OMA.S_oeis_a224529 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224529.main := by
  intro p n hp hj hn
  obtain ⟨s,w,hs,hc,hw,hw0,hk⟩ := model
  have h := congruence p n hp hj hn s w hs hc hw hw0 hk
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.symm
  refine ⟨z, ?_⟩
  rw [← identify s w hs hc hw hw0,← identify s w hs hc hw hw0,
    ← Int.cast_sub,hz,Int.cast_mul,Int.cast_natCast,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast hp.ne_zero
