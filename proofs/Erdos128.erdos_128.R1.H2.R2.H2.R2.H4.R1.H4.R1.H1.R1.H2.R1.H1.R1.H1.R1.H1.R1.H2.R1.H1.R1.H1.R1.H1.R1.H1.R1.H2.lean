import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
The finite certificate combines rational linear inequalities on boxes.
The box bounds for the cycle products come from McCormick inequalities.
The quadratic bound for the largest triple gives additional tangent rows.
-/

namespace OMA
open Finset
open scoped BigOperators

private abbrev V := Fin 16 → ℚ
private abbrev Box := (Fin 9 → ℚ) × (Fin 9 → ℚ)
private abbrev Row := V × ℚ
private def mass (i : Fin 9) : Fin 16 := i.castAdd 7
private def cyc (i : Fin 7) : Fin 9 := i.natAdd 2
private def edg (i : Fin 7) : Fin 16 := i.natAdd 9
private def basis (i : Fin 16) : V := fun j => if j = i then 1 else 0
private def vz : V := fun _ => 0
private def ev (v d : V) : ℚ := ∑ i, d i*v i
private def valid (v : V) (r : Row) : Prop := ev v r.1 ≤ r.2
private def s (v : V) (i : Fin 7) := v (mass (cyc i))
private def A (v : V) := v (mass 0)
private def B (v : V) := v (mass 1)
private def k (v : V) (i : Fin 7) := s v i+s v (i+2)+s v (i+4)
private def w (v : V) (i : Fin 7) := s v (i+1)+s v (i+3)+s v (i+5)+s v (i+6)
private def e (v : V) := ∑ i : Fin 7, v (edg i)
private def g (v : V) := s v 1^2+s v 3^2+s v 5^2+s v 6^2+
  s v 1*s v 6+s v 3*s v 5+s v 5*s v 6
private def t : ℚ := 1/50
private def X (v : V) := t*A v/(1/2-B v)
private def low (D M k : ℚ) := if D ≤ k then t*k/D else max 0 (t-M*(D-k))
private def frac (q x p : ℚ) := (2*t+(1-q)*(x-p))/(1+q)

private structure Model (v : V) : Prop where
  ab : A v ≤ B v
  bmax : B v ≤ 7/25
  amax : A v ≤ 13/50
  sumlo : 1/2 ≤ A v+B v
  pos : ∀ i, 0 < s v i
  massEq : A v+B v+(∑ i, s v i)=1
  top : ∀ i, k v i ≤ k v 0
  kmax : k v 0 ≤ A v
  topLo : 1/2 ≤ A v+k v 0
  orient : s v 4 ≤ s v 0
  edge : ∀ i, v (edg i)=s v i*s v (i+1)
  eRange : 3/500 < e v ∧ e v < 11/250
  geom : g v ≤ e v
  cut : 2*(A v+B v)*t-(2*(A v+B v)-1)*(1/9-X v) < e v
  rows : ∀ i,
    let p := v (edg (i+5))
    let o := e v-p
    let a := max 0 (1-(1/2-B v)/k v i)
    let b := max 0 (1-(1/2-A v)/k v i)
    let q := max 0 (1-(1/2-k v i)/B v)
    let u := low (1/2-A v) (1/2-B v) (k v i)
    let z := low (1/2-B v) (1/2-A v) (k v i)
    o+u ≤ (1/2-B v)*k v i ∧
    2*t+X v+(1-a-b)*o-p+(1-a)*u+(1-b)*z < 1/9 ∧
    o+u+z+min (2*t+X v-p) (frac q (X v) p) < 1/9 ∧
    (1/2-A v ≤ k v i → 4*t+X v+min 1 (w v i/k v i)*o-p < 1/9)

private def inBox (v : V) (box : Box) := ∀ i, box.1 i ≤ v (mass i) ∧ v (mass i) ≤ box.2 i

@[simp] private lemma ev_basis (v : V) (i : Fin 16) : ev v (basis i) = v i := by
  classical
  simp [ev, basis, ite_mul]
@[simp] private lemma ev_add (v a b : V) : ev v (a + b)=ev v a+ev v b := by
  simp [ev,Pi.add_apply,add_mul,sum_add_distrib]
@[simp] private lemma ev_sub (v a b : V) : ev v (a - b)=ev v a-ev v b := by
  simp [ev,Pi.sub_apply,sub_mul,sum_sub_distrib]
@[simp] private lemma ev_mul (v a : V) (q : ℚ) : ev v (q • a)=q*ev v a := by
  simp [ev,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
@[simp] private lemma ev_zero (v : V) : ev v vz=0 := by simp [ev,vz]
private lemma ev_sum {ι : Type} (v : V) (f : ι → V) (I : Finset ι) :
    ev v (fun j => ∑ i ∈ I, f i j)=∑ i ∈ I, ev v (f i) := by
  simp only [ev, sum_mul]
  rw [sum_comm]

private def sa := basis (mass 0)
private def sb := basis (mass 1)
private def ss (i : Fin 7) := basis (mass (cyc i))
private def se (i : Fin 7) := basis (edg i)
private def S := sa + sb
private def K (i : Fin 7) := ss i + ss (i+2) + ss (i+4)
private def E : V := fun j => if 9 ≤ j.val then 1 else 0
private def M : V := fun j => if j.val < 9 then 1 else 0
private lemma ev_forms (v : V) :
    ev v sa=A v ∧ ev v sb=B v ∧ ev v S=A v+B v ∧
    (∀ i,ev v (ss i)=s v i) ∧ (∀ i,ev v (se i)=v (edg i)) ∧
    (∀ i,ev v (K i)=k v i) ∧ ev v E=e v ∧ ev v M=A v+B v+∑ i,s v i := by
  have hE : E=(fun j => ∑ i : Fin 7, se i j) := by
    funext j
    fin_cases j <;> decide +kernel
  have hM : M=S+(fun j => ∑ i : Fin 7, ss i j) := by
    funext j
    fin_cases j <;> decide +kernel
  simp [hE,hM,sa,sb,S,A,B,ss,s,se,K,k,e,ev_sum]

private def frows : List Row :=
    [(sa - sb,0), (vz - S,-1/2), (K 0 - sa,0), (vz - sa - K 0,-1/2), (ss 4 - ss 0,0)] ++
    (List.ofFn fun i : Fin 6 => (K i.succ - K 0,0)) ++ [(M,1),(vz - M,-1),(vz,0)]

private lemma frows_ok (v : V) (h : Model v) (r : Row) (hr : r ∈ frows) : valid v r := by
  obtain ⟨ha,hb,hS,hs,he,hk,hE,hM⟩ := ev_forms v
  rw [frows] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hr
  rcases hr with ((hr|hr|hr|hr|hr)|⟨i,hr⟩)|(hr|hr|hr) <;>
    subst r <;> simp only [valid,ev_sub,ev_zero,ha,hb,hS,hs,hk,hM]
  · linarith only [h.ab]
  · linarith only [h.sumlo]
  · linarith only [h.kmax]
  · linarith only [h.topLo]
  · linarith only [h.orient]
  · linarith only [h.top i.succ]
  · exact h.massEq.le
  · linarith only [h.massEq]
  · rfl

private lemma seven (v : V) (i : Fin 7) : (∑ j,s v j)=k v i+w v i := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by decide +revert
  rw [show (∑ j,s v j)=s v 0+s v 1+s v 2+s v 3+s v 4+s v 5+s v 6 by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change s v 0+(s v 1+(s v 2+(s v 3+(s v 4+(s v 5+(s v 6+0)))))) = _
    ring]
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [k,w,Fin.reduceAdd] <;> ring

private lemma w_eq {v : V} (h : Model v) (i : Fin 7) : w v i=1-(A v+B v)-k v i := by
  linarith only [seven v i,h.massEq]

private lemma x_lower {v : V} (h : Model v) (a b : ℚ)
    (ha : a ≤ A v) (hb : b ≤ B v) (hbd : b < 1/2) :
    max (t*(max (1/2) (a+b))/(1-max (1/2) (a+b))) (t*a/(1/2-b)) ≤ X v := by
  have h₁ : 0 < 1-(A v+B v) := by linarith only [h.amax,h.bmax]
  have h₂ : 0 < 1/2-B v := by linarith only [h.bmax]
  have h₃ : max (1/2) (a+b) ≤ A v+B v := max_le h.sumlo (add_le_add ha hb)
  have h₄ : 0 < 1-max (1/2) (a+b) := by linarith
  have h₅ : 0 ≤ A v := by linarith only [h.sumlo,h.bmax]
  have ht : 0 < t := by norm_num [t]
  apply max_le
  · apply le_trans (b := t*(A v+B v)/(1-(A v+B v)))
    · rw [div_le_div_iff₀ h₄ h₁]
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr h₃)]
    · unfold X
      rw [div_le_div_iff₀ h₁ h₂]
      have hh := mul_nonneg (sub_nonneg.mpr h.ab) (sub_nonneg.mpr h.sumlo)
      nlinarith only [mul_nonneg ht.le hh]
  · unfold X
    rw [div_le_div_iff₀ (sub_pos.mpr hbd) h₂]
    nlinarith only [mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr ha) h₂.le),
      mul_nonneg ht.le (mul_nonneg h₅ (sub_nonneg.mpr hb))]

private lemma low_bound (d D m M z k : ℚ) (hd : 0 < d) (hD : 0 < D) (hdD : d ≤ D)
    (hz : z ≤ k) (hk : 0 ≤ k) (hm : 0 ≤ m) (hmM : m ≤ M) :
    low D M z ≤ low d m k := by
  have ht : 0 < t := by norm_num [t]
  unfold low
  split_ifs with hDz hdk hdk
  · rw [div_le_div_iff₀ hD hd]
    nlinarith only [mul_nonneg ht.le (mul_nonneg hk (sub_nonneg.mpr hdD)),
      mul_nonneg ht.le (mul_nonneg hd.le (sub_nonneg.mpr hz))]
  · exfalso
    exact hdk (hdD.trans (hDz.trans hz))
  · apply max_le (div_nonneg (mul_nonneg ht.le hk) hd.le)
    have hh : t ≤ t*k/d := (le_div_iff₀ hd).2 (by
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hdk)])
    exact (sub_le_self _ (mul_nonneg (hm.trans hmM) (sub_nonneg.mpr (le_of_not_ge hDz)))).trans hh
  · apply max_le_max_left
    have hh := mul_le_mul hmM (show d-k ≤ D-z by linarith) (by linarith) (hm.trans hmM)
    linarith

private lemma max_ratio (d D a b : ℚ) (hd : 0 ≤ d) (hdD : d ≤ D)
    (ha : 0 < a) (hab : a ≤ b) :
    max 0 (1-D/a) ≤ max 0 (1-d/b) := by
  apply max_le_max_left
  have hh : d/b ≤ D/a := by
    rw [div_le_div_iff₀ (ha.trans_le hab) ha]
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hab),
      mul_nonneg (sub_nonneg.mpr hdD) (ha.trans_le hab).le]
  linarith

private lemma frac_lower (q Q x p y : ℚ) (hq : 0 ≤ q) (hqQ : q ≤ Q) (hQ : Q ≤ 1)
    (hx : x ≤ y) (hp : p ≤ t+x) :
    frac Q x p ≤ min (2*t+y-p) (frac q y p) := by
  have h₁ : 0 < 1+q := by linarith
  have h₂ : 0 < 1+Q := by linarith
  unfold frac
  apply le_min
  · apply le_trans _ (show 2*t+x-p ≤ 2*t+y-p by linarith)
    rw [div_le_iff₀ h₂]
    nlinarith only [mul_nonneg (hq.trans hqQ) (sub_nonneg.mpr hp)]
  · apply le_trans (b := (2*t+(1-q)*(x-p))/(1+q))
    · rw [div_le_div_iff₀ h₂ h₁]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hqQ) (sub_nonneg.mpr hp)]
    · rw [div_le_div_iff_of_pos_right h₁]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hqQ.trans hQ)) (sub_nonneg.mpr hx)]

private lemma quad_nonneg (a b c d : ℚ) :
    0 ≤ a^2+b^2+c^2+d^2+a*d+b*c+c*d := by
  nlinarith only [sq_nonneg (a+d),sq_nonneg (b+c),sq_nonneg (c+d),
    sq_nonneg a,sq_nonneg b]


private def ll (bx : Box) (i : Fin 7) := bx.1 (cyc i)
private def rr (bx : Box) (i : Fin 7) := bx.2 (cyc i)
private def Slo (bx : Box) := max (1/2) (bx.1 0+bx.1 1)
private def Shi (bx : Box) := min (54/100) (bx.2 0+bx.2 1)
private def klo₀ (bx : Box) (i : Fin 7) :=
  max (ll bx i+ll bx (i+2)+ll bx (i+4))
    (1-Shi bx-(rr bx (i+1)+rr bx (i+3)+rr bx (i+5)+rr bx (i+6)))
private def klo (bx : Box) (i : Fin 7) :=
  if i=0 then max (klo₀ bx i) (1/2-bx.2 0) else klo₀ bx i
private def wlo₀ (bx : Box) (i : Fin 7) := ll bx (i+1)+ll bx (i+3)+ll bx (i+5)+ll bx (i+6)
private def khi₀ (bx : Box) (i : Fin 7) :=
  min (min (bx.2 0) (rr bx i+rr bx (i+2)+rr bx (i+4))) (1-Slo bx-wlo₀ bx i)
private def khi (bx : Box) (i : Fin 7) := min (khi₀ bx i) (khi₀ bx 0)
private def wlo (bx : Box) (i : Fin 7) :=
  max (wlo₀ bx i) (1-Shi bx-khi₀ bx i)
private def pSum (bx : Box) (i : Fin 7) :=
  let y := min (1-Slo bx-klo bx i-ll bx (i+1)-ll bx (i+3)) (rr bx (i+5)+rr bx (i+6))
  if i=0 then min y (khi bx 0-ll bx 2) else y
private def XL (bx : Box) :=
  max (t*Slo bx/(1-Slo bx)) (t*bx.1 0/(1/2-bx.1 1))
private def oForm (i : Fin 7) := E - se (i+5)
private def emptyRow : Row := (vz,0)
private def badRow : Row := (vz,-1)
private def mc (bx : Box) (i : Fin 7) (xh yh : Bool) : Row :=
  let a := (if xh then rr else ll) bx i
  let b := (if yh then rr else ll) bx (i+1)
  let r := a • ss (i+1) + b • ss i - se i
  if xh == yh then (r,a*b) else (vz - r,-(a*b))
private def localRows (bx : Box) (i : Fin 7) : List Row :=
  let lx := XL bx
  let u := low (1/2-bx.1 0) (1/2-bx.1 1) (klo bx i)
  let v := low (1/2-bx.1 1) (1/2-bx.1 0) (klo bx i)
  let a := max 0 (1-(1/2-bx.2 1)/khi bx i)
  let b := max 0 (1-(1/2-bx.2 0)/khi bx i)
  let q := min (max 0 (1-(1/2-khi bx i)/bx.2 1)) (max 0 (1/2-bx.1 0-wlo bx i)/bx.1 1)
  let p := se (i+5)
  let o := oForm i
  let y := pSum bx i
  [mc bx i false false,mc bx i true true,mc bx i false true,mc bx i true false,
    (p,y^2/4), (o - (1/2-bx.1 1) • K i,-u),
    ((1-a-b) • o - p,1/9-2*t-lx-(1-a)*u-(1-b)*v),
    if min (y^2/4) (rr bx (i+5)*rr bx (i+6)) ≤ t+lx then
      (o - ((1-q)/(1+q)) • p,1/9-u-v-frac q lx 0) else emptyRow,
    if i=0 ∨ 1/2-bx.1 0 ≤ klo bx i then
      (min 1 (wlo bx i/khi bx i) • o - p,1/9-4*t-lx) else emptyRow]

private def tangent (c : Fin 9 → ℚ) : Row :=
  let a := c (cyc 1)
  let b := c (cyc 3)
  let d := c (cyc 5)
  let f := c (cyc 6)
  ((2*a+f) • ss 1 + (2*b+d) • ss 3 + (2*d+b+f) • ss 5 + (2*f+a+d) • ss 6 - E,
    a^2+b^2+d^2+f^2+a*f+b*d+d*f)

private def getRow (bx : Box) (j : ℕ) : Row :=
  if j < 14 then frows[j]?.getD emptyRow
  else if j=15 then (E,11/250)
  else if j < 17 then emptyRow
  else if j < 80 then
    (localRows bx (Fin.ofNat _ ((j-17)/9)))[(j-17)%9]?.getD emptyRow
  else if j=80 then tangent bx.1
  else if j=81 then tangent (fun i => (bx.1 i+bx.2 i)/2)
  else tangent bx.2

private lemma box_terms {v : V} (h : Model v) {bx : Box} (hb : inBox v bx) :
    Slo bx ≤ A v+B v ∧ A v+B v ≤ Shi bx ∧
    (∀ i, klo bx i ≤ k v i ∧ k v i ≤ khi bx i ∧ wlo bx i ≤ w v i ∧
      s v (i+5)+s v (i+6) ≤ pSum bx i) := by
  have hslo : Slo bx ≤ A v+B v := max_le h.sumlo (add_le_add (hb 0).1 (hb 1).1)
  have hshi : A v+B v ≤ Shi bx :=
    le_min (by linarith only [h.amax,h.bmax]) (add_le_add (hb 0).2 (hb 1).2)
  have ll_ok (i : Fin 7) : ll bx i ≤ s v i := (hb (cyc i)).1
  have rr_ok (i : Fin 7) : s v i ≤ rr bx i := (hb (cyc i)).2
  have kwlo (i : Fin 7) : wlo₀ bx i ≤ w v i := by
    unfold wlo₀ w
    linarith only [ll_ok (i+1),ll_ok (i+3),ll_ok (i+5),ll_ok (i+6)]
  have kw0 (i : Fin 7) : k v i ≤ khi₀ bx i := by
    apply le_min (le_min ((h.top i).trans (h.kmax.trans (hb 0).2)) ?_) ?_
    · unfold k
      linarith only [rr_ok i,rr_ok (i+2),rr_ok (i+4)]
    · linarith only [w_eq h i,hslo,kwlo i]
  have kw (i : Fin 7) : k v i ≤ khi bx i := le_min (kw0 i) ((h.top i).trans (kw0 0))
  have kl0 (i : Fin 7) : klo₀ bx i ≤ k v i := by
    apply max_le
    · unfold k
      linarith only [ll_ok i,ll_ok (i+2),ll_ok (i+4)]
    · have hw := w_eq h i
      unfold w at hw
      linarith only [hw,hshi,rr_ok (i+1),rr_ok (i+3),rr_ok (i+5),rr_ok (i+6)]
  have kl (i : Fin 7) : klo bx i ≤ k v i := by
    unfold klo
    split
    · next hi =>
      subst i
      exact max_le (kl0 0) (by linarith only [h.topLo,show A v ≤ bx.2 0 from (hb 0).2])
    · exact kl0 i
  refine ⟨hslo,hshi,fun i => ⟨kl i,kw i,max_le (kwlo i) ?_,?_⟩⟩
  · linarith only [w_eq h i,hshi,kw0 i]
  · have hh : s v (i+5)+s v (i+6) ≤
        min (1-Slo bx-klo bx i-ll bx (i+1)-ll bx (i+3)) (rr bx (i+5)+rr bx (i+6)) := by
      apply le_min _ (add_le_add (rr_ok _) (rr_ok _))
      have hw := w_eq h i
      unfold w at hw
      linarith only [hw,hslo,kl i,ll_ok (i+1),ll_ok (i+3)]
    unfold pSum
    split
    · next hi =>
      subst i
      have h5 := h.top 5
      have h2 := h.top 2
      have h0 := kw 0
      simp only [k,Fin.reduceAdd] at h5 h2 h0
      refine le_min hh ?_
      change s v 5+s v 6 ≤ khi bx 0-ll bx 2
      linarith only [h5,h2,h0,ll_ok 2]
    · exact hh

private lemma mc_ok {v : V} (h : Model v) {bx : Box} (hb : inBox v bx)
    (i : Fin 7) (ah bh : Bool) : valid v (mc bx i ah bh) := by
  obtain ⟨_,_,_,hs,he,_⟩ := ev_forms v
  have h0 := hb (cyc i)
  have h1 := hb (cyc (i+1))
  change ll bx i ≤ s v i ∧ s v i ≤ rr bx i at h0
  change ll bx (i+1) ≤ s v (i+1) ∧ s v (i+1) ≤ rr bx (i+1) at h1
  cases ah <;> cases bh <;> simp only [mc, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, BEq.beq, decide_true, decide_false, valid, ev_sub, ev_add, ev_mul, ev_zero,hs,he,h.edge]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h0.1) (sub_nonneg.mpr h1.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h0.1) (sub_nonneg.mpr h1.2)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr h1.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr h1.2)]

private lemma tangent_ok {v : V} (h : Model v) (c : Fin 9 → ℚ) :
    valid v (tangent c) := by
  obtain ⟨_,_,_,hs,_,_,he,_⟩ := ev_forms v
  simp only [tangent,valid,ev_sub,ev_add,ev_mul,hs,he]
  have hh := quad_nonneg (s v 1-c (cyc 1)) (s v 3-c (cyc 3))
    (s v 5-c (cyc 5)) (s v 6-c (cyc 6))
  have hg := h.geom
  unfold g at hg
  nlinarith only [hh,hg]


private lemma localRows_ok {v : V} (h : Model v) {bx : Box} (hb : inBox v bx)
    (bmin : 1/4 ≤ bx.1 1) (bmax : bx.2 1 ≤ 7/25) (amax : bx.2 0 ≤ 13/50)
    (i : Fin 7) (r : Row) (hr : r ∈ localRows bx i) : valid v r := by
  obtain ⟨_,_,hbt⟩ := box_terms h hb
  obtain ⟨hklo,hkhi,hwlo,hpsum⟩ := hbt i
  have hk : 0 < k v i := by unfold k; linarith only [h.pos i,h.pos (i+2),h.pos (i+4)]
  have hkh : 0 < khi bx i := hk.trans_le hkhi
  have hkh' : khi bx i ≤ 13/50 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans amax))
  have hB : 0 < B v := by linarith only [bmin,show bx.1 1 ≤ B v from (hb 1).1]
  have hlA : bx.1 0 < 1/2 := by linarith only [show bx.1 0 ≤ A v from (hb 0).1,h.amax]
  have hlB : bx.1 1 < 1/2 := by linarith only [show bx.1 1 ≤ B v from (hb 1).1,h.bmax]
  have hX := x_lower h (bx.1 0) (bx.1 1) (hb 0).1 (hb 1).1 hlB
  change XL bx ≤ X v at hX
  have hu := low_bound (1/2-A v) (1/2-bx.1 0) (1/2-B v) (1/2-bx.1 1)
    (klo bx i) (k v i) (by linarith only [h.amax]) (sub_pos.mpr hlA)
    (sub_le_sub_left (hb 0).1 _) hklo hk.le (by linarith only [h.bmax]) (sub_le_sub_left (hb 1).1 _)
  have hz := low_bound (1/2-B v) (1/2-bx.1 1) (1/2-A v) (1/2-bx.1 0)
    (klo bx i) (k v i) (by linarith only [h.bmax]) (sub_pos.mpr hlB)
    (sub_le_sub_left (hb 1).1 _) hklo hk.le (by linarith only [h.amax]) (sub_le_sub_left (hb 0).1 _)
  let a := max 0 (1-(1/2-B v)/k v i)
  let b := max 0 (1-(1/2-A v)/k v i)
  let q := max 0 (1-(1/2-k v i)/B v)
  let a' := max 0 (1-(1/2-bx.2 1)/khi bx i)
  let b' := max 0 (1-(1/2-bx.2 0)/khi bx i)
  let q' := min (max 0 (1-(1/2-khi bx i)/bx.2 1)) (max 0 (1/2-bx.1 0-wlo bx i)/bx.1 1)
  let u := low (1/2-A v) (1/2-B v) (k v i)
  let z := low (1/2-B v) (1/2-A v) (k v i)
  let u' := low (1/2-bx.1 0) (1/2-bx.1 1) (klo bx i)
  let z' := low (1/2-bx.1 1) (1/2-bx.1 0) (klo bx i)
  let p := v (edg (i+5))
  let o := e v-p
  have ho : 0 ≤ o := sub_nonneg.mpr (Finset.single_le_sum
    (f := fun i => v (edg i)) (fun j _ => by rw [h.edge]; exact mul_nonneg (h.pos _).le (h.pos _).le)
    (mem_univ (i+5)))
  have hpa : p = s v (i+5)*s v (i+6) := by
    simp only [p,h.edge,add_assoc,show (5:Fin 7)+1=6 by decide]
  have hpu : p ≤ (pSum bx i)^2/4 := by
    have hp0 := add_nonneg (h.pos (i+5)).le (h.pos (i+6)).le
    rw [hpa]
    nlinarith only [sq_nonneg (s v (i+5)-s v (i+6)),
      mul_nonneg (sub_nonneg.mpr hpsum) (show 0 ≤ pSum bx i+(s v (i+5)+s v (i+6)) by linarith)]
  have hpU : p ≤ rr bx (i+5)*rr bx (i+6) := by
    rw [hpa]
    exact mul_le_mul (hb (cyc (i+5))).2 (hb (cyc (i+6))).2
      (h.pos _).le ((h.pos _).le.trans (hb (cyc (i+5))).2)
  have haa : a ≤ a' := max_ratio _ _ _ _ (by linarith) (sub_le_sub_left (hb 1).2 _) hk hkhi
  have hbb : b ≤ b' := max_ratio _ _ _ _ (by linarith) (sub_le_sub_left (hb 0).2 _) hk hkhi
  have ha' : a' ≤ 1 := max_le (by norm_num)
    (sub_le_self _ (div_nonneg (by linarith) hkh.le))
  have hb' : b' ≤ 1 := max_le (by norm_num)
    (sub_le_self _ (div_nonneg (by linarith) hkh.le))
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q' ≤ 1 := (min_le_left _ _).trans (max_le (by norm_num)
    (sub_le_self _ (div_nonneg (by linarith only [hkh']) (hB.le.trans (hb 1).2))))
  have hqq : q ≤ q' := by
    apply le_min
    · exact max_ratio _ _ _ _ (by linarith only [hkh']) (sub_le_sub_left hkhi _) hB (hb 1).2
    · have hbL : 0 < bx.1 1 := by linarith
      have hqEq : q = max 0 (1/2-A v-w v i)/B v := by
        change max 0 (1-(1/2-k v i)/B v) = _
        have hh : 1-(1/2-k v i)/B v=(1/2-A v-w v i)/B v := by
          rw [w_eq h i]
          field_simp
          <;> ring
        rw [hh]
        simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hB.le), zero_mul]
      rw [hqEq]
      apply le_trans (div_le_div_of_nonneg_left (le_max_left _ _) hbL (hb 1).1)
      exact div_le_div_of_nonneg_right (max_le_max_left _ (by linarith only [show bx.1 0 ≤ A v from (hb 0).1,hwlo])) hbL.le
  have hu0 : 0 ≤ u := by unfold u low; split_ifs
                         · exact div_nonneg (mul_nonneg (by norm_num [t]) hk.le) (by linarith only [h.amax])
                         · exact le_max_left _ _
  have hz0 : 0 ≤ z := by unfold z low; split_ifs
                         · exact div_nonneg (mul_nonneg (by norm_num [t]) hk.le) (by linarith only [h.bmax])
                         · exact le_max_left _ _
  have hao : (1-a'-b')*o ≤ (1-a-b)*o :=
    mul_le_mul_of_nonneg_right (by linarith only [haa,hbb]) ho
  have hua : (1-a')*u' ≤ (1-a)*u :=
    (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha')).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left haa 1) hu0)
  have hzb : (1-b')*z' ≤ (1-b)*z :=
    (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hb')).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hbb 1) hz0)
  obtain ⟨_,_,_,_,he,hkE,hE,_⟩ := ev_forms v
  have hoE : ev v (oForm i)=o := by simp only [oForm,ev_sub,hE,he,o,p]
  have hh := h.rows i
  change o+u ≤ (1/2-B v)*k v i ∧
    2*t+X v+(1-a-b)*o-p+(1-a)*u+(1-b)*z < 1/9 ∧
    o+u+z+min (2*t+X v-p) (frac q (X v) p) < 1/9 ∧
    (1/2-A v ≤ k v i → 4*t+X v+min 1 (w v i/k v i)*o-p < 1/9) at hh
  change u' ≤ u at hu
  change z' ≤ z at hz
  simp only [localRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr
  · subst r; exact mc_ok h hb i false false
  · subst r; exact mc_ok h hb i true true
  · subst r; exact mc_ok h hb i false true
  · subst r; exact mc_ok h hb i true false
  · subst r; simpa only [valid,he] using hpu
  · subst r
    simp only [valid,ev_sub,ev_mul,hoE,hkE]
    change o-(1/2-bx.1 1)*k v i ≤ -u'
    have hh' : (1/2-B v)*k v i ≤ (1/2-bx.1 1)*k v i :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (hb 1).1 (1/2)) hk.le
    linarith only [hh.1,hh',hu]
  · subst r
    simp only [valid,ev_sub,ev_mul,hoE,he]
    change (1-a'-b')*o-p ≤ 1/9-2*t-XL bx-(1-a')*u'-(1-b')*z'
    linarith only [hh.2.1,hX,hao,hua,hzb]
  · subst r
    split
    · rename_i htest
      have hpT := (le_min hpu hpU).trans htest
      have hlf := frac_lower q q' (XL bx) p (X v) hq0 hqq hq1 hX hpT
      have hsplit : frac q' (XL bx) p = frac q' (XL bx) 0-((1-q')/(1+q'))*p := by
        unfold frac
        ring
      simp only [valid,ev_sub,ev_mul,hoE,he]
      change o-((1-q')/(1+q'))*p ≤ 1/9-u'-z'-frac q' (XL bx) 0
      linarith only [hu,hz,hlf,hsplit,hh.2.2.1]
    · simp [emptyRow,valid]
  · subst r
    split
    · rename_i htest
      have hak : 1/2-A v ≤ k v i := by
        rcases htest with hi|hi
        · subst i
          linarith only [h.topLo]
        · exact (sub_le_sub_left (hb 0).1 _).trans (hi.trans hklo)
      have hw0 : 0 ≤ w v i := by
        unfold w
        linarith only [h.pos (i+1),h.pos (i+3),h.pos (i+5),h.pos (i+6)]
      have hw := div_le_div_of_nonneg_right hwlo hkh.le
      have hw' := div_le_div_of_nonneg_left hw0 hk hkhi
      have hmon := mul_le_mul_of_nonneg_right
        (min_le_min_left 1 (hw.trans hw')) ho
      simp only [valid,ev_sub,ev_mul,hoE,he]
      linarith only [hh.2.2.2 hak,hmon,hX]
    · simp [emptyRow,valid]

private lemma valid_list {v : V} {rows : List Row}
    (h : ∀ r ∈ rows, valid v r) (i : ℕ) : valid v (rows[i]?.getD emptyRow) := by
  cases he : rows[i]? with
  | none => simp [emptyRow,valid]
  | some r => exact h r (List.mem_of_getElem? he)

private lemma getRow_ok {v : V} (h : Model v) {bx : Box} (hb : inBox v bx)
    (bmin : 1/4 ≤ bx.1 1) (bmax : bx.2 1 ≤ 7/25) (amax : bx.2 0 ≤ 13/50)
    (i : ℕ) : valid v (getRow bx i) := by
  unfold getRow
  split_ifs
  · exact valid_list (frows_ok v h) i
  · simpa only [valid,(ev_forms v).2.2.2.2.2.2.1] using h.eRange.2.le
  · simp [emptyRow,valid]
  · exact valid_list (localRows_ok h hb bmin bmax amax _) _
  · exact tangent_ok h bx.1
  · exact tangent_ok h _
  · exact tangent_ok h bx.2

private def extLo (bx : Box) : V :=
  @Fin.addCases 9 7 (fun _ => ℚ) bx.1 (fun i => max 0 (ll bx i)*max 0 (ll bx (i+1)))
private def extHi (bx : Box) : V :=
  @Fin.addCases 9 7 (fun _ => ℚ) bx.2 (fun i => rr bx i*rr bx (i+1))

private lemma ext_ok {v : V} (h : Model v) {bx : Box} (hb : inBox v bx) (i : Fin 16) :
    extLo bx i ≤ v i ∧ v i ≤ extHi bx i := by
  refine Fin.addCases (m := 9) (n := 7) (fun j => ?_) (fun j => ?_) i
  · simpa only [extLo,extHi,Fin.addCases_left,mass] using hb j
  · change extLo bx (edg j) ≤ v (edg j) ∧ v (edg j) ≤ extHi bx (edg j)
    simp only [extLo,extHi,edg,Fin.addCases_right,show v (j.natAdd 9) = _ from h.edge j]
    have he (j : Fin 7) : max 0 (ll bx j) ≤ s v j := max_le (h.pos j).le (hb (cyc j)).1
    exact ⟨mul_le_mul (he j) (he (j+1)) (le_max_left _ _) (h.pos j).le,
      mul_le_mul (hb (cyc j)).2 (hb (cyc (j+1))).2 (h.pos (j+1)).le
        ((h.pos j).le.trans (hb (cyc j)).2)⟩

private abbrev ZV := Fin 16 → ℤ
private abbrev ZRow := ZV × ℤ

private def rowScale : ℤ := 100000000000000000000
private def boxScale : ℤ := 100000000000000
private def roundRow (r : Row) : ZRow :=
  (fun i => ⌊(rowScale : ℚ)*r.1 i⌋,⌈(rowScale : ℚ)*r.2⌉)

private def evalZ (v : V) (c : ZV) : ℚ := ∑ i,(c i : ℚ)*v i

private lemma nonneg_model {v : V} (h : Model v) (i : Fin 16) : 0 ≤ v i := by
  refine Fin.addCases (m := 9) (n := 7) (motive := fun i => 0 ≤ v i)
    (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (m := 2) (n := 7) (motive := fun i => 0 ≤ v (mass i))
      (fun j => ?_) (fun j => (h.pos j).le) j
    fin_cases j
    · change 0 ≤ A v
      linarith only [h.sumlo,h.bmax]
    · change 0 ≤ B v
      linarith only [h.sumlo,h.ab]
  · change 0 ≤ v (edg j)
    rw [h.edge]
    exact mul_nonneg (h.pos j).le (h.pos (j+1)).le

private lemma round_ok {v : V} (h : Model v) (r : Row) (hr : valid v r) :
    evalZ v (roundRow r).1 ≤ ((roundRow r).2 : ℚ) := by
  have hh : evalZ v (roundRow r).1 ≤ (rowScale : ℚ)*ev v r.1 := by
    unfold evalZ ev
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Int.floor_le _) (nonneg_model h i)
  exact hh.trans ((mul_le_mul_of_nonneg_left hr (by norm_num [rowScale])).trans (Int.le_ceil _))

private def aggregate (rs : ℕ → ZRow) : List (ℕ × ℕ) → ZRow
  | [] => (fun _ => 0,0)
  | (i,n)::tail =>
    let r := rs i
    let a := aggregate rs tail
    (fun j => (n : ℤ)*r.1 j+a.1 j,(n : ℤ)*r.2+a.2)

private lemma aggregate_ok {v : V} (rs : ℕ → ZRow)
    (hr : ∀ i, evalZ v (rs i).1 ≤ ((rs i).2 : ℚ)) (d : List (ℕ × ℕ)) :
    evalZ v (aggregate rs d).1 ≤ ((aggregate rs d).2 : ℚ) := by
  induction d with
  | nil => simp [aggregate,evalZ]
  | cons x xs ih =>
    obtain ⟨i,n⟩ := x
    have hv := hr i
    simp only [aggregate,Int.cast_add,Int.cast_mul,Int.cast_natCast,evalZ,add_mul,
      Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at *
    exact add_le_add (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)) ih

private def upper (bx : Box) (f : ZV) (r : ZRow) : ℤ :=
  r.2*boxScale+(List.ofFn fun i : Fin 16 =>
    let d := f i-r.1 i
    d*(if 0 ≤ d then ⌈(boxScale : ℚ)*extHi bx i⌉ else ⌊(boxScale : ℚ)*extLo bx i⌋)).sum

private lemma upper_ok {v : V} (h : Model v) {bx : Box} (hb : inBox v bx)
    (f : ZV) (r : ZRow) (hr : evalZ v r.1 ≤ (r.2 : ℚ)) :
    (boxScale : ℚ)*evalZ v f ≤ (upper bx f r : ℚ) := by
  unfold upper evalZ at *
  rw [List.sum_ofFn]
  push_cast
  have hh : ∑ i, ((f i : ℚ)-(r.1 i : ℚ))*((boxScale : ℚ)*v i) ≤
      ∑ i, ((f i : ℚ)-(r.1 i : ℚ)) *
      ((if 0 ≤ f i-r.1 i then ⌈(boxScale : ℚ)*extHi bx i⌉ else ⌊(boxScale : ℚ)*extLo bx i⌋ : ℤ) : ℚ) := by
    apply Finset.sum_le_sum
    intro i _
    have hp : 0 ≤ (boxScale : ℚ) := by norm_num [boxScale]
    split
    · rename_i hi
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (ext_ok h hb i).2 hp).trans (Int.le_ceil _))
        (by exact_mod_cast hi)
    · rename_i hi
      exact mul_le_mul_of_nonpos_left
        ((Int.floor_le _).trans (mul_le_mul_of_nonneg_left (ext_ok h hb i).1 hp))
        (by exact_mod_cast le_of_not_ge hi)
  simp only [sub_mul,mul_left_comm _ (boxScale : ℚ),← mul_assoc,
    Finset.sum_sub_distrib,← Finset.mul_sum] at hh
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ (boxScale : ℚ) by norm_num [boxScale])
  simp only [Int.cast_ite,sub_mul,Finset.sum_sub_distrib] at hh ⊢
  linarith only [hr',hh]

private def targetVec (n : ℤ) (coord : Fin 9) : ZV := fun i =>
  if i=mass coord then n else 0

private lemma eval_target (v : V) (n : ℤ) (coord : Fin 9) :
    evalZ v (targetVec n coord) = (n : ℚ)*v (mass coord) := by
  classical
  simp [evalZ,targetVec]

private abbrev sized (bx : Box) : Prop :=
  1/4 ≤ bx.1 1 ∧ bx.2 1 ≤ 7/25 ∧ bx.2 0 ≤ 13/50
private def loMove (bx : Box) (j : Fin 9) (q : ℚ) : Box :=
  (fun i => if i=j then max (bx.1 i) q else bx.1 i,bx.2)
private def hiMove (bx : Box) (j : Fin 9) (q : ℚ) : Box :=
  (bx.1,fun i => if i=j then min (bx.2 i) q else bx.2 i)
private lemma loMove_sized (bx : Box) (j : Fin 9) (q : ℚ) (hh : sized bx) : sized (loMove bx j q) := by
  refine ⟨?_,hh.2⟩
  change 1/4 ≤ (if (1 : Fin 9)=j then max (bx.1 1) q else bx.1 1)
  split
  · exact hh.1.trans (le_max_left _ _)
  · exact hh.1
private lemma hiMove_sized (bx : Box) (j : Fin 9) (q : ℚ) (hh : sized bx) : sized (hiMove bx j q) := by
  refine ⟨hh.1,?_,?_⟩
  · change (if (1 : Fin 9)=j then min (bx.2 1) q else bx.2 1) ≤ 7/25
    split
    · exact (min_le_left _ _).trans hh.2.1
    · exact hh.2.1
  · change (if (0 : Fin 9)=j then min (bx.2 0) q else bx.2 0) ≤ 13/50
    split
    · exact (min_le_left _ _).trans hh.2.2
    · exact hh.2.2
private lemma loMove_ok {v : V} {bx : Box} (hb : inBox v bx) (j : Fin 9) (q : ℚ)
    (hq : q ≤ v (mass j)) : inBox v (loMove bx j q) := by
  intro i
  by_cases hi : i=j
  · subst i
    exact ⟨by simpa [loMove] using max_le (hb j).1 hq,(hb j).2⟩
  · simpa [loMove,hi] using hb i
private lemma hiMove_ok {v : V} {bx : Box} (hb : inBox v bx) (j : Fin 9) (q : ℚ)
    (hq : v (mass j) ≤ q) : inBox v (hiMove bx j q) := by
  intro i
  by_cases hi : i=j
  · subst i
    exact ⟨(hb j).1,by simpa [hiMove] using le_min (hb j).2 hq⟩
  · simpa [hiMove,hi] using hb i

private abbrev Dual := List (ℕ × ℕ)
private structure Move where
  coord : ℕ
  bound : ℕ
  scale : ℕ
  dual : Dual

private def value (n : ℕ) : ℚ := (n : ℚ)/10000000
private def weight (n : ℕ) : ℤ := if n=0 then 1000 else if n=1 then 100000 else 10000000
private def moveBox (d : Move) (bx : Box) : Box :=
  let j : Fin 9 := Fin.ofNat _ (d.coord/2)
  if d.coord%2=1 then hiMove bx j (value d.bound) else loMove bx j (value d.bound)
private def checkMove (bx : Box) (rs : ℕ → ZRow) (d : Move) : Bool :=
  let j : Fin 9 := Fin.ofNat _ (d.coord/2)
  let a := aggregate rs d.dual
  let factor := weight d.scale*rowScale
  let rhs := factor*(boxScale/10000000)*(d.bound : ℤ)
  if d.coord%2=1 then decide (upper bx (targetVec factor j) a ≤ rhs)
  else decide (upper bx (targetVec (-factor) j) a ≤ -rhs)

private lemma move_sized (d : Move) (bx : Box) (hh : sized bx) : sized (moveBox d bx) := by
  unfold moveBox
  split
  · exact hiMove_sized _ _ _ hh
  · exact loMove_sized _ _ _ hh

private lemma move_ok {v : V} {bx current : Box} (h : Model v)
    (hb : inBox v bx) (hc : inBox v current) (rs : ℕ → ZRow) (hr : ∀ i, evalZ v (rs i).1 ≤ ((rs i).2 : ℚ))
    (d : Move) (hd : checkMove bx rs d = true) :
    inBox v (moveBox d current) := by
  let j : Fin 9 := Fin.ofNat _ (d.coord/2)
  let factor := weight d.scale*rowScale
  have hp : 0 < (boxScale : ℚ)*(factor : ℚ) := by
    unfold factor weight
    split_ifs <;> norm_num [rowScale,boxScale]
  have hrhs : ((factor*(boxScale/10000000)*(d.bound : ℤ) : ℤ) : ℚ) =
      (boxScale : ℚ)*(factor : ℚ)*value d.bound := by
    norm_num [value,boxScale]
    ring
  unfold moveBox checkMove at *
  split at hd
  · rename_i hh
    simp only [hh,if_true]
    apply hiMove_ok hc
    have hs := upper_ok h hb (targetVec factor j) _ (aggregate_ok rs hr d.dual)
    rw [eval_target,←mul_assoc] at hs
    have ha := hs.trans (show ((upper bx (targetVec factor j) (aggregate rs d.dual) : ℤ) : ℚ) ≤
      ((factor*(boxScale/10000000)*(d.bound : ℤ) : ℤ) : ℚ) by exact_mod_cast of_decide_eq_true hd)
    apply le_of_mul_le_mul_left _ hp
    rwa [hrhs] at ha
  · rename_i hh
    simp only [hh,if_false]
    apply loMove_ok hc
    have hs := upper_ok h hb (targetVec (-factor) j) _ (aggregate_ok rs hr d.dual)
    rw [eval_target,Int.cast_neg,←mul_assoc] at hs
    have ha := hs.trans (show ((upper bx (targetVec (-factor) j) (aggregate rs d.dual) : ℤ) : ℚ) ≤
      (-(factor*(boxScale/10000000)*(d.bound : ℤ) : ℤ) : ℚ) by exact_mod_cast of_decide_eq_true hd)
    apply le_of_mul_le_mul_left _ hp
    rw [hrhs] at ha
    change (boxScale : ℚ)*(factor : ℚ)*value d.bound ≤ (boxScale : ℚ)*(factor : ℚ)*v (mass j)
    linarith only [ha]

private lemma fold_moves {v : V} {bx current : Box} (h : Model v)
    (hb : inBox v bx) (hc : inBox v current) (rs : ℕ → ZRow) (hr : ∀ i, evalZ v (rs i).1 ≤ ((rs i).2 : ℚ))
    (ds : List Move) (hd : ds.all (checkMove bx rs) = true) :
    inBox v (ds.foldl (fun b m => moveBox m b) current) := by
  induction ds generalizing current with
  | nil => exact hc
  | cons d ds ih =>
    have ⟨hd₁,hd₂⟩ := Bool.and_eq_true_iff.mp hd
    exact ih (move_ok h hb hc rs hr d hd₁) hd₂

private lemma fold_sized (ds : List Move) (bx : Box) (hb : sized bx) :
    sized (ds.foldl (fun b m => moveBox m b) bx) := by
  induction ds generalizing bx with
  | nil => exact hb
  | cons d ds ih => exact ih _ (move_sized d bx hb)

private inductive Tree
  | reject (d : Dual)
  | contract (ds : List Move) (next : Tree)
  | split (ds : List Move) (coord bound : ℕ) (left right : Tree)
  | exit (id : ℕ)

private def fit (a b : Box) : Bool :=
  (List.ofFn fun i : Fin 9 => decide (b.1 i ≤ a.1 i ∧ a.2 i ≤ b.2 i)).all id

private lemma fit_ok {a b : Box} (h : fit a b = true) (i : Fin 9) :
    b.1 i ≤ a.1 i ∧ a.2 i ≤ b.2 i :=
  of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

private def withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn n (f 0) (fun k => f (k+1))
private lemma withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : withNat n f=f n := by
  cases n <;> rfl

private def withInt {α : Type} (n : ℤ) (f : ℤ → α) : α :=
  match n with
  | .ofNat k => withNat k (fun b => f (.ofNat b))
  | .negSucc k => withNat k (fun b => f (.negSucc b))
private lemma withInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : withInt n f=f n := by
  cases n <;> simp only [withInt, withNat_eq]

private def withList {α : Type} : List ℤ → (List ℤ → α) → α
  | [], f => f []
  | a::as, f => withInt a (fun b => withList as (fun bs => f (b::bs)))
private lemma withList_eq {α : Type} (l : List ℤ) (f : List ℤ → α) : withList l f=f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih => simp only [withList,withInt_eq,ih]

private def withZRow {α : Type} (r : ZRow) (f : ZRow → α) : α :=
  withList (List.ofFn r.1) (fun cs => withInt r.2 (fun b => f (fun i => cs[i.val]?.getD 0,b)))
private lemma withZRow_eq {α : Type} (r : ZRow) (f : ZRow → α) : withZRow r f=f r := by
  unfold withZRow
  rw [withList_eq,withInt_eq]
  obtain ⟨c,b⟩ := r
  congr 2
  funext i
  rw [List.getElem?_ofFn,dif_pos i.isLt]
  rfl

private def cache {α : Type} (rs : ℕ → ZRow) : List ℕ → ((ℕ → ZRow) → α) → α
  | [], f => f (fun _ => (fun _ => 0,0))
  | i::is, f => withZRow (rs i) (fun r => cache rs is (fun rest =>
      f (fun j => if j=i then r else rest j)))

private lemma cache_eq {α : Type} (rs : ℕ → ZRow) (ids : List ℕ) (f : (ℕ → ZRow) → α) :
    cache rs ids f = f (fun j => if j ∈ ids then rs j else (fun _ => 0,0)) := by
  induction ids generalizing f with
  | nil => simp [cache]
  | cons i is ih =>
    simp only [cache,withZRow_eq,ih,List.mem_cons]
    congr 1
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [h]

private def indices (d : Dual) : List ℕ := d.map Prod.fst
private def allIndices (ds : List Move) : List ℕ := (ds.flatMap fun d => indices d.dual).eraseDups

private lemma aggregate_eq (rs : ℕ → ZRow) (bs : List ℕ) (d : Dual)
    (h : ∀ i ∈ indices d, i ∈ bs) :
    aggregate (fun j => if j ∈ bs then rs j else (fun _ => 0,0)) d = aggregate rs d := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,n⟩ := x
    have hi : i ∈ bs := h _ (by simp [indices])
    have hh : ∀ i ∈ indices xs, i ∈ bs := fun j hj => h j (by simp [indices] at *; exact Or.inr hj)
    simp only [aggregate,hi,if_true,ih hh]


private def checkSlow (exits : List Box) (bx : Box) : Tree → Bool
  | .reject d => decide (upper bx (fun _ => 0) (aggregate (fun i => roundRow (getRow bx i)) d) < 0)
  | .contract ds next =>
    ds.all (checkMove bx (fun i => roundRow (getRow bx i))) &&
      checkSlow exits (ds.foldl (fun b m => moveBox m b) bx) next
  | .split ds j n left right =>
    let b := ds.foldl (fun b m => moveBox m b) bx
    let i : Fin 9 := Fin.ofNat _ j
    ds.all (checkMove bx (fun i => roundRow (getRow bx i))) &&
      (checkSlow exits (hiMove b i (value n)) left && checkSlow exits (loMove b i (value n)) right)
  | .exit n => match exits[n]? with
    | none => false
    | some out => fit bx out

private def withRat {α : Type} (q : ℚ) (f : ℚ → α) : α :=
  withInt q.num (fun n => withNat q.den (fun d => f (mkRat n d)))
private lemma withRat_eq {α : Type} (q : ℚ) (f : ℚ → α) : withRat q f=f q := by
  simp only [withRat,withInt_eq,withNat_eq,Rat.mkRat_self]

private def withRats {α : Type} : List ℚ → (List ℚ → α) → α
  | [], f => f []
  | a::as, f => withRat a (fun b => withRats as (fun bs => f (b::bs)))
private lemma withRats_eq {α : Type} (l : List ℚ) (f : List ℚ → α) : withRats l f=f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih => simp only [withRats,withRat_eq,ih]

private def withBox {α : Type} (bx : Box) (f : Box → α) : α :=
  withRats (List.ofFn bx.1) (fun l => withRats (List.ofFn bx.2) (fun u =>
    f (fun i => l[i.val]?.getD 0,fun i => u[i.val]?.getD 0)))
private lemma withBox_eq {α : Type} (bx : Box) (f : Box → α) : withBox bx f=f bx := by
  obtain ⟨l,u⟩ := bx
  simp only [withBox,withRats_eq]
  congr 2 <;> funext i <;> rw [List.getElem?_ofFn,dif_pos i.isLt] <;> rfl

private def check (exits : List Box) (bx : Box) : Tree → Bool
  | .reject d => withBox bx fun bx => cache (fun i => roundRow (getRow bx i)) (indices d) (fun rs =>
      decide (upper bx (fun _ => 0) (aggregate rs d) < 0))
  | .contract ds next => withBox bx fun bx =>
    cache (fun i => roundRow (getRow bx i)) (allIndices ds)
      (fun rs => ds.all (checkMove bx rs)) &&
      check exits (ds.foldl (fun b m => moveBox m b) bx) next
  | .split ds j n left right => withBox bx fun bx =>
    let b := ds.foldl (fun b m => moveBox m b) bx
    let i : Fin 9 := Fin.ofNat _ j
    cache (fun i => roundRow (getRow bx i)) (allIndices ds)
      (fun rs => ds.all (checkMove bx rs)) &&
      (check exits (hiMove b i (value n)) left && check exits (loMove b i (value n)) right)
  | .exit n => match exits[n]? with
    | none => false
    | some out => fit bx out

private lemma cachedMoves_eq (bx : Box) (ds : List Move) :
    cache (fun i => roundRow (getRow bx i)) (allIndices ds)
      (fun rs => ds.all (checkMove bx rs)) =
    ds.all (checkMove bx (fun i => roundRow (getRow bx i))) := by
  rw [cache_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall_congr'
  intro d
  apply imp_congr_right
  intro hd
  unfold checkMove
  rw [aggregate_eq]
  intro i hi
  simp only [allIndices,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨d,hd,hi⟩

private lemma check_eq (exits : List Box) (bx : Box) (tr : Tree) :
    check exits bx tr=checkSlow exits bx tr := by
  induction tr generalizing bx with
  | reject d =>
    simp only [check,checkSlow,withBox_eq,cache_eq]
    rw [aggregate_eq _ _ _ (fun _ hi => hi)]
  | contract ds tr ih =>
    simp only [check,checkSlow,withBox_eq,cachedMoves_eq,ih]
  | split ds i n l r ihl ihr =>
    simp only [check,checkSlow,withBox_eq,cachedMoves_eq,ihl,ihr]
  | exit n => rfl

set_option maxHeartbeats 3000000 in
private lemma check_ok {v : V} (h : Model v) (exits : List Box)
    (out : ∀ bx ∈ exits, inBox v bx → False) (bx : Box) (tree : Tree)
    (hb : inBox v bx) (hbs : sized bx) (hc : check exits bx tree = true) : False := by
  rw [check_eq] at hc
  induction tree generalizing bx with
  | reject d =>
    have hv (i : ℕ) := round_ok h (getRow bx i) (getRow_ok h hb hbs.1 hbs.2.1 hbs.2.2 i)
    have hh := upper_ok h hb (fun _ => 0) _ (aggregate_ok (fun i => roundRow (getRow bx i)) hv d)
    simp only [evalZ, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero] at hh
    have hc' : upper bx (fun _ => 0) (aggregate (fun i => roundRow (getRow bx i)) d) < 0 := of_decide_eq_true hc
    exact (not_lt_of_ge hh) (by exact_mod_cast hc')

  | contract ds next ih =>
    obtain ⟨hd,hn⟩ := Bool.and_eq_true_iff.mp hc
    have hv (i : ℕ) := round_ok h (getRow bx i) (getRow_ok h hb hbs.1 hbs.2.1 hbs.2.2 i)
    exact ih _ (fold_moves h hb hb _ hv ds hd) (fold_sized ds bx hbs) hn
  | split ds j n left right ihl ihr =>
    obtain ⟨hd,hchildren⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hchildren
    let i : Fin 9 := Fin.ofNat _ j
    let b := ds.foldl (fun b m => moveBox m b) bx
    have hv (i : ℕ) := round_ok h (getRow bx i) (getRow_ok h hb hbs.1 hbs.2.1 hbs.2.2 i)
    have hb' := fold_moves h hb hb _ hv ds hd
    have hs := fold_sized ds bx hbs
    rcases le_total (v (mass i)) (value n) with hcut|hcut
    · exact ihl _ (hiMove_ok hb' i _ hcut) (hiMove_sized b i _ hs) hl
    · exact ihr _ (loMove_ok hb' i _ hcut) (loMove_sized b i _ hs) hr
  | exit n =>
    cases he : exits[n]? with
    | none => simp [checkSlow,he] at hc
    | some b =>
      simp only [checkSlow,he] at hc
      have hh := fit_ok hc
      exact out b (List.mem_of_getElem? he) (fun i => ⟨(hh i).1.trans (hb i).1,(hb i).2.trans (hh i).2⟩)

private def readBits (count n : ℕ) : ℕ × ℕ :=
  withNat (n % 2^count) (fun v => withNat (n >>> count) (fun rest => (v,rest)))

private def parseMany {α : Type} (f : ℕ → α × ℕ) : ℕ → ℕ → List α × ℕ
  | 0, code => ([],code)
  | n+1, code =>
    let (a,tail) := f code
    let (as,last) := parseMany f n tail
    (a::as,last)

private def parseDual (code : ℕ) : Dual × ℕ :=
  let (c,code) := readBits 4 code
  let (count,code) := if c=15 then let (d,code) := readBits 2 code; (15+d,code) else (c,code)
  parseMany (fun code =>
    let (ix,code) := readBits 6 code
    let i := #[0,1,2,3,4,6,7,8,9,11,12,15,17,18,19,20,21,25,26,27,28,29,31,35,36,37,38,41,42,43,44,45,46,47,50,51,53,54,55,59,60,62,63,64,65,68,69,70,71,72,76,80,81,82][ix]?.getD 0
    let (tag,code) := readBits 2 code
    let (w,code) := readBits (if tag=0 then 8 else if tag=1 then 12 else if tag=2 then 15 else 22) code
    ((i,w),code)) count code

private def parseMoves (code : ℕ) : List Move × ℕ :=
  let (count,code) := readBits 5 code
  parseMany (fun code =>
    let (j,code) := readBits 5 code
    let (b,code) := readBits 22 code
    let (s,code) := readBits 1 code
    let (d,code) := parseDual code
    (⟨j,b,s,d⟩,code)) count code

private def parseTree : ℕ → ℕ → Tree × ℕ
  | 0, code => (.exit 1000,code)
  | n+1, code =>
    let (tag,code) := readBits 2 code
    if tag=0 then
      let (d,code) := parseDual code
      (.reject d,code)
    else if tag=1 then
      let (ds,code) := parseMoves code
      let (tr,code) := parseTree n code
      (.contract ds tr,code)
    else if tag=2 then
      let (ds,code) := parseMoves code
      let (j,code) := readBits 4 code
      let (b,code) := readBits 22 code
      let (left,code) := parseTree n code
      let (right,code) := parseTree n code
      (.split ds j b left right, code)
    else
      let (i,code) := readBits 8 code
      (.exit i,code)

private def dataBox (lo hi : Fin 9 → ℕ) : Box :=
  (fun i => value (lo i),fun i => value (hi i))

private def packedBox (l u : ℕ) : Box :=
  dataBox (fun i => l / 10000000^i.val % 10000000) (fun i => u / 10000000^i.val % 10000000)

private def box0 : Box := packedBox 41813404097300545948000000000487290000000092435525534342500000 88301707219351231490038454005512890612897165364728000002600000
private def cert0 : Tree := (parseTree 62 0x214c61495587cbc7a1462044eb446143050280420200ac28cd62e12d8519a964997ed0178a334c10f89336e52350b22c21a501630b79284290b53966c00de7d8ccbb61bcfa5c795ff565e379f305c8a4d2b549213c8c2069b4b8c3e84a16b42d54216223b236299c2acec8d2ea1af904f9e3b233062664d3e54933848c6869d058c4274a18242d14a0b6e7b6363e6cd8f6c695ed8cf1e6a983e8f2ef6c64e819c8bdb18c91a4a7f0442742c007d26a572162e28ab15c852a0b39fade5e572130ae424dc5148c1126a36e8c7064a0f082ad42d187c3904b596267d6b12d6529edb9f6d15e4b592e96b24987cc8cbb269c368c45b4a7302c08a61a83e84a3e842200521867b6363154ab1ed8d2bdb19e3cd5307d1e5ded8c9d033917b6318a6494fe087e058172228e783ac5389559e0ea5c7a5f23293c783a60c3949ace292712913c1d1884e947ce9030085a29404987dfac4825561f7ea53efd3e7dfa5c99fc9e1fa928f1913efd1881094334885b485845bb95a89cac61f9b11395293039ff6f5e44e53089ca4d663c8a2728c5154a1dd44b1e5a044464d63066d68c9a94f83cfa0faf232698464d24b6c64519346afe25130a425121617544b2b1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part0 {v : V} (h : Model v) (hb : inBox v box0) : False := by
  refine check_ok h [] ?_ box0 cert0 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box1 : Box := packedBox 82022006888000688800038454004620460000000122168727788372581333 88301707219350824136050014505512890078420141989228000002600000
private def cert1 : Tree := (parseTree 62 0xfa1884).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part1 {v : V} (h : Model v) (hb : inBox v box1) : False := by
  refine check_ok h [] ?_ box1 cert1 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box2 : Box := packedBox 56669004819320529515000000005512890000000071125825757012500000 88301707219351024356045807311025790640804105965328000002600000
private def cert2 : Tree := (parseTree 62 0x7d0da2716b8c2c36716b2f16af716abf16a9126d91e2d4c2274aa108140451c142c4e976a02755626642ac9d55213aa9eaa258908572755246642449d54619ba529040b42292ba168a62ec717e1b149f6c2fc34a5f867b3a562be15cbf0c91f0b912fc3187d095501036c8a5ae85aa83b5046206c0fedd61881a531033c620662d054f50148fedc898818c4414a1108ce0528d42d18f1c303103607f6eb0c40d298819e310331682a7a80a47f6e44c40c6220a51fca425b22b3aa16902f504dffb89114b04b9758744a948654b9d12934b9722744a305f12a74206a516c360551cc40d81fdbac31034a620678c40cc5a0a9ea0291fdb9131031888294221096c8a51a85a31e3848b0f6c561ed2ac3d9e587b2eb0f649cc148ac3d8c6b74a1f54857a42a1d44c8533e963030e0b10ab1105d2a20b9e441730882e4962148a20b8c2014a74081d745c05a310b2755626642ac9d55213aa9eaa258908572755246642449d54619ba521d240b42292ba168a62ec62101b155d158840696ebd7caa94f210197420324aba245080c62b32528022b482160cf4526ad3e86d10871d890e3a521c73c438e61f054e48548af9c890e38c2904abe0515842b4f1b2802b03626fd6acac0d2bceafef22f1581982b03266fd644ac0c61c2a55b028dda160ada70717e1b12fc34b0e8bfedabc5f8660bf0c99f0b912fc3187d095940a3d8856aa2fb448406c5574562101a5baf5f2aa53c840661080c9aae891420318acc942308a55085834e9920d9cac5b395293469f46573cd9ca5db394946c7916ce518f6e95ce08494856317af50aafec5bc8d62abfa53a6b30f22aeaafe4dbc8c8aabf8c3164a1e245a0c321e7420362aba2b1080d2dd7af95529e42033084064d57448a1018c5664a500452a842c1a74c84b15762dd16aac55d2d8ab9eb15730a2ea4d7f8c9734491b15719aea94e1c856385e2cac45ec5a76563117a5622f3cc45e6188bc93fd191622f18716944548b4086dd9762aec6c55d2d8ab9eb15730a2ea4d7f8c9734491b15719aea9464c854305cb186ce6c75f5a8d9cd2cd1af91969e36732e6ce6491b1c89b398c3dc4a2674431942c1b4decd5a6bec4a10a1b1d02a21434a42867afa1612e55db414e74548acf4890a18c28e4abc0515a42d4cba4202763626666ac9d8d213b19e96758a4a5735f5320a5246666449d8c6164a509ba28daa16894f6d71970b113f6a32e14a65c27891bcc39d2bd3629f822921129132e1187d09423e8a42485aa2f120455aec0dec56156ba52ad73c4b7660a3d5f1354e47948dec48956b8c3784a43041aa42d16b6c1039f71297d607eb2b0c2ed297019730bb267eb244c2ec68aea533040df22d87ca9c392f4b03149584bd29497a4f12f498d26535ce523149224bd230cbd28e4d1598105b10b45bc2593b49c49a255f69327692f7692c52429a4529134491ed24c27e4a35648580511c42d1355bac344f6331ad4689e966697c846cf1a2797344f24880244d13c61bc25127a215ea160ec23d69c88b14a3158722294e444f9c8898391124946244e444610da50a1a409b22d84b8045b44eb1263354d13a94999cfa11b9e689d2ed13a4a1ffc8b44e8c6f04ab60419242c1450408555c60c25a68533c4a2048043ec4374a30102f5c263e222614020a0c05c6b0b8eb0b2eb0af435ac27b2beb0a9116591d614c22d4aad08bd051bb42c4dff300225362593aac894d23552fd3f2f112998225326593a44894c6196a5198420028f4a1689f8ae716dbb12db74a5b6e78b6dcc43ca9f31291db6912db7187d0954211780a53e858a6449c44cdac0c7d561336a57775fbc05e266d304cda4cc7d4893368c38e4a7308040522442d1886830266d6063eab0a4594853523bbafde02f133698266d2663ea4499b461c725214a41f622b06217107bde49336b031f5584cda95ddd7ef017899b4c13369331f5224cda30e3929cc20fb1148910b4621a090a20d89a54ab28834a51067ca20cb94419234a923d229ab609877e9483490aea8583eada4a44a6c4b27559129a46aa5fa7e5e22533044a64cb274891298c32d4a41b4840051e942d13f15cc2ad7626f5eb0ab5d2956b9f2ad72e55ae48debc8fb3a6b01a61fb251d9a2aaba160d238b6a51196d16e5bcb12950f43bc5c7bc597bc57fbc563bc54c9b6c8d5fa6a1926161a51284092a15a761bf01441b134a956510694a20cf944198288326695247a45356c130efd28c8206350b055003b8a90589520a52a413e548260a90499b7791f324d5ee4c3e84a340819e42b54a2ce22d3762758eb0b4dd2969b9f2d37305a6e4ceb1c890428d6594c42e4a38081bb42c1a13ad08c796318f2961524f9cc2f463c984a832683ee4ada748c63c8dcdb4a4b142b17c3fe8ac676358ce96b19cf563398ac6727c04246b19c6e64a5166a2ac8a1503a8393956bb137af5855ae94ab5cf956b982ad7266f5e47d9d3580d30fd928ecd145bd0b0693f592b19d8d633a5ac673d58ce62b19c9f01091ac671a42c628b35165e50a812f77a9437d894f4ac50df4aa1be7d437cc286f93692322ae18724942669141a79b165106c4d2a559441a528833e510660a20c99a5491e914d5b04c3bf4a41a4818d42c15400ec630762c60e958c1cfb18398630727017a451cec6ef3a6494250dba22c0a158dd6c96ad3583592cf5c619daacf596cf57ecf562cf54fa7146545347b13097929fc21b4146290b533cdf0080b5894e9ab202d48d72bf2babc405a6080b4994e9911124df034c2fd4a44051ce42d127688e2517624a2e94945cf928b98251726606e47d7d34cb130fa12b4822cc14a290b1460728894b581829ac252d4b2f2bf23abc4a5a6094b499829913794df1d4c3874a680822842d16bfa3022cb605a72b08b2d2b312fd812f11659822cb265a72448b2c6199251c6a28d32160b6c3f2795b893b7abf2b645915f9995ef2b58f2b53276f23e56985929474c902e48582504858441ac48835291069f220d2e441a48b10c8f0e269752615c250f32215c2158ed62569f4251f421101c3755211bb142374a846e7d08dcb9dfe92561322846e35525285850a44f75ca1308876664ca2c499452fe1af9b2af132898265126639e4719535b0930fa12984147350b13e6110b8edc493fd5f1db271daff1dac71da9927f91cc94d1714c3074a49053a0417642d10aa50e218760572ab0861d2ffaafe70f10c398218726572a477b134b5d30e192864206bd0b453a8cc2519c3039b251994da17d7797a519625194f03946519306bd28795176c13059a5393615c48c9d5ec2b24162faacaf6c2ac6c2a991939148e4d8f74c29c4a3724812042d11a3accecd7193e6aecd65ecd5fecd57ecd52267d23a9c9a300984aa94452884aa8583d4755a766ec493e551d9ba53b373e766e5cecdc9267d9135371a6009895494d409840582422711748e3c12e08586b0cd6d2a2baf19ad97335b26858644cd6c68d2a51a840e9a2e0887663a2).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part2 {v : V} (h : Model v) (hb : inBox v box2) : False := by
  refine check_ok h [] ?_ box2 cert2 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box3 : Box := packedBox 56669004819320529515000000005512890000000105965325757012500000 88301707219351024356045807311025790640804140804928000002600000
private def cert3 : Tree := (parseTree 62 0x11ab78d9ad91c44e1c44ca5f6bf650bdc44b1c44a44982478893091d2b10206850ad3bffd00f3a582797ab3ce94acd6be602678f3a4c1e74924f2f2279d2313a12869920e0d0b05532138c20589d9b51840a551c5f26473c610260c20491f86913081187d0942a090598858a9b94c468e2c110b561a38a55875f29653c68e260d1c49221691347118872942d69060c858349e360b82ac1453552e0aa55c153cb82a5d70549bbda915c151926a942a090c488560f54e545e42c5421c1295d59c98a539313e726261295c8ede260baa5108241281586510e5dbedb1b7db4a4d827e4464f5bed98b7db25de0246df6c6767a527d2454ca1591461529e74b14f2f5679d2959ad7cc04cf1e74983ce9249e5e44f3a46274252c7241c1a160aa6426482eb0905d4be6ebee3e27a4174c482e92bbad2320ba32e852a1490a85f17336df6d8dbeda526c13f22327adf6cc5bed92ef01236fb633b3d2844921ac50ac5b10e20f3a582797ab3ce94acd6be602678f3a4c1e74924f2f2279d2313a12963921dad0b066d5ca57055822a362e0aa55c153cb82a5d70549bbda915c1518a9a942a09047885608c7bcec60cc20c960c7e0c620c4ea8460c3068281020440a80dfab170f1c1f45af0f1970f17f2462dd15f0f14bfa1470f1307e5285a1207bd0b133e8200c20589840a530813c5d4663b85cc20491f86913081187d0955e105ae856a266b844572c0b48d5915ca422b93c4566600c5ea04c85ac916919122b9185aa943fe858249f91c68e2c110b561a38a534713c64de604095cd1c49221691347118872957a106248582cb06206f72c521bd59bdca537b93e6f725cdee4924379135dd188c89497890bac85651abf0a456ac0b47d5915aa422b53c456a62a84c85849168f9122b5185aa947d0903fe85824a0e98846ec108dd2a11b9f42372e846e49584c8a11b8c5374a5374291c8916d22b5605a3eac8ad52115a9e22b531542642c248b47c8915a8c2d54a3e8485e742c1cb1829604712753608586b0cd6d2a2baf19ad97335b26858644cd6c60d2a51a84586a9f33a6).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part3 {v : V} (h : Model v) (hb : inBox v box3) : False := by
  exact check_ok h [] (by simp) box3 cert3 hb (by decide +kernel) (by decide +kernel)

private def box4 : Box := packedBox 57596005231620529565045807305512890000000071777525903982500000 88301707219350968321080206811025790341003105648628000002600000
private def cert4 : Tree := (parseTree 62 0x7d0b627c5b891035fc5b2fc5af7c5abfc5a9143591c2f4c24f4a11f48a90519942c4e29ba035c3628bc6acd70d21ae19e35c32e57f649178c89ae18c3fe4a19648124452c342c139fcce349962730d6693294d264f1a4c9734992488be44a4e461f4250f32408f2295a21629b99f11bddb04873586f7694deecf1bdd972d992490e644deec621225101a4600296ea160c315982034b1395b59a60d680d29501a4f203497e575323bb24a7764501a460d9a510d24092a2e808e68390d1b12a6960c5b6ad302d2a6059e04184c032e4dd2498b6c88df2515fa40a4a2e07a3ce59634b0226959752d658d290b1a4f1634984be5322eb24737644b1a461e12525d2420222b14a1710ac1e49ae1b145e3566b8690d70cf1ae1972bfb248bc644d70c61ff252bf2409222961a1609cfe662c1db19fe708caf58d87295b0e4f361c97375d25195e449ed288951685e44134deed82439ac37bb4a6f7678deecb96cc924873226f76310912880d212a114b750b0618ac92df6d8f780abb7c94a10496fb67adf6cbaf0692ef012286c94d469143a89dcab4fa1744587b63de0d6b0f69561ecf2c3d98573f26e60a44fa1285412253b0f3016fc58bbc3ab5bf14ab7e2796fc4c2d559377872281e942bc9122ad981cb0f6c4911d62c3da5587b3cb0f6619b94dcc148ac3d8c3e84a15048a54de482661f630982b1987d2b30f9e661f30c9664e13048a41250c22448d234f8330ab184b556cc2a959854f330a97661527096a4598546241250c22450055e43c0d7b1a89559035e9606bcf40d7987fe127512a456e9287b52243b55b2edf6d8a5b1acb7db4b6fb67adf6cb916192ef01236fb63207928aed228687e0216fc58bbc3ab5bf14ab7e2796fc4c2d559377872281e94a8c9122ad9818e5f2c655dd6397ca572f93ce5f25e55dc8a6378c2e14a233459176b2ed397d62957ab0e5f529cbe9e397d3072fa4d2af48d6ea61b225186a2d0d67bd25bf1b1ef0d576fc696df8cf5bf197ef0d22dfce310d929a8d224751591569b53dc85bbac4985b3915acb775296ee9e2ddd2e5bba48ee7c890eb8c27a4a1a848f90516e42d4c84980265d6263beac99752132e9ef28584065789c53a925231df224cba30ba528c0204dd0b44805db8f6458d4bb59ec8a53d913d504b0511a5cf64492804913d91187d0943b891e40a44685aa22b80468dec110a561a37a5346f3d1eeb044fe5c104cd1949221491346f186a89432a903a285a2c632a1fcce052aeb3f9997f997bf9963f994ca55c8ddda614c2517922dc0158b7cee22c1eb12d2d588b0ead60f52ac1e9e583d2ff3ea671fe49cad48ac1e8c28e4a2a74815845d04c22873d3363f56d86076acf4cd29e999e3d33309f1e47ca13045d284a120fc145790f04eaac2c9975898efab265d484cba7bca1610195e2714ea4948c77c8932e8c2e94a4184813742d120176c441f6278b6b1107d2a20f9e441f2e713649623c88c7a50b9a248d7def6beb9b17d734afae679f5ccb92f492a31522919234d2ac6364254f8450a80e942a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part4 {v : V} (h : Model v) (hb : inBox v box4) : False := by
  exact check_ok h [] (by simp) box4 cert4 hb (by decide +kernel) (by decide +kernel)

private def box5 : Box := packedBox 57596005231620529565045807305512890000000105648625903982500000 88301707219350968321080206811025790341003139519828000002600000
private def cert5 : Tree := (parseTree 62 0x258c34c921c892c62205ddc46583040280c20180a82ddd61fa6d65bba94b774f16ee972ddd24773e46df9309e9286a1205b90ad376778109bd8ab2eab426f4884de7909bcba13792565d22429a30e5d286f5208490ac4b8d5b921258aefcac48494a9092792124ba424925df922487a30fa128a71209010ad4c72c89448d834bdac51234aa24679448cb8e5a934bd915123188c6945dc9050e856309e4e16fb6c4fb2d6581babb7db4b6fb67adf6cbf7809170a118be694d469037a856486fb8a87eac1615d59d7ca547e6443f53c87ea5d0fd492c2b9143f51831c944ba916029750fe42e2be62c28c555b66fa584a647d733cfae65e8c5489b328c2e04a45d48b105ee6b426f60acbaad09bd221379e426f2e84de495974890a68c3974a5a54821242b12e356c6c396318f2b1b0e52b61c9e6c392eb3da4a32bc893da540bf0b26dbedb1826f596fb696df6cf5bed97b7db25de0244e6ec640f2515da450a03bc42137b0565d5684de9109bcf213797426f24acba44853461cba52d2a42fd2158e1baf4ad).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part5 {v : V} (h : Model v) (hb : inBox v box5) : False := by
  exact check_ok h [] (by simp) box5 cert5 hb (by decide +kernel) (by decide +kernel)

private def box6 : Box := packedBox 75134008796010904732007211002234660000000106147227222602538667 88301710022221008278015437303302500248913128251028000002600000
private def cert6 : Tree := (parseTree 62 0x198c634c2a0b7cc96048afc346429c).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part6 {v : V} (h : Model v) (hb : inBox v box6) : False := by
  exact check_ok h [] (by simp) box6 cert6 hb (by decide +kernel) (by decide +kernel)

private def box7 : Box := packedBox 73567308623250880293015437301588770000000106147226503742500000 88301710022221008278030874603302500120541128251028000002600000
private def cert7 : Tree := (parseTree 62 0x244c504a644963c8a447e4460b44644344c2a4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part7 {v : V} (h : Model v) (hb : inBox v box7) : False := by
  exact check_ok h [] (by simp) box7 cert7 hb (by decide +kernel) (by decide +kernel)

private def box8 : Box := packedBox 81725209351100935110015437302378080120541106147227328822532883 88301710022221008278024119303302500199990124156328000002600000
private def cert8 : Tree := (parseTree 62 0xfa1884).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part8 {v : V} (h : Model v) (hb : inBox v box8) : False := by
  exact check_ok h [] (by simp) box8 cert8 hb (by decide +kernel) (by decide +kernel)

private def box9 : Box := packedBox 80770309134380913438004004103785530000000096731526107932549037 88301710022221008278030874605512890279640121922526827362600000
private def cert9 : Tree := (parseTree 62 0x38c650c0bcba7c913878b86e8862884d68452830402808200c0b4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part9 {v : V} (h : Model v) (hb : inBox v box9) : False := by
  exact check_ok h [] (by simp) box9 cert9 hb (by decide +kernel) (by decide +kernel)

private def box10 : Box := packedBox 71219708047460804746000000003302500000000092435526827362500000 88301710022221008278030874605512890298465110343228000002600000
private def cert10 : Tree := (parseTree 62 0x1f42d88ab6ec7ef9b89c155aadba5f4f5f55b730ab6e4d1a048aadb8c3e84a14f487904c54d58c255b763f7cdc4e0aad56dd2fa7afaadb9855b7268d024556dc61f4250a7a43c826275d8605138b13bab5c93e6ae89c529d049fa2713144e24a16748d1388c7674a27b48e504c0fa88c875cb625ddab8b4e55bae5a423b13ceb9661d72c9ae119175cb1899294368902768980a5450e8ad2c4cbad82a04ad3e06c78534bc58c0f0a661e14c9243291785318b9694081180a7a6d4a71ac5b2755a9c6a4538d3ea71a614e349b64e91538d185389479c903528960e947972a12c0e51d6ae34ac95094a5f667a5424c4a84938877232a12318a92885d21ac13064ea541391d8d06b6a119ab4e4748557279391cc27239351a9229c8e3100128e3122c6f8af30b4bd8a450b03b435a609eadd73d2b3e2f3ae79875cf24bbca45d73c61e7250daa260edc786af97b1c386d507f566f7a949dcd219f89e5f2f30be5e4d8d348af978c4dd4ab1bc84ee577b605f0eb7b49b15ded28d9af2bbd98577b268466455dec6147a5194240a72260ec9477f6bb8934aabed7646555f8825eed758ed753269523dae984629453a9067889838b04c9e8aac5c7e56b9feab47394b5a3a90aac4f7a2a98f45527975247d1546449a5152a460f77c32b53e85b1160258f8c37156eab58094a44ae796024c2c0493490d22b01230fa128571225c1314e5130960258f8c37156eab58094a44ae796024c2c0493490d22b01230fa128571225c1313d0f702abe589d51ae533f5755f2950ac4f557c98aaf9251bc246abe463cb25152a409322608556d4426ab12d8f5c815aae1355299e89e84d53109aa4db8ec8c26a8c5e54a20e48e404c045a147fd8762f80ab89e355fec3a520f53dfb0e63f61c9d1c891fd87198a29429091460980b3c954d82ec622155b60ba56c173cd82e61b05c9c442916c17187769489e903948960be4f16063b7f8c465aec23556063b7f2cdca9e031dbf600c76fd30295ff440c76fcc236714c549055a898352e9611a5ec490457305aab8d2f4a9a1a7a34bcc46979384c5231a5e31cd92917522c753f03365dd8ab78ae4deb57b2ee94fb64f6cbb98d9772549b64765dc645a25097241342260ed14e6c697b124115cc16aae34bd2a6869e8d2f311a5e4e13148c6978c7364a7508b1d4fc0ed97762ade2b937ad5ecbba53ed93db2ee6365dc9d26d91d9771916894a2c904d08983b4539e4812c4b60d59204a524093c4812609024996c1912409185189457a906668963acf88806e4778d1d1aebacf5606e4772cb0a9e03723b600dc8ed302bce3440dc8ecc2541149469163bac88ad69d478134f36089aaacd3cd21a799e34f32e69e64d135489a798cc208390421c43b086b8273219608242acc8652190c9f32193064324d04848990c8cb8080a0422c43b08e87cb3dfd60a12eb0f7f529efe9e3dfd2e7bfa49425c89efe8c2bc4ada08a16b92d024f962601eac93e52127c9e24f930ff6a7502a4601e4493e4614e251922458d26e261e5db14ef1568deca67b690f2ecf1e5d973cbb249de244f2ec618d2550ce80a7165a1162e092ad68452ad089e5a112eb42249c1248ad088c3224a38c4817844b06b9c142baf6284ee0872aaccff5299fe9e33fd2e67fa4d0e5489f9a6960b8c5d082a543c08741672a1762802e08242aef59974d990c864f990c98321924824244c8646478413fa1e047bfc5926cb12fe75649b2909364f126c98c515361b522fe72249b230a5528c8522c692ba30fc3d828fcac3f0f4a7e1e78fc3cb9f879251f9227e1e30ad92bbc2285ab7d40f3bd8a79bab708652edf4879de78f3bcb9e77924f372279de30c752a8670d038b1f431089402c6a45b8889ad25bd2a49212839faaa5b4a013094024cb0fc890ea8d3e84a5e08d556dd424a0163522dc444d692de952490941cfd552da500984a0126587e44875469f4252f046a7a9aa04036b124ad5c768d6fede95fc910104f92829b806d3100da4d331c89d5b8d6c74aa408d10c96e802118bc56005714deabdd7f4a568e91bb0cf98a09b02118b6008462d3ad3d23580637389286dd23400dc71fdd8d8bf10aefc16cf7634baaabfeec663dd8c9ced2915f2b1b824957a1160fe3415d2aac49b8d7185eab68974b017e929524fa8a69be95531d2aa4e7dbc8a81d8dadc4a24248d086870bece562874ab9b55afb39523b429f444937d9ca63b3949c6cf916c4d1b9029460e9183830dd80688ff8d02fae5bfd580688ff2c4cd9f28cf360688fec01a23fa60481968cb0c8c24ef156c118398dd5a05297f8bdcdae91355805297f2b9099f0294bf600a52fd302199f45f1bc676da51bb2458c34f0801391fe2cedeb8997d5115ca5022ccf92107cfb3149b02723f6009c8fd39b4d22f17637d2d2b06546a440cebaf176115d7dad75e6697b90d2676d9f772f360675d6c019d75a7ee5a46f414695d38ac1c0da4e03447fc6817d72dfeac03447f96266cf94679b03447f600d11fd30240cb465864612778a49e48c1cc6eaf059517c730257149bab058a0794b11900b2bedfcdf9360b2a2ec02ca8ba606acae88146a99a96e228e3d2348601f11abf18a09835970394df92818ddf8c3308dd068a0500840101614ea3c082a931152d072aa9255922841f87185a11a90d130a0208b06c805428516068d2b0a145294289f28513050a24cd1a48cb926d5b26192a5087240c7a160b0c938150bb136b756542e90a85cf950b9822d3266d6e44a85c69a425720150c9e94736bdb126135cabcd6daf694ab64fd6aadb6bd986d7b2487e24512b46acca54684605269240e087620ff2dc4a4455fe5b27e5affe5ac7e5a9948891fcb4d29d4a31548a19f940c28516068d2b0a145294289f28513050a24cd1a48cb926d5b26192a574040b42160b03cb81508b136af56542290a844f950898eb1536575236af2246ba34d6930d212b940b064ecdb8af858a44b8226aabdb565cc46434f33c69e65cd3cc9a26a9134f319241048887810ec40e48fa1b447231219961d76dd6f0d444f69622985f894c113d9334351b914d5ac4c2c04a12842d4e733e02f3760534eb889a5517ada58db7305e6e4ce7d44bcdc69f4250c02152a1b731123fb029db5ba98d448fe9496350123f98247f26598a248fe34c15284a50ac0e0a5a901fd899f0ae237b5480fe934958501fcc203f9383351407f1aaac9420e91636f7c984cdac0c7d561336a5266d3e4cda6099b4998fa91266d1a65c9486102708562c2a5a05716c4e26d595c5a52b8b3e571660ae2c99c4d912b8b1a7349421085432d129c728e26cc6c0c3cd71049aa3d8d4b81ec27b1a60f6349c18289ec68c48a4a1a544c1dcab043d1362568aba841a8f44d29e89983d1325724a27a26351852a43933b20f51d8a2efb049df5c9257064697b87fae14c4191934a7322b662349fcc634b256030d7a3a5096c154a14581a34ac28514a50a27ca144c1428933469232e49b56c9864a95da102da8582c067a05222c4d58559488a429113e522260a44499ab09199f4dae94c3344aea02b192ed2ef6271280157ec4c9ec4be482a63d894ca0048fb12694625189a450cf8b460e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part10 {v : V} (h : Model v) (hb : inBox v box10) : False := by
  refine check_ok h [] ?_ box10 cert10 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box11 : Box := packedBox 73423108087310808731007825703302500000000110343226827362509142 88301710022221008278019350105512890210428128251028000002600000
private def cert11 : Tree := (parseTree 62 0x214c1ccb96ca5f494209110861462144c6046143058280820300b4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part11 {v : V} (h : Model v) (hb : inBox v box11) : False := by
  refine check_ok h [] ?_ box11 cert11 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box12 : Box := packedBox 73423108087310808731019350103302500000000110343226827362509142 88301710022221008278030874605512890210428128251028000002600000
private def cert12 : Tree := (parseTree 62 0x2f0c1acb80ca5ac954092f060104da446f03054280c201c0b01b46d234622106258ed0387fab7179aab5cc94a49da7d7324c2e64934f2122437e30fa12854123136c5501be458902ab0335d5c89e2ae3f9529b029f8fe530f09a45bc446310a50f5a45856d10427c3896d3b029495d6acd46f329614d80de64c1bcc9394e5137991889694fa1045085a0bd1e148312c7681c3fd5b8bcd55ae64a524ed3eb992613c848a3678c3e84a15048b53cbd622f65607b3ab0bd95297b29f2f65304a564cf674897b28c36f4a158481ac42b176f8304e9762415ec0991d71c4eab6f454a58927dbd14c37a2935ee522de8a312bd2864d23007ef69cc4b589ff7ab312d48625a78c4b4c1ff7912b991a5509862e953805434d305c551ec4dd4d59547a42a8f3c551e60aa3c99ba991d864d2ac4a36148a1a75fec4235ce0a1303b04126ef5a6b26074b7c6be4c0e60981c9136c91eac4c23f4a1af481a942c4cc31202fd7607c62b0bf5d297eb9fa4c58d9f572fd7247c6244bf5c61b7251472416ca160b587a818b9b140495662e690c5ccf18b998266b24809244c5cc61aea525840972158c70b6718b9b140495662e690c5ccf18b998266b24809244c5cc61aea5219a40972158c70b661f3bb02ac6e44e9567cee90d474f1f3b973e7726948244f9dc60a1a50e3a45822a3e396).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part12 {v : V} (h : Model v) (hb : inBox v box12) : False := by
  refine check_ok h [] ?_ box12 cert12 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box13 : Box := packedBox 77796008924711008278000000001358130000000104867726938862515579 88301710022221232195015437303026460149232128251028000002600000
private def cert13 : Tree := (parseTree 62 0x3d8cb133f6e1526c7b194a8bd28afe57d5efcf3d8c9845f54471322f63235f0d285a10b4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part13 {v : V} (h : Model v) (hb : inBox v box13) : False := by
  exact check_ok h [] (by simp) box13 cert13 hb (by decide +kernel) (by decide +kernel)

private def box14 : Box := packedBox 77796008924711008278000000001358130149232104867726938862515579 88301710022221232195015437303026460298465128251028000002600000
private def cert14 : Tree := (parseTree 62 0xfa1b844ccf63114d83a6d6999e94d9bcf2667984ccf26c7b245333c61f42507825a77eec025a5b161e358969694d574f25a5984b4b24c3c6452d2c61ea25070250d4ca782667b1b6a6b4ccf4a999e7848d61333c931ec914ccf187d0941e094aa30c84a77ec5b3755a9dfa53b593ca77e614efc9366e9153bf1888494200943c6555dd3b2c5160d5f4eca5a5bd3dd3b263a7649813001a3d3b232f9528b41281682c1c08502f14f13560428172810a05bc042816c010a05a405674e8810a0599b1094660940270d96b406c71bdb1680d2ad019e2f8575a0324ea0645680c624a250882504693641680b13927565a0294d5578b40491d40912d0118ac143fa8924579b5b0a06c6140d2c2819e850330c99a4c80dc95674918503191709441c89443d42c8b0f6c5c1655ac3da468c5e587b24e60a4561ec65485413485f2a9).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part14 {v : V} (h : Model v) (hb : inBox v box14) : False := by
  exact check_ok h [] (by simp) box14 cert14 hb (by decide +kernel) (by decide +kernel)

private def box15 : Box := packedBox 76569708937901008278015437301483220000000104867726810452509289 88301710022221191460030874603026460210079116559328000002600000
private def cert15 : Tree := (parseTree 62 0x270c424ae18945c918c8a047a1860585c6c5178467034442b0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part15 {v : V} (h : Model v) (hb : inBox v box15) : False := by
  exact check_ok h [] (by simp) box15 cert15 hb (by decide +kernel) (by decide +kernel)

private def box16 : Box := packedBox 72896208370691008278000000003026460000000100827826857022500000 88301710022221148677015437305512890298465128251028000002600000
private def cert16 : Tree := (parseTree 62 0x98305e2e042dac24ac18ac1261116a0c110a0c02a2bcc18cbabc90087ebc62bc4d8c453c304828100a87231745b609876b5cfdadd4fd24bcb0ba9f98753f2694ee45d4fc62a2a51882605452c5865a8a8a5295149e2a293054524cdb3c895148c3064a0804e202b4cadc80366f62ce5afbed46cde9552d7ca9a4f1b3798366f268be244d9bc61f42508ca162901bb115edb18a76d1ca6cb0f6b2bdb4aceebe57b65caf6c913a7912bdb182ce943e08822885a455cf9a4d26c534dc0fac56181ca530393c607260c0e499f58913039186ec942168562fb67a0633ac501fd598cea4319d3c633a60c6749a03f91319d1871e947a0827a856366919c54683d743e844122f464d0c8bd1911511b036c758aaecbf74c8544678a88cc15119336c722544630d25285bd0ac5979140b7ed89de3ab2dfb485bf678b7ecc16fd933bc7225bf630e5928e4105c10ac66792b851f43788416ac349dba3fda882d52355b0905a9820b526852a2416a30a352856d0ad3cdd480c86581426aedc76a32194946cc3662260c8649b2fa8990c8c3e84a21442b55417c250256080eeb8b055512b7a52ab748415a854094c281293a3151502518c809436c88a1085a3f0899b5a82c2b505756a0aa45065a4a14903e286b504c56a093ad411845ae2ac5d0ac0a7509a36dd8280dae8db7498a3f1b6e6236dc9a80d918db718e4a943f085407ab50e0f07978035b5ddc0b584f483c1e5c80877ff083c1e5b00f07969c2a5910783cb325814527e282b1a65711370d60588ebbc91a8dc35259c309b8698370d26e00a26e1a3112d289210ac11fa7a8227cdf00756efb816b09e9089f379010e39e1089f3760227cdd3d56522113e6e6560f8a5b850563430b9d6e2ac24d0d7325aaab71548954686dc54c5b8a932e8f236e2a3391d29e5d0ac4074020cb5581471aedfb6abde65d8b64a5c61b5b13065aa4d9dd44cb5461fba50e6a260f8c1f25b8ab093435cc96aaadc5522551a1b715316e2a4cba3c8db8a8ce474ab7f42b20765455a1237819511b036c758544690a88cf1511982a23266d8e44a88c61a4a50e02150b24e8816fdb13bc7565bf690b7ecf16fd982dfb26778e44b7ec61cb2507020ce2158cc93870a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part16 {v : V} (h : Model v) (hb : inBox v box16) : False := by
  exact check_ok h [] (by simp) box16 cert16 hb (by decide +kernel) (by decide +kernel)

private def box17 : Box := packedBox 73035708383721008278015437303026460000000100827826857022500000 88301710022221148677030874605512890205681114539428000002600000
private def cert17 : Tree := (parseTree 62 0x51981916d192250f208dd18c5189ae08968688050201586082c2095b8b4b0445acc10524f02f329ad982098304125caca39b2984a69432a85a9af40409c46c3191b838b150ad388d211629ec295b4e23309c464cb264891628c3e84a10e42d52d28e22ea163218dc2aed9050d65d4295ded7cba84b9750922519230fe983b494366882fc85a4243a5a6e1ac0b11d77923517fb29886a4b3861370d306e1a4dc0144dc346225a5124216029e325319fb02c475c3d6d9758d6c67e92b85798cfcc319f93477522c67e30f5528d40b00c9821ca97168eeb10eead98a65ec6e65ba239b14cbd215219e9605b532f30a65e4ce2c4898078c3e84ab4d72920e33146256114cdc6b6aad1fad214b39e47eb2e8fd64d1c048a3f58c1414ab056378744ab62b28ab112ad222559e44ab2e89564965148a2558c35e4a9185ed90532f63732dd11cd8a65e90a90cf4b02da99798532f26716244c03c61f4255a9c689122e1b15ab1568b8691170cf22e19745c326b56245170c61b5a548dfbdd734b1b1a7d6e9e86c48134a42a2929b1891194f35fadb4b197425b248d8a45406c6285a56851ab94186cb130e6e31715661b2949844f186c9730d9246f1a44c36464e850e422590542a6b59cb189a6e3f0d58498eadace5226709e6b392ed67249d41c8b59c8c1594ab22c56e5db314a3360678ead2fa5225f49ebad5b4be93097d24920ac89f2260c525583b1cc5a5362d1d8621db5b312df58ccdb7311361b6fa5a4f6429993d4c0b696fa612df4998cd91249f1a76a946605a9ad4b806426c5cf5a8c84d299099e279d36642660c84c9d07a8e08a79cc25598158034e831aaeb13e85586aba94d574f0da2d9aae98355d26830244bbec69ea255f0158be12b827c1b1a1e6e6756c39cb4b5b8c857a27abb56d3e0cc27c193343f224d2634fa12b14dd0c08d5d589f50ab3575486aea786d56cd5d4c1aba93419d225e1e34f59284350ac6d619b9cad58e1937615b624e4a528eb488f5e7888c4db95a9772b5269d2e44ca9c6aaca5605223741911b1c536b31534ad04864467a8596cc88cb9911932a4522c589a38e9434a8824a85a437029b6262bd9ec0a7dd5b019a460333c52ba6d80ccc3019934e17232b6985fe9560f5e2168417bed32751624ea2909d44f13a8982751266636449d4461692508b214a6452001886b13fc558621a94c434f188698310d267f8a44acbc69c2a5578150bc66b818ceb1407f56633a90c674f18ce98319d2680fe477a13640530e3d284650ac6c57cb8d9bd818e5aca7c6b366f486cde5cd9bc9a36291366f19e80720bdf6ce48683d743e844122f464d3219607882acc8652190c97321926824244c86467381c02fc6838a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part17 {v : V} (h : Model v) (hb : inBox v box17) : False := by
  exact check_ok h [] (by simp) box17 cert17 hb (by decide +kernel) (by decide +kernel)

private def box18 : Box := packedBox 73035708383721008278015437303026460000000114539426857022500000 88301710022221148677030874605512890205681128251028000002600000
private def cert18 : Tree := (parseTree 62 0xfa18843b21618f2dd37cd9402ca4e3a91ef178ec84c1637912a13184d2942fe8569ea4080bfb6c0a1c577e5b62feda4c8a5e5fdb3090124510dc61f425136a152ab4c315ca7b04e2f5c7a26b2e53d2183e9eb94f311682460f7c63c6a5258a1511835d2be74b034b55c5256b0a91d2a951a420af3cf9d261777c8ac718c5174a32a42b1ed1ead358560362dc7b96b0d615217cc9e3585306b0a4904b489ac28c3e04a30c42b17121b00adf1bc012f2aee033cefb02b7c6e40294f7782b7c6d807f997441e057cc6e0b1486260a85e6b34517ad81859aea8e6a8256656354af4ec28bd66117ac96e5a8a2f58c5104a3fc42c0753ecafca160aecab9fdad67e50a463b13df942635b3c8c6928c8154a42f42a0773aab0cd85bc015adcee043bc3b033616e4035c5b7833616d809a7334424904cc860514a6820a877f2639edbd81a0aae28af58f6de908134f3db7987b6f24b98645edbc6284251902158006353dca7b04e2f5c7a26b2e53d2183e9eb94f311682460f7c63c6a56481506c64d41f421086cf784b1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part18 {v : V} (h : Model v) (hb : inBox v box18) : False := by
  exact check_ok h [] (by simp) box18 cert18 hb (by decide +kernel) (by decide +kernel)

private def box19 : Box := packedBox 38357807219350721935000000000000000000000092435525000002500000 88301712825101282510030874605512890610485128251028000002600000
private def cert19 : Tree := (parseTree 62 0x2a8c174b81caea8901c7ea862a84d904588303c280422caf30532e142d092cb524b518b5136b11310c0f0aa0fa1b4443ed62564e0458eb7ab9ad25452a77afa4a89849512674124525446144a532820afa1ea74e6a04d1fb148755b8fad84c42ae68fd2582af4d1f989a3f26f5b24668fc629aa5097a460f02272afe4b0dfc6d477b58bf9294b30cfafe4985fc924bd16457f24627da5148258c91ac82efcb1dbf6d460756bbf290af44faefc985df924b9664577e4627125560258d4f227344cb142670358b5a5a6eadc3952bccafb8729870e526b2ba45c39461f4254e0210e21eaa29ad13e73b13b1b5a494d85b6aadf39d2c442fbe73987ce724c60a45f39c622b25598212ca1e87c90942e9cb02ee15a4092aca11d29a78a43d85f5d3930ba724d1bc48ae9c8c2f94a6f0419943d0a0aac76e71629812b544a9980d2a1bb2712b0b738986e71247c2245b9c462dd2566026012df856f038e41b80ce369f3fab34c74a5dca7cd31cc1a6392412722698e305410b990f0102f42cc75d89db36995aab31d748489678c75cc18eb9338d52263ae30bc928c1d22c6ca56b1837589ebb818cbad29df56d11a95c257da234c34469352c322d11a30e7928a1113074ffdb569f7b5a453aec5dbda8a75d2b492ff2caf14eb9829d7266cc644a75c618b251a026901626301d01e5cb14ef156797293f8978f2e4c1e5c924ef122797230c312a281286519038dca58c07b51b94a537293c6e5263eed4ef65491ed489b948c3e84a5604fc02c51b8042246363090e089aaacd3cd29a799344d52269e63100218010a710e83627c9c85cd8bceb81fa4ab30af4a615e7cc2bcc1857923f4922615e30ec20a410a590f011cd4acf5ed827f6ac3d7b4be24bc7af660f5ec927f6913d7b18600943a0942f4c92055e2c4df4d59578a4fa35e2af13055e248df4c895788c2894a32548a1a69a0c24fb63562d9aaed649f6944878d848c04c8927d8c020a22e44a1fe950d587b62e60aadf819522ed27a1af2c3d92730522b0f630549289b12288b04b9531ca1d0fa84e3a6ce089aaacd3cd21a799344d52269e6331022f41087d0e836a5d1efd9c6fb1c0f865597e2a42fc53e5f8a60bf1491f0c912fc5196210e608442878094af967ea2c1494561fa8a57725e3f51307ea24d494489fa88c2624a1bf48b604b15cbfb02a6f626e52aca9bd27c8af1537982a6f266e5244a9bc61412518fa450d337761191b17246cfb26b23234aca3c244a45b5a448c8c60485105a251013f66aa6eb16e5156a9ba93389795374937289154dd18236944aa91245b730a799ac53c2559e66a4fbe5e3ccd30799a493c2489e668c3074a9004a1936b4ef01711576e20d959e02ca470e47c0530d95207191208033bbd157181b9686961b13d712268fa28c5709b488ac0608050084615c60be5c0858064b5648083f5c315c26c622b01820156535e463d40e3d26e097d6ace99d29d33934beb2274ce30c0205c10c410e830b069ca5a58b4c38237cab36994a6d327cda64c1b4c9246f9226d3230bc296c20ba50f00c6f0acfd4582928ac3f514a6f1278fd4492928913f51184c49437e916c0942eb0aa054dec4dca559537a425f13c54de60a9bc91b94912a6f185049463e91438d74184646c5c91b3ec9ac8c8d2b28f1191922dad22464630242882d12882b98b47d1107d10c8793f99161ed8b982ab6b9654b0949ebebcb0f649cc148ac3d8c1524a27348a22ee865416562aa06ad05952a0b29e2b0d3082ca49540c8a0b28c3b34a2a04a1bcb38e220763042d9bfad6440e94881c9161e912207187b290406892415599e9864f1a410c7132db6089aaacd3cd21a799344d52269e633f822d0106810e8388ed1f9cc4af2d81da3ab2d99485b327cb664c16cc923b47225b323368211c106e90f0162e32ce17d824a3ac385f4b31ebc70be60e17c924a391385f1849694234904e096296fe60b0f6c5cc155ff8b29c4ca43e85e587b2eb0f649cc148ac3d8c1864a28f483402c241974526c56264ceac9b1527e4af13629826c52464ce449b146125251822450d1b1e61349b188d6c210b564d2694f517a7b548c894893498c4c0a1fb44a2116aed2dfb62778eacb7ed216fd9e2dfb314dca791ea4778e44b7ec61862543826e0160c5ea3778438e05b63bfb5f8432f8429138a91f084c382481c744920fb5cf447d0dc21422b1310156508a94a114f7b22c25f2ba32a9fdea9188091284518512944b89026c882be85c9b45fc186ae3db6d786acb86abd2aab05c0ae554a7314a5db6a386a98314942dc917809aa044bc807a7895514cdab1bb0f57336a9666d4f498abccda92bb0f23336a318cd2961d20b8512c3118f21d3358c713ab74cd4a5f92796bacc678abba66938e2722e99a312d9290cd208c11303242f1da6858c046ab9ee6555c548d34279a684c34d092808d22d34230c612913120c9913011d10acb29581b2aac2ca54a594a78911cc217abaf929906092365522594a30b612872d2250105f10b85e9a4c083bd89409ab20ef4841de7883bcc10779328132241de308b928ab520ead12c7442f1161ed8b5d6ab587b4a98027961ecbac3d926bad22b0f6310a528f1920b5d0ac88cf31495dd896ccab2577484aee7895dcc44029d1da916cc912577184f694618908a0583987598618ac57f5b0bd8559862a59685e30c52476b244c31465d052984113a25901d8e69f91b14cd5567e4694fc8cf1f9198e5353227d2499aa44fc8c6217a50602400160e3f5771862b15fd6c2f6156618a965a178c31491dac9130c51974148769044e896407639ec68a4c71c4671ff46bc4665c465e97f582c757295539b152ff451c464c18b4a17848b904d20225d403d3480788431c4cb158225cab34dd4869ba4d12e4896869a418c10048aa0419243b11cdb67e0312a9b607356acb1752162e9f2c5d315daa7680a4735644b17466b841c820d2a1e8460f759475b035315851d694a3acf114f98326575c953eac5235312251d630a75286352198105450b8456c2c090c589786ab24314848627890c4c3f3a9d19291786912431184c89462690800582f3a7983e8883e884446ef09b03ce351ad903ccb03ca551aa303c9872126869034088e40472016464471e78fa1b442d3963a5ae0ba16ad1e4d291a998479324ba16451e4c63e8528841b5a1da75756030a4b17e7956c29294e894f30a498614924fcf245852461f4251d6a40eba25a9b88e11489b1bf870548356820694805cc208193548322820631c4292820c6d0ec26db01d61ed8b982ab587b498c8bcb0f65d61ec9398291587b182429449c906207644c148a609ac7849c18d7d5a638a54c713c98e26131c4931af914c71190a14ac1074e878016ad56d78ec230755b5e3a5367b3cd78e61af1c9460e916bc7187c8947449025489631bcaa07c7ac4911584006ab62814af2ebcc5024a00348b1408cac0a6f084b543b077df682bc36271c6acaf0d215e19e2bc330e56a7d6ca471c644af0c6144a518ea40681e0f61b062dbb8930fb0406956631a9455978c6349203491318d183c14372893e076419c71a8bdec4d8c16ddd5a32da5465b3c8cb662e194cbd3c92dbb91465b1882694280783d1195cb86261fec1027d598daa531b524813e44c6d461e5240cca25f01d1061bd7ad9031b02b90257e1e9013b011430c0b0a09080404a28d38c156f763da2d8a6d6ad5bdd2d262f2b7b92710d224869aa4e2332c291a50ec0105f20823d89529ab208f4a411e7bea9619f94e72548a94c890478c1af4a19548c7048a0223940e4ddb32258f71291b6087c6acd0e52af0ac1a1c9343e322687234a4280410bdd0ec3e8101cd48d89264ac204957214ca461a90d48cf9a91983523248a2644d48c6050518ca1e03900b591e389885b0458f586b0294d604f4572c1ac092458f226b02309312ba022c4e00a407d1107d10c881a9110a5f589af7ab297d4852fa78a5f4c14be9335ef2252fa308ad28bd121240ec6bb98b0af758bbcb61509ab2bdd4aa64bc57ba48e414895ee8c660a1f0444103b247c78d401162a692acc61d2ba2b24f82f96199e40113077864c89d494d248a0088c3c94ac19025ce253b63af6d956ed64a769494ec9183291253b186a29034a891c0744805bdea8434bc4303d607d6eacc0f52181e933eb72317a9bec2981213f8115e082f286120182441e0fb38e246caaf671976717adf961a5d4dc19488d948ece260cfa50b82453025501124a07263bb111523b036f756548e90a91cf95239866053ec35236f722548e3020277420a0106050c20038245e12c9e75819bfac279d4a4f3a7890d4c57ba9c6ba919bf91279d184de9423a901a09ea05a20633604862c4bc3559218a424313c48626090c499786912431184a09462690580562ef0b584d6ec50b9b0a7e55935ba55f35ee76523255224d6e31bc2876d12893b4a348abd8d52365f3359157a522af245a2a448abc619ea40c4224201d12433a79ec1305a2e2b2c9324231fc1188611910c0f0a03080202b08b1585f43726434e75b21b9b091629822c524e40a2458a308e52a9c206bd0b1331e180fa1c50905810f0ae92f6b4a1148ec8be942261284491a1f912583185cc942388838485a440e85a6b06c3289b96edb0d60d2a53af9ac1983583244976473053081128c9122dc104c50b486addbdef4d88e2b818f0ae32dd56feba90a05cfb5d9989d5577f5d24c97a45306c62c9250b7a46851fa242c3db1e266e31ef566b4a909bd4f2c3d97587b249c76449bd461962515824196216131a142a8238ac80b02c8d5da48d69eb692a29798c1cc31839346d522c60e30f252be0231c0b40fe5a1cd62581d2b71a6aac358948519278d624c1ca299730923c1f226b1230e1528971227010a590b85238940b84d81709ae2e13538d6c8451e84b84cc38ca65b0540d260a896cb89945b02c8d5dd58d26f1292b6d84e0f4c1c1e9379a51383d188bc957a1055285a09562d494fa1b8420f9624badddced641f2930cd7c83e4c3fe29c40a911439120f9184a8943fa916a0832885c9bcd9414aae22f6dd2aed74aac8f4abf4aab0a02a6aa8a55a2a34aa982ea9427e90e409fa044e6807a7a21211b00b1a4f6ea176b36014b094be6c0260d80491466912215184e894681031a8833c85a429efda6c02c693dba85dacd8052c252f9b0098360124519a448854613a2520e240c6a20cf21690a7bf7c405b133f35c65aaad28595fb2d214e29f880b311016499b1c8aaec8c62d4a188482c02d0c99988880b62649ab8da055b461a42cc33d101662202c9346591522f18bfc9464c907ca85847d690aa12e2b2bac0abd5768535a7d9a4abd5e636f30c6de4d141c8b1b78c3d14afa08cc02d0349b6743ed60c50dc6f52ad0fb5216ca9f43ed30d24a66d92490fe48a1f68c4854a39348b60434742e17f39902c57131316055eabb91da4d97d25ce309b5d9836bb26e66a26d76311012ad020a5d0b417879a92d18f5034a2e23dcdd1f4d74a2c8de2bf4a2b0a34a6a6ea55d0a34a2982ec9427090e209fa044e4807a6d5d011f4240fa220fa21191bbc278fa220fa21111bbc269316b031a1584c5a9098b4f3982c5f32bb9829df32918d091262d1854694430913c0846685c232a1e04858c5f4c030a64c91cc8a107a4c60e05130464c3444280820080b429316f30492e1d2b9724181f971897136611970c0e0a0108c0fa1b844bb1633c4dc69dead2ec52948d9e4bb13097624d22cc8a5d88c2aa4a8c0813e43c4dba940587b63466dc883aad61ed29a649e587b2eb0f649620c8ac3d8c2d74aa4081ba43c02cf6c855336315edc8da2ad54cd29b679f553330aa664d60bc8aa998c3e84a205487e04c53a62623fa760a57eb0fe9d298229e3fa726a57e44fe9c6135a50dfa4360250c60ea81c9bb1412e493556538e95ee190e4dc9a4db9125511b3e6986768740ea638e74e2c52fe558edb29b5da43a713e74e260e9c49a5fc913a7118ca1060887605b07d68822c561f55aee329c2ca444113cccab088224d61f48a2088c3834aa207088e232762526dc43bab08c9d294f2f119392270122464e310c28d712063512c8e0c6bd02b58aa0aab40ad48709e7902b4c205693541522815a30d5d28f3d22881e86b0a395889ab717ceab28e54a616bc51ca48c81c894728c4e0a1ce44a23b2a2d1f4441f4432222ee84815b635052ae056d21ba39e815b27505246056c6162a51db2449384fd2b109c0610eb1d82634ac3ac74a5e5a78eb1c92634913ac7184ba942cc905a0942d5cae04bb2c4c4cd592eca525d924626644976461d9a40d6222401c91f443793fcb133f7564ff2948c5789fe4919fb9127f9187014388882807447d961ab0f6c5cc155ac3da5d2d5e587b24e60a4561ec60a9256a8419fa1d00ab75412f130f12ef124f10c1b0a09026086058a4f3866eb70e8b5155da4126612abb3055764ec3544aaec616e252804086216a6800d01550b174c6eaed6b27694a336c9116be55426091c48fb6260d1a50c7220a82161259d66a0c4b122eb5c4e4d88312908dd7d0624c20c49327cf22711a30fa129b42040d0b1493cd88b60d89671b0204d5c5676ad6995210ef9e5a6530b4ca4d2e1c8ad328d3234a12844c04077872e0f6047e2bad95a4b83d23a2b0893301707982e0f26d26a25c1e34e5d28cc206610b404f01a8b03d84e171b3dac2c0f4a53da78b03cc16079337b122581e30bc9288c52234107ad0b4582b841705d8920cae24b756b82e939dd7d705cc2466914c8f1882295180d40929c104db2c1fc1b9bfdb09b652ac42f936c98eef51b734c1374a33c4811844eb02c243d58f3e8441220f8e44a0e636461725c4e5372497231721a3014041010054220f8ec53e6c0da1d614f9a54eb5f201d3c53e660a7cc99b439129f31859c9443c90fc0839885a2bcbde0f56e446aec07f9bb08b2801978bd7e9a9448d5c615a240a2225127b90791e2b14da6ec176b23c54b2cabe43c646c81304bd28651104bd0a896250b54f5d8903eae224956cf0ca8dce935fd7d4f5cc21629145b31876895b20d604d84d048246f0329df606cdab0a77d2a6eaf90129e29df3053be4cd9b4894ef8c2cd4a20e4870041c842d15d457085172247362690d93d0cb1c46876bfbfabd84ea248e630b8d2067112c95045bdb1dc8b0dd8e9335faa32a912f90f99e27db22586e3314287d113140ac998dbb4704af98b098e448b6c4ffdae78594f88cf8d7f9257b22144916c617f240cda2592ab1f7b0e3915a8b1e1a6bf8c652b513c50da44ad44660050f52260015133b4a694a0b035a158528297407c9e84f14a09821ef266b4244a5046154a50cfa40c020c22168a9a13816edb13b9d565bb690b76cf96ed983b9d22c30994c15f60c2c287412be6564889db87058c826c1625ebaac9b0529b0f93299e26c131ec0a65eba449b04613da510b2453820b6a16a6e8f405ecb8f3db5decb2908fddc2f5ecac4b3a9f3da8deca60c2250a3a433026f8113220727a24c11243b12ca356490e90fa17f96d78921cc1243932ca322490e309c528a5520c4d1308755f11321c995858b353ab5bd14acac279c0dc8afd48c3e84a28d489204a03256083f3b629a8eacfced21f9d9e3f3b307e764d351c89dd48c40a4a600814042b20b842e7847224cf62b96d75c6ca499e7b53d44933c6182a40d022492f1d379f9db14d47567e7690fcecf1f9d983f3b269a8e44eea4620525224240a0215905c2162b539153fb1def6bfd4652a7f3c4d6644a064666850f0226681512fd0369feeb14e0f567fba95687cfca4f1fee9832af269c1e44ff74620ba51b8a408a2212ca168c39e583524b181e756d49290ffacf35249381e722d49230cd128e75205f51281ba181d6e958b801ab5ba548b74a7d6e94c3801913ce3186789472c91a00940df9b16b68c848199b71c7c6b74c6524f6499b5f99b5899b53c7c5199b4d17f4a16f488d04ea0226940e4dae2221f4441f4432206a44426a3606472b09a8d2abcafeec2f13519826a3266472455e53776130a7d2861d2038105cd0b8492b1c07086978903ee351cd703ecb03ebeef2b0ef2a751ca303e9a2e8942b0910208200844e881a9a57ac5e74e04f2eb3ce997ce97fbad63bad4c9e5c8f9d26963250f0a42e020efa1608693081f4241f42210f4aee21f42408f4aee6120cc2f45e8c88a88d81b63ac2a2348544678a88cc15119336c722544630d25287010a85927ac0b7ed89de3ab2dfb485bf678b7ecc16fd933bc7225bf630e59286390a86657238c86582090ab32194864325cc8649a090913219182448700c8dc4e382b096c154a88d81b63ac2a234a544678a88cc15119336c722544630d25287a50a858fc140b7ed89de3ab2dfb485bf678b7ecc16fd933bc7225bf630e592898106d10ac662e6b85101b70f2ad91f1ae3f1acbf1abdf1ab1f1aa64c8247e35309b5285ed0a53848a80c8658b76b5190ca532193c643260c86499ecd913219187d094364854a02b74452e2c658a8a5c5294b89e29712e52e248cbdc894b88c2b74a1d4442b742b21b5e4d2bcd606bbab0af35295e69e2bcd30579a4cd774895e68c36a4a1fd42a192ce702fb962755eacbee5217dc9e2fb9305f724ceabc897dc8c3b94a28041c542b1cbfd8e587b62d99ab161ed2ac3d9e587b2eb0f649b3348ac3d8c5cd4a1e542a0b89728587b62b0f69161ecf2c3d97587b24d99a4561ec62e6a52e6a149284f129da3ec18692dc56dd952519292d7a92d6292d4f5854692d3066d2ac80893502d39e4608a88d81b63ac2a234a544678a88cc15119336c722544630d25287d10a84fa14c07d1107d10888c382b4b7ed89de3ab2dfb485bf678b7ecc16fd933bc7225bf630e5928b0106e90ac5bff5b891c98ac180c94c8923c113c8f488c220a2208c886888501016013a39232459dec68ca8b3bd296779e2cef3059de4ce9a4895998c2f24af602a4c93d203aaf629896b0eabd29d579e3aaf3094aa6989644d72c6939261eca53a0158baf0181aeeb14605566bba90d774f1aee98208d268c0a46491348e5461c425708158da35e71dccb13b994a773278ee64c1dcc934d7b226d42349f130fa129d80a94746a8937d58d1e3626faa54df53c9bea5d955c89e938d4214c45b4a2706a0486c482d2362b6ad85e86acb48d296919e2d232e755e44b48c62e050d2a201815922e2469d99b13b1f591d6d6766690ecccf1d99973b332699ea44eccc60c05142a1d83349f39e08c1f091bc0c9e5d893cba527233e743c4f2e609e5c999bb91240d1a38898632959e0569989ec06122c520c0ff7d61890a531213e624260c48499fef912d5b1a3c6987b4942048582f7ba2068cec5107d59a33a44215f2c253c68ce60d19c9a20f913467187149414082888583678ddc63e6c4c7cd298b09f491e31f33063e64d03bc896be8d23b4c3e84a10642b5235fc2437f6286fe950dfcfa1bf97437f24af7a44f93c694ba62402500824c015821285410dfb121bf4a437e7c86fcb90df922bdf23f289a29898480943e8884808564b350da6825b0553ceb62773294ee64f1dcc983b99269af6467cd34892c61f4257581528121011dccb13b994a77327cee64b9830924d7922773234fd128300a40879aa0eabd8a625ac3aaf4a755e78eabcc1d57934c4b237709bcde987b295d00562b6ee61f7ce3f7ccbf7cbff7caff7ca451de47ca536543085d287611085d0ac9a5d3b4d7758a302ab35dd486bba78d774c1aee934605226bba30e2128cc105690ac65504b87d1107d10c88003290d093c6c9330e254ed5330cb330bd330b1330a78f2a24809aeb2982fe94aa09d4044d281a9c6d205f58e3f58cbf58bff58aff58a4518247eb13483528769108350a89b50bb4b7ed89de3ab2dfb485bf678b7ecc16fd933bc722ac69a466a30e592910106a50b059a0bb8a14581a34ac28514a50a278a144c1428933469229729bede9864a94398856269f7a07d08823d8a588774ac4ee9529db89f1b1e3ba52e774a49362c89dd28d3e74a0106a01a5e68340d82e179eeafa23808bb74a735fa232eae2ffa22c7a229126e91f444c2304a179481b842c4c92ac02c6b60737ab0b1ad296359f2c6b3194ca731ea4737a44b1ac61bba50eca41332160b34178175cb13cbd565d7290bae4f975c98d4e53a0e523cbd225d7230e952a28206550b062b8db8bae589e5eab2eb9485d727cbae4c6a729d07291e5e912eb91874a948e49032a858315c6d8a4d2c0965d69451ab31274a428691fd17949a4c293493458b22a4d230ba52b9023019afe1c9f6d814d6adaf66ad806566d6421e1404fb6609f6c9a88a893ed8c34c4a73081e142d026362a3409a1ac90450a2c0d1a561428a528513e50a260a14499a34914b94df6f4c3254a136481b642c15bc0b029d1626cbaaca745214e89f29d13053a24cd9748a732690028c3434a4194814542c188f14c29d1626cbaaca745214e89f29d13053a24cd9748a732690028c3434a310814542c188f14e1c0790aab1c42e25835642aa97d1d7c8554c10aa93270d2242aa309d92865d21d8105c90b53729680d3cd889c371a79a5308b3e69e660d3cc99f039134f3187d094222903248569f59a44a3fac4529ad47f52a8fe9f51fd2ea3fa4992b48ccda69f638c57d4a1784819542c0b8d72833d1627f42b0cf45299e89f33d13067a24cfe848b092693d68c40a4aed0819242c18a62f03d27629632acf49d29e939f3d27307a4e4d2c648b952697698c4c54a500481db42c1be03cc3d27629632acf49d29e939f3d27307a4e4d2c648b952697698c4c54a118481db42c1be03ce596563d64dc589aad65952921c9f596530b2ca4d26c48acb28d44a4a1bd48fe04c0888b072d29624816bb1ada8b4a52d03301694982d2926b32a25a5235091285e50ac04e34abebdc49a155fd7b2fd7affd7ac7d7a99342913ad4dc024c2724a291482f444c1d8526451fd6245e6b106ed5a8fea551fd3ea3fa5d47f4932569199b4d3ec718afa94ac090afa85a4a6a64aa68ef701a7c7124b6aa7c65a7c5fa7c58a7c53da1512754d8074c1a34a6008a30224540d4e4ac2228516068d2b0a145294289f28513050a24cd1a48a5ca6fb7a6192a509da40dda1609c3ab866fb890bbabcdf64cdf5f268d319bea642ee4737d3497128b892285b462b0974d89896ab25d3484ba67c974cc12e993312d2338e9b244986489425c8562ce6f1c480b4ddb6392ed69bb695376cf26ed984ddb24ca6a45376c61f4254c04526a613011b5b1be8704cff56767694ececf1d9d973b3b2699fe44ecec61b85508414aa1e030d3639f0db150bb567c3690f86cf1f0d973e1b24a17644f86c618f251f92450e44c661f0db150bb567c3690f86cf1f0d973e1b26a17644f86c618f25050450e44c672626b1633158989a953134f2626974c4d26c66245313461ea254a8450c7864826edb1ad56c4ddb4a9bb679376cc26ed936535229bb630fa12a602294d9a9090aed8ab60ab42bb4a85767d0aecc215d9256c1228576323c2841d20b290ec1d714adace58f7636359ca56b393cd6725dace4945b1916b3918ac295a41140e83c10f86ac685dd5be1aa47c353cf86a5df0d4950bb917c35184a6947fa9144bc76ca9407075b74c82fd89548ab20bf48417e7c82fcc105f932a9122417e34a9128c812286b752b0d36d8a25bab34db4a69b67cd36cc1a6d9344b72269b634e29284c0a86943ab8e5fd8a55fac397f4a72fe7ce5fcc1cbf934abf226d3a30f65284ed2053d0ac59cdcc0e97d899db59d2fa53a5f3e74be60c3e49a5f0913a5f187d094280902a8856a1c4184668ec50aa5599a3a533473e668e5ccd1c921549133471a73295680d409b275043ce258d6c0fcfd59853a530a73c614e5cc29c99f9f9130a71a0814b6104e28780eb6e8e6803263963b14dcc98d44c7296ea9cc131c9373e5126391a62a95a60549af2ac06682c4914574393519a0a56256033413066824e6d944cd046a112508da158119ae57b03893fdabf6064f605ff6058f605327fb23ec09a4f6945de9143738718592ac4e7d55964aa52c953e592a60b25499cfa912c951a73095ec05435afc5c5faec4f8c5617eba52fd73e5fae60bf5c99f18912fd71a7b8942108542ddbb2060e6c4894d73fdb51839a530733060e64e4b944c1cc69f425085a152989d411f44b126a35c790d47d1294fa24c1f4492f88513e891a8c89520da3a90a84ac3e65b876db087b55aa12a5ec65f542530a84a4d13548aa128d2e14a430814d43d0798a274212d82a9773b12ee74a5dce7cbb9cb9773923cf7225dce34d0d2a941a40ecdd20e97d8f5959d2fa53a5f3e74be60e97c9a5f0916d74d2cb1187d094216902408589f4814472fec52afd61cbfa5397f3e72fe60e5fc9a55f916bc4d2c07187b29420e902388582a70ba1e22e24e5aafc4593c457fc4563c454c9cb48f88a6937251852450d017661a6db144b75669b694d36cf9a6d9834db26896e44a63c69c525098150c9ae471f421890326021a14282929f1c492daa9f1969f17e9f1629f14f685449d53601d3068d2980228c0891503538b928b339c4852d5e67326672f932c98cce53214b2399c9a4b2945c29142d5d6984b9ec4c495592e7a425cf3e4b9e60973c998929195a4d98d4c3204a12d42b163c38e28516068d2b0a145294289f28513050a24cd1a48a5ca6fb7a6192a50a6240e621609a00481f421881aa9c4163d8a599fedc5a49adfed95fed7dfed61fed4e98145fed345dd2841521d413ec089c503537332088d45816f4ac23514a46a27c8d44c11a8932de92246a234cf52b64207150ac48f2fc0ee6589dcca53b993e9af244ee6469e9250b01b8067334662b8909aabcc564cc55fcc558cc55321352398a9a4ae945c29142ccd79848f4aee781f71a8e6b81f6581f5f7795877953a8e5181f4d1744a1584881041004227440d4d03882f3170278159e62cbe62bfe14b1e14a64f0247cc534b1d287112108107750b0410d1c05091bc27f2ae0510ab3e5597e557f66d6366d4ca2148fcaa6960250c3a426020bfa160739378660b89094abcc164cc15fcc158cc1532129239829a4ae945c49142c4add856dac0e1d5595b6a42b6d2670ea44960c697b260404f28453820ada184006091bc338e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part19 {v : V} (h : Model v) (hb : inBox v box19) : False := by
  refine check_ok h [box6, box7, box8, box9, box10, box11, box12, box13, box14, box15, box16, box17, box18] ?_ box19 cert19 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part6 h
  · exact part7 h
  · exact part8 h
  · exact part9 h
  · exact part10 h
  · exact part11 h
  · exact part12 h
  · exact part13 h
  · exact part14 h
  · exact part15 h
  · exact part16 h
  · exact part17 h
  · exact part18 h

private def box20 : Box := packedBox 38357807219350721935030874600000000000000092435525000002500000 88301712825101282510061749205512890610485128251028000002600000
private def cert20 : Tree := (parseTree 62 0xb630b6248422461eb6186711850d100a020290f88d82aeb71c0dab3e23487c465cf88c9a16a913e231827895da114032594e53a6c1019bb88a8a74d2551316ef2f14e99821a52b525129d3184ca94e41030685a9ac28409c2ec097ad67b5b5a70ba5942624e173c9c2e5d4bfc8d76a609aa550f09956a6cab04ed5569b2a918e5893654f26ca975869235b498266942689141722916c6eec0a7ed76e23614e35b1bba4d005e637730c6ee4d2aec8d47261f425570426016a95c6712c24b072c358b092956124f2c2497584924e58646ae130c2528af92285b176c2202d88cfb754b2ab880b49122bd10165eb28c893088c21a4a37c48a257b1c544d762b2fead135d211cb9e44d72e89ae4d65fc8d2ca61852548c6422726d1b08896e3dab589b4694bf0cf26d1974ebd235b898266946d89143bbb99e96f8c12cb6d4929888e47ef861ec344028042244735612a2dc636aad1cd52134c9e47352e8e6a4d115c8a39a8c1fc4a16548b0205a2723916231cdd502d64722954698bc397c8e44c460297fea891c88c2544a1aa4819442d4d593803463628832acd18d21a319e34633068c64d1064892908c37e4a4734812e42b185150c4c4762c652af24952ad5226239f4c4730c65247a7d3067528c012283072c2e202d892c6ae457f571016957bd89195cfc40597742d22d9be3180928bed22c347c7215c658fa4371576ab57194a433a7d5c64c2b8c93497d23b4a987d0943cc9020058a66f5845f06c0f70d617c1a52f833e5f0663b454cf70c897c18c3704a38d481b742b17b8330880b6361b6ae202d244059e880b2f61b644cd44616aa52a9245d8151360bc29a31b144195668c690d18cf1a3198aec5344192268c630df92a2c204b90ac6145338fa12046d6103d49b5840c466ec3019ac8cdd2a5cb1919b9e214731f02f2aea442fe448cdc612b250ca240c9216a647f301f6ab020f6e4837567daa90de84f1f6a973ed52698aa44fb5460a5a51032458159bf3a231b058e55688c691118cf9f00983305758e523a8e982ee9456e91419d1fd67c6ec470db9b39acf8dd2e6e319c069e3e3731132a655ba44f8dc61f4250a624094a16a8972b11cc8b04ad558732294e644f1cc8971f9524ad522732230d0928bc52097d0ac58a0940c3ad81a69ac30eb4a4b0c661d678e60489a0a438f445879d5bb0e1d6c2df556756e95dc8ceadcf258f9171ed2b2d3c7d0c4219b0b18156b33614b602c666c278cd84c3372993169133111862c9424c91a40589ac4fc08c8ac56d655b80b29c21a446453c8c8a5d19149adac914645182e49451c916057244e98eac6d6dad31d5290aba34c753c98ea5ce03489f4d8d4044a11246a095e5e82afd626fc2acabf52157e9f2afd306fc24616533b0286d51a4335412d61ed89de4ab587b4b804c6b0f67961ecba9e69146cf187d0943f6914a65ffc4582e29c56c1b31d629d6a553ad3ca75a5db31c89b518c3044a28d48a1799eb035a3628b72acd68d21ad19e42d582d492e8b7244b67c6976a548ce999720b8b032e55882e295db98d05c4f20b89741c12325098206946b09143d95ade781ac4f20559745a42e8b3c5d1660ba2c99e4091e304d2cc4a3a648a19da5cc4c7561de8d84d3aad31d52b5b31a63a9e4c752ea3e246ac9304b92a87c522b548ccf7c86d12c11b8d59b44a436893c6d125cda249a37191368919361433a917e07606424ce8ab6c1689d5a2ada4455b3c8ab661689c8da2a609f250fe244503506ba02599c9b0430d58672694ce4cf105c9896d57c1a52430d22672630c89289cd208010b0568cf40d1058a1f6ab344148688278d104c19029243ed22688230de52a20204ad0ac5f77438e0258149dac38094adbec6701278e024b9b7c917d74cdd0a30748a1f2facf34416287daacd10521a209e344130640a490fb489a208c3794a4704812b42b17ddd0c485760eb8d86ae2ad215d2ad031a42b9e48572e9ed24687d304792a87dfab35482d8950fab2f554a456e9381d8d482cf290597462d22834e30e7d286351ac23301a11404db1f426b809b489a7e88c4bcf364298a0b574085459f122fe1a316b9284392303e85b1161ed8940dab587b49f68c6b0f67961ecc102e9347832281d630fa12864522d4c7bf8961ed8940dab587b49f68c6b0f67961ecc102e9347832281d630fa12864522d3d39b81ba858c54fab6ea148dd4279ba84c3750938a9f224f0a31389287d922872d1e380ccddf1613d560666ef25c5ba3033377780ccddd80233e7440c2c6cc242f14e8691439da89edd42c62a7d5b750a46ea13cdd4261ba849c54f912785189c494bbc9143968f180666ef8b09eab03337792e2dd18199bbbc0666eec0119f3a2061636612178a35b48a1ced44d0277b3c63ca55813bd9c8e03e8c09decde0277b361ce0c9ffa3910277b3337c92966522c008a19e0b6d89da8ab82db485cea8e0b6cf416d982fdb26d38645800c62e3a512924584bd6c5c405b13dab57101690c12d1c4059e880b2e638249b7d48b5ed8c6024a26948b10c2ec8030b1bc6c245581858dc914928c0c2c6de030b1b6239dc9813ad9a204773e611338a6e848b1ac7d7004e943c5afed58274a1c804b6c718274a1bc09d286c2cc7930333574413a50cc3f5314e789163f67849ba86c408a9eebdd4349ba867b750cc01153da2fc7e3177529f5122480432958d329103e8ee24006b3d1d946b98fd1d788d7489b7240aca240ffa5f79a79b144d55669e690d3ccf1a799734f32689aa44d3cc6195a408ea209ca1d8229af39857b13f4b56615e90c2bcf9857983f4b2268c90208882468721b8ed167ee2c149e561fb8a53f713c7ee25d49e489afc8c27f4a213483f02a15c30703e8483e84421c57f243e84811c57f2c22cd62530aac8b352e79191669e2b232231288e401735a78fa16c4587b6267faad61ed2ac3d9e587b30b0f64dcc148ff0261f4250c8a4529ea6712c3db133fd56b0f69561ecf2c3d98587b26e60a47f8130fa12864522936e9380d95d8a351ab3657486cae78d95cc3c89a3519136571a60c952352055c9e52c59ba562794a54f293c9e52613ca49b37491e344c37f4a16748a197f970616162fd2ead85852b0b09e616130c2c24dfa5c8b0b08c3474a3c54810544b0258ee7880b629fdeae202d2c4059e880b2f61b64607dc630125134a44872b0c422ddb15aa5568b769516ecf22dd9845bb26b54a478c284f1208c50e8303daac9f65899e7ab27d9484fb2789f64c4e5a999e79127d91a57a946c6914353929867f6c4cd75599fda533fb3c67f65d0e4c8c572666850bf2248f0fa46a59031552b9025901e9017b5118a0c0d0a0508929a2e912dfb62778eacb7ed216fd9e2dfb31690a6778e44b7ec6994a54d0150c45a971c6eb138dd4a71ba78e374c6fa29a4f69138dd1a7d094c6052a2314c5fdee2f58e07ac2af30996b6590bcdcf179b982f37267ac244bcdc6bc8412821e02468839953b141d956654e90ca9cf9953982dd5341d9225015f6104288741c6069669bac512e561a6ea534dd3c69ba633e14d12e489a6e8d3a24a5c02a16e535027db62679eac9f6d213ed9e27db3138ea6679e449f6c695ea51b1a450c8f456126cb19f66cdfc6b24d94a49b278bf9c88d02238ffb3b69e38afe5c8b5d8c8738226aab34f34869e678d3ccc1a799344d52269e6337c2034108790f012ba09cc8a58a09aab32294864527cc8a4c183a9a09a912b0afe0820c43a0e3cccb3b93609ae2b0ee4d29dc99e3b933077264d35c48ccba6143a5103a43a8158acf41813efb133d5564fbe909f7cf13ef989ab5333d5224fbe34af128d8d228646cf308c558a06b612c1ab23154a462a78b674887040c6a24101338696fdb13bc7565bf690b7ecf16fd982dfb26778e44a30c6193a54c8150c44bb7118ab140d6c258356462a948c54f16ce913f64818d448202670f3c7d0c422c3db170c156b0f69561ecf2c3d9770c122544a307cd288b9207d50e9345a801a8ed8c3b0ab6a3b4ad47679a8ecbc3b0915485187d09485e9192094a5b0d849276c575455a49da5493b3c92765d7544891708c19d4a1ce4619f43a091178836eb628bf6ac87452d46321b759e36eb2e6dd64d17ec89b758d390aa3082a343c0215f27449b62aedaaea6194bdad2224d9e449b30aeda44c2531202844120b010ec2f5172c7d1107d10c87a0051123b58ae78ac48ed4a91da7923b4bae7891404f185f294496907e09431700a05f7ac4f35d597dea42fbd3c5f7a60bef499e6b9123751a5d49474a914385cc185f36c5c39b0ba3d597cda52f9b3c5f365cf2ac88a8601050af225d01d8fedb069b7db1460f576d6ca404690dbecf1b7d9836fb268c1e44dbec69ada550e0d98717b9b17516c2dd7565ee694bdccf17b9973c77227ca902ba89780743fb82deb461eeb4ce671d927044d55669e690d3ccf1a799734f32689aa44d3cc67d8406820f9a1e026de7395d1b130970409f56636a90c6d4f98da9832753409f225814230903e48761d131d66852c10f3d61a14a534293c47166213d5cd0a49a1e791d2c4c2a84a1f74810042c1539d102dfb62778eacb7ed216fd9e2dfb312daa6778e44b7ec698725478150c3b9371110b15306c21fb564442948884f1110972c5d226b2910e0c304894411e9de507ac4d13d5941ea4283d3c507a60a0f499a2791e304d2ad4a36b48a190236c2b5162709eacad45295a89e2b512e709e4489d30cc294c1864510940ec82f8535215d8af04ab48574a90ae79215cba42b925e092309a9833e943a88c3268760f51790890d64829b17127056097daace9a5252b2f92dd9e3a693097da44d3d313828635205d90f03ec70af7c5c7e85c1338d5b7e329697a43b253c764a5cec949a671913b2518ea142c49030287a0b612ce4e06c56f5c106856193ea5327d3c620262f85f6cd4ee294906848993e8c32e4a1ae4813042e1362c30325b6282eeacc96d2192d9e325b304f1e4d5994905dc8966d8c3354a5f08fb02c17bf70ee5271ba16c6fe6be5265e525ee5257253d225d090e20c28889441ebede8866c5629d5a219a544333c88665d629c896fe8c2204a1f346e303a0734b68325b6282eeacc96d2192d9e325b304f1e4d5994905dc8966d8c3354a44748fb02c17bf70c2b8b62b46d85aa6acae2d295c59e2b8b2e713645611320c28a8185a912c851a535138989b180b15d3922891aa0f538c0909b388d386088502040181685d9ec4e26d59767a52ecf3c4786616195df794fe2948e26c897678c2b84a26948890413042e4d98920dcd71216157b9acbb9abd516b0684ae946a7252a442c24773530669285b1214412cc0893900f4eee98259ff62d9aaad39852ae7b22cff9f59ff308d664db354895e78c3f94a3a848b0e464ab77bb632196addeed2bbdd9e2ea5871e72eef764e432c8bbdd8c4ed4a423485c04c036bda72aa5626722acaa952c842fe252f1552982aa526672244aa946192a516ea4152a260e794e24405b1a485567ffa95203d244059e880b2f490a45d70c62b8a5322241ac21592863d29655b14f47040c75938566d2694da4cf1b4998f9d53bac5241ff226d2630de528711205150b85d3ec40d4658a01aab3519486a3278d464c10cd934035226a3230d852990204250ac6eae538be558ad436171cab2f954a5f2a78be54b9cc4917f24cbc0a4174815e44b203832f9c436379eeae710d2ce219e3ce5894a72f79ee462c9c6337252b3243c025862df941a8cb14035566a3290d464f1a8c9829b726b62a4806a44bd3461b0a522624084a160dd5a1617cab15a86c2e39565f2a94be54f17ca97398922fe49978145e102bc896407065ac686f901af771652702cf3564526908a4cf9149986ae532cf322bc142368db007624e9e165dbac0f3ad6090b2964da42edd3cf1cb1fc0ae79d644bb746115250c2a407830a2216871e9781e25b14e6156789694f12cf1e25974e6122717230a7d288dd1828128098a9207d1207d1187d1107d10908bd8dbca3f5898c36178cab28fd4a51fa78a3f4b9aa4915c04c880a1a0614744b249dbedde312a3360723aad8a997f3990afbcf15f7972bef26723a44948469b3a64b84102a1e85677739a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part20 {v : V} (h : Model v) (hb : inBox v box20) : False := by
  exact check_ok h [] (by simp) box20 cert20 hb (by decide +kernel) (by decide +kernel)

private def box21 : Box := packedBox 40911607219350721935000000000000000000000128251025285842500000 88301713000001010967053606605512890481012163203028000002600000
private def cert21 : Tree := (parseTree 62 0x1f4310848e2c02ca891c52528b193faffdcaf1061981d8572a12a46512471184ae9420c9032285c9c01140799ac04ca88c594e1ad21137a313d5f3a533c799a611848892489e668c3e84a1a44828c42e533d3e239d560965eb0e75529cea9f3605833152e73aa492cbc897848c3d14a3774830f42c16ca8b03c671362760a06aacf6cd21ed99f3db330a06a463c530499288e920f01ac2f9f4ade30d8aab8ab25614aa6c693e398de30cf3c6197748d22bbf63181d29399212690b0af11c950d658c4ab8311b62a41a52a6f46a90679520cba90a91b5a91548318b2094bc102b08c40085c11c411080a6c14e7d5956329d7da440533c80a65d014c929cf91405318236944cc90b205806639ce6036c4fa255980da4301b3c603660fa24897e08c3104a41648f002a171590c5255603454a4aa94ba851a8dd9f4d1e52552ebe245cda45495462a52508f24228a168ed7ed6980db13e8956603690c06cf180d983e89225f8230c4128b823c00a85c56439495580d15292aa52ea146a3767d34794954baf89173691525518a9494a0c908a285a3b5fb5eb51cc3c0b6e4a56492e462e43060280c204c0a4d8f705bd6e46e6bd8f653845fd8f58d8f52a2b51d8f4c21d4a122481cb42c4dcba80322161536dd060d6644295a017cc884c191092259722644230fa12886120d450b14a51908c48581feeac31214a62427cc1ecc290b9890923fdd22624230f51289f520d050b05bc6bc0b8d581289aec996a236f4aac4c92aac05c6a60b8d49af828971a8c43c4af20830642d03497ca3aad62988eaceab529d569f3aad2e755a49311c89d568c4934a4f9485e342b2c668a52ac5606f36acab15215629f2ac530558a4cde6c895628c3ec4a4d5486b542b10044495135619cedc5c6eacf9a52cb33212059e513530a26a4d20148a89a8c38a4a1bf4816842d0602dc72ac5626f36acab15215629f2ac530558a4cde6c895628c3ec4a4d5482cd42b1830a0c2ac5626f36acab15215629f2ac530558a4cde6c895628c3ec4aed082cd42b1830a0e4a1cd14ade7b8fad35de7b2de7af89eac5492bde7a97ad28de7a60eba50dba42483108a16a64e7901dafb14d2f5676be94ed7cf98e2c1a93973b5f249a5e44c08c61f425228241e0a1627dcce11234b12f575648d29091a4f1234972469245eae4491a4616b2514c24082a3291a161705d8299f6b043815867da94cfb4f91889886d5733ed24870244c1d461e9a51852417aa160a706c822eeb07d06e36e156524e9796d90aa0cf22ee9745dd268d024517746140250e72409821684685f393deb0ff16ead66a9c165a1e648076027bd2e4f7a4d46d449ef461d2a57c0417321680608851ed9b05035567b6690f6ccf9ed9985035232fe9827094474909c0d41b4f2d67a74c028964c91588c108a647c107a74616446743050281c20240b43e86f13fd5c2ba9b9171abfd594c9585170cc7faa9b4728ffaa613ea53e840b5a16272ddb01910b022495cdb0d4644294c884c191093a4c513221187d0957a1043a856a7da4046242c0ff7561890a531213e624260c48499fee913121187a894742904248562fb1da06976c09045739a351a5da55316034bb3069764eb5544d2ec620e25638411ca1601eacc515d1b138bb56574690ae8cfab45982ba326717644ae8c61b3a5210240bca158dbe96615d1b138bb56574690ae8cf95d1982ba326717644ae8c61b3a51c040bca158dbe9473240b1d896e446758c90294d48cfb240985f79228a66311c12b0421741ac14d9fa0cf0d89999b0e2e6e2d7f59720d6cdea94d554fb37a9866f526c1f6459bd4620f250c8246816afa3b769b16906e71e556dda6955f74fb769987f0322ba3e317e529599213f10acb2de9152856f2aa7966c499bd61e59a53cb33e796660f2cc9a774912fd9187d0943c690274856a0ecf845442c4db0d59510a52a213e54425ca88491b61912a211a6c6942848d7a05601fc9d048d2c4bd5d59234a424693c48d26091a4997ab912469185ac945309020a8c27685831bef185c6ec4f0555971ba42a9d3e39abc5c6e60b8dc99e0a912e3718734955c0c32085831327dc48e6c4bd855ebab2a61b212399e24732e48e648bd84892398d2ee4a1b44819d4648b42d2ff1d253b3d609a06b0ecf529d9e9f3b3d30832a6661649340c89cd38c3d04a2d74823242c15d72f045a760b51aad169d2936b9e45a5845a726b51a45169c60c32510024504466d3d9eb89031b04753566dba94db74f9b6e9836dd268ea6462e130781289011ac2b7952d1086d58956ee1bdcd756ecb56ebeca4b0216a7bdca356e982de9432890216844f28189cf92c444b6c4b2a55c3832c5eb2112d9e2ca92244b634b39286e920641191790acc4362948b75816a8acffa651746422dd3f812b045ba4cb5448916e8c3324a1a248c50627c42d10a64d04617130ff60962aacb1752b5932133d9e39c126962a44e70460b2250fd24585ba2b39d50b04c3756754290ab84fbf02f1d50984c3722fba982049436491200d61e21196444e44ebac4a5655918ba5275d3e5b3e449d746957a50c22409ca350003e041f42408f6d1779e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part21 {v : V} (h : Model v) (hb : inBox v box21) : False := by
  refine check_ok h [] ?_ box21 cert21 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box22 : Box := packedBox 40911607219351010967000000000000000000000128251025285842500000 88301713000001300000053606605512890481012163203028000002600000
private def cert22 : Tree := (parseTree 62 0x270c008b804a67091588e607a7060144d5c46703050282820380b475302e299b246c238c1e9b1821143e119b0c130a0b02b130c3d4bbd4a60c93d4307c286809c9e30182585245923461f581e9e1859119e0c140a04080902c029cf64e47707156be4765e475f0f19e5658e4753251f23c8e9848a942229034685899933805a8ac0eb65596a2a42d453caaba60b51499d6c912d45187329440c854362c41c5f2ec0f775617cba52f973e5f2e60be5c99eee912f97187909438c905768562d65a206256c30c5acc4ad298959f1a1931613062564cffac898958c3e84a1d5482d242c510fba241c5601a56838a950714faac09141c51886e9486e8504b78fda568e45b42c4bb855941ca42da13c689644b6846974a50d9240a023214215974f8a2d1eb893a2b04dab56777e9214178eefc9a6d5913bbf19ae142809140e5c14e981ec7bc9b1303d2a6079e62e1228902311952a30184250a404648a1104e75aa769ac49b7559da6a53b4d3c769a60d894d345c89da68c3e84a1c4482a142b4f79b6235b7628baaacd6dd21adb9e35b730622a68baa44d6dc61c5250be2150cdcb471c06b18536c380d4a69527c6c979237489c068c3984a39842927198ed311722b076253aeac939d215839e2ff722560e34aad285a5204f918fa50acbe47794e4158250fac39054a720a78e414c1a0a9a50f91390518782943669050e8562a62b607ebac1497d5a6f329ad1a4b285e3f5d26a4be44fd746090a50b6245044b2639d55b0b436c35bf56755690eaacf1d55984c452289a991a15300d4139d6d678fac68797c70c546b4a9654d36497c5ec545197c4c1374af4084206179422b140c4e34e2267872275d63566d7a6ac84eba788964893ae8d19d4a139462d642a3073dc52e3b607832b0b8ed2171d9e40a583c19225c7630bdd285d121a018c9d0ac44c4ac0eb6d80ee362465ab3adb491e6bc4b3e4d320c89d6d8ce80a13848a0add6472dfb60778eacb7ed216fd9e2dfb30778e458a933282846d1aa80a82fa892cfa1084256ada4dc2d823c6ab370b486e167b639611e3489b858c3884a2cd429175260e9bd7217371202b60c858f96ca46227a885448c4461484923243d030a1a228811480713afa07a2).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part22 {v : V} (h : Model v) (hb : inBox v box22) : False := by
  refine check_ok h [] ?_ box22 cert22 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box23 : Box := packedBox 78064607731930884542000000005512890163977088454226885632518783 88301708750601024356009327906891110327955102744328000002600000
private def cert23 : Tree := (parseTree 62 0xd8c538c2acb610a4c49550921062104e10345c280810280b0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part23 {v : V} (h : Model v) (hb : inBox v box23) : False := by
  refine check_ok h [] ?_ box23 cert23 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box24 : Box := packedBox 78064607731930884542009327905512890163977088454226885632518783 88301708750601024356018655806891110327955102744328000002600000
private def cert24 : Tree := (parseTree 62 0x589833968d160a95d8920290d88c5889bf0886055002634660865a245348485a3e7e3748314826a422681820140405a07819c6490ac6d6da89215292429e248530490a4cbde4892428c2df4a120410942b4d62ac02a89626e96acaa25215449e2a893055124cdd2c895448c3594a310415042b184e06e50c712179607142b0ae3d295c79e2b8f30571e4ce284895c78c36d4a15142b1884e7031a762634e94c69cf18d39831a726811644c69c61f4250c820b4215296512112).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part24 {v : V} (h : Model v) (hb : inBox v box24) : False := by
  exact check_ok h [] (by simp) box24 cert24 hb (by decide +kernel) (by decide +kernel)

private def box25 : Box := packedBox 73005707219350727218018655805512890000000082208326772732500000 88301708731450875787037311708269340155720102744328000002600000
private def cert25 : Tree := (parseTree 62 0x14660845a36547e4ac8485a3e8637463146269a225618221404100a05c51182d969e94c7128a121d0dd10c51099c089d86898500840381694f4208ba238aedb863a375cab568fb2c5630e8fac68fa9ef08e8fa6126a510840cda16a6b3b701648b02b8b5c546aa8b2452fe8b09648982c91275622592230fa1285c20a910b148b8108a37d81a90ac28df4a51be7ca37cc67c29bbba91a909128df186f69432a905088582d6baa19c0e242f2af381933817f381633814c85e48e7026931a51772450b1a18627e7b0202f5cc7cda7a8d89f9e96d07d3f3cc27e793316f226b9e3740130d71289823410f0a9cc9ed818a8ae2fcf5464f6948f550193d98327b27822264f6311b5286820aa50b01e6a5a8d7098bb96f092878fd60df08c0a05387722c6b6db9ac1a8ee452b33afa312f5b3ad9dc8983b9127a1ca32fc9a6b0944a112005c9bcf3418a2e18a2cb8a2bf1e0b78a2b18a2a6deca272a9c4329420a9022a8a32a8983269b488a2ac738dba069a914552dfeafe85ada28a98451527de2a36ae9a7d09454113805aa7922c4d516c48815748f353545a52f053e57a26daa2cbb5459331eb23c9a9ab769562ca3e104f86c0c60d613e1a527c33f38364f86609f0c9993a9125991a6c49570103408582d37ba0684ec48b6d59014a420293c3e2b640526080a4992f091ca04d2804a2de48b1728eec286b625dc6ac969d212d39f931b25a7304b4e4cbf24891cd8d3354a12542b16594ce27cd6246cea89f35293e69f30a3364f9a609f34989f28975c8f3634a1508fe02c02e0c66250362603eb4940d51281a5301f404a06609c54992818d3544a16842a05cefaa4e5d627f6e1630d6aca691594cf991f9b565330aca64cf55488c4a71b8a50a4a42482e85047b5a93886e4baddc4741b8c59b3add96e2d7fadd63add4886348f5ba611d25095a460028d7216a6295701368b03275584da2949b44f93689826d12664ea4538537a1930d392ba8207310b05a04540552189b9681155212a10f9c8dd20c5209ad889c06888558541eba0b0539e2c5bab85829ce514b0737c5829cd8160a734c6e988d1160a73300e89dcac3f310c7da1409e03c2ccc4c8e026c36064c6b09b0d293619f26c3304d864cc98c8a88a6f28261a6a576040e72160b3e8883c5384e7363c532bc52fbc52c3c529ce7288fca6ac9260a4a50aba40c2a28d7a268c95ff20e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part25 {v : V} (h : Model v) (hb : inBox v box25) : False := by
  exact check_ok h [] (by simp) box25 cert25 hb (by decide +kernel) (by decide +kernel)

private def box26 : Box := packedBox 73752307304650875787018655805512890000000087578726772732500166 88301708731451024356037311706891110155720102744328000002600000
private def cert26 : Tree := (parseTree 62 0x7d0b622a91b155a6c55234885e678957cdaa91975523269266465e134fa12a9520f189548d8aad3627c9a52c964239f3c4abe6d548cbaa91934933232f09a7d09569cd27c0605ac4de055edd32d2e3218169e2025b302d30605a4cea64894888d3c54a15342c194de0e329f6274a6b0ca7d2994f9e21c5b329f30653e4cf64c895938d3f64a14742b198b41087c963112d8fdce951c1921f24f1dcc9b87c92f0f924dd2f48f8d26b1da5589c52841edcb16106c4a86b3db94a7b72788484d9edc973db9265e064461134921286c5104e90b474ebeb5286d896aeaa4a1b4a943678c596d286cc250d935a23227e56357312877d12c6cc7c10ac658ea1b5151da56f242b193c5d066cac64c158c934af51274f1e6be94230858053dd4cf16ac4fb9d5bc5aa578b53c69f66de2d4c3c5a9367c723ada9ab149540e09d1696bcc464b284943890a8795872bc62bc4dbc445434402aca742c448b1d8d52b51163a522c73c458e608b1c9969a9122c7185729425e85499947c068d2c779da8c7b5298f69e31ed3063da4d039c895478d3e84a14342a51cfc622a89626e96acaa25215449e2a893055124cdd2c8a52a6fe8a61aa250b0a158bc3927175bb13cbb585d6e94badcf175b982eb7267976449f4469d4250972150bc507812).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part26 {v : V} (h : Model v) (hb : inBox v box26) : False := by
  exact check_ok h [] (by simp) box26 cert26 hb (by decide +kernel) (by decide +kernel)

private def box27 : Box := packedBox 73752307304650875787018655806891110000000087578726772732500166 88301708731451024356037311708269340155720102744328000002600000
private def cert27 : Tree := (parseTree 62 0xae1c54f15829c5aa593548b26a79c30cdac9a98593526334a2dc9a39e61294810b0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part27 {v : V} (h : Model v) (hb : inBox v box27) : False := by
  exact check_ok h [] (by simp) box27 cert27 hb (by decide +kernel) (by decide +kernel)

private def box28 : Box := packedBox 69558108731450873145018655805512890000000087314526772732500000 88301710243561024356037311706891110155720102744328000002600000
private def cert28 : Tree := (parseTree 62 0xfa16c4428763ba2e05cd6b8915b1639ad78a5233bafaf14985e29267c2245e5530fa129c82355146908f58d8ff3b816f8ae7be6b5d3148ccabeba626174c499eb6917814c3de4a7b080a02d4e37740a247629b82b8808d5e9132c401a4d1b5fa24730dbc2467b4c6377a5089241d826097eb341ffeb1f596e7c2c5ce6b3ffd4aa44be7ffa60ad1c89f468c2bb4a1a24418942c1deb18d417b604492b8c8db105ed295f2fa0bd98417b24511e4618d30a2928d3d2044d105450b47736cbdf19c286dadf1991f1979f1961f194e86d45f19304dd285b9205ad147491306afd410f04d895afb0303f5c2dadb274d6cee291bed799dc4c33b89344e722cee2310b129e4234050661cbb5581a0b698afac2ed54a46a27cbb54c32a29911692365f225daa30db128b0522b0109cd0b85abbcc09d2581731adf8069ad9658cb642acb404e92609d24992ba893a48c3114a1a081b142d07f3f4a4a7d0b622dabb12afd5d200d6f30ca984e91da97d6d5cc2dab933cfd23164987d09532104009aa707304b6aec4abf5748035bcc32a613a476a5f5b5730b6ae4cf3f48c59261f4254c8410026a7a44005100b14c3f5dfecd7aeecb0e22934997e8804c3615919eb518ddc94220907209829d5990184737882db45dc04c8c758611cdc9f86a7c308e6d80c239b4c206bad1024fc73213a45611a41132260df56c6012dafe31c56b891db0d9f55812dafca614e7c096d7d8c93522049cae6671a5378258e947668611cde20b6d177013231d618473727e1a9f0c239b60308e6d3081aeb44093f1cc84e9150769044c89837d5b1dd3f2c5bf3571526ace9f94a45f67fa7e4c4d0c91e1b3193b49468490f40963a4811e184737882db45dc04c8c758611cdc9f86a7c308e6d80c239b4c206bad1024fc73213a45611a43072260df56c202e429e2057167748edab05c85391e094f82e429b00b90a6981ee33a319e630fd4452e4241712160edfd42b743b134055d5c8d7260cab84e923e17dba1cc37439349cd22dd0e312e92ae4209c134004e79f353d8a79dae4fcb599a9e95012cfe6a79832eb253e0e47353c652f25153240a6a160c15c380adf27e214c9af701f5efd62b7c9f2019f23be2b7c9ec0adf27a61ca166881e70999d4a2288e8442dca260d2c558f608b183ad5cfc1a95b81526d0ff60898ec1127075a456de46610a56f040da21604c2d8507563be20d7d8f701a0a5d61d58ef201557dbe1d58eec07563ba614001e88137279939362bac9212811302c7992dcd3939824a36c0c0f56128da5251b3f344b11d6af270a72aaa4607a44946c69872516aa47482131a170ab48b806).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part28 {v : V} (h : Model v) (hb : inBox v box28) : False := by
  exact check_ok h [] (by simp) box28 cert28 hb (by decide +kernel) (by decide +kernel)

private def box29 : Box := packedBox 72609507766140802872018655805512890155720085544426772732500000 88301708835390990464033568406891110304573102744328000002600000
private def cert29 : Tree := (parseTree 62 0x3e85b112cdd8b0e3ac4b374a966e792cdcba59b9261c722966e30fa1287822951e8c892cdd8a59ba54b373c966e5d2cdc930e3914b37187d0943c1129cbf6407c12c542955954fa59b5643e093c7c125cf82492852913e0918672954343439c86b6c55e45621ada5435b3c86b65d0d6c92bc891435b1870094361143425e6093aac57fed5a4eaa549d53c93aa5d27549affd9149d51839a944d49038a8a880980c8cace9b26c593655a6c9a54d933c9b2661364c9326c914d93183ca94512903b88a8e0980e95956e05ac5c0b52b8169e702d2ee05a4a47548b8168c5d34a2d0891393be89b271c9b6b9b2659b25e9b25861a5339852c9b519b24c1734a19c481714520644d1ad31a4702d6323aaaedd1956515238169e702d2ee05a4a47548b8168c1eb4a3a348b1dc18e535e7628c26acd79d21af39e35e72e6bce49184c89af38c2cd4a3b948a1a1974c36db625ff6acdb6d29b6d9e36db2e6db6491d3c89b6d8cf00a1e944a1c32acd5b1063104b103d10311027562310181c15053aac825056c4a0ad294159e282b318d8a6f52a4686e44a0ac617fa5080474815a64e7401d05b14b7556741690e82cf1d05973a0b2496ea44e82c6174250e0250bf3e771a2eb1345d4a68ba78d174c1032939fd5244132268ba30fa12854204c10ad478a408eeed826d3abb1b65258548777678eeecb9ddd934da722777632d42861d204ad170c0f42392f1cd65c4c3d58242dab37a9486f527cdea4c1bd492485b226f523314286e92049116680f42789bad0d6d8abc8ac435b4a86b6790d6cba1ad9257912286b630e01286c2285ea3b422c1c2d2dae2c1949bd7d9057a2c1622c14ed2d462c130561285ed205e91476d13468a3890841d89577ab210748420e78841cc51ba9b26291577912107184ee9461091631338d84a1ac4c5db0a7ed59286a5250d3c605644943460f6a240efdab6a6).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part29 {v : V} (h : Model v) (hb : inBox v box29) : False := by
  exact check_ok h [] (by simp) box29 cert29 hb (by decide +kernel) (by decide +kernel)

private def box30 : Box := packedBox 72926608835390883539018655805766270155720088353927476252547625 88301709553500965261030840406891110209182102744328000002600000
private def cert30 : Tree := (parseTree 62 0xfa1b44).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part30 {v : V} (h : Model v) (hb : inBox v box30) : False := by
  exact check_ok h [] (by simp) box30 cert30 hb (by decide +kernel) (by decide +kernel)

private def box31 : Box := packedBox 76215607312540741377018655806891110155720082455626772732511908 88301708433490848411032367008269340289821102744328000002600000
private def cert31 : Tree := (parseTree 62 0x17a60ae5c325aaa4ad04812437a317a26d6221e1540de369162d907856c6d25b9b19a8f0ad2d29afd6dad9e15983c2b27a5aa3522986ba9412111605a9bd6180fd2e0345b434d8fd2caf76befd2b0fd2a745ca2fd29829e942d8903048a3a689a32c36084f22c4cdbd593c8a527913e4f22609e44999b7913de4dfea4c3504a10a42b16d964eee97126c557dd2c9dd2bddd2b0bfaa71d8a44d8a47ba53096528bc922c5e29030a98d89b8cac2a634a54c67ca98cc1531933719228489a443630e35284710ac5f6bec1241d8f5c36b10b52483a5a745fefe5b490730920e4c89648cc7269f4253581629e8cb12bf0b035275b412d8afc294c71815f84c2bf0933d0522afc230d7d29ac224c14901341cbca1d68658dd2b5d6132a249a45a193e663e6d6864c2d0c93401723d21e7489426490a60ba114fcd6e242c499bd7382b53890a52dd73e4f3e6dc484bb8909238032253ce357612ac5a202a129c53d25ccce3ccccbcccbf7d0b04fcafccca64ade47999309852b5422941461d0b1338a100951d8983bab2547484a8e78951cc3b229da029183b912547185d89475c91fa0582d90f984c72c4c6bd5939b290a8a4ed95f4425e2639304c724cc6bc8931c8c3284a12c42c16a3ace289f60699eb0a27d2fe4afa43af144f98289f26699e44a27c61ada539040bea160bcdd2817a7b12303545e9e949314faa32f17a7982f4f267b0244bd3c61f4251d840b9a1628e688178e38e9eb824daac38b34a716678e2ccb9c599349b522716634569286492074117021a389ccb1d8ba3b818aaac23995682aa950554fa0aa98415524a9da45055460c8a511fa40dea2e84b1a95bef3851d363ef32b0eaf8e0af3ef2c3ef29d1d28bef260a6a50b4a40c1a28e8a268ca660222).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part31 {v : V} (h : Model v) (hb : inBox v box31) : False := by
  refine check_ok h [] ?_ box31 cert31 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box32 : Box := packedBox 76215607312540848411018655806891110155720082455626772732511908 88301708433490955445032367008269340289821102744328000002600000
private def cert32 : Tree := (parseTree 62 0x46ada366b6429eb8a5feb0642c567949664bc61127159e4bab3c933151238818746948a0589c5e440647ac5d39c29fdb103652a06c9e23c93681b25d03649184291c50c24c4a1ad4413042d1bd222d280d62681eaca035214069e211d306eeae501a4cd03c894068c34e4a1f0415942c16951ae289f60699eb0a27d2944f9e219730708ae513e4cd33c8944f8c35b4a17d42b17a025061671524f602aad8bcf692f1578bacce1ce2daf3d975e7b266dd244fa128f00b150d2b09619c7361c089a55125ea424bd3c5ce26c92f4c11569310852a9112d6d1e628943ee85a0a0474c868ac11345621a2a440d5c43452e868a4d33ac89a8b8d19a4a1bb45a084f48750e3600458cb8d6a1c691438cf1a1e9b50e330a1c64cd3ac8ae22716f2506026035b0c5d40ab1b296ca8154b502a795534e540a9787cf26408e49ae7c8cb426bd8a558b40c441f42208cf21b24731b13201591cc696398cf262e9b8e632f1cc649b2f489d22629aa5162a158f2c5f2ad).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part32 {v : V} (h : Model v) (hb : inBox v box32) : False := by
  refine check_ok h [] ?_ box32 cert32 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box33 : Box := packedBox 48113407219350721935000000005512890000000072679625111502500000 88301710243561024356037311711025790327955132677628000002600000
private def cert33 : Tree := (parseTree 62 0x339843174314c3123210c30c2e0943060a0500840781597060b45c42597048363f7030f623301820140810080567043837bb711c35f04328ebaff042c70429497a8f042611ba57d040d8a16269f0801ac7b02ae6e394b586b1e94b0b4f9ac7972395247d4e44d63c61dda5187a419da160b344d82654b02ad55b7e2d9930ca66f691c47932a4c26549338d522995230ae129bc2300db6d1c866581590ad209f53e78ca320c85566808664c10cc9347112199185ce94201036485a0de2b14e072c493dd71e71ab7039485f1679c0e4bb0ec915d9f1899e946e4907868564ab71ca50b6c4d1d55942da4285b3e50b660a16c99a3a91281d186f2948ac903628562ec6418a9d2c095857268b63b2b5aa74a59c05f54e92e7b9a4503cc61ab25145a158f4ac56942db134755650b690a16cf942d98285b2668ea44a07461bca537040d8a158bb190727b5b023f75d48ad89ed6960fd7d3dacb9c3f913b01186109473e904948563cb4d1e94ab21b4e08716f76e2386be08651d75fe0858e085292f51e084c2374afa081b142c4cd7360fba7025ed5ba32d5552caa22c8474683ee95fee94c5f147ee930bd12960208b50b416cf128a6e581b1eac29b94a53727ca6e4b94a092363d22537230d2128a1520b910ac57d40c0babd89e57ab2eaf485d5e78babcbd34291e57912eaf185f2947ee909a28564c2760a7edec3e41b5d61b1969acfdbd22172f1fb7973f6f2666ae44fdbc6106a566043d01682b4cd3963e86e13fb1c48b9bbaedaffb196ff17ffb15ffb148874c8df4a610d250e3a40e721627263601d98b140d6e36c356766294b234f9d9897fb3523edd22766230fa128d3520d6d0b14039f889b4d811f4ae2055554bacb216c9a12c04da65c9b4c98e52893698c3a54a82082af42d067dc8a31556029cdc6dc6b0c5552964f9f31552e62aa48e5fc8962c8c3a34a2e44832e42c18d9cd0455b62aaaead156d2a2ad9f455b2e892a49555c8a2ad8c5744a5ae4864c42b22b336537a56288eeacde952498f9b3f9e37a5306f4a4911dc89bd28c4644a5684835b42c195070c37a56288eeacde952498f9b3f9e37a5306f4a4911dc89bd28c4644a1804835b42c195070e4de3604412ba7d9b1378d2c192fa6f1974de3246bee4609530bf128e39209090b07c6453cde958223bab37a549263e6cfe78de94c1bd2924477226f4a31191295a121d0d0b05ab4aa518ed86d53765e35a6a329e4aa4a6d5e463b2e8c764cd3348a31d8c2b04a12248f302d0508c2753480300bdeb8d0835bdeb2bdeaf948c3ca2bbdea950828bdea609ca50a9240bb21157a06a74740114dcb0363d58537294a6e4f94dc972941246c7a44a6e461a425142a417221589daa781024b129f9564092908124f90249720492453f24481246984251dc2427e21594322e29c28b049355670a290e144f1c28974b2532eed24926a44e144657050f0a4584b7973928230aa2d8329832483180c137712830c170a05081202b1acc2e4b638a6389238619c4e383058280420300a8deb70b226e7836a1f065bfb6459161deb58deb5239f51deb4c2324a79081b642d4e251602d35604e16bbe0da8b4d52dc7b0969a982d3526804a25a6a30fa128e82082d0b14d9bc09332d8157dadbe56cbaa65357748c23e999661332c99c6d914ccb1857694cc1180fc2cce59d6c0c9b56fb5351675a52c4d4259d660b3ac99fda896758c3e24a3a0823a42c03347ca4acb611aedc7122b12b2d295ed9f4acb3095964928fc89b3d8c4dc4a2eb4838d42c15700f0599f6240f2b8a7455accfa420cb3eb33e5d667c9252491599f1884a94582906b885847f0c8a4426c4b13559109a422133e442660884c99626912213185e494758902528562eb1958df0ac0d62572073636f35b7c2a58eb5f6f8530df0a492d848b7c28c4d24a2dd42c1e4378d6b371b6f702f2556488a909114f9222982445265e4a4491146191250bea158b9267733cab032a75d22ad8cf2a95de57d9e54c33ca9244d123df2988ca9473a905288583c08c9ea4ab21b4deb70b226e7836a1f065bfb6459161deb58deb5239f51deb4c2324a79081b642d4c8f620dd47023f55bba8d424ccb95ac847ea837515f7514f75130b552a50209850b001828a8c5f5813cbaed5b6a372652a99493cac262fa60c5f493382898be8c3e84ad60830a42d50837a229b9606c7ab0a6e5294dc9f29b92e537248d8f4894bc8c3484a22d482f042b143e9f0248f625f0eac923d212479f248f2e484e48be1c892478c2e04a3a7484de42b26819a52c08692e61945b2e52fe492e272e1838140e1034054536b8536b7536b51d932b5db23e930d36ac536a9b83269b3a6111a52d040e2a16a7599d02649b14c935c9926a9324d29cb6a14c9330992649324c64f9a5154a449e2158017d031675b02ceb5c59d6a9fd9979f99086bd09675982ceb27e429aea8989349584107a085a089da944c46c0988d71311aa6c365c4e64e4d612623304c464f365358e130fa12a9420cf50b5511be08a65581b07ac29954a532a7db860a2e4b94ca92360f22532a30d2128a0520d190b050fb7c10cf58a19eae433d54867a90c9b50a19e98433d26867a35ef528961220810ac8fcc294fa128fa120fa108c5d8f830fa128fa121f4108c6266ea4fa128fa10885d8f83928501126f42e2bbedc72ad4f42ca54ac2f42b0f42a6494a2f42982de94ac10214844f281a9e76dc4532ac0d83d614caa529953edc3051725ca65491b0791299518690945029068c8582774e61dfae24deeafbf593bf57fbf55fbf5489bdc8f7ea6968a51ba24274215938ad328e0b62f95f01c684dadf0195f017c2c61ed55df014a84d45f01304e528549205d908abd035396ed88fa120fa10887caaa3cfa10847caaa34a5fd81af8ac20774a908c852fe7c7860a50cb94bf9235f12252fe30d1928b0920d150b44b71e40fa108467d5f24b0d9b691aad90605ec3611b6a99975c590b87d0c16cc0bcc181792d9e51215f1852a955611760a2a685c9c9a38092c6c0a5ed6be95911ba5272d48be4b692c661258c91504913459187d09420a902408a3fe85ca7c4c849ae2c0dea5688cb5a6b8a4a84604d71309ae24cb40c8a6b88c3314a7e084c057b049a02e064c5672f0f60690da6322b0bc3d291b99f2f0f2e5e1e48da74897878c3844a33848142442bb42d17180303559626822b6d85a4d56521361a121513140aae6ab24a29544d564609a250c622e0d70608df73896ecb02bf95acd2d68b6a9502d8116d4ba2da922ea7228b6a30a192883d105710b468445b50675815f0ad3d56c419d4ac04c0833a5d0674914b591419d1845c946e8903828822a85a33a2b1e4c2ec0c6156930ba9261748630a80985cbd3b29c4aa9130b8c3494a8a0873056a0427f42e06b5c4a387b6092daaca4994cd5d21c3d9f24c5833e52e70f64925b489c3d8cfd0a2264817845d095b0cbb6f7187bf60b34eb594bd29cb7a4d725b9e9d2f3d3a49669c8b7838c68f4a2b05c1ac05282a8f606ea6acaa3d215479e2a8f3044924d08d48dd4c895478c3cd4a4b54842a453b0465942e1fc06e9aa470dd56baa464aa45eaa4588925321152dd551aa44c1e74a25b48215452114413842e17ca024749b62885ab7dedadd26d210130c21ac320a97749b24a6d245d26c626fa510424162a168dcdc92b57930662d81297e24851bb518b513130a0a02909d2d844fb6add3513a5a436e5ff61e90d5b274b304e964df7944e89349dd2a2821cc145c508f4e4b7003e4561b54db228d47c8a915bd7c6157b9616cf914c1f2293c77515c24d3e84adb08b605249423d4f26b088f9d8ab33815e8a92eb3485d6678ec4cd9759982eb327a22273a6390b12ba0215414bd10b8098da98bf3d85d1693ddac2fcf4a5a767d66d6cbf3cb97e793317b23bf69a7f694698902448865e85c2dd08e1896e3d96e166cdaae8d46c5695d017ef196cd8acb9b1592c3a516424d2e24a1bd4426142e1aa6acd429361a42db888d485269683d7c921cda149974293277c2a3f41a74a947089029c8851085c34e259ffc2e05296b7f85abf8594a52d07f0abff0a9ff0a69b2254a0461828b0216e216837469578538a05ab07e76b5ec748bd8e78f2dcdaf63985ec7267d02459453923d28759204691485d0b82b439ad762d8c0cb81572ad6e26a6dbb4a43b27cb614db6dd976dbb246c7e47a69358292a442046d0b866e60a0ac9d81c0cab2b2748c1cbff0abc564e60ac9c99c0c912b27187e8949be908a48a0a08d7a85c3f7ee93592e1c0cd7592c860ebef84bd592b1592a7c0ca3592983f4944e0904528a3ec882d485c2f997c8d062c7935b6499ada0c521aca9e259d36d0625da0c49229d9125a71ac7c9469490a8a85a3be6ccac42415c399871c796b998659985f9985799852c79514e64d4b24c1a54a1e54818f45110424342e4cfe7c0252b6060a2b094ad2febaf95f2f129597252b2460a245fb136aa530c9128c492048510b2d0b85816b4095ad81851ab24b3484ad67895acc12b59330a3224ad630dc92911520f45158290b081f65a65d9c3131ae5d9904097e1d17a5d9625d94f131465d9306f928895207b9147b9104510b85dc4510559c4b4b581f1aab2fd94a5fb278bf64bfffa9bf6a91f1a912fd91bf214332902d28ba120ae4e587b1b824b47cd6cc9b971bfc6b9b9659b95f9b9579b952bfc514f74d4c24c1ab4a1dd4818845100423d42e4e5a2e02d99627066acb665296cc9f2d992e5b3248e0cc8dd2a6d93a61f42522f2406828f6221bda1727f1b611798b13a2b565e6290bcc4f1798982f3124745644a93469392622725295a40f3229b6a168b9fb661798b13a2b565e6290bcc4f1798982f3124745644a934693926227250a1a40f3229b6a168b9fb6715f6b136235857da94afb4f95f6976e353f13523623229409a455a30f0d28e59205d510c850b8623a740d8458a151ab36114a56967d58d7bf4d62cd55cd8449a151913611189f694b0c909368ae6685c3b3d99377ee1cf4d777ecb77ebeaf4b0c8aaf77ea7cf4a377e98454944ce904ae8a342882ea85c31c4ec85b96c4e1c5596e5a52dcb3e5b965cb72c91c3891bb24db344c3ec4a4634856d42c1d491c532e9627d82accba5299749e32e92e65d24cfb04899748d1844a2084812a459c043502d082a0674b486db8b60b8c6435b60b2b60afb60abb60a9464289c12699fa6094250aaa408ca286020cba1160201e9d87bc4494ec0be9d61253a524a73e494e5f5c4c8be4917d3918ba4d99a4c3244a2fd4810d442c542e13f50f0612707e46b61264751f59d5e61258612537e4516124c11d4a1604813d451ee44d1690e441c46ade366ba44e18dd5b87fab6e23b5531328f2327fab0e23ac623a9e23a6122a5108420028d1a1727a0d70086389416b036f35a548aa88f0529a1321b79a12a4530548a4ca91461f4251c0436829692172aa7a0137b38810aa5e005b2f76811891d40462472016cbdc2046246c011891a6046246619ee8a36a482d645256d05a2f4e4d880e6c50f35855f5ad843f55087e96afad0c21f985e77264b924a10fc65d9a5141a246b2168caee06932bb102356bc00d0aced028213a80a084e40342b3840a084d80282134c0a084cc3b57145dc8b200855a60b45dcacb959fd83838ad567f54acfe95c1c50ab3f9895a5343cb24acfe31c3d28d4120729117310b46491fbc49dc4b05d81e27ad2e63544e7a94e4d90f13d09731982e63265cc63112528f821e014c610b81623bab34fd8010ad3db9a7ea7019d2b3632010ad3c39a7e6334fc9e69f8c25f11465e903ec89b6085a2f039e0ce92c619156b3a4aa6749490c8a859d24c19f493336124ce92323592a3020b7115ba50b465f364603958c3ccb002afafb40843eea0210fb940abebe10210fb62f3b49a5c9920210fb30bb3c508fa26e22168e4fc74715ab0024d6fb78ad54f15aa4024d6f878ad4c715a93e2b51853ce295112114514709109834168fb3ef4b8adb0935b5ae2b6a5c56d249ada1715b30e2b64dc56c653d25151241142296aa23c7a168bfbb12530ab1327d600466276ec48aab72f4a42c29008cc4e1d89131b1224f6244614038a12148e7142d19cb4459a1716cb5614cb6b5ffdd53ffba5a65b42ffee61ffdc93ffb8cdf84a2a64834145c7f42d05289a6e2b560049adf6f15aa9e2b548049adf0f15a98e2b527c56a30885c50ae2434828e12259b21683b3713bd02358530882e852a79250d2485188513850d1d0a050806051602d2925e1114d4a14d4814d4529b4244c69de06a6716066e5366a6a6653e4616a6586a653d0116a64d16b4a5e08450531041134227d403d3c9218888cd8163aac22334a44667e5f161e755efc4c82dc9163a9122331a6629461a902d6885fa85c2864761f415f411f40a3e88882d83fc8b0427cfa128fa12062d115cd0940559518b05b17cac2ae2fd0d6c2ac8c2abec2aaec2aa4fd0a2c0a9a2018240942c6902248a620834e84590807a73f4712eeb83d035aeeb21b0fad3af2eeac2eea9bd028aeea608a250a9a4099228fca268b348c21f4240fa220fa2118d870578fa220fa2110d87056fe7b8148dacfcf64fcf5f13558e9a5710753ec852291b23f9e9a5ec94602902b4885c485c25c70e05a80c164b80cb404a428965c928062804d68468030342804200413409c2333c86dbc81c7c8197c817bc81618e54e399489d4c8f902612fa55c045e028c4a162654240744b8f11381933acc116b39574a72ae78e55cb9cab934a892272ae345a52862d2070d1742360e9c9c9d8d5a38275cab3c014a8e48791e7cf23cc1e47924eb922791e305f528851205e91742782b2ca9a581b91ac2a694a54d278a9a4c45d29e3d291b91912a69186a694aa102f48582e84b20ffce14c6d8ffcca60ebe9eebcffcb0ffca74c6a2ffc982a29429a903128a38089a3253b0858cde55738e16093e2ace38521c709e38e12e2a0a66c864927c489c708dfe0a2274815c458904d09506273a696097daace9a521d349f18f58374b2e74d2492fb489d348c1064a23648166451904d0a448ab292b606b06b0a4ad294959e292b2e525648d60c894958c2f14a2cb481134423d42c15e0370760709976b760642595f5075e7605876053997517604c1374a1844814f4520444d19199e4ee07126af57dc0c9dc0bddc0b1dc0a44d5e450b536ad13095528bc122c5a800b07d1107d108874a1ab49e45899b7ab2791484f22789e44c42929dbb2919b791279118634943e082568582ca1d9c7d0903e8883e88463a50d5e881f5bd96257daba4c1ad6f6523beafadec985bd9247c9a456f6461f4250a2246e82626dfa901971b08a66ed2f6c32e34b49cbc65c65ccb8c915d59132e319be1466e902be8983a4f59eb7b2c4afb5749835adeca477d5f5bd930b7b248f9348adec8c3e84a14448dd04c53d9d228f69627eaeb8a3155c7b4a420953f1ed25e3da49340d918f6918b22943389022c899607a2331cd0c7bec0cf7d72a235b1efa448d5e63df30c7be4cf99c8b1ef8c3ce4a14a489904c06623c73191622f4dc734aacc645216329f319130632248f264898c88c3134815b4413843c096968b44e760b322b1139d2a2739e44e72e89ce4966448a2738c26b4a242489f04b16416503e8483e84421af6a643e84811af6a6c2b6562bbae0d90dc50eeacdc7d2fd8af1b8f97371f246c0e44dc7c678850ea2260eba8d6a906cd7b5372faf627bfaacbebd217d79e2faf2e5f5e4cf7f4897d78d300a12848e8041c043c094b7a7e75718c7703c6b565cf690b9ecf973d982e7b2478d644b9ec679042d820f421e051f445a14bb0569158852e950a5cf214b97429724ad22450a5c612ca510da4438258b144f80fa220fa2190d0d942109fb12b3756427e9084fcf109f98213f24566e452a936fd53098128c3922c6201c3093dd8ac1b61283ab24f74a49ee7893dcb927b92300f2249ee30c4207ad12c78e8034eb358a638abdb265fb4643acd3c759a5ceb3492638913acd1861c9542f6699c49eec560db0941d5927ba524f73c49ee5c93dc918079124f718832903d68963c7401e88a83d743545628a7eacd51521aa29e35452e6a8a4d14fc89aa28d1084a22748cc0510f444b03d09678472e716078c2acb9c5217389f2e71305ce248f184897388c640a15f48aa050e04d603d0a8432b297b606bd6b0a5ed294bd9e71958da3570e13295f246bd644a5ec616ca5148a47302100a170acc488774389361abee864ee85eee8589d8535105226c323dd0984a2945e49162d3a2184786c5509b08fe5591e1a523c33c5cfa448f0c60f040eda248f22c0693c8b1336f564f22909e44f13c898d10536b852336f224f2230c4d2884104990b059260388f0d8aa13611fcab23c34a478678b9f4891e18c406481db4491e4580f3cfa60f45cee52fa48b242fa30fa260822fa182a14041004081c05a02e541eba11b3b02e055846ce948d9cfbe82c4f12bbcf29d0aa917029123671a6029459491d2084d285c2a747607d0907d0884354ae487d0902354ae58381303ca83d74d947145c6ad9464d945ed9458d9453234f2271a9b40e984a095120a33085898991804f22c4cdbd593c8a427913c4f22609e44999b79152c4de9b4c35e4a040418e42c164ac2e26c36064c6b09b0d213619e26c3304d864cc98c8a88a6f28261a6a50e72158b40f381f42208d5d0b21202cd5d0b62419605ddab090652920c9f24193048324cbbb4891c68d450c3574ab8081d042c16479300a2c47c034e63eb0a2c479028b11df0a2c476028b11d30d398f442814bcd9c64cf11114049f6640100438a06294e26cc8b4320a354ae5c8d7d816fdac235f4a46be7df79627415deb14e80d48b7ec891af8d3014a2c348e30426842e1530d7067f708726b67f6467f5f67f5867f53872516674d190c1344a17a48148451f844d191458414130241b90384a1b5b90321102fa802f3902c39029ca1a8b9026096250bc240a1228fa2268c8675212adb03091584ab694956cf92ad97a455386852309122a0a9bb50985e29454e91740848485c29b5ca069eec5136d59a7ba434f73c69ee5cd3dc9a26d9134f71a2029443c918a0a22688b807a130244e38fa1b4409319730542e082d022ca024a018a0125c11a00c0e0ab0a83d74cab713e4702b0f5a423ea4847d21587a0211f30423e4c847c69892558044b020dca16801d43511a7b02de758469e948d3cfc1c2c4b7abc02a9cd0a916f391234f1a6049459690276884de85c2a768607d0907d08843568d087d09023568d18488d5b46cd6c83121614b0da958d462429190d7a9616cc484c189093b3e516434c2964a15242c4ef2fe06531497361f42dae1ed4947a925d97be856d28f4c251e9321fb232ec987d094300823485ca9c21857e63671ec14e2d6eb1355a86a421413e81426ed434c5a86925735228572324c128a0108710b85e177a17cc56725814e2ad6b16a5a87490a0be40a26d6a1cc2d43922b9b2242ba312612882110c090b86fa56b6b0c6b59d8275cadc126aaebf4846f678fd54dd75f98aebf24aa4244fad46465a52dda168e5f66293c8b1336f564f22909e44f13c89827912666de449e4461b1a528020d0a158b367e713e2b033b3584f8a949f14f13e29827c5266766449f1461b3a503820d1a158b52f387b189051b0229154452291bb97e96578b3bcd914898229126523e3c7a138c39288a90b416776993e95818f6ad4006c39b6b4fa5488aec29f4a613e9499ace914fa5185d2942a0980d4e50e210e24adec0c7b56927eaa277f4861aa849dfcc13bf93b511277f186c294ce083fa85a0a27394a40700c16c5f523bd62477a948ef4f11de9823bd265cea448ef4616825138208c215266eff016ccb12397545b3294b664f96cc982d9926768e44b2746bf061f42515820a9216290633113c3b13361564f0e909e1cf93c39827872666c2449aac6b6861b1a524820a4a160bcc49713ddb033a7584f76949eecf93dd9827bb26674e449b7c6b7061b3a50a5a158be9668122a0f5d35b9c6a01ab4859534935b97b5b9635b94c8bb48a0726cb0261262564020ce216a6299f013c8b1336f564f22909e44f13c89827912666de457e53773930d8d2978106550b0592dc389a3d8190fac268f4a4d1e789a3cc134793321f22ba69bae89869a9422083188582d05f607d088235fcf8848b0c564c2b4b474a99ca614961462144e14305828240ac35fcf98904581771ac24114a48227c9044c1208932ee322470e351830d5d284c205fd0b05948bc031ab468e4696c0b785611a5a5234b3f07eb12ccaf01aa7330a45bc2448d2c6981251642409c22137a170a9b5f83413843b35b41323412fb412c34129c3b28b34a68c8609a250bc240a42290a2268c8daf261ab8fef35e1ab261aafe1aac61aa9fef28e1aa6921a5160a450b5d1961153b12d0d56454e908a9cf91539822a7265a1a4488846a18619aa521020afa160b130471204316c30922d702a5b251524922170187013700d150a01040c02d0280893675708656b675646755f67558675538655165d4d180c1324a178481464521444d191832422956059eab08a552914a9fa87586c357a55536f5522cf522452a34c1128afd204c1109ed0b8541fec3085c7f11af085930857f085630854ff11470853490128b092285adf9b0898d8965aab22634844c67c898cc1131932cb52243c6350030cbd2908105750b05886eb8905b17cade0e120ad6de0c8300beae0bcde0b0de0a720aa2de09823e942d4902748a3f489a31cc9484466c0b1dd61119a522333f46ab0dcaaf408a6e2ca458ee4488cc697d25147a470821222170a335d866d3890b5abcda64cda5fcda58cda53216b239b49a4c4945dc9142c62c983a24c18cb918a61c904c798c731c631c4c4c30482804201c0b0f027124c557e04cbe04bc902b1502ae4b8a794ca4498a47c09308b1289092388106f10b93941c80d7c58a108ab35f14a6be27a05d609704ba1f2996ba924211226be230fa12903d2065d10c750b93f7b888a885819ccac2a214a544279ae9639555cee54c8abc919cc912a2118620945c891f6084d885c32510e0f80e32fcd6f80c82e8bec98bcf80b0f80a72fca2f809829a943049028e8a40689a358ca0856e2c4d4d5595b8a44135f234b3c56e260adc499a9a912b711874e948769037885834c369856e2c4d4d5595b8a44135f234b3c56e260adc499a9a912b711874e94a61037885834c369c85fac548355a17ea442fd3c85fa5d0bf49a9069142fd183729453c90780a2008980bfd44e75ecc1ecb824a9c8a5ec919085ec61ec4dec30542804200410300b40b62f972f1c7e65af2f1972f17ddd9615195dd494d5ad4be65472f1348d92892520419106c90b93560202085c67d5ae085960857d30d60d795d2b14cdd54a7d546085345a9285d5229c10455089f900f4eec162758718fe6b758647585f75858758538fe517404d180c15c4a1a0481414522e44d1a0f02426a9625eb2b09aa5293549ff4f5840557f185343c522f59224d5234de128ba5205191099d0b85e0ad408d5d895a4ab23574846ae7c8d5cc11ab932b492245c634e830d152864104f50b062fac38868d8949aab21a34843467c868cc10d193293522426a34dc30c7528ee1204590b0636e230d51b4323048e352ad7048cb048be8e4b0762ae8b6a6792a552aa30489a2d094302915a0823284500807a6fab2133c3843435b3c3233c2fb3c2c33c29c3428b33268886099250bca40aaa28fb2268c03a0210b1b02b675842c694858cfd042c354abceca9b6ca915b39121631a5d0944e691a00846c85c24a68e038c9e36478d719d16b78d6578d5f387584055737c53410529d15178d4d1624a17a48ab0412342286403d36f7a09761c1e65ad761907c7d6e979761617614de65457613044928549204c5147d91345977593f61c0a4cd67ec32fec2fc1d2c3cf2bc11a9bdaa9149991fd84d2f34a27348cf0426042e119abf01c7d6b9938938c98b5b8932b892fa4c2c13d2bdb89b2da9498a8b89268af250ba24548209621145201e9aed405e5ee04ef6b3cbd97cbd7eb35611895c9e54f2d9489dec8f97a697ea5131245f82140a1708535e82e5383c3b5ae5320c0fad9af2e52c2e529bc3a8ae526087a50a724097a28f92268b1c2e20e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part33 {v : V} (h : Model v) (hb : inBox v box33) : False := by
  refine check_ok h [box23, box24, box25, box26, box27, box28, box29, box30, box31, box32] ?_ box33 cert33 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part23 h
  · exact part24 h
  · exact part25 h
  · exact part26 h
  · exact part27 h
  · exact part28 h
  · exact part29 h
  · exact part30 h
  · exact part31 h
  · exact part32 h

private def box34 : Box := packedBox 48113407219350721935000000005512890327955072679625111502500000 88301710243561024356037311711025790655911132677628000002600000
private def cert34 : Tree := (parseTree 62 0x11661c85ae2531e495e315e262614120501773b0ab76db886b24e54aa04c88febe5dce5cbb9c913c6912ee7184ac942b8902e68a32485c9bc6cc0a2eec0d6056ad0359fefa58cb6469860517730a2ee48d19c8a8bb8c3e84af0081534516142e532c7e2bdf71254d604d02b5675acf42d29c5301e85973d0b2451b244f42c611b2511a2209aa168d021c69cccb027295a598d873329575d80e664b9ccc9223b92273323077528d912072113ac0b46725e3ca90d80e136985bac2a434be36be5d2bc54865ca90c919b5912a4318698945dc9029e8853485c2c8b4e052bec49e2d6c0bb4f99b27263094af97295f24e3ca252be32b82875116c6a150c569cd8a110b0587f5a5df2ae724d2ce49979c9324e61a46724c633ca50cda47f028922268d0aee411adb02df75646b6908d6cf11ad9821e72774245bee448d6c619d251fd241cb22b2822c4a171053714930ab031815a4c2aa49855218c0a026152f6f0a6f22a44c2a30d252af02210154c1094d0b8055a4a8e345824edab38d1486a827c72178e344b9c689249db2271a233b8288912061114f8134141e02d1fa5818d3ad2d36b47e948feec1f00b051d65d1fa4995eb9147e91856494b210860ae409c193b0cf1aee16fad71aec91aebd1aeb10f4a6ba256faa31ae9833a943fa903968a44c89a005c2eafd48b0f6c4c6fd6ec0b5abc2a43c1e587b2eb0f649051c8ac3d8c3ad4a1b54823942c1b0e5056a7d0de211a6b14e06ead36b234d4b1acbe469a5c8d3497d9a891a68c23e4a1a24812b4564041aa42e4f091803d7b630fadc4b6eacf5ed2fb1af9ebd973d7b246d6244f5ec61f42516ca4104a2d70217321728b104128eeb170c6e452f56a3ba90e17cf28ee9751dd24a68e45477462b5a52c2a41cea2a0a2168c3af161cfcb1e306e4006c39f94a6a8be73f25ce7e4912309139f91856294be1051e8837c85a345845aa3bac5c31b914bd5a8eea4385f3ca3ba5d4774929a39151dd18ad69433a9073a8a82885a30ebc5c73f2c78c1b9001b0e7e529aa2f9cfc9739f92448c244e7e46158a5223a4147a20df2168d161179e67b121b6e415956799e94963cfbe92f1e67973ccf248b1a44f33c625f25277a4157a21dfa170c8ba982df9b12aa35d1f6d6b7e691dad796fccbadf9923c9922b7e631159287412103d14b510b46b9a845f56d89dcdaea9a6b7d5b4b192befab65df56c92867917d5b18bec942ae90480a2fa89a35eb510b892c5c59d5ae24a532c5f55f13cb8925d7124938b3915c4918e669503a90ce28a3148932e85c39fcc92f56ec4eb1d74f335bd5ba58355e7ab72ef56e493a4c8bd5b8c9934a502483d6451944478f42e022978a5a7b62de62ad69ed2ad3d9f5a7b2eb4f649bcc48ad3d8c3d84a4be4831b45e40425d42d040eb4bd449627402ba0e6d5ea24a56b653da8925f512495ecc91d4491994e9521c90c7e8a6408925885c180860e5c4ac4e2cd59712a51965f2af93c5c4a5cb89491c59912e25187329481e906728a572885b085c3254488b7e6c4aa8d747db5adf9a476b5e5bf32eb7e648f2648adf98c4564a1d04827052d442d1ae6a057b47aac0bafb8ccab5bafb2140fb9baf3afabbafa94caa8bafa6092a50bb247402ba820cea1161a01e9cc4c443e8883e8844361c15a7d0903e8883e8846361c15e5846c0e58559611a48a0572c232472c244b08c6db850d3a4096a2e30258981f339219b02f0d5847ea947c918c7c8db4f1219972433245e1a4490cc6168a5124a40822211ca170970258199cb0429556667290cce4f999c97333924852a44cce466b050f6a40afa28902604789d5b173840435b17323172f3172c31729c0428b1726090a50b2240a1229092260b304021f42109009fb2a2a930652d292c0225a6240a20a918a9127611240c0d0a03080402d2b0c15cb844b034967c903c7eb062b049a444f430402810201c0b4a462d451bc58dda371332ab46f149dfabc8de25ef7148f72c8a3788c30a4a22c482a642c25b66c5c07702936e9b76bc07657855fc0757c0752c4a517944c16f4a10f4810a4227940d4eefd62297f606be2b0a5fd2943a9f851e297f2e52fe48d7c4894bf8c3414a2bf48b40429342d13539b03bb9609b46aceee525982f92ac9e3bb92e777249368c89ddc8c3c0a18148bf03c062588b3f0160978dc783aacb6194e5452727af1f80924597227e02304212855122c3afb59cb5a987596da920d90da8c5a8986850104413e60be5a50593e4a10433e313e24e222b6181a140210060b814feb17856ddfe6c29fd4af62be53fa60a7f4913c69129fd184f095b4103048a2e085a99d39404f22c4cdbd593c8a427913c4f22609e44999b79127911864894f4082728562c9c21cb942c0d5fd6e71b62e50a5102605ca130b9424d0bb48ae508c3bc4a3b08101451604d0d05e475537625742b4865d62a9ba54035f553730aa6e4d0c9c8aa9b8c3e84afb054604c5291582f3971f16703f0f58fc0d6793e94f27cf9e4f983c9f249d9e44f27c60bf250c5a40f622e82399c59464b03507585192959e17f7b578a324c146493350722519230d7528a0105950b05e21c40df4d8f8d36cc8b61be9a51315f37d32e6fa648a97c89be98c20a4a2774411f42c1c9f98d7f670a5a6c7f6652865f5705e7f6587f653a5a517f64c1504a14b48186451e644d192e7c4639d626ea6b7f41ad8e7526f8f1dcd9828032ec73a4928b48b1ce8c3e94a183481c942d1ef16054a66384bab59b035035b2ead6ad6690e31815accc2b59933bb322ad6630ced2b142178175c13436da21ca15d81a38ac28574a50ae7ac4609bd4b942b9234712250ae30bbd28af120591109090b4570f8c0e69582577ab39a548734a7d13160c434b9cd2924aef22734a3041d2889520595161c13414227add79c2651add79907397d63d79d7961d794e65145d79304d9286012053d14891134646c713f99c4a55d5ff3327f32f7f32c48829b6b2914ab91fe64c2864a324489902c173bd6c323163b10da776d89e6d664629449d78c8c4b991892262f22646230745288dd13f80b4748c2349e45899b7ab2791484f22789e44c13c893336f224f2230c9129e8104e10ac592d2b8c135876836a98b61826a520e60304d2e609a4884b4898268c1754a34f481ae44ab02d1cd0daf456c60685c665a34576c496c316c26ec2210181a14061164c9827169e15cc92878f4c8c4c89bc08b106060501040182e126625c5b264a803d26312627162326181e14040945399f424d3ac6de9a89a7529e72ffc02f134e98269d266462449a74617da524027681626415b01544b1374b56551290aa24f1544982a89266e9644aa24619aa53b8208ca158be680719e4b1e596a33c94a679278cf24c132d936b752435122679230fa129ac104c10b14703a0a07dc2a3dae07d906697da157a07d6207d4ea3d4607d3050528615205851487d13468b1590e49d82525ab392748c5ebc724e4d292c89c938c820a17248f105a204e503c0e919e73695608deaacda5521b4a9f3695306d2a491bd489b4a8cb50a19a4811f456204a203d0494aab2b39607062b0ace52959c9e2b393056724ce0c48959c8c3434a2b0412d42b1792e50f3171278157e62c9e62bde62b1e62a64f0247cc53492d28b292286474cb094ed8ceeb6690b5929da53065224a763090511c793703531b1802e5f76c4f835597dda4265582fbb267c1a44beec6950508ba40aba20e9a1d877d5f39547b0375358551e94aa3cf339ac76a2b954792375322551e30b8528ab1205711083d0b4571f740c0b589f50ab302d48605a7cc0b4c1816933ea122605a30ac2846923a0107610f013e7bac7d1107d10c8686ca13d1dc49ee55fa3b27a3af7a3ac7a3a993dc91f474d2374a2ce48a1903f8c24f76295ed84d5eac93dd298069124f7185e1047a8903d18c1a5512c4dd2d59544a42a893c551260aa2499ba5912a891862a95060820a8562f4739c49eec52bdb09abd5927ba524f724601a4493dc620ba411ea248f46347a22a0f5d1e9dc27cdade9d91e9d79e9d61e9d4e7cd45e9d304bd2860d20531148951306401610a62581affac29894a53127974963bc95e6c4ca14c91aff9129891859c944b490232883e485c2a73e206d5ac51c4d59b56a47285e36ad268e2644dab4642050d72427028ae2209121e07ce22399c0b142f356670290ce04f99c09833812485e644ce0466b850f8245202f6025b81e82dc605fedb8949cabfdb64fdb5efdb58fdb53293923fb6984ea9464491120562e62d984816c5325b0952559205a52edb2248163070208bd1207a462349e45899b7ab2791484f22789e44c76829a7c2919b79127911862094f80824e8582c7ea5c4816c5325b0952559205a52edb22481631011208bd1207a4623d15f1833970215df12018f5f0c59098589358883860805008160444ec4a75d59113a522273c938b18eeaea426430648a75c891138c24d4a2694815f4419b42e4dc5620abf71d2a6babf65abf5e2e7587d8573413a8b52d2a51abf4c1734a18548dd0410342275403d3ceae8a2cdc6aa1ae2cd922cd7a2cd622cd4eaa1462cd30565286a5204ed1498513068bc390be5589d24ac2f954a5f2a7b06162ec55d8794c8d5c91d24912f95186ba94578903328842885c2ff8fe09a06c579555a681a540613c9a064d79548a6818c2534a2934815b45fc04b0e24fe73f03629a62acb97d2c29b21f819f3f03307e064934c489f818c1e74a25a4817c456d04d045832b2097624fd6ac825d2104b9e209730412e4c9fac8904b8c2864a31c488d02b197df0c240362c9ed9f80d6480696e87866548b074892018c0d0a22144a1e83b4d28ef62644aaca3bd214779e28ef3051de4cc894894778c32c4a800413142b191528e223762f5ed9a8cd6446e94a7ac8911b8c3d0482124481e7fd8f5346d8f0bac384c635bac320c92fae32f3ac2c3ac29cc628bac26097a50bfa40a62290da268c128f256438f0235d64329d0fd46af123ac440abd642970228d64260b8a50c9a471820832113ba01e9bf2f045272c0d65d6149ca529393cb80b1db8afd8264ec248d65c8949c8c2c84a2474810a441e942e12c1c702ba3607172acae8d215d19f2ba330574648e2e4895d18c220a110487705340413a43d086b7eb2ca160740aacb28521650933a0523a949b20c99e610ae0b76082c887624d6b4e7d08823e0f71a7d0907d08843e0f71e78f83dc2b1771e6b6bb1765b175e166589b257123539f452e6b51b174c1734a19648e60410142275403d3748688955581844ab2555480a3c4aaa4cc224892aa8dcc086505a80413443b130a187288560695ab0a215294429e3cc5820ed2e6a6a643be48d2b4894428c2af4a21648e8041ca42e124c470383129c5606dbaaca8d52151a9f2a3530546a48db748951a8ce6086f05110416243d08fb7cb1f4441f44321800ca43ed962a36aacfb65212b3973ed924a36a44fb6460842512fa409121513075329a3278d92c91c79f1aec9194b87ebd97ac915ec914b9f146c91305b52864120d0171c1043d089ed00f4d80c2217471ea07029cf5640529080a4994e79120291b5e10820b280821c876276b0ce4fae3fc2e05f82ac92f52125e9f24bd30497a48bf048925e8cc8083d050f0414a43d0a0400b297f606be2b2af59680990a5fcf178c149097297f246be244a5fc6153a5110247f020fba1708914e830cb83f735b0cb230caf30cac30ca9bf728b0ca608ea50afa409f229062260b1d3a211dab12e6b56476a908ed4f11da972365245cd6448ed4612325184a42022159353a229a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part34 {v : V} (h : Model v) (hb : inBox v box34) : False := by
  refine check_ok h [] ?_ box34 cert34 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box35 : Box := packedBox 54279207219350721935037311705512890000000072602325416282500000 88301710243561024356069019011025790360420102639928000002600000
private def cert35 : Tree := (parseTree 62 0x1526020575248283ce6360431502f5226d222441c1e140a10080a0e05c55ab8ef5b5d5ab2d5aaf55aabd43296f5a8d5aa60d4a50f8240c4a291fa162689920131bb1db970555b56f64ca648a9106a4f20d49741a924aab64506a4609d2513fa40ab22e81bc2939356b1de370566356f94ca65be9109ccf213997efe5256632227a9450e902b48b81dc93d64ef2c0cd45613bca51b35f24133c4ef25c9de4919a89127791862c945ee91b20855a85a2c7fa60462ec0b6755f5732118b9e23173042924f9c48b6748918b8c3334a4284838e455a442d20ab52994370c0a6b943649435e943588c9537a12c0a519434c1b14a216481e1451d844ea02e1764ac4327d0ba2569b8ea935d69b2f78fcf22f569abd69a96a928d69a60d8a50f4a40bd2291ba16a740de018feb13d815663fa9489d7cb6b4f18fe9731fd247b0244c7f461f425234240a32217ca16a81556120c9b150af56832691064cf20c997419324a15e45013c628a25323240d6229eda160bf66f620c9b150af56832691064cf20c997419324a15e45013c628a2512f240d6229eda160bf66f72ab0b1690f5696c295401915584f2ab097556124d21e4555846162251da24116a28962168131d93ab5cb16ab556992295451915ae4f2b5c9743f524d56a44b3d28f0d208d9144c50b03741eacc00589d88ac30014a424be57be78c004b9800923b1122600230f0128e012051910ba10b464ba9415ae58b55aab4c914aa28c8ad72795ae4bab5c926ab522aa1a31add29ead21879164050b472b33a4b14589b43ab2c514a58a278b144b96289236872256ea30db928f8120c81147a510a6d0b46560290e3c58a307ab38f14a71e278e3c4b9bfa92460f2271e2311a5293e9217350ac748a0954d1ffd42ed2e3344d6724ca7aec8943ee3ebced2aeed2a5344a2ed298250942ba9022e8a33084580807a74654118b3b11aa70448b56697690d2ecfcad2c110397ee652448b22276944b69021a8b8257e8960a6266cec10b7d599b8a433713c66e25ccdc49216f9133711bb8143ea902c68b80e3f90e48cac0bd4561232a524653c48ca5c9194917a8912465185a2944c090ee0846085826cf0a0c88e104cd6c88c8c88bcc88b0c88a704ca2c569824a942d29028c8a3bc8982cede883e8883e8844361c15a7d0903e8883e8846361c15e7a4cc288ba8c90f08780614446483038280c0a43e85b11b99d8452b5a72ca46e673c8eb26db99cc373393482d22fd49c7d0942d290120b89d7b04137aec2fa9ae6f5d24deb9e650b3737ae5e6f5c9b2c691b764e57d4a3f8481204c1a3c80f2893624732a4a24d214499e31ef36512660a24c98b4a897e28f35d4a620814d42c0081006420161040dc60daacfd952210097420126815a45080460c8a5089246b02d815e8e3cdebb0bea6b9bd74937ae79942cdcdeb979bd726cb1a46dd9395f52840204813068f2035478d8321b59cd2a451e33c6a2e6d478cc28f193355d22c0c9c5c49421491617abf96dccec2295ad9c6d223ac9b76f585f892edcce4d20b48bf5271f42531040482e2a6c0415e23b1d206e46f6bbc47489f52798cd4dde2397bc4726dede45989361852bc02305e980200801df1301705f55580418f7201063dbd159e6c0831ed7020c7b4f286c8c2a26dcf25217a460b7fc281becb0aa56e37d953fe4c859da6cdf64b9bec93bd14e1544a9605a19caa7152716a2116c7b192d6e8816bfc7656ff646b85f2d8f305b1e488d748dc126142250a32471828b2217262de90118ab03416ef516c23154b7b0bc4a4a44d752051512071c89be4c1c49c458222b71b83ab39714854fa78e5c4b9cb8933f912272e2345ad28711204a11740c6ef1cf7658a833ab3dd9487bb27e9cd60a3ccba83391f924c1484a2d24817345b0e9976b2e1b6077e2b0b86d2970d9e2e1b2e5c3648efc4890ec8c2fb4a2fb48d00421f42c163adf03e8483e844219625443e8481196254c243162228dd37cd969ad648629481acf161f911994481c871ed4566601a580c576648f03766316626e022261c1a1545d9848929512410ddd8c5d89b5088785008148b31ec7a3dad663d2acc79e2ead36b31e61663c9a18a912764c3e84a17d480c05c4d6f8e0202362538eac808d210119e202331466a6538e44808c693f251962450b2c6f617b9b14ad7022fd584dbaace33529c669e38cd2e719a4d276489c668d15b4a2114816545d02a334727916266deac9e45213c89e27913191ca666de449e44698925738150b1ee071f42408c9e367b07cb1e4e6b64e65545f48c1f27cd06cdb07c9860f9268df644501310752873520ac17436e9aaca3c581a9dac28f14a511e7cc478a3c4c147893353b2251e230d8928eed207450b05fb1c41663d8f47b5acc7a5598f3c5d5a6d663cc2cc7934315224ec987d0942fa90180b8a7141c525bec51d355c96fa592df3c7fea6e4b7cbc96f927b5123ee69ad4a947729162ab8391bf4e048aeb37e9977e97f7e9637e94c915c8efd26127a514624155a2d8cbefc2293278d9bcb9c4491afcb997cb97bcb96118d4eb2d489ddc8f972612da5083a445028c6a16a668050146cb184c704aab566e8a9445990e5c4f1cb897397126955644e5c468b5a5104240aaa2e81994e39ea7b14fb356496a9713590f53cf9ea7984fb32249b230611289a9204c516c3af6c2caca581c0dac2b294a565278aca4c159493381b224c0a30d6528425207250ac5d8b0c2011c29b1b201194e797d19d7a011620114e9b146011305492854d206211468d13464d381095ad8f7c364adb592b5a5256b3c614a4469d11c7177534d196254e5932c5b01c12e1d59465a58a8643a193c74325ce8649a5c3913a191a2f49446a902b88ba075350e47d6c71d9c13c5559e6aa43cd53ee66b05cde5d3c548f8aa609ea5143a409d22e078aa3595c6b0389f58571a94ae34f15c6972b8d24713e448d346179a516aa45c82111a160b0f3983b4384d035bb432174afa3f2f3b42c3b429cd028bb42609c250c4a40a7a28f3a268c8c5521012b129c956404a908094f101298a325329c922404a349f928cb1228586c1b3ea9c673db2a35afea997ea978a2e488d848cc220d8148e5e586daab8f5db65aab2daaaf5aaabf5da8a2049caa40c422220150e5e4679e3e85b11cb7d8caabab72df4ae5be79cb7cc35af933c0529557227d0949e690254896a762d44e5bec6555d5b96fa572df3ce5be61c57c9caab913e84a4f34812a44a4d96ea04a1962c0aaac9955291e3a44a193c94325d28649b02a914a19183a29459e902ea8b8026bb0e9e8ac59c35594cfa525a7489e8a793d14c235892670d223e6946029031a8b6195ba968eeec1739d623bba547773c8eee611ddc9ae7391280c27a4a289483904b195f4509d1f62cd66ae747d2ce8f9e365d373a3e5e747c9496c913a9b18dac947909032098232da51284e3812d7284c9284bd284b1284a7812a310e982bc94366902b48a4028983558309406ec7411d5d01ba4a0373de1ab1043a5dcb9c968239132b4a60d48a1db19e5501b62d04aad406d2280d9e501b30a0364da0948c8a261c4a527d2450cd47561d70b1317b5675c294eb84f39f2d9d709727db247a7e4446529c02060112c70bc035406d8b412ab501b48a03679406cc280d9368252322898712942249143351d5c75c2c4c5ed59d70a53ae13ce7cb675c25c9f6c91e9f911194a4584818044b1c2f00f627d0ba23882b18ea356e20a95c414f3882987105271d46449430fa1292fd2045512d4d5cd09c4158c751ab71054ae20a79c414c3882938ea3224a187d09497e9022a8969e24500b71ec5ce3d5adc7a55b8f3cb71e616e3c9b9c7915b8f18654947b091c20960071fcec6cec5f5d55b1b3a563673cc6ce618d9c9beba91200c3704a42c48f404b0ba218b78ed63313eade3b52bc769e78ed30f1da4e627c893862172528a24094a258d53be87ac7b1026bd7afd63d2fac79ef58f2feb1e4809af5d1282f190fa9549e904b689628df3504246c4a74d59091a521233c424660848c994e991f434c2734a2b1482ec44b1b877e4021f43c40ab69eb021f4394087d0de021f4360087d0d202ada745c05320592a86922871143961f458d5b4ab87d14b0fa27a1f44c43e893ab6923eca98bfe94e029143694d98a3b6c59d3d5a8eda551db3ca3b65cdd9c933a7911874a2224821644a1bd09ed87d16356d2ae1f452c3e89e87d1310fa24eada48fb2a62ffa518ca450da536728edb1674f56a3b695476cf28ed97376724ce9e4461d29829208591286f427bd8d39d8c26002c4f99d59531a52cf6430013c600260c00499f339130011a6c156a1047887807251ce637ec502ad5bf7b290f0a431bf3e637e60cb14d02ac89c0508a240fd21d87805c5a245b0591b58891695122cf224598448b26b23645d830999288e1201012c5c3bb407d1107d10c8686ca10910589790ab2441484882789104c1220932f21239929a520946a8914301a4184a0ec5a4db08bf559283a525073c604644dc2068912075ed6b4cdc58a16fab33714866e278cdc4c14829a16f9133711a5a29522f73a5c4a0ec5a4db08bf559283a525073c4a0e5cc08c8a0fa40d12248ebdad7a22a0f5d1ef1c2839adef191ef179ef161c654e83945ef1304cd2861d20541147851306429390de1d8a417ab3787486f0e78de1cb9bc393482f226f0e325428711215c15ac104750f41089d1ce8ad8a5cfab3a2b48745678e8acc25cf917934c990a1d6485805700413043c0fbc82b2961606b96b0a585294b09e59158f1f5777132873246b9644a58461652512c242f820efa170ac29a81181b15196c2351564606948c0cf16c1913fe4818c4481d95a8f202b6253a6ac80ad210159e202b31452a653a64480ac693f25196a450b0c4e61181b15196c2351564606948c0cf16c191160818c4481d95a8d3d7e60ca5d7e480e3c08397e300e26d22370182014021002058115bb12a9356456e948adcf23eac66f2b9b099125922a9322456e30955289bd23181064d0b937b2500e8758a3a1ab3a1d4a743a79e1160ac4cbad099cb492474322743a30fa1290512052d10a890b93db1e8a339c6b31ae339923397a339623394eb314603130575286b9204f51485513068db19136758af97ab3e7d4af20c89b3a793674ba6ce935f2f229b3a3097928b4d2043d1700ae681d4e5d8b341ab44674af30c8a72e794e5cc33419141011852294616902408b61ca4e9681d6c53e755a075a540eb3d0ccb060425d904d008c927ce9140eb188ba9491c902e2885e285c309e021a966c40826bebd4b34ba9667b52ccb8104d7a38ec231f812a1fd2061112846fd420b81589c37ab2e05485c0a78b814c170293386f225c0a30e4129f4206210ac63d67391b9d8ab79ab46e74a8dce791b9cbab7991217f182a694ae09039e8943aa87de5c0ac4e1bd59702a42e053c5c0a60b81499c37912a0f18720948ca9031085631eb3988dcec55bcd5a373a546e73c8dce5d5bcc890bf8c1534a188481cf44a1d543ed5b472068d97b8f4535d97b2d97af0aaac4edabed09d2aa974528d97a60bb250cca441827e01139201e9c3a6845e22c4659c105355991da4323b3e64766105348d10a65f050e8244902ee01e095f5b582189555b0378156556690aaccf1559972ab3266f0244aacc686857b043e828aa21e839e4839455b034df58515694a2acf1d8ac10a4972d25323072469be44a2ac6158a51192425020e12170983c983c7b84ea35bc7b2260fba22f3c7ac3c7a9cea28bc7a6097250c0240ab228eca268c0d9a243138d72b643132c312f572a8a0849b9240c1224181208050f9e8a79a3278d92d2dc7abdaed2d949c7ec917ad2d5ed2d4babd46d2d305c52865520a015b010415089dd00f4df3422634708106b634646345e6345862e53810516344c1224a16548143451d944c1664544be67194770370f5654b6905a57c9e24f152d98370f23ce10300a2ec87626fb69652fec0d7c5666ab2bf53214bf9e2718292f2e52fe48d7c4894bf8c2a64a23a4859041df42e125619031371f46702fb55649669092ccf12599724b3265f6a4492cc6e40426028f020aca1e8428be396).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part35 {v : V} (h : Model v) (hb : inBox v box35) : False := by
  exact check_ok h [] (by simp) box35 cert35 hb (by decide +kernel) (by decide +kernel)

private def box36 : Box := packedBox 54279207219350721935037311705512890000000102639925416282500000 88301710243561024356069019011025790360420132677628000002600000
private def cert36 : Tree := (parseTree 62 0x17260d85c065378497830d223761826140a10160541f43108776ec536855e21b29198a43bb73c776e5ceedc9a6d0913bb7182829448a91601e2bce82aec553c55d793295b9a441573e82ae60ce0492a789116b4a29648a0c9810b249d6390ad6493a95771889274f124e9778b5222d922493a3092d286cd206750b1361968264e58e397abe4a657ca34932727a64e4bb3d992c72f225b894ba89144348d4b209ec6ee6d5c827a5904f3d209e61bd849ddcd913e84a57d48952f04025fed60f966b17fb52aff69e5fed30ad3e4df2cc89852519aa448c38ce8239cb15c97568e72911ce4f239c98473926b92e4593130c95292a52285e783b1507d819f0ac4b06b541f4b8fcc4a83e79507cb931c92522b22a0c983249563682b5a8e72c5725d5a39ca447393c8e72611ce49ae4b9164c4c3254ac108a179e0ee5121607222b144852e493128909e51212e45e24938748aaea60c1a51e22458d9f9a7a92ad0950ac5d81893714f2ab2b174a40ae78ac5cb94e291804912b17184b6944009031a858995f5007db2c146cd59f6ca43ed93c70b25cfb64928d9913ed91821a944c891402d4a8ea676c1b0cd5a99da4533b3ca6765db0cc8ec8260b22519524486a16959985b0425958661694cc2cf19859795752425922661630c8928a71208bd0ac5a80242550d89fb38662baba186588ff493a5e7a74bcbe62b913925185de94bf491645a128a743ac2201b0ea2d59d0ea53a1d3c971a449821c7160834e8758440361d45ab3a1d4a743a792e348a072438e2c1079e3e85c10c9fd89f01ab327f4a64fe78c9fcb9f01912f3d184da9452a902f68549dc10c0a2bec58fb55a8afa5515f3ca2be5d8fb48a60f8c3e84a4294826342a5121f8240dd609f4eaef494fd8d2206e9e40dd2e81ba493e9c8a06e8c1364a25d48b006d22756cd60d532aff495534d22b669e56cd2ed53247f1d3067d28ca92282fd7bad7ced83a79ab5f3b4abe76797cecbba7991591718924949bc9059885434264613272c6f0ad5d25b2c250a499393d32725ef0ac8a0da8c35f4a5d7488402b205ed85558160d202ad560522ac09e55812e4c9249a4048aac08c5714a6fe483d942b19b87ec85156146deae14552c28a9e85152f46de44c184613e25172a448dbe2669426b1e1db60051b775810a27ca04289ef010a27ae051b768d66f8c8df4a9b348a1357488558160d202ad560522ac09e55812e4c9249a4048aac08c5714a6fe487c142b164d449558160d202ad560522ac09e55812e4c9249a4048aac08c5714a316483d942b19b87ee85156146deae14552c28a9e85152f46de44c184613e25366a448dbe267b1a3c0506129c2b1dae129961297e1295e10d4ab1d4612930539285a52052d08a690313935408fa120fa10887ccb43cfa10847ccb43507a582ad7ab386b4883d27907a4baad7912d24c4a0a20948f103a125594b317f6080b2b0af1d296e3218bf9e317f2f628a480b244c5fc6193a5139a411d21609955481e7ab04f3d5679ea90f3d4f1e7a973cf5249e7a44f3d467385119a41e01d82a9cd39f42108cfed249e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part36 {v : V} (h : Model v) (hb : inBox v box36) : False := by
  exact check_ok h [] (by simp) box36 cert36 hb (by decide +kernel) (by decide +kernel)

private def box37 : Box := packedBox 88301704063470462019000000001155480000000101384025256782500000 152158106481390850299059938205512890469776136064428000002600000
private def cert37 : Tree := (parseTree 62 0xde36af110e72d98a896c5b65562a25a5544b3cbbcb0911a5d512c9b6ca91edb4c3e84a1b945b4d779e03125627fc6b0c41d2879218929e312530624a4cff8c8c54a6123a5080a2d89578f72a4cb06df958a932955264f2a4c98549926dbf24552646177a57e840fea2d80f2da3aa25b16d9558a89695512cf2a2598544b26db2a47b6d30fa1286e51694e48e08c6758a03fac319d4a633a78c674ba03f9119c4829f45b1039270b971457560b496b115d52a2ba9e457530b496474814ce10e02f8f6adc15d8a0d384e59ac788b4af11679e22cbce5991653d18aca944c88a640761c25a104f7ec4cea5613dfa427bf3c4f7e609efc999d4917014c1d74a3b548d005b12c52cc788b613966b1e22d2bc459e788b2f396647f21306b9295551646559234fa11448e09d1205dc513f58375cac552d4aaa5a7954b4bb75c91b264c1304a2c348a27a62655a7d0b622a22b16d8d58a88a955114f2a2298544526db1a47b7530fa12bfc1693a59380c49d89ff3ab31274a624e78c49cc1893933fe7231569848e952a0b426aafdce292c64d15638a4a571493ce29261c5249c9a291714918a80942ae8b4020b3cea88ac55c7562a22a554453ca88a6151149b6c691edd4c3e84aff05a54b0ce27909633aaeb1e4252bc849f790930f2124e755c8a2c68c70b4a921ca450d2f96204490f6697ca5d2f93da5f2634be49811243a2507e31fd5289fd147490ec2fe7aadfb2d8c188ac7ecb4afd967a39561b404bd26a916e5518bc2943008b41f593d005299f8bc1aac0294cf940a533de0294cf600a533d3035b0b46c76c612958aa403a14b90ec312d607fdab0c4b5298969f312d30625a4cffb48939f8c3724a2e645a223b6640294cfc773fd6014a67ca05299ef014a67b005299e981ad85a2e91633d452a499efe154a3827504f86c4cebd593e1a58835fb5e5e9f7589ea5727c326675e46601308552a8017042e1db9486d8b55dac521b4aa43678cd34c7b3abb55d914b65187d0943908a34056a14e944815ec1505562057a540af3e815e62d714d50548d005738412fa1d07bc005f993893c1abf3264f325ef3258f3253278322e869832e946f290f40b62301c185cdec0f17561737a52e6f3e5cde60b9bc99e2e912619186829459c8b44108348d0e6c61f1d63439a525653e861a79a1ccbc3e39155d9188e69437c8bd4076139c5d0701ac1237d61c06a5380d3c701a5ce0349a46f91380d19161441c8740993dce1262b01ac1ca3562c0ea5581d3cb03a60e2d4dca348ac0e8c4c34aad02b1e41c302da763c74d9ee4d65b4e94b69cf16d3973b59222f6904f08b460745186522999cc350902079e0735063504de0440834302a41b46d2345b2099ad898f8ab266b4a4cd6789756086c4b98f891ff14c1e64ab705a127f9ce2e976390604b86b0c09d298139f5665c302730604e4cc23c8f50a61892508422eb016a6d9eb01617b1e7c6c2c2f48585e798c170b0bcc16179329592362498512945e290f00b82619a589beec1956d626fba54df73c9bee5d37dc9b2ad91aea4d3823186249436c8b604b5a0e87c6c4afcd62da9a543e33f344b959eb05c8e5d0f8c99f9b91222f187d0956c0b8a76eb845056c0d0dd61415a5282b3e505660a0ac99a1b91282b187009459a8b449100886b3ac4619acd67521ace9ee7d5c359d2e6b3a4c801c88b9a60d3a521040ffa2e141f0f8a5b2b134770404558a3e69547ccfc982e28f99751f324a54a44c72c623d25085a2e0754e54212c29bda04dc630dc0af1d590d6a421ad3c435a60af1c8900f8c1ea4afa05c002b11783ae2197625756b0865d290cb9f219730432e48aeac890cb8c25b4ac10817c4518d42c4c52a20479b62ba2eb11e6d2a3cd9e479b308f3649745c897808c3e84a20d4511642b517066261ad62fdf6b186b52c2bafa87f9e61ad2ec35a49fbec899d58c4964a20f45b0b45848505560d0deb141552a82a9e50552ea0aa4da1bc8a82a8c3174a13081b145b03ee827fa57128af57f4ac9f4abdf4ab1f4aa4515e464653064528db1224016c48db230d46182e964612c60f938e280c4609c188a40608050302828161eeae25062afdd59303d7cd997bdd563dd54ca0c48d23a6109a508aa288721608b73f76fb38fefb66fb32efb2fff0e6fb2c6fb2990dd91c3a4c23a4a8e0815b451ae42d4cea0e037bf626346b0defd29bdf9f4f65c37bf306f7e4cee448a80a6f17261f4250dca28db216a8f9cd121afb137955886be950d7cfb7aae21af97435f248afa448e9c69d7a61f42509022e0597ab42010b05cd7588ed6957a9791dacc23b5935cd7228ed6309412860516819b549ef69c7da1aef6992f697ef6962f694fda145da1346a528c45208c16c48c31b0c8441c6bf22e250f2afe45929c97d47d7be4561a114ca1e48fc8a6104a57f82f5816086bbf71bdfb14877566f7e94defcf9bdf983965348772263aa34bd530fa12882d1454d0b140ae28916d58a2b5ab45b54a8b6a7d16d4bad4f915474d3b27187d0942068b412e2b51ae2e245e6af5c5935c57b5c5608bcc88faa6dbda60c0a518f243202d88eb5d61f4228922be221ee9b0505d587ba69551978f74cc1ee993505d227ba63480528add1681ea569cd4798c792c78fc78c2709dd08c7860a050181484306c4860d290c19f21833043064cae44890c18c2bb4a710512d42a4d3304025376260c2ac94dd2929b9f2537304a6e4cc1848f56a614e253201508e7c171c06b048df58701a94e034f9c0698380d2691be44e0346248a50da215102ccc81bdfb137bf4a6f7e7cdefcc105c934877226f7e30fa12a580a54a0c68943f58e196287ea550fd3e835261ea95d43f4934a49150fd18aec95460561891611a4ae2445eaf495934957f495634954c88bc8c1ba68ec2519124509763461383b032bb584e0e94c5e4f9383982707266576449c1c61972515c22d10d10e22302b05b05588c0a949484f90729e4fb58460526b60a4518146964a50fb22d8443563a148af8a3c05c49c155f80b269eaf8e22f780ac47529938291f014c20c4af205f402c10424ee3c916290eeacdefd29bdf9f37bf306f7e4d21dc896de8c3e84a1894515342b4f5e5a2d647122d157ac8c9ac8bdac8b1ac8a645a24492534f59305c928c6d21dc1704551430981d818b7ac26074a5cae7c981cc130393316f224c0e30c1528a99168839671127758b002ac49dd4a93ba7d2774bb002912bef1b1b6987d0943fc8b410824908792c1607d62423a584b5f43c93087924d607c8a1e48d2934a1eb45a0a3e187053138056091c2b0e04529c089f38113070224d238489c088c4734a1da42b1f298303c220e32ebe389188abd7c64cc25fba1ed7c58abc532c05223112386e983ba957a0b1a05a1d7dc1ddf4e24de2b3be9956f17e4f97bbe96237d4c9bc48e2ba60dea57b82b681115a06a72e3311656b03a1358595a94b2b4f9656982cad26742644b2b46190a515fa2d0fcfda25a3b8f54b5da3b25a3af5a3ac5a3a9f54a8a9226092a516d241a02af81e08138c61f50b1516b587d4294fa84f9f5097516b237289bc949860c942ce8bc40760ca9f5087e2c1614d621f8a56745f37093dbe2b087e24d614c8a1f88d2974a20245b0c273c730fd607f5eb0c3f52987e9f30fd307f5e4508d31ac2b94186f90e8441c6acaccd8903db0626158975a952eb4fa5d6982f4727c68a4c4c2452eb462a7254a8160e244a81f422894c3048a6).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part37 {v : V} (h : Model v) (hb : inBox v box37) : False := by
  exact check_ok h [] (by simp) box37 cert37 hb (by decide +kernel) (by decide +kernel)

private def box38 : Box := packedBox 91802304956920528511000000001704540000000136064425639652500000 121278506481390850299045876305512890198761165151928000002600000
private def cert38 : Tree := (parseTree 62 0x27cc09cb9d0b27c95687a7c627045a0303828100a864371a66701c26c21534a42a67c854cc10a9922b5323e26984ac94228903248589949480496ec4beed5925ba424b73c496e60da54fbc948beec8da8260fda508921588a00271ee9b043f5587ba69587d78f23cc510b9ee993505d227ba6308052a81478d9c8ee58d01b8320b61bdfa537bf3e6f7e60defc9a43b9122d7187d095a4056a2fd28490a6c5781562429a548533d4e2b066e25d78148957f8c2ed4a1dd4827242b2f763e5586d60e5eab161b52ac369f586d30b0da4dcbd489ba18c6324ad60822342b1e7a6f07e87168070257357ccec9ccebdcceb1ccea64ae6456613063928c4522c4838431378d8b2a0ac4de34a9bc67e33d60f114bb2a0913f5d1889e95214188d0b0dac1cbd562c36a5586d3eb0da634c54dcbd48dbea61252514d24505aadf5a5).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part38 {v : V} (h : Model v) (hb : inBox v box38) : False := by
  exact check_ok h [] (by simp) box38 cert38 hb (by decide +kernel) (by decide +kernel)

private def box39 : Box := packedBox 121278504956920528511000000001704540000000136064425639652500000 150754806481390850299045876305512890198761165151928000002600000
private def cert39 : Tree := (parseTree 62 0xfa370fa31104e06c0cadd59381a427033c4e065ccadc8cc9260a6a50a84488dd2f715c3b040d35863ba94c774f18ee9731dd2681a644c77466e0509924500d1363ad6ab0866d58cece959d9cf33b398866d23acc983a6944e09121189f9696c2c187fd625b0a54b613c96c25d87fc8a71265505138a449600bc2af61b07b3158bd86957b0cf2f61987b312272d630fa1285d116542de908c90d820abac32434a648678c90cba0ab911a14829b45710392a3d9f1270360656eac9c0d213819e270330656e466493053528ff522446e97b1691584e59ac788b4af11679e22cbce59917cf4c1104a817bef6d788b613966b1e22d2bc459e788b2f3966451a146266250d6a29601d0564644257e35605422b5669d63f1aa533cb3efc6a61e80c8a9c08c5ae4a12242a24cc054b89cb24c95bc7cb0724c624c4d9c4514304828180b0a55b507549c08a8d66a932ea92fea92c566a9115191d524c2124add08161451d642c4c56800fb87028df57f70c9f70bdf70b051be47335306f92ac4179c0a8436e9b8e0358246fac380d4a642e60bf15ce0349a46f91380d182e894ba11408eb70e690ac5111d61a42a52d833c690a5d111c8ef7260f2a50da240f2a1517588029bdfb04877586f7e94defcf9bdf98212534877226f7e30fa128585209d914bf50b13fa14088d75896fcac235d4a5bf24449520a85158b3aa3463d9c4f35c084c55e62326622f6622c109891a654c16a4a32c486105b1174e2c5a4760eabab1691d2a1409f5a472eeaba44e5ac61f4250c8a2c843d7d4220ac2f57e39c0a1cd5fc7327c72f7c72c17229e55291439919964c1ae4a9105e902c1044c0e380d6091beb0e03529c069e380d2691be44e03460ba252e84482935a3f89b81399acf1365f135ef1358e5d53b612273322c1c9834295b20b4e0448e81a9e3bcc4459ec6a51c1230561bfba537f73c6fee5d23048f30260faa50e8240faa1597de8e290ddb12bd958437694af64888c24145a2b16b32f8a7c38bd3b81068abc9f64c9f5ec9f58c9f5320d1229ce982ba9465690a00b821fda98b2dac1d10562cb6a52bf73e5aee7965b4bba20913857187aa943088a260760e97b90450ac121dd61bdfa537bf3e6f7e6121dc88e7240a3a1c05617a5a2).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part39 {v : V} (h : Model v) (hb : inBox v box39) : False := by
  exact check_ok h [] (by simp) box39 cert39 hb (by decide +kernel) (by decide +kernel)

private def box40 : Box := packedBox 88301703652680850299000000000000000000000096603325339772500000 146681606481391300000053543205512890471762125953928000002600000
private def cert40 : Tree := (parseTree 62 0x1fcc0dcb0f095ec903879a06ee062e04e1c442c280816c2869626912b0a1a5294349eb32589025751253f225234892250d2309b92865d145e90b53523f809aa589920ab26a9484d52789aa4c5282999209124e3184c6942308a2168562312b5c81dac5519d62076a440ed3c47f2639e95e0994cc28492a339140ed187d09451a8a4be85aa450ec4b3b2c1d33562ceca459d93cb3b2617cd4dd334894ef8c2644a1c045a0bc4bcb3fc960a5d6b0ff2529fe49e3fc93060664d4bac89fe48c4784a404451a442b1f8a5043fc960a5d6b0ff2529fe49e3fc9307f924d4bac89b878c4784a1c051a442b1f8a590413962a992b104e52209c9e41392ea99245fb1332028d51164971204740dc57a0d84e59ac788b4af11679e22cbce5991788b18b8a9491a8a8a68564237b5bfa0e26fa2c1c6ad62bb8a457713caee25d5dc49b8d59157711859e943828b607fe38f04e2c6a64d64138a582713d04e25ea64c8b7808c5784a2bf4590bd13c8530260d2590249023c3638cc2f02270822a2181e14120a160580d9b691aae91fb2e2526ab3f6593f657bf65613cd4eb9948a4d4899626e56a611ca50c7a28d7a16a79d4d014cab1360f58532a90a654f14ca9867e53e4d52360f228529a428a30ba928831148d90b44e86438defd8a43bac37bf486f7e78defcc45a29932b92487722b289a592e30fa128afd14bdd0b554fcb8bf10588147edd9f88297f104f7e20984ec3275afa480a3f6d132791b9392308d6c5635a2eb4a168d6b9c6e8a9b102203fb3454d2e8a99ed15331a2a64c0880fd1ae1519d569549c8afc68564850909a2a6c40880fecd1534ba2a67b454cc68a99302203f46b8546755a533322bf1a15921424801601be20726f7601601bc805806ef01601bb122fe4f3a7c901c9bda205806e69c958a2a7d0a583e0b0054812b454d881101fd9a2a697454cf68a99811f5302203f47454c6561a5333229fda15828c915e616b10212dbb330b5266169ecc2d31985a4c084b6d1b5451b6e699c9e9541a8b140858038e08f7e32c79fe565f8ca5bf193d7e3261d40497c3691bf191bac8951c08ae668561d7a550a4f7518620e162557ab08385290709e20e130f46a719aa4557a458c1369013093928679146690b5355cb809815898b6ab69165c7264261f25b93c4c0a635894d68548c5b4893028c2ac4a166451ad42e115bf6e37bf6290eeb0defd21bdf9e37bf319e6a7dd8a490ee469f5348b1461f42515fa295c216a905d016f0381209acde0654b75f9295ede058de053241323bc098444943de8a23e8983e67f08701ac1237d61c06a59865f25013c701a60e0349a46f91380d1889c948a083fc8583e53e6061f6c4feb56187da530fb3e61f65cc3ec91fd6912eb31a248986a0944968a378886a085a47c2d5a955ec1845562557a54415e4aaf30955e4d84548957d8dfda4c26c4a1e345b09b00675809624162b1470d5ac04a558093eb0125d6024939399153f11a41898bea946aa8a41a85a0e28fd0883a6c85338b628602b0ce2d2b46af93379e338b31b30a6860244b5fc6982a61f42516aa28f1a16a7aef716f3389211abde664de65fb7358d8b532423237c29a408984e0942b28a2608581bbfa1dc50e0499eb38a194e957ea0d7b8a1638a14c933c8f1426113250fca2884a260f07bf21182b12d8558460a97fb97c64d78b614891828d2344a17a451eb4423442b260c58d4a7160c18eb129c529c5f9e4a7126c18e44b6ec6f2da6135250fa22d06281b3a9fab06d255865069485d5229fa9e53f530da4a44a3c460fd250bb22a281d874d905a267b1597558899e94fa7cf98c2f2cba9144cf1a8aa945cc8ada054068349066fec10bc5619bfa5db15fc0d5e337f3066fe4d0bc48d6a26f752621ca518820d12168e101f81f42289338138a6).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part40 {v : V} (h : Model v) (hb : inBox v box40) : False := by
  exact check_ok h [] (by simp) box40 cert40 hb (by decide +kernel) (by decide +kernel)

private def box41 : Box := packedBox 101073305088540850299000000000771140000000125953925953012500000 122553306481391233737035629804901620237584148307428000002600000
private def cert41 : Tree := (parseTree 62 0x92301d2d332c92255d1e2f1b9218921370113f0c0f0a0602c185dc6aedc08695210d29e21a530502642aa48aef4890d28c2414a1a742b4de4c402581606182ac9605212c09e258131814a6618247d1530a0d2863d0a848a65baa35c494bd81d24a43a493c74926095b49a5e2912f77187d0944d8854a5e1b84a932c1b7ed62a4ca454993ca93261bf14db7ec8aa4c8c5ab4a38442a21c2d50598b62e8ceb1662d22cc59e58b730d42eb31649d19c8acc58c5fc4a46742b2a4e3e53a9f60986ab0ea7d22ef2f760ac1d4f934c3522753e304e52a414c449d5265836fdac549948a932795264c36fd91e014c1c34a8077e8cb4dc9609b92953724fa6e49733c324ca3e453724628ca528ca1490c70f6a6e4b0651f589b92953724fa6e49733c324ca3e453724628ca5098a1503ad1e425).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part41 {v : V} (h : Model v) (hb : inBox v box41) : False := by
  exact check_ok h [] (by simp) box41 cert41 hb (by decide +kernel) (by decide +kernel)

private def box42 : Box := packedBox 122553305088540850299000000000771140000000125953925953012500000 144033306481391233737035629804901620237584148307428000002600000
private def cert42 : Tree := (parseTree 62 0x1f42e084432c0b14d6110ca422193dfb0b0268ae443248b14c890b48c23c4a186451ac42c4d6b540244d6045cab1899ac9135212269e23f730562e489a48bcc4892268c26d4a195451c942d11a5a0e3257134296097fab0e9cd21d399e39e9308a2e74e6492ff489d398c3e84a29e452e042d521c7e2258d6261a2b0963521868912b44552aeba51363f628d0ab0d8fd21b1f9e468523b969837a9437a8505752c8a589ec10cad619d5a47385e33ab26865644ceac64e8540284333a5c8b06733589ec6913d8cf27b198673323674982d49500e882d6f116c272cd63c45a5788b3cf1165e72cc8ac608c5974a3144559742a2267acd788b613966b1e22d2bc459e788b2f396645630462cba518a228d7a15034057425).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part42 {v : V} (h : Model v) (hb : inBox v box42) : False := by
  refine check_ok h [] ?_ box42 cert42 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box43 : Box := packedBox 88301703436940354866000000005512890000000088301725275592500000 150955706481390689611039089811025790529047155071028000002600000
private def cert43 : Tree := (parseTree 62 0x781b85cb47c56cc6d301e2daf257b1e631baf18af1363110d0a0108a1b4c008b2ac96a8797472ac62ac4d80440c3034280422ca491284c62582032ac31894a631278c624b98a193231240652263123384284d922c12c1d9d395c6a9dc0a1b55fc6327c62f7c62c7c62994369163a4c1e44ae205d702c0f856ce2285624d72ac8a15291429e1565c22852e52ca445d520971164a5198477d1c4911d5efa326fa2f6fa2c6fa2992239141e4c1854a354486305b0fcd72ca23709656ca2365a235f1a55c93a58e917a2352b0a517424c16e4aad08d30510d4227a403d3c78a08ca05820d3ac32814a650279069c8bbea67305185a40e821495d08429a2ce7953d15c09ecd5fa2b27a2af7782c2a8baaba913d991f454c2204a6b081384518842d0ea4d4ea9070dbb6ca9065a905f1e5588ab5722452dbb51a904c1624adb08102451244228640e4ef68a2f457027b357e8ac9e8abdde0b0aa2eaaea44f6647d15308812914d204e1146210b43a9353093fd897f0ac24ff4a49fe78307093fcbdfe2a97fc915844c18f482b745b29b4df1328160834eb0ca05299409e32812e834e45df5339828c2d207410a8af37d94ae4d820afac32494a649278c924b992492415f22649231f828685228139e89c8dd58170cac23754846ea788dd4c33ba9170c912375184f6948c6903b48ab64858382949278b0d09cc29cb8f4a55c91ec6f686368485c284c0a87730432d2429ac25361f501bac18ac134d111f0c100a0402c1f0c0c0b8cca69895407d0c729862984d0044b8304428140b0a51ed4635dc5425c090555ef0326f02fef02c20c29920a91de04c1f54aef0510142c0f93feec2b71fd16bc2b64c2b5ec2b583b13fd151c2b4c1794a32f4874052702c0fc11ac33a7606b7eb0ce9d299d39f2ea5c33a730674e48ee4c894ba8c3e84a1ac4828e4536742d4fabd4223e1630aadc850d647c290d71788f84be3ea8cd0a6093a5708414ea2893a1615ac7b893f7b1d666c27ef4a4fde795d5709fbcbf8d2912dc91a6a4c2144a24a4831342c2c96c45e13706c86ef7c6c2fd34b8beae5fa64cb224897e98caf0ade08a082a4e73458051208b38ef8381389abf0764f075ff0758b9652271323e0e984e09566103088a44a85a1deeadcb04e2472e141ad8f76caf76bef76b0f76a541aa2f76982b4950011d80a2688451c81c9e77dc422ce3be0e04e26afc1d93c1d7fc1d62e59489c4c8f83a61382524da40c222912a16877bab67bbb894eb770c35fbbb290b591101482454572c7adb1d667122d757acccb2c8bdaccae45ae46745304b528b3d20c790a8b443494a32d81bc2ac2ab54b75eae556a4cde148955a8ca50abd08908b4a67cd7702165599aec99aebf9aeb19aea642ca4735d30af52907920921158050b06cbe5a4f05f6f2bc1ee0550d9f3cd7c1ec9c1ebdc1eb09baa4491a4783d307d1283c204791459d0b438d60ba6c1c3261b26c1966c17ce91618315cdb94b261466c1305652b7420405144d508a3d0393ae4f8b83dc0aa1b3e79af83d9383d7b83d613754892348f07a60fa251fba408f228b3a16871ac166873890f8abd0e65d0e5e21f122336905608b840505992d23a1ce243e2af43996e417b4395c87c48d172609c25169a4199a1516a0b729586b03845585692976cd5cad2499c22912b491982154c1121269acffd4e052c2b3fa993fa97bfa96160548a5848ff52611b251fca40d2a2abf2160e3de749e8030802e5a2a26298025542180186a12800c170a1202b2acc134b55cb2ac948c7eac624845f0303c28080a8ae30422e442cae25371fae188611890c100a0302a296c89171271a26702cc75644e29489c4f913898227126598e467a9309c52a9c0ac421d2b8c7c582075ac31f14a63e278c7c4b98f89340eb2263e2339c284d1228114119f899c4932d5f13327132f7132c713299265915de4c1bc4a336480f02b110af8cb5071207b606e3694dc6cf9b8d98371b268f4247f7130fa12842d0a940fc9889e8d899c3ab27a34a4f46789e8cb99c391ce54c18b4a33b4831a42a2b5048531bd608152b0c6f5298de9f31bd30637a4d02a4898de8c4ca4a410827542b1d331503458e70211dfb02e7956477e908efcf11df9869f522e7922477e30a092a002073d0ac3ca6a38c16d82d635182da5305b3e60b660929c91f6e91305b187d094322905ec8569f04ac4477ec0b9e5591dfa423bf3c477e61a7d48b9e4891df8c2824a468481cf42b0f29a8c26b56264a2ac9ad52935a9ec5157325123ab8983349467e9066e85457001ca701ac1237d61c06a5380d3e701a60e0349246f91380d189ce943a29079c8563938b606226c0ff3561889a531133c62265f3e14ee4548ff34898898cdf0a13348b05127a723bf605cf2ac8efd211df9e23bf30d3ea45cf2448efc614125234242dba158dd04749e45344130f32d7629572576187613760c220a1c02a08d5b46cd6c8bc270bc26ebc26abc2658d261bc258bc253bc24c23f4a1a942a4e78a60e247024c557c48cbc48bfc48b1c48a6498a4789130ad12860d0a846ff0b8a3758146eae28dd5451ba97d4d84b9f4c146e9328dd187d0945c4854a7de0849df2c4f70d713b0aa4ef94a9df2613be4959828a77c8c6e84a23b42a1261b08b8571efa6bb8564b855fb8558b8553efa51b854c2344a35f48d602b121ba4c3231608282b0c8c5299189f32313064624d0504899188c4cc4a2ae42a208dc102d8f605b1eb8b63d516c7a5222b405b1e60b63c996c78c45b4a2e142a04461ca4ef9627b86b89d855277ca5e8d614ef9309df24acc1453be46374250c0a4311a161434332a7f9b0f896e2079589fe6973257d3fccc27f9933f8b229fe630ef12b940ac0f2ec1d295ca3a97a8e0836d57a8cb7a8bf7a8b17a8a5ec0a37a8984249588103ac85699904019eae04366af3d5933d57f3d5633d54c86cc8e7aa6160a51d0410da1588045971655b02cab4a59567cb2acc1655923a1122595630fa1285cd20de10a9427e80b3d5c086cd5e7ab267aafe7aac67aa990d991cf54c2c14a4224821b42b1008b2c201f625382ac807d2900f9f201f2e403e48a7048c9fa60ff251ae241ffa1595c23029616b0396d58585a94b0b4f9616982c2d2672da44b0b46258a561841cba158f266e81616b0396d58585a9483e4f161693396d22585a33242b0c20780a8221521f3d5c086cd5e7ab267aafe7aac67aa990d991cf54c2c14a4224860342b1ac18494417dbca90d4b12bc35643529086a4f90d498dad522bc322435230b152ae8208750ac3a1c33a25dc47e9aa25d9625d7e25d61bed4acad4625d305a92a3c20451089f90313cc0b0886a5895e1ab21a94843527c86a4c6d6a915e19121a91858a949449043a8561d0e198701ac1237d61c06a5380d3e701a60e0349246f91380d189ce943a29079c85637db3e045dac4b59d59176a522ed3e45da5c57548b59c891768c22b4a3a74840142b2c1f9c52b6f6070eeb0adbd2effab95b79338772256de33182a9820100a824e909c86a5895e1ab21a94843527c86a4c6d6a915e19121a91858a9494490c0a856388655279213ee8798716630a646c7fe657fe5f75e58a0177fe52a64517fe4c1664a8b08e00511c42282403d3955389159c621dc085cd5e6eb2120fe5caf66eac66ea910b991cdd4c1ed4ae50516c42d0d33f8e44a71892702171579b8c99b8bd9b8b0dc8a442e247371307b128f9d2390145ad0b434c56b3419c487755e833297c2fd072f6832b90ee91afc4c1514a2ef4834a42b2dac8e52bd76071fab0af5d2f102bfb829b3da91c7e912bd7198e1548114154c6cfa68e044aaaf4d192d357c79d7b4d1634d14889548e9a26127a522c240b222ad9a168e975549c06b048df58701a94e034f99d69823057380d2491be44e0346273a50f3a41f22160d9ffd8653389071abca665ca65720e322324905428b800505a1f8228a28c100b508b22894607e28622849cc46283044280c202414280b4d2171cf30243f59be2cbbe2bfbe2afbe2a4487e477c53087528481206951472d0b5364b083665c46c5c09f0d5fa5b27a5af4ba2c2ebabfa5a913e191f4b4c23f4a1694518642d10a2f4e3087622fee085f2b0ce15299c29f33852e670a490be4899c28c3e84a2154830a4535042d5230d22ee37126b557dc6c9dc6bd584b0840afdc6a44d6a47b8d308ed28f6120575145dd0b442a2a30f1ad82745ac3c6b4a65325cf1ac9a745913c6b184309520103f08b640561a3820e5226c0d59561489a529133e5226618814f9a548d594894898c3ae4a49f483994562b42d20ea9692303625b06ac8c0d291819e258572303245b06448c0c6082a514524136a15923b5329181b12d83564606948c0cb96c19123031830a905c68ac405248dbd62840ac1574562102a542053e74f260f155d081492ae8914205183d09430c9038c8b80face16962cc11cb8f0b564aa2c956c862c61184870462c3050283c0b08030572d5f29202589240f1e5b1ba918a9132a11080d130a02050802e367dc75c9b367d9767d7c9a56c599630e55f67d4bd3146571348692847d20639147390b93908c80904d8959eab24134848267c4256c904cc1209922cd32240d634cb52bb8209ad149e50b44532a38cab589902ac32ad4a655a7d1ed6ca6960b5e4b99569238eb2245a234fa12885920b9114d710b94dc7208bcfd81eb5ac2f3f4a5e7e7cbcfcc179f933d6b225e7e312792bf02121914c990b06e78b90904d8959eab24134848267c4256c904cc1209922cd32240d634cb529359209ad149e50b44532a31a55c7f25c2af5a4b2ed2965d9f2d0336597660b2ec93492891738f3f14a1734814f4531142e0133866386d6092b6b0e1b529c369e386d2e70da4d256c89c368d20e4a12d481f145da02c065ea472f3f607ad6b0bcfd2979f9f2f3f305e7e4cf5ac8979f8c49e4a4e4484864570e42c1ff2bc92f3f607ad6b0bcfd2979f9f2f3f305e7e4cf5ac8979f8c49e4afc089e0532642c1b9e2f03e84511fc06f1527f01b957638f19b657632d762fbfe2c177abd7629719a8d76260ef250a7240bda2905216a696b201258b12fb35649629092c4f4c22c46aabe5fa917d99124b11855895701034e8a44285a1f7b91c670ac50be5619c2a533853e670a5c9de49217c913385187d09452a905fc8a7a0858a1f74844962c4becd59258a424b13d308b11aaaf97ea45f664492c4615625250240d3a2910a1687dee461361b03265584d86949b0cf93619826c32664ca449b0c61ea2525ba41e022b43a16105c464968e30712d9a299a25571b9a189a13190a03050f02a2eedc6ef5b2eed96eed7c61d729bd605315eeed4b5114643d348392b24205a5147690b937916808d6d89423ab235b4846b67c6716c8d6cc11ad922abf23daa9a67a95be1043a8a5ca85a218f9dc5ab2c445dbb381b0b565294c39f6205c2d59305ab24ca0c48dfa269f425748410322978a17296948164638904fadc8c6ac8c65209f41918af918a79189a7a4950c103028a70e85803fe51446b6c4a11d591ada4235b3e338b646b6608d6c9155f91ed54d33d4a4c74821d452e542d10c7cecaea71aea6aaea65aea5fe315baea58aea52e314f31c4ab508118452e542c03331663e84a3e8483e8457d04241f52e693e84a3e8453e84231c3e0443d6562f2edb9c54f2cca5c6e908a24fdee2e1eb2973d65244396467c534eed287e120eed0b88f1e094fa128fa108870f8140de6d8b3db6982b51bcda420ad3d814b86f365cde6c970128b5d2698da50afa41be2298da1711dcb88ad0bede56bb1c78cdb2bb196bb17dea960d095ebb14b8cd46bb13077928539205ed148290b5336d683c9dc49d9d5f93b2793af793ac793a913b391cd74c2634a2008139451cb42c0f0e9ae2db16276ceb0b6c5296d89f200f30da2ae5b6248ed9c896d88c3e84a2bb483184544442d503f742f2771276757e4ec9e4ebde4eb1e4ea44ece4735d3098d29021204e51472d0b03c3a6b09a358190eac268d4a4d1a7c9a34c134693321d224d1a30f51292d920f0115a250b0853b2a4b070c747292e1826d9292cb292bed08b058aaf292a5826a32929832e943649031a8a4a285a9918701de2e24db2afbc593bc57bbc562ab1489b64898a26deea61262508840ada28dba16873631716d8b13b67585b6294b6c4f9007986d1572db12476ce44b6c461f42515da418c22a22216a7c65a1778b8936cabef164ef15eef158ef15226d9226289afbc98498947f2902b68a36e85a1cd8cd86606c1093d61981a5f1457330326849e44b5534b564609fa53404092a2d870c743963e86f11d81d84cb8ac76074aec0e79d81cbbb0392997122ec0e30fa12ac420c2116d3d1528119e582dcdac46794a8cf27919e4ba33c935b9b228cf23095529a42073d16c4eed1b919e582dcdac46794a8cf27919e4ba33c935b9b228cf230955291452073d16c4eed1b014e45f006ca37b014e45e50539177814e45d70539174c1b28dd105391730b1045112b85a1431ced6ad36115beb1ab4d2b5699e6ad330d5a64a2b7c8b5698c3894aa0082be45b040df4b76076132e2b1d81d2bb039e76072eec0e4e65c48bb038c3e84ab10830845b555fca2439760afbab10e5d2a1cb9e43972e872e4d5f748a1cb8c23d4a65081bc45b06805a7029c8fc00d947ec029c8f940a723de029c8f600a723d303651f440a723ccd044aa8945a205ce247a27613d96b1e89d2bd139e7a272ef44e4a7b2c8bd138c2174a2ab4812f45b20a6645029c8fc00d947ec029c8f940a723de029c8f5c0a723d303651f440a723ccd044a6a145a205ce307a27613d96b1e89d2bd139e7a272ef44e4a7b2c8bd138c2174a2ab4851745b20a6651f44b6004f65767a25a5f44b3de8965fd12c9013d95a3e89632059285b52191916c64549a189f43689f36e2512ab3e6d94ecd7efa17be6d63e6d48a2548fcda611c2543840d5228d8216a72c45010eeb12c055643ba908774f10ee98d49533a5522c052243ba30971288420645146290b44a0d5b8877589602ab21dd4843ba788774c6a4a99d2a916029121dd184b894812903228a31485a2506ad86ddac51d9d61b76a56825f29e93c6dda60dbb4923b39136ed187d095da105dc8a5ee85aa76a444872ec15f7562283a5361b30872e4d5f748a1cb8c23d4a1bc45909522272db76076dab0b6dd296db9f2db7305b6e4cedb4896db8c3774a32045a1ffe724391b609476b0e46d29c8d9f391b3072364d28ec89c8d8c4544af902a1fba5d07477632eceb21c452ba3b9f26bf2ee8ee4a5d9c8ba3b8c5234a31245a14c7048420ff29a90a8b12b4f5842a2948544fbe6ac46d2b90a8922b4f2242a2309212844d206c5146810b5335e0008bcd896b7abe9f652d96422f33c45e6608bcc916b79122f3184ae942c08a280858224079d834e3f78d7834c9834bd834b1834a5f78a38349833e945c6902c0b622912987b6ec540e561edba53db73c5aaa620c55cf6dc9281c913db7187d094ec1059e8a4bc85aa2576847792c136dd61de4a54125f2d1d3077924d36dc89de48d2254a1cb45a0bfca472b3360704eb0accd295999f2b3330ce2654ca48e09c895998c3464a30545b1e3d8e44be563330d6c712952f94fa5f2974be524c552452f94625aa55202d08d68941becb04899586fb294df64f9bec98851336cf24913244df64621e25092a158eb5c182b31b0704f58acc695598cfab3198566324e09e45598c6152a50ec24111a2d83fca65a6a430472d042a2d29a425271f4e1ba418a41341111a0c100ac1ae6589e96ac6b994ad2a27c49178b154db5cc986b9926beaa47a39356452846d1702b62290839d89563ac20e74a41ce7d0516317d5e7d948ab1c890738c2274a14f48192451c142d4d376e020c5625536ac8315210629e20c530418a4caa6c8b95a691ba57a82887a15888c5d7672b890c3abce564ce55ece558ce553218722b489a37c946269142265fd86ffec1232d61bffa537ff3c6ffe5cdffc9a4659137ff1a3869532102c88b6099a8ce4eb2c0cc9d613aca527593e4eb2609d649999391de94c2fc4a2b945a1f311244abb62e76d89576952aecfa55d972eb5261272295763528d2a841684896fa0e1dd824b3ac38774a70ee7ce1dcc1c3b934967224fd6311212968206cd0ac79138c0f1f42e0869eec48d6d61a7ba527b73ed40bcd80b869ee60d3dc9986e91e544d3e84a107481e14525042e52517c2214763636d8428e971e97d0a5790f970851cc10a393f59519014d2744aa50812e4517442e4f494c04d7d626776b135f529d0d9f9b15e9e05c4d7d309afa4d1dec894f78d5b74a181482c04536242e13aa28e4d7d626776b135f529d0d9f9b15e9e05c4d7d309afa4d1dec894f78d5b74a569482c04536242e13aa28cc979630cfeb325e52cb899f32673c66ba7325e4c64bc93b9db22da0e37b7129c9d1632d0b450408364d258bb25ac93494b26927b941724d24bc9a49392eb22bf8636f4d28cdd21b59163510b41ab2eab11e58a40aacc4794b88f27d31ece623c98c47927291e44eb3c657f250c7a2e48160432285b8a5b14d2a714b4ae2967cfbc4e38a598714b267cae4625d2b8c2072514e5d0b006644999ac58bf92ac66b14acd62791934c10329766b126fe4a459ac46b3ea50c72423b229dba1681213e3b5cab15e0158d72a95ae54fc60ae35ca986b9526df0a453044641425261a294921611275b23138b1c6e6c62714ac4e278ad64e313897627126886a468d13552d2889920d014d290b48d963940920af19219580490572812415bcc09a73f354c13a09702482b4fc99c8bb5f8d266114cdc8adbc85a30461d0d72ac57805635caa56b953f182b8d72a61ae549b7c2914c111905095b60a524858449d6e0c4e2c71b9b189c52b1389e2b5938c4e25d89c49a21a91a344d54b4a2264841c4534a42d23658f1734998589062b12a9b56418a908314f1062982fb532a9b22418a348d9284a51443d0ac3e4093b38dc4860d5e71b2671af671ac3dd2990c19192c4d1bd4a31348a0ffddec3385626f3eb0ce15299c29f338531dc8a485f244ce1469f4250d5a41502297321627ac9617a23813d8acf4465f445ff4458f445327b123e889857e945188b43b889085d9ac0f35d61766a52ecd3e5d9a60bb3499e6b912ecd1886c949a1042a85637d32e05a8cc170b528a68c95146e8c628c4ccc44a4344828080ace1671b986ce1665e165f2ec5ce1658e1653e84518f94d23d4a9d0814e451ab42d4d571602b0b63e8ad65616908da4f9e8af2c32e1585982b0b26532e46f6934ccd28595147110b4425deb8d24589efb70f0b59a48a427053d454b8692260d2449ff5a8c3f26998a5106241182e887d5e61101b122035c4406a8880d2e60301101982203264406351bd2852d14d550ac05b0928f9958b6b370ceb51f32a526793f700b87cca60f994990b991b134d3e84a1105c526b76227e3624fc6a89f8d293f19f27e3384fc6609f8c9f7aa79e2250a828baa15817ed530fa250fa2290f79b422dacb19a06e4886a5b594a73527c914ce2dac985b59265d0647795357112ac5312ba0a4f581acdac293d4a8f3e7ca4f4c149e93359b22527a350b5287750a87581a41285f6f2be80e24f4eafd0193d017fd01617854c9e9c8fa026928256602fb01587b7b3760d38fde35e0d3260d2f60d2c3f129fde28c0ba68cfa5171a4507f4d564b2b8e1b35cb2b2cb2afcb2ac4b2a961b28b7926e3860b6a54e047402887a113da0727a7c917a03813d4acf4065f405f287d31e80a64f5247d0130ae928a3116876b9190bb3581e6bac2ecd4a5d9a7cbb34c1766933cd7225d9a310b92958208590ac6f157c0b0674267d9ee24d06afb3d93b3d7fb3d616d54c9a0c8f67a691fa50a822882a1587912d74b2b8e1b364b2b2cb2afcb2ac4b2a961b28b67a6884260b6a54e0408ba2887a113da0727979c15deb8fa1b5ddeb25deafddeac5dea9fa1a8b61268e42518ca4507d10167d3381457ac3fb14bf4cbff4cb1f4ca6515e47e9930ab528a751687534210bb3581e6bac2ecd4a5d9a7cbb34c1766933cd7225d9a310012974207bd0ac6d4a740ed0582683ac3b414a8ccbe41e261ef95ced049a683913b411a430943f28b619d098e68c9e3646d87110e70a446c7e6657e65f7e6589e1374852a44517e64d16a4a7b0812b451134227e403d3aee68b18dc480dd5e31b2631afe31ac28ca9ba5a9101b915294d73b4c2384a390815c4517b42e0d4e9cec63712037578c6c98c6bf8c6b0a32a6e96a4406e454a535ced308e12908520571145ed0b8353a730cbad82118ac32eb4a5d2a5ccbac9a1189144e4d2a4f1829294bc1025c8b61dd66ce7d08a2491c962592472524b2714af70c316c961659615f34a586165796152c31519614c1584ad908fe0513742290403d3691f092f9c6065c085955e6bb2508fe1b2f5f62c760be6ba910b291cd74c1d84af70516042e0bcc48e54f71727702069578ecc98ecbd8ecb10c277e0a440d2471d93074528f4923ac145350b82fb1d30c02581f39ac30094a5c325cc02499f399161d4d23d11828a9492102588b61ec8e0f820e3f5ed7820cbf5ea2312905268b8204e5aa65639fae2438eaf3f595eb17d5457b3f55f3f548871c8c10a60b7a518b241b0a1617150129a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part43 {v : V} (h : Model v) (hb : inBox v box43) : False := by
  refine check_ok h [] ?_ box43 cert43 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box44 : Box := packedBox 88301704258300689611000000005512890000000088301725531822500000 135910006481391024356039089810273720250592135910028000002600000
private def cert44 : Tree := (parseTree 62 0x3e8dc3e8ba41182b087f69230548460a7b65d708c14b918293518516464e22c4a165451bc42c4ebd38036b96045aeb0dae521b5c9e7e45c234131378ae6d724cca7c8adba6beaa61e8a50f022938a1708ba4a718ceb0319d52633a9240d78c674e18ce9325351d3e143768b226fbfde7012c08b0d49c04a438093c5d9270906cc4fbab9c049360351ceb4e3e84a1734528042d546cba23d5f60374d27abe90f57cf12189c38f573d5f26417a47ec3894128ac51462d0b08f417c7121581b19a9c4854b890a7a1a94e624297c48526a0e6449c6c7618a541aa2cdda160c9a706e242b0363353890a971214f43529cc4852f890a4d41cc8938d8ec314a44d455d342c13798083e8453e842217a2ca93e845122aa204590f60502d2b21e9343d78d214e2c8797590f265f02445b138d6d288f50ac9153b95168d8159aa945a3488b4678e894e166f98c635745a326ef2a2403a3936d2873914c6d0b4197a299e7bd81b734bcf7a479ef3c8fce713a3cc15b09779ef268216447cd3926128f41146210b409d4bad8bd9824169894d592160f288dd58c5589a2888d8608050301607d0b6214d2b19496c29a54a534a78a694c14d29336232399e985aa95380a2268569c0440048cac4bd3d59232a424653c48ca609194997a791b314c2794ab30511b42b127a7ae3973639a0d872e694e5ccf1cb998397326955e448d5c61f4256b828be215a9ce6312937b16b2958a4de9549bcf293797526f26d6524549bc61bd2509a22d017cde3a00ab0534d58802a949464febf2f200a98401526a69a44bd2c6266250de215901e4882850b068d158a142914284f28509868d123c1c9832694e80b215e7d56a626c6289ad4c4d229899e53132f210a4d7fe454c4c6293a522c21513cc7f2ad01b1750558b40695680cfad01975a0324ea0a4529f463542522c22af1a158e05666a128e9993ce1c7ab5b3ce197ce17bce163ce1489e448e4c2612025091228d4215a673290113db12cd35644f69089ecf113d98b31522cd32244f630a3528525147810ac4403b38d3558997aac34d54869aa78d354c11259244ad2269aa30fa1287e114b810ad44d1e08bf8581f1eac2fe1485fc278bf84c17f0933e3d225fc23124d28b490a874c9f414c4d8bc9b62989a453133ca6265e42149affc8a9898c5274a45842a2967525355b608abab0d56d21aad97355b268aba44d56c6098a53902c8273c439aa130322d052ca125491e421ba118a1135e112d0c120a0702c2e4dc4bf5aee4d96e4d7ee4d62e4d4fc3146e4d308d92b30146c90ad363cd839edc4969d5f3db273daff3dac73da992d391e7b4c2c44a1004521f42b118b14e28e762a90d651ce94a39cf94739828e7266a5644a39c61f4250b4a297fa15a9254d117f0b03e3d585fc290bf84f9dcd982fe1267c7a44bf846249a51692150f6361820ccb137cb548332910664fa0cc98419924aa8e4506646b22252d02151487cf29f4251f421100502c3190bede574e5c6d75af4e596afd7c9ed7b4e5634e548898c8e9ca611b257e028d92162631a70113db12cd35644f69089ecf113d98b31522cd32244f630a3528525147810ac4180eb8d3558a0ddab34d54a69aa78d354c1a6a9244ad22576e30fa1287e114b810ad40f8b08bf8581f1eac2fe14a5fc27cee6cc17f0933e3d225fc23124d2898d0a8714b2c0922aa211962e2308e049e2af8d5938d57b381605555f8d54893c48f1aa6130250ada28efa1687aaa4745bb8daa3645bb2c5baf330ac12b2bbb4295aa28c5ba60b1a57782891a1142a06a78ac111f42108e27a569f42108c0b5349b28b0469b586ca290d944f1b289828c533139248d3644d9446255251c52158ded248168630492d4f2a9f24271e5f1ba818a8133311140a03050b02c17d1c61e9c1dbdb39b9939b9793b1739b95f9b94f16d4574134889284cd147190b538f4b00bfad8fc53597f5a42feb3cd92b96eeb18fcae5fd64cb29c8e0b269e8a50f8a2962a1688cca4757338fc2386cdb61a6aa434d53d206b869aa5cd3549969e91aa44d3e84a2324533f42d536f5623c6d6082a2b0e50d28cab21e369e3bd5b3c6d3078da4d1c44897988c5304a4a34534042d1b3c5a43c6d6082a2b0e50d28cab21e369e3bd5b3c6d3078da4d1c44897988c5304abb0534042d1b3c5b03c6d6082a2b0f1b521e369e3bd5b3c6d3078da4d1c44897988c5304a4a34572842c1f109097fd71ccf70262154533290a664f1a0e9b29993159ca73fca5f822653638e49293c149f50b8117b818c01d81c7eac30074a600e7c4bd70c01cb9803923b5b2257c63516d29055157110b069b3e359d0585c8b633a0a567413c7d966d9d04c33a093476f227d89c9ea9424c8a34a85811f9d569634c27c967c79d46e7c627c4d68443c280414040a8f3871ea06cf3864f385ef38589e152279123e709a480942fc8a3508569b47300458ec4b4d559163a422c73c458e61f894cb4d4891638d2924a1144514442b11d526e34d562602d869aa94d354f1a6a9834d526895a4481fc69f425092228d7215a93f4811704b03bd7585c12949b7cf9caaf1704982e092677ae44b82461fea51e0a28d5a160f2b09249638fe238206aac31df4a543a7cf8578c77cc18ef9340d52263be31149287390b078f86c1e22d8ac35ab788b4af11679e22cbe8d294e5991788b1aef69465e8a4ca85621e57d08ffac5765561cb7a57476447fd3c8ffa5d1ff49aeca9147fd1a5f0943f08b60959b8ef116c6576d63c45a5788b3cf1165d042494e5991788b18ef694b288ac9a856385efda8630c110a9cc9464923079b0723062304ca444c83854280c14300b40bede57ce1c7671b3ce197ce17bce163ce1489e448e4c26920250b6a28d4215a672ac01163b12d3556458e908b1cf116398908532d3522425234a49285d5146a90ac43efd38d3558d7c361a6aa534d53c69aa60d3549a25691207f1a7d0943508a464856a26abc457c2c0e42d615f0a52be13e57c260af8499c8591d074d8ea4c3fb4a3e4451b342c1ccaec4ac312ae5607306b0b0f52961e9f2c3d30587a4ce60c8e9126c7e26201a50dba160e646b824a2b15f3f58928a952514fa4a297494524be7e44ae046f71262e32526022aefa160f1c3a69a302d493441c487dd668832e882f5eb2c09d2be882910fb91d104d22f4a1d2451b942c4c53860dfb71245957bf6c9bf6bdbf6b02a0a7956a448b2477ed34999286c9147490b03f9bcb8b60589d93ac2d814a5b0278b604c11129949e923b27225b0234fa128d1914bdd0b14080388fa114488d9144922364457fae23fce048b2af7ed937ed7b7ed607cd4f0214891648b2d26bd0a6133250af228e721707393f743ab8d7f3643ab2c3aaf3a82c092abc3aa957f289f026a4aa60b3257b0288ea11412072766a710a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part44 {v : V} (h : Model v) (hb : inBox v box44) : False := by
  refine check_ok h [] ?_ box44 cert44 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box45 : Box := packedBox 88301704258300689611000000005512890250592088301725531822500000 135910006481391024356039089810273720501184135910028000002600000
private def cert45 : Tree := (parseTree 62 0x50981c96841550929d8f208dd08c5089ab0896860a0502828501698f4e1942d98f4c98f4bc320b98f4af8f4a5c60a337c983b0943208a4208589b8ba0107ae2ff2e0544eac81b5210369e206d2e40da48a89c890368c2664a1bb451fe42c119a04eeb471bb57035795869aa90d354f1a72e1a6a9734d524782a44a50c61f42515ca299fa16a946e112036b053c15880da90e3d4ba0369353c12280da308fd2887916dc0a8338001d17dd82d79ac45f7488bee7917dcc347a99c6c925af3228bee318092977515fa10b07bd342522e582f44ac3a565416f4891727922e4c245c925e8922917230959288c1159c0b018f8e2ceecd826cdac3bb34a44fe7f26978eeccb9dd9924d9b227766313f92937d159ed0b069672b517dd82d79aceec65281f488bee7917dcc347a99c6c925af3228bee31809287d5150010b46d5e840fa114fa108888d91c517dd82d79ac45f74a8bee7917dcc347a99c6c925af3228bee3180929775150010b06d60690fa108488d91956bb98cd963b92a08f3b8c3b89cd88bb8607050502830158416ac4aa156105aa520b53db8cb0528aefa27fbaa4550a4482d4612da50d2228c6a16a6d30b06c4b896d38154eab20c748418e7ba65607295c5254fc6d48aa74890638c2624a1804518842e11b836e3635628ceeb0d8d529b1a9e2da93088caf9e26692e4919dc89b1a8c3e84a2b84529142d52a7a423f0560a3dab0fc152bc6af1347983f0526a3da4488846f3926105a50f522d85f28b3abccb071df585ca294a52522bcc9e579930af3249c77c8abcc8c2924a26545b053028b48f960bdbab123e5295149ff685e48f92e91f2497b748a47c8c53c4a5164562f42c1edd0ed3bb3609b36b0eecd2913f9fc9a5e3bb33077664d366c89dd98c4fe4af70529342c1ce81d0367b628da6b0d9ed24f32f1b3d9246d3226cf632bc28d9516492139c4eecd826cdac3bb34a44fe7f26978eeccc1dd9934d9b227766313f92937d14a4d0b073a0710fabd8a8beac3eaf4863b25cfabc928be913eaf182c0952e05249e9c8aa4c0b524813120b36057a2ac86d5210da9e21b52e436a48af44890da8c2174a183451ab42c0fd27cea7f7129f960a3b2b0fbdd21f7b9e3ef72e7dee49476489f7b8c3e84a3484531e42c4fbfec2320d609026b259594929d2193397377126902644ddc460b2250c222d07448e3a0fbb055c15883ee9507dcf20fb9841f724ab824507dc60e1250cfa2ae01d84492259cbeb14abb5872fa90d774b9cbe924abb2272fa305f12b100a49c5d19492fd897e2ac24bf4a5f8a4492fc617aa2b1304a089a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part45 {v : V} (h : Model v) (hb : inBox v box45) : False := by
  exact check_ok h [] (by simp) box45 cert45 hb (by decide +kernel) (by decide +kernel)

private def box46 : Box := packedBox 88301703547640354764039089805512890000000088301725218082500000 135997106481390689560071560311025790267041150171228000002600000
private def cert46 : Tree := (parseTree 62 0x2c4c180b4f0b2c4941c7ec45e184634303c281420200acbc30652e062cbc25051fbc186b11b80c140a03080a02b292f831a6570d836ca6565a655fa655758952d8351a654c1944a20d481554525442c4caf7403073607dfab0c1cd298399e23fd2e60e648fbf4898398cb40a1d0482305b02678c72351625bd2ac8d45211a89e59d572de9236fc9827a9467a906068544b2a24a8326c0e2f56720b5a0c9a541933e83265d54fc8cf3a6088a518424507e3015d19b8cdeb819eaab27df484fbe789f7cba452919ea9127df1850a95be102a08a37c85a1d5811cfc8e1486d8fc8cafc8befc8ae868a5486a2fc8982649429a902068a3068456c81a9e96185466e337ae067aaac9f7d213ef9e27df2e914a467aa449f7c6142a5263a40a8228df216875604613efb033d5564fbe909f7cf13ef9727df2467aa4606930a152931d20609156990b07e869a4a3cd89a9dabd75657046428f33c6a76447ed209e51608f27d4531f42e88aa1ec5ba4d62a87a5550f3caa1e5c74d49ba4c8aa878c3e84a2c2482ea4523e42c542b6223607628c7ab0d81d29b039e36072e252a48c7a44d81c613da50e0240ed228b6a162743ea0212db056435884b695096cf212d97425b24ac8645096c60e225113240d122bc0160067f73a0dcb155715683729506e4f20dc979b852557122837230ed52888520901149b10b048af2393d9d8339cac4f674a9ece7d3d9cbb39c912fe51843a9468e903e88b200561a42d569ecec19ce5627b3a54f673e9ece5cf3549339c914f6718c0a9468e90bb88a8f085838400092826c701fd64a09a594133d28265f01fc8a0c68c2e54a4cc4812a45a1f8d0054f6760ce72b13d9d2a7b39f4f672e79aa499ce48a7b38c6054a347481f44547842c1c2001094136380feb2504d2ca099e94132f80fe4506346172a52662428922d0fc6808a0dcb155715683729506e4f20dc979b852557122837230ed52982520901149b10b048af23009413f10301ffb009413e502504f7809413d70301ff476e5464d9252d8a431ea2d0ce629427b3b06739589ece953d9cfa7b3973cd524ce72453d9c6302a5397a42ee22c302160fb8754b17f31602c7f257f1e231b7f177f127c11410c100a080809050b02d295b6e1c917120ad59922cb922bf922af340a4415a47245307a1286a920675148010b131ce880c23581f8eac308d4a611a78c234b964593200523f1d22611a34551284c9204e91701107b9d105d82c41ac44174a882e7edd160b4bcbac4191239b183249455e902de8b622b36564d62c4c93559358a426b13c4c4b043da5e6dd48c934893588c2834acc08188451b442d0eded8e33856285f2b0ce15299c29f33852fb72a485f244ce1469f42511b241a72297321627fd5d11358b1324d564d62909ac4f1312c10f6979b752324d224d6230a0d292d120621146d10b43b7b630fa11448358cc4f20d63247486c12ef561d21a53a433c74865e7394c9a9c925de913a43182b09435e902748b80a5a84fc78e33c604d3aafb6993b697bb6962cb5489a748f6d2611e251c0477028a321686ac8e73ccb84f0363ccb2bccafbccabae9294f028bcca6093a50b7a408fa28cd21160a06a768b212289b059cb588a2695144cfcc82c18f99759cb22483e3066128b85205d116c496adaf8f1c678c09a755f6d3276d2f76d2c596a9134e91eda4c23c4a42048ee0514642d0d591cc23a7625cb2ac803528e73211d39e2e592239e904988b049b61a3d44e24c16afa8993a897ba895d6c48982c8f51260a925197a41ac215935ce929e83308b2c9b251e229b1e9b17a611350c060a0a08a1f8c048b2989698795072985e304d98443c3034281022ca507e84e0358246fac380d4a701a78e034b9c069248df22701a33782874520ec0ec06bcc9d4f7583682ac53dd4aa7ba7d4f74bb68291b414c14c4a338485803a0e9b3eb2dd3607722acb74d216e99e2dd33054f24cee4488e1252a845602d08353073417b0876f58d05e95a0bcf293497876f23bf8983389479a9124cde80a5ba6c0ee45596e9a42dd33c5ba65ca9e499dc8911c24a43d48ac05a106a60c2ca5627412acb295296529e703573a0922418904f88a8c0724a7e2a29fdec19fa5627f7a54fef3c9fde5d3fbc933f491ec94c3e84a297482ac4525842c4f94e823d34603e59344aa045343d342ed0231218201410101005619b8b036e95866e294cdc4f19b89733712685be44cdc46097a50bea4500c6223fbe38fbe32fbe2ffbe2c7be29142191cfa4c2594a1014818f42a4d152e05beb60eefeb16fad2adf59f5beb2eeefe47e653073128e1d2243a3f1acb0cd89cbaab2c3348586678b0ccc16199339752234698408952226501ce9d6c65ffd63a75a574eb3ce9d65e5ffc898028c2c44a3ca487b02a26a39e525e762628aac979d212f39e25e7304bce4cc51489e926101251d0a4508a52c6205bb0542158816e9502dcfa05b9840b724a84244d8ec62742510ca41a12158dcbaf81cf8b139f14a73e278e7c4c1cf8924b5322503230fa128621209b90a946cba89d3ad89722ac74eb4b3b4bec26e79d3acbcbff916b8318c6295224863d0950292e82e5d60788aacb9752172e9e2e5d2e4f464cf11488d1a530043402d07f4c371c06b048df58701a94e034f1c0697380d2491be44e03466f050e8a41d81d810d8d3972eb03c45565cba90b974f172e9727a326788a4468d2912121a01683fa61b15a35830e7ac75b6b568d4aad1a7d5a34bb84291cb54c1774a3b9483a03b0f90b6b2e85629a0ec2826d63dc5a57b8b3cf7165e826c894f78c26a4a40148a2825fe526d16064eab09b45293689e26d12e4da248c9d48a1b260c7250a1247a02e60112d206a792331147cb135435651f294a3e4f286ab9aa1911ee48260453303925b22713c7d0b62357ab18b0958d5ea95abd4f357a976af5251612466c130fa1286992090516d38d0c81abd58c584ac6af54ad5ea79abd4c2f3d938b09227d09434c904828b4a89d844b182c5cd8562c60a558c13cb18261399c9b9b09133e4a15f481df45a12d4bae48971359760a2eeb0faad29f559e3eab2e7d564d45dc89f558c1a84a1994813b45c00bd4e758c162e6c2b163052ac609e58c1309cce4dcd84899f252a3a40efa2d096a5d61114b141eb61042eb1904d2b2099e641331042e44f2ac6170a51292410022d868ad45931cb031b1584c729498e4f931c9826392663624779530b9928ac91687c4d711cc258cac5ac73094ae61279cc24bcac5912f69184809477490f00b4421c54bcc1ec40958aece60f4bcc1e7b983cb812b15a3625e3219d28e35213651685b25620de958941ab07c9b58bfb2957f64f2fec985fd926f93646add313ed2a87b04241cc258cac5ac73094ae61279cc24bcac5912f691848094774908c08b4421c562b61cc69cb21c961c7a1c629c45ac302828102014168a4a9c449bed89955ab2d2652155484df6789becc137d9332ab222c49837c956a0b61fededc707ec1247561c1fa5383f3c707e5ce0fc9a48e91318f1a6b09832c942ac902a68b8086844fadae245d2af5b5935b57b5b560ae14c8ba48eb6a68e2a51a6a4087a2d8811b162226b058cb58889a951134fa2269858cb23b3a9828c9446e91ea0b920762318d964bf2c0c575612fca525f93e4bf26097e4998ae91e014c2e14a2b445a1cf2224d737122f959ae6cbae6bc730b13b6ae8e8a445f2475cd306052b3020459179c0899d0393cdb108fa10c44432420fa11448c99045123264045acec0ec15616b3a52d673c5ace5cb59c99d82912d671a26a95fc1023c8a500780a8d60e491ac4be1559246a5248d3c491a609234997c2916bc4c21b4a75053502b0e9380eae171e256cae165ae15f4ed585f55798652e2551ae14c17c4adc08da05ef0226c40e4e9dd823f0560a3dab0fc1529f829f3f0530a3da46781337c2882d22fc144a90ec49902afa89c4982d5f51327512f7512c751299305914744c19a4a377484805b0f062cc248d625f0aac9235292469e284572f852239a904848a320724ca25224a12c0c09561284a525093e4a126094249981291e764c2cf4a2bc45a1c87144571162e25eb15c452ab889e57112ee25e44e6546145a5169246b81514e2b62a23278d90b5b581d86ac2d6d4a5ada78b5b4b96b6933b0d225ada32682b78220c17900f019b0c1de51c5095c3cf9b2ee996ee97eee95de714bcf946ee9305d12849123c017fc089d103937acb8aa4dc4d71c090e55ef7326f72f6acac4a8bef729121c91dee4c2004a1008c20510542e0c4a44e315160803ab0c545298a89f315130803a45739320c2866521a8145010ec4ef052ea4dc4d71c090e55ef7326f72f6acac4a8bef729121c91dee4c2004a3f848c20510542e0c4a44c20e1622b6d8500eac8385290709e2abf2236a904788b04ea13626ca2c51a7561b28a536513ddfcae8d3a44a22c60e525184a4100a1515c4af29e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part46 {v : V} (h : Model v) (hb : inBox v box46) : False := by
  exact check_ok h [] (by simp) box46 cert46 hb (by decide +kernel) (by decide +kernel)

private def box47 : Box := packedBox 88301704578180689560039089805512890000000088301725654452500000 125424006481391012842062945110274230201228112108428000002600000
private def cert47 : Tree := (parseTree 62 0x210c01ca6d090287a206ed05ed04d8444f438342804140c0b0a230312ca2254f1e5b1ba217a21377110e0a0105a1da8d8cd1dac76a34afaebc726660f5ccbcd1d9157eb1884e945008b41474e484abec48ccd612afa5255f3c4abe5f08148c254892af8c2514a15d4519742b4c9b8a032576282e2acc95d211229e32572e64064d05c488fca56c82c88c5c5734989c15b04a155871fa9063178e3f4b9c7e934a152271fa34625285a516c0b9d39ca8c58963fb070af58ad5e955abcf2b579870af22716630a052874d1683e8f12dbe958c891ac6fa54adf4a79be94c2dee9391232265c987d0944b48b4a22f2046202c0fecd61880a531013c620260c40499fd9912645187409470c8a22885639a2a884fdac69fdc13ccd61e76a53ced3c79da60f3b49a799912f9318902942ae85638cc6a0f116c272cd63c45a5788b3cf1165dd1c494e59913364a2f745db02a1b29ead44605b626c5b8a2e381746ab23cf48479e788f3cbdcfa917469123cf18472942c48a30c8581fa071c60b2c0fb6d6182ca484e5e30592e60b24cfb6c8982c8d14a4a131452503b04882e73ef762a3b6b0fbdd21f7b9e3ef72fb7ea4a3b647df537ff930fa128c2114ab50b13e91308dba5823b0ac36e94a6dd278dba4c23b0919244ccf0ab205ec03a11a07cb62eb610132b18bad2b1759e62eb2f013244af2c60f7a50de22d98250ebab169f4228911b3c89a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part47 {v : V} (h : Model v) (hb : inBox v box47) : False := by
  exact check_ok h [] (by simp) box47 cert47 hb (by decide +kernel) (by decide +kernel)

private def box48 : Box := packedBox 88301704578180689560039089805512890000000112108425654452500000 125424006481391012842062945110274230201228135915128000002600000
private def cert48 : Tree := (parseTree 62 0xfa170444ed609b4eb113b5214cae22769744ed24a5b244ef5460aca5480b70d3982fb0238694b61495dcbc5916712d84ba5b0932819222909c5aa942268569b6ac00b132c18f4562c4ca44585b58992ed4fe47dc9306ed2a047ca438bccd868cb62df5a45beb3c697a6d6facbadf59242c323601c3989541a1f0968ecec0cb3d63c45a5788b3c77b66de22cb9bd89260d922ea4984b69542d6159b1e7ac0a3556479ea4522d371e7a5da7b493404911124e2cd4a921bdd9176ed6043ceb1dbb52221d9b76ed2eb1024959848f207929a5491d6672a15cb03106967fd4843ba78f5c4e33fe9767fd266ea24471138fa129b40ad4cc670a7e8581da6ac9fa14913ee7901cce4fd0979fa124f77a44bb6c6383a5509a2ab425202621e65121f8dc4994582329ab3619486c325cd8649a3299136191828695202b340ffc8e3fc8c9fc8bdfc8b1fc8a452a24749930969286390a535d4b011f1d82ea7ab47c7488f8e7a10160dd24baea791d504c17e4a9121c96e3bf163ffae0eefeb16fad22df59e5beb2eeefe44803460e625486fe5b5a74db129f1613966b1e22d2bc459e788b2f396644a824612da548bdf106a08ab0549d58822a910454f208a98411526a93a44a0246268250f82150e0eb783b76b19a9b58edda91dbb4bcd4d912fd51855c94b60504a3ba8a69aac4d35529a6a9e34d53069aa4d12b48903f8c3e84a1294295250862788b625ea2b1e22d2bc459e788b2f396645bee46321a54095ea64253ff4520d50d8229eab3543486a865d14f48e3f260b3a52e01408471471c06b048df58701a90e034b9c069248df22701a332029440e4092ed9ca2b581a6fac28ad48cf0bc515a5cd37c8efd260c8a508022e30112ba05a79e2611ba2b13dcd61305eb1d44523a8897982f2251a6309292a09de439544bd834c5ac512f48a25e7944bcbb4c591a154c1214a750390f3e28b66bb610b16b19aed2b35d9e49312f0b1647309305b92a065a0cb4b07d89cadac2c1f48583e5ce56c896222b1280e089f42108c0b6c4a2).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part48 {v : V} (h : Model v) (hb : inBox v box48) : False := by
  exact check_ok h [] (by simp) box48 cert48 hb (by decide +kernel) (by decide +kernel)

private def box49 : Box := packedBox 88301707440090754186000000001430740000000094342025159372500000 112444309740690974069031578505344220283906115464426500002600000
private def cert49 : Tree := (parseTree 62 0x2690860d85d4648283ede39b431b426201a1c154415b8a48bb0fe66c596d4ab2da788a3ce2cb698596d2684b64748d34fa1284a120421175357ff01059c4922d83f9b6165ba52cb73d146b8596e60b2dc99097916914d1f44a940884051f440e4f1f5623eb56097aab0fad529f5a9e71f5830772e7d6a4d2f5489f5a8d1644a2294829145c07030c7a8a714b1f61da4d8c0669580ccf139e9c60332ec0664913848e1f269ad2514840f721e8668f7438e9b029995842a6954205238e99f2b7b38e3a661c74c9aa8991225f1895c943c2902908ba0f927965c12c491b559704a42e093c8b6b85c1260b8249969191f0e4d2f84a32548b18fe76c681b62701eada06d2340d9efce5c681b2ed0364d5eac8972b8c4fd4a12945b18ace8e217761116d242ee9485dcf6832e10bb972177248f6a2e269c2d4902108af60783ad581e7d08a23d914489688c0c4b808a48c95fc91207ca4728861284d60495c455830402804238204762645ca1ed6408e97f257c811cc102393269122408e309992849d23c4146090b53223380896d89cb372796128da5aa15f225b3044b64c83848912d8c1f44a2c081f440c4e94f223ead609796b0fab529f569e3ead307d5a4d2f2c89f568c3334a5908a1b772304143606e2ab2fb1ad050d2a0a19e251731c2cae82864d3bb48a0a18d19b4a2174822245d0758ae72e57148d360be22ad3a752a74e9f4e9d306bda4f161497c448a74e8c2064a2fd4820645d0866d6b2473625826ac91cd212399e24733048e64cb04c892398d2754a33248a1ae22ac38816288a6ace20529c409e38812e71024d114c89c408c3364a91ac8b0e9c370bce6c9c3658765f14c5e9c3589c353bce519c34c1744a18e481ac451c844d1d21dc4427b228c52c38c12b652c32d2c2fd2c2bd2c2964128d2c260b3a5085240802288da1140a06a6ba2212073b03c515922cd681ce95039cf745ac11e99740e7269cfa45039c68c9a510ca411022e83db103a63db0b086c466b5698f69531ecfa63d984c7b24b8f64531ec60eea518924100a2e0497d8590ffb1291d5643fe9087fcf10ff9821ff26523a4487fc6121a519c2450c699664e7b85eeb64e7b2c47af8a02f4e7ac4e7a9deea8ce7a60baa50c6a40d7228e1a268e898721a36b13f655668da90d1b4f1a3698346d267eca44d1b46137256d82d0c372c71f8eb04c53587e3a94fc74f1f8e983f1d2698a644fc746198a5308450da04781e3e85c12571c4d9ad834eb7181b4a491a530f53dd88b8924661248c9925e919964d3e84a0b08d4f5aac2258f62b54e0e32d261c694c38cf10979c30e33061c64e5f94578538d0528a8229c0b53782700975d8bb638703349a57a534af3e531270d2bcc1a57936be51b9c4f3f94a9302c01d1a862475627feec12c5b89e1a591b52a9a39e2fd338c8da5d91b499a22916834d5584a3408d0e2f02874cd604abeb08e952a894a474cd3e5e0a71d334c3a6693546323ede9a9ce9439c902508ba113bf165346c48b25594d1a429a33c70cb8534660a68c994ea91e614d2c64a31148b1901b8c3e84511ea1a443503625892acd40d21a819e47c5c3503306a064cd50c8924f8d3884ac10511142c1810f4ef6570f6569f6565f655ef655cf6557f6553cbe4e710a14d48f105b1d6b12f4a34634c60d25c1653804a0a398030c622e01a8e182814020581ea1a50461ec4f89b8849b08c3d2d37afa632e118798230f27576a319a9a3e8942a10440a3e881c9bbe385b58e24226af6b1936b17f6b1636b14c844c8ed626927a518a2450c2b4164b0385ab364b032cb02fcb02c4b029dab2888626c2a260b5250c0a40d0228daa268e8b3f212dab12d99564b6a9096d4f92da9825b5265b3244869348604616c250d02e68160bc49e71207d518e755c6079b2755967557e7555e7554af9144489362cd3056d2847523ec144cd08a3503934ebc8b6a1c484255ed4326d42fed42c6d429908491da84d24e4a31448a184c20c98270b7f6c982658425f1405e9825898253b7f519824c1694a180481a1451b544d1d08dc425af625b22ac96bd212d79f25af304b5e4cb64489162690ab8c2d84a2305cd02c177662e40fb607a5eb22cdad03ed2a07d9edab5825a52e81f64d3a548a07d8d1954a2194822445d07d51a72c7d0b821c66b138bf4a717e7ce2fcc1c5f9240c1226caa34fa12a136363838cdc7dd1978bd7f8bd638bd4881848ecaa68fa250fa204a79b21123ecb147d94a8fb27d1f64ba3ec9251fd2242323485ac623ca5148450514c04328eb15f6559400d6ca3a959474fb28e98651d24e6c6448db46187251bba4150a2e03bd565960eb1324956582294b044f9608982c1124649244a8cc6984a51dba450e2a1561961b139ed58658694b05cf9aaaf19619832c32673da44cb0c61b7a51a9a2d906e8c21731b134e1565cae94b95cf972b982e572469c244b17c6998a548e20ed71d49b142d758752694ea4cf9d49983a932485ae44e05c6a04254903b3e832c2b173d958cb0a959614f32c298658526e7b2459614617ba51642415fa2d8155113a518969926f5c62d5b26f5966f57dabd60c395e6f54af1d466f53458d2bfc204751448508a15039347160b679c483bd5ecf326cf2fecf2c6cf29907791d9e4d24d4a31348a184188c98570b836c9856582b5f15a5e9855898553b83519854c1694a180481a1451b544d1d01fa4259f625afeac967d212cf9f259f304b3e4cb5fc892e2690738c2d64a2805d002c176678e41476080d2b1d11ad051d2a0a39e41472e828e4d3bc48a0a38d19b4a2174823445c08026e72c7d0de2271cb02b995db8549c729538e4c271c9329e1229c7230fa12868169436a88938e5815ccaedc2a4e394a9c726138e4994f0914e39187d094340b49ea804143eec1690d70e3b550fba518060a1f73143ee4d5ad48d0fb8c8164a3605b04c738aa07b60b2e2b870daa81ed2d03d98a07b26abd64681ec6402251b02d022f9a3c16db104ddbfc00dc5dee3e37540bc6e7299dfa105e37360178dcd302f50744178dccc506b1563accd58df92c0f935709d3537e4a56fc930df9248ef648b7e48c5954a2605a10484880294d3c6d36d7014a69ca0529a6c014a69a769b6440a534cc280115d80b235ac99c2394078052c77dd591ea847280e511ca036047280d308ffd34447280cce963152379b2df1b1ac1aa8572032aa8d8d4b1b1a6236349951e918d8d19508954a0b43e5c4c8e156c41bbe8f0044743b81f43de52e2107d0f7601f43dd2044743441f43dcc61751543f2188a291217805d4a1dcedfaa852242e514890b6052242d30abb4b4452242cc021ad72a47abed4294d58ad37aea5354b4a6a6294d49ad3791a53519018944d48b23eefbe2c4615d0615b9bc29bc09008aa04c8b2586dd374a6351164a57b3617d533045924d1b945f3d3665530af528bc144ad0b531e5a81879c511dc22b9b9a71aa9959506d4c532a990928d32a68e0a53281113a06272fcc16e538cd2381391aeee66a2edb4b8aac05db660bb6c9a55a8976d8d3f54ae402c011bf0ace871f9b6bce864ce85fce858ce853f9b51ce84d22e4a2ea48a18d4c2c91270af86c912659125f9125891253af8511234d7ef4c15e4a17448194451cb44d1d06e44229d6253b6ac8a752114e9f2e4f30453a4ca76c8914e8d2ec4ad90515542b179e6ae3d9d6252feba251a8f67529ece983d9d25854a27b3a351952a42d2e920f04d188b342e2b94d9342cb342bf342b0a60a68e2a574aa33429a2e8959411d00a200844e881c9a028052d6e16c6d92d6cb2d6bf2d6b12d6a76c6a22bc9b01a982d894304903488a36e89a39df1c9ab8e240a2af571935717c8f04c6ae29902891d5c4d2424a31148a182886c24f5625962ac93d52127a9f24f53049ea4cb2c4895726fe626165251902ea0160b9ef371f42188423b7416).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part49 {v : V} (h : Model v) (hb : inBox v box49) : False := by
  exact check_ok h [] (by simp) box49 cert49 hb (by decide +kernel) (by decide +kernel)

private def box50 : Box := packedBox 89088507629360771051000000001607860000000115464425303682500000 112444309740690974069031578503476040283906136586926500002600000
private def cert50 : Tree := (parseTree 62 0x280c008a68095608e807a806008515846803048280c200c0b09330752e4f299325931893132511930c160a0802a0268c45dc071a02cdc065dc05fdc058dc053214323734983a29474108a0442e8189c2408489b2c60a9b113652a26c9f44d92ea6824450d3502b461f4254484502af6741224b12be1564892909124f92249824492657c24726935943099928ddd22c69090b0b70d89babab2dc34a5b867cb70cc16e193375723aa89a7109860c94260563456d9c742ec118fd61d0ba53a173e742e60e85c9a31f913101187ae94252902808563af21a1308e25b4ac138d55a056a5c565e40ad269c6a4502b467a05119a45044b9339a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part50 {v : V} (h : Model v) (hb : inBox v box50) : False := by
  exact check_ok h [] (by simp) box50 cert50 hb (by decide +kernel) (by decide +kernel)

private def box51 : Box := packedBox 89088507629360771051000000003476040000000115464425303682500000 112444309740690974069031578505344220283906136586926500002600000
private def cert51 : Tree := (parseTree 62 0x441848973394da125a0c1508da068b85050149cfce14bedcac6d5cfcc88ecc3cfcb0244a7ab6a49f6a3cfc9846694f41036a85a9aee481d42e1004ddd42ca02427e726200947a85306c12910221c088e102d3b21a0a226581ceaae256f59113297dd57e2264c2fa091690518c2094228914183a6105902c4b71b8a4c559640a4220f3c590260b2049977491b5f4c2814a31a48b17dccecefb713a5702d0d564a82909504f92a0982541265a1a47ed930b3d2b340ac5e2d03982758f6cb7199dab2ee14a637a90a964fb04e9850ed22a0e23129528d4d20c790b09ee9394cde580b971eebac33794a66467ccde4c19bc923e052266f230f7928a0120c390b06e9c141658d81169aef956c44234b540c99c0beb2c661658c9a0fe9159631874895ca118054350e61d6c09bb576b5b51875a5b1c6030eb3061d64d82d44c3ac6211251e840fea16031d51525).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part51 {v : V} (h : Model v) (hb : inBox v box51) : False := by
  exact check_ok h [] (by simp) box51 cert51 hb (by decide +kernel) (by decide +kernel)

private def box52 : Box := packedBox 88301707510030767413000000000600620000000112868926500002500000 112444309740690974069015789202972420283906136586928000002600000
private def cert52 : Tree := (parseTree 62 0x13a600c58ba4f3a4b3a3e2c353a24b8231c181e14060761f43688a032c1939b0a32d3a80ca550193e5c30a03248ce3c89f498c3e84a12088f03c52cc8224431617a0dc4076b110c52e7f2fa218984431246fb24510c46123a50d0a1da78dd802433b029d6e4ef35890ce94fc44fa43398486724a85645219c62132550f8ec8801d725e16e1ebac7ad601d725cb20167c0eb92d803ae4b480b47cd1d14519c089542287641fb3e2ce42c08eed7185eac67214a4e9a7d9c84c339093547722ce4230dc92878d0ec12c1e1d6d25819bdaecc2a5b494ab240b692616d24918f1915b4918a76954075d9147d6ec122ad60b0339f5ba53eb73e72ae60fadc925a59198082f543a04394cb022ddfc18285741e8ac022ddf95a91cf8116efb0045bbe9723791022ddf325492896921aa10f0730e8300e7a3f0a07b5db5deb00e7a3e5b0853e073d1ec01cf47a405eda68f5f08cf7b4a87943b1c210ce5c5f61ffedc574eb1717d291999f5c5f30b8be492e948ae2f8c3164a23443b08bf828022ddfc18285741e8ac022ddf95a91cf8116efb0045bbe9723791022ddf325492896920b010f08da0b156d32910245bac4b5455916ea422dd3c45ba608b74996a89122dd183de94622908c07631b57588af6c7661b3b759d15ed2a2bd9f62757457b246d4a4515ec61b6257d81d816e0b40aaa30602eaa25021faa186113491260116e0c110aa130e586ce37123dac4c394bc96be98726130e499fda914c391850c9410102c48789935b80ccaec092357187dac66574a4cc27d995cc332b93558722ccae30d912a44205510f0200b29d30e5813c7ae40f6c4c394a700be98726130e4917d6914c39187d0954a4656c4685ac0a46d76ad349a16a59e060342d30685a4dccd44d0b461dc250862158018fd513e3b133b5564f8e911717fe1d789f1cc13e39233b5224f8e3091d28d0922c6a34cb0ef3d891a3721ceab3bcf4a68327cef3cc1de792480522779e30db52a86903d39717d8edc371c7dac5c5f4a58b67d717cc2e2f92546922b8be30e21287090ec1540820e9ea1a5044d6c4b2f559135a4226b3c44d66089ac9165e91226b183c49460e909807631a1ad85916c4e79d59645a52c8b3e579e61d294fbed48e79c896458c2d24aa17ed8ae158460e05c0c53844b8430d6235a182815067184896ad94e712b81167068e050381407a869410f9b0da56e9506a21f34a43e66087cc9a2aa890f98d2d34a11542a4ce52a02efb624192b9cada8bbed2977d982efb27272a25df634fa12bbc0a9485fa88a1a581246aefc46928694b78cc050d260a1a499412894348d35c4a14a42b01bfc8a354b624a62ba085a8d52d22f3309aa598354b274eea26a96351b92859522c63380b0f6758923dae1e66a3d9d4a7b3a60f67491057913d9d1a8ca95209ba5d05822a813c8e7120a55791cc991cbe746a632394c82948e472690b2517b2450c28306161fb1398356558296fc90b0fcf961f982c3f2673064498bc616825298158b863470a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part52 {v : V} (h : Model v) (hb : inBox v box52) : False := by
  refine check_ok h [] ?_ box52 cert52 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box53 : Box := packedBox 88301707510030767413015789200600620000000112868926500002500000 112444309740690974069031578502972420283906136586928000002600000
private def cert53 : Tree := (parseTree 62 0x7d0c420318cb980a94ce92ba114e8f4e8c2508c68689055098417917e2b030e558d36d65f8a94bf14f97e2983e1b2260135e0c52a8741260d1663f2c103dd618fca5a475feb55e31f92e63f24d03dc898fc8c58097c082da43c03cf6e727b9626746ac9ee5213dc9e27b9304f724cce8c8ed6a6111251bf240c81d8c916b61798b13d5956498e954d5917ed7c8cecf1798982f31267ab2448a5c6153a558c6ad971a7db186e6b34fb4b69cc669f67cd3ecb93bc9134c7185f4942b28d406fba90587d1b87d16c84dd7609fcd89bae949b751bb8af9f7a9e279b304c7a5d0d14cc3648a1818c3e84a9e08d516d7e21be713ac56096587c829489751c9aaf95eb9e3e4130da2645e644f90461c3a543043081726d9c501915b02f0d58e38d6645695688cc8acf9915983dfb23700c5088741260cd66f52c101fd61bd4a512a63ab55f223f3c6f525ccdfc9a1699137a9190e1059687807b09ce513ac4cb8d5944ea45265ff285e289d30513a4ccb8c8f70a6124251c8a458d36e16185fb13d15564bfa95585918b97c9194f185f9830bf267a2a448eec615f2558d32c57781389d08b07726c58154a54c28d563cf8a22f2c0a97394522a316312692843d2301c007a19a7d8e343633e2ab669f4acd3e799a7cbb34f938097225fe983ba947e49165343d8a8699488131f96081eeb0c7e5298fc9e31f92e63f24d03dc898fc8c580952082da43b05c9f4726b96264aaac9ae52135c9e26b9304d724cc9548f1826116a51b4240c8358bdc6d61796b13d5556495a95505918397c8c44f1796982f2d267aaa448a4c6153a558b93a170e0f318530042c94256b22941e941828145611300d640c110a03080302e250c4bca650959c8e507e50609050e04648344c2a8a652205159c4b87d816e9accb46b36cb4a6d9678db2cb9b6593473b226d963284209e50f016df89c9c858996eab2721484e427c9c84c13909332dd23be69a4fa9470a9143288a986b2ec516ad59390a573b6435973c6b2e60d65c9a2d59198b4d6e34c2e14ab18fc0ae30d1620a5461a2977398cc344f9868974012dc95130d11a6ac95ea0d607c299048f50d2826696263daac99a5213349e2669304cd24cc7b48f09a6114a51b0a40e8358bd92f61783b13d2356479e9566d91b357c85b4f1783982f07267a464489dc6152a558b9233763c38ffb35e23b2e23af623abe23a97fb28e23a68e02512ca35012a9b41abbb02d055987ad66aee94d5dcf1abb973577268b0244d5dc60c04d50413a21e02ffd1392).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part53 {v : V} (h : Model v) (hb : inBox v box53) : False := by
  refine check_ok h [] ?_ box53 cert53 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box54 : Box := packedBox 88301708111040812903004380503905220141953093278927250002504529 100373009740690974069015789205344220283906104105928000002600000
private def cert54 : Tree := (parseTree 62 0xc4c5ecc1dcb6b096b062b04d7c454430442a4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part54 {v : V} (h : Model v) (hb : inBox v box54) : False := by
  refine check_ok h [] ?_ box54 cert54 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box55 : Box := packedBox 88301708111040812903004380503905220141953104105927250002504529 100373009740690974069015789205344220283906114932928000002600000
private def cert55 : Tree := (parseTree 62 0x2b4c1fcb61c949892b462b44d88450c30402a4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part55 {v : V} (h : Model v) (hb : inBox v box55) : False := by
  exact check_ok h [] (by simp) box55 cert55 hb (by decide +kernel) (by decide +kernel)

private def box56 : Box := packedBox 100373008111040811104000000002972420141953100373026500002500000 112444309740690974069015789204158320283906114932927250002600000
private def cert56 : Tree := (parseTree 62 0x268c0ccb920b26894f47e6862684de844ec303028102010170).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part56 {v : V} (h : Model v) (hb : inBox v box56) : False := by
  exact check_ok h [] (by simp) box56 cert56 hb (by decide +kernel) (by decide +kernel)

private def box57 : Box := packedBox 100373008111040811104000000004158320141953100373026500002500000 112444309740690974069015789205344220283906114932927250002600000
private def cert57 : Tree := (parseTree 62 0x2b0c180b848a6b094b072b062b04ca04578304c2a8).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part57 {v : V} (h : Model v) (hb : inBox v box57) : False := by
  exact check_ok h [] (by simp) box57 cert57 hb (by decide +kernel) (by decide +kernel)

private def box58 : Box := packedBox 100373008111040811104000000002983770141953100373027250002500000 112444309740690974069015789204163990283906114932928000002600000
private def cert58 : Tree := (parseTree 62 0x3e86d116cc586e5b6aaa362d98a5293b3fbfab6b662616cc499c1d912803187d095e8078aad10849296c2c59b5121b1252d290919fb3e5b494b3092964cb4cc890148c3244ac403c4f4fcc07d29604bbab5d41b1f4a529c4b9f266936fa5261f4a49a6979136eb18aba9429e878194c25016bcf7801b83bdb541eb02d79ee50523d77c0df45db0b5e7b602d79ed30702bf4413f3dcc7caf142fe8bb7487a3eab262b91ac0aaed6925aac5c8d4af2abeb91a6172349a3af915c8d1855494546876091460e7d08623d9df08069e4785f4aadb10158069e472a7339f034f23600d3c8d3029733440d3c8ccca34ae4087b843c1ff4e456c95607c46b5b59a5b25528fd304ba2db64a986c952668ce45280462fca55819d1952297b034bd588a5e9514bcfc65ada29798452f2686a244941c67385170416aa1e01baad581a791e17d2ab6c405601a791ca9cce7c0d3c8d8034f23480a5ccd1034f233328d2b9022e810f0724ffb02ce20f00347dfb7705d6059c41ca0a8ecef81aabbb6167106c059c41a60e4a168828fbb98fb42285cd171e50f47029b38ba5d8731b6974ba92e974a588c1c08b65d2e60ba5c992c27d9850cda1d8e610e7b1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part58 {v : V} (h : Model v) (hb : inBox v box58) : False := by
  exact check_ok h [] (by simp) box58 cert58 hb (by decide +kernel) (by decide +kernel)

private def box59 : Box := packedBox 100373008111040811104000000004163990141953100373027250002500000 112444309740690974069015789205344220283906114932928000002600000
private def cert59 : Tree := (parseTree 62 0x244c28cb6e0912c6ee062e04ccc303c2a0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part59 {v : V} (h : Model v) (hb : inBox v box59) : False := by
  exact check_ok h [] (by simp) box59 cert59 hb (by decide +kernel) (by decide +kernel)

private def box60 : Box := packedBox 88301708204270836048019258904255020000000093548026599442536587 100373009740690974069031578505344220129812114932927250002600000
private def cert60 : Tree := (parseTree 62 0x288c0c0b83ca4449648913478e46e8862884d4844e0343c2b0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part60 {v : V} (h : Model v) (hb : inBox v box60) : False := by
  exact check_ok h [] (by simp) box60 cert60 hb (by decide +kernel) (by decide +kernel)

private def box61 : Box := packedBox 88301708111040811104015789202972420000000093278927250002500000 100373009740690974069031578504158320141953114932928000002600000
private def cert61 : Tree := (parseTree 62 0x120c568c020aa8c95a88a8c79a460705154468c34482804230).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part61 {v : V} (h : Model v) (hb : inBox v box61) : False := by
  exact check_ok h [] (by simp) box61 cert61 hb (by decide +kernel) (by decide +kernel)

private def box62 : Box := packedBox 88301708111040811104015789204158320000000093278927250002500000 100373009740690974069031578505344220141953114932928000002600000
private def cert62 : Tree := (parseTree 62 0x71ee2eeb6c0a8c5748434bf3ba434a53e596a6df9dcc3f3b933d4722593e357c528102341c66d2225b2106e58ad73845f36c615a68aa52d893c43ce6d3454c268a932b5522f029a7d0946a11aa98a2045d42c7d9dc2c75b4dddad35bd292a99ed345b4d6f309ade4cbb0c8f45269caa514842981f27554304b9b85e0364b9b2b872f932af4b9ac4b9a9de028cb9a60b1a50c0a40d3228daa268e3f6a22c17b196770c916d7a06c6afd4a7b4e789b6cdb57e976afd268782448f646a5ca518046481f079f4745837b05eaf5960de96c1bcf21719bb06f2f60de4e591489afc8d7864a31c48a604c1b1b7b0633762284d4c66e958cdcf21c29b63372ec66e4cd6648e1aa7aa4a52a045817452332fdb1a04702fdb56f40295e804f1bda9b7a0130f4024d78948d00a6a26a561840ec21e8340d4598dcb129295650d690a1acf1382d943598286b265a6e47ef934ae128c9522c69a2e3154a58a038ab38df4bc4ac8aa527ac796d54a4baa949352eb2258ea3525d2ac682eab971bd8746b62e37a55c6f3c5c126d71bcbae3793435d228249a5ca9472a9027e8983b1975ea4fe2a3224c363d08d2498690930cf94189b24c33049864c8bd4493547963255a015801191306).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part62 {v : V} (h : Model v) (hb : inBox v box62) : False := by
  refine check_ok h [] ?_ box62 cert62 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box63 : Box := packedBox 100373008111040811104015789202972420000000100373026500002500000 112444309740690974069031578504158320141953114932927250002600000
private def cert63 : Tree := (parseTree 62 0x4cc5e0c11cb230963078c86e3062304dcc44b8342c28142010174).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part63 {v : V} (h : Model v) (hb : inBox v box63) : False := by
  refine check_ok h [] ?_ box63 cert63 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box64 : Box := packedBox 100373008111040811104015789204158320000000100373026500002500000 112444309740690974069031578505344220141953114932927250002600000
private def cert64 : Tree := (parseTree 62 0x2b4c0c8b868a4ac9608914c7d8472b462b44c8444442ac).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part64 {v : V} (h : Model v) (hb : inBox v box64) : False := by
  refine check_ok h [] ?_ box64 cert64 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box65 : Box := packedBox 100373008111040811104015789202972420000000100373027250002500000 112444309740690974069031578504158320141953114932928000002600000
private def cert65 : Tree := (parseTree 62 0x244c0e8b1d49470924479046e445e444dc044643424280420180f4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part65 {v : V} (h : Model v) (hb : inBox v box65) : False := by
  exact check_ok h [] (by simp) box65 cert65 hb (by decide +kernel) (by decide +kernel)

private def box66 : Box := packedBox 100373008111040811104015789204158320000000100373027250002500000 112444309740690974069031578505344220141953114932928000002600000
private def cert66 : Tree := (parseTree 62 0x280c0f0b830a6dc913879ec72dc62dc4c402a4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part66 {v : V} (h : Model v) (hb : inBox v box66) : False := by
  exact check_ok h [] (by simp) box66 cert66 hb (by decide +kernel) (by decide +kernel)

private def box67 : Box := packedBox 88301708505930859326015789203296370141953093467726500002500000 100373009740690974069026641804320290243829112135527250002600000
private def cert67 : Tree := (parseTree 62 0x124c5acc134b514b2d094987ed0621c45e8302c281c0ec).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part67 {v : V} (h : Model v) (hb : inBox v box67) : False := by
  exact check_ok h [] (by simp) box67 cert67 hb (by decide +kernel) (by decide +kernel)

private def box68 : Box := packedBox 88301708505930859326015789204320290141953093467726500002500000 100373009740690974069026641805344220243829112135527250002600000
private def cert68 : Tree := (parseTree 62 0x288c0c0b804a9049588913078c46e8862884d684518303c2b0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part68 {v : V} (h : Model v) (hb : inBox v box68) : False := by
  exact check_ok h [] (by simp) box68 cert68 hb (by decide +kernel) (by decide +kernel)

private def box69 : Box := packedBox 88301708111040814500015789203287800141953093278927250002500000 100373009740690974069026414105344220243598103866228000002600000
private def cert69 : Tree := (parseTree 62 0x390da440b644e78b1af8d5932cd739e29673c4f4e78979cf12585724673c461f42527d2428aa2e29dceb1273cb157c758996d69cf29539e4f273c974e7924c2ba4539e4644844b829f421e26fa4902663b0c476c46b556998e95331cf2663974cc726be8645331c60dd2514fa411aa2e0294713d5f386aa3655f32d5f2f55f2c24829b17296aa28d5f260b9a50ca240dfa28e82268e45c222e2fb1729b571a4ca957291717cf2e2f975c5f24e53645717c60b12519e2458f86e02ab70b0de56c500156adc2955b84f2b709856e124d796455b8460fa2517ba414022e02e07d5a8efb0659558a3be95477cf28ef9751df24cb2a45477c6163a51a3240b5a258e044481648b1374b56592290b244f218c1605972c91246e9644b2446146a51c1a458d51fc621aeb053955886ba950d74f21ae97435d24a72a450d746348477028c1a2081a1e0eb89a69be7b1453f566f9e90df3cf1be79737cf248a7e44df3c615a253f02d0d4c49721aeb053955886ba950d74f21ae97435d24a72a450d746228a477028c1a2081a1e0eb89a7b824b17d9b58db8d6e09295c124f38249770492516a645c124662046c02acba1e072918431).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part69 {v : V} (h : Model v) (hb : inBox v box69) : False := by
  exact check_ok h [] (by simp) box69 cert69 hb (by decide +kernel) (by decide +kernel)

private def box70 : Box := packedBox 88301708111040814500015789203287800141953103866227250002500000 100373009740690974069026414105344220243598114453628000002600000
private def cert70 : Tree := (parseTree 62 0xa0301066dca24ca189e0c100a60c75c51515816b374a95a5bfa52787448322792dfcba20a15a9914b7f187d0949411a999d5806876c10f9559a1da4343b3c68765cd0ec9a1f291343b1868142f691b20760c9d6ceb616c5b6755ad85a420f625b0b3cb6165d4c7c938b4915b0b1829e94634916456818a73d6c12d2d59cf5a439eb3c73d660e7ac925a59116c481634390720b8bd1b69d1b65e3262d1b5ed1b57e325475b4c010a17a4891d6d1cf587f6067ad6a17694f8990cc8512c3f9e587f2e9d4a86b5e4561fc622aa534841a01e86aaf5419).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part70 {v : V} (h : Model v) (hb : inBox v box70) : False := by
  exact check_ok h [] (by simp) box70 cert70 hb (by decide +kernel) (by decide +kernel)

private def box71 : Box := packedBox 100373008307720830772015789204420120141953100373026643552539392 109259309463470974069020797605344220186148109259327250002600000
private def cert71 : Tree := (parseTree 62 0x8adb86f5708).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part71 {v : V} (h : Model v) (hb : inBox v box71) : False := by
  exact check_ok h [] (by simp) box71 cert71 hb (by decide +kernel) (by decide +kernel)

private def box72 : Box := packedBox 88301706481390673941000000002972420000000093278926500002500000 112444309740690974069031578505344220283906114932928000002600000
private def cert72 : Tree := (parseTree 62 0xee6148582c4ade490a3d0a2f0a25482208141210100b608e8822c15c9d62371a546e33c8dc65d1b8c9ab939146e318318944ee904c08b60b5c90e82fec14fc5662d3295c9a444453e888a611114929f89113e4a27c4820b45b0658d0b4df76127adc2b8d89bee94b3d4f5d3ae26fb984df72658fe44915461f4251f842202ea8a7a31264bb093d6e15c6c4df74a59ea7ae9d7137dcc26fb932c7f2248aa30fa128fc20c817535fc00154ed89c5372c81ab553b48912a7954ecbaa9d92601722aa763051d28b0121031170855f8c554ed89c5372c81ab553b48912a7954ecbaa9d92601722aa763051d28b012090170855f895499d8b2a7ab526748a4ce79499cba93393654f22a4ce30b41284b92095916c6569a3945dc1a3db8826d4904da54945e9be5c209b2e41364846d39f4284b122c73855bd499d8b2a7ab526748a4ce79499cba93393654f22a4ce30b41294592095916c6569a3190d5864eb722c36321aa537213fa24b8c86a5d90d491e069135811890e942c11c207a1afa710a699488145d962abbead068d222ec9e45d92e8bb249577c8a2ec8c22a483604510c43b21cf4b135416082f2b0d50521aa09e35412e6a824d05e489aa08c120481994517443b06211473a11608ecab0e84521d089e3a11307422491d9489d088c13a481be4519643b06c77eb3e84511ea1a4450d562f7ad8a7cead43552286a9e50d52ea1aa498d848a86a8c7d0a2b448b903c21fbc05551562d136b1726d2aa8a9e55152eaa2a49a26c8aa8a8c350552f43a0b3a688342187e7eca311aa0b09966c320d566a8294d504f1aa0973541268a7244d504662043d8292021e03b78e399e5b043555655de951b990cf2cf99e59833cb2486aa44cf2c67704288292ba1e0407cd59582b137ed56560a90ac14f1b1ac121f972b05246fda44ac14613ba51c3a458c6da462e2fb1781356468a94e46d22e2f9e5c5f2eb8be49e04c8ae2f8c1624a36148b22edb055c5f62f026b17edd2ae2f9e5c5f2eb8be49e04c8ae2f8c8a091a085d543b0a089882c1d86e34bcea262db0c876c469f5698b695316cf262d974c5b26bf5a45316c60d9251502411c22e03b8753a5a4b05e555678a295df1912d24fa5a4984b4924bcaa452d2460e32517b2410b22e0410b259b54b1447f566d5294daa4f226ac17079736a92488fe44daa461912550cfaa171615b1375756585690b0acf1bd2c129b972c2b246eae44b0ac6144251c22458d1cbe64ddb8619364ddb2ba22f93baf4ddac4dda9e1928cdda60b7250c7240daa28e2a268e431522e2fb173bd575e6ca8cf291717cf2e2f975c5f24e77a45717c60b1251a2a45911c4b2ae2fb173bd58b8be95717cf2e2f975c5f24e77a45717c62a521c8507a541ea65220411ea1a5008330bc658584041584e32c2c202a652204fa11447a8691030460f8cb0b08081b4415628d0e15c2dc890d899ca949814fcff2da672984ce5265f0e449ed461f42545040d01728966812130b144c70a9b6e42d6c4af94a4a227e6f96d2be4c257c932e57224d6a30f3d2a1c20640b935a4581484d8124faea2a6b50654bae490a2bea42661484c99c7a9152131a60294141026887a07ec50f444e3806e050deb88e6549624a5dfa602c493058924c9ad44b12469dd250ab21602f04d513fbb13213564fee909fdcf93fb9827f726642644f3d348164618225618158c84cb710b8b129e55642e29085c4f90b89821712653ca478ad34a1928d15228660e8326c5c0ecbae81b26c5965217e6c5626c54ef6d466c5305b1286052069d146c51347231c1183458d14b8134baea9f6c75214a60627e7cd6dd484c3a90924cf522a036315e92ad8211c0f833f0f210d32910208f50d28041154098205c13196a3d130a580ca361691a74c294a98527d54d6530a49166a914c291871a95a00761236250180f02c658584054ca4409f42288f50d220601c033f8a8c9575c7dbdc08195751c3514cca529993053324d7ed44a6646186a56d815a637510404b8cc3b814e1ade1d6923214a4d8a808c84c1190931f35123211a5ea95a005802ac75441d6c4ab2d59075a420eb3c41d66200d4e1c548ab2c890758c2374a30748b18cececa79715351607ca6b8f9da9a1052b420986841246d0a45a10462bc25505f57a41237315c30762e52299325931893132411930c160a0602b2994881047a8694021b76d2315b21241d86d6371be34a483a5c965fb065b490730920e4c955c891038d3e84ab5372ec2232b604166bbaf5a4d71978e591bb24c11959319b51232b1a5ec95e40569b7fd006546c485cd71951a932a3487e6c3658b6acfe60ca8c9ac6a68ff257782d905fb98fea387ea349b032e3a327ea2f94939bfd458fd45329271e4c6959a056022a14c40b2c0a8356902ca9205948541a808164c102c9320591a57295be054064c41489cac0db3d7253ba94a774b570c3990b694ee6129dc9f4fa61baa550d98567a76ab04ed55c8912a53b5521d90a14ed5309daa4d3b546b51a548c8f8e632bbb025ff5c9aed2caee948be4ffa8adb2bb9865772667c244bd146ab6a5586c355421ae30792eb825401cb818b813460d120a0105929948813e84511ea1a440d1861185d0053184b18311827181a3014120521ea1a50491a63e82be823e8147d111472ebc103045502608268c453e848118c0c0c0d30606a5a1059464a823e703746314626c02280181e14020b82850b168d158a142954284f28509750a124d1a245428460c8250972292c21da6419b01c65b149d356719690e32cf1c659738cb2493a644e32c6114250b6a2d0b7df771a65b044a158699694d32cf1a659734cb26894244d32c62502939a1d03462539c51b0499f58714694e28cf1c519838a324933e44e28c62782950a1d03ab845933ab031fd584cea97bf17d0f97899d4c133a9331fd224cea30b6128c3916c783f21143558b48aac50d54aa1aa5d43549348a9150d518c4159e072455328a885ac1628562216a5442d3c885a5d10b492c5091442d187129523bc8960e7fac65b25639fea573fd3ce7fa5dcff494b649173fd18480943668a6be8761876e5084fa1b4470036318b6b1c00d2b8019e70032ee0064a316c8b8018c3e84a32945a523c8c270036318b6b1c00d2b8019e70032ee0064a316c8b8018c3e84a32945a4e6bfc03a59629236ace96521d2c9e3a592e74b249246c89d2c8c2434a16b45a1829cce023f83c40b447ec023f839408fe0de023f835c08fe0d202d11f4408fe0cca094a81f45a1c28fed63d762fa32b18f5d2b1eb9e63d72ec7ae4df4648b1eb8c37b4a2d145a0505a87728b631f0ab1ca2d2b9459e728b30e5164a3e148b9458c3ff4a33c45a05c3c8b8fe163688eb23f852c7f09e8fe1311fc24ad11c8c7f08c6f94a60445a20363c4612962f37ab184a52b0949e61292ec25249e6f48b0948c16f4aca05a22350258fe163688eb23f852c7f09e8fe12f1fc24ad11c8c7f08c6f94a21c45a20363d0612962f37ab184a52b09497612924f37a4584a460b7a525922c911a7b8e128b1f3795984a2970944f612897c25125e6f24709446363a52be22d075abb42da652204e2c58a4d9ab38b148716278e2c4b9c589249b3227162308a5285ad16853d9538e28d824cfac25b74b2ecc8714678e28cc1c5192499f227146313c14a7d0ec25716ac80cd814eeac20334b906be72ebc40666080cc994ee912033184c49451e8b4409839b7508888ac162fd62222a544453c888a5d111492c5f9144451871295236e85e048fa1b446df9630c8eb1b7e52b6fc9e6df92edbf24a191c8b6fc8c3e84a16c4830845b4e5712044c962a7faad13252a2649e44c92e8992494ff48a2648c2b64a9f081a145b17e8fee44c962a7faad13252a2649e44c92e8992494ff48a2648c2b64a487481a145b17e8fec658f62f802b1963d2b2c79e658f2ecb1e4df0048b2c78c39c4a150482cd45b0520de76df9630c8eb1b7e52b6fc9e6df92edbf24a191c8b6fc8c3e84a16c4830845b5471922486962b0d2b121a52a4349f48693090d24961a48a4348c1174a83052f843b061516b3a61628e92b0e98529d309f3a613043724f151491d2489d308c4074a39045b1febc8456a562727eb0c23d5ab52a556a53cad4a5d5a94934e69156a518290945d690900b8436170a8daac559f56236aa531b5f409d3c8daa60b994d042492b3e9146d5188f09563fb43e0ad4ac4e4fd61847ab56a54aad4a795a94bab529269cd22ad4a3052128bad210c117086c2e45cff58c6d0ac73fd4ae7fa79cff4bb9fe928da122e7fa30a7d286cd14c010ec3b2b8a1699cacec616ac0fd456185aa530b53c616a5cc2d499fa89130b51a6414ec0a45487610b444f912e3abae086aab0cf2d299e59f33cb306796490d54899e58c07052eb43b096fd6b325b6282eeacc96d2192d9e325b2e64b64905dc8992d8c2074a12645a14da02e204f605402b0813d2f2b2f8e92f102798204f26540244813c613225148a2cc8260e6cb722292b059e3588a4a951494f0842c218a97452524b3c645149461c3a550db3368163e85b1142858206b62850a550a13c541a714284ba8509332272270a9a7d094600b6a6fd204a142c1035b142852a8509e2a0d38a14261428499913913854d3e84a3005b4d64100290562672d4e88d2520a94a18cfa88f14ff9b290530520a4d6a544852c798ba56481680b07b337bab0317358deea95bdd4f1af99b6f7530deea4d6bcc8c00a61e42519028cf21e0432c85b558b1466356b9aa95bb591aac4f134e9b6ab12ed5624d9054893308d50e4a13545c156bb4e73fd60ba6d8e7fa95cff4f1e3f9c73fd2ee7fa4d20948a8826acfa52282d86bf73419af300529af25541f641caf18af135e11120a929948813e84511ea1a440cb0628a60145a2a593a4b163cac373a313a26ca221e15614b8b129714a4f0a7fd8787256ca5c4c14b89332032245ce34c752b2c0ad3341e00a2958e26349452a528a53e51066ca294c1452934895121891e622958e056020d28c67fec4cffd298cb9f1345e23d5b33ff3067fe4cfb0c895e68d3e84aff02b5245bc22e616269d2acb2052f81217309f1ee5b2e61305cc24ce074893a78d37f4ae602c15e41ee653162a34d8ca629594c4f7682db29897653126c71244bbc46ab3a5505f40d4153d434a010e6b690dad90940ec5ecdb6925b13a3d296d19fb045b4a0730940e4cd004890c78d3e84a7d05c4eb9ee0692d63036da4e2eada4b52a5a49efdb5b692d30d25a4d3d3c897758d5824a34248bb05d17e46cc629362306d8c526958a4cf1f8f9b629330c5264cdf6c8c5827ac5a55018e9832503b17b36da496c4e8f4a5b467ec116d281cc250393340122431e34fa129f41715351b8a26cd89f3bac89b34b13667ce35cdc4d99889b326dc1644851c6acba51b02915a1e034eef5b148b13a7956c522958a44f10a49b62912ec5224d5954892b58d4c94a10445b17b5b8e43816280b2b10e052a1c09f4dd5b43813087024d21f4898d18d4a84a36345b1fcd9c4d83b62bd56b360ed2ec1d9e5b1b37b0766360ec9d5769130e11b12c943c8916453cbcac06ac764b49edb180d52abc39f2c75e3ad136c06a5d80d499bcf915eb4e5544ac0f596e86f0d62b17eb1bc352b7869ec995b6f0d30de1a4db75c8a0618d6b04aa1f723308771624caab4555aa1dc52a0639e33c3370ee2621dc49a47f91285f1abe09422103e88ba43067a2b4ce5676efe7026fd59dfccbdfcbfdfcb1dfca64dfa44885373753090d289b51648130738ba9030432827e98e04f8eb3d31975ed7c7497bd3163d314c9f1c8fa626121a513722c88260e6b9321876b03f9b5861da94c3b4f18769730ed267f3644c3b469b053e0291421d84328238aa23012294227a225a21f221c071b2318a21351115c0c120ac27cc0d4b420b28895047cd86e8862884d804500303c2ac3f6c420c445896a36e70b61888a526a13cbc2b8622260c4449952591e3e4d2f34a12c45f502d4c7aa2029c9626ca6aca725294e49e29c93053924cd94c894e48c2e34af40513142b15362ae25d160624eb09745292e89f25d1304ba24cc49c8946a6905b8c2da4a30e45b1e05e243057607db2b0c15d2982b9f30573060ae4cfb6489a12694e98c3a54a11642b1d1b8b059bb62cecda5e16b18ccd2a0f39f9ae5c59bb2eb37649353c89bed8d48b4a14b45c0b5bc882c16632e60585a0a55444a9e3e6a3944314426ae22861a201585329102499ec4bf6559267a424cf3e499e60933c997ec912804dfe74c2c74ae10514a42c13e1baeefd7026f959dfacbdfabfdfab1dfaa64df244825373d13090d289b1173c1307391d90c15d81f6bac30574a60ae7cc15cc182b933ed7226909a538a30e952845d0ac6d885c074d98b8968b154d92cd8c4d89a488cd860a05486776db115eb12d2956457a908af4f915e9822bd265a524498d37bf130a7d2b54144e10b04f7cb3bbd5c09b8d677ab2f7aaff7aac77aa993719120e4dce74c2424a26b45cf04c1ce2b243053607da6b0c14d298299f30533060a64cfb4c89a8a694d88c3a54a11a42b1b5edb01d14631453144b143f1439143114263214120520455027c7ee04a16b38fd978fd7f8fd638fd4c942c890fa6e102611325127a2e28260e6ffd215c4b0389758571294ae24f95c4982b8926712e44ae2469d5250902150d9a2885e838fadb5de8325e82fde82c5e829fada8de8268fea516fa450b00c160e09a3117c7dc09d4d678fb2f8faff8fac78fa993a9912e24dc3d4c2484a277459404c1cca5a40c6303039f42188aedd9606).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part72 {v : V} (h : Model v) (hb : inBox v box72) : False := by
  refine check_ok h [box54, box55, box56, box57, box58, box59, box60, box61, box62, box63, box64, box65, box66, box67, box68, box69, box70, box71] ?_ box72 cert72 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part54 h
  · exact part55 h
  · exact part56 h
  · exact part57 h
  · exact part58 h
  · exact part59 h
  · exact part60 h
  · exact part61 h
  · exact part62 h
  · exact part63 h
  · exact part64 h
  · exact part65 h
  · exact part66 h
  · exact part67 h
  · exact part68 h
  · exact part69 h
  · exact part70 h
  · exact part71 h

private def box73 : Box := packedBox 88301706481390673941000000002972420000000114932926500002500000 112444309740690974069031578505344220283906136586928000002600000
private def cert73 : Tree := (parseTree 62 0x9c61ee5d50497243ee3088181014e1f42d88b102c0c30d7662b63606a4a765f6c0d309496450fec61f42567045297a6e12c40b030c35d98ad8d81a929d97db034c25259143fb187d0959c1149e48981652ac128dd71c49abb295485bf67eca54c4163918aa918ff09523245e5d398e0587ebab51a4f91d2432b09f2398b4c5188e4cfc0a14748a19b5e8fe73361017ab8b8a79ccd2498ff3999880612346f6325952a47cbf7450a7581259ae99c6c515348fc0bea2a661454c99bf5915153185e295361160050b4f3742c12ead7621b64dd0a4a365f9ba130c866461fac63e7a515da450c982b6011953e18b6eb8f6a560194b5c866da7c0ca5ad80206bf479f0c66a92548d2c916811dc1e13e3eb8e4a408ee0e4b61f023b83627ab48e5078cb9c4a908f34ca022cbbc1f675720e5ac022cbb90d7acf81165db17ece46bc8465082510a24511ccbc2ce8fb0568f5c5aaeb2ff4d212939fbfd33107ca45e2bc6377a50b724507f8da42da65220547dc0824571048a920914b86cc2412262c022100e070c583f0a9c0aff571733a4f49612e67305cce4c64944b99c609ca1c8255b83fe3b814c7ae298f52531e93e5980a63cc14c793298f18700943e885406d611438859b874988860eb604fdeb8889d61faea5218f49b08bec1d66183ac9a50a9160eb187d095f0118a87ce84994ec3f2dbb605b1329d2558afa653984ca724752e4487c4618ba50962468816271eb8017c0b02f815c5f02a4817d211d0a12f8130d0e99801503be4d62bb1ec0c215771db635dda5b6a5f6bbb3099f64515c461ff251252150e73aa6c7cb81234ae93f69322f4ad86c2645e623d145b95332c285c12286e1a03d172d812b2aea586c5213490a2bea42661484c99d0a91521318602952e11601ddf8f1376c0d1c571d39ab89bb485bf27a26ecc377191607d18b1694742906be8564cb0a8a5382c0a62d714a1a929c149ef0c0538260a7049918894e08c3844a1f842b07159aa9f5560834eb8e08d63415a5372b4858e67e7d54c3ce4916fc118cd89432e9161ca9a5094fa1bc4607b604d76b8868d61ff4a5209349b46bec0f66181ec9a42e91b8f4c3e84af508c5252302425561992dd980d684aa929457d0954c212a92331323f2e9858e942bc902428589d11140bb22c7645b8e06d5aec8a42d153ebb226176449299f913985189649477091632ce7d8baeac0bd6d770c3635d1a5b835f6ba330d746492e2c894dd8c3ff4a24c42b1ce19ad3bef62760ec09a6571f0dab76f54864027ddbd4c3b7a9364b32254c2316752ac656ecba401c089fd73a934992aa55a6603255313daa2dd4999614334914397265eb2cac08f8d77cab61d9ba5f1764ca35f596530b2ca4d0c348acb28c39f4ae308c00c87a73a056286bec0aa4571e9bab7d634862aa79f58cc33e3915d1f18ab4946ae906be8584af010a63a6c0a91d7106aa931d34b9bac263a660c74c9a5d2898e98c4324a520827e42c077a00a3ff9622e6e0a796ad0b7d2216f9f42df30a796467953048d28a852282678bae5abd81d2fae30e6c3331572d5e94b98cfcb579873ad22dac2319252872522c3bc69216d329102855ac0901d753a3627e8a48635e4fd1309fa24ce3bc8a7e88c2d04a8008b0627b272333605316b8a50d494e0a4f786029c13053824c8c44a70461c2250fb2158170d350a3d434a0f225812e6ae7546c4e2548c00be9c4a61389499a3a914e251855895601160cd880e7d09023181818531ec0a63d714c7a98c765c0064f9660298f30531e4ca63c61c0250d6215815fc550e8230042e742d3d2cd524d5189b115b0c0b0a0502a1c8c1e4b69c91e46f5863584c90442c2a04089604bcd8811294953d120449e408930730a84e4e45022461c22532015a66c3601392b032e1564e4a909c94f1392987aa5332e1224e4a30aa5284090a853e3638ef4d8205aac3bd348628c477a65cbff49a331913bd319a01520855a0eb8bec1541b1717d29805a25c5f3c43eb6b8be5ce8dc8aa6f8c4e04a3e02b0caac68229983f91392b132e1564e4a909c94f1392987aa5332e1224e4a30aa5284550a853acfb8c4b581ff6ac312d4a625a5cc4b499ff691312d1878154a07208b048ea1aac7c39ad43552e88fa7999e6795c50d52ea1aa49610489d168c48b4ab09c35481d0860ce5d6248343cd639a631a62626181a1521658b02cb14a596278b2c4c460299c00912cb11861295be05299f4b407c2ac1372561f0aa56d45f306d3c7c2a60ca5c926e4913e15188a4942688563dea2e05722c0da5d595c8a52b913c572263d5548da5c895c88c2f64ad902a16708ae3aeb6093a6acebad21d759e3aeb2e75d64d274c89d758c10e4a903fdc6750d562ca92b143552148af286a97654923896982d4958c052524374aa1aac7021b143552e88fa7999e50d52eca92453c546245a5485f07b419a652204c4b581ff6ac312d4a625a78c4b4b9896933fed22625a30f02a980e8186469c31f431084836c05f5b994b0906d250e317b9af120d989a14a6d51241b1847a943568589e6dec16732c1d95b87e1b2ce6523248a299b73d673260bf5519ef48d9cc8cb224a84c42c181bcce89bb60b58dc304d9137691347d13af19e89bb30496a89f1e4626ec64452532ea1613704b2a1cfb057e758873e910e7cf21cf98439f24afce44df74624c251c3a150dba6086901b0f9b6e42f955a4069227cd14db29ed20330591651436c8e9018cc044a8b342c1c886913f0560530dd62587e0a908d2511af79e3f0530218a848ce44fc1461f425174a162a9c6813df6b051a6e15c6c7bed4a8ac689a844f3df69821054479522f7da31ebd296e90b06668234bc1581405aef7d6a2f054970ec25e0a60bc149a442897828c4364a30342b0812bca4aed60adfeb12bb52156b125769e4aed30b70a465a1304bd2a42360d2d4d758747b714b3ac535d4840d2794d74c29ae93468522a6ba30e41285c10ac026b69e26ed82d6370c1361849a55929489a3e89d78cf44dd9824b544f8f23137632229289d50b43d42f20fa10843f42da588318ce980a9682155192aa913f8f518c2d089306be060985020168421ec4843d29d1afe722f108798210f2655f244843c616425090215268d1f013e1b133b1564f86908564f99b2f13e198c765333b1224f8630bcd2bd40ac59d2eb8f74d8282fac3b365366d487ba678f74cc60da9a82f913dd318866942f08563662c60704ac4e0952b16af95e59e382531972a691fa44e09461f42508ba15293cf711d56b0418f56755a904a978eab4b9d56934c4922755a304252a4140fb9d42858a850a550a13ea1425e63949a3448998b8dec54c5374aac02a0b50208329983f91087b167a6a210f4a746bf9c8bc421e60843c9957c91210f1859094240856992e2c0704ac790a8e0952b16af95e59e382530704a4d23f4894ef8c3e84a11742b519bc42280362680aad38d97c7d90a00cf940198d7253340522500630c152840d0ac5716d38ebdd81cbcac3af748468bc75ee5cebdc9a654913af71821e9520bdd20eb8bec5e04d5ae2fa5a295f480d3cb8be5f2449e04c8ae2f8c5554ab202b09c0f482c7a86941896b03fed58625a90c4b4f189697312d267fda44c4b461e055801d0310d038697307b2dd9242122d9187b11790c0f0a80631b9d8b47996cc437d60b05486fa94a6b5121be9e437d30ca0a84b86450df469f42502815a9fff312195b0582a432b4a52f2890cacf21959864854259322865634f8d28140ad379c9810cb58b94b5a196a4226744865a790cb4c420997089137991ab9298860945349182cf6bd8716ec09e1b895b5663cb59c5ba530113c716e5ce2dc9a1a79138b719bc143a0918088460e14629d02c368a93a5529878a24e953e9d2a5df0950add48a74a8d4874ab0ea00882a9983f910ecb12c015643b2908764f10ec981e1532c012243b23083128d8520900ac57006309cbd89978ab272f4a4d2a7d38789cbcc3cb29997891272f1855094e80562abe89c6362c0ed7d614eb598d8a531b13c63625cc6c49a04c9131b1188e143029142078090c34ea1aac70b9b143552a86a9f50d52ed22a453b7c62442501840181d0500f34122116e1d75b20c43d89c161887a5310f3e621e626694cf5dc898878c3554a02089302b4d054203fbf609fc2b0fefd29fdf9f3fbf318f6a69fc244fefc622aa532040912158f7c408140bb1323b56502e94a05cf140b9823a53323b22502e309b128e6120ac0ac5bb6cb0a10589937ab28414a4f427d4078a104c3e5a999379128411857694ee0562daeb9cb32ec08515712a6ac59974be22beb32e61665c9a3489159971874694f2116067828ea1aac5f6db8c465643235a86aa534c13ca1aa5d4664899ed8c2fb4a30e4825742c28dba05609d62f5cdcace6ad82752a2959f609d30cb9e457a1462b7a5486571b41da652204c67581e01ac23f6b319d4a633a78c674b98ce93408122633a3114285f522940f0193171c341dbb02e035c82d2b20edd299999f83b730ded645661c62d0a518ba414921583c0da374c49c3661bcab12f76e1d06c37954b9eac45a6a7cde54c170a990bb913795186b2945c111e05a9b3868054f6c4dce55953da52a7b3e54f6616814cdce48ea3a6bfb26171a53f0158b406871128b12c9d5644a2908944f912898225126593a46cf93495528d612285b335b10e7d8abf3ac439f4a873e7d0e7cc21cf9357e72260fa3126129ac204cd0ac6c417c0f9ed892c3723961f3da520f1446c927cf9ecc360a11d0913e7b1a7d09450058a6e6e845e0ac4a02d77beb51782a5b87602f05305e0a4d22144bc146a1b250b221582b42152c95b022115c4b26b164ad2f63afac9598592b268f464564ac61cd253d84581b2bb3a9ccb13236e5f2c53994a582289227cfa9cc9890142fab22a732354e92ac3671d210a660fe4421ec59e9a8843d290879f210f30421e4cabe4890878c2c84a340812042b4c90e2026a1626472ac9a85213509f26a1304d4248c8e4891d68c2a04a3d848af02b15d226c3983628458730694e60cf9cc198398324958644d46c61f4252d84082a15a8c9b5113f5b133e556882cbf68c84fd67c9facc13f59233e52249ba30ad92ad40ac5733e38ed958168376e236125fab3b654a631e78ed94b9db29345e72276ca30461286d5230180bf9d445d8e1c36288ba551173ea22e5da5a4896ac8dc9d4c48c4a0608a0a3a3c8347a8694138cb132d3564d06952c909c64f938c9827192465a644906c6154253a81589fcf3719bbb02c9759650d666ee94cddcf19bb9733772685ce44cddc636850c3a44501e03360638a324d998d27d81163ac21a356693e94d27cf1a4f97349f2688d244d27c643050b1a45201e03501a39049b12a5956412690824cf10499820932454b24534135cc5307e128d0122c524ebb051f436892260d85a3c59604b60316026e82274181c1520d48c886fa2c0815b1121559be8a598a5e37d126911e44df4466585483f8ef39392b032e1564e4a909c94f13929827252465c24491746156250b1a150ab66c71ec2b04ff9587b0a94f614f1ec2983d85249ff2452c2a840e41252fad15ed8ad29ac457b4b303c8af65d15ec92d2991457b1822a952e0544febfca6e8ac11f6561ba2a537453e6e8a61cdd4ca35c923ec91374518856942fc8563aef6208af6c5694d622bda5457b3e88aa5d15ec92d2991457b188cc9521484c9068fa1b8428b960517294a2e4f145c9828b924660a4497546163a5090a14a6d84401be8b024e6e3b8d586fa29662978df449a0149137d119961520ef46ce56d2c0d995595b4a52b693c56d260ada491b32912853185ec942688542df939c92b6c1334d624ada5495b3c92b661256c92df591495b1823495208520d68af6c60a9b8c91d622bda4284f3c8af65d15ec9214d91457b1856a9446e8564e7d0ca719ac11cb561c66a538cd3e719a61da94ca7e4923969138cd18892943108563f966e08af6c464b910db17c1d2a2909f457b2e8af6495b448a2bd8c4664aa0cc75a83b4ca4409241b02f7756490690920cf9241984c453d7d522f7722490630b052851d0ac5037d38dd15823ecac37454a6e8a7cdd14c39ba9946b9247d9226e8a310ad285f90ac6dff040548986596c614ce124e09ce060d050801405ccec09bdd7752351733a5ae4612e67305cce4d35944b99c61f425119215a9e3dc1751b863bb74d2b55bab29973239730f51ac751a996928f51a613ba50b8a162724a5028a2b0238b5a558eb0911d2967fa49335e514530a28a4d18748a8a28c2ef4ab03cfa6728296058eeb74e9abedd95175909a0509414982829267bea2505230d85288810b00cfba288705895efab21c14843827cb344c10e0932bdf22438230b5d285e90a85441c3919ed89988aecea6a467b492e2c28cf66119ec964f28a33d8d5dc4a54e42b28810c5312d607fdab0c4b5298969f312d30625a4cffb4898968c4244a1ee42a1d17f10696d6098c6b89a8d534b6a53aa93ed2da61a5b4912e091696d18f40945c685618494508640c1e8b97ca9c4947c924062404c6c4640306028340aca652204b7bd81ddbac2def4a5bde7d1a84c16f7933bb7237c29b62c98840943cc85636de2a01822a81321c16257beac8705210e09f21c13043824caf7c890e08c2d74a17a42a13dd00e312d607fdab0c4b52e742fdd72f189698312d267fda44c4b46212250f8a158daa5680aa330532d412ca325101fa318a3138111290c0d0aa22cc220ba0ca62c962c622c4c14462c305c28240a8a652207c35c49c8d5f86b225cafd29af786ac786a9139191f0d4c1e84a31248b15b39cc27256265c2ac9c95293929f2725304e4a48cb84893928c2ac4a3102a14d446e3d85609ff2b0f61529ec29f3d85307b0a493fe489ec28c4334a10242a1bad5f050d56252c2b93d5b143552a1b2fa86a9850d5246696454354628f25505042e4128430ac2d652a1f29842584188413840d190a0b02a022a81321c16257beac8705290e09f21c13043824caf7c890e08c2d74af202a143836e312d607fdab0c4b5298969f312d30625a4cffb4898968c4244a2f081f142b1b4df10146560a37e738148cabfce64fce5ffce58fce53291923f9c98552942c685427b6c1c625ac0ffb561896a5312d3e625a60c4b499ff691312d18848946c103f085636906e14a8e3adad74a8c94a8bf4a8b14a8a7adaa34a89a3ec9458e91429eccd838268c450463030382).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part73 {v : V} (h : Model v) (hb : inBox v box73) : False := by
  refine check_ok h [] ?_ box73 cert73 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box74 : Box := packedBox 112444307564590774825000000000600620000000112868925047052500000 136586909740690974069015789202972420283906136586926500002600000
private def cert74 : Tree := (parseTree 62 0x12e60605ca059324a843f323132270022681816140a11651982e945792d78f808c5789ae88b48608850181d09785d15c338ef8365c332dc32fdc32c201a9bc1a96f828dc3260bba568840a022fd01138a0726775f11311b12e1f564c4690831cf1311982623265c3e44988c60ee251c0a408222d8caf24617a4b1392f565e9294607ca1a4f17a4982f4924725e44bd246127250a1a2d8c85cb71d98b1479559b64cbfccc879cbd13cb07662491e5489d988c8e0a1fe48b29510853933628a5ab0e4cd29c999f3933248a5a44e4cc645051e321c8173884159db1344757a5acb0e0c8567648d11c8959d8c19f482f4454f03a28b74513438cdc444b842282b02c769c026845054a8a0a7e09172e8d6114149915e9127451a76a95560a6607a9b31900483ec350a5835a0907d2920f9f4355c68758241f272dea34be9a3e8942e10e20a3e881c9e6cb04862ac5a65b9f8ad82194dc1d2157c9eb8a5c431530862a4c950c8e39a6959a5107a2e94258c89f65b077f693ecb4a7d967ca49ce1f65983ecb27a2aa2c6c9e7fc942a056026fd4c5dc6c489d559771a44ef5f25073ca12b85dc660bb8c9964391e3e4d2a44a32448c305d1944b4c5367606b6d3d04d0a6ce954d9cfceb2e707ac29b39329fb225ee6351ed2b3c14f80f41bd28a10e25898d1ab43894a82f27dd0170a62cc21c493402322521234f392846516c613c5b880d583ecb7101aa920354a384bd082b8406a6080d49882a6cf0579840b3a2e0df99279f422892ffe4225b4307f2e3f29b425b4184011b40d190a0202912ffe4826996059edcc04d84d32978a97d421709a64c134c93dda51a1a4d1f44a26085c051f440e4d3a8822e6162486aacb985217309e4805c2e61305cc24cb4d48aed26c8ea614225194a45e02e8c13b86140bb1307b56502e90a05cf140b9828172660f6457f135b09308b52852916940b05da1ab8a3a58a7db7365b61474a5b5b5f3245c28e92e51d24bba947ad9348892b9c1b7c0f40c20ba0904550275d6e3a66d95d6cb618bf5d6b08aea6d28a5a66a35d6982ce95e2102648a2368450281c9920d844502c4a6e559140a422813c4502608a04994dc919c94d1d94a35d48c905b180e18c28176260f6aca05d2140b9e28173060f644984c61132509ca2d10150ba9a870e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part74 {v : V} (h : Model v) (hb : inBox v box74) : False := by
  refine check_ok h [] ?_ box74 cert74 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box75 : Box := packedBox 112444307564590774825015789200600620000000112868925047052500000 136586909740690974069031578502972420283906136586926500002600000
private def cert75 : Tree := (parseTree 62 0x72d8c875708450561508d88a0a951414f6f42e22829745052661b2464613083529901476d0f1366ad0106358daa35a0c6a4418d3d930b8831a5d0634997ec919c24c2134a1084826745c27c85b133a361896d8674694ce8cf430ae19d19733a32652b246a05307d12be02050d147d10353c56588f5d581381ac3d75487aea7def970f5d4c1b3f916d0536643907e63ab36cb6081e6b123d94b6b521b659e36cb2e6d964d03cc89b658c1cb4828645e303c026ece7605713be96061c2ad1fcd223f99e8545c47f3308fe64d0624894c08c3694a12445c193bece24df609fad249be94937cf6242e126f9724df26e96a28069e2fa903668b3207837acede6beac4aaa559afaa435f53c9beb86bea60d7d499a34912427185b09473e91b00b832c0b18a06ac0d24d6281aa550353d372b8a06a5d20148ace26510522e22d0ebadd6a81ab0ff96c50354aa06a7b9c57140d4ba81a923cd523b6a983d694e80a53e8780d6b3907d08a24bff90904bec0bb356412fa4825f3c629a72097cbc12f93601922508e310d9287e522ca269f158849a559862926711e28f1c0c480609854142600653424aae46043f3e3d42300428a82342182415626105e441c6c4fe1b0838d2b9a3190719f20e33068ea7658a241c6307d128ac2060147d1035353b008ab7d819ecac2adf4a55be78ab7cb956f9333d923f01a51de335024d050f50030141369cadb589a42ab262d4a542c84a7e7cc5d78adb4c15b69334852248f230ad12ac637c83894d58967fab2535484a6a7894d4c129a932cff23a0e9840c946b690960763264d19b82e2428aaf705977057f7055f7054885148ee0a60d725134a30481d81b5ae4164bff922e15c7111b2e1597048ee157ee15611714d7254b41546e15305dd284012045917e8089c500f4c857c22be7626a32acaf9d215f39e6d058f245735192246ae307fd28fad2040516c607b830af9d89a8cab2be74857ce78af9cc1a8c912357183fe9406102028b4303ef9c57b6c4d425615eda52bdb3c57b65cd42489d3a634850a12314aa1d016890415a7b0345f58569e94ad3cf15a7982b4f2668be44ad3c6690482041a0a1e90060288c2396).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part75 {v : V} (h : Model v) (hb : inBox v box75) : False := by
  refine check_ok h [] ?_ box75 cert75 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box76 : Box := packedBox 112444306791790684036000000002972420000000112444325125672500000 136586909740690974069015789205344220283906136586926500002600000
private def cert76 : Tree := (parseTree 62 0x12895832c4ae579952cb129150250b2c498658926cb12321b12a781537d0ac8430712ecc245b1ccc18cc13260c0f0a80d31c611dc37fdb2e4d96e4d7ae4d62e4d4b7fd46e4d305ad2a74204cd14449089f50393a668894b5c73f9c0afcd6122ba524573c48ae60915c915f99124571847495ee103c48a35c85a9a99680a1e2c1878562878a59545e50f130a1e24d87848a8788c2cf4a8d0825145b07dda27d1a714c4702b3956477a908ef4f11de9823bd245672448ef46118250ad22fb0160b59f3728fb8b3a7b07196e69f758e31e955e74f38c797718f24f05245c63c625b2514d22e05843f4167db176c7048595877a694e078ef4cb9de99248592277a6339c2883d21ec0b09f85c94ab558f79717d5ab2ad54a8cebc55aa48c62c8956a8c4e0a179482ed45b277643121c16251a2ac870525f1af10e09821c12451a244870460dca51ac246902d8b7ebc6218b3043298c258c1f6b1c8c188c132811370e150a01050702c022a813e1271220959c24cbc24bfc24b0830a73f4a4441244429374213087d2843520675147250b93197502479c6c19b2479964797e47960a9d4d9dd4ac1946b0361c9305812ab820431144a108a2100f4df90c223bd625672ac8ef5211de9e23bd30638a6567245b4348b9461182509d22fb0160a7f8a772c389158abe5864e585ee585822b122bbc9b0f4983829464690be0b62a2471848caa0f7a5970142ea876ca5965a365fd31ca5957a5952b6d518d84c14d4a17a4812a4514d4229b403d333880b955c48aad5f2ab272aaf72aac72aa91155919ab4d1bf4a322487c05b15050ac239b62561eac8e6d2410f914b9e239b30473648ac3c8f5ba6117a509ba2fb8160a772a70e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part76 {v : V} (h : Model v) (hb : inBox v box76) : False := by
  exact check_ok h [] (by simp) box76 cert76 hb (by decide +kernel) (by decide +kernel)

private def box77 : Box := packedBox 112444306791790684036015789202972420000000112444325125672500000 136586909740690974069031578505344220283906136586926500002600000
private def cert77 : Tree := (parseTree 62 0x3e85c1332dc31b9baa3da77e5922f9877e5637e54c779477e53094528a02065d0b131eb78258dc1ee9b96dda658d952ed8658d6258d4c8094658d3063d281c172c089650353892789421c08f65711eca923d94bdaac247b26142132442ad82246dbe63c88258143cae22a95250f29085fd0143c9828792650f230d6d287c10a815b52abfd1c0991d7225da49c2144bb3089764c93548a25d8c1cb4a10c48a02cfc47ff170ff16eff169ff164d3261ff15847a4c810a680814a45a23ddaf166d36081f2b804b1dacd28210bb599840fb22cda2317212a428fd0a18275822bcae609d49e5ac2c13a60834c8ec8a60c3a5102a44933bf429f42408cb5236258130112cbe242d1e601cbe18be1371110e0d0e0a0105b244c1f4b804b394939461f4460c30402a03e86e114bcd8122fac52f34aa5e67b9e1714bccba97993415123e0e987d0946811840b8a1aed44a5e6c0917d62979a552f33dcf0b8a5e65d4bcc9a0a891f074c3e84a3408c205c4f50ca0dcd360705eb3734d2ee699e5f7339b9a663734c9cbd0912e6519104944dc91644dcd4b1c6ac0f96d6471aa58e353c633e7238d4c471a936ff922671231ac92964205311706571a3a38d581f2dac8e354b1c6a78c67ce471a978e3526dff244ce24635925220a40a622e0cae3463277b0b946964ef4ac9de7906ece32779864ef26552646665396192a81107c192d1582d83ac4b454a968a792d14ba5a2935b0722968a30959285912079516c116379dfd9d814caaca36d4b46da791a8ce51b698a36d26e06e44895c6326250e6246f02e0273c95cecdb02819593b3696766cf220f9c9d9b2f3b364db0dc8908e8c6134a1bc482ca45c22661917c8d606d3ab1f2352be469e2b7538f91a5df2349b109912d2318bbc949c102468b82085490a52f3632dc5712547025315840669480ccfb28e1019982033244bf647d81308d52855d20675146cd0b93215282331c45f5c2f85b2925969257d0472925629254b0894674d305a52b6c2042114459089fd00f4e16ce227f76260a6ac9fdd213fb9e2165823cb2e60a64491346105257f02ab0158ad9d9713fbb13053564fee909fdcf13fb9830532242a23077d28ef5234c1685731830b0d5823beac3b1f4a763e78ec7cb9d8f93477d22763e33fc287b9205f516c132151cb1458944cab2c514858a278bc570b144b973c9131c4c5a0a18b482a445b28782f15997628d3ab1665d2d922fa1a69e88a5c59972eb32e495ec489d308c49d4a17045c098d1a84183629e72b1060d2a0c19e41832e9e72469cd304b528ae922a00a8a5f35951198890d3f0e37e4d93f0cacfebe6f2bc1a393f0b13f0a57fea33c2982d0958c102148a23084500807a6e066113a6b12f87564e9a909d34f1ef2c7e42b97c391245718416942028ac00562a7745c78b2c123ed61e2ca53c593c78b25cf1649a47d913c5918232943c8917e0b60af324e5792c49e65595e4a42bc93c60cb857925cb6948989a62c050c224150a2d949b4a893a6b12f87564e9a909d34f13a6972f872242063076d28ee12344168555ce30b196a46f73ee15e6d973ecb73ebe2d0b973eaf73ea58b4a321a982ba942a2902408a25c8451681c99b88844f1ac4b035593c6a4278d3db6385b86446a120acd160a5f7644e6bd822e1ac39af4a735e78e6bcb9cd79345c322735e3384287f92042115940f0192e91c991d89725ab2647484c8e78991cb9725912085183a89475c91920b42a789984c8ec4b92d59323a426473cedcb176cae4c8e48b92c8e9b2610725081a2ba0160a8d51716).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part77 {v : V} (h : Model v) (hb : inBox v box77) : False := by
  exact check_ok h [] (by simp) box77 cert77 hb (by decide +kernel) (by decide +kernel)

private def box78 : Box := packedBox 112444306587520736889000000000600620000000112868926500002500000 136586909740690974069015789202972420283906136586928000002600000
private def cert78 : Tree := (parseTree 62 0x110602853a24e3c4b1c49583f5826ce18221524a180994bb13d312d30fd309a888bb060905494ca440947bb02f775894cd06d9694db2c99c629136cb185628700fe264e50eac0e55d616f9a52df33e5be660b7cc91cab912df319f81272c87407ec95658fac5ee5c12b2561df7a41125e3bef2e77de492b2489df78c440a206482803c282d7c5457b607862b1799a115ed2a2bd9247fd228af6311990e011f73a0a9f589736ab178682a7d4854fa48c56c8953e8c16f482e7454d03a274f2312c3e8da3e8b842810b05de34ea042914084faef19a502127752985049422a8a2cc8749c066c05206c0a40d49807a7290348520678c03cd14819331e4cf60ae105b703b26bc09151a360bf4e9d468d228d19e5fa734a3464d468c60f5250dfa28b621d00bafa3a810b05146948754ea042914084fc92ae281093301f187d09422a8b4a7ec6046212c0c42549cbaa7310948621278e5d4d1884933ba4c1264a10d45db03b19d168f7e236056b6a64f353bf11a47e233f279a69f88c9b4f78c7da4a9008df2a3e845125ffc8464a560ebde9ce705232529e75ef34c94a4de9d309712a0a167e150d65812bb4a775a743594886b27d3bacc9af68c30b4ae9053e03a07ccb684a396da43ab6422bdb04e1692eb54e844e946a99115ecfa2bd9321c32265da30fa12a94f7930915ed8270b4975aa742274a354c88af67c8c9cc22bd9321c32265da30fa12ad370f300d37589a6ea938bb4e69ba90d374f8b8c1a6e93fdf4c2944ab705a2520cf14f99609f32a555b53a7cca54f993eaada693e6499d2a8c47a4a0808a1bd0d0f4d8160749ea54cbd3a6c0a44d813ea65e6936049a6c08d6724a18a42a00459ca42b16095ed259a69cfdfd28ccb221589f9f35920672284e230f012a81e34d20cc928b05a0f5d390d324a2964944c233f9191c3190749505329102578ec751d9caf1d295e39f3c359cef52c5f51253b1a68c985fa95b80d603b7810192ffe48041154099f42408c78176063e86d10f92d890a8b07c4958bf36957e6cf5492c2fcd937c4922bf3630fa128b6916d4d568897e6d83e24ac5f9b4abf36797e6c9be24915f9b184ee9444c8a2e28749a7e1004e06c69bdc1375d61df0a53be13cd3eb077c249375c89df08c2724a1c945b179c88e55d360df22b1574d29d719e55d326df2245574c611b250f6a28a5a1d031c653aac1b06f2b58ab0695560cfaac198558324de5645560c60c42509fa295221d813d3b5b9dab0966b58e76a95ced4f39da92966b22e76a30bf128a65146fd0e81a1aaa0d5258a2a3ac35494a723c6a9260d5249a2a3913549199e144389065687630c1b988236c1528d6208da5411b3e800e6057d4cf97492a5191411b1883e9544650a60753ac59ddb4cb1d61d4ea53a9d247baa44ea7460fd22932a1c939a1e8a049b053f358812695024cfa04998409326a7e645024c620da51f222d1194c3220ddb1557358837696ea5790596106ec9aab99141bb19fe143609144fd7a0ab4e1e58956cb07c7158c6a2958d44f57dac31a8927c7122c6a23103d28b7916ca6522053b1c499ad81f5fab30454a441e78c114c1822923ebf22608a307e5284d116c56a9ab8e4cd8a52eac39334b1d2be726649297489c998cde0a37243903fcfc820a36254deac828d22542f10519820a32454de44828c66a05143240d121d8b7751615cfb1b696c21e156573e94ae7c91c59912b9f182f2905f68a9e07452684a248fa1b4444c7611dedaed2d8c65295081cf112a9c632930c6524d01b4893898c3e84a3b052503d545ce4242516113adae4ad8bf3694fea4f108d9c5f9b30bf364cf87c892d68c3c44a39052403d4e4c0c09e8f61a90db706d93d1e95b534f1c749c9e8f313d1e4d9a8c89d7b8d6624a1808c27dc2a560616105cdad4ed8c0c2950834f115b9c606130c0c24cf7fc891d18d3de4a251451203d271b41146b360e3ed28d66950d5cf97149c46b3308d664ffd145425391552a80652c98b8d587bf36fa7362333a56775e4667308cce4ce4648a3338c1864a15b43b04385275c2f607f0ab170bd2aabe9fc3e5c957585c2f26b00244c5546238a50a622d8b51be76c638557b694a5a9294b4baa3d708b8529660a52c9bf065685081a1d8c69d97ad64b0231358e7da95cfb4f99239c73ed30e7da4d55648efca61bb2511821d817b625af82b0f296d69d6c80db4a91427ca4ace406d9880db26a09e44e34462ba250a02b181e83b68c429b3b03ad6d21d558a6ce951714f689ae29b398536726848644969469e7a50eda40d321e8c2c8062d9c30c825c81f6f1c0118c8136f11010d130a9299488136396249eab0d8e5294209f74a5c36392e6c7248ce248f2d26918a50dba1d81554b41f422892ffe420a3e86211157d8770369eab62c87a521e33fa10b6b21e61643c99b5691296b187d09569ea67c19396c09f2d6a7d5accb514b030a7cdf94de5a898cb51273fe245949c64aa2558c619b712a3b02f3d5a7276a4e4ed2f98b0d172d9c9d98393b274029843295431a79de04e91f8347dadd886c02748f95de54fadfd9b02748f6009d23d3c0ed23244a337252ac98898140825af057175b672d80412d72b19a9f4c4d3606f166c0104b5a7401a45e4f465b7a559130958a2afb0ee06d3d56c590f4a43c67f4216d643cc2c879336ad2252d630fa12ad55b6f8a6f0d812afad4c86cbef34af34a7d5b0cddf7998bef326e2aa4481746461a558159a23273ab03da75aff6d8d2fe951b185a5fcc34bf9344a722d2fe310f92a80b1561da59581699ad5d36c874f4a66fa7c9e6cdc3a798874f26a62244fbb462f7a558484a840122a5e0f94ab480856017523cb1bf67db4d4d817523b005d48e9f28891ad8518417a2ac12f092be5bd844edad21cf53f2de94c7584b6f4dfcb798f96f26f3c246974c67062558d3f836023969e1939ab5e56d602ff65ca06248effded9b05fecb6017fb2d303ecab4409983cc3d1b1563574d5ac74cc1f89fcc97cc7e606c602984c20bc8bc5d831cb4978ba52f173e4d5e6cbc5cc178b939ca51bcf4f2fe4a5902b00178e6500b60d14da48ceb1402d29be49fb035b500b30a0164d0744893e48d3e84ae005c51bc0222e49626766acb925297249f2395b2e49305c924cdd848a2226f6826178a558aa9cb74f938c1d3811afadb226924594bd3ec048b260916499fd28922c8d3064a9a02c000cb4a42f76259cda4af6b10bdd29c479fa1f5b42f72e85ee4cec248f7e26985a50aba1e025b29413bab1205f564eea909dd4f27c2d93ba98277526513246a953482928a6922440f05be96b0d25ffc906c52c496ad61b14a536293ee3cb86c5248cf9c8f4fa6914a50dfa1d014f2b40608aa04c118f02ee479ac4ba2d591e6a48445f9a25e23cd30479a4cba2c8eb62610625091a2de8160a1339706).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part78 {v : V} (h : Model v) (hb : inBox v box78) : False := by
  exact check_ok h [] (by simp) box78 cert78 hb (by decide +kernel) (by decide +kernel)

private def box79 : Box := packedBox 112444306587520736889015789200600620000000112868926500002500000 136586909740690974069031578502972420283906136586928000002600000
private def cert79 : Tree := (parseTree 62 0x79180a3b25b116f0d8d81a88af6c0681a515ed293e5a3457b3c8af6604c50922c89fd98c3984a07085003c4c678002519604a32a494652928ca325193c4a325f7a550ea93010208590e875efe3d168d8144b4a2d1a528b1479cabe57b279168cc648a11cf9145a3187d09476100407aa4d73c47aeac0f91d61ebaa52fe633d753e7aea61110c8c1041ba21c83e68559d19b032cd587466952a98ce8ccf1d199729df26784244e8cc603041a321d814d4539d94b1373704a3158718d6841e91083cf210797420f24a29244b75321428af9230a24c21543558351b6286aa526a546a1aa794354b99f5913913186729410102a68760b33c107d090232b1ed9e5ae3e5ad3e5ac9e5ac7e5abde5aaf6c4a85fe99260a3008744cc5b2294fa18844f0b60c42eb13c2d2a7859e4f0b2ec42e4441114fa10e13616300ca8d89f6bac7d96522f148654678ca8cb9f6b911dc4830f456603a2814b113c056094feb0f01521e029e3c052e780a4d29fc8a9b260bda50982288921d8b96e671b65b04401586d9694db2cf1b659736cb26880244db2c65a0295aa1d00a1e23adeeb1720358b7ba956f74f2462c2962975bdd26e40644b41c61f425510412f22e28d2d7125c6b05dc358971a952e34f25c6985dc323f00a7788700d1efd6bc22c1d2f562f08a55e113cbc225dd2f4889aa2a5321c03735141f422892ffe4223edb0592f5851fa97dbd911f6cf23ed97592f2263c98b41458a906e07651137ca780ac129fd61e02a43c053c780a5cf0149a53f914b0a2b84837143a17bd4cc5e1160e97ab178452af089e5e112ee97a4547516f80e0715e5b56d5180b94d512e111550fab0c54860985405faec4f8c5597eba52fd73c49da615d55cbf5c99f1891ea64c25d4a9d05b171a48e38bd609386b0e2f52986e9f3f15e38bd2e717a4d270c89c5e8c240a30d43b02a09873d75609fcab0f5d529eba9f3d75309fca444420dd10e01f5b7ad1f6d8aeb5ac47db4a8fb67d1f6cbaeb59191b4c1074a372439058690843f562c0ce0d002b140052a8009e50012e62b64da0048930260802517a24594d5af290f9b12c215643e69087ccf10f99821f326584246c513070528d0121700ec5eaab30c8f4b10b02e4f8d989e16c4f15d62785a54f0b3c7a02624155d3c2c9b184913069187d0942088b6a3b54c49e16c4f15d62785a54f0b3c9e16613c2c9b184913069187d0942088b49c142c096c2c179cd625b0a540e93ea78bc40e660abb4ba5b0935e73226e7e310f52ac9028b40c67d89f16ab319f4a633e789934c2d4ab98cf933e2d23e62984e895460b6310d45cb91ec5cfe562e47a55c8f3cb91e5d723c9b9fc915c8f18562942608a3c48760445d4ec72e27026c1576d62242a544853e890a6112149aaed91730a37a43a07b344b4f0b624adeb13c2d2a7859f4f0b2ec612452c14621e253202a601d03a6a541d5eb0499958757a94eaf4f9d5e98e1753499922757a30ef128de916890dc71153ad8b533ac54eb4aa9d67953acbaa75936a672221a982c2945a291451d0eca5342c4d0a5594d0a529a13c534260a68499a1491d964c2274a35f487003b18ccf6c534ca440969db13acd57f24a569290b4ecf16a2c13c9972d3b26759a46cc5307bd2b8417055a0d391f6d8aeb5ac47db4a8fb67d1f6cbaeb59191b4c1074a37243902f75281497ff24726b8b37b81af5ab297b4852f6790cd60844cb9af591f864c1c14aed05b151d94e346b608e76b0db2d29b659e36cb2e6d964d1cec89b658c2b5439049346740ad62a82ab102b52a0569e40ad2ea82a460c933b428df90e40b6672071958f6e51fac0d5256147ea528fd3c51fa5ca3f499aa49128fd19f81208106948760a8704e52e2c4d77d5bfa32e623214b89e2971306bbe4489b460f8a57182d0a7c0270a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part79 {v : V} (h : Model v) (hb : inBox v box79) : False := by
  exact check_ok h [] (by simp) box79 cert79 hb (by decide +kernel) (by decide +kernel)

private def box80 : Box := packedBox 112444306481390648139000000002972420000000112444326500002500000 136586909740690811104031578505344220283906136586928000002600000
private def cert80 : Tree := (parseTree 62 0x7d0dc21585b01c96e762c2b0b4b814c449967cac2cc598a6362895858c2a44af30814442d4d1eb6050d560d22ab140cd2a892286a9e50d52ed22a45481328c28d19228a6aae14cbad87e8b74cf362361a57b35e46c3308d864ccb7c8a3618c2644a9a08b0225fc74bdf60addeb11eb5290cb21813125ef9f4bdf30b80a4667d304cd28c2d22c21b302ccbe582d7b71410ab32f949f16bc65f260cdfc893078c25f4a36f487f05b145f44c2bf961d45c69e6acafe5214629e2bf92e6d8e4781d306fd2ae8168503a238921c2b89b8820549040a565a622cb6020812e420988414208914303639e8a7ec090e571ad35a29fa42ee5e453f3055de44831461052520040ed22d9333f88a8ccb015c6e7ee6956414a7d3e894604fab2097ea55427cb22ac823125928cc2303350da129f43708735ac2751bb7f9b0e6b52da3af9cd6982a79285f4644e6b4613aa50d8a40b9a16269dd3015feb1d337078f6e3625588cc694ad84f2331974541224ec6309d128a91207950b0a50f794bfed816bb71ad3ac35074a55c278d41cb9a83933b53226a0e3340286b522c084e01d2f7d82c13ac4bdf4a382c497be7d2f7cc2d9c9199f4c1334a314480d05b081b50b336560afedc4f46accd9527f0af19b29832a1224d2e3099d28db121f416c54ce530b11d84c971a65ab2c4748544a78b11cb9afd91e324c1c44ab905a14eebae45336046fab8d85ad14cd2172af2299982a3f22416e3082529002076d16c9b98ac546f5830ab628dea52dc344a37a7cb196130c4b9052a1a1c914b9118930940611817f6310869948812687607646b0b5f5296be9e2d7d2e432a4d7d148ec8c896be8c17b48b903b0485d67290562920dc40aeaca41526432f14829729772253498a614268904f48b652a4162299cc1e8b6b491e86f6463644c8c44302a0ba300b2d0f2cbf25aa1f681bbf1370110e0a0703a06b32942c4f627242acb95949a15216279e2c4f2e724244826c60eaa57682d0a32e877c3389404abf8664f865ef8658280923d7c9a3ac946a490ca0b4298c819d72e07972b0bc652978c9e2f192e5e324cf2e48978c8c16f48cf05d903b047d8271d0260445c1e534e4ad43c82394e314e26a822661a1e15610a7b123ed58429e94853cf89c2e73bac1182b90a792265d23cee98466942c69032a8a36a85c98cdec05b9ec4e3c5596e7a52dcf3c5b9e5ce3c4891d38d2384afe059157b02efe371277f57fc6c9fc6bdfc6b04efe47c5d3478528d3d21a0168573d3b1680589e79ac5a014ab4027ed69716804bad009253a72262a23527929d0205f11702c35920b8f582563ac3c294a785278f0a4b9e14934ac722785230455287552061116c1109a1cad329103dc2e07972b0bc652978c9e2f192e5e324cf2e48978c8c16648ca05e203b062c7873e84310a7d7883e845125ffc911c97ff211615b03d3b585e3294bc64f178c972f19267a7644bc64609f2408521d0350f03866e30682e142cc824121fc818c8137c110b0c0c0a0108b0dfbd8508b76cfb61c49a5aac5f389330712648bd848e2ba6130a50cea40c3a16263512011eeb022415c6dad883be90bdd79077cc20ef93291b2283be307d128b822c1b5681d41ad81a09aed906c70ff4b5debee1fe61c3fc9279a9123c5187d095b2116a2bc1c45642c1035b895b559590a4e785e2b2130564248b61c895908c21a4a33448a105c143e92c32bb609912b0eb8529d709f3ae13075c2493224887050fc246a01d0265d55a32381078ae20f15241e295f5d8520d8083c4c107892b8087e03a1897f2f3d5d604056b8b95acf5752144af1eae983d5d244bea44f57460e725178410a22e1353e88a86ab028495cc6ed8a1aa954ad7d4354c286a9234b722a1aa30a5128a290ec27ff9a10bc184716e192618c6189b7088e860705406b16c7e85b5b0dacd62d27e101ac598358b244b8a44d62c60ad25310412ea2e12fc9a894a5b13a06d285d565296938d578a52cc14a5922dfd2252963084128cb9233417056daf33bf5c1681b4d52561c69a5bf05e38d3267c0644e34c667050bfa40a422d840a6e39714b13b83565c52971b978b8a4c1714923b83225c523084d284851685567a3915ed85b8367bfb3a2bda5457b3e95aae8af648d0148a2bd8c2fa4a16c43b0b926882a7d0de223ffb0328b5dab0d8e15696c2d7dc2acc3855924d3b22e15630fa12b5823c41714be8f891ffd81945aed586c70ab4b616bee15661c2ac9269d9170ab187d095ac11e20b89e535c110b6c0f4ad71026ac885b4bababf10b662216c92eba91885b189749420691645131cac076c0acad75b2b6301da596e5f603b30c0764907d48b01d8c3564ab7082c245c22788d1586161876dc6df6b16185296449f586130b0c2493dcc8ac308c42b4a3ad4816e45c184f40c33b560489aba655b143b52bf72fa8769850ed266eee4543b46167254d045682e023b8a3a780b03a0b5dffcd29e0297211813c04c278092d07514f0118a02954086a0d46df2c10c1b9623562b2ea547593eacba615974930779114b4a2c5481cc45b04a296b5df561a02dc74e6b177d5297ac9f5df530bbea4951d48aefa8c46e4a18545b184892e354d605022baf39a4d5352ca0b09aa698354d25074a39a1426e914311a5defdaec1642d71782acc6814a4dd67f1a04c634092880f238d0231b89285e9206a11703ff45a16d329103bcee247b6af79d9379d7b79d6379d488f6c8ef3a60d425193a408b22d8a4f1c61f422892ffe489f4218853ebc40e4bff90be3dc4a1d55fc7b25c6af7c7ac7c7a9143a91f8f4c1954a35648c405b1403d2c252363d05c5836ac948d29291922deb224a463060920b35164a4193c450fdb70f6ad9057cec0a505712e8a92be74b246260af9c98dca895f38c3e84a17042a53f7282d7270ce16ebce69db5658d561628531b6aa6226a3b6a984e0942f08569cbb80074cac0b6e570714a866a5661f50cd30a19a4cb66c8a8668c3484aa022134723b960574ab7d89a48ee5294bea023b93047724c599448ee461972509621581c13c51a6fb1269f5a6a5869be91ee584d37cc1a6f93f0f51230918730943ce9162a577184bee04392b88725490e4a5cab6121c930448988815ce1122fbddde91e2c0a51d70694a478a45c1f579730525a44983c612fa50dda2d131eff8a86ab0377b5d686d2a1aa94eb34fa86a9820f52291fe3122d2a4382dfa10c71815170c14d212ac8f9e0e520c5209a7089d060805594ca440eb0b8e0b3753434a93b23e2b0eb0ac0d7288d9261b050cf22d14bebe8862336d1b55b20c14d85be349829a530533e4a8270c14cc4ec593724518864e3404aa802b4dba3a0393762544e1db2d27cf694f9ecf98149c3e7b307cf64e4ed46c193d0d12ac093a718e8458ee6349d08a53a113e598670e844c1d089389451a3e4e3e84aa5391362414d62829a90c664fbed2f12639c414d313bb64c931c8b006a2225113241982e0a6e126255bb1238352956e952adcf9ccb9c4ab730956e4ec29474b93941d2a8378bb20fa114497ff244ca5ffc840822a813041346229f42408c6060786).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part80 {v : V} (h : Model v) (hb : inBox v box80) : False := by
  exact check_ok h [] (by simp) box80 cert80 hb (by decide +kernel) (by decide +kernel)

private def box81 : Box := packedBox 112444306481390811104000000002972420000000112444326500002500000 136586909740690974069031578505344220283906136586928000002600000
private def cert81 : Tree := (parseTree 62 0x17a1584f6364a4ca4b965e4b5d3929326252649af9b9185c4c4e94a6905b1247d83cfb6390fa4721f3c73c271c87cc390f93491f22cd69878a94b00b610f8356977ac1f95b1d8d5249c2f1df99c763530ec6a4d2ef48b53261f4252d82da88825114b7b128469cd5643375eccd5c296f2e52de4e929446c13f802872916c95359c55f05875d362be0a557c13c4996715f04babe092423f2375e9853c943da876143e4d09f52c285db13ea5259f2f12209c4fa92e9f5248e1bc8c0e2610ca50c2a1593dcf22d1eb86973494a0a429413c458e70a504b94a093436519ce4ec008df03b18f91aff1d7096069f1d64f1d5f274d37e3ab1e3aa729a9f4b49c49095c2056006124c415ac0e2b561b1ca436393c602b86c725cd8e499f57912bb719fa11680a24c8780e3a80e84531baf8b47799cc4da70def6e2583524b06916898534970960cc12c1928c0ad208a19a2e2f5af702ca55df76c9f08c25e3260bc6498c7a8978c8cff0390788e07f7e70b836ef7e696b0644a7613fb5cf7e58f7e528864c730a16c45b23d8a31392961752dcd1cd29c4e909554fe8b2e2713984e272648ca44815c61f4251802d1016a89bd3127a6b03aeb5c447692f9d853d34c27a692cf2514f4d1824e9524c2ac0a9c26c2ce5b91e9b17b8d29bcd9fd595c5ee32ebdc648e864898158c41e4a21058203d0a489a8327d0da22529b09296c22b67655b4a458678b6fce2eb898655b26874a46a9d30fa129bc17153f2b09294d8494b6115b3b2ada522c33c5b7e7175c4c32ad9343a52354e987d094de0b89dc4580c47ac0f2ad6311ea541793dd26b8c47a6188f49ace8912f3b18a90944308a2fc8582a4671c4a02c0ee1d492f0a7252b4b65ac8770e7b8857133d68ee1c9a84a61142558b388c79fa6b0bee69483d4a907a78ccd4e241e98483d27b58a31609c9b8950e0a42685809d670c7782c1fc5b0cf5d3abcea5292457ef3c6b4b4afde4ceabc8abf78c3634aa405c066b047627560f22d9814ca94c2922e578c44ce313a98627526806a4592d30d5d2892d1708b6b3452f0d847fb6728b2ac37a475113c74b271d444c3a88934c5722ef6987f094ce0b801434d776bac092dd4a8c7a7e21f49c43e7931c4e269e98e21f26d61e457164659e2558d003362935b022a55940ea9642b4f25d19ca07526dc8e478353177928a4914e5d0ac755a7b69f0d8672361484a57ebd49dbabca73a729f0cc53e1936d672357298b609564670d4aeb52c3a05b0dbd9e81d52cc3e9e486b3940ea4dac5c890de8c62f4ab005b0f938e8627d0da2267db0d096c655b4bd8abc599a71956cc32ad9346df2354e987d0952a0b6a54f1446feac0881561bfaa525e33d006b86fea60dfd49990491daa4c3084a13245e002c4eedf8062836077c6b18a0d2a1599ee1a5c628330c5064d60648980e8c5564a21b4518a42c16cafce3e716177ed28e3a951c74f18fc9c471d308e3a4f4f946461393252a0c1482d0b015a5519a56d8395aac695b4beb4bc7aeb8d2b661a56c9bd31915ba11881e9451e8b60d3b44f20dec0949d64837a52a193c7fae7241bcc48379364fd23e5c98b22945928b646126a2ce7ec08bdd643f8a587f13c782a721fc4c43f8935f0d23c9498a7a95900b6015b1960628e785e80ac031473974cdcf43ae9c031473600c51cd30288bb46616c613198a43845b1a2770ca0756044deb281d52ab159e49f53940ea5e81d49b63191e274c5e14a6f54539a42c1d7936dcaa7606842b32a9d29d879e599339954e632a9c9c6d8912a9b18f9e95446a6dcaf3bac0a51d6503aa5987d3c8dda7281d49b8189121bd18c5e95d80b41f03f50b6994881265763404d64cae90e59799f170995c9107d917d24c4a0a24045a26828f1459713bb960b1deb111a52332af22349258ef2288d232142a4a494c1451785e6e4b46c66a1ac968d21c2af3382e12d192203122f1a98921447e8b44d177e295f2c0afe56257ca47025eba15c4af924867644891464905494ac7d2aafb873634966b3f3632e14ae73629b6da770843481c8da21c78e3e86d10851d830fb71b9b49783a4cce5e8ac5c2f07305e0e4ed5d4615d30931286710b13c1660173b5860c37368b4ae76a432993c448a7173b4c2e76932cd12241ee3122528cbd0b09a81694d0ad8770b49f4ea43e9d3c60aa70fa74c1f4e9394951afb4e4364a22f42b03914062a6f60443ab950db111cd22302f223998447326594a4511cc6117a550224c0395acb029875c4c22a4b0c5271eb09618982c3126376a2586230fbd28acd0ac0560e29209583a9b639aea4735d3c75ae71cd74c39ae93497d22c66987b6943c05604791167146c29a9b977da5402d215cb9eec25c500b30a0164c9a6c8f19261f4250a82162a81b316b44b037d75df7ad3ad1291d34cf278e9cd68931ad124d9de48a60c8ca784a38542c237c2b19abd6071dab8805d4ed59a477173ca14a736accc6d59936979229b2632ab129df90b068edab66af581c76ae201753b56691dc5cf28529cdab331b5664da5e48a6c98caac4a39642c0f1d4e889d7616f2ddce6d713ae9186c4f15339c89d73113ae4d78fc89fd18c7a54a32e42c145eb4e231f61da2dc7a3ea4f47d22502f7deae1e8f983d1f2660698404940e0562b13edec4fa1704f4d70ade69230b4846167fa81708c2cc4272933c3518144e2a54a380514342c4e075c033836040f2a4d16521a2c9f2bb53868b260d1649acf28e08a71f9a50f1a15815622319e5b0c7969317f4a24cc867967ca07ce19e59833cb26f2ca326c9c7d094600a2a485aa7176c5fa0e2e9ad2766c85eabd838b9fa0a69a0a2ac49c7a143688b44b41462a5fac2f7da54bf52a97e9f393b38a5fa5d4bf4990be918954e5604ad702b0d062483791607f1ea4fe3d2e8f2f1fc79c3f8f307f1e4cbeac7161a548bff0f7994bff90b151c32ada72ad932ad7f2ad732ad632ad4e601389d128fc145d10ad318fe83049c3049a519995eb1930497fec56cb87cc60929fd8a79342522828ad216004fd0319e5b0cbf692dbf4a60cc867967ca174e19e59833cb26edea32d69c7d094560a29c85aa22a445e1ae2de6d270cc85a2bd70eb9e1aa6928a2a409c74143428b44e33c22a2bac13f5a545752a2069f325338a2ba5d45749942c9135a4e4864aa09d0fc836e70e8769e87652b75ee875ce8753ae54e380a1144891a8712f341283e9915cb146f6979a646135ebbd5c22b926e9ca265e9efc1437c8b44e6f7a2cbce1cd2d3cd2cbcd2b9cd2a759e9dc410d2070368c69f9c4e19c4d39c4c99c4be43026f389633894e41d3dee5389f928d8145ed0b0025fc187043fb0a4316c5121a5d619177d7ad5d70862c9b87a8989a7bd050e822d13a6af8f79b84a2b4f79b2779af936f9bef358ef353afb4f8744e2414ad002b002bda648fb60f18d8e212909257db1d4f1ca99c710930e2124d21b48b2e261de252f02e043fb15b183870134f0132f012e70129d40a77b843301c0dabc6792).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part81 {v : V} (h : Model v) (hb : inBox v box81) : False := by
  exact check_ok h [] (by simp) box81 cert81 hb (by decide +kernel) (by decide +kernel)

private def box82 : Box := packedBox 88516507009670754096000000003144490283906093278926500002500000 111148208323600974069015433705344220437215111148227250002600000
private def cert82 : Tree := (parseTree 62 0x3e86d11aaf58c2dfac6abd4bbf6bcd57a61aaf49c2df916abd187d09512107148b6a4c1384d57ac616fd6355ea5dfb5e6abd30d57a4e16fc8b55e8c3e84a890838a45b4e900c03e75629c82acf9d52e2b2f1f3a983e75269c8245d7934bee4614ca50efa2d8c6e4072ea7b174eb58ba9e9487bcf2ea7985d4f26e9d645753c69e3250e041ba22d84b7cf3c62fb1afe35918be96317cf462f988c5f275fc646317c6291a55a0425422d80839f59a90b14293586a4294cb84f9a9098352126852644d48461f3251dba2d0f97d824739b1aa5d591ce6958754f4739978e732564fa4639cc6af72528d22d078bad4120fb12d4156483e94907cf120f98241f265a8244907c692a2518aa43c02d8c71fc61d71b149c75875c694d02cf9d71983ae326938e44eb8c620e2548f969c825).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part82 {v : V} (h : Model v) (hb : inBox v box82) : False := by
  exact check_ok h [] (by simp) box82 cert82 hb (by decide +kernel) (by decide +kernel)

private def box83 : Box := packedBox 88516507009670754096000000003144490283906093278927250002500000 111148208323600974069015433705344220437215111148228000002600000
private def cert83 : Tree := (parseTree 62 0x9230de2dbe24be18be132e0c0f0a01058177758bd02ac5ddd4abbba797774c2eee937a0522bbba30b2128a91144810ed3236900eb9d8a648ab2b694af7cc9492bc75ce60eb9c9a648913ae7184b2943848b62f068dc7a1ac13d7561e86a5ab4583d0d269eba44f43464905083a28fc21d05970c39a7ab044d75869ea94d3d4f9a7a9834f52689ae44d3d460b053e0294321d8166605901db029e75840769745d7cc197880ecc101d9329e72240763097528a6d1748130760541239cd8dc97ac8e734adfd27a39cc95c97918e7318870948068a36a8741821b51e70e24f22afce193ce17bce163ce14c9e448f9c268fb25181a43282d8bdbcd61da1b04d0b587686949a74f9da1983b43269a1644ed0c61bba548e9119821).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part83 {v : V} (h : Model v) (hb : inBox v box83) : False := by
  refine check_ok h [] ?_ box83 cert83 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box84 : Box := packedBox 88301708323600832360000000003144490283906093278926500002500000 111148209740690974069018017405344220459238111148227250002600000
private def cert84 : Tree := (parseTree 62 0x4d980914b513cd924d8f838d4d892588cd8607850282d96060c45d604a023f60316026c422a6182214020b41e6f0309296c16f55624a5a523553c92964d6f548a4a58c1784a1f5482864512043603c0c1a9079b770c2d6c9b7656e35f2d55e9b7589b753c2d519b74c16d4a18e481b5451e944d1c86fa4477560b312b08ded291fda447753e8eea611dd492cc4914775182f89446c905068a5a07a073f9568c96c46fdb940d562325a5464b24a76645192c6273a1c04e5ca412).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part84 {v : V} (h : Model v) (hb : inBox v box84) : False := by
  refine check_ok h [] ?_ box84 cert84 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box85 : Box := packedBox 88301708323600832360000000003144490283906093278927250002500000 111148209740690974069018017405344220459238111148228000002600000
private def cert85 : Tree := (parseTree 62 0x2ccc3449ecc92cc7acc4ce4303c28141603e86d1155ed81743618a5a7557b4aaaf67d3356955ec999cc914d3b187d094680b86078a8d5dc48c42c08cdaca27d3a310a546213e836b48c424ca8848a3108c3324a1c051404b603d4e7f0208c97608d2d6a2da9e325d2c64b9f83b5a8c9726a8e646325c6334251c028a2a1e052de239bf2b02de558df4d65fece6fca94df94f96299837e52682d644df9461b02986a1e01b0795eb0b86b0b4f33b3eb0b2eb0aff33ad6b0a9eb0a644850faa4083a258e7fbf7b26eb1e446b30074ec9ba919374f20f2c326e93492522c9ba311ad286952082d0f0678c3b35bfd8722363abda72d274b53b2935bfcf2e62d6b7f9389a523adfe3228d2a8423080576157875817a359b41a75e1d4abc3a7d60d69787491c44915e1d18894944a0a3409e807a1e59a1084f378183541608a72b0d50529aa0934539226a8231d8238c148850e4307f21ccf2d821aaacc7865d6e6433cb3e679660cf2c921aa9133cb194811ba0a4508780733a168c96c49b9b940d562325a5464b24aa2245192c6273a1c04f94c40e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part85 {v : V} (h : Model v) (hb : inBox v box85) : False := by
  refine check_ok h [] ?_ box85 cert85 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box86 : Box := packedBox 88301707327690766926000000002311080283906111148226500002500000 105101909740690974069011567503827650375386123155228000002600000
private def cert86 : Tree := (parseTree 62 0x294c170b4acb29494047e9462944dd0451c3038280822c3449604912b3d7dacd12529a2493434722689232bc207750e42a09b9cea1d8a302ac2a56b3a874a750e492d3c89d438c3e84384c4fd00399560507ab0876d59ccaa539953e732a60e6549250b91c00826343a023558b4aad62c02aad1e7528c4327072f255692601522955a3045128a1922892bf795295d8ac77ac35c6b4a574a94ae497e9c8a52b8c4f643807d3cc8216d625606ac85b5210b69e216d3042da48ac0c890b68c1ec4a2e6484f03b19b35cc39c56094aeace71529ce29efa25839c52494ae449a7c61682548c71d971d).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part86 {v : V} (h : Model v) (hb : inBox v box86) : False := by
  exact check_ok h [] (by simp) box86 cert86 hb (by decide +kernel) (by decide +kernel)

private def box87 : Box := packedBox 88301707327690766926000000003827650283906111148226500002500000 105101909740690974069011567505344220375386123155228000002600000
private def cert87 : Tree := (parseTree 62 0xfa1bc43d2d604bb6ba00db13d352343af27a6984f4d266bc2453d34614fa5248458494c23b176b029b55c415ab12d0d2deab267bafb1769862ed2694c246d7530fa12b1c2313b10b02968583077ae2486db1b54b636a62c6d493238915e8b1915095201529d4d0f2c2c41b8c96561149ab687948837e7da1e4c343c926b0b23941842c9443e918054e55734a2c126ad77cbb64d28a4cb35e9a513134a24da3648cd288c5194a8e08b22e086562ed60536ab882b5625a1a5bd564cf75f62ed30c5da4929848921d8c3e84ac708c54deac2c83960a8d6b9088564c29a52fe54868fe7f20e4c641c92968b2292a631fa1286492303c92aa3d45583c4fae293157ea2a908804ffa8a98f51527439a47b99320d12be422c735f0c64ee581d68ae38c757277290b33cfc9dc9893b926e72e449d146310a51b9a458c805366322b06e275ab0f6b367e52dc5af6cfc98d9f9255a6e44b6b4635b2550e056c6810bffe0d9deb9876d6666b2f932a44d5f3c042ffec010bffa59d924567cc6510a558c6527769d381338ae5cc693b174a82ec0762e60ec5c96b628b906097250d92458d66db7b1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part87 {v : V} (h : Model v) (hb : inBox v box87) : False := by
  exact check_ok h [] (by simp) box87 cert87 hb (by decide +kernel) (by decide +kernel)

private def box88 : Box := packedBox 105101907362880740060000000002712880283906111148226500002500000 118485709740690974069008078504028550344996119953728000002600000
private def cert88 : Tree := (parseTree 62 0x3e86d10ce6581d6fac16a6733994a67324cf4f4899cc8c95081ef43908e17e746df60a1beb07c59d1b7d2a36f9e3fbf308dbe49507c8e604153a1d0026045c2a7b0981d5874ccf0a9e96153c94f1c91854f18300909fc87244f228ad0aac1dc35616db3b42aa5685526f7aa444b520fa10e13ba6902a02585fdeac49a67a8094b50124b1dc488f224325a1c05cca442d0eb04a155743cceb43a9568749ad82915a1d183408a8c68724477aa2c712c0857d61813a763894ac71279629618e249a4d7912237187d095a01042078a660505b272c0091c6ecea614bd4c24c091c6d13e849f52437556c683854f61303ab0e999e153d2c2a7939e39230a9e30601223990e469e67b2a02585fdeac49a67a8094b50124b1dc488f224131a1c0ddca26f530b002471bb3a9852f5309302471b46665304b516da90e0677aa3aa02585fdeac49a67a8094b50124b1dc48ae624131a1c0ddca27b1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part88 {v : V} (h : Model v) (hb : inBox v box88) : False := by
  exact check_ok h [] (by simp) box88 cert88 hb (by decide +kernel) (by decide +kernel)

private def box89 : Box := packedBox 105101907362880740060000000004028550283906111148226500002500000 118485709740690974069008078505344220344996119953728000002600000
private def cert89 : Tree := (parseTree 62 0x1d0c208ba94938c638c4de8443029c).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part89 {v : V} (h : Model v) (hb : inBox v box89) : False := by
  exact check_ok h [] (by simp) box89 cert89 hb (by decide +kernel) (by decide +kernel)

private def box90 : Box := packedBox 88301706661500716249031578502811180000000093747826500002500000 112444308201090845159047916105344220137220114932928000002600000
private def cert90 : Tree := (parseTree 62 0x1f42d888af6c5535d622bda5457b3c8af65e6794d535c8c20505041b221d26dbbc0144eb1319756513a90a274f144e98289d26632e473213092528e792285b898b0ec0d8a407ac3b034a760678ec0cb9d8193480f22760631c0282420b890ec058b41deb3d8caf9ac7acf4af59e79eb3cbbd679395f322d54987d094622905fe8b6a603c045f5ac4e8dd597d6a42fad3c5f5a5cbeb499d1b91b614c2574a5705a16e29ce3f6f629aeab0fdbd29fb79f3f6f3118ea69aea45e02a3820c650e82ce50acfa10c47c90191838d8ad0363586ab60e34ac1c679838cbe609bb2691ffb4c18a4a3f648b22920c5500362c362b1400d2a8019e2823304fbe5d400c9b0d891325b188fe94181163d30de0c13ac5d7e56304ea5609d3cc13a5dd7e48bcfa65b85070425c21d0705d8429).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part90 {v : V} (h : Model v) (hb : inBox v box90) : False := by
  exact check_ok h [] (by simp) box90 cert90 hb (by decide +kernel) (by decide +kernel)

private def box91 : Box := packedBox 88301706686610845159031578502811180000000093849526500002500000 112444308201090974069046644904077700134033114932928000002600000
private def cert91 : Tree := (parseTree 62 0x258c6dcb25896407a5862dc445c3008283c0e4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part91 {v : V} (h : Model v) (hb : inBox v box91) : False := by
  exact check_ok h [] (by simp) box91 cert91 hb (by decide +kernel) (by decide +kernel)

private def box92 : Box := packedBox 88301706686610845159031578504077700000000093849526500002500000 112444308201090974069046644905344220134033114932928000002600000
private def cert92 : Tree := (parseTree 62 0x9930182c9924991e4c1c991899136411140d0a0a01050503c0fcc584c014b280958c89e47a80606c5174468034442ac98313d2c9825631e451b9818981377111a0d0b0a0503b0fee582e097192b703c5358407a95c5990b99cf1733982e672678a644b99c6943a1d81f7013a264b1902c44c94a89927a3d16d1324c22649346132247fe34fa12a947d3e88890d8d983824cfac38a348714678e28cc24cf912b54380e0d1ab35ff628c62acdc194bc7d21aff9e35ff306bfe4d18c48ebfa615b2550b16a47123d434a0b99d81e29ac2e674aa2ebc5cce60b99c99e29912e671a980a4208740827b0e587bd781cc1d7d8587bd72161ef5bc587bd6c1cc1d7a29096140d5e2c388e3adeb204f6053feb0813d2dd92fa3aaf102798204f2653fe44813c6130a514b22af0260e532020e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part92 {v : V} (h : Model v) (hb : inBox v box92) : False := by
  exact check_ok h [] (by simp) box92 cert92 hb (by decide +kernel) (by decide +kernel)

private def box93 : Box := packedBox 88301708201090820109031578502766020000000093278926500002500000 112444309740690974069047162404055120145123114932928000002600000
private def cert93 : Tree := (parseTree 62 0x3e8621116158a189ac8e86b45854a8b0a791614c2a7191940801053e843a4f2b3e060af62ba8eb3191ad82bd2b0579e60af2eec1e47342004155bd0e83087420e98589c29ac77b6b3a614a74c278e984b9d309347492274c231f020d210ec009631e2c258c311ac23a3571612962c24f458498a9c522a78630fa12943d20fa516d46f3c89c5558c530ab715548e2aa79c554c4530918fd4cd70a110858943a1afb84e71556314c2adc555238aa9e71553114c2463f5335c28fe5216250e86bee130fefd89ec0ac82b6b3fbf4a7f7e78fefcc26eb91870839543909ccbcb3e84311f2406471556314c2adc555238aa9e56bf31a96af14c2463f5335c28fe5206850ec8789b162ec585548ac8bb14b17627a2ec4c5548912d551843a945ae9081c8743a8a861999ec7e8555e667a5cccf3d999e5fe8548a0b2413222c9021c90714d8ad).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part93 {v : V} (h : Model v) (hb : inBox v box93) : False := by
  refine check_ok h [] ?_ box93 cert93 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box94 : Box := packedBox 88301708201090820109031578504055120000000093278926500002500000 100373009740690974069046564005344220140221114932928000002600000
private def cert94 : Tree := (parseTree 62 0x7d0b6260fb8af2ab02e0356ed2a91da54f1c0f9b76952eed2a4d72948bf4a61f4250ad240bd21eaaa402146638a23cb0216556ac2691584cf145e9b561330ac264d0d048adf2616b257d8408921ea79c8c001b405e1755ab00da02e403680b7b149cd81b405ae06d0169815e85a2961233c992960d210690f070a22c0096cef165cd5604b6772012d9dbd2d826c096ced8025b3b4f8c548e64a64a0a50ff242f121e0edf0289183b188476084eeaead35255a69e511337569a5ead349c2eb91b6d4c5a54a1f44822243d10107a83ed562c0cec2845ae7ced24f9d9e6143373e765e7cec9b27b9196f4e7484a1c348c01c3b463c5960d66d86972acf16521e2c9e30c5b3c592e78b24d1cc4898978cc3082aa43c0230807b7b715959605726adc13d238279e352736e09e61c13c9abdf9177e4c3b34a1484816643d09cb84b0220ffc6142d581107fc80441fef394c9b0220ff5c0883fd3e447227d56328d12873520de50f066f40b80e527f0985d5807293f201ca4fbdcc966c0e527d703949f4c0abdfd124a119be894b9690c90878366ad9e0441ff8c285ab0220ff900883fde7299360441fec01107fa7c88e44faac651a252daa41bca1e0cde81601ca4fe130bab00e527e403949f7b992cd81ca4fb007293e98157bfa24942337d12878d219210f06cd5b340e527f0985d5807293f201ca4fbdcc966c0e527d803949f4c0abdfd124a119be8943c6914608783b72d08045e8f8ef2b8494cab0266db90099b6de83213604cdb6b81336da7ff26450d4c65ada530da460f9f3f2b93e85b1170fd899d3ab59d74a26ac8b87e7883dcdae1f985c3f26a00e47dd130fa12881922e417547c2c09375d8923bab478f4a648c89bae7bef96d375cc26eb933f9323340985f49422291dc07a9c641812d9ec164a564b67a596cf3c66ea6e5b3cc4b67938575226e1e31a6528cc120401306ea6041c64589edfab6d7f4a412c8e32278a624db8c897719124c2fe44911c61ffa50cc240da21e871ecb41aa0b042b956f8aca4b6a90d504f1aa098354126857244d504608624208290ca1e01714e3e2eb8ad3db02a8d56e66a91ccd4f1a3e9b733530e66a4d5ef48c62261f2a50a7a40aba1e85b44f5b17db148c356c5f6918becf69badb17d9862fb26bf0a44c734627c25538458cdd2a72780b0c676c4f014a9e027898fcda780984f0126737a44fa9309e928e852040d13074f9c3d8bed8a461ab62fb48c5f67b4dd6d8becc317d935f8522639a313e12923d22c66e953162ed81a4b65cd35ac5da558bb3c53f26d62ecc2c5d9341e922aa2985bc9421a8983ab8f9b6c4e19aad96c4cb6c4bd7a376c4b16c4a7aeea34049831694322903768a34889a39131080420178c711ab02100b9008402de614936042016c666993e1e322a5fe325612969d22c892fa958d3291025ccec0ef0d591d1a5562642e673c5cce60b99c99de1912e671ba410920a42c878084a64eae8e251cac0f725599e5a433cb3e296b6679660ffbc8fd0412d21d06fe9758a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part94 {v : V} (h : Model v) (hb : inBox v box94) : False := by
  refine check_ok h [] ?_ box94 cert94 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box95 : Box := packedBox 100373008201090820109031578504055120000000093278926500002500000 112444309740690974069046564005344220140221114932928000002600000
private def cert95 : Tree := (parseTree 62 0x290c05cb29091807940729062904d9c4464302c28140ec).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part95 {v : V} (h : Model v) (hb : inBox v box95) : False := by
  refine check_ok h [] ?_ box95 cert95 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box96 : Box := packedBox 88301707303280741816031578502073730000000114932926500002500000 112444308521980974069042220503707060091960136586928000002600000
private def cert96 : Tree := (parseTree 62 0x1f431095936c08d4565383a52ca6452354759367ab26cc72fa9bac291ac9b1b0d49434491803ea70f248e2826ac331db14ded29209a3537b3ca6f660f6848a1fd8c3e84af808b4e9e5c063e561f38d8534a94e90521572a363e53ec7ca6128748a6608c4694a19a46b0bea22b4cab6249a6c09b155b8bea42f4b46e2fa79c5f4c2b0791674b18be09542fb4b9d248e2826ac331db14ded29209a3537b3ca6f660f6848a1fd8c3e84af808b54b8dc2dcb716269604d22b1f7fd29b39a37dff3cfbfe5d740c8b34c8c5e54a17648b0a36968024423c210a809108e5a467474bcbe043556f012211b025ea746be4409108cc216d14ac0d84890d48c13ac59ead647cb5b04ea4de23609d3cc13a5ded648ea3260c3a51c3a45944f892aeeab1f826b5dd5484f1a8d7754f2eea98469122b79a3151928df120381ac605233008914f055ad580448a72badba30224537808914d7cb6323a5463306d2a4708adb5735d83c58ac5cd74ab9ae79735cc3c5891475518832942a691237d2b60dbdac4d33581604aaa2b948de3e8e8ae4f515c982d4f28862e468ae46441a558f9c798b1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part96 {v : V} (h : Model v) (hb : inBox v box96) : False := by
  exact check_ok h [] (by simp) box96 cert96 hb (by decide +kernel) (by decide +kernel)

private def box97 : Box := packedBox 88301706682520677834031578503707060000000114932926500002500000 112444308211600814053044926305344220097726133604428000002600000
private def cert97 : Tree := (parseTree 62 0xe4d6c0679a5d1f52aa6ea2747d3ce8fa608e84a200191747d18b7c95ae1160fd310f72d909baec1bd9b1375d29695a24dd73c9bae5c8e150cc248a3058c3e84a7e08b529338241356142ed86326ad04d5299d31209a9e41352e6ae64d2c3c8a09a8c1454a26a48c007a6e74dd760decd89bae94b4ad126eb9f4dd72e470a8661245182c61f4250b8245a7613b02cacb06ff558b2b2956564f2cac976ff5229c0e311f12a402247eadcc1932d811b5ac403f56c99695cc989932cf3265986f7b224cb2308d128df522c296cc2cb65d89c8fab2d974a5b2e7aa2d630fd5ce47c8964c8c2904a3eb48a1753d2c2d9762723eacb65d296cb9ea8b58c3f57391f22593230a41280c2285d4f4b9c6458514363d06a541e744e3227dc644b99eaa253a91663118b66943809161ee8390e322c37d1b1ae855b8c8a51d46271913ce3225e2a248fcd260e5a524fa4591f8f52a5a652204c43d81fe2acc8865bff64310f3c621e5cc43c99fe291310f18721432e9190078057784e7c46c1431d62bab2999ca43e233e7c4661431c893b2624051142408da1d86ac205afa9b164af5973ad6bea6957d4cf2e01977beb23948982e8947de914504390a3a98c29895d889487a9860b8517844483608303c280422ca8301e2e1a29a8255d22741ea8184f11840d110a01080102c29bc571369360a90d878c6acda4d29b499e36932e6d264d1bcc89b498cb00a1f7486e03c029aca792b7139df60c622ad30d52a61a9f4c3530c62246add304ed28c6921e40ec34f25acbd6589ec6ab2f59485eb278bd64b9ec691295b184c0947b89122c2355860eac4fbfd599fb294fba430753c60ea5cfbfc895288c26f4a9160d20e4dd762ca62b1375d2a6eb9f4dd72eca62450fec61f425080244a8bf2f138c8b16f6758487aacfb4529960a471913ce3225e4e8c8fcd260e5a5220a4594240b29a3d434a0d2cd86d8b61490ab34b34a696678d2ccb9a599344812269663220287a1223c0f00b86f9d19b584c9362434ab466d4a8cda7d19b4c2dc6917534cd70a2e448bd03b0da2ccb2623626326ac988d213119e8d758a3a573193224a9e3089528e8d22852c33324fdc7365c0e5cd59618a42c313c58625ce5cc892eb8c22d4a9146632e3e848118d7caf609d62bf7eb3bb5ad00ed29031a4609d3cc13a5df6648ea3260c3a51dc2459441e829a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part97 {v : V} (h : Model v) (hb : inBox v box97) : False := by
  exact check_ok h [] (by simp) box97 cert97 hb (by decide +kernel) (by decide +kernel)

private def box98 : Box := packedBox 88301706682520814053031578503707060000000114932926500002500000 112444308211600950273044926305344220097726133604428000002600000
private def cert98 : Tree := (parseTree 62 0x5e308c24a3222b1b12b57a911520c090a8268c2f8919c8954785c6ef861a8461c303c2a4a713e44ac6581e29ac2e6749ff4bc5cce5cb99c99e29912e671824691dc07404fecce4326c0bbf561cf8a439f13cc52b873e260ed3c889da1c064a9b5a28eb03c2558be4a957c94f6e82e2f929757c523a249830295238d089ab6aec082cd62ae8a52c3645b573c4ad2716d5cc2dab93461d23982987d09427e918a341c84e322c0e185638c8a427af38e3225d803c8fcd260e5a54139420296af300729b7248422461eb7186311870c0f0a92acc10c95a091cc89247aac609c517c4654303c2a8a6a6084c31581fb3ac30c5495fcbc618a5cc31499fb39130c5186614206918e0760515c0e7b5ec140bd61ed7a43daf3c7b5e6140bc89192620850a424087a1d0674db59a66b144a356699a90d334f1a669744a3225ade30a712a058ac7b9375d8b298ac4dd74a9bae79375cbb2989143fb187d0950a112a266104cd96c6168563365a4302f3c9ea65e16848d73260a0a517c24493ee932963d434a0c31581fb3ac30c5498dcbc618a5cc31499fb39130c5186614206919e076052244e7b5ec140bd61ed7a43daf3c7b5e6140bc89192620850a42409121d067c605bd238a0e7b0696956a22e91445cf288b9769692364898290952291705cb692c5daad62da4a43a973c9b3e5ddaac8d552609d251602449401d2292).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part98 {v : V} (h : Model v) (hb : inBox v box98) : False := by
  exact check_ok h [] (by simp) box98 cert98 hb (by decide +kernel) (by decide +kernel)

private def box99 : Box := packedBox 88301706481390648139000000000000000000000093278925000002500000 136586912952880974069064261505344220603316136586928000002600000
private def cert99 : Tree := (parseTree 62 0x3e1851923591518f518c108a2d08c606070501845046c6c0ea8d64c932efdb2178c9e2f192e5e324cea8c8978c8c17548de0512043c0158727327b60a482b3b7d94914d221089e421130a48244801204ad146b10e82e4c0adb1cd84382ac89f655b3548d8e679b1ccbc382913cc48463451b643a24ebd316c73610e0ab227d956cd5236399e6c732f0e0a44f3121ec146d90e893af494d44582108ab3511486a2278d444b9a88934211228ce983d4954a102248b62a981dc7d0927d0864378731e6a22c1084559a88a435113c6a225cd4449a108914674c1ea4a48d4811245b154c0ec298160c7b6b140d52a81a9e50352ec7b647cc1386d5274814be50e86fff835827583c24ac609d4ac13a798274bbc249114249cd086b14390ae07484b04614e494e3cb8394e314e26b8221e14061120e8b190bae106b2ec0d93561acba525b6335973c6b2e60b3ec99d8191359718e210606876034f44e8af6c1f8b10f0d2ee1212c7a3457b3c8af661b04c9a2c8a22a8c3dc4a8d080c03d4eb024038f760805eb0e3dd2885b19c7b9f38f730848a475420cd10e42ee06ad15ed8214aa5173642601463aebe839a7915ecc01899300914579187d0951e118a06bcc4e0cec1b4a528cfb21ebda370673ce0ce601448f5ec8b8318c6524acf081406c0b0c3c86e2563eeed2dc4a91290d1b7129e2c8b3083365f32550ad548b6eb8c5ab4a15345c250b11149e962974e0a4aeb14d752212b1a9ae9e535d2eb54246ed13054528be522c976a8951d8d8914eab47634975ec68ec6791d8cc1cfd914683187ee9473a91220b630b12d855bac0bbd56281aa5b4d6350353ca06a5d163c8da1a60a225092a2d0e583e69ff9b12da3567fe691c9d8cffccf1ff9983bf122750a30d292b141686126ebbd85c0ade5495bca52b794656f278ade4b91fd942b791837694226914360c6deb461055428136060eeb0a04d2919c9f26d5e28132e60ee475d53060d289252067d17840899503533e9288eae58265aac3f6f4a7ede78fdbcb9fb7934cb5227ede3056d28a512072914a40f00bad49c7d9d0878582114ac2f8d485f1a7cbe34c1f1f912694e18a48aa0513443b0d8640ba8a74bfc714b8f577f8c97f8bd7f8ae6cf6471c204d115840e89af6fc5143d8a9c1ac68c6537f9488a1e79143cba9c1915c54ca60a274487106b27993052975626446aca5d5214ba9e6fe58dbd57322322461a307e1281c231016c57108b8a5d589911ab29754852ea79bf9636f55cc88c891868c1f84a3ef48c405b15c422c447b60a5a2b111ed29e179f4265e447b2ea5a24454918bc14ead0e81fc8a21150df202512ec4ca255960b2918ba428973c512e5cca248d2048b424111228a421d200614214a894ffb034475853fe90a7fcf14ff9729ff26688e44a7fc66984e08408ba290ca1e98068275d43983bb03c575860ee90c1dcf983b983c572232490800c2f88a27c8741edbd167d08a244a16c848a2c67bdc117cd61c17a5382f3c705e5d17cc8899231cca1c82d0b941647308a24b4228a1e8a17b4148a0c060a0908907f1ecc6be5630d9607d72b18cacc3652186c9e30d92e61b24cfe048986c8c350a15d48d603c02fb7c7388d6071aab2161ace23521c469f388d30930a44c7d31702879123c40ec36d77ad77ed8bd16ac790654edb48bbf6795cecbbd1691bfc4c1614a35d48a28c5d854a0d60c086b128352a5069e99857604322546989c1503a0005a48c87a872e67605526b237dad5c94b6e5217339e2e672e5cce4cf14c897338c14b4810043c035bee735e9604e12b3e15acd7a521af49f35e9308c2a4458d30a428735204710ec383522d56ad8a7e0acfce6b55ab48ab5678e684bb7ae917eb4ce90a34e48a2985da51c7d0c420ee680733967eb0294959134d6561a97e090b3f4f167e982cfd2674fa44b3f46d08411fa1e0167383963eb028d359104d76b0cb5cec858fa7cb1f4c1ceb91ea061f743a0ce27ab50356069f6b0cd2d5a81aa550353ca06a5da114895f2628850d12319d21d832a0d413cdb1337b564f36909e6cf13cd98337b2248423084d28e8520980e85a8dc30b0c589cb9ab2c3148586278b0c4c1cb99125d71845a9502c9361c585a81242e6760559ab230dacbc994a215217339e2e672e5cce4cf14c897338c1374812643c037fe8735db604f4ab3cb9acd76d21aed9f35db308c024456930a028729205010ec396542c983d898bcab260f484c1e78983cc1307933179233889844894744914295f2991cee3a78e07322acb11d216239e68d58f97572c4726732246259308ad2ac5192e3940d581aacac32ed56a06a9540d4f281a9768452259098a4143448c6728760ca239058731bcf50d282e67605d26b1a5dacb99d217339e2e67305cce4cef0c897338de508a5051be43c04477a733cb60c90d86c46accf2d219e59f33cb308566445e521ac1477d0e838d742c50d63180421733b069e6c2e85565cce94b99cf1733982e6726778644b99c6f8843182906a1e0236e3399e5b042b357476cbf54c867967ccf2cc2159911a24852051f843a0e6490b3e848119071ac1c338c631c6d21733b03c53585cce908484f1733982e672678a644b99c6a60290921d020b9139d95b14ceb567656917b978ecacc1d95934ceb22ab29842a9427c8b428cfd5c7146c1267d61c51a438a33c714661267c8ae82911a1c071e1159038b02a2d5840e296e757d26d7881c4c1038932a2d2240e23098d28a65156c130728ff9090be672b3b580b8e19381e29ac2e674a5cce78b99cc1733933c53225cce344814a8d0ec10c021ffc9c67cdc10d5561225a57c06433cb3e6796610d548d30415621d074fb959098b02b25584262977c17caa17884c4c1098932b25224262309bd28aa1152013072703117d158bdecac5f454abe8a797d14bbdec9133a4d450c650a50443a08943c824641c6b95b4b0cfb6cf3c6b2b694a56d278ada4b95b493386f2256d2350025f820a3d0f014a0c9ccf2d897e3ac9c76b2abd4a90ec867967ccf2cc21aa91d2082e943a0f8642b3e843115dbb2c2c47627322acb11d216239e68d58f97572c4726732246a51308ad294816c5151338fa10c421c3d20b231322469eac1ff1b0d38559a7aa534f53c69ea5cd3d49a26c9134f5180a12228904b88780af5d4e6796c1cadb0d3fd5f77b2d7b3219e59f33cb3067964d0d5488b924124a1d87f4af595fab139235657ea90afd4f5582c5a52b95fa9339232343c9843c94b40b6288bf1c4a76c4c19d5929da4253b3c4a766094ec9983391bc64c2184a39c48a14ac26c483362bbbab120cd2a4199e48332ebbba44f6d31702bf418ecd0e819114a0b111b70e2b19072aec004b2db99489ed27d8b19cab9e3957300429f64a272ae30ce12b2822c00b539b18011655800966efb294eba42617468b2a7b28d60b144b810a130c914595187d095ea11ac05c9f7f8c490cec105155aaab29edea450b6348673c90ce5cd7e49a5ad91486718334944ca918035a9cec13ac4b56d621e3ab609d49ae46c13a798274bb96691d964c1874a3a648b259cb4563676115ad873f6ad8d9d251431b1b39e636730bf4a44b56c614625163a4585e22a5b97cb1d926b72f948654e8dcbe4f15399848872e54269b9645cbe4633ba51cca460c2ada62b5fb047e158ad7e95de58d5afcf2b5f9756d323864982be94a4114392ee9acd22c7a75c086055c1e5a438fb4707967ae2161b2f4bad3d917db118e1e956304cb5cad7ec11f8562b5fa57796356bf3cad7e5d5b4c8e19260afa521d2450e4bba7bbd0b090ab58ef4295de84f3bd09790ab227f6e30e512908d2247025341e22d8a52ab027d75585be91f2cd1e16f9e36d58bc052e420e5153748e16f8ca0f4a6008d21ec9313fed625d32c2e5db197a52a27b21901a36e873cdd0e5d24bc8b2548c5a74a16248c0e823e8633e6022533e493e3cbe393e313e269c22201404114019a371899985092ac11d08f508c2a88d086890501040081e0331cda1421b130b158508694b6d7c8a34f14219728432461624660d30611288052068117840899103935fe789038d8273cac28894b85ac881c679038cba071934e792281c6345e1289ed208d51700b8ca9d455c4e6dd8290aac43e14887c27d0f84c21f0925215223e49826e94550903cc8aba07a1a219967d08a23d6e70849aec4b2355926ba424d73c49ae61c154cb2348926b8d2724a37c48a185c36c2ef362718eacbbcd217799e50182e532e718e44b7ac694a252d02d0c109471aa131032c86251b245523a11e011ca11859119e0d120a0308c082a58ad8b59054a520a93fd52b0354ae41524c9df4890548c26d4a16848b30517b42d4c74c60b5471b5465b545fb5458b5453db351b544c1af4a94088b0223940b4e5244245e960a916b117a52a2f49f45e92e8bd24d522c8e8a2618e250f5a450dbaec81571b1265f60c486ad45052a8a09e51412ea2824d890c8a8a08c2204a31d481bd45c02f5b6755cd62cf82ad57352aae69f55cd30ab9a499f048ea7a6148a51ce240e0a2d8668585ceeb85f7364eeb2c4b2f8a42f4eeac4eea9df728ceea60bba50c8a40d8228d0a268e8cf3213bbb12fb9564eee909ddcf13bb98785532fb9224eee34a7928dd522869dc830cbdd89ed1ab32f74a65ee78ab84c205abbfb299ed19132f71a69295434ad0dce23ac623255b88ea5711d3ee23a5dc474944649153b918b62944e49141609f1094f5b9c824c16244aab1439ac9305292609e24c12e58e647f6d305fd28729205f117a8089a5035354ca090dc58688361bb6ab43714a86e2790dc4ba1b893518d2286e2346bd28aad207791700f91f9e815c3079b28159622d7c5e97a815628154f07946815305ed2864d206dd146611347405f911a1582aa3ab27a94bedcc88d0a7d1a14c2aa391efa4c16a4a3194814f456503c0e2f40b24d3625912ac934d212699e24d330c16a6591244934c6932251bea4100a2d8c165a61770b138af565dc290bb84f20d2c13569738af22596a34a0d288151685f83d39179582a42ac45e54a8bca791794ba2f2935485239d69862c942d891436533a07d08a24489ae27d0862127e810991226b2d9171c7f6c3e96bd9165d175f7a1ed9157f413c9e5220d123b22982e89435a902248a200844e880fa6815e11c12b06546c373d56704a94e094f1c129738252687ca44e09461b050922412221e02963939cbcb0457f56565e95c9590e5e4f9cbc9880353457f22dc1438a904388761f461565d42c4e18d5dbdb2deab217509e2ea1305d424ce18c8f5fa614fa550b85ab71390b12f53564e42909c84f139098704532f53224e42308cd28e612285d414b0afed89a97ab2bfb4a57f678afecb95fd92352f2257f63052128885184c50ec1f94c22951c31f9b2951964157c53d7a951629514f1f94695130611286752071514625134732089182758ba6aab5faf4aee48c13a798274bba6a913c4b185a094962902928564f8314a8a86f901235d6056a6b054daed5195969908d74f11ae97235d265bf2448d746c60494fa1c60068428de392dab05386c26955752ecb086c84b6a7c96d4c188191110461aa43a127c54b2af1626fa2acabc5295789e2af12e6fa24702d30481288b1185290e80d46d2072250b7048d2c093dd6298359234a424693e48d260bd548894a33802895a1d09645d59073b12ac55641ce94839cf1073972ac52327499b81445c8c2c6874056111055fec0df8d61c83291eea42aff3c55fe5cabfc99bf191d30d29571970127c10554877001c11af30e385b15c625a742f7960792ab38c99662590bde499e4a912f791823e90a00bde074150e90e6796c10865651b32fd83219e59f33cb3067964908648a85a70ae242b8288c21e013b9159bddb14da705381599ccca4f469105b4929c091416d1837091dc0744936c4a625ac4fb0d59395a550164312d247d8644c4b460c82417fa2d981d1214598971ab03af9565c6a91f3578b8d4c171a923af9225c6a3072928ef52052d16c5a56e30ca4582043ab329148be8bc652260ca449204391c524c1c64a13b45a167840e4a5760bdbeb1295d2a52b925edf2294ae31f4255cd0e0211dc20f0a6278bae5a86b8ac244b1130d59ae2a57455e35c5268bca44d714642850c8244501d85ba5a399e5b025d559d80d6aecca51be90cf2cf99e59833cb2486aa444ed204610ec0e1edad295d8cbbb626daab426b4a7ecc9d9abc94ae49828c8a52b8c10e4a27548b25958057a37185670298757ff2c9ff2bdff2b1ff2a4530e47fe5307f928c2522c5d9e730e68582575ab39a148d92bc734260e6849257591c984c2064a9165cc2e4a5762c12ab01cad295d2a52b9260a32294ae313d90e01c36220d20131705ef2c096856605b5912da568e642f79267b6a44bde46082a408ba1d05fd9039f87b12303585deeacfc3d2da8af1f879251f9227e1e332c288b520680ec9a8d114cf2d81486acd246bae665eff6433cb3e679660cf2c921aa911544814143b043dd8b23bf625cf2ac8efd25962f11df9823bf265cf2448efc60dea51aea47e02d8ae088618b8b040475662e29130578c5c4c18b8924047224a3a3069d2843916855ba7b8e33d8a31382a9fac41934a83264954fc8a0c98c4d6438069b5a82f15627a66acaaf5291632178a923d33225e2a3063d20bad16ac0e894ce6c4f09623d3291026796c0b6f565663599e5a533cb3e679660cf2c921aa9133cb1964116c0a4a08780aff3967d090232cda1828430fe9948813b41629a0eacbe6d2ae93254e2f1da0983b41269a0e44ed046131250e022d8ab22771aa0b04539586a8294d5049a29c91354118cc0a46e8701aaf7ce48626706c10d55619e5a533cb3e679660cf2c9a1aa9133cb18c40a548876096b85676bac134ad61daea53b5d3f56cb076ba4d34ac89dae8c3774a91b035b024659b4394ccbbe06c289f614ccbbca5332ee99b0a27a25332ee62e4988b1950a06a8661cc701e63c0e3891c9b0435558679694cf2cf99e59833cb2486aa44cf2c639845c0294c21e02dc8559f42188b81b061864b13f6b56444295d5190c324f42cac1864923f6b2261923089d2864116c544ee38fa10c426628a0fa114487add44d21eb7446a82c114e561aa0a52c5f306a824d14e489aa08c7608e3050b0422d43b0e056e733cb6086aab3cf196aa590cf2cf99e59833cb2486aa44cf2c666046e8291421e030ff85881389599b03ac5565a6a90fdd78b4d4c169a923ac5225a6a305dd284e116c51a92bbcd5c49e2d5f9ab2643af79aac12f29e6ba913c591f354c1a04a34448d405c1558e6c3ac56298cab2a6594964d22422f1d62924c6522758a312c285a9222c0ec9d7e014a30d89a7eab28c34a518648d3f4894618c2109168482b645b603a25d0111310b62ea4e0a596b0febd29fd79252cb227f5e3133d0e01787720f37a9b069b695357509decb06ee923554fb9bad46aa934621226746319fd2868170c8170b0d6c1d868c8165c815f92357c8152ce551c814c16c4a11948151451114227c40e4d7cca23ed16097eab0fb452cc2af1f68934bf5227da232f0286b520b4916980ec2e72f9ce1c58a221ab38714ad92bc70e249110c89c388c860a1f348374454703b240be3145d560a8e2b117552a2ea9f45d5308baa4951c48a2ea8c15c4a26948306454a03c0340fcb2aed6267ceacabb52577af1576982aed2467ce44abb460fea51c1a409fa2d8c5a1762ebb89510b04111566b9e91d1578d73cc1ae7924111226b9e307fd286cd16c61c08b8fa114480a9b10ff7d8e69b619cbab3fdf4b4febc7fbe4934f489fef8ccf0a234481903b24191a5337562e68e09f4eb107752a0ee924fa72283ba3135d0e0202cfa12cc981d171c164c92970fcc8c4c893908af06068501840202e13a607a5c64593a4a563f3a313a26de22b6181614020a0a0780cf87a9470e2a64d9470cb470bf264b020caf470a78b8a3470983049522117e0bc6044cc81c9b7ad04988ec170fd62623a529513c526b0988e4d70fc8a6238c1ba4a218482a0451b04c0cade6737a760869ab0de9d29bd39fa2258651336dd24869a44de9c61a02550dacb8826eeb04463599c6d69bba953774fa6ee984ddd24bc5245377460fba5147a414aa2e021d595907ab127db5641ea9083d4f107a9875c5391e5227db2241ea3089928bed203817069280b0bebd89cd5ab2faf4a5f5e7c81dcc69da9d4e291cd5912faf18662954331931d3d8e17fed93d8cb0ccbe30abd3d8b13d8a77fea33d8982ee9431e903668a3ce89a39e93c89c76c4491b1714d5a71da5227d3c9c76497a6c8a71d8c1544a27c48a23353c54a2162b346b128852a5109f4a212e944249668c8a5108c4514aa503a09a1c884c80a9b4521a2e4b8ba538113aacd1365d135fd1357d1352212d23a26982da94298902d48a21c844f6807a66b4912284b0537b588a12948ef4f228493537b228a12304a1285ed208051448132c0f035bcc1d0a9d8284dac280f4ba98c8854e7d0a9cc215392509b22854e3047d28779207c117540f416f45ac8bbd8b6ab81d62ab30994a41ee78c264c184c923ac5226132309792850116c5aa113be55c496c55fcab27caaf174c9a4dc3306caa7860a44b6247e55306d928cd523381745df1bb2915c31b1b2915963e17c5357a915629154f1b1469153060928669207091475d1347314290eb1589ae1ac8a76b2a734b052c99bebc758a491c4489d628cd60a1c348b25f54e52da1606e5ab0b685296d09f2a1b305b424cdcb4896d08c3594a3f08af02b1b009702a1f6265deaca87d28eb2f150f9232ef22543e3078285d120b3515ec0ec9551144eb158a388ac3ac54a758a78eb1492388913ac5191a148608720d85c50aa86f9012b636070ceb0ad8d295b19338672256c6318422e41c6f10e44509b1cab6581bd9acc2265949642ad93e55b260ab6491bd9912ad9195a12140a646875a01a1267ed67266c5297561c99a52ec5f39332494ba44e4cc62485237a1c80f23d411fab12ebd57a70ca984c847ea48baf4891fa8c19948830727545a28925f1241d86e630303020cc2f09a3114fa10c489c7890fa10c459f3cb0afdd89c93ab27e14a416c857ee78afdcc15fb933927239569842895da0a02058283501c384891a4041584e134622d10b854e36510b2d10afdf0e510abd10a95ad28c63260a5250ad24097a28aaa114f2072656b71728b89150abe5164e515ee515822a1239809a37c9464291260b429c01184712c4abdd591c4a4c71f21f93c471260df14cabdc891c48c22f4a13445f602c14ba16e1c1183e134622da3b8ed2365a3b2da3afda3ac0b0a9cf3296d22895a26c4a260b7a5087a409ca28852113ca01e98e00447d086244e3c484552c4a7a559154a422a93c4552608aa4994f49128a4d76d4c1b24a36148be05c17a552c2f2762720aacbc9d297939e2f27305e4e4ce414898326d5026127a508122818160b8aeb71212246908b2d89509ab22cb4865cbfc6ebc4596608b2c9950991af34c2294a12645ef02c149026ee5c7122bb57cb8c9cb8bdcb8b04576471b9346cd28c9122781685340930550df2027d08a244a16c8181b05d189912f4b7127c557e96c9e96bde96b1e96a64f8a45191352553076128c3922c5244ab030260784d188a41f6c4ab855907da420fb3e41f66083ec99570918884d4bb4c2194a36648b176b6ac2bfd62725eaca5f528a03215fe9f2bfd310f0a6725e46d8136a7530b312ac5bacdb8fa10c489c789070912349ee0e25046afdc193dc17bdc163dc14ca08c8994a6b0ca60e9a518aa458a3f2c60602c071537512685c09d5ae685966857e685614c14d1c54ae9546685305d12b2820401089d103534e20088965894c4ab22594844b2788964c112c932989236709846e9468290900562f0fad9b10e29e6e05962ac93d52127a9f24f53049ea4cb2c48fcb26165256a0158ba43871980b03daf58660294cc04f998098dbc53bc4523daf22660230f652886120a9d0b06cc02c114258c47362284a545093e8a125d1424929bd913aad187c49518100c0d609d04905803467950a7cdc50b9b27cd967cd7e7cd627cd4f02147cc36401306012ac02234179c089a1039331f08899c58973eabb10658286426713e4ce26099c49973e911d54d22c7185cc95600582d6925c40e6c49cfd59039a420733e40e66081cc9939f9118c4dead4c2734a39a489402c170414c95c70b526c95c6595c5f95c5895c53b5251e40d8784c1694a180481a4451b444d1cca7842ba76255f694abecf957d972afb2467f644abec6988256c034822ee2416a1be40412250b7008455023275d60665ab09d75293ae93332d230ba9b6a298b011500e32687422a814e184d18953e843101d53c8ebc70264f591c6cabb2c9d78a64c9e47af135c82046d1c4550e8480279c887d861d364f9b5910fa4221f3e443e60b16c88aaa35182ef01d09a31359f42408edcf5792).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part99 {v : V} (h : Model v) (hb : inBox v box99) : False := by
  refine check_ok h [box49, box50, box51, box52, box53, box72, box73, box74, box75, box76, box77, box78, box79, box80, box81, box82, box83, box84, box85, box86, box87, box88, box89, box90, box91, box92, box93, box94, box95, box96, box97, box98] ?_ box99 cert99 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part49 h
  · exact part50 h
  · exact part51 h
  · exact part52 h
  · exact part53 h
  · exact part72 h
  · exact part73 h
  · exact part74 h
  · exact part75 h
  · exact part76 h
  · exact part77 h
  · exact part78 h
  · exact part79 h
  · exact part80 h
  · exact part81 h
  · exact part82 h
  · exact part83 h
  · exact part84 h
  · exact part85 h
  · exact part86 h
  · exact part87 h
  · exact part88 h
  · exact part89 h
  · exact part90 h
  · exact part91 h
  · exact part92 h
  · exact part93 h
  · exact part94 h
  · exact part95 h
  · exact part96 h
  · exact part97 h
  · exact part98 h

private def box100 : Box := packedBox 98986708578130974069000000001037790000000106639425681382500164 112444309717131246251026932302672110163066136586926500002600000
private def cert100 : Tree := (parseTree 62 0x38adc446b846b8389040acd706548f5f8e15ed7058d7053208123ae098396941608a60443a81a9e3c944634ec4f035618d3a586c5f20d13c634e60c69c99e069131a7186a0942809300589b42b006bfac5052559afea59285f23ad3c6bfa60d7f49a0a49135fd18734942a094c05837996dc7232c1143561c8ca51ed5f35413c723260e4649a28691391918732958a05640302208edec55985623b7a5c1d5f2f353c8ede5d1dbc92b3091476f1885c9438088c0580aec4d0476ec4acc5611dba560f5fbcd5e23b72e476e48acc4891db8c2174a2024421742c24f142d25fd605be2b097f52b38afe46af12fe9825fd265be24497f461442515ea2c202610986c21d).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part100 {v : V} (h : Model v) (hb : inBox v box100) : False := by
  exact check_ok h [] (by simp) box100 cert100 hb (by decide +kernel) (by decide +kernel)

private def box101 : Box := packedBox 88301707299100974069000000000000000000000106639426500002500000 112444309717131133594026932302672110172610136586928000002600000
private def cert101 : Tree := (parseTree 62 0x406c43cab6426ebb02156c28b14a4a4e90db5d126eb9e4dd72f330a85cb64511d461f4255aaaf8a126ebb02156c28b14a4a4e90db5d126eb9e4dd731330a85cb64511d461f4255a7a24a001e719e1a12d9fd3a97a1f5201572dc4079c66f01e719aef01e5009106d10358cf30c394558f8e8088148e1e119ad957d29673e5273daa20291c3780a470d851112987ae44090a0cc210315608df8960be48785293602f921ca088e67102f921bc0443fec01e823af9f66500dcefd105c4273150dc5592f1d5202b6ffe0729ab015b7fe403bc938815b7fde056dff5e5cd4a01a937a2087a6661ef98aa2754f8502b2cfc24f9b2d22d2d26ea4bb314605659ef015967af1d2a79b5a440acb3cc22ad156010a98e0adbff8522b482b6ffc8082927102b6ffbc0adbfebf2859402fa6f44137f8cc45c31543d2eb980be4878313dac05f243940fbcde205f2437817c90d781dd2807977688290bb9898ce2a88021e35679d813436177fa52ae9487eae89679cf2cf397b14543589229e223120d2ac2042ea00ebc7f0671559ecfa97844d201203dc4075e3ef01d78fae4cca500a265d1031b4730bd54558d8bef724f1b049e3524d3e948d15221eda33eb6249e33c93c65ceaeca24f18c3b54ab1bb38ef630042c0db9b10be529e94a444374700427a0084ba5899169c118cdc95453291026a0ec1097561a83a48f2335073c6a0e5ccc449a1bd9135071984074097d14e715ec526bd59c57a438af3c715e60e2bc9a4d791e874c2864a9171764e25796255dec2565b1419d292a8a350673ca0ce5ce00c8a30a8c4434a3006b01bc3481d1e6056531e4904451e3d1e303e2872229e1a80182414080584c181114a112ab123211cc0f4c0c0d0a2108c78689850181614ca4409a56b041eb58568a952cd90d2b4b9a5693447922695a33100e412d749cd1f58a21eabdc165c7d64347d3c68fa609e14d10f489a3e8c3424aa002b196f50e54e963fa4d8a0ce95419cf2833976885228c2a3110d28c01a408701a071ea1a506a0ec1097561a83a48f2335073c6a0e5ccc449a1bd9135071998074098d58e71dac5280559c76a438ed3c71da612804894b58c2854a8171256e4a7f63282d894fe94883d195539ffeb5e4a7f2e69224513846218251c035809a6840ea0301b2c3927a625a51e261ba6136d11600c100aa250c068b8acb1e4946c91947894725062504da8454430382b0a65220414b1807971394cb1232913e0fcb0c130a1f089c86ae860905020169c260fc5c5253c24a2644ce22e81ada183a140e05453291025a62c4eafd5e0632d45b216989f3b25305a624ceafc896988c35a4a11542b198ce6e0c7a8694023e86d13d45c7025c3b0b0dadd29180a236b73e6d6e614d153ff1477e53758930ddd29c40b537cfa0113f589c0b6227ea529c54489fa7d13f4c12c9942af322721e357dd3117d2ac0979ba0f69d8990b61ed3a52555447b4e7cf69cc1f32a133191dfe4d21ab187d09466058a7f2a0461f2c4fead5987ca530f93e61f2625714cfeac8987c8c31a4a5902a196ed2e3d7b624fae0acc6b109cd2a1399f42733084e64d598c89ef88c4364a8902b1c881b02a104f2a13989488b035c95652be90a57cf94af98295f266b92449a44617325088a158b78a37060838156d21c659dc0d725594afa4295f3e52be639314cd724894af8c2e64acc02b16e46ee0c7d0b622692b02096c22db4e58ba948325226929e6875b597584d25265bce4481d34c54461f4256a9d96b12672b02166c229f4e5ab297f1d913394f345adad8ac2672932dd3225789a5f2e30f9928080f9365fc00e1c581ef8ac2c9672d194ab58c870e278b79cb9c389342e9233169a4ab630bfd0f00f8d71d359581b9361472a72b5d4a4412913594f14b2da152922fa32287f230f2d281818600f4195d920d87d8a32dab361f4a6c3e7ad7163ecd5cd87c9a32d912b0d1860a940c09631b161c54739b5008876d6cc3fd362b3ce0bced9d46ce961e952c3cf2c8adcb0ac2587933051226cea30fa128fc0f54586888f0358aa4b82c7366e2b3a34fa5469f3ca78b71a6b08d3e4cb5d48999d8c3ad4a3b03d4dac2005c8712c35607dfab06a19cdf1529be29e31652e6f8a4d082c8e4526fac2618b21e0211dc3a3a8b170b6c211b4e8ea2953257cf6fcf0d62d9e9ac23a8922f7f22824230e9d29700f418c38a0df458a2f7ab37d14a6fa27b38163c215cdf449a2f7912cdf18646954354981c56994881048a62a861324ac645323c6830ca2e4228ae232c1a2215656188814d612b911460f900f240c2b88d6068a85514d1fb8a135b124b6c426b4a51868909acf2135984f25428232284d634fa12a94473789172d8894b622e5a52c15448b967d172cb9532a9dbaa14619145cb1a844946607806541d069cec5026d598d9a531b33e63666089649a04d9131b31a6f694cc054331d11c38f50d2835c9628bd6acd72529ae49ec6858e7c5735c9268bd644acf461832550b778a7062166d1d25b23c7dc492bd80e149177a742ed4a85da7d06d6da4610bb4992da919534d21511879c943405c9a22b01f3ce24a62c11ca48c3d3a236a5446d3e94ab6218b088da4c9974890708d9504c3e84ad5329562f8a7023955afc6d3f14c8472a83e2963e294fe293493929e80a8032bfabbd5c49bfd82515937fa744e94a89d27c97d6c9c96513a4913a391d964d211b187c095a0b16a51de4e0cb6d3de4c9de4be48c66fbc963bc94c918c790c254c015004332315be301129ce2753256b24be1f071bb10d160a0104a0d285e7f9c712533608254460e9d11ad2a2359f4a55b11158446b264cc64483cc6ca3261f4256a8ce191109eb1e94702916a275b4e7cca94f994f8b92db052c9f3292205f22724234f4d2b010288a0b4c589d5fab2d314a5a627cb4c4c1698933abf234489b8e89865494e60562df3f1c3924c568c140b68c94347c646e8c628c4d7045d0344c28040b03d434a0f6cd88cbb51187a73db34a7b667cc196cf6cc9908a9132b11a7d0954a217744757ac4615a89ab539d5ea53abd3ee76b2757a4bef544eaf469dc250b81d81b81740a0838154b1ed89ce9ab24cb4a7b0c858f67cb1ecc163d9339d3233f69b8849863a94e20582db4f1c7d086203118d02928e8322be362721aafb8195c4590af8cf95f1982be326721a453b13488246189a5428160b5fac706).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part101 {v : V} (h : Model v) (hb : inBox v box101) : False := by
  exact check_ok h [] (by simp) box101 cert101 hb (by decide +kernel) (by decide +kernel)

private def box102 : Box := packedBox 88301707299101133594000000000000000000000106639426500002500000 112444309717131293119026932302672110172610136586928000002600000
private def cert102 : Tree := (parseTree 62 0x5e985e925e8f358e5e89b58881068a8501020281507d0ce21209b158470e0f6c2f1b4bd54bd132b65e364caa148be0a68d525103220a1216127f4a684189a92b0302ad91673535486a6a78d4d6ecc60d4d49f7728947f8c3094a3004df02e4d9286038dd624852c2e7db34559d74152a98a9eb295b5d0526836e44d0146a5b251882602924346dfb893d0b02506bf9367431f4a863e792316cf4d610c7c99446917a14d2329187d0954a05ca6707c5fa62584ac188da8b8752170e9e2585365c3a60b8749cc828db3a719da509020b9a168133c732bd3b1362758af4e90e28cf7c3adabd393502723e989a66c944e88544e6edcac61ac0a8e5639535b186a4630d3c4b0a6d8c34c31869357f323e229861095606ae2166366c5026d598d9a431b33c636660c6cc9a04d9131b3186f694a6082a085632f12dc84f50d281f4441f442225a25cd3e842128ac8252d3162757eacb4c5216989e2d31305a624ceafc896988c32a4a700411042b16a7fae44816068deb180dad1205222409e5595c448130964e45f7933902a81bd0eac961183913e112560f850f068db708d5068b050081507b4ec105056201359ed3a43da73c2feb87b4e61310c8e481c83cb6c5a323b19306c46474bdc6c68c8e7bec71191cbc8329990d9142cb187d09416098a2bdb0447b6c4881c0c85d6140ca528193ce23850325ccbec8920a620850faa25928f6269cc0b14ac156730290e604f1cc0974ac122688e30bd9291412465dd7b8f8dd820ebac40b6b3e3748306c67c6e5ce3ac9a679913e371840889c607607a838e930ec17e55624c3a447793c930e5d7e5489e418c36e4a81d07c304e5d62c7beb139752a33af378e272e9764bd228ce99001524f269ca74ccc5b8c0b0acd8a288963078586e884dd045e430402ac823136301f2c5928b825b81e7811b80c150a01040202b299488125476260eab0951d28d82f183a911b04c310a218443102927707ed30f9627f56acc3e52187c9e30f93061f24cfeac8987c8c31a4a6304bc02b18d4e8e37ef60916eb0aa6d2b55321bf79e37ef306fde4d22dc89bf78c38b4aef02b1ca95701c0f8d7a987cb13fab5661f290c3e4f187c9830f9267f5644c3e4618d253c82698158c58a67578b892d8b04d7158772694ee4cf1dc998b9f129eb064d35c489dc98c3c64ae102c1c78d703a4d607b4eb1c49ace93521d269e3a4d30979644d827e40e41f1af2c70413ca8494ac4b91d61300a53a75eae162fa3227c498821441e88820544ee90da5a62c4eafd59698a42d313c5a6260b4c499d5f915124d230d1865494fa0820e8582d0705c4952c663dc1220561be3a437c73c6f8e6122048913a26001c83f8e759f4220914c1a212).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part102 {v : V} (h : Model v) (hb : inBox v box102) : False := by
  exact check_ok h [] (by simp) box102 cert102 hb (by decide +kernel) (by decide +kernel)

private def box103 : Box := packedBox 88301707539870974069000000000224170172610106639426500002500000 112444309717131191785018593502672110336962120623228000002600000
private def cert103 : Tree := (parseTree 62 0x17060125a0853064e864af249583ed0237818281404096153ab1bce70e52a261f506f7a954a9910844fa90d5e3a9954192245722842230fa128f01393595380a9d58de7387295130fa837bd4aa54c884227d486908449922b914211187d0947809aa6ffc446e76c104dd60b7b41b9da5373b26882a44dcec61c83960216da1d04ee4c39baeb03cc3584e0d042e296bdd90dd74f976a98375d24834644dd746148218c21e0265a85e6e38bf93814fdac2a268299d4a760bc533a48bcfc894ce8c5c0a23e44b23986ed3393628616acce4d2141e9e3393306726490c2c899c98c2a64ab204a17215ae3735606e6aa4dcd541b9aa537353c52d268dcd491b9a8c2234a4804d403b1d4d74fab7713eed6058565f0ea0ced529053a431ad3e455e7a5c5d516c917f091545b1894494ea09c0b8ccd084fa1b44332563242e039ad65a929d15a52a2b49f6c55a456926528a4515a461f42503020501eaa83821267b8a171b0d896d2c9556990297329793204c26409244712299023091528c41068d0f53bf4881438d828336aa65ac50e34a7bfa79438cc2871925da522a1c63106528ac12c75e95c133cd89c1b6aae5ab4cf34a7f767933ccc2679925bfb2299e631089299412c71cc8b80bee5f181055b85c6b09fcd5817dcbcb162e780bee5d802fb97480ae43d102fb9732f8129ab50f08a3b895a85c570dd812a9ad3d7756d2f2948d0cf34bc98697926bcb645a5e4619025218212121e82e11e39f7bb1215d60666ab57edac9e99d814d2aba0986053247a6a45814c6289253202600fd2a51d6fb09e86c33a7562a6ce75be97e557f76978d814c1d6f9249ab2275be30c6d0f00b0102cbf2d894d5b09d2da326b30d94eb2ee955ca4f2cbb923e1922b2ee310fd295411bc0f41eaf5a00bee5f181055b85c6b09fcd5817dcbcb162e780bee5d802fb97480ae43d102fb9732f812aa550f07a1e2316edc53ee581022ad352556b65e97cf9796cbcc2d9792519322b65e30ad1288b913083dca356ce9885963013ce92ce8f8b0d3d8991092e88c3060905594d0d28a45fb16596b48bf4a917e7b66d6122fc9af489148bf187d094be094a227284752ac0e86d6483b59d4aa53a9526985244ea5460f8217c21c85089a39928b11bd70355b59094d66b9694d72cf9ae59835cb248bde44d72c6040218e21e026b32595abb131b15856ae94f5d78ad5c91c2b912b5718c01445a89247e331a82e6c554555a0b9a541733d87cb082e64954548a0b98c3844a5604a19b7c8e532f62bccd6a65e949194f97659e532f2ea65e49b08c8a9978c4924a45040e03c02e6fc8347a86941895b03fe9584e86953d190c4ac99ff491a544de414c7c0724843a0a27d87aed71eee702ec759474d6677294cee4f99dc9833b924867a44cee461104990a1e02a3895932ab131d5584caa9448d789954918ea912655183814700e450894485581a6742c50c7d599d0a428333c674260ce849218f9133a11854c95660942e3a55c8af6c5694d622bda59925e457b24b4a64515ec67785090a393921d007e94416).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part103 {v : V} (h : Model v) (hb : inBox v box103) : False := by
  exact check_ok h [] (by simp) box103 cert103 hb (by decide +kernel) (by decide +kernel)

private def box104 : Box := packedBox 88301707539870974069000000000224170172610120623226500002500000 112444309717131191785018593502672110336962134607028000002600000
private def cert104 : Tree := (parseTree 62 0x11a604258d64f5e49243c20355e26ec2298181c1541f436889edac255db0a6553a7b6a54f6d3d14309eda4cddcc897648c3e24a0602b4d294804165607cd6b16399cd11d2b48324ae2f20b293483f2282ca33a42a820b961cfec582787aceb272a214b590c87f6278f0ecc1fd89250af227f6233b80ec0e77e2d375d8aef2ac1cb674dd74adcabc9bae4984448a6eb8cac0a928b9aa5506761368d853b29d419d2a7e49ec61850672470d644f9dc61f425529a0b3130e2b05b2f58fd2d69e0cec38a962a9798714939df915984cd80aa2265b8d45e362b5b2ad178d299459e45e3308bc6496b648a2f18c3654a91a16cce61c561798d865c69d87152b0bb9ef11761c5248932452fd4626025502be6c4213d434a115ed8ad29ac457b48450bc8af65d15ec92d2991457b189414a00745214aca661ac1097566d9b2de9b2198693425d22661a3094244050e4220769cf0bd8271dac204d4bbe0c8785e78f0bcc1e17924e3b22581228087407b0ad6ada2c1c36d62b68a51f45e56d124e1b644c429c01c7c0e48d6e534fbb5828e6ab3eed49f72bc7dda60fbb4928e6912629184be9523007c9cb0f6c1bf0560d135ac3da51965e587b24e60a4561ec614052f83a12a1d80872241a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part104 {v : V} (h : Model v) (hb : inBox v box104) : False := by
  refine check_ok h [] ?_ box104 cert104 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box105 : Box := packedBox 112444308361550990673000000002331130102609112444326210612571059 122314409540301173619011212502672110149475126948926500002600000
private def cert105 : Tree := (parseTree 62 0xfa1704).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part105 {v : V} (h : Model v) (hb : inBox v box105) : False := by
  refine check_ok h [] ?_ box105 cert105 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box106 : Box := packedBox 112444306709780974069000000000197940000000112444326500002500000 136476908207561114776026932302672110275770136586928000002600000
private def cert106 : Tree := (parseTree 62 0x9f306028a825a81fa8135e117f0c130a010590fa170451c76062eeb1471d2a8e39ec5b5c51c72ea38e4d28bc893438c3424ab105a603c4d91f807047606db6b208152c1029e31a539040a6208149b43f912b271885494340a4188780e16116b752c194a56ea52add49f342738b7525d6ea4999ae91330c5274aa00c60e6857d60b236b09e652aef2a4857d3c496e7215f4bc2be937dcf228a7e316b5287511705801539471d81362ac51c74aa38e7babd71471cba8e393442123e629a7d095cc0b6a6f2e04e4a6c114a563929a572533c451a71c94cbb9299367b5226bba312392bdc17a00f016b0e214f7586ac35a9eea4287b3c4796714f74ba9ee933e7d23538984a0944ce8b64a08f631ec6c0c93d647b1a48f633c765a723d8cbc7b1936d7b224fae310a12a899447950de980114de92de8fb60e038c5e89b50880868a85505666c0a81a8accd295999fd595c2b333056664eae94470d38bf1295c17b00b131e1c80e8058372349d00a53a013e4d9270e804c1d0093c7f514ee4f4024a490510842c00491e62bd7626382acaf5d20b4af94829e1935c2bd73057ae4cd39c8932a8c2be4a16b4514042d14a886e4567601c548ace95159cf93a39c16d580241eb4c9cac8ab069f425528f6a412785b0102a4f0b4a9e167cb2f4e2a9aba785932c9b22c41a8e695408482907332c61b1ace66524b6af64eae1ccc98399926542a45ae5346c1288e916c9cf58c4c841c0aa521ac4c62559486a4290d3dac38521a60a4349999991239118518942d08a25885828fe15c83dac09565620f6a5c6e5ff175ea835c41ed2e83da48e97c8f4826985256f03e013eb041c00b18176b38014921ebd89eb8700260e00499466916764d1a14a24145b287eaf11c10c4919159b1c626b22b3488d8b8433a44979158a5850c515ed82f9612f8a8457b4a8af67e047062d5d15ec913d89143b7187c09410078036ab1046a2c0b7a5611a8a52351265bd2448d446883238b9a1c04312438e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part106 {v : V} (h : Model v) (hb : inBox v box106) : False := by
  refine check_ok h [] ?_ box106 cert106 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box107 : Box := packedBox 112444306709781114776000000000197940000000112444326500002500000 136476908207561255484026932302672110275770136586928000002600000
private def cert107 : Tree := (parseTree 62 0x284c208a2849284788071086a844da83040281010080ac).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part107 {v : V} (h : Model v) (hb : inBox v box107) : False := by
  exact check_ok h [] (by simp) box107 cert107 hb (by decide +kernel) (by decide +kernel)

private def box108 : Box := packedBox 112444308207560974069000000000163660000000112444326500002500000 130717509717131265455026932302672110146374136586928000002600000
private def cert108 : Tree := (parseTree 62 0x35ad0476b843f1819164a924a8f1e0e4a8bca89b788958604850281d87d0ce216d1b065169fe3656ee642da33ff48b85b4660b68c9ca9a8a47a7195250a02df016a66a050188eb0baf65ce0642c873e623a70c4749926b8e27e4a802308c6456d6064528ada94d4f4f93b49c456d3004881e99382913b0d3e84aa5283862329b607a4aa4f4952115f9e3d25387a4a60f494996ee8e2824a91bdea8fea570ea56929d642335eea55cea553afc4e370a14645924c5cd14fcd6072529f9a953f34f96a69c2b5574fcd2659b64510351f92a81317d213f85838fb23002f18d79c4fe1264e8244e253e582a0a343c14e841c0ab66ee366ed366ed04c0bd14eb42e88ac4e57b228922c0d8da4a37543e7329a7aa444913ed6383d2b28922488bbc8a18d8c3d54a0603d02d4ca814889c5359738d9734a5bb433bae5972911078bb22b93c63e8a4d9b02e36b241f505f5a9740d92a597cd21cf0c1ae29f2ba4d9922ced2288d230fa128f413802278a3329c1015b0bc5d2b5baf90d49ece1c2f172f582ac5e2e4be5144b11460b8226134a2068e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part108 {v : V} (h : Model v) (hb : inBox v box108) : False := by
  exact check_ok h [] (by simp) box108 cert108 hb (by decide +kernel) (by decide +kernel)

private def box109 : Box := packedBox 112444308207560974069000000000163660146374112444326500002500000 130717509717131265455026932302672110292748136586928000002600000
private def cert109 : Tree := (parseTree 62 0xfa1a04).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part109 {v : V} (h : Model v) (hb : inBox v box109) : False := by
  exact check_ok h [] (by simp) box109 cert109 hb (by decide +kernel) (by decide +kernel)

private def box110 : Box := packedBox 88301707208800974069000000002672110000000097406925036892500000 112086809717131166395026932305344220265447135872026500002600000
private def cert110 : Tree := (parseTree 62 0x228c0a8b808a694916478c8729462944d68452c3040280c0b01f36f14221e15c312b0d8414b7256362561a42cf13d460b89586612b0c99704912587187d095940589f69f045beac172db9131b0b7d52631af26bae16fa982df525ddca3c44984869434a8589d4f7c06c56c1060d61b15a4362b3c6c5660d8ac9a0c1912d3d187c49432085438ee3605cb2c0e02d5972ca42e593c5cb260b96499c059126b5186a4942ae854370ffdcc716c0972d710c1ac1b06b638b4be7abec716618e2c92556912e8318816945688583e3aa5af4f6c0b3f57185dac7a7b48508a79e9ecc3d3d925db7226ba63131928c810ac94aaa95e9ed8121cae20ad58f12e97c890e12cf402ae3d3d987a7b24a9da450cd462c725606251f42e2ab021eb5c497ab171552796af2e2a985c55268d4e45715461cd2550097dd3993db0266f5d7ded464f69278984c9ecc193d9374851327b18834945dc8560c47cd48636c0f7cd6218da4431b3c8b0b88636611a948bdfa67385483df8d5a93de446386dc0fb5b88edb34519441d91bb978b257386d6386d4a3c546411305b928431089e903937c6e0916d58cb1b71568ac45b54846ca7916d4b9ecb912d871855094550854522ef8a910ac303dbb6f9b0dd9ad22152f1c2fa442973a89225a1e30a8528a850ac8c9dd34a55d898ffab29574852ae78a55cc2e5a9f702918ff9129571863c944d085630d821c66fec0f91d619bfa5337f3c66fe61cdd4c944491f2391337f187c494600856375efe09846c3079b89a2562611a4fec5e4c232e98464cfb0c8a6118c2914a18f42b05fe7073e84210e06229299f60424abadc9aafbd96381925e984a67cb94cf9352051299f18714945fa85803685d4887d1b87d1748690961b58d8d21292d2978b47ce34849869092690ea46d2930fa1287c16d3cb3e81a42586d6363484a469093c5a3e71a424c348493487523694987d0943e0b6a167345be86c0e87d66fa1a44e9f3cbfce737d0cbefa1939a05225ffe32139290416c3fcbb2198b586a6363316a4662d3c57c67198b4c331693467d235f69879a943c0b6088db96058b878382bab02c5c3925eacf47b49c02c5c3600b170d3ffbd22b99a37b952880516c6aff5b80dd7ef051b559506d606ebf7251299ec3fb3806ebf6b81bafda604aad68aa688d21931563d7f58a04333f822fdac02199f9008667de73773804333eb810ccfa772e244e72c64ffa527028cb2260f14686f551b0660959d54693aa8cf29209ceaa331d5464ee1248aa298ca604aa1c1a6300250d3c0fa2d5812869c8ccf67a17c4e012869ae04a1a69e23d9133a11b5dc945b28b63d71fa2042f478429b6112b5810bd1c9da6e7a247ce010bd1b0042f469cf079189c4dc114ab069ea8674d5609946b1d35523a6a9eea15c74d52ee9aa4da79489fad8c24d4a5605b074d7a75a394dc43cb8427d7b0d666c526654563489f5e7bef9713ebcba7d7933a492362498568940a0a26887a9be78c0603ec2909b0c07d26b9af443ae180f97301f264b26461e9347d12a2c147d10313d4a508c76d81e24aca0365eea6431db3c63b65cc76c99e249131db1ade0a5168760ddf74eb6eec5f59c0b87563591a56b233c4b8e71ac8cbb5919353e3224c3a3103928b41477d0f42858fa1c105812e0ac7406561c148e08278b16ce382098704126a43647e6130f3d281c146c50f4184a1ade6c58a5f4ab79b148f362788104e3cd89779b126d85244fb0462ca250cfa2d8d8837712adb02bf7584ab694956cf230e12ad98255b26590644916c6148a516b22c00260f70b4228bdb14c5958a2f6914157145ecba8bd925663227e3e3042d2a48ce81958c9c4c8e5825dbac3e9d4a7d3a78fa74b9f4e934bb7227d3a30ddd2a878d9dc18e1d8f5335b1c3a426853c5272718e1cbb1c3934685238329866a9450a8b643665225fc2c19f5b37c1acbf85297f09e3dc5c2fe12e5fc248c24c890e38c9d0a1df44c20a760d5ada626860e84a5a49423cb03942314226b02224140205603b34279e2e29a599e2cb9e2bc256b99e2b19e2a7c7aa359e9a390949a0ab20444081a9b6b6c458fac4d7355963ea42c7d3c58fa60b1f499ae6912c7d1861e94e80a20a856327c75c42eec0a1dd610bba521773c42ee6085dc9943b9121771849a945468ae60963d16388691ec46ddc10ed561bffa537ff3c6ffe60dffc9a1da9137ff187b295800563a154a063b6c0f1256630b2e46326282f18ed9731db26789244c76c6c00292d21d83b3423961876c1255dc5af1b255d9655d7a55d60a794dae54ad314655d345a52be41445d089fd03534e4208a55d898ffab29574852ae78a55cc14ab9331ff2252ae30c79284d91480d0ac5f71638b6d581ba2ac2db54a5b6a78b6d4c16da933745225b6a30dc9285b90a86bf7bc105bd82790ac416f4882de7905bcba0b7934f2123d249a48963053d287dd16c1fa519c90e2b7111ae1063ae3cd4e10b6d4461e908c3cf6b02e118798230f26a0aa2dd69c54a94220a28685a9c4dcc03b6e3130e09f8d54e8c94e8bcff4b94e8b066f64cbf9450813865128281704089510393cfec09627589ac383e0b71a9362fa7a542f73c4352717d3cbafa79337cd22439a354b12a2813436599a1d9458430b63b28a476513c725e71d944c3b289349f122dd29aa0a94240ab60980573a165fa6c5d95b1d4acbf4d2d862f4c4ae17e9972fd326458e459f134825288e1105990b48326db4cfdd89836ab33f74867ee78d0d72d4963aa55ccfdc99b7991280b1a772945348a5c485a318509c6716c3129a8ce2d219c59e275738671660ce2c9bb0a8d16271f1a517828eda260ee43022a23b1dc36c5447484d927886b4e2a23975447267a6646d7934e51289d90ac8c5c39573dc4a7c581019a9358d486b1a78af8ce1ac698358d26bb0a3aa89c814941a0a3dc85a0c55f8c6716c0d03d619c5a5338b3c4a6b8671660ce2c99c5a912b0b1a7c6945c0826885836fa3e0863ac5c51ad0c7525cd2f7952e218e97431d2658fa45761349e928c1d146590b087664c56d09814171112c0122b8f988e508c5089ac08a48688050082606da2c61b1b19cda0db4529b689e4be5cf585836d1264e764495f469a4a57402cf816a66afb012a7b135c6e5146c254f4b8c0bc91ab84a9e60953c9e7ea8d2b268fa25228292020fa2072769b812eaab15566ccf5685d554abaaa7a8b170b37cbaeaa9338ef22704e3549528e01670134232bda0bd858c5436649597b0a5c985e8b15c2f612e5ec24c91148be7268ee2511e2209da16913e326997cb1337b5665f290cbe4f126ae197c9832f926702644aa4469c0a50b5228bfa160cc2ed777fb81222aceff65eff5feff58eff53244523afc9a302984a49453e8b520983d765c8678ac66d1a8b7ed2972b219e29f251f38678a60cf149c6da8c04a7a01250582899216821b6431696b035bb585a5a94b4b4f9a0e1696982d2d266c4644b1b469bfa50682798160eadcc8211876c12a21c6345b2a2196a217871970fd161a515ea214ea5d45d29345a92842d14455089f903936995088e458b59b60de3591c8a5d3a5e5eb5c239125cb4a2df09a2949445c882948584603c9a4b0ec4b585592c3a425873e4b0e60961c996b09125871a662943b48a4e2856301d41c522ac0c6bd6148aa529153e522a60a454998d79129151a6fc94160825a856363f8a0ce6e3208e1eeed5eeec9eeebfeeeb9eeeb1eeea799a9e67a94360a3a8858037ac4c5820e055957716bc6c957659575e9575829e536b952b4c519574d1694af9051174227f40d4d2d6c229576263feaca55d214ab9e29573052ae4cc7fc894ab8c31e4a1364520342b17c292e148e61d14e538a32b64e532ce52f4e52c4e529deb28ce5260bd254982fa01137206267e46114abb131ff5652ae90a55cf14ab9829572663fe44a55c618f2509b22901a158bbad870a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part110 {v : V} (h : Model v) (hb : inBox v box110) : False := by
  exact check_ok h [] (by simp) box110 cert110 hb (by decide +kernel) (by decide +kernel)

private def box111 : Box := packedBox 88301706481390974069000000002672110000000097406926500002500000 111782509717131166395026932305344220265447116639428000002600000
private def cert111 : Tree := (parseTree 62 0x8730132b8c24541c281bda18da1386110c0a92a8c07cb030aea8908c792c72a862a84ddc448c30342aca70150593dd8503b617235b27ba464f73c5baa7193dcc327b9347ab234c29876a9560f9f256d2eec37b9b1a5dd212689e2f7f38d2ee5da5dc9a5ad91b2c4c3e84a2005b518e522302160b7ed8350d6604290c084f5312e1810973021244726457913469d287d5105510b48504a37b89c610da700573b8948ef9458813860115c7f7b0c4ca05810a9a9328148650278ac24e1940983281269b6a38ce9e79e9432885603f634c58fa19c4a630062c3b27212584248f1e271b3218a61361115d0c100ac0f453b831a160810ab0c685215619e31a12e63424d0214898d08c6e0939052bb43b064f2a73217607d86b04b5acc85d2190b9e321730642e49047c8990b8c77092e052d443c06670ab2143624876b08e1ac850d290a19e8f1c214324539247e993084512882814b50d258abbcab4349488692790d24ba1a49257792286923092d287a916862f40b93a058af1dac4e81483bcc52e2c09d025d1d7c930d0914e8118202874462b44a7a22c13d8d66b732911ba43d113c7a225cf444927b1913d11186349543602aa06f92c4c27559be4a45335c37c92e6f9248ec0c892cc8c29f45bf03a22139b13d52601252ce4f52489a3eb83d5226b222d418221541be5b045e7586f9690df2cb9be59345e7226f963270148e90e41a02f9ce34d8239aac38d34871a678e34cc1c699247352271a6327c149110e81a6c0ac875d894e2ac512b21d74a43ae78875cb95339121d7182a0a412894414031a8a92c55b455a2a4a445493c8a925d152492b68914549184dc943ce8b4341b55c9fd6c57fb5627f5a4ef1c4feb2e9fd649872c8a64a8c1124392324ca53f55609eb2b37b5948ded21faa9e3f552e7eaa493d6489faa8c3374aa1cc61d0334ca440909db1202958944d642769484ecf310e151891ff04c21244921e672d0d64617a496c3dea377a262414c7a986f12020fec8f0912d8b05309dfec5cd9b2b5994e54d2277f9e2f6f369dfe5d3bfc99a67913684e3e84ab537d9024eff62e6cd95acca72a6913bfcf17b79b4eff2e9dfe4cd33c89b4271f4255a6b18802323b1535701996c50b14aa16278da94da8589750b1265ed6464593d1dd2ac0628e19b1158cf13676d32a748a46c453c82066db114bb62293485f229569cab695613165d0c2bec09aad613d35b0afa4615f3c592a6d857cc30af934fb1230ba98594943068780d86496ba32c52c255ae8ca45d193d8b8b6ba325d74649af849130631a960949409633261dcc786c4b01d61d935b1e1a563c33c541e6d8f0cbb1e1935573237ac9a6c29438889842b775a74f43e5827f76333ad858ad64fee949fdcf3d7ad93fb9727f724492e4598d304b1287dd139c0b48b53634361986212620f620e620989850082387d0b62260ab15766c26b74a4abe913054f12bb9c4c152e982a4cc18c89f8269f4255a97a5e1260ab15766c26b74a4abe913054f12bb9c4c152e982a4cc18c89f8269f4255a7921603bd7b1599758d9ca9559591debcf6b32e3bd79777af26e8c6451b9c6b442558e5c718025655e2fdcd604081f281544fc8095956f0145b9b8095956b825655a60556568957269e598ab1eb68919a9b63632d89d56952fc524d4d9e4c233935365e6a6c9b12a918014d7f04ab03a288666dd62ec4d868ae94ca1d2336e9e32a738cdba5d9b749a0b5915534d5484ab0bf4988aa4760ea2d9548e92a91cf2c1a9caa4731548e4d9b5c8a6d26be6a55025345582953fe30cd2c1a9e56031ba9ca0c6ea6f018b3fb80c6ea6b831ba9a607d6e68a6108d50391563fd821a086df78ad8dab02371f97ffbd2021b7dbc040e66e021b7dae086df69815eb3a285ca34de34558ded9a7021d29e31f82c2341b015674e50559d3780ba8bdc0559d36015674d3030d7344b71352f1c558ff8fb2011249e2df92b008924e5022493799bbce011249ae0449269eb5b9156e91b522954452be4ab4f75ae827f763008d849ed64fee949fdcf3442e13fb9727f724436e4614130575287dd104650b489e8f34cf4d88aa382221ac367b4a6cf678d9ecc1981934443226cf630efd2aec0ac6ee6dc055329102082067331f4441f44321e815040c30ed8202a130302d0429a1244c1e381ca118a1135911400d100a01040202d1f3dd810f4ae4cb697cf74880c2789f64e3e7b987cf726805644d70c6b3ca54b026a01694ca4408fa220fa21110c7486e50389773765034cd8ae6502922ba78b4a2b90d38f8a5b38ea03811f6a923ed4847da7c8fb4e11f69823ed27af29e6969433285604b630c3ab4c1809eb492b478cc70086ab44ce445503444280c12c9630642db5243f1bb518b5133f11420d0f0a90f92589f9b809fb6153da746314a8c627d5c16918c49148a914631187d0940c098a7644047c92c4fcdc04fdb0a9ed3a318a546313eae0b48c6248a4548a3188c3e84a0604c4d97a00453f628c8e02c4d85e729d381d2a7039f60c594e07245b5645381c622c25038260523d94169fb13ad1565a7e90d8d7c99dcf169f982d3f2675a244b4fc6195a52c02798160c9a71711edb11fb701326cbd06727d14a4fa27ca8d689f4495f6a893e88c22c4a1f8441e942d2280a0d2a7a1f2c13f6b17576d9826c2bd6b27ed4ad54bc4fda5c9fb4912359127ed1825e9447689d605a45da5da1ab4c004a4e09eb492b478c4700862b44d8045583444280c13021f6d1c95b20fc8d89a93808db61373a745c74a8b8e7fd070a1969171c99404914255187d0941809aa49a3c47e46c4d49c046db09b9d3a2e3a545c73fe83850cb48b8e4ca0248a12a8c3e84a0c04d4e7c8e030476078fab0c11d29c3af949c9e304730608e4cf1f4898238c3614a1204eb02c1c000f0a7e960b24d8bf969e9e1964be5253f49e8295aa7e926c72a469fa463ed2571026037fca3a3cfb13c4701416c2c234e9e4e953c9cf88aae16ead2793922d6b22967e311b928381342d00120c4dd8880b81446ad6576a33394b770c0667260cce49d5ba8999c8c3964a3904e002d00767ca333762805aacccdd29df2f95de9e333730666e4d00b48999b8c3964a3404d802c1aa6b0e23eb62384e1f2596d2ce4ede949dbcf91d2d13b792b8251276f1845a943fa883d485a440b31a84f8305827ed6231eda4482b13bdac9fb5295c2f13f6922ebd224fda3110288ed12c8c3a0b4c11d81e3eac30474a668be53be78c11cc1823933c7d22608e30d85282013d80b06fbc4c05532910208fa1b4420571328b61c44d26d2a920197c9a24f15929c3695306d2a4ddbd469d538fa12865d0b552e96885bdc48fc58506b49367a45b45fdb35ef565c26cf304d9e4d52545dbd38b1d284850b53b5730082dc4ccbd8728349ba2a48205f27053c575e70dd14c1ba29378751a974e3f54a19c42d0351866564f627fad2a68a9461191593cf1a209c564f2eac9e4cb1148948a72ada5278270816857d6744316b07336c595657b03488f4e7cfa1cf22c99c862d310c5a4d4fec8b1aa6b01256015fca5a0fb89908b0272b52749e90e93cf98fd9c3a4f3004b2ce9ab4a8f4aa7249250e8a26105c9d219638c1f8b03ec7531492922924f34ba9c8a493114924caabc8cc12550ef2a761593b11ff6929a34b8448564e7b44170ac9cb959393b11511494e2ae4a21c4426442d222fcad498d62931aa52635222839e498d38931a4cdcac71aea5310249046668a52731623089298924891f891c891889131a0a0d02a2994881041033998fa220fa2190f40a82061876c101041c0aa0aa0c0b8b08096209094792c72a062a04de44494303428041302b7161accd856e290adc4f339ae15b8972b71264f66469b934985285651461d0b132582019c0d871fb62e3b2adbaa467033c5baa719c0cc3381934a55236cc987ba9560ea30d6bb8ac3c75b11b8d2db83215da9e27db38bb8a5d77149a30b91c024d3e84a9005c52737e233016263a6accc05219809e3955c77958240f2e66024ce3f48933b8d39b4a23f4528242d13e126e232f6274ee1204d854fa94a9f4f40bae153e972a7d24446645c59346b9288c1105910b484b7634c4e581ffeacffd6589f6431393c627260c4e499ffe9131391876c9430e85636352a04dae25ecac3ee5a4d0f521a1e9e2b3338687a60d0f49af0a8dd6a79f8a52a828f2a1680ea4b322f2b05add588bca911794f22f29745e526b5ba45179460aea50d222d03e6b93a1a4300b2b402752255224901e291b2b18a41362115b0c100a0104d284c050acb49e84960078a4713062844d944564303c28041404134a702fc4e3d582505ac38f54a71ea78e3d4c1c7a934a0b2271ea36382ac4148890ec1ccc79cf0e58a724ab3c3948787278f0e4c1e1c934e49227872309dd28511168586f038f06d82711ac3c1b4a783678f06cc1e0d934e2322783630e8297814a750ec1ef482d4add89a53ac52b74aa56e794adcc295b936b8722a56e30fa1284dd169463ff0890ad81781ac242b4a48567890acc1215932f03224856309f128a49171c12c7b3929128e58303eac4a394a94727928e4c251c93607d22947230eed28e812876b6cc09fcd899f6ac27f34a4fe6789fcc919f69127f318741447e89242e2c5a78fa16c43c0f62781e94f03cf10f99c3c0f30781e4c87cc8aa069c0a5218233815a70824020d4b18736a269b4bb10c8835278b1dce20d49841a927b90a2c269e90894be0826e85a0350dccb40ec500855ad03a45a073d700b8b40e61681c9ab909131c51a96a9434c8a20c8582a33b9cb11ac591dc1d99b1946d2b28d9e32b738ca365d946c9a0c19162e4d5324a6c04c0a811e8a4e3604566b1b05d29c66a4a4e33c9c3a72938cc52719370cf23c309aedc95160b80df13168526c52e1c1641b130052a6009e2621389802613004998a0914a54d3e84a5104c5426aa2477f60d56d48efe951dfcf171a9c477f308efe4c837c8a57a72752563828c52260f8a0921f57b043e7587d5e94fabcf17a2e1f57983eaf26939e44d1646a27a514820982160e95e6810a0b18e370a7a6c33074a660e7a77570cc1cb99839328af2307e9a3f89444c882aa85a441625a941d6ac32a25626d92aca895215129e2a2530544a4cdb24895128c2e64ab50513f42b14dc7ee20f56055aeb083d52907a9e20f53041ea4cab5c8907a8c2444a26545b504b1eb25446d97129dd609072b0de3d29bc79e378f306f1e4d20e489bc78c3d24a13242b1cdf5d03601608c6ab0d80529b009e3601306c024d18d489b008d530a8a0523a43b075ab272430ed82189cb03ffd59f1acb21ec8627278c4e4c189c933ffd22627230ed9286250ac6c62f4119f582dd1ac467d4899ebc8cfa5d19f49add191467d182d2943608b40f9fd8e28fa1b445e1f61c90d8bc3e9792578a31ce2f0f985e1f268ab246d8534fa129ec1460131543b289787d8724362f0fa5e495e28c738bc3e6182149a2ac91b614d3e84a7b051804c4ef44a03fbf608859116d67f7e94cf74f717ae1fdf932dfd22e1a9a50e944588835c8583f7ec9b14bac0a7fd6452ea53cfb3c77e6722974bc52e9365f12242ea356f92ad014901303ef1e21ccad8117aac732b4ae65678c794e399598732b26a9b2477b1353212a58147813001eedad039589a63ab40e54861de79b75710394c20729342832251ba3507928839148010b058649b96cc4ea558716351da4a43b493c5baa70ed24c1da4938be51a764e4794a6e0528a42d06b76c62ffb6118ed45ff694bfecf11609c2ffb305ff64e265459ad38e792a48146b513079ee2100937df04a33585c3a97e37d274a49e867738049bee9e855913bab1b6ba942c28564148e0a6eaec0efcd61baba537573c536b86eae60dd5c9a094912e371a85894d40830a85839f0960c292c696dad852525092f16fd9c614930c2924d0ac48c34a69caa513ea2b48160ffad28adb73099251e24b71e661c2418b7136611010d140a02050502c2994881f8a71f036cf8a64f8a5e2425c37158c1957f8a53228b237309a45e9432c8a37285a989b4403e8883e8844431d21aff2e302ce0403ea8807d2100f9f201f386f4260807c9e06279ae252b8290ca16012e3e30e3e86711795d8160aac5e574aa06a7888a4e2f2b934e3d22452234fa12bc4145812d5535489795d8160aac5e574a52c67888a4e2f2b985e57269c7a448a4469f42578828b0262799650010ddfe33266b0086efe5fe253cabda70086efd3ef2122ef023718528b61145cd12c5fe09ba2b658206fac8ad94aec1678c91ce456c9373252265be357012858d148012c300c8223b9582162ac8ee54b1dca78cef4e4772988ee526ed0244d16c6af5a50b6a290826001d2a59363b02a03584d8e949b1cf0ea2e13639826c7265b5244818c6955251352288c2261002c726169b155c158b24f85a69687fcf24249cc2d3273d2e45115c6bf22551051542de1db06fd759787695a164f1ce29cbc3b3178764ea6648ab918d8db4a13b44b1fc9d90ac6762818eb0d3d9eb19d2c7ad9e3ff73958ce4e183c89e3c8d6fb4a37545b20a01f1ed4d6265eeb1356d3f6a6a5ed4d3c638a7186f4c76a693a2ef232c6e37611286f91707afc5b1f8858a301b0506d59884696721cf25f29cc4232738a244fd4c6bd0251cb22590464d6d591b125656055eab3421d2bd079e633139a10e63421c9c7129122f51b4409435c8980d44bccce56c5d9c5621eb3b395a555c93cce564df5048b3958d42e4a2f545a0788ec76b7c637c4b7c3ed4397c26d422021a2c14040806054532a38271a6c6d0db0e34d29c699e2ad5c38d33071a64d0ba4897ba8d3e84a1814519b42c50e1722262f626346ac98bd213179f262f304c5e4cc68c893178d2fe4a1244517d42b14dcf2ee907025dd59d20cbd20bfd20b1d20a64bba47a41349212899917a012c7aea710bddd81edaac2f774a5eee7cbddcc17bb933db5225eee34ee128fc104ed0ac73d0543a41c7a41aa35d956e593a417fa4173a4163a414ebb13ccdd295c147b90b004bed18b0c3b60847aec4ba65591eba423d73e47ae608f5c9974c9123d71a618943868a4aa85627ccf5c57cec0e44d615f3a52be73e57ce60af9c99c89912be71a7789474082de8563631e61878e3878d4f2aca94ec9878bffceb7878b1878a7fce9e56894940a340858003cacc3820e0553139607ffab0c4e52989c9e31393062724cfff48989c8c3b64a17041a142b1b025900c62de3382).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part111 {v : V} (h : Model v) (hb : inBox v box111) : False := by
  exact check_ok h [] (by simp) box111 cert111 hb (by decide +kernel) (by decide +kernel)

private def box112 : Box := packedBox 88301706481390974069000000002672110000000116639426500002500000 111782509717131166395026932305344220265447135872028000002600000
private def cert112 : Tree := (parseTree 62 0x28cc148b8ecb2f890bc7af8623445c830342a4a430502e3b2cbf24301ebf188b11730c0d0a92994881f0970a4c6e4236af09642fc61f0958f095262951f094c2284a1c042b4c8fa0048bb619beddb38d881ed691769775d7d22ecba45d923d1523bae9852c9452c8584639bda5afac0b5f5716bea9d1164221f425afa6150132742a084569c521dd81228aed176c5463494d6bca8c661518c99f3f915463185e895408effce5bc2c0a2a5710efa92de149946c25bc260b78499b2a896f08c3bb4a23042b0365dca2c7d0b822ee6b0262158bb9a90d9ecf12389c5dcd2ebb9a4d2a448f81a61f42530815a9ad8711c1cb0b6d6c383948414e7abb170e0e4b9c1c932cb123200984ae943228569c2b4808636c1257d6218da4431b3c7d6b68636613d9c8bdfa673854831af859ef9b04de5587be6924c70f7ccb9ef9924f0b2277e231ac2a408a3f9cb4d5819a7ab2d35485a6a7886d6cb4d4c169a93368d224b8230cf5285a50ac58298b993d581fbcac64f5484f7a78993cdb27a9764f524b9de4484bc61a4a514da1592e6792c079b042ef5901e69203ccf15e49c80f32f01e649badc89a2a8c4c64aa0aee2885f396077bab17ce52af9c9e242336be725d7ce492bd491fa64c3194a27542b1fcdaed3a9360984ab0ea4d21d499e3a933075264d3094898758c4334a1d442a1dcdab04a7d0b822ea3b0256358ba8e90da7cf11a49c5d472eba8e4d22ac8f8f261f42514f215a8d400111b4b12896c23694846d278d11708da4b91b493242f237bc984669436a8569cf6d408636c1257d6218da4431b3c4c2b8863661387c8bdfa6738548310a359cf1b048875873c6911078e78cb9cf19348872273c633342a407b039cbffd89914ab2fff485ffe788dd70bffcc17ff93369722502a30dc5286010ac5ebb3b93ddd898aeac4f77485ef27ac95713ddcba7bb9247a5224f4a30d8128b5d0ac94e2b9733dc565d5811d1ac73114ae622789424e398897731126c38e44c39462bfa5585f20842f9cb030a958be72957ce4f7d72e2f9c975f3924a00a449cbc61c7a5175a158fbcc069e28b04b955878a290f144f1e28983c5126972a44c97c6229a518b21510154c825a652204ea4d82612ac3a934875265cea4c92612913a93189615008a2f8e18fa1b442d5160bb2dc98ad85aa2931b17938970b544c16a892f8051e1c4c2404a1a842c4d9e2c039116062cda7e86b0e44523c32f1c8893440322722232f02a4164b31ca36589a8dab28d94851b278a364c146c92351b2251b230bb9286190a859d59b918d582c68ac4635488c6a7a207118d4ba31a9259e122e615204065168bcac56b75622f2a494f5e45e524b5ba451794674053a81492ed8e29d49b04c2558752690ea4cf1d49983a9324984a44ea4c6219a51182150f368e83871b0dc86d2f9958e1c695007cf57a2e38719770e324b56a44d63462512558502ab43871b011d6d8ed158e1c695dc579c38c9484391ba0a820ed56d423e8dc3e8ba41b3fb1367f486cfe78d9fcc1b3f934449225b0630fa1288250a547e858bc01c3c0193c017bc0163c014896648f8026113a50e0a14a7585801c88b0478158722295e1978e4449a3c091391119781500ac18ce5402c4d28559500a42a013c540260a80491a50912a011860694322854303db5c683ec5d41c14e856215fa442bf3c857e610afc929d09142bf19c215403688568bcac55e4d622f2a545e53c8bca5d179492bc99145e5188ac947c88544a5308a78a2c12e5561e28a53c513c78a260f1449a5ca91325f188a6943b285441987e0e14e2c59ec0f21a9c38d2b8719e70e32ee1c64a35cc8af238c7024a26042b0b7f22870e3631ae6b1c38d2b8719e70e32ee1c64a35cc8b8718c7024a64842a20407ed4b4ca440f8038f80327802f7802c78029138091f004c2274a1c14294c5b6c028d9626a36aca3652146c9e28d93051b24cd46c8910e8c2ee4a18942a14f714e3a9360984ab0ea4d21d499e3a9330752649309489d498c4334a23442a1c4883045e562b5bab117952d3daf22f2925add228bca304152a480a4a1e161490d9b691aad91e00e09c6d5e00c9e00bd534b9e00b1e00a6b70a271c9c44e943828569badd4042bac2b29a88575210ae9f24b7364d0e60857499aa28fe5a716aa512da15809fac3169ab1334f565a6a90b4d4f10dad969a982d35266d1a449704619ea5152a158b198071998b0428d58666290ccc4f999898333126851a44ccc46214a5109a150f0e1883871b02de358e1c6958224f15ee9c70e326b37a44908c625a250901504bc6d425a7b123ed58969e90d88cf6bcae25a7974b4f267dbe4784d34e9128ca50ac9bc4095c38d816f1ac70e34ac11278af74e38719359bd224846312d128fe90a8891ccb4ec91817952412a492490f330e490c49099b8892870a850501614ca440e89383a935689326892fe892c6892990fe91d124c2204a1c842a4c598c00c0fac69928fb03041564a3e90947cf1a5398251f26608244947c6182250e22150a643071998b0428d58666290ccc4f244f98333126851a44ccc46214a51382150e1f5081bbcb0481d586ef290b5d7ab0d4c87d49240e913779188e1520fac68e3820e05528d9606a36aca3652146c9e28d9317c0a66a3644a3646177250c82150a496971998b0428d58666290ccc4f999898333126851a44ccc46214a50f3a150ddd0081bc8b0483b586f2290b657a9c54c8ab49241d913791188e1520fb2b0e38c84f773e84210e06229274f606636ac9d3d213a79e274f30b04a7c4aa46636449d3c617ba51252158a362e70a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part112 {v : V} (h : Model v) (hb : inBox v box112) : False := by
  exact check_ok h [] (by simp) box112 cert112 hb (by decide +kernel) (by decide +kernel)

private def box113 : Box := packedBox 89570408376100974069000000003281720265447097406925571592500000 103406009717131076363013098105344220396431114592026500002600000
private def cert113 : Tree := (parseTree 62 0x2a0c008b004ad6ca2a092a078106aa04d7445e430402808130).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part113 {v : V} (h : Model v) (hb : inBox v box113) : False := by
  exact check_ok h [] (by simp) box113 cert113 hb (by decide +kernel) (by decide +kernel)

private def box114 : Box := packedBox 88419106747960974069000000002672110265447097406926500002500000 101965508203931097054013410705344220399465116058928000002600000
private def cert114 : Tree := (parseTree 62 0x150602058d04e144b3c49503c32355026d0227c181e1404080205a2d18a71809960315af93d412d40f048d5409b608a38608050102694d5990fddb8bdeb67ddb27ddaf7ddac7dda9947391fbb4c25f4a12f4518942b4c70d00319f626c46b0ae19cc67d2b61af18cf923aa522633e32a428a211288402bb519cd82dcaac467349ce4bc8ce64d6e548a3398c1684a1bc4590c1f587467560b72eb119d52233a9e4675308cea496e5c8a64a60b4250de22d02030259500b1369b56540290a804f1500982a01266d3644a8046195a5520208e2158abc34719e5b1a736a33cb4a679678cf2cc19e593435522679630fa12a68104b90ad44e7289327d8a9cdac433674c9f494e2bc993e496a448a64f8c1044a922c7685633d62d0cd84c9a9d8cf52b19e9ee9c57633d24af8a458cf4629ca5093a258521b9422).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part114 {v : V} (h : Model v) (hb : inBox v box114) : False := by
  refine check_ok h [] ?_ box114 cert114 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box115 : Box := packedBox 101965506747960974069000000002672110265447097406926500002500000 115511908203931097054013410705344220399465116058928000002600000
private def cert115 : Tree := (parseTree 62 0x254c1b49e54925478b46a544d50465430302814140812c).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part115 {v : V} (h : Model v) (hb : inBox v box115) : False := by
  refine check_ok h [] ?_ box115 cert115 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box116 : Box := packedBox 88301708203930974069000000002672110265447097406926500002500000 101987009717131113334016240905344220427856120670428000002600000
private def cert116 : Tree := (parseTree 62 0x16060165c1c580c56c04f60493a3d6026de227a181e14020985898049706160295af93d892508f5889b608a00608050082614ca440926db01636e60d6ceb66b24db4a589a44936c610f22410828b6a413b0b176eece6c6956b482749f86bc904e4d03d48a4138c1894aa0c53ce733cb604b7eb2191accf2d219e59e2c85c33cb30679648f064888da1d02551a5e97b89d02b09206e43b958a8ca92e0179519492afd9154651823e9544687e8a4a7cc1c09e8891fc7c8c78a46a884d7045743040280412ca4306b27202584247a1f2a1e1d1aa4135b11620c100a0104c2994881229f625312b30cae1c9c8a7d295f391229f184728904358dda71a6c0a5ad649ab59e6339c69a438d32683de44e34c63b8216621d06204039775b0a846c27f5565dd694bbacf9775982eeb2479fa44bbac63004820218721e02331458fa220fa2190f40a82264db149d358deece9936969c179326c92a83914c9b18208952493668a5861db04229f625266b043dadd89c8a7d2960691229f18472890436511a5ce2c0f17d61738a42e713c5ce260b9c491e2f916709450516643a04f2d8b33cb607246b0b259ccf2d219e5933d912267963104144710e433f521cf3258a5beacf72735774a752c89a0a44f324639256b7292).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part116 {v : V} (h : Model v) (hb : inBox v box116) : False := by
  refine check_ok h [] ?_ box116 cert116 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box117 : Box := packedBox 101987008203930974069000000002672110265447097406926500002500000 115672409717131113334016240905344220427856120670428000002600000
private def cert117 : Tree := (parseTree 62 0xfa1a04).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part117 {v : V} (h : Model v) (hb : inBox v box117) : False := by
  exact check_ok h [] (by simp) box117 cert117 hb (by decide +kernel) (by decide +kernel)

private def box118 : Box := packedBox 88301708103660974069026932302672110000000097406926500002500000 103097909717131102033042760304008160158281111779528000002600000
private def cert118 : Tree := (parseTree 62 0x2b0c050b2b09174895078306eb061b4465c303c2a8ad300f2c1a2593245c225c1e0a1bad1868112a0d700c100ac29948812d1363f7cd8970d65a2694b44cf25b2d968997309b22c7699361436e89642d6b9a3e8883e88643d02a0871a6c0aaa56449b59c69a438d33c780b671a66107b4894121c8619e05aee3890b9b02f5358b64d65a5690b4acf1695972d2b26756e44b4ac6bd0497521e0226e6392).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part118 {v : V} (h : Model v) (hb : inBox v box118) : False := by
  exact check_ok h [] (by simp) box118 cert118 hb (by decide +kernel) (by decide +kernel)

private def box119 : Box := packedBox 88301706481390974069000000000000000000000097406925000002500000 136586909717131300000057427605344220550975136586928000002600000
private def cert119 : Tree := (parseTree 62 0x410b83c0a240f6b10fdae1048f2c0999a4a5fd2662b1913a9e297f2e33ea94bea252fe308f1286b10ad36c1b015e3582639ac2c834a5612920818d5e34f2bc6975cb1235189825c954400351afe9ec1966d63fa7a4de463231e7f4f2f02c647d59306dd2a494b6f14bc658178ca97cf642f19461a3c5e325c8d9ca711a6510548f4f8189fe8b043269489b48595e8cf12cf244d972d554244d22913630fa128bb90ad4a426092c8d82013ac50634918ac6a0c679418cba8d8919af4c1154a90a27e0b480f607b0ab134552434b18a8f268a972f9f249cae453454608525500ee183bc0b8189aa9313548626a8c3878c4d4b927e94ec54caa0a91c9286f7f4f60d20d8fe9e9109051a83e9e7f4f2e9ec245924462cfa548576cb41f421087c0e84a9a9301f2c0c2ba924231e4d1ca918a9137811230c0c0ab04b1876c10898d8fbb36296b59131a522633d7e38558a4471912086868b43221cc6443eec4e8c0b2fd61135a5226b3c597e4471511c86d1734b9c581e2fac2e71485ce278b9c4c1e2f91670945051664390d0ca6b2e716078beb0b9c521738972e712678be44b9c463384a2828b321d026a493a576b1803062b35897da918acc8a933fd12923eed0e093258538b64cb359264a524c93c360b856de446811208816d34b9c581e2fac2e71485ce278b9c4c1e2f91670945051694390d0ea2b2e716078beb0b9c521738972e712678be44b9c463384a2828b4a1d026b4739ec9b127a70567958850a9159e48a93558f2f3038a10b4cf62e730292e5a897e278dca2b91fd3d896c630a2246c1c051bc618c61370110b0a0a05929cc110b29c904879506e9c629c4e144448302c2a899314a2c98253c1e341c991899137e113c0c0e0a0205b29a0451fa4714276cfa464fa45efa458fa45328ab23f48984b8959e0a31885698ab940631ec798db08e9d598c7a5318f3c631e5d01b48b6d2655850f32251074ce6a30eb05b27588c3a91249791874ba30e935b27228c3a30589286a51680ed001d188582d94ac4621488c42791884c2d9491e324c1624a1a94590bebceb3135607feeb0c4d52189a9e313530626a4cffdc8989a8c3b64a18742a1b1715033cb624afe95c9990cf2cf19e59833cb2686aa44cf2c61f42509d21528870a114c6b1360356531a90a634f14c698298d266c0644a6346191251f0289ca158a8c8c732fdb13b395892baad97ed20e0f32fd97849323c32982c09524891ecacbf6c75fdad274d2f0a3232fd9e65fb2f76aa509264597ec62a425504e94d4263f325a1371c790dc0c6e56131fa5263f3c63724475d11c85da634dea58a42eab37a9486f5278dea4b9bd493485d23056984909421a8b427ac79c8952c1650d62254a544a93c895261650c8e88260a3250c6229b81d06046c5a254b0594358895294e957912a4ba254935943228952305192862d14dc0ec0f3ec1d43dd8b4a0ac50f748263c8c1a5da5048cd7a678854126c9e2989ab03ff758626a90c4d4f189a983135267fee44c4d461db250c52150d8a3c813f7b12079564fde910e9709fbcb947591264457241de313c62ebf39264b0d9a6c73f6b24c94a499278551709324b962e911a0449225ac0d2e716078beb0b9c5217389e2e713078be459c2514146990e434da72cb9c581e2fac2e71485ce25cb9c499e2f912e7118ce128a0a34e87409fdcce7f66c14b3d59fd9a47d95e3fb32e71064ce61494b3c88c860cf2509922d89e73b71881b18187054c15882629153048a93a14d291f2b1d6c6b23e54889eb846ee44959158923bd44d64984612078f370e490c1b8be489b70885850502d15e60165808575e48803cb2395e315e26d0221a1a201561f42e08953ac48cc56254ea43fad3d8eab8953a5d2a7499e0d91e034c2dc4a10c43b4e8aa005b636269c6b16d8d21b919ed0b5c5b632eb6c64d3be48954d8c3e84ae105b4fe47023b51625146c0a5dd631f8a563f13c47e2718fc4bb1f8934d6722417a30e65285351307d7ba35e9b589cdfac7a6d4a7d8e78a384e3d36977a6d26c53e44b7f46258a50dba1d8574504366b8b048b0267958dc5691b8acf15729c6e2b30dc564d45748f7da61d5a50a7a1e04c2f95cb5cb1dcc6c96b949014279180ce4b5c9796b926c3364679931f912a803a6d18b61d8ad338225cac38d348533a78e34cb9c699344b92271a630b890e80ca461d52958a25bab54a548907a79e79715294baa529353f1227052311b92a87140439ff958b3e8ac7fe548da4a7ae0971ff94bbff2937ed522a9b631ac92a877bc3408df581575ac237d4a46fa788df4c11be932aeb2246fa309c128b3114f412c7b1d41008b4ef1836958045a772476e9e5d0738045a76b81169da7c0de45a29c65572551123ca2ad1876c12791c494db2791927917a791627914efd946791305f929dc17b0089a9031368b508b2a5896e6ac2ca94a595278b2a4b9b009162c4c9a0a1bd4492125ccd33cb607d46b08acd2c463219e59e33cb307d464614144610e431eaf2ccf2d81f51ac33cb4867965ccf2c99f519133cb190a0a230872088588e56c6c4d1e5595b1a42b633c56c660ad8c99a3c912b631868c942e0a22e85631e191ca362c58b2d628d8a4081edc25762cb2279c98be1504ac46ca68ffa338b6b71da66cb6b65b4a5e121cb6b57b6b52db951b4a4c1684a12e451194228040d4ca4922300360741eb0c00d298019e30032e741e449b930f42ae0144a912887fdeb4cf2d81f51ac33cb48679678cf2cc1f519185051644380ce5aab33cb607d46b32819751590cf2cb99e5933ea32267963214145910e812b8f9ee1dc66b1c0cd2559534a42a693c54d25ca9a4919a4912a6918544943928a4208582cf081c8ba6c551bd622e9a50d1e2f9b2ea8de45a5532902a09a847148f958eb63591f2a43c05c23e52e44ae4495915c93d8f44f50df2023e8883e88444730eda5ce2c0f17d61738a42e712e5ce24cf17c897388c670945051af436700b082f4473e842129770057cc71a226b7cc64a22519c092e345139429c00827c0611247d0b82240eb0454d5946eca675a912074f26aae240e97481d269df244dccc61eaa1d803f8f39f78b03c7f591d6ca5a3a90fbc4f21c2e1f789844ed226b0872114e9d692fac11a856534b29a55a4497d3c9dab892fa5d41ec89f421ca76bb004000b0318958488a956eed240009e319d3900025e00049b192912931187d0945cc878a68a6045882c0be3561620a52c413c3b6b858825ccd1488e1224c81c9059746b135b05e9759be2ca8d129189acf34cae3135976bc922a768720ef40d1122ec1ada55c48ba489173dd20b9122e5e22248bd82b6721c917ff78b135b05a2d58c4d691e497189acbb4a89115343723ecea5b2ad613f4eb109455d956a4b2ad3d655a5f87d48d082c6fa1c8cb43771d38b08aa698476529e14874e278a124e1d38973a71276f4a2c0e9e636876385a61ea6a8c2a891f089ec7aa86180460834442a02f318030af2461237f1eaf186111890d110a929948812b17626eee0820ab36a196d6990c814f190297320526820a44c814696921d8134bb395f2b138770423b58f1aca47b290cbccf997998423b22a20c54a8741581e164d5ac4c71c0e96d61671a52ce33c59c65ce96c88dd224d81c9115726a833b14e1d59a6ad6a0ce95419cf28339768852288898e8156e0c7a487608b8d50993ec57fd560e9b5a64fa44c9f2ec7364464130ac2b781a49b08a14db8d8a3adab7c7652757486dc678db8cb9b7193475b2251ee30bad2a863c8038d2071c9066bac1052565f9599aea4335d3c66ba60cd749a16391335d18f6125808760580a8e6d5ec11605665959b57a436af3c6d5e611c5c8c184976a1c85923e59afbb03c49589ded66bee94d7dcf1afb97462922be0a292897407445b9c5a6916c48b0583681ac23d6b42974b4b4c8ae9a795d34bb8be9151543a02d5008346f62bc6e0a6eeb100cd22019975377222e0984e156c0d24f0848a5756c44a5c0ef25596fea42dfd3c5bfa60ef24893c88c21c4af105a161434e20c1625526ac830521060972a93222909238a8a3708704be1fe27aacc130958091788e1c7aac6004517846243420304828041b032b3627a9eb0cacd2e8caf1959983d4f224946307d1285e1147d102933c3888daf582118ac36bd48596678daf4c1b5e934231226d7a3108242814a890d08030093449cea1582362ac3a8548750a78ea14c236291460651052444390aad98b3b9760901eb0ee5d29dcb9e3b972e901e4528131f82b441440d113c0ec8788d35092d8b8738309dac50674aa0ce79419cbb09d9163e4caa0a1c0545343b0426ae82e8563862e0ab7eb11ba5223749755bf225d698a0154a0d24d71d0a5686c4c9dc0efbd598c8a431913c632260efbc895528c2464aed05a18ff26e4ec960be8ab1f7994fc35218e79e4ec930be8a4504f461bd2548f59eb8177eb1272d591a6d65dfa90bbf4b9c6991a20928a4514443a200a2605bd14b437c80fe8b8bd18152fac20994a4132796115ca97c88c326130510422512d1df69445b0fae6caac6b288b4851167ca22cc1a5a91da063e0518d43a0f3164b2b3d60706eb0acf52159e9e2b3d30567a4ce0dc8959e8d600940052504281436000d06e11671f4441f4432208b34420b16254feac82c521058972a7f222909238a8a37286290812526b1a258413cb42e716078beb0b9c5217389e2e713078be459c1ab017640e4418a6ac84558947cac1046b21154a422a79e155cac04890a261a0510722512e81d69022b129f356408a908114b94f99114b491c5451ba4314b40929442b12de5607386b3ccacb7952684af16f2972de526775644b79463904980292421b900684505639211c433e3f7a081a589400ac862b3c2820694a530a4481a4612aa2410fcf669738b03c5f585ce290b9c499e2f912e7118ce128a0a2d28721a1d40e5ce2c0f17d61738a42e713c5ce260b9c491e2f916709450516943a04f4d2b36496288feb1d0a0d92521b24924567226c9231c934d814b5d5892dcab4a5682d75485aea48bc0c896ba8c2ab459a039234ce912c1f8767c783c284b89af6b05331567ffe911b178fffcc1fff925331227ffe30891286b916c525f638a10d89a2bac28434a698bd832a468ae44a10c62905149a2490bd5e6a44fb05e6958913e94810cf244f935e6922913e30649287a116430c349d228d82f36ac48a348914679228cc2451925e6d2348e98324943d08b4082f6d67a1ec53d7d61e87a55005e24b1249ebe44f43c63e85411b58d29866b03f7158619a94c334f18669830cd267ee244c33461d72533020a3a158d7ddf81d4cb14c2f58753290ea6492617913a99186e08b8e0704680be278c84a9724db61b02d8ee4d629cd049b694b20c8926d8c21e448226c54d2e716078beb0b9c521738933c5f225ce2319c25141468d0e434d181cb9c581e2fac2e71485ce278b9c4c1738923c5f22ce128a0a34a8740a37bd674eec12ffd59d3ba432b5e3a773074ee492ffc89d3b8c1df4a17c45a146b24e82d712df5608976b0aada0f93d22508913e4f18e4ad4bca40f2c7139acf4da081e521022912079185088ae47a3a226ac8c2c8a1f492c87a486ac84c2428241600debf9c54cb2bf996bf97abf962bf94f52d46bf9306a12970165c089010313827388b395895ceac26b682ce54ac3cbc59ca48c1c4896728c990a25244a20d916d2db5606e8ab0b6d5296da9e2db5305b6a4cdd14896da8c3724a340410642b1b55b1047ed60adf6b11fb52fcbaf23f69356fb228fda30615288f9164306479d1fc582b80ac47f1488fe2791fc4c23f892570122586630615288f91680ffd2acaf1d89a77ab2bc748578e78af1cc15e39334ef22578e30d35284b91468d0ac663f5392e3d8a4b2ac412684b8f49496bc971e49461c8a5c78c1014a922f880559c9626d0d9340d0b392956724f1b239759c924aa9a456724628ca55e0258501ec4213f1d3231a5c24c1b0a89a31a5971a579e655f1a54af4d471a5305a52846514455089fd035347f508c08581d19ac30214a4debc604248e8cc898108c3d0ab9051ce44a22170ed33cb607d46b0cf2d219e5933ea3226796321414451105810e4338c29ccf2d81f51acca065d456433cb3c679660cf2c91f5191850516343a04cb2cb4a77121996067c2acab9d215739e2ae72e55ce48cf84895738c2aa4a2154521842c1733aae38ab62890eb0e2ad2a7faf125692448722715631f42a0939fb9481e58e27359a8b4103ca4207925f3ea240f230a1116090aa844f50df2024dfec59c1c10dc561772a527e6443712267c231ca469897e0dc6c7dacfbda3e0d93c3947e0d30a1515c9cdd1c456e982d921e0f6e8e6e89d30703050702c01985e8e61d102443a0608abd8e37359157a44655c21a9224b68ac528eea21b6cc14490f07b6c736c4ed8381828381600ad11a64892e71acb6c92e6592e5e241c92e5892e52aee517054d1e84c1624a130451234228640e4c6812223e16256caac8f85211f09e23e131b22a68bea456ca44c2537b9d30ad5286b5147750b457ff838550df2020840ce731f4441f4422239876d3e842129770053e8453e842229770111c1384611de31d7fb8d7fb4a5934326ae57fa904078c022b93f2278a36eb0f32b2695505d1a9739d9096dcf91529e26b57bf16485b2453f245216c61f4250a027003fee45ff38172b65a941710a5bc45fb4d5e2ba92f626ac5c424bab144b88460aca26134f2f6917db0f266c34c6822fb4845f64c93948917d8d10d4716f43908ef187240f8368814c3139ab132f9564e6a9094c4f139a9827352665f24480e4612b250aea28832158a3d0271154b1c5c6b22a9488d8b8432244979158a6990c515ed81f43610c0a84af34a63927f2517a0a55caed592bcc91763914af31877e94520fa0135491e3ae1774d85c2696ef17ed3578b84cbbf62b170992274d225c2632f4286cd12f40b49941e34b85d81df4ac2e174a5c2e60b85c99df4912e1719660e3c887210d4e8e58c861476e97134b160704d6443ea10e052930e9feb15e7e162a1f22870230f2d28741f000755209905898ddab2641484c827898dcc3f8a139f9331bb224242309812857d144890b051c343b071c0e81b1c0a0b9c52d5b2fe412f58e2b7962897388c15d44a26bc36d29d360487ab0fc9a0a74d214e9932c1f2253a633fc1c56d0e42442a1c91f434080ba6afb08b76c4d5f4a75fa7889dce26af98dad32667ca45cc934fa1299c149813139d9981357d845bb626afa53afd3c44ee71357cc26af9333e522e649a7d094ce0a4c0989ffa144a362c32cb146c52a8d89e2bff38a3626146c4996cb91a40c5124a8e05090411142d0321a265acf61474d8b59e956b3cf14399c2def2eb59e4cf39c8c3926a4b253c8296026038e994277eb035b1569dfa90f8f4f4bbae277e984efd26914244b18c6a0b250dc22884a160cc23b71be0b037c1526f8294df04f1be09c1455837c1265c4a38b012828128747573f4445812b5acd11148d90a798604e688898d111270dd647dc1360512a89af789636c586573646d8a4706b3c842a7236c49adb791a764d57a4a2a645a2553d11022d93c12c7d60121d3ca04874ef3e529c0243a760090e9d3c7c1227c12378552883916c0dafeafa03586fcb4f406a4c8a93d175673a034c7406936fb9237349d9be9543c774585a32c2bbdb0b4652909e9e7645c2d1926494e4642530679289414835105210b08f439b56848fc66441ac0d35b1545a08835291069e2825c74f58220d27640a38e0983b494860a660441c81c9b0a5859eee2571ec15b1b0847d422bda5200f3e4ada78afe48a2bd8c3e84a37051904c022854823c9624f0e0627aaca2dd2145b9e28b730516e4cc4f4891a28c2874a1674513542c1795b0e98971800705156c6046823134a4626785257318947cc5306d5288d1106d50b09a31634ca5d81e96ac32974a652e4cf4b48994b8c6307275438091f8c72d437c809f422891285b2612b87e4b6612b2612a9fe4a8e12a68f623b85a34538a04c0f499f608cc358212eacde865b9e64330d2684ba44cc3464083918a1c85244239a17b143d756685e90d0bcf1ba2c1a179343d722685e30a892b001285c0a1b915ed8ad29ac457b4be86bc8af649694c8a2bd8c17d4a121471e443a00af2283ef16057f2b0976d59f78a53ef13c7de260fbc4928e9913ef1184a0a1e0863c8780b593d68af6c5694d622bda43a95e457b24b4a64515ec62d851f01c948a16293f9b1331b58d4564fe694b81789fcc919f69127f3189014220e47e89648bda5a680b01d14c1a62ae7626f8aacab9d231aaff9f2f1573982ae7266f8a44ab9c616e252c82660160b23367060a8908cab9d89be2ab2ae748c26bfebebc55ce60ab9c99be2912ae7185b894dc09c20582c0e65c4916c4b7a561310a54a15ecb162f7f2287698881441c88880544eecfda661ac10975642a329132a4330d2684ba44cc3461604aa0390ca1d05448438ea630092c572839256d24121f941e0718a6136011750c110a0104d00309f3e8c96c72f1043783b096c72e50aad777c6c115de25b1cb6096c72d32d95834496c72cc0506eb28938c2c4e682ccc4c880d6771722cd67653cc5f99b5ed6758d6753206b23ace98394941a08aa0443c81a9cbf284564ac67f9c1315d61f90a58f15f2d3f3c7e4260fc849a62b913f211886c95ce0583c6aae08daec6ba9b11b5d2e022f97679e55ab228dae30f5d28441c501280cab1a0e04d8a1e7ab38134afe2be506278e04cc1c099343cf22702630ef5286c12c80b068b6ab88fdd8c27b591fba55185fce35e2b7f2247ee307ad28819107ad0a898215b4ce0d8b56b82738ac40dd4af76bc81ba4d39c48a06e8cc10a560726643b09f3e873d437c809824b03ec5599c0cb688c860924cfb148b892691128c7a071fb43a0dade270c8942dc0fa220fa21910459a2118cb02d9f592b8cb060c846324cb67c8918c8d10a471714390e04de714209e5a15bbb038815972ecb448c856ee4ce204895bb8ca1078703910339c70c20e05a95bbb038815856ee90addc99c40912b7719420f24070207568e5ce2c0f17d61738a42e713c5ce260f17c8b384a2828dea1b380508381758a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part119 {v : V} (h : Model v) (hb : inBox v box119) : False := by
  refine check_ok h [box100, box101, box102, box103, box104, box105, box106, box107, box108, box109, box110, box111, box112, box113, box114, box115, box116, box117, box118] ?_ box119 cert119 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part100 h
  · exact part101 h
  · exact part102 h
  · exact part103 h
  · exact part104 h
  · exact part105 h
  · exact part106 h
  · exact part107 h
  · exact part108 h
  · exact part109 h
  · exact part110 h
  · exact part111 h
  · exact part112 h
  · exact part113 h
  · exact part114 h
  · exact part115 h
  · exact part116 h
  · exact part117 h
  · exact part118 h

private def box120 : Box := packedBox 88301709717130974069000449200873710000000106639425487402500000 112444311306431130643016560502672110169671121613126500002600000
private def cert120 : Tree := (parseTree 62 0x3e86e10e5f589edb819e372098a5e9b63355f3e8262614494c8ebc893b28dce64c3e84a3908d4e78040397d627b6e0678dc826297a6d8cd57cfa098985125323af224eca3739930fa128e42353ffa9097f158a02baed2b695fc5495d2c2bf8a617f1499300915fc51ae349428e9163bbb319588e3e36e04756ba075a8cefd2b5cb019df9833bf27370a2677e34f592b6c0b00c4f8a9cddd814b3ae17b6c2d3756e6ee909f3cfb9bb98737726b32245cddc61e5a56b840a721e8234163a11bb156c703a16e482a4d0d4a465a8cff2cfa686985625329df226676373a53128d29002381c72ba0b7fd81bcfac2dff4a5bfe7cb7fcc16ff93379f233bc9ba429866e95901020885836d7e607b32c6ef5b8f66549ecca4261f472b0be7b326147d50f6646193252882d90e5e28a1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part120 {v : V} (h : Model v) (hb : inBox v box120) : False := by
  exact check_ok h [] (by simp) box120 cert120 hb (by decide +kernel) (by decide +kernel)

private def box121 : Box := packedBox 88301709717130974069000449200873710000000121613125487402500000 112444311306431130643016560502672110169671136586926500002600000
private def cert121 : Tree := (parseTree 62 0x39cc39cb8a0a79c939c3070280820200a0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part121 {v : V} (h : Model v) (hb : inBox v box121) : False := by
  exact check_ok h [] (by simp) box121 cert121 hb (by decide +kernel) (by decide +kernel)

private def box122 : Box := packedBox 88301709717131130643000000000000000000000113064325000002500000 112444311193451287013016560502672110169671136586926500002600000
private def cert122 : Tree := (parseTree 62 0x5c18289708960d95dc12128fdc0c3e88c8060805501a639e8e0be5c4d0d5a02c8facc78a6bda02b02a2a8b9aa3a029a37c941c08da04454807a6f135177638964b8191b611b5a584663236b3d6d2a246d630805287b5108050ac9974035114d8de983973622e6a5fda6345cd3c5c2245173461f9250501501510440d).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part122 {v : V} (h : Model v) (hb : inBox v box122) : False := by
  exact check_ok h [] (by simp) box122 cert122 hb (by decide +kernel) (by decide +kernel)

private def box123 : Box := packedBox 88301709717130974069000000000000000000000106639426500002500000 112444311370341137034017137602672110176031121613128000002600000
private def cert123 : Tree := (parseTree 62 0xebb6908ad90895ac1665a4913d3a256a42c5b44895a7c546184d50d97c6b93a61f4250281e2a5fc51222cb05926924234e88b290b0951222c9f151860c54361d1ae3c987c6940a0789d4bd00a00e2827ec12d05493f0a74b414861028aa357cd894f3482a25a08c3d64ab1f60eb1503560a06aa4aa853a81aa4339144efcbe827278786a5a15140d462032558f3a077bdfab08bb94ef7ea92e517d9334f45dc9a7bf526f7ea31171287750e80f6599d117d82c9349212a7445f48585289117cf8a8c3062a1b108d71f4c3e44a0503c077310832406dc3cab64155fb198d7054369883672cef4b0ecc9b84c47bb27fa65615c94f91944f76469f4256a89c6e11d69b07256989f67686652dc749b44c475a67f37d610ad4f18944eb4c69d8251c016a6baee01f34b13e695240f69cf9a521322a2aa65f291d3c1e30874a87cd230cdd292c17088d3544f54581ea8a9e6e673d514a51c28acc7cefacf17d2c3982a1ea88c3144a6c08c214fc8f42bf60b52d36a4ce467e97f0193229890afcfdd4ac513a97b4a8a15f8d41b4ac0608b682b4ca440821536eb62d1df5b3102d58999b70416205aa524ab446b027d02d4c086aa124e9140b51a7d09476118a6e9a047f46c4b41b964b0fe8d29245a22c373e994bc7f46605e550917489fd18d3d44a3e081402e4d5a66034a760dcadc694ea4d29d297a2a2e425f34a73042f650cff46129a5750459130107e4cb8b73b812a7ad7a66927014bafec04e02609c049b59a893808d2e44aad02c000d5aa4b6962776dc145896d294aaed11f2d9f4b6930274a85556452da46a46a52284602e9d74159d31112e1829462557245f227e1f9d1813144a119d0d130ac2994881047a86941f421880b6f3406).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part123 {v : V} (h : Model v) (hb : inBox v box123) : False := by
  exact check_ok h [] (by simp) box123 cert123 hb (by decide +kernel) (by decide +kernel)

private def box124 : Box := packedBox 88301709717131137034000000000000000000000113703426500002500000 112444312375931300000017137601336050176031136586928000002600000
private def cert124 : Tree := (parseTree 62 0x5f185f123591df0f3588df060b0502814066fec15cb8c89a4cdfd27c9b199279e337f30306a9990a39f29b98c98668956805a9a146002ace46832c6c49c1345b0813d293a1a4231946947a78bd9c8a51e8c3e84ab00981e83ec760d45c7a4d27d8e9097ed19eab9e3ec7303b0a9f2aa3fa29bf26987d095b605aa547a85530e2d3ee04fed644de962958c89bcf5922891378c1f54a1c7441f542b27495cd3c97622eadc792ea4f25d21cd6a3377d3c312b050ae50f25c6196a51d82590b30e8b12b9659b8659b4b4732b4731e59af659a60f7a408fa24922938799).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part124 {v : V} (h : Model v) (hb : inBox v box124) : False := by
  exact check_ok h [] (by simp) box124 cert124 hb (by decide +kernel) (by decide +kernel)

private def box125 : Box := packedBox 88301709717130974069000000000000000000000097406925000002500000 136586912952881300000057427605344220550975136586928000002600000
private def cert125 : Tree := (parseTree 62 0x2a3eb06e4f5cab6691bc586cd34c59a692549522469a3107528581283e86e11797d81210ae227356bcbe938dd79797cc2f2f92469322bcbe30fa1284d923f0162013533ec800ae9d8661b70e3b495d3a4177602ba730574e4abed44ae9c608025150240c12260fa62079797b09086e89c6b2f2f48e38bc5e5e60bcbc911a4912f2f183e8953610fc0a88083e881c9dfa104625ec24a9b8e21b17f9acc4bd23ee2f189797312f244ac244c4bc60b62511622628168ffd866b267b02bf35d8f6d6c99e9293579933cc32679344e722c99e30ec928a8208611302978b9ca46d8148daec7069291b4843d680a46cc148d93291b18634945e09d8056005b8546796c0fb05599e5a433cb3c679660cf2c91f6091f008870513043a0498eab21d361cb2dd67cd33a8c928ec243a660874c918da890e98c12b45c703b1e5073171356062b2bb80dadc4d525c8af389a987135249ac245c4d46213a517840c721610d6ca2c2c1b03a335c421eae160d26d2af42c198858324b68246160c6272a51c045982109a1e85fec0429a1fedc4935d814ab7414b645635926ba424d7244daa44935c610f2249122b46f1e38140375f1b671e32f1e29731a8f1e261a6240d1a2490e043799e5b03f7f56679690cf2c99fbf9133cb182d291200a8a082c28741b380ce4002c0cb9bb225ac80052537af100097200125f6ea24002305c9285c12046d153c10415089d900f4c8bdc2dbb70c256ea3269dbb6478561dbb57dbb521f351dbb4c5e0913645bb035e00d21a9a9120af63932e08deeace78d2237b9139e31832690e4b8a00a5a8ec0de05596a3a42d473c5a8e60b51c91bc09143d4c7e09bd085304247437e00d05e30eb3c94608649f047f02f762952180c14e1f42e0892a2c008a525452141da3211d3c92a260104ca0d48a4a88c3924a5602b4e40f005031600452a06290affd19d1b9e50312e0a2657f64540c461f4252f015a7fe331107eb020fd5241fa9083f51907e9e20fd2fb1ca841fa3388286e9224c12c7b1343cc42d801149885a4d7463310b3c62165c0c4f5c944c42c6132250c3220dfa160fef3f6be74b0713b48a07e8df3a4f3e7498aa454364522f9d2316112a4278ba2d5ddd81babab5777496fec6844bcaeee5cb64c9a72a9157771832494ca1160811c4e6ebec0dd7d4e98b21bafa379b5e375f2e5b0650dd7c60bda548e61138bed6b00d297d974889fa8d6cccf3ed69744e322fb5a3187d2a480a839be821f6b583ed6a444fd46b66679f6b4ba271917dad18c3e948f4852465e80a96896e8121d1603fad9d1ed643a2947958c8744f12719117e448227932de4270be86ce426528563e425ee4257e6d5134b4814244921eefaf33cb607f46accf2d219e59e33cb307f464459d22481456d0e436d13accf2d81fd1ab33cb4867965ccf2c99fd19133cb182ce91240a82082bc8760b788cf93ae095ad793ac89b6c793abd93aae83ca7310a393a982e69598115a0a204844ea81c99d14457a8e37a8d265cc97a8c77a8af1bea89bc9824c8a9e07243f93a2526ec7dc9c162655a40ea45899223e890c501dc8a78fa1b841fa6e1ee5b20541bad4b478d6cc4d0f6041cab9b2db14a1ad343d22d12fa0eaf2687984d0f26719645343c614d250a721ea6d21207a13862737441b4fa132323b0fa12c7a1291e5a8fa1260d5a479824c81e0f78ed7972ab02cff5c6f9692de984df2cc1be5936f05137cb184d28720b5ce8efb5ac0d695758a36434b5bed6a49305f6b65e7dad30fb5a49727c8bed68c43e4a22043d09729a8711d606126b971db2db9adc47527072fb88e98711d26a5fa45c47461f42510840ea21ea9730c13ed6b048755c660e923885f6b4c3ed692447122fb5a309dd2a4896a114cab581470aee236932ad494dac2655a60cab49326a8918a1c8e3de18a095b025935c825691288504acc209592237d2282563051d2881d12880838b4ff3d81fe7ae3fcf485fb684ff3cc1fe7933fcf185b694c209208a4c147812c0d81b8f70d59e04a424e53eb52bc781260f0249a241913c0918c0106168780f3f016a720c1b4bad091b488287f2062c030482a0423178305e2e162cba24121fba187311ae0c110a0108b2994881a2e70a2e6ea2e69a2e657a261a2e581d248e604820ca0aff1170f116ef1169f1164b4c61f1158f005650381f584912a5161db8dc54a29136580a944bc18288ef22391b60869402b028055d6dcd2500a93c0580a014c14029395d4daa44c2f54a11242b03249aa240ff859ea138d59376a134a84b22bab0948ae6a12c08922ac81c904f0a88fa220fa2190f40a821323b026475c4c8ea4991d272d301323982647264c8e34c0128ac13e00ac0478028c76d8141aae31db49484c263b660c76c9b22a898ed8d5b0428243a07fc2e72430ed824edb8396b74edb4cedb295a309572e4edab8f1a46f82490cecd7e9db8ddab769db4ac1b23a1308c32e69dac08a22ac81c90520288a4730e8a6cdc1c41ba6cda66cd94aa584a8d726cd5c7ad236c1248696fbfcddc35ddbbcdda5959921658470173cdd63c815980e4835b64451f43708d861865ce4487242d23825ab0d8181614020521998c4982f9708965e12070fde0c3808d906090500845939ee3356e0c1edc258d84dea921a17d049709bd4c137a93b4e51c094c1f44a29081f440e4e6bf22f8d709896e24369f8d651e160f8d587465142c4c680a25148f704b223c62f224962bc8dc6b8d88b8d64492959857c8924bece28e2226099250ee22091216116fd668fa220fa2190f40a821652b024c55db40d2d58cbf4cc968ec0594a60b2949a612896528d37f4a2a0411942d03999aae47718ee6ee47694646420b615595ce47583d54c600a13a45a21a51d16d5d6057c6b88d2d5b6aea4e945e6d5d30daba4d3cbc8b6ae8c39d4a430813743c05bc2073a30ed82080b8c62382f9370a9b4ce2b208cb0ce2ac4e2a9a5028ce2a60bca534043002fa81137a01e9aa97456c6e0f48dc63ad36c6ca528c16c6ae90ea21218021449e90202896452fede415ec5685b8bc1b1189ac82bd2b06af90579720af259e6a2e7c98248943c08824685a4681d5a4fb2c0929d71065a927d949b24c04fb2609f6498f72893ec8d3634a2e0414742c011be2ae20719e56ee2069e20643f66143b5ce20583ca4c5f0a14145a22337112c8e61d14e2b8314b70e634ce2b20bf30ce2ac4e2a9a2ea8ce2a60bca52e842c82fa81137a0726764915a5383cc3718fb4da53294b305a52ba3ca8928247f8249189fd790cfb0219f5c433ea4867d26f4b010cf98219f26433e34cbd284020b8105b90b0005c6aabd9c5e91babd9a6bd990c0984d4572bd95c5691608c6fc44950df202083fcfc5af2717f86eaf26919e64301612fa5caf25715b45825a66f10c207b199f4240fa220fa21191cc3b78fa220fa21111cc3b69f421094bb802d4638bd737546348c732172b096f2e5462b8b8a2c12e55c895bbb038815656ee90addc99c40912b771837c91420e520910074207b1ce586b5b88ed708482b606f8d387ad0905690bebd1a4159eeaa585a454482b187d0948e0840058a1c31c5972d2e8ad1972c8ae8b827890a410215f842e1842d2ddcd0a66b82ba8aa4a041a29516c0aa6542545a4d20634a8b3c5b2b8812630e852924111c0e80dae820951d812a3a82547487acbdbf4b443088c48a6d9a610ac0e09541c12a45c65e2a1b34704a4ce094615d21c02bff939beab03ef14982cc67de2789b14e1f7898a52532744e30f4390646a2b3a7e667e6030cdc9248143c316b80e14e7fdb815a34943347fdb23b931ffdaf5af2c13029ba2a8ffda60ee250f82178110620726d191141db841db49dd3441db2a40ae0f4a476823913fd57d4838d4834a64b42e42e0b822a9379f08a29db04816925e3508a76908318fe297c989cf107b91453b187c894080d604bc6904a8ec28c9a0951d212a39e011ca3351204b183a294430883a28544ce71dbf3ee04b92b3e7d93e7d4c97248fcfa6cd040ada3f501c848df93c5bb8105bacd8664d865fd865820b7223928df60b013881d67686f901a8c71a8c69485686075c17145529836513e84512250b648107081069375688106549c5c1f448e8047248ff2fd3b7020d357a76c9a76bfa76b041a644755185f51602aa092f085c3c31b3085930854fc3147085360c207b51e0282b41cb113b70e0b390964ac3ba5bb21db064dad2c9525bd2fa592984b2526740e452c9461302509820c421ea7061103777b02c075c49fab094dadbbbd210f19f6eef30ddde4956a48b7778c3824a1b0424243d063e5287b8360620ab8a4bd614bb5bdc1a425bb3ef70661ee0c9afb0917b83187d0943e0850887aa6a2ec4d302c0a07d71244ac3876b698148469679a604c34c09353b722d30230c8528ec108e90f41cd229d95bd81d84ae25f69656f49e040cade6195bc99b2491656f18a4c9472096022621481b2c1001bbbe1b08b5d5a06ca432d73e81b26103649a4639140d9183e106de8780859e17dc0e15aadcb50d3dc0c882ac3dc0b1dc0a4a5aa3dc0983ea90228890007841ac49eb902c08cb571004ac3186b5c8149ef2bcb9026172049a4b2915c811857c94450898444ea1a6cd6c09e85752c349b35a477761366b306cd64a5e144d9ac6170215a21d8f0dfb8d9dab0410b5ca386aeced5220f09eb3b531676a4a4b348d9da8c59c4a17448b2592a2552e0e2c0a03d71a50ac60a65645f4854b67dc1c4c3838925caf22b87630d21289fd0f03f0562212dc5336b0896d59f82a53f05249c0e44fc14618821f421d2648d7024b8b11356e307d585016ad25c52a4b8925af12292e230e4112350e803caca0c2cd81ca361b98ab30b34a61664cf964893628d4f74c820936143a07fb487744712225604e1ab2e8dacc2b5218569f30ad30615a48f94c898568ca90936a43c02c770b2237605a4ddef2d8446e9488dc9124a9122371867490306889a07447760de4972c66cbb07db2809ac92e52925c922d7922497230845114c0e8909a4b47d1107d10c88a1bc9115ed8ac7aab457b48492bc8af64963d48a2bd8c390a1d7486403a27cc8454210c06a177cb0d376c21b5565df290bbe499e11912ef9198c12340865287413f394e6f02c639dc318bb3f9b101655a4a7a5494f24b7be45253c6246a1d001c4f47d7b8173376bc367d7b2fd7a9105e91faf4c30e48163444703a23fc0cf457b62b1eaad15ed222c2f22bd9258f5228af631b02882920c00e89fb0894eedc7f69c0445b8b52559395a5272b245ed6449cac60e9222c01d123fa8698ddb0dfe6c23b156637690c6ecf18dd9831bb267f5a44c6ec669048e021ac21e026ec359aa0308824a023651ea0186e14a00c0e0a010892ccc2ccbacc921886cc6220303c29c04c209e548387221fb61f05518aca39cc643f67a43945009373ed30aa12064912c9712cbcfa11048acc51053967b03f86e9b76972cf48d5c28d93b4f39679848392873b234e3dc6339a56f816007a51d0647d0902456629e191598a67a47221af61266ca3c0c698abf824bd30aa2435e30ad9205f51289749dbc3053ae0aef6e441eec2405947598d2ad7ef417a5454483dc615e240baa2512ef1b791bfb02e255646fe908dfcf91bf982e2522b2138e0c3d687214eb856282af9f375872205d611aeca39cc692abf732bd24aa240ba30b09205b912897974bc8a9d81686ab22a748454e7c8a9cc1686915709da061df4390aa30ab2f7761100d85966acbddd217bb933db3225eee32f824d820b590e82af9f9c71f437089642c3911bafe1b07c1ad2c8525beafa590984b212470b2452c8461312506020c321ea6dce1037aab029fd5ddc6d8c18d6c28cac65e908a64fb7aa986f5524a7ba45bd5461c8a5125a1e82db5c417deb08ac6e9b66b2fbd4900cbe5f7a60bef491261912fbd1833494bc106a09680649c81c9de0a04d3aec0999d71183ac4116b69d748475679a75cc34eb93518f22d3ae30c9d28dc108d50f41e2d49d926d81b45ae932c25ad4a7dde91d479926cc324d9337b322c9363152d281423006d96a8c62581df2ab31894863127cc624c18c4923be5226312311426c020e010aa10d1403414d102cea4d855eb75d8361d49a59a85e3a9330752648b36c89d498c1b94a3254815c44c220de6f606960493ebbd71b09f1ad81a5275f2fb03498606924909e4581a46187a5102226114f616a7b5b14fef6063feb948fd5cfaca443f93d3eb2627d649421e919f5918ae09449a9184a5ab4ac0fec2379b9360d6303fa540173cc0fe6181fc9af9f91607f188d294412915609836dabe04e42c7691b99eda49c8522af30939098272124e52a24e4232e8147390ec87385c56df980414b6142012c012350faa8f3208de060a85508af6c4e3a566c7b5a2bda51685e457b24a80e4515ec611852b03a0321d804a1e410e5b12e2e3056c21cb4af66c6424678872cc16929d73a890e58c1d74a14081f043a03211403d35bc688d8d5820c6ab36354a6c6a4d06348f9aa6df2a6258491041b421a58058420b33eba38fe7b82362ab33314a754c8750a7cea14c1d429246c522750a323020da10f00cc462cd14589fa2ab34514868a278d144c1a28923f452268a230b9928881d6c12c7837b38808d8936eac20234a4046489b74890118c3b1483c071cf440a03a243a78f2b07626812acac1d215839e2b0730560e4cd024895838c2624a336486703b1ed648c226763dced8bccd644ce979878899c914cd912267182c14680e3de89648ab85a3e8883e8864452a3489c16c579855a705a4bbd5e4e0b24bcc245382c6092a515324493ba382a135b050515884d694d8bcf21359250512284d630a8d288c9236c128733a5c168413ca9deae2485ab3bd597bd54890b48f7aa61c9a420038d7a20081d1245ab7a367b155a1568d9e91951788d1611b3c92ad09146cf195a144169144f84b0bfa4e2f62d96e0d7fa4cb843c8b2a44c8a47f49304c287e512892aabb4e785822feab39e14873c278e784c1cf09245fd2273c231442734221410b610d440341620d2c90418c8980c94cc922f91cc8f4c8c0a8a2308b60696860985010401817038adc446c6401688a38b9055b18026cbbe6b20ab4b523c4f0246d0304c28759104c0a89d1b2b5c01c8834d89d171f0b64b4b2fbd2f58da890698c30a481d844a26aa44f3e844122812641c0380694741957d38933b83b6b71d156b0b29890eb0ac6b0a9b99a8eb0a60e4a51f842b0110fa0726e4041146fb021295d7d6d3456cb488c93bac051be60a37c9a54a8946f8d3564a230813042d002318a3ef3639acdd366d67de69798d7cfbccc1689913ef3186b695c60c5e07605552d07d090245024de491409360414372ab27b91031b15016c9e2654a2320633d734a3d9498626903a48944d59fde414ec5fc1b2f39ac829d2e40f13be91b70c130a1d6441302a274864d2557605a4eac955d212ab9f2557305a4e44d02730187690cd0028286e52c7052d8e6c78e44006c5361b271195548c800cf5b4a8f4f26188240e6a251359dd79026b172b6cc5c6b204d4b923c4e1e46e030502874510500a89d595b49045815ceab24114848227c9044c15ce911154632051654390a58c4b362b608306acd8ad21b15934183226c56312c27002104109b90d2c02c296c71c950df20269ee469ee069ed269ebc69e98f21236e902d88c36e89e604f20164f06f9ecdce26b4e196ed7390c9390bf390b196ea24c08c20a892188895646b2c0a65d61173591aca42359265be6448d646ae04082a38ada1d06e7da38e44a16e07d1107d10c8822cd11a2dc2209ada2d91a2d7da2d6220944c024ac518495118408c002c327bf2c878581419ac1ed6b21e14843c24cb02c890f08d63081244714243a0e1e9071c209e5a15bbb038815656ee90addc99c40912b7719421223a9066083a687420162088bce4b06c0c315592c1a425833c4b0660c3148b68408a234582c87f9f958a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part125 {v : V} (h : Model v) (hb : inBox v box125) : False := by
  refine check_ok h [box120, box121, box122, box123, box124] ?_ box125 cert125 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact part120 h
  · exact part121 h
  · exact part122 h
  · exact part123 h
  · exact part124 h

private def box126 : Box := packedBox 88301706481390648139000000000000000000000136586925000002500000 122900112341311234131050664805344220435950177543228000002600000
private def cert126 : Tree := (parseTree 62 0x229803172f14aa924b11c88f4e0c350a4e06090501040601610a60a65c92599448743d94313622a6181615242980b94d1922e91d18f028e028dd18c2788c8860a0503816140601c53404ac246b83e883d40301228a623121826140405820a1b4c8faac2a79b11f552fd7b1a3ea9e47d5310f0a66936451f5461f42543815a8a8c5178fb91004b12f01604262b0c32d227849e337b307ede44efec64585517445c29c83b04a2358720e9114178e41c9a51191390718d0142007209de50e66cec10b6d619b6a4336d3c66da610b6c8955a62e850bca34830ea259665b03a3b56599690b32cf1665983a3b224756309c12b580a45e0deb8b0478848670ac10bed619c2a43e65e33852685f644ce1462f050b81c827f733e7c39244b89fb7b02297585d1e9121fcf1e439131f518ba14ba0545d48c8a5f6ac114f561aa1a435433c6a866114f48cf83383392e58e4530aa2eaa2954247f21aa18a80c170a130291e975810d0ac489d4a638290da2d1bd2e9e7a5d30b056458ccc6363250afa1581447aa1a5cb04489586972913d178d2e49a2449134b918ee15009ef3cf4aae493fac4c29561aa8a449fd3c8aa244cbec6087250872149786c529773b03cf9565dce90bb9cf1773983cf92254c230b95284e10a4616f8b9085d82af5ac421748842e79085cc2af5913724c780a4c06906ea58b428d60bead8851a950a34fab42913a59187f8947f885048ed39a93fac49ad5624fea524833e4af67980bc89cea8c3f34a0b0290132ce83480e84c6b339539389db4b02abd586afe91412cf22c5913753194215420545f362ca52a6c0d6e5594a9a429533c52a660d6e4892ab8c28d4a13642915d27ce530360d7d6b14c0d2b242f35f5914544c970a97028248accd39416094deb0e5052a2aaf6e529a53791394118d01500acbcce783ec138a561e0fa43c1f3c783e6138a4899126370550034838d535963e86e10938d814ab61271a524e33c49c660b27c890aa8c2474a1a14294c68de0ba7701a26cba765ba75eba758e1951a874c1704a1084227840a4e0f0023f936299ceb0fe4d21fc99e4ce7238389834e9434e8505cbbe0adf2e28a26c0a73d62981a553033cc8da44e4cc61f42540145b6415f3b0351b5657ce90af9cf15f3982be7266a3647c8130ad52852d0a864e3bb94c0d83236ac53034b40ebcc8da45ba533c82bc80a08a91bb4e525822a6ac39494add6bc58224d153489ca48ca70a804160a74d9b60bbc2b1366d2a6cd9e4d9b30bbc245187c6265250aea148faba082295b053ab586d5a95cfd9114acf22959853ab22b84999214da0d40bd1f969687265185d7016d6a262655fc6485d5e85d5885d53ae05185d4c1634a5b061224228540d4c5696233856085f6b0ce1521f32f19c29342fb22670a31782a100e42415a9cd0b58233eac3639486c7278d8e4c233e911ce4c3f0acf0690aafeeb1c72e27b9f4210994ff12960fb02765591f4d6583e9085c499cad912c1f1988115407214eefce5436c086856546b5950da42a1b3c543660daec8ed060f057583505eddd59f42108478844921d16f2176220862d8101b49479a4c726328f33c51e66053d529bd4491ec61362571040be21627552601717b02ecd5871ee917b58ce3dcf1c7b97243b26754a44e3dc67a050ca24580ac1d3a2afb0455f528abe91157d1a2af9e455f2e680e5105c4618a25491157189c0eb0210552857e90d0551a15f9e42bf31866a9310a2857e30fa12bc80ad520c4093ee581fb3ac6bb148429e8daec4f35d89860b5224816309d92894922826a92ad7ecd81142ac5fb3484e2a8d7eccf2fd99749992280463118528c6920cf10acae45a15955587a034bc45a4516546f11679e22cbd79aa197291595918b0894560561cc2dd08646c080655a191a4bff6343233c864660e05c899f48c38b4a35748a13e4c0c424f61e80d2f1169145951bc459e788b2f5e6a865ca45656462c225209a158ba41c6a1938127da924fb4849f68c93ecf127d97dde548ab4c710a13348a15d3e8f52366da46ac441093b00e292127492cac7fcabf5c3d54eb0bd8ae46252aca2424e30911284c1206910b93884380d88581cdeac600652a1f4857ec66c4278d884b9642933f39226c4233ec286652300a3829ce47580c94b9eb29550a4205d4648527e9e578e474c1e09101591391d187d0943ac9053485ca6e09846f96c0c3dd65e4b59be5a437cb3e6f966122248ab8265f050e7a44403585faed5bcb6b03a21588a8cae18a90ad751bcb69e796d2ecafa45457c62c7a52082420d21616a6c42bcb6b02c7d58f2da94c52d1bcb69e796d2ebb8e45457c62c7a50e7a41901584d6c8412d2b130f1564b4a909694f12d29830f122412e308e928e5d20f40a851a73b0c7e5851a34a1b7a52efd4686de7d0dbcbbb2aa6a528a0b88c4134a34442b1ae7f6d8f3127d9606a82aca3dd2147b9e28f7306a82448de46136254d8150a2b6872ddb8151ea92a3d4a547a8ca8f4f151e97fd65428b3183de943fa902da8563418a1ea501d09835b760642ab2785acd6dd21adb9f35b7308baa453ad32b0286f922741ac37cc92c960589861ab2581484b027a8795cc30c8d70a60be251a22418b215187a6d29c8eb019297a26529d74840ba8c90a4fd3caf1c8e983c12202b22723a30fa12874d20a290b93daf908d65581fdcac2f76b3595486b2a78d654b9aca9245a7226b2a31e0287a522c122871c93e1842170194f392738c4088bf06088501040201516d2e15f6dd0f4d39d0c8c9ec39d0b19d0a4502a39d09843894c0103988589a73e405496c0a2cd77dab497eba4bb1612fd7305fae4929144bf5c61f42559041aaa1628c5a8112b1b02d215c5a42a4b485210eca12d21318c2a745ea45a423101128b020c850b00cef6a927f58549b717c4ac49fd4849f27d27f4ba2579127f318574945ae905748565e5594a431ec3e21b8c7db0ef0d2159af1de1983bc3264a9e44ef0c60e3251504581ea5739f1b81123ae224752448e9736984891cc181263485728448ca5207998c307d2e4029ac242f21ac183d11ac0c170a06081302b33a1c238db8ea9a9cb5956f190a99873a1633a1494e5473a1308712ab4207310b534aa700bf5d81079ae6cb6ad4c65aa0644e8612fd7305fae4a6b944bf5c61f4250a0241aaa16a8b79411413b025175c4236a761d95a2d9318180a09cc1413931fe512827187a095501058c85a053545461e6c4d89b8c05559879a4251d3e61e65cdb64891938c2664a35a483b942b2f9f6e548a7616e8dc5386b1135d28f43210489e48a730914e4d02ac8a4538c2ff4a17a4811c42d0604987dfc71245d57bf8c9bf8bfbf8b1bf8a648ba477f130aa128eb1204b90ac52167b1a0c79e9c09ac55f71327712ff712c77129935891ee24c2d44a18242b1477bee3a80e84c1149b1cf2e293756452693f79788a4cb9149922ad522f0e982fa945ce9068c85862b820b0c4e0b8cdc4c2d47eaca8dac8370c30c4b10c4a46caa30c4982bc94d6102568451481c9dfa8847ceec1d45b8be2d611caa5d716424db3c7cee5cf9dc99f17913e771840e9432a9022285a110e34e383a7e757437038f6e1416b743641095f74358743524d0517434c1304a2b08b306189422b840e4d2d14232f56054adc6c2ab082752c96b27372f197a933b5f2265ea33bc284c922c25a5e9c804d8851714c1ab201349feebc40265ca6648d5ba60bba517d241b321598f24229ad2b031b35940ad66b4a90d694f9ad298328f248b7a46b4286f522801ac3a7e72c948180a94b812909248118d8fbb0f480c360a42860785597260ea5da04a043fa030ea231e1828150509842972494da92da8c1e08da860c850401494cb258a1afb0bb06e2eb3589a8e94917cf26a3984d47268c2645351c6133a509e2458277c63900db129bb56403690806cf900d9829bb23ce2983f2946a89122e7ebd849cac4a01c0d9dd594f2a529e53e53ca60d9dc892888c2884a91651a8e388b617dedd29ed8711695d917ce22cc153d912bb7185f89429e8d404bd810cb6e47f26c4d59d6135b29703a43f933c7f265d0874892a38c10d4a1e94810d42c305b1e52c10b38a9b24b0399b58cf6d657629553591c4978d9249a348913649190e143d49160abd94e41fec4ab955907fa420ff3c41fe60ab948e1ba60d5a518a242e01d0b810961494b1358156445e94df590a4a4f94949835812248d2309f52a4593bab9425c8fe4d89dbeac97e652285487f2679163c891518c12f4a2254812f42b30916a52727238e960686d8680a970e18ce3a4f91ed91346b1860295ce0d402de750538ec0b91d62023594e3a429c73e538e60a71c99b2791620a1c446a0859c4b358260ee5da648043fa630ee22fa1822150176ab05156b2ed54b60cc65daa7cbb54c101b91296f185a8942549022885699eee008152c15a5b102a52ff5b1a0549f40a930555644e4cc61f425095a4086a15a92e6a11d5db0209d58577aaceaed2c152f5442c1d5d934c5922757633902878122c155f79ca09d89a18ab28274891abff0abc504e60d0c48fc2a610fa51b12450c5e666158cb138075654eca4b9a90ac64f958c983807224c4230a6d29500a8622713927f58a93bab49fd4a5f6c7af0be5e1a7961b4896188c3054a3e44830542b302830542bb6250aab10aed2d0bb1a15d9f3c8322672e30e1928fc21881a80d5b020bf9d80a0361de3ab2fe74a5fce7cbf9cc1f23917354cfc0a1ff46a087750b4280e84c7fcb894c3abff964ff95eff95829872360e98304945f690ea0742d6afd849e6c44b1c0cc555d3f32c93b213a59f274b304e964ccc548ec4a61302558b133171c9fb031d559896d6727e96d6d78e4fc9a53591393f198a1439290480760bd470f88647f26c4e55d6572359f05a53f933ca14e47eed307e128bad207e10acc657a94b47584563614a7ab2d1d4a5a3a7cb474c1d52916c84ced0a21b46a0944b0b2c7d0dc21368b0aa46b26d14a4da27c9b44c177a912257184b0943a89032085498d4241840e0d4cd7840cb840bf840b1d58a3574982ee9424891f4044e28169c318845ad6c45c5c0e9bd59826a5304d3e609a60e9bc8955d8c2eb4a43c48a197a80c3383625252acf3ad299c19f3e51225cb230ca92af81a00c98920b5ad88b8b81d37ab304d4a609a7cc134c1d37912abb185d694a811432f501c78dec0c73d65d3b59e37a5e895e1b4583c6f26923a44f1bc6083a50e8a4582143f3a7d1b0605958e932953e8cfa7d1984fa326c0b244db7c6268251ca240a62158ff28c81fc9b12b155843aaacfe4d2d4a2f95349e4ce9224726309b928dad209b90acb9f9395a5ad8149bac565356d2d695a5acfb4b5987f8922481e309d9292812281ce722d2d0e62e3c50e2499eaf8a1938a17b8a160933c8e5ea60dea515224390350a509b645e3891735c5e32c5e2fc5e2c45e29dada8c5e260b6a540042f830872113da06a62cae11c27b03563593d0d6709e96aa978e13c9a49991384f19621433c90b0076136188e502e45ee2c4c89d59537a52f713c6e5244941c60f3a50ffa47f03172a159aa7e229543b0276558fe2d6550e90aa1cf9543983747227d69912143be8d418a489658413cb44ff722a6d624056ac81bd215369e2a29224e52305b5284352053518ae50acd5cad94a4758125bac85e6b91865b7664291d266ae644a4746086a46881d0599e6398b3b0df36c24535662ce90c59cf98b3984039226f498f414334917a0d61d92f167d090239713de48e5c4f64ef7229e563fc2d6400e90a794f14d0912763182ea94214902aa8c5948566af024a523ac092dd642f35bc232e85b2148e93357322523a338023940e83065a1ca66585c3b67c13594cca429993e533260d84c89832635050aca452035877d0058e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part126 {v : V} (h : Model v) (hb : inBox v box126) : False := by
  refine check_ok h [] ?_ box126 cert126 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box127 : Box := packedBox 122900106481390648139000000000000000000000136586925000002500000 157397811465880941135041158405344220326627171769128000002600000
private def cert127 : Tree := (parseTree 62 0x4a9b9609260845c55d744547230912ed924107589011670c0e0a728af9815be70d5d6ed02bbdf64e21e308b2e61164f8b544c22c65a850804582c4b93eea376ea34eea32d2fb0a54ac495abdd04170340c6735790ddb05e66e85b6ccd8654066468b5f21bb3043764b90945f3d306112844d237c08991039352d88b555c3555bb555a715d9280186bb1609a55c4e515ac0e4aa1fd44fe4d84e23712ddac3f9349d66bc7f265ce5048e98a60e6a5107a40e6a15987068293b1b039295857f290afe4f95fc983929222da91540c5c07216ecfd66872db48758883f93606636baec5b1b19d24be2fb633984a7d2244923095d286450e93401500fe4d8760377d036261ea5c4d5f4c3d2e7982470d5306ad288f50e81433ea25dd581fd7ae326d592eea90a00cfcbba98721b22726630fa1286e9229490b3888b858750373cf361fbba46245e3f77307eee4cb1ec89fbb8c1474ade03b01657e7664f6053b2b8931563327a4e8b5e664f309d36448b746130a5089a4515f0ad29b34b069b6e2859586cd293e9578d9a4c1ac791d4e4c1d14a2664818743b164e44c6281608512b8d9dd64fcea52b2d3f3f3a61e3fc89e7c8c42a4a91c401ed59db608482b878a5d4252c60fba8498750926840a44e7d462c2a55013d1651868b046d9586cfe90d9fcf9b3f9846d9223ae913a0c300720eda5567a9ac1c21b865db0b0ad59ea6a424b13e7a9a60f5a4892a38c28c4aa15d05ee0d3020835c4106a4820d2618b09041985c086a060203918a2ccf5d0960584eba6c9ad742523f12f2e84983f8d23a4098396942b28744f79422c5d56d8377b4bfcaa54e2546ff2a7dfe54c24aaa202391654918db694b60761756b043bd58683694d06c9a1de91341b1836c917c07009563cf028e4668ec5e29c0c46561919a5425b3c83b2610504894278cdb0a18248b2f796c5e257124c757c4ac96cabdc4ab0498e45ccd33f028afd204890e85e146b0a1b581d55ac2d214a5a427cb484c1d559117b4613a43805c70ab27c760676aaedf996195909157c8cfcf13e39833b5239009836a957a0b62d1769c4b32c630dac96652368b1fca288c5a28a2a1b964f238990827950affd81f73ac30634b603c60c64cfb9c898318c0b0a1a2489903a04febc7265160639eafba195101909944f10589831cf238929835c955a0b42937f1c37ae3ae0e04eeeafcb593cb57bcb5609ddc8d16260b2251c0244482d8aa2cb671e38de1b5f1e3217731f5928f60411e22b96d0c08972db0434758678290cf04f99e09843472235a91900c360720fd3316c86e47f26c0d76561986a42d653c84ba46b15306a1220c003914d3b20b0d136978474a9b5a8de11cfbc2398ad654338522dd4a31d112a8be670d356cbe6658923be65fbe658dbe51a864c1704a11f4810e451084227840d4cd6b023929608a42b0e4a52d05af1875934521227252329c288d52240fd619ca4bd818e7ab242f4a500c8525e789eb4c18e791da74c1dd4aab05a171ce0e7631f9b7026db56404690808cf10119826db23588982f0946f4910a0b62eb5099f76e35e58495eafeed94983488bda413c22b969a1a8a7d6b0605958719696dc5913eb4fa7d698605922d4899d0146d490e80760dcbdd69352c1644d624d4a549a93cb22645891335c28b6520e00a4bb49e14ed0df20254f6c0f7d5617d4a52fa9267bea44bea460c8a40203d701c840f993fc838929cabf906526a12368162ee904e68ae5fbf7a2c86e47f26c0d76561986a4304b3c84ba46dd5306a1220d0dbe9481bd81788ac243548486a7c90d4c1788911b846250380a6e30b24209e5a134ab032295988acae0cc84d2a4cc8a48934a8c179483e076403a08df6675cf72830712a9b6063eab0bd75216669e3d9123542983129126874cca538ec0af75629d3594e3a4275b3e26cbc538e60d93c88a7246e03505d57759f42408e5c4f792).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part127 {v : V} (h : Model v) (hb : inBox v box127) : False := by
  refine check_ok h [] ?_ box127 cert127 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box128 : Box := packedBox 122900106481390941135000000000000000000000136586925000002500000 157397811465881234131041158405344220326627171769128000002600000
private def cert128 : Tree := (parseTree 62 0x8f300b295828c824c81e1e1c2e186b11940c140a0702b240c02ca55ca3289328787470b461a446543050281c0aca32108651dc042da57d5a334d9334d786f97099961aa54671930559284f108a4903136b82089315815e6ac6a568393348722e44e4cc630364d2391b2b0a956b236548aceb9ff8a245a8ac590c6227f26c0c2bd61fc9a47625c3f7322a627390a4c82c0b645614b3a429673c396b852ce60c4a48ed03404a4445eee34af8b46ee323f62e730428e933c79f421084788449e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part128 {v : V} (h : Model v) (hb : inBox v box128) : False := by
  refine check_ok h [] ?_ box128 cert128 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box129 : Box := packedBox 88301706481390723935012166405696810085834095979527382102552679 111575308404640840464018240906680270156486115022828000002600000
private def cert129 : Tree := (parseTree 62 0x1b8c51cc3acb6d4a6d496d4347c28280a0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part129 {v : V} (h : Model v) (hb : inBox v box129) : False := by
  exact check_ok h [] (by simp) box129 cert129 hb (by decide +kernel) (by decide +kernel)

private def box130 : Box := packedBox 88301706481390648139007329106680270044373088927226879772537317 101513208404640840464018240908016330156486115022828000002600000
private def cert130 : Tree := (parseTree 62 0x288d0e8c04cdb528a528952861284d2834d828c00a8).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part130 {v : V} (h : Model v) (hb : inBox v box130) : False := by
  exact check_ok h [] (by simp) box130 cert130 hb (by decide +kernel) (by decide +kernel)

private def box131 : Box := packedBox 101513206481390648139007329106680270044373088927226879772537317 114724808404640840464018240908016330156486115022828000002600000
private def cert131 : Tree := (parseTree 62 0x214c208a61492147eb06e1462144c582808142c0a8).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part131 {v : V} (h : Model v) (hb : inBox v box131) : False := by
  exact check_ok h [] (by simp) box131 cert131 hb (by decide +kernel) (by decide +kernel)

private def box132 : Box := packedBox 88301706481390676312000000005429140156486088301726500002500000 101662208404640840464018240906722730312972101662228000002600000
private def cert132 : Tree := (parseTree 62 0x264c5dcb474aa64966462644d14466430482a4).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part132 {v : V} (h : Model v) (hb : inBox v box132) : False := by
  exact check_ok h [] (by simp) box132 cert132 hb (by decide +kernel) (by decide +kernel)

private def box133 : Box := packedBox 88301706481390676312000000006722730156486088301726500002500000 101662208404640840464018240908016330312972101662228000002600000
private def cert133 : Tree := (parseTree 62 0x11ab68d9ad908fe2c08c7d6c583523f8a5c2c5fdc85b47f1308fe24fdad46e5930fa12a340b14ea6088806d81354add546a201b4a86f260806c98c528900d8c2b44a2b0513442b4e144c05ca7161b960be76b74c9a5b53d290639f6d4f30da9e48bb7c8b6a78c5c24ab15b352852b36065feb6291b14acd29e230a9599852b3267106454acc6187a52c841102e039824398e4b13f6b5a5efaa8c72521f35a131c93063924e9844c7246a43a5368458b1c2561426b133635a4d0ea4a1352994fa0284d30509a4e0044a13461b2a50c82890a1601fa7251117b12c7156445e9088bcf911798222f2458e246c6d357f130b392b081458d0b0527d7b8ec518c5174514c512c50c45099406b1060c0500828401594ca440da8b8f5bb5da8b25a8afee72c5a8a9f5ba8da8a6907a51652450a58c4606).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part133 {v : V} (h : Model v) (hb : inBox v box133) : False := by
  exact check_ok h [] (by simp) box133 cert133 hb (by decide +kernel) (by decide +kernel)

private def box134 : Box := packedBox 88301706481390648139000000005344220156486101662226500002500000 115022808404640840464018240906680270312972115022828000002600000
private def cert134 : Tree := (parseTree 62 0x9430402d1129a725371f451ba718a71355112d0c100ab3b25c36c9bb11da7b25964b9850c9cc764a98b5a8f64a613f2518828b521626388601f31b129235a850d67cc6914cd84f98cc1f319227f7227cc6306f928bc2095517088975c4e175815a8adc4c6c4ddf4b3c3e9bbe61377c99cf5914ddf1854e954211a40b80eeaa4e4d36c640c0bf5d6907ea927bb4a59d2809eecc13dd931e75127bb186b2958405803b09146d0ec6521b4983559b43a4ad85f3687306d0e48d14c89b438c2bc4a32348d405c154c54c48f5636a0da6d9ead23d5290769f48f53091ea4920dc8a47a8c3d24a167457402c145fe4e333a60625c4453424a943e7039423142268e227a1822156115bb02786eaab6c22b74b9e2be4e6b8456e608adc97cb28e7da611fa508da40b0a28d4a172681f30235cb1273f5c345695eca7ab691347d1ae4c235c922773228d723098d288f11708b8ebc500e5814faae6886c55dd4aae6beabba61577499b829155dd186a694c411380b80fabc0e6106c6d4c0b8ad714baa931ed4a412680c7b4c18f69325b5131ed1886a95e8058030e7947362c6379b8815559cd8a4d005f39b130736248c84489cd88c3054a2fe48c005c16095ac4db1634f2dc644ead36c5294219f4db1309b62491c6c8a6d88c4494a17245a802c15693ee334ca440ee2b891e7abdc564dc55edc558dc55223cf23b8a983a4945f691427e68581ab8c224b440a6b896b862b84d6444b030402a41b316f308a2e8a298a258a188a13280d620c180a0802b299488123a71f31702d495b8b6d4a20d245ae94b5250116b9822d72645ae34cad284390b003199aacf9c7a79aecf992cf97ecf962cf94fa7946cf93482d28b3122856ac4309d1589986ab27454a4e8a7c9d14c13a292330d224e8a30bd92aa40a8530dbb871f065d1b98e247beaf731937317b73163731488f7c8ee6260e8a517e24509f890606).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part134 {v : V} (h : Model v) (hb : inBox v box134) : False := by
  exact check_ok h [] (by simp) box134 cert134 hb (by decide +kernel) (by decide +kernel)

private def box135 : Box := packedBox 88301706481390648139000000006680270156486101662226500002500000 115022808404640840464018240908016330312972115022828000002600000
private def cert135 : Tree := (parseTree 62 0x1ccc254b5cca540948c925485cc61cc4d84304c28340ac).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part135 {v : V} (h : Model v) (hb : inBox v box135) : False := by
  exact check_ok h [] (by simp) box135 cert135 hb (by decide +kernel) (by decide +kernel)

private def box136 : Box := packedBox 88301706481390658558018240905429140000000088301726500002500000 101662208404640840464036481806722730155565101662228000002600000
private def cert136 : Tree := (parseTree 62 0x1c26d2265b216b4d89274ac5ad34ab5a678a2d4dad69975ad3268c7a4619534fa12af4235c171351c481bc858e39368ceb53790a541dd3e670e6dbc84bb790933b552316c9ab92942c11822e5b904daec0a2d56136ba526d73e3b4b64dae609b5c995de91201b1a5e0945de8b638e97c87176c4ede561c5da538bb3e568b6717660e2ec99ff2912ee71a8949543754ee0b5a6c493a562d69a55ad33c516a6d6b4cbad6993463d230ca9a7d09437091ae0b8a6c36445dcec7761a8bb9d297739f2ebb365dce60bb9c9aa428930a8f38c4aa0288c862633625016ac98cd293199f1d25b2633304c664cac148fe526972251a92458bb148633edb16e2702e7358eb3e95d67cf9abb9b759f30eb3e4d68dc8d1926a7ea510ca408722e8422ae5967ab12f215659ea94b3d4f9122d967a982cf52665424494ac69b32515222d8b7e32725).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part136 {v : V} (h : Model v) (hb : inBox v box136) : False := by
  refine check_ok h [] ?_ box136 cert136 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box137 : Box := packedBox 88301706481390658558018240906722730000000088301726500002500000 101662208404640840464036481808016330155565101662228000002600000
private def cert137 : Tree := (parseTree 62 0x16060bc5a0c53684a1c3ebc37683168265c221c18201564318bf94b4928e92430fd70dc30c43098b050381505bb53bf44b892bb66115f44b2f44afc772df44abf44a9cfba88a227119a50a1a47b828daa17266bff0125fb1237553a80caa3cc8497e7cbc24d925f9824bf26ba225cf63cc112b9c0b0049259882758fbb35904ea4209d3c67ab6413a608274991f491a924d2624a2e148b1513e8c598761798d97d4ca836691661cf9a399b598730b30e4cffc488d1271b9250a9243e02e855b4c5925ab1295d56496a9092d4f8e62d925a9824b526584247cb134c1128f8144a10b050d1f38b4798b614c792908fb70f400e478c47898a088b050301594ca440df1b8fb9b5df1b25f1aff3fac5f1a9fb9a8df1a6914a5179a450a0edd606).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part137 {v : V} (h : Model v) (hb : inBox v box137) : False := by
  refine check_ok h [] ?_ box137 cert137 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box138 : Box := packedBox 88301706481390648139018240905344220000000101662226500002500000 115022808404640840464036481806680270155565115022828000002600000
private def cert138 : Tree := (parseTree 62 0x8730702e052dcd24741bcd18cd130e0a0208907b9b471170d86cc56c7606fedbec6d8ad8e9528ecf13929b56c730ad8e4d09c48c61a69f4255202e2a580411a91b13c196076deadc4ed2b89d9e319b36e2765dc4ec9b0cb91cbb4d53f4a11045c152dcee56c7606fedbec6d8ad8e9528ecf13929b56c730ad8e4d09c48c61a69f4255202e274ac4037a4b0626696f494b2b0beb9327962e4db7a4976f49266fea44b6bc72a6a558187f334576b05986d31475915da95db5cf1f559b8aed2f15da4da9848f03a6b20a5083a2e09953e47db2b054fb59f6ca97ed94f44589bfb652ff6ca4ef87c8a6426c792515a2459180f12ad73b1af66d31b6a5ae748671a78be9cdad73985ae7265fbe44d3534da92877517084fa3c6854d8256eaca1534b42a67930ecdd0a998a153270afe474ed35ba52a44205fd1701cec12dc4c587d536a7fb63898a438f73c5a4a6dc4c4c38989345a12242a6356c928999214417457560b1296b6dae4886c3d1da560948e45212219f2be936488660910c98cea894b78f2bc4ae402c00ca1666ebb605fd6b1baed2b75d9f364936dd7661baec9acd5917594c4724a23a48d505c0a4d42b246563f6cd648ca909194f23ead9232982465264caa469053499528c1922c522593074f180d94cf12cc0f320e4f0bcf09a4888805484516c374ba789b08a2d2fddafa2dae114597228b27e34a32fa9a47e942e2902a48a35285c99e0b406d12c48f5549b44a536893e5c7670da24c1b449353351e0a4f41d4ad402b00306467bd16042c6b1f7bd2bef79f373938fbde61f7bc9ac4d91da24c5984a1ff48b405c0a5fe4b27d363bfcd64fa6909f4cf26eae13e99827d3264b6e46ce134a7d28bc122c55d2730d3b589298ab34ed4869da799dd70d3b4c1a7693321f23dd29a6f8942288a292858295435c56994881054e606c5a2253124a3c486e3c92374e314e26aa22461a1e1582c3db06366e7086c587b4b288be606a789934dac3d98587b2673ee4656d30fa12b3c2354e06689a38d812e2ab2b8f4a7aaa91a38cf9a159b68e330d1c64d42848a7726200a50f2a46058bcb59fc1b09c26e1836a3f834bd5cbf58ab67f0660fe0c9911891c234c35b4a88088d02d4d7e9402709624702ac9c25213849e4085b2709304e124ca8848e162695a2518e2458b092d64019b0ccd6ea316c80334a85827e14d78b8fcdc01997803324a7f644afdc62d4a509624688916642bcdb1362b5799eca7bfa915e6cf7e6adabcd98579b26a04247c15311d12ac5649eb8f8ed8323b71a02abd406523bb48508678f8ecb9f1d934093227c7630559286592300e02b1ced1982e169a94d1929b0dd18c51899f08a086890501815821666af6e389351abedc64edc5fedc58edc5326a3235b89a47c946609142bc8e1848dec4bd7559237a4246f3e48de6091bc997ae91e40de0e4c2bf4ae202b15721ae154260605c1255424a963e6a3742314226aa227c18221404100605a53291037b2e3eced77b2c97b2bf7b2b17b2a7ecea37b29a44e945e891429d861847bec4ba855ab929197a423df3e47be608f7c9975091ed34c2b54ae202b141f8ce147c197402).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part138 {v : V} (h : Model v) (hb : inBox v box138) : False := by
  refine check_ok h [] ?_ box138 cert138 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box139 : Box := packedBox 88301706481390648139018240906680270000000101662226500002500000 115022808404640840464036481808016330155565115022828000002600000
private def cert139 : Tree := (parseTree 62 0x79307b2d0329bc241f20781bbc18bc13190e0c0a0102b2c4c1bcb67094a090846f1060584dbc462430402a8c8970c896ea016a28869b2d6515c6496761c8958c8953c894c2474a08081a142d4e0d2002af96055f2b8892d522b34957ca5203b4255f260abe49957c8c3e84a03082b342c53457222f71605ee2b8977552653497b8a52395405ee260bdc4997b88c4504a03082b442c089a94a4f3d605742b8555b13cf528b92fa79e984f3d265c96453cf461a6250b045815be03917bb12d755645ee908bdcf117b9822f7265aea46c9530a2528ea9232c0ac4f438b089dd89666ab227749ea8be3cebc44ee6089dc9966691de24c2cb4a11442b13cc48e288f60511eb8a23d49447a5f3561288f2e74298bc159011232e8a9e74f31cf8d0070d006ed00694dc65824649c061d0058d0052d004c2314a1b0807051b742d4ceab802af96055f2b9e7dab775a4abe52901da12af93055f24cabe461f425178295821628a4d8117b8b02f715d0d4d5e9cd25ee2948e55017b8982f71265ee23114128d014a950b0198e9a88cdd8919bae233752455e934d1848cdcc328a652050b122c90ea55892).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part139 {v : V} (h : Model v) (hb : inBox v box139) : False := by
  exact check_ok h [] (by simp) box139 cert139 hb (by decide +kernel) (by decide +kernel)

private def box140 : Box := packedBox 88301706481390667081018240905429140155565088301726500002500000 101662208404640840464034889406722730310780101662228000002600000
private def cert140 : Tree := (parseTree 62 0x44cda384b644339b1a43d590ce69619ccf433997867325487a4619cc61f42517c241fca2da6a73901256b02ccb58495a9492b4f925698c4e53608522ccb22495a30b1928c2516c7233811085d8a85dac42174a842e79085cba10b9250bb22842e30f812a4707eb4219cd8d21eac86734b0ce67a19ccbc33992a43d230ce630fa128be120fe516d4da3c8b259c4c19582cedac498f4a931e79263cba4c79359db22931e30741287cd208b5170178df9c843589638b05ea7589afa9535f4fa6be984d7d24bd4e4535f460fa25153a412522e03623f592fdb12e65564bf69497ecf12fd9825fb245cca4497ec6145a51a72450bd62a61b6db14303566db694db6cf1b6d9736db24860644db6c6167253482d0bd1bd721).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part140 {v : V} (h : Model v) (hb : inBox v box140) : False := by
  exact check_ok h [] (by simp) box140 cert140 hb (by decide +kernel) (by decide +kernel)

private def box141 : Box := packedBox 88301706481390667081018240906722730155565088301726500002500000 101662208404640840464034889408016330310780101662228000002600000
private def cert141 : Tree := (parseTree 62 0x2b0c3d8b5e0951492f462f44c3c29ca6301c2da6256a1e5e1ba618a6135e110f0a90bb1c0726fb63c62d85b5a949becf26c2e137d9726fb244c2a46c0d3092128679205f9146810b5321c980f0dd829d4ac405b4a80b679016cba0ca99c149253a92280b63049d28891208091701d0561daa5c4d9fd82c14ac43d14a87a27ca7e4c676aba1e89258292287a2305fd28a2520879174211822f88dc493055f11b2711af711ac711a9126091e234c2144a30048a156da0c34af6288f6acd2bd21a579e34af2e695e4911ec89a578c2304a1bb45a1520e0e2c3e4da3ceb81e36611d2b1cf66c23a54a474a790a1708e94b91d292223d234c89a482943ce903108a34e85a9ac32c040b2c0a21d6102ca520593e40b262b694d54948a21c8902c8c2a84a2ee45b1b54fe4410960a2fab115652a0849e41092e50ca4f1494945f48a0848c1694a218481f745c06b01c76f171363560aaa2b1105d2a20b9f32a531172ae882e4955448a20b8c1924a27a4820f45d07a07abe6271240d57cc4c9cc4bdcc4b1cc4a4481a479893087928bf12285a252b0d69d8a19cab35a74a6b4e78d69cb9ad3924339226b4e30af9299c16858e14b8cd3291026adac115cd61ab6a5356d3c6ada5cd5b49a2b991356d1930142d49024e8b7207812f4ace769ac1345d6195ca544a643b4d3e769a60ed349268b913b4d19ec143e69032a8b1207a1544dd7c4ae24992af895938957b895638954c93248f12a690a25180a450a358960e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part141 {v : V} (h : Model v) (hb : inBox v box141) : False := by
  exact check_ok h [] (by simp) box141 cert141 hb (by decide +kernel) (by decide +kernel)

private def box142 : Box := packedBox 88301706481390648139018240905344220155565101662226500002500000 115022808404640840464032527406680270274459115022828000002600000
private def cert142 : Tree := (parseTree 62 0xfa1b444c5160635aba325b197d52bc1af32fa9865f524867e4597d461f42542046202e2a0cd9116b9b06b16d38dd587d02949b54f1f40973e8126865244fa0460ae250cfa40b822e02bfb63a92ab031ad5d192d8cbea95e0d7997d4c32fa92433f23742987d0950810ec0b89bfdac096b2c182ad625aca54b593e1c3896b25d2d6493063911464a3054818145b06a910b6e1b6044d6b9845a5f0a529ff89f28bf38f8525df0a491f839134dd18c02945810020ba24292d0bb4ec32fdb52e7d64a032a593a4308d3cbb4e5d769c92f9e915da71832a9444a91840d8d8aacf6c3731b4fadd62b3da425ab3cacf65d59ec929f791567b182ec94388907368b840c3ee2adc2c1befd62b70a456e13cadc2615b84937df9156e1184d094a60905608b62cf5658c99ec0bc7d7219eac88094a6b267a2024bc40492725d22498952331eadaadc2c1befd62b70a456e13cadc25d5b84937df9156e1184d094290905608b62cf565cd20e1bd4dc4ef6a49ded2a4eb02e9ae13bd97277b255615d0114310f05eb48bdb86e5708488b6166adcf96d2943694883cfe6e2e250d984a1b26411a4785130fa12ad45d3188bcd580b5b72528ac40694a76ae7901a4ba034924d272280d23045d288a520741170170439d222d859ab73e5b4a50da5220f3f9b8b8943661286c9904691e144c3e84ab4da4360411160bc6eb12cc52a5989f4e65841652e96624978dc88aa2517aa40fda2d8365955b8f7b0d526e41d6c71ef4a84aa7c844ce38f79771ef2487e244db5c62eaa53182e08d96b4285db13356e2ca758541aad42ed2a2a29e50bb2ea1764974748a85d8c15d4a2a948c21330e54635627dedc8c7ead18d529c139e46352e8c6a4938748a31a8c1304a2474836645c2132491328d627eaeacca35219469e328d2e651a48fd5c899468c20c4a4014814145b16e4aec328d627eaeacca35219469e328d2e651a48fd5c899468c20c4a190814145b16e4aee4b4ca440fe3b81df5ac221b4ac46c85cc278b984b9730933beb225cc2304d523a8144350f01ecc21c9f2d82174acadc65f0a6433cb3e679660cf2c921749118048ca0513c43b092272b3107627eaaacc41d218839e31072e620e48fd54898838c1f84a3ff4813b45b1459b6c3107627eaaacc41d218839e31072e620e48fd54898838c1f84a170813b45b1459b6e247d0de2368ab03a1d5a4dfab1b4552990afb68a986d1524a75e45b45461f425085a45aa9cfb1368ab03a1d5a4dfab1b4552990afb68a986d1524a75e4670530fa12842d22d3c7e60142b58157eade6a6c50ad4a4a2bea15a6142b499ef39150ad185c8958c11609d4fcf3edac0c5356bc04ab9f6d4a906a7a7db4c4fb6929df5227f4946c29140ddb0d6066f1786881ada58556066f17294fe9e03378b600cde2d2028c97440cde2ccf3e4a65a48b17936cc0226f3c22f756b755ac0226f39780d7de704c4cdb970226f34b69048811379992b49455291827968508c32c16c856230ca543d5f3d9f3c8c325d186492d90914619187489543610aa00a607780170b9dba5feac14c0ee55e25e05303b6014c0ed203dd434414c0ecc2d3314ad69163c4ba23a53ec1a5556abbaacd29f4b844bca28e620564be94f92a87b23a53e31c212882d2307df2a940cde2f0d1035b4b0aac0cde2e529fd3c066f16c019bc5a405192e8a9b28cf3e4a27248b17934ee530d8ac0f54d77ad364362a5c985f86c5310d8a4d701c8d35262c7a53f84594ca44098f4b05c16c355f5663d294c7a4f18f49731e92681c244c7a4626050b6246a81e04043a39cffb04b6556668294d7d90e7fcf9cff9839ff2496ca44e7fc63c050f6a47501e04c3c45fe4389484abfc864fc85efc858fc852290923f9098430946489142b44c185e82c4f5bd597a0a52f413c5e825cbd0491eb7912f411858a95229f4e5c48f832e82e61607896b1e6997e5990b984f1730972e6126789644b9846081a41682887a1e042246399e5b0435558f84a65a690cf2cf99e59833cb2486aa44cf2c60a4a4190289fa1e04e510597f7b13e4f565fde90bfbcf17f7972fef247c9e44bfbc60f7a51fba409922d8a0a15617f7b13e4f565fde90bfbcf17f7972fef247c9e44bfbc60f7a5078409922d8a0a15712).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part142 {v : V} (h : Model v) (hb : inBox v box142) : False := by
  exact check_ok h [] (by simp) box142 cert142 hb (by decide +kernel) (by decide +kernel)

private def box143 : Box := packedBox 88301706481390648139018240906680270155565101662226500002500000 115022808404640840464032527408016330274459115022828000002600000
private def cert143 : Tree := (parseTree 62 0xfa1bc4561f606d76b89ca53d2d2c53b2348fb04c986099246cde45ac130fa12ad3bdc680f5ad815edae1f293f874addec8a83e9aca613594995ce914d65186429560a1b24f8372c1d9fd752cb4e0dca46d260c1b93183724987348e0dc8c7314a10a42b2019105de9d60f54ab8ea5b37a7529ff2fef4e98de9d2503ee477a7464a1251d0458bc81d41a28b034515c68a2a4915d2bfe32139ea034513068a248d144622da5155a15835e46534f6b0f416e438759274caaef290d21cfb4f69869ed24c41244a31287ad22c21a0fad32a581b5dae27294f4b4b14ec8d23ec13261826491b37916099187d0956aa2340509bac10c45749eb6426ea47c15f84dd3109ba49562c8c26e8c5fa4a27d48b162122caf5960ec66b8849b3513d295dafea2798d44f24f4ae47513c645ea51d12158c50676e855b069535dd06d9a156930b57f42acc685592865923a1563258d288ed0ac5493c3910e581d23ae2d5b5288729487150a21c98443924ceca2348955a1142e09cdfc706c22ca57613b4f1c1a480260e38331c70649cb748c2a264392509c2158e1aa18b1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part143 {v : V} (h : Model v) (hb : inBox v box143) : False := by
  exact check_ok h [] (by simp) box143 cert143 hb (by decide +kernel) (by decide +kernel)

private def box144 : Box := packedBox 88301706481390840464000000005344220021243088301726571672522416 115022808392471032789018240908016330156486101662228000002600000
private def cert144 : Tree := (parseTree 62 0x210c210a60890bc7d547ab06e1062104c5c280814340ac).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part144 {v : V} (h : Model v) (hb : inBox v box144) : False := by
  exact check_ok h [] (by simp) box144 cert144 hb (by decide +kernel) (by decide +kernel)

private def box145 : Box := packedBox 88301706481390840464000000005344220021243101662226571672522416 115022808392471032789018240908016330156486115022828000002600000
private def cert145 : Tree := (parseTree 62 0x10e60ec5306490e3d4c370e310e2614222a141a054648b8648b4e48b2648af648ae648ac648a9cb6a7115a509828dea15a6fd6601169b022d35245a6908b4cf16a39b22d33045a64cb51c7180250d02934a15814f07317cab02b33525f2a90be54f16d69c2f95305f2a4c4f544816471f4250b8298d2162980bb11f42108b5602491).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part145 {v : V} (h : Model v) (hb : inBox v box145) : False := by
  exact check_ok h [] (by simp) box145 cert145 hb (by decide +kernel) (by decide +kernel)

private def box146 : Box := packedBox 88301706481390840464000000005344220156486088301726500002500000 115022808392471032789018240908016330312972101662228000002600000
private def cert146 : Tree := (parseTree 62 0xdcbd89607b05a1752c67a918cf4f2fa19c633d30c67a4ca59450de47413253d02a7721685c6322617c497c3cd8397c26d822041a24140408040561798ba981e168494d2129b0f9e8dd20c5209ac089c060805607158fb11d5b18db6a21134a29ac847567b7b9708eacc11d5935135168b4e2b14a220513742d4ca1080d4b70229159a96ca66cbf42abda96b1a96a645224752d308412895d178c1306df3f9092ad8f4c351d232f58b212559f2b713649566092ac990ea894178f3174a17842c052ce062b15626116acac552158a9e21c5b2b1530562a4ccf24891cf8d3404a150451d142c159ddce701561666d8bc3a963f1909c7dbf14f1ace9c701530e02a4d300c8c90a6246a54582e826ba2596b531012ab525b51e651c3218b5136411130a02040202b29948812413625dcaac904d212099f24133048264cbb94892098d30a4ae60518a42b144fc6e0c518bda1f42208f832e69f42288f832e88a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part146 {v : V} (h : Model v) (hb : inBox v box146) : False := by
  refine check_ok h [] ?_ box146 cert146 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box147 : Box := packedBox 88301706481390840464000000005344220156486101662226500002500000 115022808392471032789018240908016330312972115022828000002600000
private def cert147 : Tree := (parseTree 62 0x37983d94b312428f408e428c42898308ae070a85010287016046ada366b6416b6b07446d2776a2d6d493b8bd0a4b85ada60b5b49db8a8c1326142250b221626e9da02392b02c1d5ae6ed88e4a90dd1851c94c239293305f228e4a30969286c0ac21ae31c93158172badd786a3a16924c549eeec2e48c0498a6093149dd0892628c33c4a25342d00ef5ca325f604752b0fb1d21f639ecfd5b3ec7307d8e48de94888825482852d592ecb03133564bb2909764f12ec9825d9266266449764617fa50e2a150a9332733c0b023635a630d83d0d6cf0294a39cf91829b67812ecf0249009c894c68c4e14a41142d1e6ca2d67816046c6b4c61b07a1ad9e05294739f230536cf025d9e049201391298d189c2945205a23cb05074fa1b844407613b2dcab0d4880e908354f5b8ae220398440727fe2a3b24987d094366858a1d8d4456bac191db8da1a8ad75253baf3a5ae15ae982b5d27454a314c984fa942d68589bd2a00608ec0f1fd61823a430473c608e60c11c99e3f913047187a49448285436f48609ba2c6051b9029b13745218799ebc45c4dd12e9ba248bf1c891e28d4234a38742c22c77455789605382b9f39b15e25233b2f2bc49857892672ba455e2461e5a57a01584a62239864b02e4d5c5662a8c325210f9a130c93061924c63d44c3246225a5182a1580386651f63b032b3587d8e90fb1cf31aae1f63983ec7247e3a44a264608825502c2205935eb1308b564d7a909af4f135e9826bd266116449af46188a50e7a150b61f17328ab0e4d6e9c2a65154a63f27f851719454bb28a92378b22658a31521291f90b079c80b5bb1c55ced8726b74e15328aa531f93fc28b8ca2a5d945491bc59132c518a90952c05a23c00d0a699488125d9626266ac9765212ec9e25d9304bb24cc4cc892ec8c2ff4a1c542a13cd42e0c7c19741f42108b5602486).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part147 {v : V} (h : Model v) (hb : inBox v box147) : False := by
  refine check_ok h [] ?_ box147 cert147 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box148 : Box := packedBox 88301706481390840464018240905344220000000088301726500002500000 114076608392471032789036481808016330154145101662228000002600000
private def cert148 : Tree := (parseTree 62 0x43184314bc92430f570dc30c43098b0501028601513a633a4b323ce6373a313a26b222201504998a71535129492498f3a8e498c498993088b0500828401614d4ed099e5b1c876a33cb4a679678a0ace19e59833cb26f1ca27d094286854a268d444666c61d9a9c59a48ccd211999f2b71364666608ccc9894a894d38f2f74a020512f42d0070a662413625dcaac904d212099f24133048264cbb94892098d30a4a490513642b140d48e1c518bda1f42208f832e69f42288f832e88a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part148 {v : V} (h : Model v) (hb : inBox v box148) : False := by
  refine check_ok h [] ?_ box148 cert148 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box149 : Box := packedBox 88301706481390840464018240905344220000000101662226500002500000 114076608392471032789036481808016330154145115022828000002600000
private def cert149 : Tree := (parseTree 62 0xfa17049530272cb624701b68184e17b6137d11100e0c0aa1adb48f011749bb199796e5050ecb904637ede33ff5f71adb48d86b6d234d15cfdd10e83473025d33cade342c2994881206160dd2d5140caf20c840c27b09d708184b90309353e515154e23a4a1ae42c4c573200c7b859c1030b06e96a3fe65c326420613d84eb840c25c81849a9f28a8aa711d250d721626285d01f42108b560248a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part149 {v : V} (h : Model v) (hb : inBox v box149) : False := by
  exact check_ok h [] (by simp) box149 cert149 hb (by decide +kernel) (by decide +kernel)

private def box150 : Box := packedBox 88301706481390840464018240905344220154145088301726500002500000 109859008392471010767034233608016330307923101662228000002600000
private def cert150 : Tree := (parseTree 62 0x2c8c304900879b4730463044db444083040280810080acad30232c6e253f241e1e531cad18ad1375111c0c0e0a0205c198c504c0b0b29c94ac7924729c629c4dd44490343c2808170a652204b98581e25ac24ef4a972c85cc278b984b9730933c4b225cc235ec1491d0ec254911ccf2d821aaac33cb48679678cf2cc19e59243552267963228148990e829555ac8f3d895afac23cf4a479e7ac4708f3cb91e7922cc12242ca308511287a996b4ee158a6b0ab3b8548770a78ee14b9dc2924d6122770a309e52840916852be63891462f68558ac0f76d617caa52f953c5f2a60be5491eed91b50512e4390a6536b228362539eb08a0d291419eaa1c22832e450648ac8c890178c22544a1ea9d8d2e91627912acba4527b2af1748972e9124791244ba44614525111228e0a1589e76e71f42288f832e892).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part150 {v : V} (h : Model v) (hb : inBox v box150) : False := by
  exact check_ok h [] (by simp) box150 cert150 hb (by decide +kernel) (by decide +kernel)

private def box151 : Box := packedBox 88301706481390840464018240905344220154145101662226500002500000 109859008392471010767034233608016330307923115022828000002600000
private def cert151 : Tree := (parseTree 62 0x8d30642caf24481baf17af129c11060a80fa1744e823617836b3a08d216ce9ce8232fd0464ba6dc89f42542991a217411b0bc1b59d04694b674e741197e82325d36e44fa12a13d4ad016c6d824e9ac5b1b491e6b8b6365d6c6c92ddc913b1f18310952096f18e967ec0f3e56259fa44b3f3cec8b8967e5d2cfc925e0916794f1444aa05939cb78d960c3dab1e36525efae3c6c9778d924f35a4539ac6104a548f853e2b904b05c6958e41295c824f59a2e390497720924e5a245280460f5a550cd4b0681712be004ac9f601712bc89112700b895d702e257480b9d7d1ef8f18c6c95233253dd6542c0cea565950a4b2a13c98d672ca84bd95092801322542a31ba92a859f81a3a08d8011933d9d04691f51d0112ae741197e823240475f68c0b44b74e925b0020effb3492d2e92597d24b24041dfe89c52538dca18801846de1bb52b00c236e475a3380611b6b81846da4054d368b44a540dd2068ada652204c97d820bdac325f4baa2c064be5cc97c920bd91325f18600bb20740f8cbce71a6c1135d61c69a438d33c230b871a65ce34c9238391f503908e6f6b4c7960b946b131e52a63c9e1795c4c792e98f2497e548c0f1c406aa44b06de356a912915224f2a4497548924dbc6445b12ac01644f77ab8a97589034ab2a5d489dab854ba5ca90c8e47a6142a2c10b97a89f42108b560249a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part151 {v : V} (h : Model v) (hb : inBox v box151) : False := by
  exact check_ok h [] (by simp) box151 cert151 hb (by decide +kernel) (by decide +kernel)

private def box152 : Box := packedBox 88301708392470840464000366405344220000000088301726500002506339 107044909918921032789018240908016330156486101662228000002600000
private def cert152 : Tree := (parseTree 62 0x366da46ab645c9834168214dc92440ddc8c5c89880541acae30a61bd4d3bd4c9bd4bfbd4b9bd4b1bd4a74de9c526945a102aa8589a1b101f415f411f40a3e888836d3749e60e13bedbe60d3e60ca48ec13beb7e60b1e60a648e9f901439c91a6088a05a3b5cd5e5aaac4b555496aaa42d553e5aaa70b554c16aa933e84a197429520754220df6241bea4837d2106f9f2abb3641be60837c9955d8f2d54a12742a01bce2626312093605576b4837d4906fa42abb4041be60837c9906f8d2d54a2d0414d42c01ac86a32518bda37fb88de3845db4c5db245dafc5dae45dac45da9b46a710d254c8440828e7216a656cc05bdb83bab6dbdb4dbdb28dab03bcaddbdabdbda90de27b805112a408122378168f08287a8a38b4ab85d4b4dd4b25d4aff94addd4ac5d4a9794a797ea57d847502963a168010fe35e7b87ad36de7b4de7b27ad305e7abde7a9de7a697a25758475828f82161a16802beb51f42288f832e89f42208f832e69a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part152 {v : V} (h : Model v) (hb : inBox v box152) : False := by
  exact check_ok h [] (by simp) box152 cert152 hb (by decide +kernel) (by decide +kernel)

private def box153 : Box := packedBox 88301708392470840464000366405344220000000101662226500002506339 107044909918921032789018240908016330156486115022828000002600000
private def cert153 : Tree := (parseTree 62 0xc0c04a9b684a4c8939462d4304828380a0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part153 {v : V} (h : Model v) (hb : inBox v box153) : False := by
  exact check_ok h [] (by simp) box153 cert153 hb (by decide +kernel) (by decide +kernel)

private def box154 : Box := packedBox 88301708392470840464000000005344220156486088301726500002500000 101899609607621032789018240908016330312972101662228000002600000
private def cert154 : Tree := (parseTree 62 0xf8b68f02e0b8d994a61145b4a48a04298374a314a263e181c140209450181c171314d0121e8f990e500c5009a188a30608850101614ca44090b5b02b715bff2d242d690adc5010b598216b2642d634b412930104750ac039bf2831462f694a8e1350dd4a8d34a8cad22c358394a8af24c983da9021c8943a9a15e4266c484cd71099a996864c736121333042664884cc648050b1a2d0f80fa89f42208f832e68e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part154 {v : V} (h : Model v) (hb : inBox v box154) : False := by
  exact check_ok h [] (by simp) box154 cert154 hb (by decide +kernel) (by decide +kernel)

private def box155 : Box := packedBox 88301708392470840464000000005344220156486101662226500002500000 101899609607621032789018240908016330312972115022828000002600000
private def cert155 : Tree := (parseTree 62 0xfa1b84).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part155 {v : V} (h : Model v) (hb : inBox v box155) : False := by
  exact check_ok h [] (by simp) box155 cert155 hb (by decide +kernel) (by decide +kernel)

private def box156 : Box := packedBox 88301708392470840464018240905344220000000088301726500002500000 101777009473911032789036481808016330154251101662228000002600000
private def cert156 : Tree := (parseTree 62 0x35adc476b84581825168414d812168f4d8dd80c5809880549386240533849383cca39382f38268a222015253503e2450e25efac09cbd499e5a433cb3c5c9e70cf2cc19e593390512ad11a7d094286858a25afc44846c36ada4908d212119e2efb36484660908c9977d8f2ba4ae102a00d3ca614518bda1f42288f832e89f42208f832e68a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part156 {v : V} (h : Model v) (hb : inBox v box156) : False := by
  refine check_ok h [] ?_ box156 cert156 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box157 : Box := packedBox 88301708392470840464018240905344220000000101662226500002500000 101777009473911032789036481808016330154251115022828000002600000
private def cert157 : Tree := (parseTree 62 0x19cc360ba90920484a86fe0616430242a0).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part157 {v : V} (h : Model v) (hb : inBox v box157) : False := by
  refine check_ok h [] ?_ box157 cert157 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box158 : Box := packedBox 88301708392470840464018240905344220154251088301726500002500000 101775909499430981148030057406680270266258109999028000002600000
private def cert158 : Tree := (parseTree 62 0x268c1ccb68891cc6f2c632c4c8844382a0a430222e1029a424501e411ca418a4135211310c0f0ab29b4421a66701926ea6669a66657a75e8d45ca6657a665250d4f1f848d704b1cfc20f3bed60975ab0efb521df69e3bed2e77da4d2eb48b862696ea8ce50a1b8481d8457303d07f57073b47604fe6b08b9d59da3a43b473e768e60ed1c9256c913b4719f614410903748abc07a11dc7d64242c6ec5b884854c05321f330a6fae109097212125014991e142828b63e19222490ec185db3149ac921d292439e20e5c24872e490e48a3bc8f55260eba258ef1476aa12b078a6e24869b62552b948738678879ce2a129754252658d2471a530fa128a42354578289141d8ab95ab450748530aebd8a4ae5645141c612050d624490bc6029e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part158 {v : V} (h : Model v) (hb : inBox v box158) : False := by
  refine check_ok h [] ?_ box158 cert158 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm

private def box159 : Box := packedBox 88301706481390648139000000005344220000000088301725000002500000 141743910327891032789036481810688440312972141743928000002600000
private def cert159 : Tree := (parseTree 62 0x114611c5b824874438230da2314182014061012054680386013755c34b0ab2b75b240230e802c680290a528e8026118a51e840dba16a7165301730b02ad75c4c7aa6b659715d9393184b984c17309224d512e61187d094da1061e85aa6c3ac4f09ec0d79571039ac784f49a00be9a1260ad14bab2b915e7b18ade945f09080e8584e3380b2dee05b5ab8b6b5496d6a52243425b5a61cf933542a88224650ab3cfeb581260ae9526c4f5b4af0cbe9eb65cdd948986c8c2cf4a2cf42a1b4d78d513b606576b926db1835522042fb06a9860d52477e24583546220250c2a413e2160154f8399b6b039115c7222a5eb594a6dd21566a1391130722248e4446267251e041e221604406b51b40b036815c6d02a4da0521529a1ba1e36813114899fc1523ff066284fa1b84285d6162cdd07ccb7e0c80c3e50ba60a174958b28d67261292565840cb216276aff021f6b0254f5dbc0ca505a902c7d0fb4c21f692254f2248be30fa12855920aad0b1421300a5b1582251aefba6c2a174ad95a933f17e5b14c320a917dbd18e7694658908f685849c2b0b959ec1714d71527accacf4a45de7f2b3cc435091a92319374944a09043e85623fee51fde2c1bded71facabfef148687a7ffbc4c7f7892aed322c99a332712a1e122f750b06035527fbc5837bdae3f5957fde290d0f4fff7898fef1255da6459334664e25248243faa160a188276567b05c535c549eb32b3d291779fcacf310d4246a48c64dd2531c24303a158d1f737ff78b06f7b5c7eb2affbc521a1e9ffef1315da647fbc4664e2543c243faa158a189166567b05c535c549eb32b3d291779fcacf310d4246a48c64dd2512824303a158d1f736b5dab031095d678d9e12ca9b46925197daed4c35da92478122d76a314a92891120cd10b40521b9cecb581b3fae30cb53e08cbd26c84fda84ecb4c1d96922da513b2d189f89506107d085a13652d544eac0d34572866aca2754a84da7e89d4c513a92859d2344ea32635296bd21a5d0b07174e4009fcdf0a4ef5d78cd604fe6f24ecaf813f9bb178f647b9ac66db25271a43f12159125458b5a2bccc6155c1ec9b9b79a4ad5956819148d86155621554b4c461553059d289c2046508a050393527308fa10846fbcb34fa120fa10886fbcb3cfa108461db0a6d7dc6d7dbad7da53359222186d7d5de830382867514380a89eeb344b0d9b691aad9050aec3345b7601a4c41d20eb2fe69ad985b982817310726c72a23a49859094400a24085c9dcdf4089bec0900d692f7a944df48528be48126d11b4c1c0ba26f938be5128f4c3e84ab70519542e54d41c22d6d6066a6b499e54b6eaa49845f332136dbaa5db7549142a919b04c5424a2014554242d19d634d65fb60a56eb603154c062a48c96054af36ec9a614f15e03149d44272fa250e3a160b4dd77acd5b033535a4cf2a5b75524c22f99909b6dd52edbaa48a1548cd8262a12506828ad2168d47eb4738381414ac26d7484dae78bad6c9b5cc136b932ca723c82986ac947b2907ba8abda85a3fbed5205327f85694adb1c15205327f26912f55dc9b02993f600968ed3fc252578923cd0984a8629f650b478cf6965f7d82aebad6a4f532fbe91575cdc89c98352579139266a4a59c0a300e943928a63685a39ccca28576c1cd5b4f16d4a15da429393c89726d0aecc1bcf9358e521cd5136dd1c9ce9426105a085c09b82cc5dbec0c3956924b49f83a4bbd6039e730520ae7e0e4c842c89f838c23e4a07053402d06d1f473751608386b4ff3549fe6a4348b4112eb6753a60a615cff34990b38c4e24a60052d142d05b07aa4d41606d0d29a8290c917d1be4f1e4e9b4d41309a824c9f448f7fa7167251801604281e5b11c16f2275d2098bd838cb7408b4cc832cc3b231d2fb84ae131798262f26c24a2cae9853494d210c80a29c847a78d2301caeb0aaa6ec1e69e5e65e506495a5fa925c395d3072ba4e4794661930fa12a78225c147d908f5160482cc6f6086beb930fd4e637a4525f3c9eee7331bcc66379346952278ea3366128e692086515aad0b8576bfb3b3ad82df4ae752f53d9d6951984fad999ceceb31d9d64d07b48a3d58cfd34a26e457cc42d19107cddf79609802b958754efbca49155f43993cab7e737de4c6fbc934ba322883a33bcd2892d15d810b85763db90f1581617ae584952b092950757cb06ce2c249858492686098a2c942429043285830aec5eb0f6c3f65bbfeda4b51d2959aa4f865ffb15c587b2eb0f64be3d47f39313c52860204250b86bba6a0a0a5819971828ac3ae6520cd484ee27ca0a4c14149330b722505230fad292a521145159dd0b873173240a1d1f088f95d8aeaa40a1d1e44b733f03ee700a1d1d8023c774c95a4922bc9158271852c2285ed229390b8754369408b49f074015d7abaa408b49e4b525f2dc13cf4fa7008b49d8022d274cc48489c518c22c7145b88afe685c3a642e2e05ec37fdb979a54b817a43d773e986a71c0bcc3817934e551cf24e8c24af408bf054f542e0589566597b6061aeb9e8b14be529a0b23f0facbd98597b2663964565ec6269a5768475828e5a1703614e3a402b03f395c900aa5026529dbb21544a14675c4417303f0ae900a4ce04c6329a568029faa17035f6c52bebb0792c92a65458348afae7cbfc4e2beb9857d72661c645f0312f5286d1239c1470d0b820c06adcd1b8de2b98e0f12d94a4aa4ec8b98beb98aeb98a4f12a26809a51898220942a8902a88a390845b0807a6ff5f10fa220fa2110db87069f4240fa220fa2118db87078e1ad6e23b5c207728c5ed2905c06b1ba905a690595d517a25572905493113c7c5235412873f5bbc81758db5b7102ea9825643cf614c25c205d2e40ba49f69322c284ed16c7c3cfc4d86581f1dac30a6b3619486c3278d864b9b0c93444f226c323298285bd205e916b40f4208091cda8d81f6dac3126b36a3486d4678da8cc1b519244ff226d4632502857d205a9175c0f424b0f2c91cd8173367f1b59239a524733c3bcb8529e47bd13075d12477c4e351f6d8ad5dab47db48473e5d6aec8a3ed8c530a1f34882191ac534398de7c19716f5386f534ef532ef52f6f52e6f52bef529d38273c050daa44c8258e74bf7914cb12356e229952de0c9e2cb845325c8a649c8e274a8508622d0f87aa88a096a2ce995c370ba995a6995963917a625729954992d387a922e4128742923f9edc4eb5bb9eda4c9992b3d739ed5f9ed491bd3d10285291687cf1b44b98581b31ac2f46b2e61485cc25cb98499e25912e61198a11cc0a24c87612d45ce386b19cf832e2a3e709936ea3e69a3e6568361ab1ca3e57a3e529134c1f24810c44b1d51f4ff6371f636ef63698b964b8a61f6358f6352f634c850a15e45a1f18e9114318be7c1971278b89e5b845db4c5db245dafc5dae45dac45da9b46a710d254c843b828e7216a63e6305e5387a9b6de534de5327a9b05e52bde529de52697a25760476028f02162a16800e5050a098d18eff9c1b1db6ff9a6ff995a2d713c6eff95eff94a90289012043d12900b07914a3fa75c66c5b7a75a63490a21865396fa755fa75487693e442864516440b082ab8c45059112b7b6e0d68db7b6d37b6cacf0b89c377b6af7b6a5441448a9021889440583c92a9fc66e32d6dbc66d2224c84ecc3216b7c66afc66a43989f1a143448b1a0584178522285b15cf832e2257d607896b0b98521730972e6126789644b98467002891a1c84b2d3395b0b03ddb585f2a94be54f17ca982f95247bb646b8144f10e429ca02ca0b58177eac282d4a505a7848d70c50c892178c33051db4491ed89ed291763e44d6522e9142170a1548ddea614322b90c35e89214c4f3e0cb88104b442646dac5d81a53f1934e1708db4b91b6925d75156c4f530a1b745a22d03d129a9607896b0b985297309e2e612e5cc24cf12c897308cb10512643a0968867142588e7c19710210c3f3e0cb8a779c2779aa07d946f9927797e77972779627794dd993887d29b0147250b133e9800916d8122daaef76533764245b3e48b670916cc122d93da24e3e84ac70534a42c51171e2e8d70e8d6ae8d64e8d5f25d736458e63a354c975c7973253202900a158052fb30e098d18c1059112a08cce4f79397093969939659395c939526eb4e1e0920648d5041e02a1f71a8f0c1d86e518bda157cb037dd59224cb8d2c855f278abe4b957c9337dd2255f2339820a81443d0f02180d9cbe5581eedac72252eb1485f2a7cbe54c17ca923ddb2225c905c0a26a87613da69628330bca421143b336099eab0cae52a1eb21d999f3b333076664933d489d998cf40a1f248193458c03d0aa5bcbd657122d557acac9acabdacab033ea778ca445aa47595307c528c51206d5170516e4b0fa10c44246120fa11447c1974491f065c463f6c115bd61ab4a535693c6ad25cd5a49a2b79135691930142d49029c8b7407812f7f0e752ec130ad6180da553e643a973e752e60ea5c92615913a9719ce143d09030a8b3e07a156d656282b09ca317b4041183e52108a5a0b8f5135da0b25a0afda0ac5a0a9f5128da0a690625180240ed22d8a0c7e61f42188848c241f42288f832e88e3e0cb88104bf5a66826c10ec561a09a534133c68265cd04c9a1d89137e4d2d171926142c09023c8b7007a12fd6ce181b05ca317b4040981e52108a558b8ef3b5d58b2558afe85ac558a9ef3a8d58a68f92516d240e122d8a51d861f42188848c241f42288f832e88e3e0cb881016039efab9118ce0f54dd18cd518cca948c2238b918cb118ca6dac9a43494b6112c0a39c85a9add9416ece262ee1d1ad5d1acbd1abe4bae6fa3563a354c975c7973250a828b4a1600ad553139fb0224b5c4e7ea89cfd2d30b093d2e139f98273f27e929a7d095060a4e4858a40fa4524624236c0b2156911faa223f4a590a8088fcc111f93223f1a6d094de0a41885804792d45e4ec7f89b4bc9d49793a448661ec45b2f27305e4e4ca353c6652850d149c0b08c0b844b007d36e3d36ddd36d5d36cbd36b1d36a7d369a5d0942008529bcd9c05612c5391c0d34574af35110aa934d14a69a260d34499a688d4cd4aa1162a28aeb7146570f5069f5065f505f27d337ea0b1ea0a64fa63ca91284150ac0a7a518814d8b40b81599ae2d55525aaa9444570b554c16aa9329991a7d09424c856a720885c62e2674e05a92b58b5aacf5a48b5d296a4a022d73045ae4c8b5c6995a57d01601db405192fb131df5c64bea4c97d21274a1401c325f3064be4cc6046a43a5560458b0bdf61a49b0349354692694d24cf9a499c34933069264c9dbc729e255802d0ea533217eeb1d866d2fdd525fba9343572746cbf74c17ee931994a134450c02b220cd3142518bda464b83e2b7464b5464b2a67b08822e464ac464a9b812690d252d044b028e7216a6764e01054b0e706e20a9544152963c1847917082a4c105493d054d3e84aa8081184535a42d50f58228d5712c370b996ab9965b995ff135bb9958b9953f134f31a4acb08de052b542d005b3261ca71c3f70247f5bc12d5c12ca48fe83825638254f82534dfd2ad02042114c190b4042aaa8c2ecc185d931f44a1f44541b237042c131a31820b22254fa1204669883c319a620c0ac0c308902479a8730863084da84440280414080a8f567044b6cf5664f565e6745cf5657f5653abf513d0d34e4c18d4aa308a305cf0225b403d3bd2f88cb55838eb6196aa432d53d562b865aa5ccb54991ce91660d57b4c2914a10e4810f4515742e4db6c40620f60628d8c41e91883cf19719c620f30c41e4ce42c8943a6213a526041202860268437b65982db06696b305b4a60b67a95570c16cb982d92217d22a9698384942e0a3128827285a3c01cda5b92c0a645496e4a42dc93c57be70b724c16e4931285122671e78694760a41e858062368c6a7ec1018d643d329225a4353f3c6a7e5c9d9c9b76a9203191353f1a23694316904288ba0fb214eef0e113cd8ef0c8ef0bc6038ef0b0ef0a719ca2e4098274942b8902ea8a3d689a3611d489ae6c701db135cd26c8af7e0ae26b9974d73246f1e467bd34cd92840d209690b087309962db58122dac7a1657c2b4916da78ef7ce45b6978b6d24c06e47c09355d128429204b117446ce8a0e9e58a25359d3ca44d45ee0f5c3a792e74f24892cc89c4a68fc25169a28a9216105681895d7b12fa156575e90aebcf096ae15d7972baf2463f644f1137fb530c09288e914a190b45c4913b971c1891a7971979717aa91739715f97149201454593948288cd232813074b40bd8c99849971e14c992498c4989c9860c850384030280820901613a606c5c665340487a3c70394031402678227218241402080805a083b8904cb010b6e67b6c22a74bed4bcb02b8454e5c8a9c9e8428ba1a691ca50812409f228d7a11e9b8de014e634c6e1545c842d9614cb3a4bc704b9614af614a709aa29429a2d6954811960a224844fa80fa7730b1143bb12b1d5650ee90a1dcf0a92e678ac3a52b943b922dbf22474e34c89289bd14ab90b45e9ccbaf1dc6199c1575ba4ca8a16d2d302faf8ae142d97285b25574a32a29a44c94450883d685c3e5359a4a86c0950d492a1a425433c4a8670950cc12a193f6b4f3a04a6a0892052ba42c04e23667bc7095b6c7bc651c25f5fa5e7bc587bc5395b517bc4c14e4a15548175451ea44d1b39644424562d9adc6a2d8848a90a5a4f4eb2e2122974245244fd247ca534e112841120c8d0b48a0d414aabd893bcb0aeb6e12c6a52274a54827f06571489cba913922baf224be235181284815601384413120a5f581916ac297d4a970be401e78a5f4c14be93322d2252fa30e012844105fd0b06bfce40d9f58b8fb7190351b3ea4e3a5e9355c367d2e6cfa4b4cd469ad34a9d28c99149610b487f4d4549b4adee9b2e2ac6e08b6d9478cb478bc742b9478af478a6ff8a27349a2d2957a11a60a22e844fe807a71f0913cab8c3638368361002a520053cb5ab8400a5c80149e3f28ad0a691a25093a40a5a28da217266230023b38cb2b86edb4eedb26edafeedae6edac6eda95bc279aa2578047d02982a1681bf6833783843236378320be2faba2f3782c37829c3228b7826095a50a9a40b6228fba268d836f21346b12ad5564d1a909a34f6d8e7bbac1e7ab9346922c8b2246d634c45289a514ad10b45c444b8b053018a104a1f886a5f1e025facf60ab877ca2ae1def019207b82ae1deb8ab877a42c42e6887d9bd9a05e75e501350790059abe281936b85d98983409b2e2ac6e08b6d9478cb478bc742b9478af478a6ff8a27349a2d2957a11a60a22e844fe807a6f6931161fb0299952587e90d3d7c9684f15869c2c3f30587e4ee84489b479d9a53202911a1680ca20329eeb02bf6c53dd4878827ef3978adace29ee9853dd2661d24490930e41291420901742980cac9b6d8956fab26db484db67bb873c41611755c9b6c9165e9123751a6289447a8a50e85a2c6cc9c5a80c0ccb8d8a6789408910c7cf4728062804ce844c43448280c0b41c56e2235c20838d8e3a361071a520e33e6bab82e0b1e02ae41c64ff4546931349212854d205c5146810b938dbb81313d8f24b62627a54c4f3dcd6b8989e61313c99cb491bce4d3e84a0108b905c4f669227a45625b92b282b52bd229e2e3538f48a5de9149adfe9125d31ac849433e902508b8240dad0a122c7fedad4245228489eed15c509130a1224cf6648e9aa6a1b2519ea45882e0ba7bb638c5b12e9d56e31695c62cf14869c718b2ee3164d5ea4893428d6024a11a453102c1732b0e2d3d62a1cac0910d63f10a57e213e694271f884c3f109358e523df498b3c943fc917e0ba10553967d0ec7579a8fa1d29f439f2e53387d0e60fa1c9ce628d88a7a5ca5170409021600da1e31e3eb049275878fa94f1f4f1e3e973c7d26924e44f1f468cc250c1240eb22d8256e3392eab0290d584baa949754f8882e12ea9825d526565a4487cc616da5167a2d8f9ff122351b13e8f588d46951a8cfa962e23519846a32691d244cee46aaaa5600158f3fba8328eb14006b651d48ca3a78ceece328e97651d26777644d2934f052ac4208811708bacec569462f69e62e3c4ed8872d7e62cbe62bfe62afe62a4498246c813485d2863d20749147450b534ca902795c64ddb0b01ae795967957e7955e7954afdd45cfd3457528411204bd144bd08a2d03939ed608b73d89bb2ab2dcf485b9e78b73cc6df291bb2912dcf1a6bc94a0a905088a5108582a8ddd85b9ec4dd95596e7a42dcf3c5b9e636f948dd94896e78d35e4a11d482844528842c1546eeeed17023d759da2cbda2bfda2b1da2a647ae47b4530a3128ac91687294710abb5819f4ac2aed4a55da7cabb4c15769333e92255da30ec52a9c207010ac719da40e53d822a6ac394f4a729e78e53cb9ca793454d22449a36e05305ad28611206d517018b721cf111b78e2ae91cfce19e0dd61ed5cfccaf80c3cfcb1cfca63c2a3cfc984fc94760a2d48589e8a5c05adac0a23571154aa2d6d4b84ac25ada60b5b499792896b68c3e84a5c0523742c50c1662643d62c416b97d955321ea54ef342c87a6190f498a9a8b21e8d9c84a130827342c174e7ac56c7626d4ab9f91a95b1d2b45b0ab639856c7264dba455b1c6c3c2516822a77a160ba54871cc5b0335f5c57d2a8e62d2fb130965301cc598398b26776a27316313cd29d414b390b415acea94075823c2ae3d2154a03a955d64fa80e98501d26a64a2a03a31b912a8c16c73e4f1190f58b105ae5f6554c87a953bcd0b21e98643d262a6a2c87a36721284c2196d0b07e4d114abb5819f4ac5a0b4a55da7cbbfcc15769333e92255da30ec5288fd207010ac728a34191fd8b171ae60f154c8fe9540ed0b23f98647f27f222c8fe3673d28f691593d0b07e4b7c409ca3f0022f5fbbbc355013947cb4f028409ca3d802728f4ca2848813947986bc6289f517d1d0b05ebb5a0d9dc67fd585362aea6c5554d8a96280d0d36298a6c5274d8a3091fc50d1241bea2f0f216826c5232fdab033a15dac58bf6a96b07da9e4c2fda93354d22bf6a3114d2a8172111d8859112bbe6e2437eaf7cd977cd7cf5d628715f7cd4886fc88dba6e1ea610325165240c2a28f12172659e9049e38d2c35c4732c472fc472c3f3a952c28c47268b4250f024082a288c21140206a7111e11480b1319556520290a404f148098bdc52319522502e35d030bed291fd208f5148ed0b451b2eb36c9c0848566d932f2e2fed92c6d929909091db24c24f4a29e482cf45b1c06bc4261b605c26b0986d2930d9f261b304c364cb84c8930d8c3364a3a44818742b1b93e90290162632aaca405214809e2901317b8a4632a44a05c6ba0617da54b8411ea291da168a365d71f42408cda3879e3368e19f7dc5f89b068dadf7d95f7d7df7d5df7d4a615451a934dd9304f12853920501145c108ab100f4d498c228ed6262faaca3b5214769e28ed317eca462fa449bd46fe0617ba523e2411ba291c21689f21b61476b1317d5651da90a3b4f147698bf652317d224dea37f030bdd2a50208dd148e10b44f90db8750df20208c3b6143e8451231a2910c8c68a102).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part159 {v : V} (h : Model v) (hb : inBox v box159) : False := by
  refine check_ok h [box129, box130, box131, box132, box133, box134, box135, box136, box137, box138, box139, box140, box141, box142, box143, box144, box145, box146, box147, box148, box149, box150, box151, box152, box153, box154, box155, box156, box157, box158] ?_ box159 cert159 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part129 h
  · exact part130 h
  · exact part131 h
  · exact part132 h
  · exact part133 h
  · exact part134 h
  · exact part135 h
  · exact part136 h
  · exact part137 h
  · exact part138 h
  · exact part139 h
  · exact part140 h
  · exact part141 h
  · exact part142 h
  · exact part143 h
  · exact part144 h
  · exact part145 h
  · exact part146 h
  · exact part147 h
  · exact part148 h
  · exact part149 h
  · exact part150 h
  · exact part151 h
  · exact part152 h
  · exact part153 h
  · exact part154 h
  · exact part155 h
  · exact part156 h
  · exact part157 h
  · exact part158 h

private def box160 : Box := packedBox 88301706481390648139000000005344220312972088301725000002500000 126845510290591032789032700008016330618356135367228000002600000
private def cert160 : Tree := (parseTree 62 0x3918551744922a10eb0c6b091c08850540b206c0d0dd772962f2ba417d5e5e5730bcae4cd80488b5261f42502840882e28af5211033b026e35afc4d6777a90681850634ba0c6932dad22831a306752b5c16c32aa79f651c32c5bae39a765192289876515f6514848d47651306fd204cd11b40f06e481bcc38581f52ac30e14861c278c384c1870923ea522c4e983615a4102448a23887809b01566f66c098f56912b61bd9a45f96037b32e6f664886cc89bd98cdf0a27644b1d1e94df6d70f6d6ef6d69f6d64b926158a589e357f6d52f6d4c143459603b1cdcbb16d41606a42ba5a5b1b5052412afb6a0976d41248fe245b50461e1a575820eda1e086f9142c3db03f315a538d84cde92ea18561ecbac3d92331b22b0f6305892a87c4c1150d8180e168395de12450f350d950c5e09b70887850102008160839ec2f4b1398d227319e2bab389cc64cb4948fe8619da53182d6815a6b4d402e52b02366caee6546cb48b94a78c9cce190bae529336dd2245e987d094f2087005aa68f3c459aec0a2d54966ba42cd73c561670b35cc0d42994c29212b51f3d4f3ae4a600528e42d099d9e6402160a94eb1047d292c89e411f26a94e45047c60ca25122a2c8762a13afbdb0e62c5f7b48bef678d4c4e2fbd985f7b266dfa444d130fbd2a4c11040b008c812c9dcd89771ab2773484ee67bd470962cb93b99230cb22483630ba5288b91492d0b04fe00b87d1107d108875eb1b50655897b35a0caa4399b3c44fe710654914359129c4c26c4a2c44516542b1f1da31829160dacd9052291d0ccf21ed9c829124a30e457a53138928b5d0a87f320152ca98369696965b120510db0c5b09c0888585493660425c8e5a46597848043d78317826fa2204181a156537b9c28a26c5255b912d562289a4cdc5e4513249bc245144c608aa549157222af7cb02c495d59cd8b7aa94649922f1797be4c2f7c9341e522e82987d0956a30874478aec139c559e2ba42fbd3c78ae4d39c489cd58c2024a18f45914a358e3f5760cacdc6a5eb0fd5d294949e3f572483ba44fd5c67f054862d6139d93b01166e47e758764e90dd64f1d93973b2724942647b40e40e5a12c9a1585a971768ac26854a6076449a1461272238f91cf697b0b18966eb0c6b2f6149152bc802e5ec2489d14897b08cbe0a2ae45b20e8d513c7d0da222ffb1c266d2c93588bfe973097917fcc22ff9340c1228bfe30da5286e515fc0b134167839f5c096b5673eb2f3eaf73eac73ea992d691e7d4c22f4a27945fb04b1bac9e48c4d625c1ab5799d64626a537ff3d189a5e313494253918c4d18c34945de8a8609820acc508852c5626d5dc1329692a42795e44293088524d626c8a2148c27c4a20845b1703f8e4a3760c0f6b128dd213229e39c584a3726c0f64528dc60eca514ba2d060f5239981b16256d2ad5586606965fd78cc0c91a8591330319981452a8943b883da9aaec1922d626aba44d573c9aae60b314d1efc93245914d57183da945668b6055a3d674fa1b445dd762bd76b1775d2c982f2eeb985dd724eb2a45775c69f42518d22d28d48d111e2b13896c23c54a478a788f14c11e2932cd122478a34acd284bd144d50ad37f3683acdc093656759b2f59af759ac759a9926c91eb34c2384a27445fe04b1cdcfa4466362b066b1198d291339e4663308cc64d60cc8a3318c3cc4ade04a1c93730965b632f92b2596d2ca799e965b2578ca46596c6b212527c22c88fd7f4239ab1593957f48ca4fda911cd4f239a98473526b272451cd46153a5108a2d8c23867292ab1672b58a4aa94c61794954c292a93672b22a4aa34c0d28c8d1682b72c1d07258a937ac41c94b880bc83924949bc8a0e48c1084a1224523244a1d9bcad5aaf62e342b16abd2ad579e5aaf30ad1a4c84549c6848ad578c2ef4a31345b016db4b4b4ca4409917b1413d56645e91ee978c8bcc191792413d22645e3094d287d116a00ac528c1b8e7fd825b2ac39ff4bce6b073fe4d2d9489cff8df70a18b4517343a0eb19072e4d60785eb0b935295e59f1405e2e4d305c9a4cf0bc897268c760524f43b0548ceb3e84411ee2f4d3e84511ee2f512c7b8bd11c2ab0493b5870aa95bad60e1549a49d91385518ec1420c8a3c48741d6894e5cb6c0f1056172da52b153e344bc5cb660b96c91e20912e5b18ec0a49e8760a95e165ab6c4ebd5596ada4c7f5e2ab3305ab64cebd4896ad8c27a4a1cd4510042b144ab6ed6871435702dcd58467694b7348919d8c2714471f6d78d279963d68d64f3291331709c048db3a614ca2b91425789c44b1497f58711290d3d5d69d4925fc89c448c2d0a822d358534518bda1092b03c4b585cc294b98499e25912e61182188a24a8701d9818e40f2c4cc5c0ca0d5936da426db3c4db65c9b6c919419126db18558944408a42085827bc71c5522c0f76d617caa52f953c5f2a60be5491eed91b20512f4390562f2bc4a7156f702e175846ea94b85c891ba8c26e4471f76fed26f163cd2d64de2912f9709bc49132691b2d4c29045822889b1396d62954eb0e5b52181af40b29255391396d188215045e184a68cb44a72cb7607896b0b98521730933c4b225cc232dc2046115a4104cd0e83c2759caca581c0dac2b29484b867cacd78aca4c159492381b22c7e995411e60a24e8780b45d964a32c7511ac9465225bae11fb91a4b4c28045722a8fb13481626baeb1cd5acd205222209134811820890e47715ca4a6cc044db75092b062b04c3829895308f2dc224c218c2136e11020d0d0a811fbd81050ad23c9588fde950b6cc23f7933ce3228fde308f12b282282d89e1d357d811c1ae9756c4d5f4af3abe9abe61357c91b3591b234c3394acf08af02c4d161a0544563848da852eb151152aa229831332646264955148aa228c2124a17848b22d70c5366f6045beb08f9559b37a5366f3e6cde60d9bc9236191330a1704810243b0372c6b5dbd60560abadd5b176f52c9d2faede985dbd2683de45ddd30fa1289c22d4c3e208c12d8ae6b7120cab304b49bfcbc609660c12c917d991304b1850c945e691ce0b82b2a0585c66c5051c11aa559b2da57345e365b306cb64d1aa489b2d8c2494a17b45b14c554e3d3163e82dc53ada20567a6292e480f4c4c1e989322a9227a62307f12897117083b454509462f68aed2c0ab6573c6362bb4a56375e576930aed248e7bc8f8f261f4257304091216287fcc121d3b14cb6d46fd585a1e96d319082acf21d3924e5d22874e3043d2864522c8d13e94e75585483692e6ac271b4b2bcc9472bdc2eae73aa4cd83489cea8c16a4ad608c0c1a24738d3607406b1fb9ace5194c6ad21c699f38d32e71a649277c88c8a47201d81fb1d5934ab13227564d2a90ce9789a54c134a933227224d2a3070528d9d2044d16c4f66230bc358cc8b6ed4359786a4dc7572f0d24541244bc3465e05650415ba2d90df6189a3e86d1164ad816f7ad22a958b25694fd17d64acc2c959245fd22b25630fa1285b516d4e2628964ad816f7ad22a958b25694fd17d64acc2c959345fd22b25630fa1285b516d35bc2825a8582248ad4a83592d4297aa57e5a84bcb50927f41232d423190d295420af91705327620befd8b5acb05e115a466ab26c652ad5304d8c989b1926d71e466c6462df25638460f414c2a391b130ef5a5ead68e4691edd811c8cc19e8939a9522b8d228e46308d1286820a6d174779a7c4f09d8dfb3691efab3c27491d2bc784e60f09c91b23913c2718608945ae9021a8b82cef6d87f42c0c8b56cb1b6295da53056052bb30a5764ce57c8a95d8c3104a6a0810b45c0b35a8743ff60b0cab10ffd2a1ff9f43ff3087fe4961948a1f78c1ad4a1cb4826445b032f62b4edf639eeda714ead3b7d2907f9e4edf309dbe4932648a76f8c4474a20445f702c15aa10e4a7d0dc22923b025f15d19cd8a48e95cf57d491cc292392378f22a48e30fa12841116d44ce988acad8386b7594361595a58fc5f2b2b3056564891ac895958c27c4a1a8481844516c42d4df76008591606c9eb8b40d642c8a524893f0b225e1644931a891859118bfe943fc8b62a34b504532c0ad656114ca522993e4532608a64995ac912299185ae946448b436e6cc8c69ac4ba3d74e235b1a6a580e5e634d3052924ce81c9210b91634d1890c942bc9037085a3f5874a563ac0d8156158ea52b1d3e563a60ac7499b02912b1d1871495ec0543607820ca9ec4e08d71e15aa30a587764801e654f30ca9e48e26c8b2a78c4184a2c145c1f530313edf63656ddc72d67dbe92de978fb7cc1f6f9332cb227dbe30d3128a9923d01705b578b10abd829c6ac42af4a51667d0abc9a9c69142af1836c942ea9048e8b417d568e8a62c15acd6282ea545313e8a6260fe14cf50c92b599145311838c94474904ba8b804e9b168952c499db92ccd5a254a53c133c89526112a49a8009144a9185c6943828b62d3185cb6994881d1b71221557a36c9a36bda36b1a36a6442a465a534ec9307bd28b4922c52a0030dbc5823b6ac36f14a6de27cdbc4c1b7892476d2271e9936142e69025c8b820780afdf562a6cc3b4b6fc92fc62fc4c4c303c29c2c7b626e66b0b1ed2e9eaf963d972c7b246e6644b1ec6126a50b524127a28cda162638b1039f8b18fe358e7e29573d4fb9f8938fe322e7e230fa12873d20fb916947945089dc581879ac27714a4ee27c9dc4c13b89330f3224ee230be528d29168714aa10e6758a3c0ac399d4a5dc27ce674c1cce93478122733a30f952a46f39240883d89522ab220f4a441e78883cc1107932a4522441e3492528c35214016c5d6fbb12e8582eedac4ba14a5d367d2e849aeed914ba1183ea94348905208b417e588e9dc2c1878d62770a54ee13e9dc2615e14d0fc4930f1914ee118416943f89055a8b804ffe167932c52ccd59e4ca57be5e3c993079324d2ccc890838ddc84c28c4a1d645b173d2ae42518bda11b1b03de3585f369466178be6c99ef1912f9b183415ac102488a2208761daeece5d9ec11db561b78a536f13e6de260dbc4923b69136f11936142e6903148b900780b0b59792ae2416eaf255932557b255632554c82dc8e4aa60e9a5173240ca22d8a4bb561f42288fda518923f69448cbdd82209ac345d4af8ebc68ba4d104c89a2e8c810a14f481b745d903b0ef0f673709608f16b097cd2c45b21b849f3709306e12491e2c89b848c9d0a19f481d245dc03d05dc1ab29dd626cd6ae2899713190d9ac894ee8c1ad4831d458233e4313ddf639a4d86d96acf77d2d612f164892506f227bbe32cc289cd22891dac94fa1204669883cb19a620c5cc2c0f12d671532c83321730933c4b225cc2327420439145b90e83f1cf9caa5d81bafac49565216f48552e7caa5cc154b92375f23afe99c611f00a2ac8780d85456417ec4aa4d5905fa42a9322417e30b8245b120bb114b80a48f743c72024c812064113200907c2653cce4d89e02ac3846b3393483e8bc818a4861a44ce4c610050c5a4512a1132962236e1c55c20fa1b84505d61ca2dc2c2d8859e95b1d9381579c39714174c282e932d81226d2a30fa129fc175405758941758728b70b0b62167a56c764e055e70e5c505d30a0ba4cb60489b4a8c3e84a7f05d4e8f3606bf560607ebafedb1afd524f22f35fa986bf526906a45afd4623c256904748288a22685599639961b02d795c4e2aa4cb0d2102ca032c33065864cccd44cb0c61f8251602b8820c2216800a6e51efab04419587bea90f7d4f8c5ae1efa983df5248e6244e14460ad250d424107229b0268143d45c8dbb033eb5c500d8f2429712d90cb5cf6652e48db9891b724a4fe458bd4638aa57302e897af9420dfb0fdb6e4b96bbf86529d1487cabc837e6106fc914949141bf18512945008823485a3b7f21b3bdec139bd746e35cef7a474d5e9def313bde49809c8cef78c5e94a38845b1e3bc518b5760637eb8ea6d5c5aba4306f3d16ae622d5c9b62c918b5718d88945ca8a2a88583313d1c4812c3051b939da490252a0830120498240924e5aa248123324289a12057913074b5cbe121c280db2121921217a121621214e80d4612130519285c12063914845130707d392d0dd82bf6ae7336c4a36bb43749386bd686e62d0dc9b7cd91b43718dbe94521183c9484ac4a317b42f4f61d06d9944cb60ac85e9e79985713915cbd3c914e491bff4c2534a157481b94519542e4c648e0ed5709196c7ec656e964ed55e4005c31157ed552d19517864c1754ad70811545fe02273403d3841c888ff584ae3646bb591fea519c5c27a123e1a9841e8903ece1da8622c1446d616c2a5ac664203d3c53964f28d49446c8a1888c1684a1b24829b45c0d3c0a746eb60ab82b11bad223759e47a583df52e8dd64957048a3758c1334a1e548278459304d03c102b266763caed64cce910157092e48deda614ea2b90bd6c8908bb138870308f56504e90a09cf141397282724611e44a09c6169a511f229192160be8007103eb0dfa6c207d4a522b8422e46e3930dd9207311207b6c83dd41c2361b1d4191d4179d4161d414e36145d41304e528579205f1148491306bd7690eddd890e7ac261d5676ee916ad7bf29491fa489dbb8c7f0a19e48a2248645557060d25d7e4b7e317e26d2221e1822150670b89603812e7abfa165fa15ffa157fa15225cf23f4298466946169037e8a36a85a9a55fc107ce2384e1832d7402cb402bf402af402a5832a3402982d0943e49023c8a2308450081c9d03184560ec4d02559583a42b073d8b4b1254ae560e48d024895838c3024a484482444521742d16fba6c431160a236b10c4528aaaf92239e29cb27946a4a236450c4460b4251082414da2e0665373a211b03cad595bad6884695108cf9ac09875157442324a4ce45108c60cca5149a413d22e81c0e55933bb02e83584cee9499dcf933b982677265d064499dc619c251cc24758158d931981d2cb1468f5674b2967f578e96492347913a59196c14492907388b444121e2560ec4d02559583a42b073d8b4b1254ae560e48d024895838c3024a9c082444521742d16fba6e3e84811a9a04ff927025ab59f24cbf24bff24b1f24a64b5647e4930a6d28ba520ca916c6d76f110bc589bb362503ab42f14bd7cbc85e24943d48a1788c10c4a2c148a223cfa55a6a681310338c37386523653a32d3a2f53a2bd3a2965228d3a2609e250a3240c3228b7a115620726a3d6123c4b0568158716a95da990b854f62ca9976b925681228f12305f92879d20b251703af991cfc4d82623acc0e6526f9487e267e9fd60a85cb9f89924c47227e2630545288b5209d1174184deac93cd89657ab53a65d3f642caf2249e63059520b911608e775c4838d8be181478ab21db4843b6788404c368b8cfa9fa72914789121db184e2943108a2b085c2b5f99d090e1408d9090cb408a3090989a12746903c68932049a0143ea2c1e430ac4a21d590c2a421853c430a6081d4faed48a21c890c28c26e4a3e1481824515142d15af60c359b627d2ab0481acd66d2233af48fa9206991359b1892142e8914498bf8a8a86f9012e61607896b38f1963d190b98499e25912e6119381021c8a2de87425960ce552ec0dd7d624a3290b7a42a973e552e60aa5c91baf91e684ce308f80515d43c0995feb6f9d120a76964014ed389be6e09be7402cfb2477ffd3894c4abffa64ffa52298923ff49848122ea905e68a9004480164c5aae2665ac4f54d614cb59996a429d57332d24850a44ccb4612050c2a45145d06296).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part160 {v : V} (h : Model v) (hb : inBox v box160) : False := by
  exact check_ok h [] (by simp) box160 cert160 hb (by decide +kernel) (by decide +kernel)

private def box161 : Box := packedBox 88301706481390648139000000008016330312972088301725000002500000 126845510290591032789032700010688440618356135367228000002600000
private def cert161 : Tree := (parseTree 62 0x1e8c238b444a6cc911c85fc60d45ecc49704434280414100b085307a2e3229b52412211620b518b5124811130c100a01050502d28de0516bc708f2e7786c300653bc645c25f6bc576bc52807516bc4c1224a13e4814f451a3422c6403d381458880ed81f88ac30834847eae610648fc44898418c2e0a1644820145a11b5ec72ebb60797eb0baed2175d9f2ebb2e5d7648f2fc89c22630850c6240b8a2ad01e04a42059f4240fa220fa2118db87078fa220fa2110db8706d73b8d73b7573b4a1032416b0b4e2bd73a60dca2c1101d189f4210918d1429e).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part161 {v : V} (h : Model v) (hb : inBox v box161) : False := by
  exact check_ok h [] (by simp) box161 cert161 hb (by decide +kernel) (by decide +kernel)

private def box162 : Box := packedBox 88301706481390648139036481805344220000000088301725000002500000 115022810216451032789066710008016330272804115022828000002600000
private def cert162 : Tree := (parseTree 62 0x7d0b621f42d88b0f6c175db161ed222f09e2cef38b0f66161ec99c4e914ec4c3644a3c088403c4f413206acf60e18d8d59e91ab3cf1b1f9c6acf30d59e4d115c8af8a620c2524844f81e059f435b2f7b06ba6c65ef48a10278cf14e32f79865ef268272456b130fa1291422600f155608080811df0e2a6c0243c390090f0de978738048786c0121e1a767ba4716d32b192a8016c67f5bb735f586c7b666bea4a24b3cd0b67335f4be6be93837b236de98fc0951810266878285a19005ae9f8016ba7c805ae9ef632d9c4ac5b02d74f600b5d3d3cd8b22403a2be02280c0ef18e79581cf1ac39e54873ca78f1d70e794c1cf293417122595a309c20a390ec0dd671c0ca94f0279b580654a7234ec9ed3c9380654a6c019529a7f6c6448a246787a516a22d8df07f8824441e0d5eeb012220e40488837808cbcdc0488836012220d30308db455ec4617428a25d45b1893e0e284560508aa4a115214229e284538508a5ca1149f8ca701853c040c7a1d8cd9c77816ba7e0b0eeb00b5d3e4490d3c4b0a72a1c4d816ba7ae05ae9e9ffc591c264af808b1c20c055a5190aa2dd4b02cf6c5ba9488d2e78c57ce2dd4975ba9266df644a8930fa1296820901714642708bec581d59ac2fb1492ccbd70385f625cbec499e11912d2f193a11aa0a28c878086c48e85fac0888d63795a17ea442fd3dd6eb685fa5ea2d48e69c8bbaa609ca50de2260ea4ce69d3db0b756c483948907278a07cda41c984839246b8e467c307f12a3414300f03931b2c971c63e758270dac94554881b26e5154b96df927ffd22433630ad52a888ecc963f458671b647e8a4732d3c8c2a723f44bc7e8925fdb2352c9aa209476102f087820a32907762c7041aceec5278e2d9dd8973bb1245ec24519d3c45d289611687f32947c5dc3c5da7c5d93c5d7bc5d73c5d5dce14df7d4ad453854921dc12b00f06bce5bd10fa378fa2e109eaac1e79b8619b13d5529a559e24c3369eaa5d3d5499748917254c3e84ac0086702d5482822399f611eadc72ad2733e9748d7ae356ce67cc1ccf93e42518604c3294a7408bf02d4e895603a0b61040dc4c2eb0d3994cdbd27672f1d05973a0b266caa44e82c60afa508e24600600d3cb62b0291d5aca6eb2c19ae5b15227039e96c52f35c644d86c6160251c7a459098632cb62b0db56ec236c96c54acd9278f5acdcb629796c524c5e247fc531aa1285e52305b68f21782581689ac5e0948bc1278ae7cdaf0498489b269d4244ba528769228313492dde65817dbae5f56dc546b779948f04bcef3261de649a8c4914c94c5484a2c748c152f08c4a4160632ab178a52af149e292b36bc525e5ed4944fc8d55260dc2550c17dc6c27cb03e3f5a7d7aae13e525b62f427c9775e926dd3e452e92a452c7338f1ad807161e35a53c6b3c58ae6cf1acb9e35922237232049c23494504916300e95f83d6c2197d6b97b5e0f5a42bcf40f72a61195cbc46d9375bb22af89543d4ade2b6e4c168b874b2e494607ae461dc46843040281020100aca652204eb5d83de371475ac3ad749fc6bc75ae5c91d49d98a91c31913ad71829694262918068d90e6e6ec3785b0b01559b9ba437373e6e6e5d1f1c891fa61d05119246381d87be8b5f8eb8f8eb778eb4f8eb25ab30f8eab95a2623050bba2c90f95e88e79302e2c9a249a1e561b9a189a137011020c0a0a05080205c244c098b25496547908725462544da0447c303428142008170a6522048cfd81db4ac7e365f4d642e613c5cc25cb98499db4912e61182c091580a23c8780567ece5092c10b4d6381299a5a4342b3e6856610b4c88d9a45d028a9a1d0739bd58a3e86211624d8101fab58934ab12678add4dac499858932688924522530dad2858921f40f1339e600d655822d4ab35954a6b2a78d654b9aca9345a9226b2a326c287b522ac0ec0616b1ddf758cc52ab77dd4aefba7b546ddf74ba8e9929a0722460949f291443a6fcbd0ee24e2ac1624d5a211a544233c88466332549624c8d78512e24083a1d86915a597d4b13df5565f5290bea4f17d4972fa9267bea460b1309b128fd122858d9b30bea589efaab2fa9485f5278bea4b97d4933df523058984d894181142c6cd9c64fa16c44cd962f4ad699b2953364f266c974cd926c096474b530fa12abc22943f69889ded893bda5277b3e4ef6609dec998bc912039185ea942a491e60549a6ee40837ec549855a0dfa541bf3c837e5cc4d4cee64929309141bf1827894562916020caceefbac6699b1df752bbee9e77dd2eefba4a58c489c6d8c6184a11148a1100308563b60d816b158ed2ab1d9f563b30ac764db02c8c8f261e7a50f7a450e684783ce7b198a156f39e95e73cf3ce7975b353474725314244925293f522883af71539658b115ab4e594a9cb27cb47cc109d97411324c456446f528de922831d842cf3a58a628ab3ce94a79d278f3a4c1e74934c51234e298632948e69142f3265879d2c5314559e74a53ce93c79d25cf3a49a62891a714c3194a8b08a179932e4b4ca44099dcb0433d565a3e94d3590cee4f19dc9733b926867a44cee4639850e4246601e01b2ed39d82b04cbb5640ce9754190ec14f9d829899c524cbb23061446a91f80761ea5d164426c4b13559109a422133c4426610ed4cb134891098d23e4a36448a14ba68c2e55627876ade094b5952172a9e2e55305caa4cf0ec8bf8a612da550a3f497123e0cba0b98581bbeac2666b2e61485cc278b984b9730933c4b225cc2304e52068144810f00e5779cd0ad818feac8e96b342b4868567cd0acc21e89118b4817c4390f7a50b14518bda157cb037dd58de4a543690abe4f157c972af9266fba44abe46088a4110288f21e01d77f3984ab02861596c6d6612a90c254f984a983f27231a181c14326902848761f4331628fa16c451e96299ce041b6b16e152adc29e30af36b70a616e149a325912b24c3e84a18f48ae05d54b18e251e96299ce041b6b16e152adc29e30af36b70a616e149a325912b24c3e84a18f48ae05d4e970e0c11363d58e09d46b379ad2ef359e76fd37bcd65f79ac9d514915f44d9854a3c4481ac45d169f968ac87624b8eaeb21d256439e696b37590e5eb21c9bb6f916fe4f6344a2894829145c1e80291b73712eff61ce0d28bc695178cf21d69b45e32e8bc64ee5d44c75c7a16a55801ed534edb897d2b04d655886b2950d64f16fada1ac97435926a39e44e4c468d9a5129a40e722e81188c3b98db0f896c25d14a9a9a91cc6cf21829b731b30e6364d4a7c88dda7a38250de245282e860e8e5c9bab139e95726ea924dd4f25cf9b93753126ea4dd04c8b6aa6b4da5262a47e02e0aab3d641e1b0cad6c98cb4b31967987c4dcc659798cb26c962468f9394e129d016c63aa5364dd589cf4ab93754926ea792e7cdc9ba97937526e82645b5535a6d2b7423f01705559eb92a9d80acb4a553a54aa73c70c26d2a9cba5539328ab239189c3c494526916318861eb4fa16c44df5625cce0f0ad8a77e954efcf13f39c53bf30a77e4cdbc48b1ca61f42508ca42802ea903b2126fab12e6707856c53bf4aa77e789f9ce29df9853bf266de2458e530fa128465214017538db50222458b69b815a4ac96374b2c6e790154e4b1b97963724d73a448d146352a5129a47302e8b22a847e5b81297acfcb65fcb5f881cfcb58fcb53263f23dae98528945728b6370fd885e82c6559c14a6d620f6a541ed3c83da5cb1549d66a9294d9141ed18306944da9036e8ba032fe0e9c2ec56f656270ba5221f3e57f2786ad6d385cc2f41912ec118420945c2903d08b81a06f97f18e24df2afe3193e317be316219d4c9be48fc626920a519d2450b01e0617d7b13bbf565f5e90bebcf17d7982faf26777e453d5349a928501685700cb90d329102990e258c6c1188561af8a535f13c6be25cd7c49a3109135f11bfe143b6902ec8abc07a088b58e6a02c1139d6541299d8a435013e6a0261139c8a5ca635850dda47802fe81e08110a58a3e85b12621d8dcb8ac98874a881e7d51e4f440e98835578d1f2572e244fa12971120f6517138f2f01df758c8ddac77dd4a6af67d098cf3bee97d91291bb22181430490c188762249b90453ac0a8556114ea5229d3e453a608a749950a91208518538945a68b4396b2c89ae6c178a5626b9a54d733e9ae66135cc9af14919024c36b4a1d948a1c67970357b6345ee0b38eb1275d2a4eb9e49d72e73424e07149671c8a4eb8c1c14a2a8481dd45d008a62798876372e2b2621d2a2079f54793d103a620d55e347c95cb8913e84a5c4483d945c54573c258a962d792b162a5293c79f311b3c9e3e613155d481c935e4912454a35a4823c45c0bc898b29ef6265f6aca7bd294f79e29ef3053de4ccbec8eaf26964251d12450b9add61867b13b5756619e94c33cf186798668533b5722619e34ba92a45cd4539294adfe8687ac10fa5617b8a526664343d3c687a5cd0f49a1f491343d1bb014370902b48b0807a08a584e694ac110d560e959a52a434a53e694a6111bc8a31a631850daa47302884a1e08164559f421888729e41f42288f832e8923e0cb88a8d581b6fac4d765208748546a78a8d4b951a9336df22546a34d8284b92046117a80f4130079cc4ad81635ac9c06b312b4862567cc4acc1ff59112e4c1b0a19848c90514843c108214b3e8481195268f1c6549a317c0b03dc1585f0290be04f17c097d6853a58523dc122d9a9a43ce304c12043d144e10f414c199caabd87c5b6619b59557a42aaf3e541661485cddf488b2243f828b221d8896d35c75b85cc36475b2c75af5cc28b3049cea40caa2330148f438979047b02a5358411e94823cf1047972a53226013120a28c88600543dba79a48fa17045bf360618d8b7e691095cf17c99c5bf32eb7e64cd6ac8940a61f4252c041382e27a8dc02df9b030c6c5bf34884ae78be4ce2df9975bf3266b5644a0530fa12960209c17143616081de9af0062c077a6b90163dade0417db701de9ad8077a6b4c105fcd1270e5485144c0916034bc8cc1dec1172d63077a430bf3d578b8c1de5d83bc9ada09139b31850e94322903828b803e700e0c03ef8197bac0601f7901807dde031bb7701807dd70601f74c0e067d129e11882b228b8120521170669ab358ded81a63631bda4637b3c66f2718decc31bd933a112256a9887494be10540b816558d60b6bbf8280fac05b5df9016d77de02d7a77016d77d705b5df4c0ddf8d142031880da2952920fdd170705949033993f04dbd5819cc9f203dbc7bc0d926ee067327ae19cc9e983b257a27f6a3227f451cfa458e5e912f6e9b07e16cedd349573279ec2ce76e997edd327159e459e93286d2b902194170618e32016d77f0501f580b6bbf202daefbc05af4ee02daefae0b6bbe981bbf1a284063101b452a5240782e0e0b29802ab5de0d9ad80aad772012181bc05bf96e02ab5db00aad769817d7fa2b00986f822892d16c71eb0c420a33f045375810519f2021b69bc087166e041467ae10519e982618fa271c23162fc50dea2d8c934e70300fbe065eeb01807de40601f7780c6eddc0601f75c1807dd303819f44a784620ac8a6c84814845c19a6acf6b4260684ada49423cb03942314226b0221e14061141918b19812964a92ca8f208e4a8c4a89b3088f86868502040102e8518bda147cb1318b5651f294a3e4f947c979b252318b2251f23095128de120671146510b133c4983359c7e19af359973597b3595d84d4be1947359305d5288b52040917f4089cd03539a0b88dfad871ab6139bab37eb4a6fd678dfacb93869386f52439f226fd63454d28a05206551740ba8f1d03858a73aab40e14881c2790384b9e5d934e75224de9499a902988b42a0a5d84dce289d6c164dd5a4e2a549c53e6a026298d5d64dc894eb8c1d94a3e74817a45c0e77f0be5d7022bf59cbacbcbabfcbab1cbaa6457e4763d3096528abd20b4d16c70f84109edd81803ac27b74a4f6e7c9edcc13db933007224af630cfd28ed9205f90ac6f2534103858a73aab40e14881c2790384c1e5d934e75224de95ca102988b42a0a5dc7d090232de51e98cb7946b2b718836c4fe6bb2b65b2b5eb2b5764252d8151b2b4c1524a17e4813b451444229640e4d4c9c23e5d6096d6b0f97521f2e9e3e5d2e7cba492dac8bb82697be8cb60a205481d0456d03d04c5d6740ff605572b08f855a07fa440ff3ecc3080665d3a648ec72609925185240d622e08742d59f56b14bcb567d5a90fab4f7cd2c7deab9da5934bcb224c09598102748b6285ccdd09ee1418d909ecb09ebd418a296127489033a892c04960143d5791e7d5ac52f2d59f56a43ead3df34b1f7aae76964d2f2c89302525a2409d22d8a173361211b02bb358484694908cf15d991100993051364420021000a1eafead3d437c8094c6b03605586d2ca457690a634f14c697298d266c0a47cd93564533a023b41454d0f4201619ca9858787b663e359530a42a613e54c260dc6488b02402833d028b2a1d8a01ba58a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part162 {v : V} (h : Model v) (hb : inBox v box162) : False := by
  exact check_ok h [] (by simp) box162 cert162 hb (by decide +kernel) (by decide +kernel)

private def box163 : Box := packedBox 88301706481390648139036481808016330000000088301725000002500000 115022810216451032789066710010688440272804115022828000002600000
private def cert163 : Tree := (parseTree 62 0x9630a924961bb017b0134f115a0e0b0a8258c00ca67c927c7964727c5e7c4d58440838442818200c141c0b4a3755075d1c7211a7431735d14a20465813c63115c89bb344a42d81aadac290b48521678a42cbd94a9cae291aad915aa4dedb4c10748ea0510e43d07cb2077e57073f6c7e5647e55e1505c7e5577e55288f51a50d4f44c1254a146481304519e422c3403d3809488954586a1b657fb592a8a425513e486662405cc20c889d24358289d21d8a04415cbcb84bcb4cbcb2cbcaf4bcae4bca9278a79152710ba4638250d872d78fa220fa2110db87069a).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part163 {v : V} (h : Model v) (hb : inBox v box163) : False := by
  exact check_ok h [] (by simp) box163 cert163 hb (by decide +kernel) (by decide +kernel)

private def box164 : Box := packedBox 88301706481390648139036481805344220000000115022825000002500000 129359309153500915350060941508016330178889141743926500002600000
private def cert164 : Tree := (parseTree 62 0x811b8791888436f617f4ddc9ed89baca736a92f4d790dbcba1b792349322d549852294308902ae85a9bf1c40515ec1ce9ba289b0bbd948b4523912f14579728af25fb8a280a9831a95d4119e044b681c9e3cf047666c1101b8b79561bab59d99a42bab3c76665ceccc91ea7913b331822894346918021464ef13ec22a1b97615638635bc4fa458fb3cf13e5df3b4893218c2334a35548b0d3da2b96c5615a4dce9cab2339ae5b152379b9e96c52f384e44bf4c61602521524592ddb22e26ab045ef5ca716b2ba552d903222849ec4d52f32ee46096c63bfa513ca458834a143d90b094e756f64291ec84f3d909794e7224e763090929f9520fad0a85daf125ec8584a73ab7b2148f64279ec84bca7391273b1848494fca900605429a5299037ac2941b9bd45640dea55c093d037a5e0fc4894938c25e4a15848a1a06aed7b216129ceadec8523d909e7b212ea8da4a539c8921251fea4018150a6944740deb0a506e6f5159037a957024f40de9783f122524e3097929501228681abbdb24d841a6ac6c934ad92679b24cbc1a691480318848949f0904528543a3dba0a76ac3059b8bf3d5a9daa427853ca76a5d1ff48ea3260c3a50f424115a2d9190918b5).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part164 {v : V} (h : Model v) (hb : inBox v box164) : False := by
  exact check_ok h [] (by simp) box164 cert164 hb (by decide +kernel) (by decide +kernel)

private def box165 : Box := packedBox 88301706481390648139036481805344220000000115022826500002500000 129359309153500915350060941508016330178889141743928000002600000
private def cert165 : Tree := (parseTree 62 0x7bd9613eedcdd72b08e5adef6522c7d9e7bd92f0e32449d246121251b0a458888ac3385bbb05b14a994e7c525ccaf222297374522599630a4d2861d205550b13385c819e2581388ae2cc158faacaafbe908cb4f33c49753d12287da30fa128945208150b146dd808eccd82ae371792ac2936b3b334850de78ecccb9d99923f05227666304512864d2300666f1d284d818ecac2e7556942691284cf250997604d2283c98f21468e9141c83b572d8ac369db9e04d634835cb62a466fb3d2d8a5e81fc897e98c2c04a40448b2729b4535656076adc8632b102ed299e09e4a8322c349755bea4dda76d243b69678980876cb90ba88982438d020b7a663b0375b5db80d27c369283185331cbef6a8e16a60b3a5490b3d08a1).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part165 {v : V} (h : Model v) (hb : inBox v box165) : False := by
  exact check_ok h [] (by simp) box165 cert165 hb (by decide +kernel) (by decide +kernel)

private def box166 : Box := packedBox 25000002200000 260000026000002600000260000026000002600000260000028000002600000
private def cert166 : Tree := (parseTree 62 0xc230fc2c9125312424173312fc11040a08080905a1f2dc5630d8342ca546dd2ec8764a1e9c8c3d3906859187d0942be8b49f20544696e2ef6e1c04d758caf58ca5c04a358c982609462290f00ab20561626dd8aeae3a56e060deac9505292a09723c92460de4495046107256b82d481585550971857b03f4b58615e94fd2c898578c2344819c45610481551e4f4b8d614b8d6971a974355d2e349311b914d7f20971a305c12908145910ec792801cf92d814e1ac2739567c9694f92cb9f259250fb227c9630dbd28f3d21019153a90b0b7ba124ce8d82190ac33a34a49025cce8c921909133a318406946a107708a9209628387087062c4de7d61c18a525352e694249242c8c5b281c188c20d4a0d08a1c1df25372d608f76b0dcb5292e5973575248f7644dcb4610aa51384160250a0772812a7b1254f4b954ae47aa48c1fc8983f90254f182ca9451e8b234e6ee28dbac0903d61346ab46dd4a8dba5d104492e0f918c25046dd187c0a54e876112de16b64cc03cb2c4ae4c964c797c5cdc4b0044182838200c16ccb8719946c1e2bcb865cb85ecb857cb852211322daca07749832695e8116c0b82044aa807a794511583b8a10b813b3abf2864f285ef2857aa652276723e50983c09481490f80bce05a154da185702c09bd56466b595c0a42b813c57025cae0491c47916604c2b24a419483384553342d2d417897e071def7025bb592fad6573e90ae7cf95cf971315238b52244143329028c8783e7e51760ee2842e04eceafca193ca17bca15ea99489d9c8f94260f02511043e02f3816855368715c8b02e2158572294ae44f1c51915415030948b70581681eafb6c71286d61cc2d86b02acfd1d29fa39e3f472e7e8e49490489fa38c10d4a25e48fd03d096e887293d606b36b0a4f52949e9e293d2e500648d66c891aa50c5a41a122f08158a5c7d26733890c5abce664ce65eba557ce652218b239a182ec9469a907a285642b47ca81ce2506ec0fb4561829a530533c60a65cc14c91f68917154c2fe4a237481d842c13955f0217d62570eae48995e719085f4f15c3911d4482034581f77cf15b5e61025b5e4a624208408030e02f3c24c622221408100a0a1405a2c438a383867ab64fc32b3aaf9c1af4fc2bcfc2967aa8cfc260d8a50d7a40e2a291ba172712ea03f5b8f8bb81702a5ee75f81b5e2e052e5c0a48ef4c89de9902e05187d09445e904388a6d085ca65f5c461cec0fe4d61873a589b5730e7247f264741536db933cc2bb82077d14300b046af41cff3d82979ac31774ae58c87f9e78ff3cb9fe79252f3227f9e3121129335216e515cfd0b49706d262fdc583dc099fd5f67327672f7672bf6729133f91ece4c2194a3d1481574518d42d0fd452c9297165870284f56434cbaccc9f02bdf02aff02a4509e47e05308c92859d1467d0b43f3d0b882458152bac20914b518beb78bc41225c82449152b9120911858894580906c28a2e88845485c2b889c8467ec4b74d5919fa5233f3c467e5f47548b74c8919f8c27f4a3c748134454f442c1d4162525a36061dab0968d2e182fb50af12d19725a32461da44968c619925197240b0221672168ace8b8119fb12dd356467e948cfcf119f97d1d522dd322467e309fd28f1d21471153d10b075058c5609c4fe8d82f48ac13d6b4aa74a954e792a9cba55392610b22954e30585285ad209c1174213d9ad6a982b112a707686c55594a8dba7dcf9795564baaac926ef522c04a41556463d7a5280a41eb22b8ea11e4b338819861db64b432cb42fcb42bcb42961da895626b5e260df250de240cba291521726d68801260b12b970ac36c2a354a546a7ca8d4b951a9236dd2242b2417f937c7130fa128bc1209dd14fa108f51f7e82da870e9f6c3226bda864da85fda858da8532383227c29b39098620947a6906e28ab2c85c4ebcdd2463ac4b6955918ea4231d3e594b1d88ae463a48b6948b81a6d45a61ae252b3a4109a299721706dee56118eb12da556463a908c74f9652c7622b918e922da522e069b516986b8942fe904268a65c85c1b7b95c4126c0a96561049a520933e41265d9794e7ad48a964890498c3044a300483a145f8042c842e154d8a423cd625d12ac8f35211e69f23cd2e479a48ba248a8aa6e68a61a8252b2a410022b802168fe3dc29186b02d8f58461a948c34f9186973e853d9e522d8f224489bec49867c9467691de0863485c2a872e0479ac4ba25591e6a423cd3e479a5c8f3491744915154dcd14c3504a565485e84570042d1fc7b913e84a3e8483e8457d0424041204a522d1189b0d38f79831ab6384b2b84afb84abb84a9492a8977a814826a3c260a6a57d847b828a6a114da03e9d7a0053ece39e6d73ecc93ecbd3ecb1ba27232a59e6a265e9ad8e983ba94692917a0a25085c131e359552e1740d8476d7552c8b68be9eabd552b1552a7bb6a3552984b0945b29057a8a97685c5b3d313454e3a6cd7454c9332bf223d348b10c2e238a721ca5a6ca34549a4ea9429c8a38085c12e62dc9e6e38e0e05a6ab08b15291629e64a57bee53574522d3522458a37b8297c205b91745a2311de75c2799b1e7595e757d0bd60db95de754e79945e75306b5285b920841144ed13400b848ab712ef5c7d09aeef5919217d5d57aef55eef54bd0946ef53075d28e0d220c153610b48a9e214846581582ac21194a42327c8464b9cca9e79a91582913204dd6c4c3104a2884882042c842e11606d0bbd71f426bbbd646485f5755ebbd57bbd52f4251bbd4c1d74a3834846b454d842d22a78914c4ea43ac49b8d9335ab8ac1912b922a9b272959328c49a60b425173241282b30160212eb62ea3a0f038b133817d7ab806578065224072300c983fc948c0a3fc8560559cdd076e0bb0d89b6d66e0bf076b1076a7568a3076983b894512904148a7be85869e43d2a62e0d7ed8a62ca4aebea14b04e2ea62a6d7ea2a6298258959e103088a27a89a1c4e109454e3a6ed6a02bf454af454a5a6ea2fc1b358982fe9468a908008564c02a8bf1ae050deb178d97e357fe355cf494eeed48a1bc898926e3da6170a51422414aa168504fb8449b8d9335c49abb12a959328c49a67905138a41cba29b1a151257828cca38154364e635cca2fcca2c750963a288d050b6a30881513a90f5a22f9354d769c134db0b21ad769613cd4f9c49e6d4576930529287452074514c710b0edad8247d1107d10885b653b4fa1207d1107d108c5b653bf7f5c0917d62bfb28ea2fefeabefea9122f91dfd4c1c84a111481c842b01265f05e2717a66b5e2575e2527a651a60a21a48338452c042928ed13173370f12c7496b7335f7335895b51122501624682e881ab761709986c5c25319f52998515c24d19f4c11f4782f935472fd703e36c2fd582875376123e3512fd4ca90aa90811d451ba446803c0989ac4453713ec70ab86b83f5783f52ab85183f4c10d4a2f248240642242b2ce62054c4d92f437c809730b0263359616d65cc290b984f13aa972e6124789644b98460d1245c01d82bac939cecb02069585596ace76521cec9e39d92e9666449e531242878123141ac4a643acfa120fa10886fbcb3cfa10846fbcb36e49c6e49bae49a64a1922b586a195c61115c9de8cc4fa108461db0a4d126479876c284886c0bc8d61dbb2f34b212219e24432e48864cbc8c8ee226a2e266184678289b21e8429a43920db0e946c8e36b241b4848367c906cc17789112c481d06790511f43b145bb8b3e8451231a2911c8c68a1119db0e306c8b66b233b4846767c8cecc16e691124483406790511543b14e054b8f09359481ad4411e428f0051f2d9af23f1625d72ac8fc5211f89e2eb9222a12422905968a54042a0145001262686ec0fb1d6146b59a1ba434373c686e5cf694cb20c921f0913437182e2902348a26887a128adce488b21cc3b6142587606812b31b595e5d90a01c99a04912807190c102108a28287425bdd0e4a5ac0c15561fd32f4e3212969f252d304a5a48c1548f8da663846d828a1a1e04fd585c7849aca40d6a208f21478028fb3c37ed9b891cfabdb364c265e239f23b669994144d8904a6852529f20bb66e2473eaf6cd908e7c8ed9a618048b9a4177a2b00118005135ae789620c4c68c32487605efab2fc99594590921c997be916654dbde4c7408d70513143b131a3070c2c88929f4240fa220fa2118fc25578fa220fa2110fc2556f70381357acee064ee05326af222be9bb02997c11bc0ea60a7007627c4c4e7d08a7d084456837e3f86e0472ab0acdaff0d90d197f1f57bf0d60a3ec8fe8308ba2a681d8b222559f421095a0df29a1fc7b39713db779c6da9af7799392944b812f98208bd15cc022d45665cafb5c4840581814ac2da948566278ed6c8d1fa60bda449a35bb2f273815bcac44d65c6c6421712656f24485c460ab245d83c84fbe3392d4b027d358922d64b529096a4f12d49830f5225c1288103008cba045c018191f0166a0e598ed32eecb98ebcc20992ee9625690e45fb71e58774b03261349c8849d8d3bb5de13210939ef4951ea0dfaa4c1194ac30813b4625442c362e905256f606152b095bd212b79ee155330a9224ade32642558205e50e6402c353771cfa120fa108896a69bcfa108496a69b49b85810b9ac88c6b26e1493c3e4b4a789b84c19449111091804622021100c0f7630bdb771b3f6bdb764e1c512dd4be40822b457301093134398de769e0b9f42208edcf5275e381327acebc64ebc53264f23d789a84102368e22a89221a0fce5592c0ab756330359564a42ac93c559260de748d70309922d901d08c34458e1acedcf56bff70f986cbff64bff53f9851bff4d99081a0472e03912696873117231170311693114c7b091b648171461b644f6027b00a278770fe8570b776c7696be8564e855fe855825c1233a13420c3ca873a0162738dd67d08a2535db62494d76d221d56057f6b08755210ea932bfb2231e9beb699b0102b68e8007425ed18fa62e351ad7a62c9ad8a25bc97b6104468ae607bc23bd8e1268d91ccd7bd8c9bd8bfbd8b0486a46282740187150e2802c51b512c7d1107d10c871dda91029cb6a1c61d9ae679936a17b201460253567d33ec2a802046d188590b0db99314b104f2c96c2e2a88d76c2c96c2bd2d2a284a977a103ea8b062eb7239ace042beb0a099694d933594c857c8889a6de1a67f8409ea3d0b2d123e4938585b62a635e49326492fe492c105891d108e306aa057203b18f6deb3e8483e8422209e58988a71b1a6b88a64b1a5122b4d65f4c1004a8e0823b4633a42a38b77853e848113c796c34338c688d9e116b6b03b0d585ada964878b5b4b96b6933b0d225ada32682a0c17900ec189061de51c5095c3cf9b2ee992ee97aee95de714bcf946ee9305d12bc017fc089d1035392a2889cdd8197dab2737494a0bc4e6e5c46948cbec8939b8c1cb4af70510742b0df8b4e315160803ab0c545298a89e315130803a45739320c29a8145010e84cd65aca9bd81b95ac2a6f4a54de788c95cdcac8fc860b050e52248f746a69359b1324f584d66909accb9927912a24562646c113e84211f5abe93e8421297a5e5442f950b30cface888604976b11095107d105d104aa1d44539281c200c1453108a6903533d68089d6d81994acd0d656a064275b3e4eb66143948cca48a3850802419828a121e0aeb535fb738140fabf6e64f6e5e39558bd957f6e52281f22f0a983089470113e0b8a05a15a731c534ac0d88d614d2a529a53c534a5c91bc994da91b119129a5182c14a610382878104c84fb7ce24776af3a59750936f97b6f95c8eec88b2a410e22c94c0638fb738140fabf6e64f6e5e39558bd957f6e52281f22f0a9830894840913e0b8a05a15a7318709ec524cd61c27a5384f3c5f425ce13c92499916ee4c22a4a283481c042b2dd42053c2d8ae1e9701a5938a57b8618b64b0b24b0af1a52c30b2bcb0a9618a8cb0a60ac257f0289ba114820726f55e116838dcf3812c2abe6e64e6e5e5105895e57e6e52258523cdc98424942828a3be85a19fd99c6012c0f9cd674fb2cb2b2126d9e3009267ce645875348f4460a2a509622d87a5c039f42108fad2c49f4229f421114bcfc89f421094bcfc29a14ca85cb6127742f0714b870c9a6c7a8657a85f7a8577a852b73517a84c14d4acc08de0514d4229b403d348a388a31c67c9c081f55e3f3213d2fd02af4f5ac149abe3f29103e91c7e4c1cb4ae20516742e0a7d1ce2e656078a2b0b9952ee8f1732972e652678a24614137b893053928cc204d91704094b9f15dc4805d5e2bb2900b911334824b45660272e116b1323718d170f896bbf3647d1fb775ebf358bf352f8951bf34c1b74a3bd48cb0513f42e0ad464cc7771da76c28d6bc7764c775ec775720692381a98220944929061e8565ea5d8a685f6f25c70702059578e0c8764bf17cbc9b6b0f2aaf8e0a440b246b35306912ab0144dd0b41c6ddb8b79d81dd6ac2de74a5bce786b15cb4e49ab891dd6912de7194415140bb6078225558f6c4e3d98d76c4cbd98a3ba103da8a4004e5da70a2425ec0ac8d647832bd3b210979f212f30425e48ac8c88a05520401828b021e0bede55cf9b89723810b1accd764cd75ecd757cd7522163226d6982049445c9062c8586256fca694e2d2ee19b0d73c2c93c2bd3c2b13c2a59b0a319a982a49463e907a0aea05a1273d183e8883e88443e8591a784f12d2b33d84b4716da70f056c15165a3d64b8e5e89458f0551b8e4c1754ad605ff0227340d4f33ca222396058faac88e52111c9ebac582c7d2242a6308652b04145e50a83e1db38d50d8a29fac35434859027914fc8f83260f2250f221416a1422a267b0597558899e94fa7cf98c2f2cba9144cf188aa945cc8a8aa8544b4d25a74b2c12f6561d2ca5205f3c74b24d2f6489d2c8c1604a2905907402074f5960ce4eb0bef52fe7b227ac9e4f5930ce4e474893069d29e00e82b7e52f689c5751d84e59ac788b4af1167a72cc8a8b08c5204a2364513842a025a7483e84210ef56494fbd60cf52b13ef52a7de9e4f0b313d8a6cf52453ef462c92517e2150f6c2d811f1b12ea75847c6908f8cf1753912a24562bf49b15423a6702649b0e85eee272ce04ea2b1a3595a35797ad63b4145a35305c9296414415089d90353552c888a1581670ab2285487c0bfac6bca3cb0beaa659c2448a1460f6256c8289fa160592d471c7db04a135871f694adbcf1c7d934a132248a2369553076528675168399691ff35c4a45567e6b2148a9126e4552cc3811414160a9aab1050529922f9d7c9e414130a9aa462f5333c2a28146210ec415c42fc49c09cc5678932f892f7892c78929939891f124c21d4a1fd4512344b1d7b2242fcb62540e089eab0d43521a869e44f522619a30905289050a4bd94a94f0861fa502e30466ac0b7155f06b29c6b2119a9e233530466a48b7148dcea60e4a52902dd81607904c71b838e493814cfac20034a400678800cc100192299f235209833e942811580b540449281c9c7df445662c4e09d61598a52b313c56625cacc491c1391be44c1de4a166489f0627d42c32667e53ef71885702063578e8c98e8bd8e8b040c64651d3050d28c99205c16c4083fb0ce858ac03828b5ac3ea14a7d427cfa84ba8b5912c751860c95040bc40760a67590701ac1237d61c06a5380d3c484b05a4ae701a4d237c89c068c1744a5d08b0610d2750f960d28ab143e52a87c9f50f930d28a47da93086528a8121501a838005ad61b58397aac586d4ab0da7d61b4c1ab293230b24e5ea4509ec6319250cea4125a160e020787c138dd2b6441b5fc1329428911014825c4572e01b914c1da98608422ee96d8e2456eb2db196db17edb1623094c82248db6260dd2524843d82ba011172072689ee1666b89423813eaabf5165f515ff5158d425327d523ea29844c94320a1c05818cd2dd9c4e240deb21caf389933897b38962944c85fc8e712609d2511ca46081e070cc3617ecb03e35585fb2952d17c99c4f47cac17ec933e35225fb2346a9285e114e40f0395881cc07d8a6181faaac42a34a616e7cfd548985b8c2404a2e0617943a0386b88e7e71b146c7c26be7e6525af23e0104748ae5cdeb62592ac0e7cd613a4a52a6642c953e592a60e7cc88fca617857b830e4a1d89255659540b0373f58550294aa04f95409824cb266e7e44aa04617d2516722d0f7850212ccb130df584b32949664f186f913b0d25231838494270902028c5868566836e0a98cf97b63c2748f1702889571e2c905ebf843c98eb0b4aa6420a463c530741284190b01c39138fd9582934ac3f654a7eca7893d60fd949a934913f6519be14780f060a25c8781fbf7cf828e23c6d9ba2d7828cbf68a390103d28ae5dda0e2475ac0b97d64ce32c1d3211d69f23ad305cbe474430482ab4186050ec578c52c7d1107d10c870d61908075894e0aca7f6559064201d3c53824480537835306712ae8204f118b610b0d8f5f16dbdc7b75b2dbd92dbd7adbd62dbd4fb7546dbd30499287c520fc1aa80f030e6b30f10d2f28616e904ae0465aae09591b2d7c56978fb160ca14fa2d4609530709284250b009f73bac89c4f51b2a91aec89979e146e4207a915cc12f9c45cd09d7d819ccac275f4a4ebe78904c999b591275f189c14ec0ff20762827d4fe4ce04ecab1bc1960dd93c997fc99609d948b98422030ab21d0d5c665e8a389101ac857654bd64d145e2203226a49b384983109514102ac8c5bc85870a9aca2b4e302ee188ed72e4c92e4bcf5eb02c6a788ea32e499fa145ec90140580e5ac18689e3cb7a1f71d286b8f065d2851129481ca456347da512a7722a7702a7692a74c7e091b548179461b544fb027e00a278f2ef24319fb70d286b624582f13d2851a1f4cad0a300483b03a048230ca7a70b816c21e6ba7a5fa7a58d9e5116446d1051c03920506ab3e84511af292428c727477139b6b627517474de30a186462694283d68925567746297028e158c52a7e12a251a9a73899dc0f03ad070e78fa1444766960998ab134ad5a236a531fd48ecd279d9a494cf79172a31848294b01034e8789e0f4419a5ec2141d642dbab76914aad3e9334bcf66979202157b471a9461f4254c0416ea1e2a750f12e87b03c5558794aacd71d293a4a45d0f3cba1e49e3ec8ae878c1c64a450814c43c146840703cd53c3c2f560187edd604f2072d515a403cd53780f354d204f153440f354ccca94a3034836546c2b599a5022ffbc17ded6010c81d7ea46948b6520117fdbc045ff69016bfba2043c46649ea524c245837e985051b6de00e96a7602fdffd60a80b72827b43c8146db6f051b6da41a8e9e8851b6d9853f228b1341d858ce65827cb9e007cb5760148e7d6051d67281355fc809f2e6f027cb9a40ceef688268719983e951c48761dde4e1096ec2b21d5baa4a57b86484b73d096e4ab21c8c03e8c2874a23a481da43b10f0091053d6fc00d96aec036a33ac0ac69e5028bc79014f5bde053d6f481b3f6d10512b3333152a5710ec53b50399525820d5ac420356ca92959524f32a49283ad22c41e307b9288f1205a90ec5bf52bd27fd817fcac30395693fe9127fcf24ff926031228f46305a5288b9204210ec59daab01537ff003706bb00dd3feb03663f97cf85202a6ffbc0a9bfe90372b1a20a457e6676a54bca1d8c37556f9aab04d5959ddfaaf75352d823279aa9ef3552404f1568f9aa8c8484a76083a746c0775668022ffbc2d61565b3bab770b4b41e69008bfede022ffb480b5fdd198a918aaa9458e9161c2c612e658c30cae5892584b0c46183018200c141810280e876696333dead0f8529944a4716d2eecd24a67bc8bb348c3e84a590482c0550e44c508d9a23d1d609ee2ac88ed2eb8b21a92b9e8e924f71227a3a30ec284692370107290f05ae169dd1dc4a3cd82413ab3781486f02788a15cde0492413913781183aa946ac902708b82a783d8522ec74f1b35e5aca45d2c822bcb4a91ab5912917193e1451889435a645bca2e248cac152255a083a43e4b2e820e4952248a0838c2254a11b45ac04b14de00ec5771f466cc62bc57652017238ae98630903ce89034ad69e800ec14cf5591eea5e156440073c800e5d001c9299e914007187a1425091ce083be87a055c7165b52c0ed75596d4a42da93c38cae5b5248ed74896d48c1824a2be481564533744c159f2044ba7631e2d8a0eead2e9d29fd49e3a7f24c4b2452e9c60f7250dba450deda229f50b0516b59650ca50a290fa84f1f50973ea124a2d644fa846108a567047102609864a819cfb1431b564fea9575190ce7c9218d91339f18f81048e8a3688743352262b4fa1b443e5b62505ab0a38d59f2da5f8b5e3e5b24a21e44f96c67885738217ba1da7218a03df2b1a10f56f7ca95ef94f118ac3df292a10f22f7ca30fa1291bd2100d1068d0f148b2089295d897f2ac30bf5694ae949444f252b9360a32294ae304812845110e250ec55c601e0ecd8aa6cac565d5707669506acf41d992ab35230766307f9287a11190d0ec4aee3a0f1458a734ab3c514a78a27844560f14492734913c51183ce9445290580876310641883b2c4a9b561597ab41d94a41ae79076492acd9141d919fe145d08825a876368255ada4ac6378d5b692a56d253c3dcb0da4a4a378c8b6928c3714a1954436643b173948e2a576268c6b054daca95d2952b9237092254ae30a0d20779105990e869fa73d3acd8995aac339b569d66953accf2759984eb324cc9e453acc609825092221df21e00af2158fa220fa2190d0e3522c3db120d758a45ead61ed2a0379e587b24e60a4561ec60fa250ac247b81d8dfe7429adab045d1586b6a94d6d4f19789735b5248ba244d6d4612a253a84198258a2f2083df2b1a10f56f7ca95ef94c3df292a10f22f7ca321c2083d11dfd0e860ab645a95052a84a86c0e1db0a585592a1a5f6d5e25432660de44950c6cb05158385020c0a1e0f78123b15b840235b15b2315af315ac255a98c02940228b15a675050b1a4558293b222401f0a23bd2122db18630d2f6cb1f6b99d659166425653e4aca6095949184e912565192c1448287a1fa42d6d6626c2ac11d9d64693292a4a46b15f29893c230b06dda491d9c89b768c1c84a2003d0897c70c1c71f7b7047bd566e5e9175d7cae04f0eb2c1b979247bd226e5e307292bc810c00f4375f6b8826d89167ac3ca6b209b4a413648a9848904d8c229481704411343a1d6550fca87120e957950c9950bd02cb0a06a6f4aa441d2472a13058128961209815bc0f44a01430d2cd8e15b61616ab34b34a9b6be55fe78d2cc922419134b3182e6944a8889407840dd1dad2cec4c2b562c2cab69674b36cbeabf679a59c94482916967185cc957e088f887810c8e109929ed529fe70c126ceb2b123658db646e1f98f5e9fe53cfd519fe4d330a11f47c24f80e71b342ddf60783ab1fb197c0d918457c86f4f0fe2c16ef923be9225bbe3060d28f01b40290c4188dc4da1c319dae629926297a629626294b19d4588d34da1305852889920bc18cc0f82e7aeb3785c0905d5b2e32bc2b26f0afe90ac6f0a9120b91de14ce70a18e460403c1a36a8bbea71f7d6b8ca6532064bea5ebea52f7d51bea4d23f4a5b082114638742c36af4852d71607626acb5c525a42fdb82f16b8923b13225ae23068d28a81d340ac178e5bb109c4931c09765674732f472912ec91e8e4c2044811544f603a21997ef3c1b8667d4af95a5b8f57b5da5b2938fd922f5a5abda5a9757a8da5a60b8a50caa41402b582082a113ba01e9b20f05f3ee2b24e06e32aca98d211779f3ba5e2a63306e3245ae531f428591204610f0544072dacc4a3b581b24aca5b65a8664481f29333c53865ca70c91b249129c318556943aa903c685c212122136ee24702c11d9d59923a436ed3c6dda5dce94ca1e4923b39136ed182ac9030087815ff90e482f0ac5011338d971b806b8d9658d95f8d95742d534ab52b80518f0d8494c1654a181488b0411e42283403d32897088ec581733ac23b14a47627d00608cc4bce429c08291733911d0d2377185a6943ae9045885c1d5dba0b62e0eccd6b62c8283eb3abcb62b0b62a6ecca2b629821494292902528a3d289a2c5c308620e3a08e0539eac80a5210149329cf22405236bc20a01658104410ec501139c90b62faa1f91a788a4287d61f91a7207e469bc1f91a6b87e469a4290a1e887e469980404fe50157519177de1008562c204180703731376087d1107d10887d0b234fa1207d1107d108c7d0b23c922581481ac33d6b2489484912789224b9244922f7d2249123094d2861d20d81094d0b42c476c13bdc6f69c0ae8d590c8a423c5fe8c5e21913057464463130742b5019d80f05b17d2d601c1c99ad6019160179601616014dc994560130405284f52047d1476113058a0390fa1084a1f5c14f04e119eda2ed1bae170ad6688cab32c91babd70aa31ba9824695a810fe0c3448458a8189a55205b0ee2465aaf61d91631788cb48ec3a691c257d040e92320521518e71e2971db03c19591d0cbc6cc85c767be0560f0648971d8c2f74a12248710625b42c0c7c3903f0d608bed89272acfe994dc6d25c2af64da9a8fb913f0d19aa1435a9161d5bd0e5e6ac0f5755979aa42f353c5e6a60f5748b2aa668050d840dba376815882e0259607c1b12d8294fa120fa11089c8e73cfa11049c8e735949c67e1c0a9756104ba520973fbd8b1ce0a654ba44825c6971a50a9a47e81605da5a86c189476b03763562c8ca4fa690aa6c99bb1912a9b1ba8113a082d08762542d4f96ce28e4e05936ac893d211279f224f30449e4cb26c8b705094a36781d896c145964e4738b0c5c3f65b30c5960c17d0057abb5630c54ff65470c534ae92a342314187210b42033fc3d41c475dc0b26d59127a4224f3e449e60893c9964d9122f4c11a4a1d5464504c14aff0b1f4441f44321c35864d537122a557aa6c8aecbc454a4754d348fd2bd820769190610a8c846c94910d2f28c5ae8e10e05d66b1c2191c217ca1d61c214c89648b842695ea545041e8311da1681bf4581f42408b040f62643a44538161aab88a6488a5f88a5822a5221a153c11ca0d432d54967d0907d08842c103c9692e3d58d7692c9692bdd58a36929a40e942989035e8c86285466d7d8a581704d01ee62ccb718566c1956bccb65ccb5e509587c157ccb5221432399698326956210a00b84044aa807a786be11394b132e9564e52909ca4f5412c4892b966a990c89232e9224e5230a4128a8144010b43fdcd38f41d8f10361989ab3d074a7a0e7cf41cc58b2927aa913d071855e9446890340c0607a30f4517dfce24de6c1666d62277a544f5f3c513d25ab065265d13bc92ccd9144ef1887c944889047c85c232762049a6c4bf7d59269a424d33d68eb0e44ae80ea7cc4a45fbe44934c613ea51e0246e81688149d6220fb1579358fc56883e95107cf220f97441f24b11e46e4307b5285cd11780b076340b55c958a9eaaceba6b57254aae4a795c94b9c1093f8252714922ae4a30c052852d23600f429a059e35dc2df9b235d9635d7a35d622c54c984adf94588d305892b8020675144e1134579e79161e58b981ab58794ab0f27961e4bac3c927303228392312b12942120c4192b10b0aa4ff15301e05a0568a4f50e2f50caddcbf743cf50b0f50a73e6a25749a9dc9832c94081176044a481a9d3554444e6c4b3255b0eb2d8e327a8af8f4af432ac46aab9139932cc92244e630c49286310b43ad463882fd81548ac20bf4a417e7c82fcc48729ba8a9154891bd14d48e4c37b4a960822242d114b450df771244f57beec9083fae6bdbeeb11fca69f2a4489e477dd308dd28cb123ec0b440a35b21f9c6e85c0d1456141fa54b95e283f2e507e4cd1448941f8d1544a200812745c138e4877047091f6c704652b65f44e5e704587045391f517044c1404ad90816f4517844d15b4b442e816278eaacba05297409f2e812e5d0248f1d48ce526ebb261d5251f9a426fa16157c3129e1bf5656e41c5115b2e419476d7e6d579d55610ed5d1494dcf94bc2146e41306912a7c089110393221d0bf81c4a51d5ff032558afa972f277ac578abedf299112914a391fe04c2af4a14942d0a617ae265160639eb099452dc6afbcdaf54e2c445ab93289231cf234909b1c0986c2942f4904a085c152afe1a7ce244daaf4f9934f97aedd606195c6954ee654889b488dfa6dbf260f0a5172a44c017070e3860fa220fa2110fa1646a7e38d42b848db658635fc0327c02ffc02c1427919d64ca70a5208e706c1bf566b7aa709f76c7aa6527d5f52d5e7aa587aa539f7517aa4c15a4a98081914512544d14bc1e4d0c7121ed57a18c9a18bda18afa18a443da44a61369d130769288dd228c191bd0b4b6f3515100e7aaec4ba2d6108359eaba53d573c76126049d5d9b54cc1fc927df913d571869e955e113205c9d8d54090e6c578bd62439a548733c8b76605715de594ce51c92f17914873187d0959e116a05aa99b544dcc2c5e29b201a55b730a56e613cd4766084d5ee3d4d5d04947be916e6118be6942789022885c2a0a81c05b2cf8815d0bd88de2ac0b659e502d967780b659d843cd2604a39e901da1ba20491366101a8a41348c0f4362bd71762045e7f66b8ba5d7173d9e06610295cb43c9d50492022f3f475c5c65cca5133a410d2168c83fc801192fe204346f61b58ab02325f9408c97dea15330efb65c0b6c4d1021937331a928c9122c3866f23d70d8f59aac2fcf57eb8697d70cf46809868c32eded64e19649013f7da3eb8632b6928afd2340992a1db9858bc5364034ab6e614adcc279a8ecc109abdc7a9aba0928f7d22dcc2317cd29491204510b854150300aecff1022d37b00aecfe502bb3f780a83ed869157493d2604518e901c681a205767e612da8a36a42c192690d02d967c408c8aec02d967940b659de02d967630d149d4b79203b43744099c2cc280514561164a90dc8049cef8e85aacaf1956049cef281273bbd671261ceccb81273ba405ff2e8810ffb99a9494e689085285a56a9d0ab403177871619dc4f55aa19d95f897e147a19d6219d4ebb145a513474d306c928e41a14088d903937b2d088b258969cab68a65ada6422c93e459262a394cb4e48edea69d3a61922559816064082716a3b14bf6c2d474a5a8e7ceb6c8934a8d3594c37a4aa2063402a017cb28386d627baab170dace1b52aa2af96f19efeb58386d2692b644e1b46934a57282086a1e895a213c7138d233818e8ac26534a47e67c4c178994cc13299331d1224ca6351292bb8188210b4330ab43185c480bd5e30b2630af630ac630a99017913a64d8bb4c1e04a21a48ba068b02d10a938cd1071a216c2516ad1065d105f21f922f1c9ab04983489434e883488564b2a09a6d0ec6b15b0c56559b2ca5162436873e6d0e60da1c9a370913687186a0944968dce05a2ef0e563e8883e8864386b0c9b68e24742ae511951bd936d1788e848eda269282561840e5a320da15993b8f2aa21a5e53591c48b455eb2326b22fcb2ac4cd299168917664d5fd4c2c74a11b42b06504aec4070fed6cc40659ad5f2935ea5d58c4053fed51c404d38d4a113462ac42c06291f0b3771e946bb3764b375eb37584a253e94514f04d6474c1ce4a286483a067d02d0b9000ccab718b76ccab65cab5f20f322e609aaf69834c943308834c8544c9d35b9c0e0222d9f56d79c0c99c0bf9c0b042f2460d9322028bc2056519d40b07a8562dfadc292db1fad94af57d4b979fad61fad4e92d45fad3058d29ac2067917c410080f850f721337dc485dd5c1b32a54b266faf10bb91cdf4d2504aa9081ec4643c42b337b5e53c58207bc7eba15838182bac15d65153642b05f2b0582b053f2e512b04d29d4a520627042d01c77309de71cd46b9de649de5e9de587d753cd4512e04d6fe4c1dc4a23848a006cd02d094792cc27702946cd396bc2764c275fc2758fcd516fc4c740a170467402b21af5ebbea71f7d6b5956565564bea5ef7d51bea4d23f4aba082114645042b36d3605d2171222357a42c9a42bf01eb1230a64446457f935c8d30a61284290ac118ffb8b1422ae7052e3536d7052b0bfca7536a272e9a9249836a943ac919e0ce6056091a8596f6e03dad9a00d76f6bf6f6b1ddaa2f3e98fe143488cfe054484669716ce36a6d67b2cb6a6a316c9a3a69500103a68c74c852730ca4b270e17f8d8222ca222bf270a77f8a32709a46142328e4e074508abce48d7949895d71c2c6b8e465c2c51128481c745635e525188b701596c9c26b88b5f88b58b1c5108091d34617040f020800b2ba880b98a6c7575398a517574d16e4752dfcac71f4441f443213cc0c448c715ea6b5ea5148c4d1094a228463314273fe7a852c86979a0fa218fa2112625a00156b6107ac107a9956a8c485448409da28cda24481c82982421bf38a45b5a45a89bf26f48510ba317fa13a2ac432abe365b95a62a9b19a8a62a68c048c040aaa38c00c9db8663956b6156b5a0f2c20f29aad28889250e2240e22296b214a1a5e74b41b5a812c341a894da30a6a20a6a131d53e758fa220fa21113d62068fa240fa230fa220fa21213d6207bc1b8a1fa8a1fa58fa22a1cfa668a6).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma part166 {v : V} (h : Model v) (hb : inBox v box166) : False := by
  refine check_ok h [box0, box1, box2, box3, box4, box5, box19, box20, box21, box22, box33, box34, box35, box36, box37, box38, box39, box40, box41, box42, box43, box44, box45, box46, box47, box48, box99, box119, box125, box126, box127, box128, box159, box160, box161, box162, box163, box164, box165] ?_ box166 cert166 hb (by decide +kernel) (by decide +kernel)
  intro b hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part0 h
  · exact part1 h
  · exact part2 h
  · exact part3 h
  · exact part4 h
  · exact part5 h
  · exact part19 h
  · exact part20 h
  · exact part21 h
  · exact part22 h
  · exact part33 h
  · exact part34 h
  · exact part35 h
  · exact part36 h
  · exact part37 h
  · exact part38 h
  · exact part39 h
  · exact part40 h
  · exact part41 h
  · exact part42 h
  · exact part43 h
  · exact part44 h
  · exact part45 h
  · exact part46 h
  · exact part47 h
  · exact part48 h
  · exact part99 h
  · exact part119 h
  · exact part125 h
  · exact part126 h
  · exact part127 h
  · exact part128 h
  · exact part159 h
  · exact part160 h
  · exact part161 h
  · exact part162 h
  · exact part163 h
  · exact part164 h
  · exact part165 h

private def mkV (a b : ℚ) (u : Fin 7 → ℚ) : V :=
  @Fin.addCases 9 7 (fun _ => ℚ)
    (@Fin.addCases 2 7 (fun _ => ℚ) (fun i => if i=0 then a else b) u)
    (fun i => u i*u (i+1))

private lemma mkV_s (a b : ℚ) (u : Fin 7 → ℚ) (i : Fin 7) : s (mkV a b u) i=u i := by
  simp only [s,mkV,mass,cyc,Fin.addCases_left,Fin.addCases_right]
private lemma mkV_A (a b : ℚ) (u : Fin 7 → ℚ) : A (mkV a b u)=a := rfl
private lemma mkV_B (a b : ℚ) (u : Fin 7 → ℚ) : B (mkV a b u)=b := rfl
private lemma mkV_e (a b : ℚ) (u : Fin 7 → ℚ) (i : Fin 7) :
    mkV a b u (edg i)=u i*u (i+1) := by
  simp only [mkV,edg,Fin.addCases_right]

private def perm (j : Fin 7) (r : Bool) (i : Fin 7) : Fin 7 :=
  if r then j+4-i else j+i
private def triple (j : Fin 7) (r : Bool) (i : Fin 7) : Fin 7 :=
  if r then j-i else j+i
private def edgePerm (j : Fin 7) (r : Bool) (i : Fin 7) : Fin 7 :=
  if r then j+3-i else j+i

private lemma perm_bij (j : Fin 7) (r : Bool) : Function.Bijective (perm j r) := by
  refine ⟨?_,Finite.surjective_of_injective ?_⟩ <;>
    intro a b h <;> apply Fin.ext <;> apply congrArg Fin.val at h <;>
    cases r <;> simp only [perm,Bool.false_eq_true,if_false,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat] at h <;> omega

private lemma edgePerm_bij (j : Fin 7) (r : Bool) : Function.Bijective (edgePerm j r) := by
  refine ⟨?_,Finite.surjective_of_injective ?_⟩ <;>
    intro a b h <;> apply Fin.ext <;> apply congrArg Fin.val at h <;>
    cases r <;> simp only [edgePerm,Bool.false_eq_true,if_false,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat] at h <;> omega

private lemma triple_zero (j : Fin 7) (r : Bool) : triple j r 0 = j := by
  cases r <;> simp [triple]

private lemma perm_k (u : Fin 7 → ℚ) (j i : Fin 7) (r : Bool) :
    u (perm j r i)+u (perm j r (i+2))+u (perm j r (i+4)) =
      u (triple j r i)+u (triple j r i+2)+u (triple j r i+4) := by
  cases r
  · simp [perm,triple,add_assoc]
  · have ha : perm j true i=triple j true i+4 := by
      apply Fin.ext
      simp only [perm,triple,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]
      omega
    have hb : perm j true (i+2)=triple j true i+2 := by
      apply Fin.ext
      simp only [perm,triple,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]
      omega
    have hc : perm j true (i+4)=triple j true i := by
      apply Fin.ext
      simp only [perm,triple,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]
      omega
    rw [ha,hb,hc]
    ring

private lemma perm_e (u : Fin 7 → ℚ) (j i : Fin 7) (r : Bool) :
    u (perm j r i)*u (perm j r (i+1)) =
      u (edgePerm j r i)*u (edgePerm j r i+1) := by
  cases r
  · simp [perm,edgePerm,add_assoc]
  · have ha : perm j true i=edgePerm j true i+1 := by
      apply Fin.ext
      simp only [perm,edgePerm,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]
      omega
    have hb : perm j true (i+1)=edgePerm j true i := by
      apply Fin.ext
      simp only [perm,edgePerm,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]
      omega
    rw [ha,hb,mul_comm]

private lemma perm_opposite (j i : Fin 7) (r : Bool) :
    edgePerm j r (i+5)=triple j r i+5 := by
  cases r <;> apply Fin.ext <;>
    simp only [edgePerm,triple,Bool.false_eq_true,if_false,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat] <;> omega

private lemma perm_geom (a b : ℚ) (u : Fin 7 → ℚ) (j : Fin 7) (r : Bool) :
    g (mkV a b (fun i => u (perm j r i))) =
    u (j+1)^2+u (j+3)^2+u (j+5)^2+u (j+6)^2+
      u (j+1)*u (j+6)+u (j+3)*u (j+5)+u (j+5)*u (j+6) := by
  have h1 : perm j true 1=j+3 := by apply Fin.ext; simp only [perm,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]; omega
  have h3 : perm j true 3=j+1 := by apply Fin.ext; simp only [perm,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]; omega
  have h5 : perm j true 5=j+6 := by apply Fin.ext; simp only [perm,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]; omega
  have h6 : perm j true 6=j+5 := by apply Fin.ext; simp only [perm,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]; omega
  cases r
  · simp only [g,mkV_s,perm,Bool.false_eq_true,if_false]
  · simp only [g,mkV_s,h1,h3,h5,h6]
    ring

private lemma perm_orient (u : Fin 7 → ℚ) (j : Fin 7) :
    let r := decide (u j < u (j+4))
    u (perm j r 4) ≤ u (perm j r 0) := by
  dsimp only
  by_cases h : u j < u (j+4)
  · rw [decide_eq_true h]
    have h4 : perm j true 4=j := by
      apply Fin.ext
      simp only [perm,if_true,Fin.val_add,Fin.val_sub,Fin.val_ofNat]
      omega
    have h0 : perm j true 0=j+4 := by simp [perm]
    rw [h4,h0]
    exact h.le
  · rw [decide_eq_false h]
    simpa [perm] using le_of_not_gt h


private def init : Box :=
  (fun i => if i=0 then 22/100 else if i=1 then 1/4 else 0,
   fun i => if i=1 then 7/25 else 13/50)

private lemma massBounds {v : V} (h : Model v) : inBox v init := by
  intro i
  by_cases h0 : i=0
  · subst i
    change (22/100 : ℚ) ≤ A v ∧ A v ≤ 13/50
    exact ⟨by linarith only [h.sumlo,h.bmax],h.amax⟩
  by_cases h1 : i=1
  · subst i
    change (1/4 : ℚ) ≤ B v ∧ B v ≤ 7/25
    exact ⟨by linarith only [h.sumlo,h.ab],h.bmax⟩
  have htwo : 2 ≤ i.val := by
    by_contra! hh
    have hi : i=0 ∨ i=1 := by
      rcases (show i.val=0 ∨ i.val=1 by omega) with hi|hi
      · exact Or.inl (Fin.ext hi)
      · exact Or.inr (Fin.ext hi)
    exact hi.elim h0 h1
  let j : Fin 7 := ⟨i.val-2,by omega⟩
  have he : cyc j=i := by apply Fin.ext; change 2+(i.val-2)=i.val; omega
  simp only [init,h0,h1,if_false]
  rw [← he]
  change (0 : ℚ) ≤ s v j ∧ s v j ≤ 13/50
  have hj := (h.top j).trans (h.kmax.trans h.amax)
  unfold k at hj
  exact ⟨(h.pos j).le,by linarith only [hj,h.pos (j+2),h.pos (j+4)]⟩

end OMA

open OMA in

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro a b u j K₀ E₀ t₀ h₀ X₀ ha hab hb haMax hsum hpos hmass htop hkmax htoplo _
    hE hgeom hcut hrows
  let rev := decide (u j < u (j+4))
  let v := mkV a b (fun i => u (perm j rev i))
  have hvA : A v=a := mkV_A _ _ _
  have hvB : B v=b := mkV_B _ _ _
  have hvS (i : Fin 7) : s v i=u (perm j rev i) := mkV_s _ _ _ _
  have hvK (i : Fin 7) : k v i=K₀ (triple j rev i) := by
    simp only [k,hvS]
    exact perm_k u j i rev
  have hvK0 : k v 0=K₀ j := by rw [hvK,triple_zero]
  have hvEdge (i : Fin 7) : v (edg i)=u (edgePerm j rev i)*u (edgePerm j rev i+1) := by
    exact (mkV_e a b _ i).trans (perm_e u j i rev)
  have hvE : e v=E₀ := by
    simp only [e,hvEdge]
    exact (edgePerm_bij j rev).sum_comp (fun i => u i*u (i+1))
  have hvX : X v=X₀ := by simp [X,hvA,hvB,t,X₀,h₀,t₀]
  have huv : Model v := by
    refine ⟨by rwa [hvA,hvB], by rwa [hvB], by rwa [hvA], by rwa [hvA,hvB], ?_, ?_, ?_,
      by rwa [hvK0,hvA], by rwa [hvA,hvK0], ?_, ?_, by rwa [hvE], ?_, ?_, ?_⟩
    · intro i; rw [hvS]; exact hpos _
    · simp only [hvA,hvB,hvS]
      rw [(perm_bij j rev).sum_comp u]
      exact hmass
    · intro i; rw [hvK,hvK0]; exact htop _
    · simp only [hvS]
      exact perm_orient u j
    · intro i; simpa only [hvS] using mkV_e a b (fun i => u (perm j rev i)) i
    · rw [hvE]
      exact (perm_geom a b u j rev).le.trans hgeom
    · simpa only [hvA,hvB,hvX,hvE,t,t₀] using hcut
    · intro i
      have hk : 0 < K₀ (triple j rev i) := by
        dsimp only [K₀]
        linarith only [hpos (triple j rev i),hpos (triple j rev i+2),hpos (triple j rev i+4)]
      have hb0 : 0 < b := ha.trans_le hab
      simp only [hvA,hvB,hvX,hvK,hvE,hvEdge,perm_opposite]
      have hr := hrows (triple j rev i)
      dsimp only at hr ⊢
      have e1 : 1-(1/2-b)/K₀ (triple j rev i) =
          (1/2-a-(1-a-b-K₀ (triple j rev i)))/K₀ (triple j rev i) := by
        field_simp; ring
      have e2 : 1-(1/2-a)/K₀ (triple j rev i) =
          (1/2-b-(1-a-b-K₀ (triple j rev i)))/K₀ (triple j rev i) := by
        field_simp; ring
      have e3 : 1-(1/2-K₀ (triple j rev i))/b =
          (1/2-a-(1-a-b-K₀ (triple j rev i)))/b := by
        field_simp; ring
      have hw : w v i=1-a-b-K₀ (triple j rev i) := by
        linarith only [seven v i, show A v+B v+(∑ j,s v j)=1 from by
          simp only [hvA,hvB,hvS]; rwa [(perm_bij j rev).sum_comp u], hvA,hvB,hvK i]
      rw [e1,e2,e3,hw]
      simpa only [low,frac,t,t₀,h₀,add_assoc,show (5:Fin 7)+1=6 by decide] using hr
  have hfit : fit init box166 = true := by decide +kernel
  have hf : ∀ i, (box166).1 i ≤ init.1 i ∧ init.2 i ≤ (box166).2 i :=
    fit_ok hfit
  exact part166 huv (fun i => ⟨(hf i).1.trans (massBounds huv i).1,
    (massBounds huv i).2.trans (hf i).2⟩)


