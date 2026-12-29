import OMAReductions.R_mo_446494_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-446494.R3.H2.R1.H2.R1.H2.R1.H1.R1 of step mo-446494.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_446494_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-
The identity gives two complementary integer polynomials. Put
D = 3^(2n+1), g = 2s − Df, and T = 32(3X+4)(3^p c)^3. Then

    P = f (D^3 f^2 + a^2),        T − P = g (g^2 + 3b^2).

For fixed p, n, c and P we can use the finite lists of ordered factor
pairs of P and T − P. From a choice of two pairs we recover 2s, a^2
and 3b^2. The last two tests ask if a^2 and 9b^2 are squares. The
nonzero and degree conditions follow from primitivity and positivity
of the top coefficients of sums of squares. P still ranges over
arbitrary integer polynomials.

We restrict both lists before applying these tests. The original
one-half weight window is retained. A second slope compares the
deficits v+1/3 for s with the deficits u for f. We obtain a nonzero
initial part for s by Markoff descent. If the initial part of f is
constant, a binary norm gives the parity and size conditions of H1.
Otherwise the nonconstant part meets the same slope and yields the
multiple of three and the deficit bound in H2. At v=p, both outer
degree bounds must be equalities.

The residue calculation on inputs 3j and the two consecutive weighted
parts exclude p ≤ 3 outright. In the degree-five case the first part
forces a factor C c + C d X^3. Its square would have to divide a
nonzero cubic in the next part. See firstFive and secondFive.
-/

open Polynomial

private abbrev K := ZMod 3

private lemma vanish (s w a b : ℤ) (hs : ¬ 3 ∣ s)
    (h : 3 ∣ (s+w)*a^2+(s-w)*b^2+2*s*w^2) : 3 ∣ w ∧ 3 ∣ a ∧ 3 ∣ b := by
  have aux : ∀ x y z u : K, x ≠ 0 → (x+y)*z^2+(x-y)*u^2+2*x*y^2=0 →
      y=0 ∧ z=0 ∧ u=0 := by decide
  have eq (v : ℤ) : (v:K) = 0 ↔ 3 ∣ v := by simpa using ZMod.intCast_zmod_eq_zero_iff_dvd v 3
  rw [← eq] at hs h
  push_cast at h
  simpa only [eq] using aux s w a b hs h

private lemma extra (j c s w a b : ℤ) (hc : ¬ 3 ∣ c) (hs : 3 ∣ s-c)
    (he : 3*((s+w)*a^2+(s-w)*b^2+2*s*w^2)=32*(9*j+4)*c^3-2*s^3) :
    3 ∣ w ∧ 3 ∣ a ∧ 3 ∣ b ∧ 9 ∣ s-(4+3*j)*c := by
  have hn : ¬ 3 ∣ s := by omega
  obtain ⟨d,hd⟩ := hs
  have h : 3 ∣ (s+w)*a^2+(s-w)*b^2+2*s*w^2 := by
    refine ⟨(32*j+14)*c^3-2*c^2*d-6*c*d^2-6*d^3, ?_⟩
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    rw [he,show s=c+3*d by omega]
    ring
  obtain ⟨hw,ha,hb⟩ := vanish _ _ _ _ hn h
  refine ⟨hw,ha,hb,?_⟩
  obtain ⟨w',rfl⟩ := hw
  obtain ⟨a',rfl⟩ := ha
  obtain ⟨b',rfl⟩ := hb
  have h' : 3 ∣ 2*c^2*(d-(1+j)*c) := by
    refine ⟨(10*j+4)*c^3-2*c*d^2-2*d^3-
      ((s+3*w')*a'^2+(s-3*w')*b'^2+2*s*w'^2), ?_⟩
    rw [show s=c+3*d by omega] at he ⊢
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination he
  have hp : Prime (3:ℤ) := by norm_num
  have hl := (hp.dvd_or_dvd h').resolve_left (fun hc' =>
    hc (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hc').resolve_left (by decide))))
  obtain ⟨t,ht⟩ := hl
  refine ⟨t,?_⟩
  linear_combination hd+3*ht


private def sampled (p : ℕ) (s : ℤ[X]) : Prop :=
  ∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ)

private lemma getVal (s : ℤ[X]) (p j : ℕ) (v : ℤ)
    (h : s.eval₂ (Int.castRingHom ℚ) (((9*j:ℕ):ℚ)/3) = (3:ℚ)^p * (v:ℚ)) :
    s.eval (3*j:ℤ) = (3:ℤ)^p * v := by
  rw [show ((9*j:ℕ):ℚ)/3=Int.castRingHom ℚ (3*j:ℤ) by simp only [Int.coe_castRingHom]; push_cast; ring,
    eval₂_at_apply,Int.coe_castRingHom] at h
  change ((s.eval (3*j:ℤ):ℤ) : ℚ) = _ at h
  exact_mod_cast h

private lemma normalized (p n : ℕ) (s f a b : ℤ[X]) (c : ℤ) :
    let w := 3^(2*n+1)*f-s
    let B := 3^(n+1)*b
    f*(a-B)*(a+B) = 32*(3*X+4)*(3^p*C c)^3-2*s*(s^2+3*w^2+3*b^2) →
    (s+w)*a^2+(s-w)*B^2+2*3^(2*n+2)*s*w^2 =
      3^(2*n+1)*(32*(3*X+4)*(3^p*C c)^3-2*s^3) := by
  intro w B h
  have he : s+w=3^(2*n+1)*f := by unfold w;ring
  rw [show s-w=2*s-(s+w) by ring, he]
  unfold B at *
  linear_combination 3^(2*n+1)*h

private lemma grid (p n : ℕ) (s f a b : ℤ[X]) (c : ℤ) (hc : ¬ 3 ∣ c)
    (hs : ∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) :
    let w := 3^(2*n+1)*f-s
    let B := 3^(n+1)*b
    sampled p w → sampled (n+1+p) a → sampled p b →
    f*(a-B)*(a+B) = 32*(3*X+4)*(3^p*C c)^3-2*s*(s^2+3*w^2+3*b^2) →
    ∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*j:ℤ) - 3^p*((4+3*j)*c) ∧
      (3:ℤ)^(p+1) ∣ w.eval (3*j:ℤ) ∧
      (3:ℤ)^(n+1+p+1) ∣ a.eval (3*j:ℤ) ∧ (3:ℤ)^(p+1) ∣ b.eval (3*j:ℤ) := by
  intro w B hw ha hb h j
  obtain ⟨S,hS,hcS⟩ := hs (9*j)
  obtain ⟨W,hW⟩ := hw (9*j)
  obtain ⟨A,hA⟩ := ha (9*j)
  obtain ⟨D,hD⟩ := hb (9*j)
  have hs' := getVal _ _ _ _ hS
  have hw' := getVal _ _ _ _ hW
  have ha' := getVal _ _ _ _ hA
  have hb' := getVal _ _ _ _ hD
  have e := congrArg (eval (3*j:ℤ)) (normalized p n s f a b c h)
  change eval (3*j:ℤ) ((s+w)*a^2+(s-w)*(3^(n+1)*b)^2+2*3^(2*n+2)*s*w^2) = _ at e
  simp only [eval_pow,eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_ofNat,hs',hw',ha',hb'] at e
  have hcS' : 3 ∣ S-c := by
    push_cast at hcS
    rw [show S-c=S-(9*(j:ℤ)+4)*c+3*((3*(j:ℤ)+1)*c) by ring]
    exact dvd_add hcS (dvd_mul_right _ _)
  have hev : 3*((S+W)*A^2+(S-W)*D^2+2*S*W^2)=32*(9*(j:ℤ)+4)*c^3-2*S^3 := by
    apply mul_left_cancel₀ (show (3:ℤ)^(2*n+1+3*p) ≠ 0 by positivity)
    linear_combination e
  obtain ⟨h₁,h₂,h₃,h₄⟩ := extra j c S W A D hc hcS' hev
  rw [hs',hw',ha',hb',← mul_sub,pow_add (3:ℤ) p 2,pow_add (3:ℤ) p 1,
    pow_add (3:ℤ) (n+1+p) 1,pow_one]
  exact ⟨mul_dvd_mul_left _ h₄,mul_dvd_mul_left _ h₁,
    mul_dvd_mul_left _ h₂,mul_dvd_mul_left _ h₃⟩

private lemma onF (p n : ℕ) (s f : ℤ[X]) (c : ℤ)
    (hn : 2*n+1 < p) (j : ℕ)
    (hs : (3:ℤ)^(p+2) ∣ s.eval (3*j:ℤ) - 3^p*((4+3*j)*c))
    (hw : (3:ℤ)^(p+1) ∣ (3^(2*n+1)*f-s).eval (3*j:ℤ)) :
    (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval (3*j:ℤ) - 3^(p-(2*n+1))*c := by
  simp only [eval_mul,eval_pow,eval_ofNat,eval_sub] at hw
  have h₁ := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : p+1 ≤ p+2)) hs
  have h := dvd_add (dvd_add hw h₁) (dvd_mul_right ((3:ℤ)^(p+1)) ((1+j)*c))
  apply (mul_dvd_mul_iff_left (show (3:ℤ)^(2*n+1) ≠ 0 by positivity)).mp
  rw [← pow_add,show 2*n+1+(p-(2*n+1)+1)=p+1 by omega,mul_sub,← mul_assoc _ _ c,
    ← pow_add, show 2*n+1+(p-(2*n+1))=p by omega]
  convert h using 1
  ring

private lemma coeffs (f : ℤ[X]) (c : ℤ) (d : ℕ)
    (hd : 0 < d)
    (h : ∀ j : ℕ, (3:ℤ)^(d+1) ∣ f.eval (3*j:ℤ) - 3^d*c) :
    3 ∣ f.coeff 1 ∧ (2 ≤ d → 9 ∣ f.coeff 1 ∧ 3 ∣ f.coeff 2) := by
  have shift (j : ℕ) : (3:ℤ)^(d+1) ∣
      ((f.divX.divX.divX.eval (3*j:ℤ)*(3*j)+f.coeff 2)*(3*j)+f.coeff 1)*(3*j) := by
    have hh := dvd_sub (h j) (h 0)
    rw [sub_sub_sub_cancel_right,Nat.cast_zero,mul_zero,← coeff_zero_eq_eval_zero] at hh
    have split (p : ℤ[X]) : p.eval (3*j:ℤ) = p.divX.eval (3*j:ℤ)*(3*j)+p.coeff 0 := by
      simpa only [eval_add,eval_mul,eval_X,eval_C] using
        congrArg (eval (3*j:ℤ)) p.divX_mul_X_add.symm
    rw [split f, split f.divX, split f.divX.divX, add_sub_cancel_right] at hh
    simpa only [coeff_divX] using hh
  have h1 := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 2 ≤ d+1)) (shift 1)
  norm_num at h1
  refine ⟨by omega,fun e => ?_⟩
  have g1 := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 3 ≤ d+1)) (shift 1)
  have g2 := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 3 ≤ d+1)) (shift 2)
  norm_num at g1 g2
  constructor <;> omega

private lemma frestr (f : ℤ[X]) (c : ℤ) (d r u : ℕ) (hu : 0 < u) (hud : u ≤ d)
    (hd : d ≤ 2) (hr : 0 < r) (hz : ¬ (3:ℤ)^(d-u+1) ∣ f.coeff r)
    (h : ∀ j : ℕ, (3:ℤ)^(d+1) ∣ f.eval (3*j:ℤ) - 3^d*c) :
    u < r := by
  obtain ⟨h₁,h₂⟩ := coeffs f c d (by omega) h
  by_contra! le
  apply hz
  interval_cases d <;> interval_cases u <;> interval_cases r <;> norm_num at * <;> tauto


/- Two consecutive weighted parts. Adapted from the one-part construction
in the parent reduction by @MonMothma1ABY. The variable in each output
now records the original X exponent. The weight of 3 is at least two,
so a carry never affects either of these two parts. -/
private abbrev R := K[X]

private noncomputable def saveAt (d g i : ℕ) (c : ℤ) : R :=
  if d=g then monomial i (c:K) else 0

private inductive Jet (l x : ℕ) : ℕ → ℤ[X] → R → R → Prop
  | zero (d : ℕ) : Jet l x d 0 0 0
  | atom (d i j : ℕ) (c : ℤ) (h : d ≤ j*l+i*x) :
      Jet l x d (monomial i (3^j*c)) (saveAt d (j*l+i*x) i c) (saveAt (d+1) (j*l+i*x) i c)
  | add {d : ℕ} {u v : ℤ[X]} {a a' b b' : R} :
      Jet l x d u a a' → Jet l x d v b b' → Jet l x d (u+v) (a+b) (a'+b')

variable {l x d e : ℕ} {u v : ℤ[X]} {a a' b b' : R}

private lemma Jet.neg (h : Jet l x d u a a') : Jet l x d (-u) (-a) (-a') := by
  induction h with
  | zero => simp;exact zero _
  | atom i j c hg =>
    simpa [saveAt,apply_ite (fun r : R => -r)] using atom (l:=l) (x:=x) d i j (-c) hg
  | add h g ih ig => simpa only [neg_add] using ih.add ig

private lemma Jet.sub (h : Jet l x d u a a') (g : Jet l x d v b b') :
    Jet l x d (u-v) (a-b) (a'-b') := by simpa only [sub_eq_add_neg] using h.add g.neg

private lemma savedProd {i j s t : ℕ} (c f : ℤ) (hs : d ≤ s) (ht : e ≤ t) :
    saveAt (d+e) (s+t) (i+j) (c*f)=saveAt d s i c*saveAt e t j f ∧
    saveAt (d+e+1) (s+t) (i+j) (c*f)=saveAt (d+1) s i c*saveAt e t j f+
      saveAt d s i c*saveAt (e+1) t j f := by
  unfold saveAt
  by_cases h : d=s
  · subst s
    by_cases h : e=t
    · subst t; simp [monomial_mul_monomial]
    · simp [h,show d+e+1=d+t ↔ e+1=t by omega,monomial_mul_monomial]
  · by_cases g : e=t
    · subst t
      simp [h,show d+e+1=s+e ↔ d+1=s by omega]
      split <;> simp [monomial_mul_monomial]
    · simp [h,g,show d+e ≠ s+t by omega,show d+e+1 ≠ s+t by omega]

private lemma Jet.mul (h : Jet l x d u a a') (g : Jet l x e v b b') :
    Jet l x (d+e) (u*v) (a*b) (a'*b+a*b') := by
  induction h with
  | zero => simp;exact zero _
  | add h h' ih ih' =>
    rw [add_mul,add_mul,add_mul,add_mul,add_add_add_comm (_*b) (_*b)]
    exact ih.add ih'
  | atom i j c hs =>
    induction g with
    | zero => simp;exact zero _
    | add g g' ig ig' =>
      rw [mul_add,mul_add,mul_add,mul_add,add_add_add_comm (_*_) (_*_)]
      exact ig.add ig'
    | atom k r f ht =>
      obtain ⟨h₁,h₂⟩ := savedProd (i:=i) (j:=k) c f hs ht
      rw [monomial_mul_monomial,mul_mul_mul_comm,← pow_add,← h₁,← h₂,
        show j*l+i*x+(r*l+k*x)=(j+r)*l+(i+k)*x by ring]
      exact atom _ _ _ _ (by rw [add_mul,add_mul];omega)

private lemma Jet.sq (h : Jet l x d u a a') :
    Jet l x (2*d) (u^2) (a^2) (2*a*a') := by
  rw [two_mul,pow_two,pow_two,show 2*a*a'=a'*a+a*a' by ring]
  exact h.mul h

private lemma Jet.cube (h : Jet l x d u a a') :
    Jet l x (3*d) (u^3) (a^3) 0 := by
  have eq : 2*a*a'*a+a^2*a'=0 := by
    rw [show 2*a*a'*a+a^2*a'=3*(a^2*a') by ring,show (3:R)=0 by
      simpa only [map_ofNat,map_zero] using congrArg C (show (3:K)=0 by decide),zero_mul]
  rw [show 3*d=2*d+d by omega,pow_succ,pow_succ,← eq]
  exact h.sq.mul h

private lemma Jet.later (h : Jet l x d u a a') (ht : e+1 < d) :
    Jet l x e u 0 0 := by
  induction h with
  | zero => exact zero _
  | atom i j c hg =>
    simpa only [saveAt,if_neg (by omega : e ≠ j*l+i*x),if_neg (by omega : e+1 ≠ j*l+i*x)]
      using atom (l:=l) (x:=x) e i j c (by omega)
  | add h g ih ig => simpa using ih.add ig

private lemma Jet.shift (h : Jet l x d u a a') (ht : e+1 = d) :
    Jet l x e u 0 a := by
  induction h with
  | zero => exact zero _
  | atom i j c hg =>
    subst d
    simpa only [saveAt,if_neg (by omega : e ≠ j*l+i*x)]
      using atom (l:=l) (x:=x) e i j c (by omega)
  | add h g ih ig => simpa using ih.add ig

private lemma Jet.move (h : Jet l x d u a a') (ht : d=e) : Jet l x e u a a' := ht ▸ h

private lemma selAdd (t : ℕ) (a b c d : R) :
    (if t=0 then a+c else b+d)=(if t=0 then a else b)+(if t=0 then c else d) := by split <;> rfl

private lemma Jet.place (h : Jet l x d u a a') (t : ℕ) (ht : t ≤ 1)
    (i : ℕ) (hi : (if t=0 then a else a').coeff i ≠ 0) :
    ∃ j, j*l+i*x=d+t := by
  induction h with
  | zero => simp at hi
  | atom r s c hs =>
    refine ⟨s,?_⟩
    by_contra hn
    have ne : r≠i ∨ d+t ≠ s*l+r*x := by
      by_cases he : r=i
      · subst r;exact Or.inr (Ne.symm hn)
      exact Or.inl he
    interval_cases t <;> rcases ne with ne|ne <;> simp_all [saveAt]
    all_goals split at hi <;> simp_all [coeff_monomial]
  | add h g ih ig =>
    rw [selAdd,coeff_add] at hi
    by_contra h'
    simp [Classical.not_not.mp (mt ih h'), Classical.not_not.mp (mt ig h')] at hi

private lemma Jet.get (hl : 2 ≤ l) (h : Jet l x d u a a') (t : ℕ) (ht : t ≤ 1)
    (i j : ℕ) (he : j*l+i*x=d+t) :
    ∃ c : ℤ, u.coeff i=3^j*c ∧ (if t=0 then a else a').coeff i=(c:K) := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | atom r s c hs =>
    have opt : (if t=0 then saveAt d (s*l+r*x) r c else saveAt (d+1) (s*l+r*x) r c) =
        saveAt (d+t) (s*l+r*x) r c := by interval_cases t <;> simp
    rw [opt]
    by_cases hi : r=i
    · subst r
      have hjs : j ≤ s := by
        by_contra! hn
        have hx := Nat.mul_le_mul_right l hn
        rw [Nat.succ_mul] at hx
        omega
      rcases hjs.eq_or_lt with rfl|hj
      · exact ⟨c,by simp [saveAt,he]⟩
      have hlt := Nat.mul_lt_mul_of_pos_right hj (by omega : 0 < l)
      have hn : d+t ≠ s*l+i*x := by omega
      obtain ⟨z,hz⟩ := dvd_trans (pow_dvd_pow (3:ℤ) hj) (dvd_mul_right _ c)
      refine ⟨3*z,?_,?_⟩
      · simp [hz,pow_succ,mul_assoc]
      · simp only [saveAt,if_neg hn,coeff_zero,Int.cast_mul,Int.cast_ofNat,
          show (3:K)=0 by decide,zero_mul]
    · exact ⟨0,by simp [coeff_monomial,hi],by unfold saveAt;split <;> simp [coeff_monomial,hi]⟩
  | add h g ih ig =>
    obtain ⟨s,hs,es⟩ := ih
    obtain ⟨w,hw,ew⟩ := ig
    exact ⟨s+w,by rw [coeff_add,hs,hw,mul_add],by rw [selAdd,coeff_add,es,ew,Int.cast_add]⟩

private lemma Jet.z (hl : 2 ≤ l) (h : Jet l x d 0 a a') : a=0 ∧ a'=0 := by
  have eq (t : ℕ) (ht : t ≤ 1) : (if t=0 then a else a')=0 := by
    ext i
    rw [coeff_zero]
    by_contra hn
    obtain ⟨j,hj⟩ := h.place t ht i hn
    obtain ⟨c,hc,hc'⟩ := h.get hl t ht i j hj
    rw [coeff_zero,eq_comm] at hc
    exact hn (by rw [hc',(mul_eq_zero.mp hc).resolve_left (by positivity),Int.cast_zero])
  exact ⟨by simpa using eq 0 (by decide),by simpa using eq 1 le_rfl⟩

private lemma Jet.unique (hl : 2 ≤ l) (h : Jet l x d u a a') (h' : Jet l x d u b b') :
    a=b ∧ a'=b' := by
  have hh := h.sub h'
  rw [sub_self] at hh
  simpa only [sub_eq_zero] using hh.z hl
private def bound (l x d : ℕ) (u : ℤ[X]) : Prop :=
  ∀ i j : ℕ, j*l+i*x < d → (3:ℤ)^(j+1) ∣ u.coeff i

private lemma Jet.liftBound (hl : 2 ≤ l) (h : Jet l x d u 0 a') : bound l x (d+1) u := by
  intro i j he
  have hf : ∃ z, Jet l x (j*l+i*x) u 0 z := by
    rcases (show j*l+i*x ≤ d by omega).eq_or_lt with ht|ht
    · exact ⟨_,h.move ht.symm⟩
    rcases (show j*l+i*x+1 ≤ d by omega).eq_or_lt with hg|hg
    · exact ⟨_,h.shift hg⟩
    exact ⟨_,h.later hg⟩
  obtain ⟨z,hz⟩ := hf
  obtain ⟨c,hc,he⟩ := hz.get hl 0 (by decide) i j rfl
  have hd : (3:ℤ) ∣ c := by
    simp only [if_true,coeff_zero,eq_comm] at he
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp he
  rw [hc,pow_succ]
  exact mul_dvd_mul_left _ hd

private lemma hasJet (hl : 0 < l) (h : bound l x d u) : ∃ a b, Jet l x d u a b := by
  classical
  have mono (i : ℕ) : ∃ a b, Jet l x d (monomial i (u.coeff i)) a b := by
    have hej : ∃ j : ℕ, d ≤ j*l+i*x := ⟨d,by have := Nat.le_mul_of_pos_right d hl;omega⟩
    let j := Nat.find hej
    have hj : d ≤ j*l+i*x := Nat.find_spec hej
    have hd : (3:ℤ)^j ∣ u.coeff i := by
      by_cases hz : j=0
      · simp [hz]
      have ht : (j-1)*l+i*x < d := lt_of_not_ge (Nat.find_min hej (show j-1<j by omega))
      have hh := h i (j-1) ht
      rwa [show j-1+1=j by omega] at hh
    obtain ⟨c,hc⟩ := hd
    rw [hc]
    exact ⟨_,_,Jet.atom _ _ _ _ hj⟩
  have sums (s : Finset ℕ) : ∃ a b, Jet l x d (∑ i ∈ s, monomial i (u.coeff i)) a b := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact ⟨_,_,Jet.zero _⟩
    | @insert i s hi ih =>
      obtain ⟨a,a',ha⟩ := mono i
      obtain ⟨b,b',hb⟩ := ih
      rw [Finset.sum_insert hi]
      exact ⟨_,_,ha.add hb⟩
  rw [u.as_sum_range]
  exact sums _


private lemma liftBinary {z w : ℤ[X]} {c c' f f' r r' : R} {m : ℕ}
    (hl : 2 ≤ l)
    (hz : Jet l x m z c c') (hw : Jet l x m w f f')
    (hc : ∀ a b : R, c*a^2+f*b^2=0 → a=0 ∧ b=0)
    (hr : Jet l x (m+2*d) (z*u^2+w*v^2) r r') :
    ∃ a a' b b', Jet l x d u a a' ∧ Jet l x d v b b' ∧ c*a^2+f*b^2=r ∧
      c'*a^2+c*(2*a*a')+(f'*b^2+f*(2*b*b'))=r' := by
  have hpos : 0 < l := by omega
  suffices (∃ a a', Jet l x d u a a') ∧ ∃ b b', Jet l x d v b b' by
    obtain ⟨⟨a,a',ha⟩,b,b',hb⟩ := this
    exact ⟨a,a',b,b',ha,hb,((hz.mul ha.sq).add (hw.mul hb.sq)).unique hl hr⟩
  induction d generalizing r r' with
  | zero =>
    exact ⟨hasJet hpos (fun _ _ h => False.elim (by omega)),hasJet hpos (fun _ _ h => False.elim (by omega))⟩
  | succ d ih =>
    have he := hr.later (show m+2*d+1 < m+2*(d+1) by omega)
    obtain ⟨⟨a,a',ha⟩,b,b',hb⟩ := ih he
    obtain ⟨rfl,rfl⟩ := hc a b (((hz.mul ha.sq).add (hw.mul hb.sq)).unique hl he).1
    exact ⟨hasJet hpos (ha.liftBound hl),hasJet hpos (hb.liftBound hl)⟩


-- Anisotropy at the origin lifts the weight bounds on both arguments.
private lemma binaryZero (F G : R) (hf : F.eval 0 ≠ 0) (hg : G.eval 0=F.eval 0)
    (a b : R) (h : F*a^2+G*b^2=0) : a=0 ∧ b=0 := by
  have both (A B : R) (he : F*A^2+G*B^2=0) : X ∣ A ∧ X ∣ B := by
    have eh := congrArg (eval 0) he
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,hg,← mul_add,eval_zero] at eh
    obtain ⟨h₁,h₂⟩ := (by decide : ∀ x y : K, x^2+y^2=0 → x=0 ∧ y=0) _ _
      ((mul_eq_zero.mp eh).resolve_left hf)
    exact ⟨X_dvd_iff.mpr ((coeff_zero_eq_eval_zero A).trans h₁),
      X_dvd_iff.mpr ((coeff_zero_eq_eval_zero B).trans h₂)⟩
  have allpow (i : ℕ) : X^i ∣ a ∧ X^i ∣ b := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
      have h' := h
      rw [hu,hv] at h'
      obtain ⟨h₁,h₂⟩ := both u v (by
        apply mul_left_cancel₀ (show ((X:R)^i)^2 ≠ 0 by exact pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
        linear_combination h')
      rw [hu,hv,pow_succ]
      exact ⟨mul_dvd_mul_left _ h₁,mul_dvd_mul_left _ h₂⟩
  constructor
  · ext i
    rw [coeff_zero]
    exact X_pow_dvd_iff.mp (allpow (i+1)).1 _ (by omega)
  · ext i
    rw [coeff_zero]
    exact X_pow_dvd_iff.mp (allpow (i+1)).2 _ (by omega)

private lemma Jet.mono (l x i j : ℕ) (c : ℤ) :
    Jet l x (j*l+i*x) (monomial i (3^j*c)) (monomial i (c:K)) 0 := by
  simpa [saveAt] using Jet.atom (l:=l) (x:=x) _ i j c le_rfl

private lemma constantJet (l x n : ℕ) (c : ℤ) :
    Jet l x (n*l) (3^n*C c) (C (c:K)) 0 := by
  simpa using Jet.mono l x 0 n c

private lemma factorJet (l x n : ℕ) : Jet l x (n*l) (3^n) 1 0 := by
  simpa using constantJet l x n 1

private lemma liftC (l x : ℕ) (c : ℤ) :
    Jet l x 0 (C c) (C (c:K)) 0 := by simpa using constantJet l x 0 c

private lemma fromTerm (l x : ℕ) : Jet l x x X X 0 := by
  simpa [monomial_one_right_eq_X_pow] using Jet.mono l x 1 0 1

private lemma fromThree (l x : ℕ) : Jet l x l 3 1 0 := by
  simpa using factorJet l x 1

private lemma small (l x : ℕ) : Jet l x 0 2 (-1) 0 := by
  simpa only [map_ofNat,Int.cast_ofNat,show (2:K)= -1 by decide,map_neg,map_one]
    using liftC l x 2

private lemma cubicGap {p k : ℕ} (hk : 1 ≤ k) (hx : 2 ≤ x)
    (c : ℤ) (s : ℤ[X]) (H I J : R)
    (hs : Jet (3*k) x (p*(3*k)+k) (s-3^p*C c) H I)
    (hu : Jet (3*k) x (p*(3*k)) (s-3^p*C c) 0 J) :
    Jet (3*k) x (3*(p*(3*k))+3*k)
      (32*(3*X+4)*(3^p*C c)^3-2*s^3) (H^3) ((C (c:K))^2*J) := by
  let D := (3:ℤ[X])^p*C c
  let h := s-D
  let l := 3*k
  let m := p*l
  have ht := constantJet l x p c
  have h3 := fromThree l x
  have h7 : Jet l x 0 7 1 0 := by
    simpa only [map_ofNat, Int.cast_ofNat,show (7:K)=1 by decide,map_one] using liftC l x 7
  have h16 : Jet l x 0 16 1 0 := by
    simpa only [map_ofNat, Int.cast_ofNat,show (16:K)=1 by decide,map_one] using liftC l x 16
  have h₀ := ((h3.sq.mul h7).mul ht.cube).later (e:=3*m+l) (by dsimp [m,l];omega)
  have h₁ := (((h3.mul h16).mul (fromTerm l x)).mul ht.cube).later (e:=3*m+l)
    (by dsimp [m,l];omega)
  have h₂ := ((h3.mul ht.sq).mul hu).move (show l+2*m+m=3*m+l by omega)
  have h₃ := ((h3.mul ht).mul hs.sq).later (e:=3*m+l) (by dsimp [m,l];omega)
  have h₄ := hs.cube.move (show 3*(p*(3*k)+k)=3*m+l by dsimp [m,l];omega)
  have hsum := (small l x).mul (((h₀.add h₁).sub h₂).sub (h₃.add h₄))
  simp only [zero_add,one_mul,mul_zero,zero_mul,add_zero,zero_sub,neg_one_mul] at hsum
  convert hsum using 1
  all_goals ring

private lemma over3 (p n k x : ℕ) (hk : 1 ≤ k) (hx : 2 ≤ x)
    (c : ℤ) (hc : ¬ (3:ℤ) ∣ c) (s f a b : ℤ[X]) (H I J F L : R)
    (hs : Jet (3*k) x (p*(3*k)+k) (s-3^p*C c) H I)
    (hu : Jet (3*k) x (p*(3*k)) (s-3^p*C c) 0 J)
    (hF : Jet (3*k) x (p*(3*k)) (3^(2*n+1)*f) F L)
    (hf : F.eval 0 = (c:K)) :
    let w := 3^(2*n+1)*f-s
    let B := 3^(n+1)*b
    let D := C (c:K)
    f*(a-B)*(a+B) = 32*(3*X+4)*(3^p*C c)^3-2*s*(s^2+3*w^2+3*b^2) →
    ∃ A A' E E', Jet (3*k) x ((p+n+1)*(3*k)) a A A' ∧
      Jet (3*k) x ((p+n+1)*(3*k)) B E E' ∧
      F*A^2+(D-(F-D))*E^2=H^3+D*(F-D)^2 ∧
      L*A^2+F*(2*A*A')+((J-(L-J))*E^2+(D-(F-D))*(2*E*E')) =
        D^2*J+(J*(F-D)^2+D*(2*(F-D)*(L-J))) := by
  intro w B D he
  let l := 3*k
  let m := p*l
  have hz : Jet l x m s D J := by
    have h := (constantJet l x p c).add hu
    rw [add_sub_cancel,add_zero,zero_add] at h
    exact h
  have hw := hF.sub hz
  have hg := hz.sub hw
  have h0 := cubicGap hk hx c s H I J hs hu
  have h1 := ((fromThree l x).mul ((small l x).mul (hz.mul hw.sq))).move
    (show l+(0+(m+2*m))=3*(p*(3*k))+3*k by dsimp [m,l];omega)
  have h2 := ((factorJet l x (2*n+1)).mul (h0.sub h1)).move
    (show (2*n+1)*l+(3*(p*(3*k))+3*k)=m+2*((p+n+1)*l) by dsimp [m,l];ring)
  have eq : (3:ℤ[X])^(2*n+1)*f*a^2+(s-w)*B^2 =
      3^(2*n+1)*((32*(3*X+4)*(3^p*C c)^3-2*s^3)-3*(2*(s*w^2))) := by
    have h := normalized p n s f a b c he
    change (s+w)*a^2+(s-w)*B^2+2*3^(2*n+2)*s*w^2 = _ at h
    rw [show s+w=3^(2*n+1)*f by unfold w;ring] at h
    linear_combination h
  change Jet l x _ (3^(2*n+1)*((32*(3*X+4)*(3^p*C c)^3-2*s^3)-3*(2*(s*w^2)))) _ _ at h2
  rw [← eq] at h2
  simp only [one_mul,zero_mul,zero_add,neg_one_mul,sub_neg_eq_add] at h2
  have ha : F.eval 0 ≠ 0 := by
    rw [hf]
    intro h
    exact hc (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp h)
  have hb : (D-(F-D)).eval 0=F.eval 0 := by dsimp [D];simp only [eval_sub,eval_C,hf];ring
  exact liftBinary (by omega) hF hg (binaryZero _ _ ha hb) h2

private lemma Jet.locate (hl : 2 ≤ l) (h : Jet l x d u a a') (t : ℕ) (ht : t ≤ 1)
    (i : ℕ) (hi : (if t=0 then a else a').coeff i ≠ 0) :
    ∃ j, j*l+i*x=d+t ∧ ¬ (3:ℤ)^(j+1) ∣ u.coeff i := by
  obtain ⟨j,hj⟩ := h.place t ht i hi
  obtain ⟨c,hc,hv⟩ := h.get hl t ht i j hj
  refine ⟨j,hj,fun hz => hi ?_⟩
  rw [pow_succ,hc] at hz
  rw [hv]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr
    (by simpa using (mul_dvd_mul_iff_left (show (3:ℤ)^j ≠ 0 by positivity)).mp hz)

private lemma Jet.near (hl : 2 ≤ l) (h : Jet l x d u a a') (i j : ℕ)
    (he : j*l+i*x=d) (hi : ¬ (3:ℤ)^(j+1) ∣ u.coeff i) : a.coeff i ≠ 0 := by
  obtain ⟨c,hc,hv⟩ := h.get hl 0 (by decide) i j he
  simp only [if_true] at hv
  intro h'
  rw [h',eq_comm] at hv
  apply hi
  have hv' : (3:ℤ) ∣ c := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hv
  rw [hc,pow_succ]
  exact mul_dvd_mul_left _ hv'

private lemma Jet.origin (hl : 2 ≤ l) {p : ℕ} (h : Jet l x (p*l) u a a') (c : ℤ)
    (hc : (3:ℤ)^(p+1) ∣ u.eval 0 - 3^p*c) : a.coeff 0=(c:K) := by
  obtain ⟨r,hr,he⟩ := h.get hl 0 (by decide) 0 p (by simp)
  simp only [if_true] at he
  rw [← coeff_zero_eq_eval_zero,hr,← mul_sub,pow_succ] at hc
  have hz : (3:ℤ) ∣ r-c := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^p ≠ 0)).mp hc
  rw [he,← sub_eq_zero,← Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r-c) 3).mpr (by simpa using hz)

private lemma Jet.scaled {n : ℕ} (hl : 2 ≤ l) (h : Jet l x d (3^n*u) a a')
    (i : ℕ) (hi : a.coeff i ≠ 0) : ∃ j, n ≤ j ∧ j*l+i*x=d := by
  obtain ⟨j,hj,hv⟩ := h.locate hl 0 (by decide) i (by simpa using hi)
  refine ⟨j,?_,hj⟩
  by_contra! hn
  apply hv
  rw [show (3:ℤ[X])^n=C ((3:ℤ)^n) by simp,coeff_C_mul]
  exact dvd_trans (pow_dvd_pow (3:ℤ) hn) (dvd_mul_right _ _)

private lemma monoForm (f : R) (n : ℕ) (h : ∀ i, f.coeff i ≠ 0 → i=n) :
    f=C (f.coeff n)*X^n := by
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  by_cases hi : n=i
  · simp [hi]
  · have hz : f.coeff i=0 := by_contra fun hn => hi (h i hn).symm
    simp [hz,Ne.symm hi]

private def agrees (p n : ℕ) (c : ℤ) (s f a b : ℤ[X]) : Prop :=
  let w := 3^(2*n+1)*f-s
  let B := 3^(n+1)*b
  f*(a-B)*(a+B)=32*(3*X+4)*(3^p*C c)^3-2*s*(s^2+3*w^2+3*b^2)

private lemma extract (p n k x : ℕ) (c : ℤ) (s f a b : ℤ[X])
    (hn : 2*n+1 < p) (hc : ¬ 3 ∣ c) (hk : 1 ≤ k) (hx : 2 ≤ x)
    (hz : (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c)
    (hf : (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval 0 - 3^(p-(2*n+1))*c)
    (hs : ∀ i j : ℕ, 0 < i → j*(3*k)+i*x < p*(3*k)+k → (3:ℤ)^(j+1) ∣ s.coeff i)
    (hb : ∀ i j : ℕ, 0 < i → j*(3*k)+i*x < (p-(2*n+1))*(3*k) → (3:ℤ)^(j+1) ∣ f.coeff i)
    (he : agrees p n c s f a b) :
    let D := C (c:K)
    ∃ H I J F L A A' E E',
      Jet (3*k) x (p*(3*k)+k) (s-3^p*C c) H I ∧
      (k=1 → J=H) ∧
      Jet (3*k) x ((p-(2*n+1))*(3*k)) f F L ∧ F.coeff 0=(c:K) ∧
      Jet (3*k) x ((p+n+1)*(3*k)) a A A' ∧
      Jet (3*k) x ((p+n+1)*(3*k)) (3^(n+1)*b) E E' ∧
      F*A^2+(D-(F-D))*E^2=H^3+D*(F-D)^2 ∧
      L*A^2+F*(2*A*A')+((J-(L-J))*E^2+(D-(F-D))*(2*E*E')) =
        D^2*J+(J*(F-D)^2+D*(2*(F-D)*(L-J))) := by
  intro D
  let l := 3*k
  have hl : 2 ≤ l := by dsimp [l];omega
  have hpos : 0 < l := by omega
  have hs' : bound l x (p*l+k) (s-3^p*C c) := by
    intro i j h
    rw [show (3:ℤ[X])^p=C ((3:ℤ)^p) by simp,← map_mul]
    by_cases hi : i=0
    · subst i
      rw [zero_mul,add_zero] at h
      have hj : j ≤ p := by
        by_contra! h'
        have h₁ := Nat.mul_le_mul_right l h'
        rw [Nat.succ_mul] at h₁
        dsimp [l] at *
        omega
      rw [coeff_zero_eq_eval_zero,eval_sub,eval_C,show s.eval 0-3^p*c=(s.eval 0-4*3^p*c)+3^(p+1)*c by ring]
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_add hz (dvd_mul_right _ _))
    · rw [coeff_sub,coeff_C,if_neg hi,sub_zero];exact hs _ _ (by omega) h
  have hf' : bound l x ((p-(2*n+1))*l) f := by
    intro i j h
    by_cases hi : i=0
    · subst i
      rw [zero_mul,add_zero] at h
      have hj := Nat.lt_of_mul_lt_mul_right h
      rw [coeff_zero_eq_eval_zero]
      have h0 := dvd_add (dvd_trans (pow_dvd_pow (3:ℤ) (show j+1 ≤ p-(2*n+1)+1 by omega)) hf)
        (dvd_trans (pow_dvd_pow (3:ℤ) hj) (dvd_mul_right _ c))
      rwa [sub_add_cancel] at h0
    exact hb _ _ (by omega) h
  obtain ⟨H,I,hH⟩ := hasJet hpos hs'
  obtain ⟨F,L,hF⟩ := hasJet hpos hf'
  have hfc := hF.origin hl c hf
  have hex : ∃ J, Jet l x (p*l) (s-3^p*C c) 0 J ∧ (k=1 → J=H) := by
    by_cases ht : k=1
    · exact ⟨H,hH.shift (by omega),fun _ => rfl⟩
    exact ⟨0,hH.later (by omega),fun h => (ht h).elim⟩
  obtain ⟨J,hJ,hJ'⟩ := hex
  have hr := ((factorJet l x (2*n+1)).mul hF).move
    (show (2*n+1)*l+(p-(2*n+1))*l=p*l by rw [← add_mul,show 2*n+1+(p-(2*n+1))=p by omega])
  simp only [one_mul,zero_mul,zero_add] at hr
  obtain ⟨A,A',E,E',ha,hb',h₀,h₁⟩ := over3 p n k x hk hx c hc s f a b H I J F L hH hJ hr
    (by rwa [← coeff_zero_eq_eval_zero]) he
  exact ⟨H,I,J,F,L,A,A',E,E',hH,hJ',hF,hfc,ha,hb',h₀,h₁⟩


private lemma three (a : K) : a^3=a := by revert a;decide
private lemma oneK (a : K) (ha : a ≠ 0) : a^2=1 := by
  exact (by decide : ∀ u : K, u ≠ 0 → u^2=1) a ha


private lemma headLow (a b : R) (h : b.natDegree < a.natDegree) :
    (a+b).leadingCoeff=a.leadingCoeff := by
  rw [← coeff_natDegree,natDegree_add_eq_left_of_natDegree_lt h,coeff_add,
    coeff_eq_zero_of_natDegree_lt h,add_zero,coeff_natDegree]

private lemma polyHead (c z : K) (hz : z ≠ 0) :
    (C c+C z*X^3).natDegree=3 ∧ (C c+C z*X^3).leadingCoeff=z := by
  have h : (C z*X^3).natDegree=3 := by rw [natDegree_C_mul hz,natDegree_X_pow]
  have h' : (C c).natDegree < (C z*X^3).natDegree := by rw [h,natDegree_C];decide
  rw [natDegree_add_eq_right_of_natDegree_lt h',h,add_comm,headLow _ _ h',
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_X,one_pow,mul_one]
  exact ⟨rfl,rfl⟩

private lemma largeTerm (A B P Q : R) (h : A+B=P+Q) (hb : B.natDegree<P.natDegree)
    (hq : Q.natDegree<P.natDegree) : A.natDegree=P.natDegree ∧ A.leadingCoeff=P.leadingCoeff := by
  have ev : A=P+(Q-B) := by linear_combination h
  have hl : (Q-B).natDegree<P.natDegree := lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hq hb)
  rw [ev,natDegree_add_eq_left_of_natDegree_lt hl,headLow _ _ hl]
  exact ⟨rfl,rfl⟩

private lemma twoNZ : (2:K) ≠ 0 := by decide
private lemma ch3 : (3:R)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg C (show (3:K)=0 by decide)

private lemma firstFive (c d h e : K) (A : R) (hc : c ≠ 0) (hh : h ≠ 0)
    (he : (C c+C d*X^3)*A^2+(C c-C d*X^3)*(C e*X^3)^2 =
        (C h*X^5)^3+C c*(C d*X^3)^2) :
    d=h ∧ e=0 ∧ (C c+C d*X^3) ∣ A := by
  have hn : (C h*X^5).natDegree=5 := by rw [natDegree_C_mul hh,natDegree_X_pow]
  have low (z : K) : (C z*X^3).natDegree ≤ 3 :=
    (natDegree_mul_le).trans (by rw [natDegree_C,natDegree_X_pow])
  have gd : (C c-C d*X^3).natDegree ≤ 3 :=
    (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C];decide) (low d))
  obtain ⟨hdeg,hl⟩ := largeTerm _ _ _ _ he (by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow,natDegree_pow,hn];have := low e;omega) (by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_C,natDegree_pow,natDegree_pow,hn];have := low d;omega)
  have hd : d ≠ 0 := by
    intro eq
    rw [eq,map_zero,zero_mul,add_zero,natDegree_C_mul hc,natDegree_pow,natDegree_pow,hn] at hdeg
    omega
  rw [leadingCoeff_mul,(polyHead c d hd).2,leadingCoeff_pow,leadingCoeff_pow,
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_X,one_pow,mul_one,three] at hl
  have hdh : d=h := by
    rw [oneK _ (by intro h0;rw [h0,zero_pow (by decide : 2 ≠ 0),mul_zero] at hl;exact hh hl.symm),
      mul_one] at hl
    exact hl
  clear hl
  subst h
  have hpc : (C c+C d*X^3)^3=C c+C d*X^9 := by
    rw [show (C c+C d*X^3)^3=(C c)^3+(C d)^3*X^9+
      3*(C c*C d*X^3*(C c+C d*X^3)) by ring,ch3,zero_mul,add_zero,
      ← map_pow,← map_pow,three,three]
  have hR : (C d*X^5)^3+C c*(C d*X^3)^2=X^6*(C c+C d*X^3)^3 := by
    rw [hpc,mul_pow,mul_pow,← map_pow,← map_pow,three,oneK d hd,map_one]
    ring
  rw [hR] at he
  let z := -c*d
  have hz : z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) hd
  have hdz : d*z^3= -c := by rw [three];dsimp [z];rw [mul_left_comm,← sq,oneK d hd,mul_one]
  have e0 := congrArg (eval z) he
  simp only [eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,hdz,add_neg_cancel,zero_mul,
    zero_add,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_neg_eq_add,← two_mul] at e0
  have he0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e0).resolve_left (mul_ne_zero twoNZ hc))
  have eh := (mul_eq_zero.mp he0).resolve_right (pow_ne_zero 3 hz)
  refine ⟨rfl,eh,?_⟩
  rw [eh,map_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  have hs : A*A=(X^3*(C c+C d*X^3))*(X^3*(C c+C d*X^3)) := by
    apply mul_left_cancel₀ (show C c+C d*X^3 ≠ 0 by
      intro h;have t := (polyHead c d hd).1;rw [h,natDegree_zero] at t;omega)
    linear_combination he
  rcases mul_self_eq_mul_self_iff.mp hs with eq|eq
  · rw [eq];exact dvd_mul_left _ _
  · rw [eq];exact dvd_neg.mpr (dvd_mul_left _ _)

private lemma secondFive (c d t : K) (hc : c ≠ 0) (hd : d ≠ 0) (A A' : R)
    (ha : (C c+C d*X^3) ∣ A)
    (he : C t*X^2*A^2+(C c+C d*X^3)*(2*A*A') =
        C c^2*(C d*X^5)+(C d*X^5*(C d*X^3)^2+C c*(2*(C d*X^3)*(C t*X^2-C d*X^5)))) :
    False := by
  let F := C c+C d*X^3
  have hF : IsCoprime F X := by
    have hi : C c*C c=1 := by rw [← sq,← map_pow,oneK c hc,map_one]
    refine ⟨C c,-C c*C d*X^2,?_⟩
    dsimp [F]
    linear_combination hi
  obtain ⟨Q,hQ⟩ := ha
  rw [hQ] at he
  let r := C (2*c*d*t)+C (-4*c*d*d)*X^3
  have hr : F^2 ∣ r := by
    apply (hF.pow (m:=2) (n:=5)).dvd_of_dvd_mul_right
    refine ⟨C t*X^2*Q^2+2*Q*A'-C d*X^5,?_⟩
    simp only [r,F,map_mul,map_neg,map_ofNat]
    linear_combination -he
  have ht : r.natDegree=3 := (polyHead _ _ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (by decide : (4:K) ≠ 0)) hc) hd) hd)).1
  have hn : r ≠ 0 := by intro h;rw [h,natDegree_zero] at ht;omega
  have le := natDegree_le_of_dvd hr hn
  rw [ht,natDegree_pow,show F.natDegree=3 from (polyHead c d hd).1] at le
  omega


private lemma hit {p k x i v : ℕ} {H I : R} {s : ℤ[X]} {c : ℤ}
    (hk : 0 < k) (hi : 0 < i) (hv : v ≤ p)
    (hs : Jet (3*k) x (p*(3*k)+k) (s-3^p*C c) H I) (hew : i*x=v*(3*k)+k)
    (hn : ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i) : H.coeff i ≠ 0 := by
  apply hs.near (by omega) _ (p-v)
  · rw [hew,← add_assoc,← add_mul,Nat.sub_add_cancel hv]
  rw [show (3:ℤ[X])^p=C ((3:ℤ)^p) by simp,← map_mul,coeff_sub,coeff_C,if_neg hi.ne',sub_zero]
  exact hn

private lemma fiveCase (c : ℤ) (s f a b : ℤ[X]) (hc : ¬ 3 ∣ c)
    (hz : (3:ℤ)^4 ∣ s.eval 0 - 4*3^3*c)
    (hf : (3:ℤ)^3 ∣ f.eval 0 - 3^2*c)
    (hB : (3:ℤ)^4 ∣ b.eval 0)
    (hn : ¬ 3 ∣ s.coeff 5)
    (hs : ∀ i j : ℕ, 0 < i → 10*j+i*7 < 35 → (3:ℤ)^(j+1) ∣ s.coeff i)
    (hb : ∀ i j : ℕ, 0 < i → 10*j+i*7 ≤ 20 → (3:ℤ)^(j+1) ∣ f.coeff i)
    (he : agrees 3 0 c s f a b) : False := by
  obtain ⟨H,I,J,F,L,A,A',E,E',hH,hJ,hF,hf0,hA,hE,h₀,h₁⟩ :=
    extract 3 0 1 2 c s f a b (by decide) hc le_rfl le_rfl hz hf
      (fun i j hi hj => hs i j hi (by omega)) (fun i j hi hj => hb i j hi (by omega)) he
  have ht := hit (v:=3) (by decide) (show 0 < 5 by decide) (by decide) hH (by decide) hn
  have hH' : H=C (H.coeff 5)*X^5 := by
    apply monoForm
    intro i hi
    obtain ⟨j,hj,hnj⟩ := hH.locate (by decide) 0 (by decide) i (by simpa using hi)
    by_contra h'
    apply hnj
    rw [show (3:ℤ[X])^3=C ((3:ℤ)^3) by rw [map_pow,map_ofNat],← map_mul,coeff_sub,coeff_C,if_neg (by omega : i≠0),sub_zero]
    exact hs i j (by omega) (by omega)
  have hL' : L=C (L.coeff 2)*X^2 := by
    apply monoForm
    intro i hi
    obtain ⟨j,hj⟩ := hF.place 1 le_rfl i (by simpa using hi)
    omega
  have hF' : F=C (c:K)+C (F.coeff 3)*X^3 := by
    ext i
    by_cases hi : i=0
    · simp [hi,hf0]
    rw [coeff_add,coeff_C,if_neg hi,zero_add,coeff_C_mul,coeff_X_pow]
    by_cases hh : i=3
    · simp [hh]
    rw [if_neg hh,mul_zero]
    by_contra hne
    obtain ⟨j,hj⟩ := hF.place 0 (by decide) i (by simpa using hne)
    omega
  have hE' : E=C (E.coeff 3)*X^3 := by
    apply monoForm
    intro i hi
    obtain ⟨j,hj,hej⟩ := hE.scaled (by decide) i hi
    have hne : i ≠ 0 := by
      intro hz'
      have h0 := hE.origin (p:=4) (by decide) 0 (by
        rw [eval_mul,eval_pow,eval_ofNat,mul_zero,sub_zero,show (3:ℤ)^5=3^1*3^4 by norm_num]
        exact mul_dvd_mul_left _ hB)
      exact hi (by rw [hz',h0,Int.cast_zero])
    omega
  have hk : (c:K) ≠ 0 := by
    intro h; exact hc (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [hJ rfl] at h₁
  rw [hF',add_sub_cancel_left,hE',hH'] at h₀ h₁
  obtain ⟨h₁',h₂',h₃'⟩ := firstFive _ _ _ _ _ hk ht h₀
  rw [hL',h₂',map_zero,zero_mul,zero_pow (by decide : 2≠0),mul_zero,mul_zero,zero_mul,mul_zero,
    add_zero,add_zero,← h₁'] at h₁
  exact secondFive _ _ _ hk (h₁' ▸ ht) A A' h₃' h₁


private lemma thin (p n k x i v : ℕ) (c : ℤ) (s f a b : ℤ[X])
    (hn : 2*n+1 < p) (hc : ¬ 3 ∣ c) (hk : 1 ≤ k) (hx : 2 ≤ x)
    (hz : (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c)
    (hf : (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval 0 - 3^(p-(2*n+1))*c)
    (ha : (3:ℤ)^(n+1+p+1) ∣ a.eval 0) (hb : (3:ℤ)^(p+1) ∣ b.eval 0)
    (hs : ∀ i j : ℕ, 0 < i → j*(3*k)+i*x < p*(3*k)+k → (3:ℤ)^(j+1) ∣ s.coeff i)
    (hfb : ∀ i j : ℕ, 0 < i → j*(3*k)+i*x < (p-(2*n+1))*(3*k) → (3:ℤ)^(j+1) ∣ f.coeff i)
    (hi : 0 < i) (hv : v ≤ p) (hew : i*x=v*(3*k)+k)
    (hni : ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i)
    (gap : ∀ j r t : ℕ, j*(3*k)+r*x=t*(3*k) → t ≤ p+n+1 → r=0)
    (he : agrees p n c s f a b) : False := by
  obtain ⟨H,I,J,F,L,A,A',E,E',hH,hJ,hF,hf0,hA,hE,h₀,h₁⟩ :=
    extract p n k x c s f a b hn hc hk hx hz hf hs hfb he
  have cons (t : ℕ) (ht : t ≤ p+n+1) (u : ℤ[X]) (P Q : R)
      (hp : Jet (3*k) x (t*(3*k)) u P Q) : P=C (P.coeff 0) := by
    have h := monoForm P 0 (by
      intro r hr
      obtain ⟨j,hj⟩ := hp.place 0 (by decide) r (by simpa using hr)
      exact gap j r t hj ht)
    simpa only [pow_zero,mul_one] using h
  have hff := cons _ (by omega) _ _ _ hF
  have haa := cons _ le_rfl _ _ _ hA
  have hee := cons _ le_rfl _ _ _ hE
  have haa' := hA.origin (by omega) 0 (by
    rw [mul_zero,sub_zero,show p+n+1=n+1+p by omega];exact ha)
  have hee' := hE.origin (by omega) 0 (by
    rw [mul_zero,sub_zero,eval_mul,eval_pow,eval_ofNat,
      show p+n+1+1=n+1+(p+1) by omega,pow_add]
    exact mul_dvd_mul_left _ hb)
  rw [hff,hf0,sub_self,haa,haa',hee,hee'] at h₀
  simp only [Int.cast_zero,map_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h₀
  have ht := hit hk hi hv hH hew hni
  exact ht (by rw [eq_zero_of_pow_eq_zero h₀.symm,coeff_zero])

private lemma lowP (p n i v r u : ℕ) (c : ℤ) (s f a b : ℤ[X])
    (hp : p ≤ 3) (hn : 2*n+1 < p) (hc : ¬ 3 ∣ c)
    (hz : (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c)
    (hf : ∀ j : ℕ, (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval (3*j:ℤ) - 3^(p-(2*n+1))*c)
    (ha : (3:ℤ)^(n+1+p+1) ∣ a.eval 0) (hb : (3:ℤ)^(p+1) ∣ b.eval 0)
    (hv : 2 ≤ v) (hvp : v ≤ p) (hi : 2 ≤ i) (hiv : i ≤ 2*v)
    (hu : 1 ≤ u) (hud : u ≤ p-(2*n+1)) (hr : 1 ≤ r) (hru : r ≤ 2*u)
    (hin : 4*i*u < 2*r*(2*v+1)) (hout : 2*r*(2*v+1) ≤ 4*i*u+i)
    (hni : ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i) (hnr : ¬ (3:ℤ)^(p-(2*n+1)-u+1) ∣ f.coeff r)
    (hs : ∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) < i*(2*p+1) → (3:ℤ)^(d+1) ∣ s.coeff a)
    (hfb : ∀ a d : ℕ, 0 < a → 2*i*d+a*(2*v+1) ≤ 2*i*(p-(2*n+1)) → (3:ℤ)^(d+1) ∣ f.coeff a)
    (he : agrees p n c s f a b) : False := by
  have hf0 := hf 0
  rw [Nat.cast_zero,mul_zero] at hf0
  have hr' := frestr f c _ r u hu hud (by omega) hr hnr hf
  have hc' : (i=4 ∧ v=2) ∨ (i=6 ∧ v=3) ∨ (i=5 ∧ v=3) := by
    have hv' : v ≤ 3 := by omega
    have hu' : u ≤ 2 := by omega
    interval_cases v <;> interval_cases u <;> omega
  have hn0 : n=0 := by omega
  subst n
  rcases hc' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact thin p 0 4 7 4 2 c s f a b hn hc (by decide) (by decide) hz hf0 ha hb
      (fun i j hi hj => hs _ _ hi (by omega)) (fun i j hi hj => hfb _ _ hi (by omega))
      (by decide) hvp (by decide) hni (by intros;omega) he
  · exact thin p 0 3 5 6 3 c s f a b hn hc (by decide) (by decide) hz hf0 ha hb
      (fun i j hi hj => hs _ _ hi (by omega)) (fun i j hi hj => hfb _ _ hi (by omega))
      (by decide) hvp (by decide) hni (by intros;omega) he
  have hp' : p=3 := by omega
  subst p
  exact fiveCase c s f a b hc hz hf0 hb hni hs hfb he


/- Markoff descent from @MonMothma1ABY in the parent reduction. Here it
forces nonzero contact for the central polynomial at the one-third level. -/
private lemma normZero (a b : R) (h : a^2+b^2=0) : a=0 ∧ b=0 := by
  exact binaryZero 1 1 (by simp) rfl _ _ (by simpa using h)

private lemma mulAt0 (a b : R) : (a*b).coeff 0=a.coeff 0*b.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

private lemma markTop (a b c : R) (ha : 0 < a.natDegree) (hb : 0 < b.natDegree)
    (hc : c ≠ 0) (hac : a.natDegree ≤ c.natDegree) (hbc : b.natDegree ≤ c.natDegree)
    (h : a^2+b^2+c^2=a*b*c) : (a*b-c).natDegree < c.natDegree := by
  have hna : a ≠ 0 := by intro e;rw [e,natDegree_zero] at ha;omega
  have hnb : b ≠ 0 := by intro e;rw [e,natDegree_zero] at hb;omega
  have hn := natDegree_add_le (a^2+b^2) (c^2)
  have hn' := natDegree_add_le (a^2) (b^2)
  rw [h,natDegree_mul (mul_ne_zero hna hnb) hc,natDegree_mul hna hnb,natDegree_pow] at hn
  rw [natDegree_pow,natDegree_pow] at hn'
  have hl : a.natDegree+b.natDegree ≤ c.natDegree := by omega
  have he : a^2+b^2=(a*b-c)*c := by linear_combination h
  by_cases hh : a*b-c=0
  · rw [hh,natDegree_zero];omega
  rw [he,natDegree_mul hh hc] at hn'
  omega

private lemma markoff (P Q W : R) (hp : P.coeff 0=0) (hq : Q.coeff 0=0) (hw : W.coeff 0=0)
    (hn : W≠0) (he : P^2+Q^2+W^2=P*Q*W) : False := by
  classical
  have hp' : P ≠ 0 := by
    intro e;rw [e,zero_pow (by decide : 2 ≠ 0),zero_add,zero_mul,zero_mul] at he
    exact hn (normZero Q W he).2
  have hq' : Q ≠ 0 := by
    intro e;rw [e,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,zero_mul] at he
    exact hn (normZero P W he).2
  let Sol (a b c : R) := a.coeff 0=0 ∧ b.coeff 0=0 ∧ c.coeff 0=0 ∧
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^2+b^2+c^2=a*b*c
  let D (n : ℕ) := ∃ a b c : R, a.natDegree+b.natDegree+c.natDegree=n ∧ Sol a b c
  have hx : ∃ n, D n := ⟨_,P,Q,W,rfl,hp,hq,hw,hp',hq',hn,he⟩
  have pos (a : R) (ha : a.coeff 0=0) (hn : a ≠ 0) : 0 < a.natDegree := by
    by_contra! h
    apply hn
    exact (eq_C_of_natDegree_eq_zero (by omega : a.natDegree=0)).trans (by rw [ha,map_zero])
  have descend (a b c : R) (hd : a.natDegree+b.natDegree+c.natDegree=Nat.find hx)
      (hs : Sol a b c) (hac : a.natDegree ≤ c.natDegree)
      (hbc : b.natDegree ≤ c.natDegree) : False := by
    obtain ⟨ha,hb,hc,ha',hb',hc',he⟩ := hs
    have hlt := markTop a b c (pos _ ha ha') (pos _ hb hb') hc' hac hbc he
    have hne : a*b-c ≠ 0 := by
      intro e
      have h : a^2+b^2=0 := by linear_combination he+c*e
      exact ha' (normZero a b h).1
    apply Nat.find_min hx (show a.natDegree+b.natDegree+(a*b-c).natDegree < Nat.find hx by omega)
    exact ⟨a,b,a*b-c,rfl,ha,hb,by rw [coeff_sub,mulAt0,ha,hc,zero_mul,sub_self],
      ha',hb',hne,by linear_combination he⟩
  obtain ⟨a,b,c,hd,ha,hb,hc,ha',hb',hc',he⟩ := Nat.find_spec hx
  by_cases h : a.natDegree ≤ c.natDegree ∧ b.natDegree ≤ c.natDegree
  · exact descend a b c hd ⟨ha,hb,hc,ha',hb',hc',he⟩ h.1 h.2
  rcases le_total a.natDegree b.natDegree with hab|hab
  · exact descend a c b (by omega) ⟨ha,hc,hb,ha',hc',hb',by linear_combination he⟩ hab (by omega)
  · exact descend c b a (by omega) ⟨hc,hb,ha,hc',hb',ha',by linear_combination he⟩ (by omega) hab

private lemma normMark (A B W z : R) (hz : z^2=1) (hw : W.coeff 0=0)
    (hn : W≠0) (he : (z+W)*A^2+(z-W)*B^2=z*W^2) : False := by
  have hz' : z ≠ 0 := by intro h;simp [h] at hz
  have he' : A^2+B^2+z*W*(A^2-B^2)=W^2 := by
    linear_combination z*he - (A^2+B^2-W^2)*hz
  have hv := congrArg (fun a : R => a.coeff 0) he'
  simp only [coeff_add,mulAt0,hw,mul_zero,zero_mul,add_zero,sq] at hv
  obtain ⟨ha,hb⟩ := (by decide : ∀ x y : ZMod 3, x*x+y*y=0 → x=0 ∧ y=0) _ _ hv
  have h3 : (3:R)=0 := by simpa only [map_ofNat,map_zero] using congrArg C (show (3:K)=0 by decide)
  apply markoff (A+B) (A-B) (z*W) (by rw [coeff_add,ha,hb,add_zero])
    (by rw [coeff_sub,ha,hb,sub_self]) (by rw [mulAt0,hw,mul_zero]) (mul_ne_zero hz' hn)
  linear_combination -he' + W^2*hz + (A^2+B^2)*h3


private def point (p : ℕ) (s : ℤ[X]) (i v : ℕ) : Prop :=
  0 < i ∧ 0 < v ∧ v ≤ p ∧ ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i

private def edge (p q : ℕ) (s f : ℤ[X]) (i r : ℕ) : Prop :=
  0 < i ∧ 3*i < 2*r ∧ ((∃ v, point p s i v ∧ r=3*v+1) ∨ (∃ u, point q f i u ∧ r=3*u))

private lemma steep (p q : ℕ) (s f : ℤ[X]) (hq : q ≤ p)
    (hne : ∃ i r, edge p q s f i r) :
    ∃ i r, edge p q s f i r ∧ ∀ j b, edge p q s f j b → b*i ≤ r*j := by
  classical
  let t := (Finset.range (2*p+2) ×ˢ Finset.range (3*p+2)).filter
    (fun z : ℕ × ℕ => edge p q s f z.1 z.2)
  have mem (i r : ℕ) (he : edge p q s f i r) : (i,r) ∈ t := by
    simp only [t,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    refine ⟨?_,he⟩
    obtain ⟨hi,hr,h⟩ := he
    rcases h with ⟨v,⟨_,_,hv,_⟩,h⟩|⟨v,⟨_,_,hv,_⟩,h⟩ <;> omega
  obtain ⟨a,d,had⟩ := hne
  obtain ⟨⟨i,r⟩,hir,hmax⟩ := t.exists_max_image (fun z => (z.2:ℚ)/z.1) ⟨_,mem _ _ had⟩
  have h := (Finset.mem_filter.mp hir).2
  change edge p q s f i r at h
  refine ⟨i,r,h,?_⟩
  intro j b hj
  have hi := h.1
  have hj' := hj.1
  have hg := (div_le_div_iff₀ (show 0 < (j:ℚ) by positivity) (show 0 < (i:ℚ) by positivity)).mp
    (hmax _ (mem _ _ hj))
  exact_mod_cast hg

private lemma limits (p q k x : ℕ) (s f : ℤ[X]) (he : edge p q s f k x)
    (hm : ∀ j b, edge p q s f j b → b*k ≤ x*j) :
    (∀ i j : ℕ, 0 < i → j*(3*k)+i*x < p*(3*k)+k → (3:ℤ)^(j+1) ∣ s.coeff i) ∧
    (∀ i j : ℕ, 0 < i → j*(3*k)+i*x < q*(3*k) → (3:ℤ)^(j+1) ∣ f.coeff i) := by
  have hk := he.1
  have hx := he.2.1
  have hmax (i r : ℕ) (hi : 0 < i) (hr : x*i < r*k)
      (ha : (∃ v, point p s i v ∧ r=3*v+1) ∨ (∃ u, point q f i u ∧ r=3*u)) : False := by
    have h : 3*i < 2*r := by
      apply lt_of_mul_lt_mul_right _ hk.le
      nlinarith only [hr,Nat.mul_lt_mul_of_pos_right hx hi]
    exact not_lt_of_ge (hm i r ⟨hi,h,ha⟩) hr
  constructor
  · intro i j hi hj
    by_contra hd
    have hjp : j < p := by
      by_contra! hg
      nlinarith only [hj,Nat.mul_le_mul_right (3*k) hg,Nat.le_mul_of_pos_left x hi,hx]
    apply hmax i (3*(p-j)+1) hi _ (Or.inl ⟨_,⟨hi,by omega,by omega,by
      rw [show p-(p-j)=j by omega]; exact hd⟩,rfl⟩)
    nlinarith only [hj,congrArg (fun u => u*k) (Nat.sub_add_cancel hjp.le)]
  · intro i j hi hj
    by_contra hd
    have hjq : j < q := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) hj)
    apply hmax i (3*(q-j)) hi _ (Or.inr ⟨_,⟨hi,by omega,by omega,by
      rw [show q-(q-j)=j by omega]; exact hd⟩,rfl⟩)
    nlinarith only [hj,congrArg (fun u => u*k) (Nat.sub_add_cancel hjq.le)]


private lemma concentration (p q k x : ℕ) (s f : ℤ[X]) (c : ℤ)
    (he : edge p q s f k x) (hc : ¬ 3 ∣ c)
    (A E H I F L : R) (hH : Jet (3*k) x (p*(3*k)+k) (s-3^p*C c) H I)
    (hF : Jet (3*k) x (q*(3*k)) f F L) (hf0 : F.coeff 0=(c:K))
    (h₀ : F*A^2+(C (c:K)-(F-C (c:K)))*E^2=H^3+C (c:K)*(F-C (c:K))^2) :
    H ≠ 0 := by
  intro hz
  obtain ⟨hk,hx,h⟩ := he
  rcases h with ⟨v,⟨hi,hv,hvp,hnd⟩,rfl⟩|⟨u,⟨hi,hu,huq,hnd⟩,rfl⟩
  · have h' := hit hk hi hvp hH (by ring) hnd
    exact h' (by rw [hz,coeff_zero])
  · have h' : F.coeff k ≠ 0 := by
      apply hF.near (by omega) k (q-u) _ hnd
      nlinarith only [congrArg (fun a => a*k) (Nat.sub_add_cancel huq)]
    have hd : (c:K) ≠ 0 := by
      intro h;exact hc (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hd' : (C (c:K))^2=1 := by rw [← map_pow,oneK _ hd,map_one]
    apply normMark A E (F-C (c:K)) _ hd'
    · rw [coeff_sub,hf0,coeff_C,if_pos rfl,sub_self]
    · intro h
      have htc := sub_eq_zero.mp h
      exact h' (by rw [htc,coeff_C,if_neg hk.ne'])
    · rw [add_sub_cancel]
      rwa [hz,zero_pow (by decide : 3 ≠ 0),zero_add] at h₀

private def central (p q : ℕ) (s f : ℤ[X]) (i v : ℕ) : Prop :=
  point p s i v ∧ i ≤ 2*v ∧
    (∀ j y, point p s j y → (3*y+1)*i ≤ (3*v+1)*j) ∧
    (∀ j u, point q f j u → 3*u*i ≤ (3*v+1)*j)

private lemma pin (p q k x : ℕ) (s f : ℤ[X]) (c : ℤ) (H I : R)
    (he : edge p q s f k x)
    (hm : ∀ j b, edge p q s f j b → b*k ≤ x*j)
    (hH : Jet (3*k) x (p*(3*k)+k) (s-3^p*C c) H I)
    (hne : H ≠ 0) : ∃ v, central p q s f H.natDegree v ∧ H.natDegree*x=(3*v+1)*k := by
  have hk := he.1
  have hx := he.2.1
  let i := H.natDegree
  have hi : H.coeff i ≠ 0 := by dsimp [i];exact leadingCoeff_ne_zero.mpr hne
  obtain ⟨j,hj,hj'⟩ := hH.locate (by omega) 0 (by decide) i (by simpa using hi)
  have hip : 0 < i := by
    by_contra! h
    rw [show i=0 by omega,zero_mul,add_zero] at hj
    rcases le_or_gt j p with h'|h'
    · have := Nat.mul_le_mul_right (3*k) h';omega
    have := Nat.mul_le_mul_right (3*k) h'
    rw [Nat.succ_mul] at this
    omega
  have hjp : j < p := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (3*k) h
    have hi' := Nat.le_mul_of_pos_left x hip
    omega
  let v := p-j
  have hev : i*x=(3*v+1)*k := by
    dsimp [v]
    nlinarith only [hj,congrArg (fun a => a*k) (Nat.sub_add_cancel hjp.le)]
  have hiv : 3*i < 2*(3*v+1) := by
    apply lt_of_mul_lt_mul_right _ hk.le
    nlinarith only [hev,Nat.mul_lt_mul_of_pos_right hx hip]
  have hx' (t r : ℕ) (ht : 0 < t)
      (hr : (∃ v, point p s t v ∧ r=3*v+1) ∨ (∃ u, point q f t u ∧ r=3*u)) :
      r*i ≤ (3*v+1)*t := by
    rcases lt_or_ge (3*t) (2*r) with h|h
    · apply le_of_mul_le_mul_right _ hk
      nlinarith only [congrArg (fun a => a*t) hev,Nat.mul_le_mul_right i (hm t r ⟨ht,h,hr⟩)]
    · nlinarith only [Nat.mul_le_mul_right i h,Nat.mul_lt_mul_of_pos_right hiv ht]
  refine ⟨v,⟨⟨hip,by dsimp [v];omega,by dsimp [v];omega,?_⟩,by omega,
    fun t y ht => hx' t _ ht.1 (Or.inl ⟨y,ht,rfl⟩),
    fun t u ht => hx' t _ ht.1 (Or.inr ⟨u,ht,rfl⟩)⟩,hev⟩
  rw [show (3:ℤ[X])^p=C ((3:ℤ)^p) by simp,← map_mul,coeff_sub,coeff_C,if_neg hip.ne',
    sub_zero] at hj'
  rwa [show p-v=j by dsimp [v];omega]

private lemma normDegree (A E : R) (hn : A^2+E^2 ≠ 0) :
    (A^2+E^2).natDegree=2*max A.natDegree E.natDegree := by
  rcases lt_trichotomy A.natDegree E.natDegree with h|h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_pow,natDegree_pow];omega),
      natDegree_pow]
    omega
  · let k := A.natDegree
    have hz : (A^2+E^2).coeff (2*k) ≠ 0 := by
      have h' : 2*k=E.natDegree+E.natDegree := by dsimp [k];omega
      rw [coeff_add,pow_two,show 2*k=A.natDegree+A.natDegree by dsimp [k];omega,
        coeff_mul_degree_add_degree,show A.natDegree+A.natDegree=2*k by dsimp [k];omega,
        h',pow_two,coeff_mul_degree_add_degree]
      intro eq
      obtain ⟨ha,hb⟩ := (by decide : ∀ a b : K, a*a+b*b=0 → a=0 ∧ b=0) _ _ eq
      rw [leadingCoeff_eq_zero] at ha hb
      exact hn (by simp [ha,hb])
    have hle : (A^2+E^2).natDegree ≤ 2*k := (natDegree_add_le _ _).trans (by
      rw [natDegree_pow,natDegree_pow];dsimp [k];omega)
    rw [hle.antisymm (le_natDegree_of_ne_zero hz)]
    dsimp [k]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow,natDegree_pow];omega),
      natDegree_pow]
    omega

private lemma jetCost {p k x : ℕ} (hk : 0 < k)
    (h : Jet (3*k) x (p*(3*k)) u a a') : ∃ w ≤ p, a.natDegree*x=w*(3*k) := by
  by_cases hz : a=0
  · exact ⟨0,Nat.zero_le _,by simp [hz]⟩
  obtain ⟨j,hj⟩ := h.place 0 (by decide) a.natDegree (by
    simpa only [if_true,coeff_natDegree] using leadingCoeff_ne_zero.mpr hz)
  have hjp : j ≤ p := by
    apply le_of_mul_le_mul_right _ (show 0 < 3*k by omega)
    omega
  exact ⟨p-j,by omega,by rw [Nat.sub_mul];omega⟩

private lemma jetCostB {p n k x : ℕ} (hk : 0 < k)
    (h : Jet (3*k) x ((p+n+1)*(3*k)) (3^(n+1)*u) a a') :
    ∃ w ≤ p, a.natDegree*x=w*(3*k) := by
  by_cases hz : a=0
  · exact ⟨0,Nat.zero_le _,by simp [hz]⟩
  obtain ⟨j,hj,hg⟩ := h.scaled (by omega) a.natDegree
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hz)
  exact ⟨p+n+1-j,by omega,by rw [Nat.sub_mul];omega⟩

private lemma cap (D H F A E : R) (hD : D.natDegree=0)
    (he : F*A^2+(D-(F-D))*E^2=H^3+D*(F-D)^2) :
    3*H.natDegree ≤ max (F.natDegree+2*max A.natDegree E.natDegree) (2*F.natDegree) := by
  have eq : H^3=(F*A^2+(D-(F-D))*E^2)-D*(F-D)^2 := by linear_combination -he
  have h₀ : (F-D).natDegree ≤ F.natDegree := (natDegree_sub_le _ _).trans (by omega)
  have h₁ : (D-(F-D)).natDegree ≤ F.natDegree := (natDegree_sub_le _ _).trans (by omega)
  rw [← natDegree_pow H 3,eq]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_pow];omega))
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega))
  · exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)

private lemma boundCost (p n k x v : ℕ) (hk : 0 < k) (hn : 2*n+1 < p)
    (H F A E : R) (hh : H.natDegree*x=(3*v+1)*k) (w a e : ℕ)
    (hw : w ≤ p-(2*n+1)) (ha : a ≤ p+n+1) (hb : e ≤ p)
    (hf : F.natDegree*x=w*(3*k)) (hu : A.natDegree*x=a*(3*k)) (he : E.natDegree*x=e*(3*k))
    (hm : 3*H.natDegree ≤ max (F.natDegree+2*max A.natDegree E.natDegree) (2*F.natDegree)) :
    3*v+1 ≤ w+2*(p+n+1) ∧ (v=p → w=p-(2*n+1) ∧ a=p+n+1) := by
  have lift (j z : ℕ) (h : j*x=z*(3*k)) (hj : 3*H.natDegree ≤ F.natDegree+2*j) :
      3*v+1 ≤ w+2*z := by
    apply le_of_mul_le_mul_right _ (show 0 < 3*k by omega)
    nlinarith only [h,hh,hf,Nat.mul_le_mul_right x hj]
  rcases le_max_iff.mp hm with h|h
  · rcases le_total A.natDegree E.natDegree with h'|h'
    · rw [max_eq_right h'] at h
      have := lift _ _ he h
      omega
    rw [max_eq_left h'] at h
    have := lift _ _ hu h
    omega
  have : 3*v+1 ≤ 2*w := by
    apply le_of_mul_le_mul_right _ (show 0 < 3*k by omega)
    nlinarith only [hh,hf,Nat.mul_le_mul_right x h]
  omega


private def aligned (p n i v : ℕ) (f a : ℤ[X]) : Prop :=
  ∃ j w : ℕ, point (p-(2*n+1)) f j w ∧ 3 ∣ j ∧ 2 ≤ w ∧ j < 2*w ∧
    3*w*i=(3*v+1)*j ∧ p-(2*n+1) ≤ w+3*(p-v) ∧
    (v=p → w=p-(2*n+1) ∧ ∃ t, 3*(p+n+1)*i=(3*p+1)*t ∧ ¬ 3 ∣ a.coeff t)

private def separated (p n i v : ℕ) (f : ℤ[X]) : Prop :=
  Even i ∧ Odd v ∧ 3*v+1 ≤ 2*(p+n+1) ∧
    ∀ j u, point (p-(2*n+1)) f j u → 3*u*i < (3*v+1)*j

private lemma sameSlope {i v x k : ℕ} (hk : 0 < k) (hh : i*x=(3*v+1)*k)
    (j w : ℕ) : 3*w*i=(3*v+1)*j ↔ j*x=w*(3*k) := by
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*v+1 by omega)
    nlinarith only [congrArg (fun r => r*x) h,congrArg (fun r => 3*w*r) hh]
  · intro h
    apply Nat.eq_of_mul_eq_mul_right hk
    nlinarith only [congrArg (fun r => r*i) h,congrArg (fun r => r*j) hh]

private lemma jetTopPoint {p k x : ℕ} {f : ℤ[X]} {F L : R}
    (hk : 0 < k) (h : Jet (3*k) x (p*(3*k)) f F L)
    {w : ℕ} (hw : w ≤ p) (hF : F ≠ 0) (he : F.natDegree*x=w*(3*k)) :
    ¬ (3:ℤ)^(p-w+1) ∣ f.coeff F.natDegree := by
  obtain ⟨j,hj,hn⟩ := h.locate (by omega) 0 (by decide) F.natDegree
    (by simp [hF])
  have hjw : j+w=p := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 3*k)
    rw [add_mul,← he]
    exact hj
  rwa [show p-w=j by omega]

private lemma choice (p n k x : ℕ) (s f a b : ℤ[X]) (c : ℤ)
    (hn : 2*n+1 < p) (hc : ¬ 3 ∣ c) (hk : 0 < k) (hx : 3*k < 2*x)
    (H F L A A' E E' : R) (hh : H ≠ 0) {v : ℕ}
    (hv : central p (p-(2*n+1)) s f H.natDegree v) (hhx : H.natDegree*x=(3*v+1)*k)
    (hF : Jet (3*k) x ((p-(2*n+1))*(3*k)) f F L) (hf0 : F.coeff 0=(c:K))
    (hA : Jet (3*k) x ((p+n+1)*(3*k)) a A A')
    (hE : Jet (3*k) x ((p+n+1)*(3*k)) (3^(n+1)*b) E E')
    (h₀ : F*A^2+(C (c:K)-(F-C (c:K)))*E^2=H^3+C (c:K)*(F-C (c:K))^2) :
    separated p n H.natDegree v f ∨ aligned p n H.natDegree v f a := by
  have hc' : (c:K) ≠ 0 := by
    intro h;exact hc (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hd : C (c:K) ≠ 0 := C_ne_zero.mpr hc'
  have hf : F ≠ 0 := by intro h;rw [h,coeff_zero] at hf0;exact hc' hf0.symm
  obtain ⟨w,hw,hw'⟩ := jetCost hk hF
  obtain ⟨u,hu,hu'⟩ := jetCost hk hA
  obtain ⟨z,hz,hz'⟩ := jetCostB hk hE
  obtain ⟨hb,hsat⟩ := boundCost p n k x v hk hn H F A E hhx w u z hw hu hz hw' hu' hz'
    (cap _ _ _ _ _ (natDegree_C _) h₀)
  by_cases hzero : F.natDegree=0
  · have he := (eq_C_of_natDegree_eq_zero hzero).trans (congrArg C hf0)
    have hw0 : w=0 := by
      rw [hzero,zero_mul,eq_comm] at hw'
      exact (mul_eq_zero.mp hw').resolve_right (by omega)
    rw [he,sub_self,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,← mul_add] at h₀
    have hne : A^2+E^2 ≠ 0 := by
      intro h;rw [h,mul_zero] at h₀
      exact pow_ne_zero _ hh h₀.symm
    have hg := congrArg natDegree h₀
    rw [natDegree_mul hd hne,natDegree_C,zero_add,natDegree_pow,normDegree A E hne] at hg
    have hodd (j a : ℕ) (hj : 2*j=3*H.natDegree) (ha : j*x=a*(3*k)) : Odd v := by
      have ht : 2*a=3*v+1 := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < 3*k by omega)
        nlinarith only [congrArg (fun y => y*x) hj,hhx,ha]
      exact ⟨v/2,by omega⟩
    left
    refine ⟨⟨H.natDegree/2,by omega⟩,?_,by omega,?_⟩
    · rcases le_total A.natDegree E.natDegree with h|h
      · rw [max_eq_right h] at hg;exact hodd _ _ hg hz'
      rw [max_eq_left h] at hg;exact hodd _ _ hg hu'
    intro j r hj
    apply lt_of_le_of_ne (hv.2.2.2 _ _ hj)
    intro eq
    have heq := (sameSlope hk hhx j r).mp eq
    have ht := hF.near (by omega) j (p-(2*n+1)-r) (by
      rw [heq,← add_mul,Nat.sub_add_cancel hj.2.2.1]) hj.2.2.2
    exact ht (by rw [he,coeff_C,if_neg hj.1.ne'])
  right
  have hfpos : 0 < F.natDegree := by omega
  have hwpos : 0 < w := by
    by_contra! h
    rw [show w=0 by omega,zero_mul] at hw'
    exact (Nat.mul_pos hfpos (by omega : 0 < x)).ne hw'.symm
  have hij := (sameSlope hk hhx F.natDegree w).mpr hw'
  have hj3 : 3 ∣ F.natDegree := by
    refine ⟨w*H.natDegree-v*F.natDegree,?_⟩
    rw [Nat.mul_sub]
    rw [add_mul,one_mul,mul_assoc,mul_assoc] at hij
    omega
  have hj2 : F.natDegree < 2*w := by
    apply lt_of_mul_lt_mul_right _ (show 0 < 3*k by omega).le
    nlinarith only [hw',Nat.mul_lt_mul_of_pos_right hx hfpos]
  have hvp := hv.1.2.2.1
  refine ⟨F.natDegree,w,⟨hfpos,hwpos,hw,jetTopPoint hk hF hw hf hw'⟩,hj3,
    by omega,hj2,hij,by omega,?_⟩
  intro he
  obtain ⟨h₁,h₂⟩ := hsat he
  have han : A ≠ 0 := by
    intro h
    rw [h,natDegree_zero,zero_mul,h₂] at hu'
    exact (Nat.mul_pos (show 0 < p+n+1 by omega) (show 0 < 3*k by omega)).ne hu'
  have h' := jetTopPoint hk hA hu han hu'
  have h'' := (sameSlope hk hhx _ _).mpr hu'
  rw [h₂,Nat.sub_self,zero_add,pow_one] at h'
  rw [he,h₂] at h''
  exact ⟨h₁,_,h'',h'⟩

-- Select the maximal slope once for both polynomials.
private lemma restriction (p n : ℕ) (s f a b : ℤ[X]) (c : ℤ)
    (hn : 2*n+1 < p) (hc : ¬ 3 ∣ c)
    (hz : (3:ℤ)^(p+1) ∣ s.eval 0 - 4*3^p*c)
    (hf : (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval 0 - 3^(p-(2*n+1))*c)
    (hmax : ∃ i v, point p s i v ∧ i ≤ 2*v)
    (he : agrees p n c s f a b) :
    ∃ i v, central p (p-(2*n+1)) s f i v ∧
      (separated p n i v f ∨ aligned p n i v f a) := by
  obtain ⟨i,v0,hi,hv⟩ := hmax
  obtain ⟨k,x,hed,hm⟩ := steep p (p-(2*n+1)) s f (by omega)
    ⟨i,3*v0+1,hi.1,by omega,Or.inl ⟨v0,hi,rfl⟩⟩
  have hk := hed.1
  have hx := hed.2.1
  obtain ⟨hs,hb⟩ := limits _ _ _ _ _ _ hed hm
  obtain ⟨H,I,J,F,L,A,A',E,E',hH,hJ,hF,hf0,hA,hE,h₀,h₁⟩ :=
    extract p n k x c s f a b hn hc hk (by omega) hz hf hs hb he
  have hh := concentration _ _ _ _ _ _ c hed hc A E H I F L hH hF hf0 h₀
  obtain ⟨v,hv',hvx⟩ := pin _ _ _ _ _ _ _ _ _ hed hm hH hh
  exact ⟨_,v,hv',choice _ _ _ _ _ _ _ _ _ hn hc hk hx H F L A A' E E' hh hv' hvx hF hf0 hA hE h₀⟩

private lemma saturated (p n i v : ℕ) (f a : ℤ[X]) (hn : 2*n+1 < p) (hi : 0 < i)
    (hiv : i ≤ 2*v) (h : aligned p n i v f a) (hp : v=p) :
    ∃ j t, 0 < j ∧ 3 ∣ j ∧ 3*(p-(2*n+1))*i=(3*p+1)*j ∧ ¬ 3 ∣ f.coeff j ∧
      3*(p+n+1)*i=(3*p+1)*t ∧ ¬ 3 ∣ a.coeff t ∧ (n=0 → 2*i=3*p+1) := by
  obtain ⟨j,w,hpnt,hj3,hw,hj2,heq,hl,ht⟩ := h
  obtain ⟨hw',t,het,hnt⟩ := ht hp
  subst v
  subst w
  obtain ⟨hj,_,_,hnd⟩ := hpnt
  rw [Nat.sub_self,zero_add,pow_one] at hnd
  refine ⟨j,t,hj,hj3,heq,hnd,het,hnt,?_⟩
  intro hn0
  subst n
  have eq : 6*i=(3*p+1)*(t-j) := by
    rw [Nat.mul_sub]
    have h' : (3*p+1)*j+6*i=(3*p+1)*t := by
      nlinarith only [heq,het,congrArg (fun z => z*i) (Nat.sub_add_cancel (by omega : 1 ≤ p))]
    omega
  have h3 : 3 ∣ t-j := by
    have e : (3*p+1)*(t-j)=3*(p*(t-j))+(t-j) := by ring
    omega
  obtain ⟨z,hz⟩ := h3
  rw [hz] at eq
  have hz1 : z=1 := by
    by_contra! h
    by_cases h0 : z=0
    · rw [h0,mul_zero,mul_zero] at eq;omega
    nlinarith only [eq,hiv,Nat.mul_le_mul_left (3*p+1) (by omega : 6 ≤ 3*z)]
  rw [hz1] at eq
  nlinarith only [eq]


-- Factor lists are finite because the only units in ℤ[X] are 1 and −1.
private lemma divisors (u : ℤ[X]) (h : u ≠ 0) : {v : ℤ[X] | v ∣ u}.Finite := by
  induction u using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ u hu =>
    have hf : ({1,-1} : Set ℤ[X]).Finite := (Set.finite_singleton _).insert _
    apply hf.subset
    intro d hd
    obtain ⟨z,hz,rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_unit hd hu)
    rcases Int.isUnit_iff.mp hz with rfl|rfl <;> simp
  | h₃ u p hu hp ih =>
    have hf := ih hu
    apply (hf.union (hf.image (fun q => p*q))).subset
    rintro v ⟨w,hw⟩
    obtain h₁|h₂ := hp.dvd_or_dvd (show p ∣ v*w by rw [← hw];exact dvd_mul_right _ _)
    · obtain ⟨d,rfl⟩ := h₁
      exact Or.inr ⟨d,⟨w,mul_left_cancel₀ hp.ne_zero (by rw [hw,mul_assoc])⟩,rfl⟩
    obtain ⟨d,rfl⟩ := h₂
    exact Or.inl ⟨d,mul_left_cancel₀ hp.ne_zero (by rw [hw,mul_left_comm])⟩

private lemma factorPairs (u : ℤ[X]) (h : u ≠ 0) :
    {z : ℤ[X] × ℤ[X] | z.1*z.2=u}.Finite := by
  have hf := divisors u h
  apply (hf.prod hf).subset
  rintro ⟨v,w⟩ (e : v*w=u)
  exact ⟨⟨w,e.symm⟩,⟨v,by rw [mul_comm];exact e.symm⟩⟩

private lemma pairEq (n : ℕ) (s f a b T : ℤ[X]) :
    let D := (3:ℤ[X])^(2*n+1)
    let G := 2*s-D*f
    let B := 3^(n+1)*b
    f*(a-B)*(a+B)=T-2*s*(s^2+3*(D*f-s)^2+3*b^2) →
    G*(G^2+3*b^2)=T-f*(D^3*f^2+a^2) := by
  intro D G B h
  dsimp only [G,D,B] at *
  linear_combination h

private lemma nonnegSq (s f : ℤ[X]) (k : ℕ) (hs : s ≠ 0) :
    (s^2+3^k*f^2).natDegree=2*max s.natDegree f.natDegree := by
  let i := max s.natDegree f.natDegree
  have top (a : ℤ[X]) (ha : a.natDegree ≤ i) : (a^2).coeff (2*i) = (a.coeff i)^2 := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,two_mul,sq,coeff_mul_degree_add_degree,coeff_natDegree,sq]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow];omega),
      coeff_eq_zero_of_natDegree_lt h,zero_pow (by decide : 2 ≠ 0)]
  have hs' : s.natDegree ≤ i := le_max_left _ _
  have hf' : f.natDegree ≤ i := le_max_right _ _
  have e : (3:ℤ[X])^k=C ((3:ℤ)^k) := by simp
  rw [e]
  apply le_antisymm
  · apply (natDegree_add_le _ _).trans
    rw [natDegree_pow,natDegree_C_mul (by positivity),natDegree_pow]
    omega
  apply le_natDegree_of_ne_zero
  change (s^2+C ((3:ℤ)^k)*f^2).coeff (2*i) ≠ 0
  rw [coeff_add,coeff_C_mul,top s hs',top f hf']
  apply ne_of_gt
  rcases le_total f.natDegree s.natDegree with h|h
  · have h₁ : s.coeff i ≠ 0 := by
      rw [show i=s.natDegree from max_eq_left h,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hs
    positivity
  by_cases hf : f=0
  · subst f
    have h₁ : s.coeff i ≠ 0 := by
      rw [show i=s.natDegree by dsimp [i];simp,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hs
    positivity
  have h₁ : f.coeff i ≠ 0 := by
    rw [show i=f.natDegree from max_eq_right h,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hf
  positivity
private lemma pairBound (f a : ℤ[X]) (k : ℕ) (hf : f ≠ 0) :
    3*f.natDegree ≤ (f*(a^2+3^k*f^2)).natDegree := by
  have hd : (a^2+3^k*f^2).natDegree ≥ 2*f.natDegree := by
    by_cases ha : a=0
    · rw [ha,zero_pow (by decide : 2 ≠ 0),zero_add,show (3:ℤ[X])^k=C ((3:ℤ)^k) by simp,
        natDegree_C_mul (by positivity),natDegree_pow]
    rw [nonnegSq _ _ _ ha]
    omega
  by_cases h : f.natDegree=0
  · rw [h];omega
  have he : a^2+3^k*f^2 ≠ 0 := by intro e;rw [e,natDegree_zero] at hd;omega
  rw [natDegree_mul hf he]
  omega

private lemma degreeLeft (n : ℕ) (f a : ℤ[X]) (hf : f ≠ 0) :
    3*f.natDegree ≤ (f*((3^(2*n+1))^3*f^2+a^2)).natDegree := by
  rw [← pow_mul,add_comm]
  exact pairBound _ _ _ hf

private lemma degreeRight (g b : ℤ[X]) (hg : 0 < g.natDegree) :
    3*g.natDegree ≤ (g*(g^2+3*b^2)).natDegree := by
  have hg' : g ≠ 0 := by intro e;rw [e,natDegree_zero] at hg;omega
  have ht := nonnegSq g b 1 hg'
  rw [pow_one] at ht
  have hn : g^2+3*b^2 ≠ 0 := by intro e;rw [e,natDegree_zero] at ht;omega
  rw [natDegree_mul hg' hn,ht]
  omega

private lemma nonconst (f : ℤ[X]) (hf : ¬ 3 ∣ f) (hc : (3:ℤ) ∣ f.eval 0) :
    0 < f.natDegree := by
  by_contra! hz
  apply hf
  obtain ⟨w,hw⟩ := hc
  refine ⟨C w,?_⟩
  rw [← map_ofNat C 3,← map_mul,← hw,← coeff_zero_eq_eval_zero]
  exact eq_C_of_natDegree_eq_zero (by omega)

private lemma baseValue (p n : ℕ) (hn : 2*n+1 < p) (f a : ℤ[X]) (c : ℤ)
    (hf : (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval 0 - 3^(p-(2*n+1))*c)
    (ha : (3:ℤ)^(n+1+p+1) ∣ a.eval 0) :
    (3:ℤ)^(3*p+2) ∣ (f*((3^(2*n+1))^3*f^2+a^2)).eval 0 - 3^(3*p)*c^3 := by
  let d := p-(2*n+1)
  obtain ⟨w,hw⟩ := hf
  obtain ⟨y,hy⟩ := ha
  have hev : f.eval 0=3^d*(c+3*w) := by dsimp [d];linear_combination hw
  simp only [eval_mul,eval_add,eval_pow,eval_ofNat,hev,hy]
  refine ⟨c^2*w+3*c*w^2+3*w^3+3*(c+3*w)*y^2,?_⟩
  rw [show 3^(3*p+2 : ℕ)=(3:ℤ)^(3*p)*3^2 by rw [pow_add]]
  have hbase : (3:ℤ)^p=3^(2*n+1)*3^d := by rw [← pow_add,show 2*n+1+d=p by dsimp [d];omega]
  rw [show (3:ℤ)^(3*p)=(3^p)^3 by ring,show (3:ℤ)^(n+1+p+1)=3^(n+2)*3^p by
    rw [← pow_add,show n+1+p+1=n+2+p by omega],hbase]
  ring


private lemma primPair (n : ℕ) (f g a b : ℤ[X])
    (hf : ¬ 3 ∣ f) (hg : ¬ 3 ∣ g) (ha : ¬ 3 ∣ a) :
    ¬ 3 ∣ f*((3^(2*n+1))^3*f^2+a^2) ∧ ¬ 3 ∣ g*(g^2+3*b^2) := by
  have hp : Prime (3:ℤ[X]) := by rw [← map_ofNat C 3];exact prime_C_iff.mpr (by norm_num)
  constructor
  · intro h
    have hw : (3:ℤ[X]) ∣ (3^(2*n+1))^3*f^2 := dvd_mul_of_dvd_left
      (dvd_trans (dvd_pow_self _ (by omega : 2*n+1≠0)) (dvd_pow_self _ (by decide : 3 ≠ 0))) _
    exact ha (hp.dvd_of_dvd_pow ((dvd_add_right hw).mp ((hp.dvd_or_dvd h).resolve_left hf)))
  · intro h
    exact hg (hp.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_right _ _)).mp ((hp.dvd_or_dvd h).resolve_left hg)))

private lemma complement (p : ℕ) (c : ℤ) (P : ℤ[X]) (hp : 3 ≤ P.natDegree) :
    P.natDegree=(32*(3*X+4)*(3^p*C c)^3-P).natDegree := by
  symm
  apply natDegree_sub_eq_right_of_natDegree_lt
  have hd : ((3:ℤ[X])*X+4).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    rw [natDegree_ofNat]
    apply max_le _ (by decide)
    exact natDegree_mul_le.trans (by rw [natDegree_ofNat,natDegree_X])
  have h : ((3:ℤ[X])^p*C c).natDegree=0 := by
    rw [show (3:ℤ[X])^p=C ((3:ℤ)^p) by simp,← map_mul,natDegree_C]
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_pow,h]
  have h' : ((32:ℤ[X])*(3*X+4)).natDegree ≤ 1 := natDegree_mul_le.trans
    (by rw [natDegree_ofNat,zero_add];exact hd)
  omega

private lemma twice (s : ℤ[X]) (p i v : ℕ) :
    (¬ (3:ℤ)^(p-v+1) ∣ (2*s).coeff i) ↔ ¬ (3:ℤ)^(p-v+1) ∣ s.coeff i := by
  rw [← map_ofNat C 2,coeff_C_mul]
  have h : IsCoprime ((3:ℤ)^(p-v+1)) 2 := (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_left
  exact not_congr ⟨fun t => h.dvd_of_dvd_mul_left t,fun t => dvd_mul_of_dvd_right t _⟩

private lemma combinedSamples (p n : ℕ) (c : ℤ) (s f a b : ℤ[X])
    (hs : ∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c)
    (hw : sampled p (3^(2*n+1)*f-s)) (ha : sampled (n+1+p) a) (hb : sampled p b) :
    let D := (3:ℤ[X])^(2*n+1)
    let g := 2*s-D*f
    let atQ := fun (u : ℤ[X]) (j : ℕ) => u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3)
    ∀ j, ∃ t w a' b' : ℤ, atQ (D*f+g) j=2*3^p*t ∧ 3 ∣ t-((j:ℤ)+4)*c ∧
      atQ (D*f-g) j=2*3^p*w ∧ atQ ((D^3*f^2+a^2)-D^3*f^2) j=3^(2*(n+1+p))*a' ∧
      atQ ((g^2+3*b^2)-g^2) j=3^(2*p+1)*b' := by
  intro D g atQ j
  obtain ⟨t,ht,ht'⟩ := hs j
  obtain ⟨w,hw'⟩ := hw j
  obtain ⟨u,hu⟩ := ha j
  obtain ⟨v,hv⟩ := hb j
  refine ⟨t,w,u^2,v^2,?_,ht',?_,?_,?_⟩
  · rw [show D*f+g=2*s by unfold g;ring]
    dsimp [atQ]
    rw [eval₂_mul,eval₂_ofNat,ht,mul_assoc]
  · rw [show D*f-g=2*(3^(2*n+1)*f-s) by unfold g D;ring]
    dsimp [atQ]
    rw [eval₂_mul,eval₂_ofNat,hw',mul_assoc]
  · dsimp only [atQ]
    rw [add_sub_cancel_left,eval₂_pow,hu,Int.cast_pow]
    ring
  · dsimp only [atQ]
    rw [add_sub_cancel_left,eval₂_mul,eval₂_ofNat,eval₂_pow,hv,Int.cast_pow]
    ring

private lemma cutPair (p n : ℕ) (c : ℤ) (s f a b : ℤ[X])
    (hn : 2*n+1 < p)
    (hf : ¬ 3 ∣ f) (hg : ¬ 3 ∣ 2*s-3^(2*n+1)*f) (ha : ¬ 3 ∣ a)
    (hfa : (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval 0 - 3^(p-(2*n+1))*c)
    (haa : (3:ℤ)^(n+1+p+1) ∣ a.eval 0)
    (he : f*(a-3^(n+1)*b)*(a+3^(n+1)*b) = 32*(3*X+4)*(3^p*C c)^3-2*s*(s^2+3*(3^(2*n+1)*f-s)^2+3*b^2)) :
    let D := (3:ℤ[X])^(2*n+1)
    let g := 2*s-D*f
    let P := f*(D^3*f^2+a^2)
    let Q := 32*(3*X+4)*(3^p*C c)^3-P
    let fac := fun T : ℤ[X] => {z : ℤ[X] × ℤ[X] | z.1*z.2=T}
    ¬ 3 ∣ P ∧ ¬ 3 ∣ Q ∧ 3 ≤ P.natDegree ∧ P.natDegree=Q.natDegree ∧
    (3:ℤ)^(3*p+2) ∣ P.eval 0 - 3^(3*p)*c^3 ∧
    3*f.natDegree ≤ P.natDegree ∧ 3*g.natDegree ≤ P.natDegree ∧
    ∃ (hP : (fac P).Finite) (hQ : (fac Q).Finite),
      (f,D^3*f^2+a^2) ∈ hP.toFinset ∧ (g,g^2+3*b^2) ∈ hQ.toFinset := by
  intro D g P Q fac
  have hfg : g*(g^2+3*b^2)=Q := pairEq n s f a b _ he
  obtain ⟨hpn,hgn⟩ := primPair n f g a b hf hg ha
  have hqn : ¬ 3 ∣ Q := by rw [← hfg];exact hgn
  have hfp : 0 < f.natDegree := by
    apply nonconst _ hf
    have h0 : 3 ∣ f.eval 0-3^(p-(2*n+1))*c := dvd_trans (dvd_pow_self _ (by omega)) hfa
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)).mp h0
  have hdf : 3*f.natDegree ≤ P.natDegree := degreeLeft _ _ _
    (by intro h;rw [h,natDegree_zero] at hfp;omega)
  have hdp : 3 ≤ P.natDegree := by omega
  have hdq : P.natDegree=Q.natDegree := complement p c P hdp
  have hdg : 3*g.natDegree ≤ P.natDegree := by
    by_cases hz : g.natDegree=0
    · omega
    rw [hdq,← hfg]
    exact degreeRight g b (by omega)
  have hP : (fac P).Finite := factorPairs P (fun h => (show ¬ 3 ∣ P from hpn) (by rw [h];exact dvd_zero _))
  have hQ : (fac Q).Finite := factorPairs Q (fun h => hqn (by rw [h];exact dvd_zero _))
  exact ⟨hpn,hqn,hdp,hdq,baseValue p n hn f a c hfa haa,hdf,hdg,hP,hQ,
    hP.mem_toFinset.mpr rfl,hQ.mem_toFinset.mpr hfg⟩


private def window (p q : ℕ) (s f : ℤ[X]) : Prop :=
  ∃ k d r u, point p s k d ∧ 2 ≤ k ∧ 2 ≤ d ∧ k ≤ 2*d ∧ (k=2 → Even d) ∧
    point q f r u ∧ r ≤ 2*u ∧ 4*k*u < 2*r*(2*d+1) ∧ 2*r*(2*d+1) ≤ 4*k*u+k ∧
    (∀ j t, point p s j t → (2*t+1)*k ≤ (2*d+1)*j) ∧
    (∀ j w, point q f j w → 2*w*k < (2*d+1)*j)

private lemma outerBound (p q k d : ℕ) (s f : ℤ[X])
    (hs : ∀ a b : ℕ, 0 < a → 2*k*b+a*(2*d+1) < k*(2*p+1) → (3:ℤ)^(b+1) ∣ s.coeff a)
    (hf : ∀ a b : ℕ, 0 < a → 2*k*b+a*(2*d+1) ≤ 2*k*q → (3:ℤ)^(b+1) ∣ f.coeff a) :
    (∀ j t, point p s j t → (2*t+1)*k ≤ (2*d+1)*j) ∧
    (∀ j w, point q f j w → 2*w*k < (2*d+1)*j) := by
  constructor
  · rintro j t ⟨hj,_,ht,he⟩
    by_contra! h
    exact he (hs j _ hj (by nlinarith only [h,congrArg (fun u => u*k) (Nat.sub_add_cancel ht)]))
  rintro j w ⟨hj,_,hw,he⟩
  by_contra! h
  exact he (hf j _ hj (by nlinarith only [h,congrArg (fun u => u*k) (Nat.sub_add_cancel hw)]))

private lemma pointDouble (p : ℕ) (s : ℤ[X]) (i v : ℕ) :
    point p (2*s) i v ↔ point p s i v := by unfold point;rw [twice]

-- The initial part of f is constant.
def H1 : Prop := ∀ (p n : ℕ) (c : ℤ) (P : ℤ[X]),
    let D := (3:ℤ[X])^(2*n+1)
    let Q := 32*(3*X+4)*(3^p*C c)^3-P
    let δ := p-(2*n+1)
    let fac := fun T : ℤ[X] => {z : ℤ[X] × ℤ[X] | z.1*z.2=T}
    let atQ := fun (u : ℤ[X]) (j : ℕ) => u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3)
    let pt := fun (u : ℤ[X]) (m i v : ℕ) =>
      0 < i ∧ 0 < v ∧ v ≤ m ∧ ¬ (3:ℤ)^(m-v+1) ∣ u.coeff i
    4 ≤ p → 2*n+1 < p → ¬ (3:ℤ) ∣ c → ¬ 3 ∣ P → ¬ 3 ∣ Q →
    3 ≤ P.natDegree → P.natDegree=Q.natDegree →
    (3:ℤ)^(3*p+2) ∣ P.eval 0 - 3^(3*p)*c^3 →
    ∀ (hp : (fac P).Finite) (hq : (fac Q).Finite),
    ∀ y ∈ hp.toFinset, ∀ z ∈ hq.toFinset,
    let f := y.1
    let g := z.1
    let A := y.2-D^3*f^2
    let B := z.2-g^2
    let Z := D*f+g
    let M := 3^(P.natDegree+2*(n+p+1)+2)
    2 ∣ Z → 3*f.natDegree ≤ P.natDegree → 3*g.natDegree ≤ P.natDegree →
    ∀ i v : ℕ,
    (∀ j < M, ∃ t w a b : ℤ, atQ Z j=2*3^p*t ∧ 3 ∣ t-((j:ℤ)+4)*c ∧
      atQ (D*f-g) j=2*3^p*w ∧ atQ A j=3^(2*(n+1+p))*a ∧
      atQ B j=3^(2*p+1)*b) →
    (∀ j < M, (3:ℤ)^(δ+1) ∣ f.eval (3*j:ℤ)-3^δ*c ∧
      (3:ℤ)^(p+2) ∣ Z.eval (3*j:ℤ)-2*3^p*((4+3*j)*c)) →
    (∃ k d r u, pt Z p k d ∧ 2 ≤ k ∧ 2 ≤ d ∧ k ≤ 2*d ∧ (k=2 → Even d) ∧
      pt f δ r u ∧ r ≤ 2*u ∧ 4*k*u < 2*r*(2*d+1) ∧ 2*r*(2*d+1) ≤ 4*k*u+k ∧
      (∀ j t, pt Z p j t → (2*t+1)*k ≤ (2*d+1)*j) ∧
      (∀ j w, pt f δ j w → 2*w*k < (2*d+1)*j)) →
    pt Z p i v → i ≤ 2*v → (∀ j t, pt Z p j t → (3*t+1)*i ≤ (3*v+1)*j) →
    Even i → Odd v → 3*v+1 ≤ 2*(p+n+1) →
    (∀ j u, pt f δ j u → 3*u*i < (3*v+1)*j) →
    ¬ (IsSquare A ∧ IsSquare (3*B))

-- A positive index of f reaches the same weight as its constant term.
def H2 : Prop := ∀ (p n : ℕ) (c : ℤ) (P : ℤ[X]),
    let D := (3:ℤ[X])^(2*n+1)
    let Q := 32*(3*X+4)*(3^p*C c)^3-P
    let δ := p-(2*n+1)
    let fac := fun T : ℤ[X] => {z : ℤ[X] × ℤ[X] | z.1*z.2=T}
    let atQ := fun (u : ℤ[X]) (j : ℕ) => u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3)
    let pt := fun (u : ℤ[X]) (m i v : ℕ) =>
      0 < i ∧ 0 < v ∧ v ≤ m ∧ ¬ (3:ℤ)^(m-v+1) ∣ u.coeff i
    4 ≤ p → 2*n+1 < p → ¬ (3:ℤ) ∣ c → ¬ 3 ∣ P → ¬ 3 ∣ Q →
    3 ≤ P.natDegree → P.natDegree=Q.natDegree →
    (3:ℤ)^(3*p+2) ∣ P.eval 0 - 3^(3*p)*c^3 →
    ∀ (hp : (fac P).Finite) (hq : (fac Q).Finite),
    ∀ y ∈ hp.toFinset, ∀ z ∈ hq.toFinset,
    let f := y.1
    let g := z.1
    let A := y.2-D^3*f^2
    let B := z.2-g^2
    let Z := D*f+g
    let M := 3^(P.natDegree+2*(n+p+1)+2)
    2 ∣ Z → 3*f.natDegree ≤ P.natDegree → 3*g.natDegree ≤ P.natDegree →
    ∀ i v : ℕ,
    (∀ j < M, ∃ t w a b : ℤ, atQ Z j=2*3^p*t ∧ 3 ∣ t-((j:ℤ)+4)*c ∧
      atQ (D*f-g) j=2*3^p*w ∧ atQ A j=3^(2*(n+1+p))*a ∧
      atQ B j=3^(2*p+1)*b) →
    (∀ j < M, (3:ℤ)^(δ+1) ∣ f.eval (3*j:ℤ)-3^δ*c ∧
      (3:ℤ)^(p+2) ∣ Z.eval (3*j:ℤ)-2*3^p*((4+3*j)*c)) →
    (∃ k d r u, pt Z p k d ∧ 2 ≤ k ∧ 2 ≤ d ∧ k ≤ 2*d ∧ (k=2 → Even d) ∧
      pt f δ r u ∧ r ≤ 2*u ∧ 4*k*u < 2*r*(2*d+1) ∧ 2*r*(2*d+1) ≤ 4*k*u+k ∧
      (∀ j t, pt Z p j t → (2*t+1)*k ≤ (2*d+1)*j) ∧
      (∀ j w, pt f δ j w → 2*w*k < (2*d+1)*j)) →
    pt Z p i v → i ≤ 2*v → (∀ j t, pt Z p j t → (3*t+1)*i ≤ (3*v+1)*j) →
    (∀ j u, pt f δ j u → 3*u*i ≤ (3*v+1)*j) →
    (∃ j w, pt f δ j w ∧ 3 ∣ j ∧ 2 ≤ w ∧ j < 2*w ∧ 3*w*i=(3*v+1)*j ∧
      δ ≤ w+3*(p-v) ∧ (v=p → w=δ ∧ (∃ t, 3*(p+n+1)*i=(3*p+1)*t) ∧ (n=0 → 2*i=3*p+1))) →
    ¬ (IsSquare A ∧ IsSquare (3*B))

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_mo_446494_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  have finish (p n : ℕ) (c : ℤ) (s f a b : ℤ[X])
      (hp : 4 ≤ p) (hn : 2*n+1 < p) (hc : ¬ 3 ∣ c)
      (hf : ¬ 3 ∣ f) (hg : ¬ 3 ∣ 2*s-3^(2*n+1)*f) (ha : ¬ 3 ∣ a)
      (haa : (3:ℤ)^(n+1+p+1) ∣ a.eval 0)
      (hs : ∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
        (3:ℤ) ∣ v - ((j:ℤ)+4)*c)
      (hw : sampled p (3^(2*n+1)*f-s)) (hA : sampled (n+1+p) a) (hB : sampled p b)
      (hfa : ∀ j : ℕ, (3:ℤ)^(p-(2*n+1)+1) ∣ f.eval (3*j:ℤ) - 3^(p-(2*n+1))*c)
      (hsz : ∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*j:ℤ) - 3^p*((4+3*j)*c))
      (hwnd : window p (p-(2*n+1)) s f)
      (hb : ∃ i v, central p (p-(2*n+1)) s f i v ∧
        (separated p n i v f ∨ aligned p n i v f a))
      (he : agrees p n c s f a b) : False := by
    let D := (3:ℤ[X])^(2*n+1)
    let g := 2*s-D*f
    let P := f*(D^3*f^2+a^2)
    let y := (f,D^3*f^2+a^2)
    let z := (g,g^2+3*b^2)
    have hf0 := hfa 0
    rw [Nat.cast_zero,mul_zero] at hf0
    obtain ⟨hpn,hqn,hdp,hdq,hbase,hdf,hdg,hP,hQ,hy,hz⟩ := cutPair p n c s f a b hn hf hg ha hf0 haa he
    have hz' : D*f+g=2*s := by unfold g;ring
    have hd : 2 ∣ D*f+g := ⟨s,hz'⟩
    have hsamp := combinedSamples p n c s f a b hs hw hA hB
    have hsgrid (j : ℕ) : (3:ℤ)^(p+2) ∣ (D*f+g).eval (3*j:ℤ)-2*3^p*((4+3*j)*c) := by
      rw [hz',eval_mul,eval_ofNat,mul_assoc,← mul_sub]
      exact dvd_mul_of_dvd_right (hsz j) _
    have hw' : window p (p-(2*n+1)) (D*f+g) f := by
      simpa only [hz',window,pointDouble] using hwnd
    obtain ⟨i,v,hv,hcase⟩ := hb
    have hv' : central p (p-(2*n+1)) (D*f+g) f i v := by
      simpa only [hz',central,pointDouble] using hv
    have hsq : IsSquare (y.2-D^3*f^2) ∧ IsSquare (3*(z.2-g^2)) := by
      dsimp only [y,z]
      exact ⟨⟨a,by ring⟩,⟨3*b,by ring⟩⟩
    obtain ⟨hi,hiv,hg₁,hg₂⟩ := hv'
    rcases hcase with ⟨hev,ho,hle,hst⟩|heq
    · exact h1 p n c P hp hn hc hpn hqn hdp hdq hbase hP hQ y hy z hz hd hdf hdg i v
        (fun j _ => hsamp j) (fun j _ => ⟨hfa j,hsgrid j⟩) hw' hi hiv hg₁ hev ho hle hst hsq
    apply h2 p n c P hp hn hc hpn hqn hdp hdq hbase hP hQ y hy z hz hd hdf hdg i v
      (fun j _ => hsamp j) (fun j _ => ⟨hfa j,hsgrid j⟩) hw' hi hiv hg₁ hg₂ _ hsq
    obtain ⟨j,w,hpt,hj,hw,hlt,heq',hbd,ht⟩ := heq
    refine ⟨j,w,hpt,hj,hw,hlt,heq',hbd,fun e => ?_⟩
    obtain ⟨r,t,_,_,_,_,htee,_,hzero⟩ :=
      saturated p n i v f a hn hi.1 hiv ⟨j,w,hpt,hj,hw,hlt,heq',hbd,ht⟩ e
    exact ⟨(ht e).1,⟨t,htee⟩,hzero⟩

  intro p n c s f a b m δ z w B hp hn hc _ hf hg ha hz hs hw hA hB hwin _ he
  obtain ⟨i,v,r,u,hv,hvp,hi,hiv,hev,hu,hud,hr,hru,hin,hout,_,hni,_,hnr,hsi,hfi⟩ := hwin
  have hg' : ¬ 3 ∣ 2*s-3^(2*n+1)*f := by
    rwa [show 2*s-3^(2*n+1)*f=z-w by dsimp [z,w];ring]
  have hgrid := grid p n s f a b c hc hs hw.1 hA.1 hB.1 he
  have hfa (j : ℕ) := onF p n s f c hn j (hgrid j).1 (hgrid j).2.1
  rcases le_or_gt p 3 with h|h
  · exact lowP p n i v r u c s f a b h hn hc hz hfa hA.2 hB.2 hv hvp hi hiv hu hud hr hru
      hin hout hni hnr hsi hfi he
  have hi' : point p s i v := ⟨by omega,by omega,hvp,hni⟩
  have hr' : point δ f r u := ⟨hr,hu,hud,hnr⟩
  have hwnd : window p δ s f :=
    ⟨i,v,r,u,hi',hi,hv,hiv,hev,hr',hru,hin,hout,outerBound _ _ _ _ _ _ hsi hfi⟩
  have hf0 := hfa 0
  rw [Nat.cast_zero,mul_zero] at hf0
  have hrestr := restriction p n s f a b c hn hc hz hf0 ⟨i,v,hi',hiv⟩ he
  exact finish p n c s f a b h hn hc hf hg' ha hA.2 hs hw.1 hA.1 hB.1 hfa
    (fun j => (hgrid j).1) hwnd hrestr he

end OMA.R_mo_446494_R3_H2_R1_H2_R1_H2_R1_H1_R1
