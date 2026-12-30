import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Normalize the root and cycle masses by the order, and the edge counts by its square.
Use cuts constant on a cycle triple and its complement to eliminate the root-to-cycle
edge counts. Split the resulting scalar inequalities by the smaller root mass.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

private lemma sum_seven (f : Fin 7 → ℚ) :
    (∑ i,f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [show (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0)))))) by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl]
  rw [add_zero]

private lemma for_seven {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ i, P i := by
  intro i
  fin_cases i
  all_goals assumption

set_option maxHeartbeats 800000 in
private lemma unordered_cut
    (m : (Bool ⊕ Fin 7) → (Bool ⊕ Fin 7) → ℚ)
    (s f : Fin 7 → ℚ) (l r : ℚ)
    (hsym : ∀ i j, m i j=m j i)
    (hll : m (.inl false) (.inl false)=0)
    (hrr : m (.inl true) (.inl true)=0)
    (hc : ∀ i j : Fin 7, m (.inr i) (.inr j)=if i+1=j∨j+1=i then s i*s j else 0) :
    let w : Bool ⊕ Fin 7 → ℚ := Sum.elim (fun b => if b then r else l) f
    (∑ i,∑ j,m i j*w i*w j) =
      2*(m (.inl false) (.inl true)*l*r +
        ∑ i : Fin 7, (m (.inl false) (.inr i)*l*f i +
          m (.inl true) (.inr i)*r*f i + s i*s (i+1)*f i*f (i+1))) := by
  dsimp only
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, if_false, if_true, hll, hrr, zero_mul,
    sum_seven, add_zero]
  have hflip (j : Fin 7) (q : Bool) := hsym (.inr j) (.inl q)
  simp only [hflip, hsym (.inl true) (.inl false), hc]
  simp only [Fin.reduceAdd, Fin.reduceSub, Fin.reduceEq, true_or, false_or, or_true, or_false, ite_true, ite_false, zero_mul, zero_add, add_zero]
  ring

set_option maxHeartbeats 800000 in
private lemma four_blocks
    (s u z : Fin 7 → ℚ) (x : ℚ)
    (i : Fin 7) (l r a b : ℚ) :
    let f : Fin 7 → ℚ := fun j => if j=i ∨ j=i+2 ∨ j=i+4 then a else b
    let K := s i+s (i+2)+s (i+4)
    let W := s (i+1)+s (i+3)+s (i+5)+s (i+6)
    let U := u i+u (i+2)+u (i+4)
    let Z := z i+z (i+2)+z (i+4)
    let V := u (i+1)+u (i+3)+u (i+5)+u (i+6)
    let L := z (i+1)+z (i+3)+z (i+5)+z (i+6)
    let P := s (i+5)*s (i+6)
    let O := (∑ j : Fin 7,s j*s (j+1))-P
    (∑ j, s j*f j)=a*K+b*W ∧
    x*l*r+(∑ j,(u j*l*f j+z j*r*f j+s j*s (j+1)*f j*f (j+1))) =
      x*l*r+l*(a*U+b*V)+r*(a*Z+b*L)+a*b*O+b^2*P := by
  revert i
  apply for_seven <;>
    dsimp only <;>
    simp only [sum_seven, Fin.reduceAdd, Fin.reduceSub, Fin.reduceEq, true_or, false_or, or_true, or_false, ite_true, ite_false] <;>
    constructor <;> ring

private lemma cycle_block_nonneg (s : Fin 7 → ℚ) (hs : ∀ i, 0 ≤ s i) (i : Fin 7) :
    s (i+5)*s (i+6) ≤ ∑ j : Fin 7,s j*s (j+1) := by
  simpa only [add_assoc, show (5:Fin 7)+1=6 by decide] using
    (Finset.single_le_sum (f := fun j : Fin 7 => s j*s (j+1))
      (fun j _ => mul_nonneg (hs j) (hs _)) (mem_univ (i+5)))

set_option maxHeartbeats 800000 in
private lemma root_caps (s u : Fin 7 → ℚ) (B : ℚ) (i : Fin 7)
    (h : ∀ j, u j+s j*(B+s (j+1)+s (j-1)) ≤ s j/2) :
    let K := s i+s (i+2)+s (i+4)
    let W := s (i+1)+s (i+3)+s (i+5)+s (i+6)
    let U := u i+u (i+2)+u (i+4)
    let V := u (i+1)+u (i+3)+u (i+5)+u (i+6)
    let P := s (i+5)*s (i+6)
    let O := (∑ j : Fin 7,s j*s (j+1))-P
    U+O ≤ (1/2-B)*K ∧ V+O+2*P ≤ (1/2-B)*W := by
  revert i
  apply for_seven
  all_goals
    dsimp only
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    simp only [sum_seven, Fin.reduceAdd, Fin.reduceSub, Fin.reduceEq, true_or, false_or, or_true, or_false] at *
    constructor <;> nlinarith only [h0,h1,h2,h3,h4,h5,h6]
private lemma cuts_lower
    (A B K W H ra rb p x u z v l o t e : ℚ)
    (hab : A ≤ B) (Hh : H ≤ 1/2) (hposA : 0 < H-A) (hposB : 0 < H-B)
    (hK : H-A ≤ K) (hmass : A+B+K+W=1)
    (ht : 0 ≤ t) (ho : 0 ≤ o) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hex : e=x+u+z+v+l+o+p)
    (har : ra = max 0 ((H-A-W)/K)) (hbr : rb = max 0 ((H-B-W)/K))
    (hcu : t < (H-A)/K*u) (hcz : t < (H-B)/K*z)
    (hcv : t < v+ra*(u+o)+p) (hcl : t < l+rb*(z+o)+p) :
    4*t+x+min 1 (W/K)*o-p < e := by
  have hk : 0 < K := lt_of_lt_of_le hposA hK
  have hKB : H-B ≤ K := by linarith
  have hp : 0 ≤ ra := har ▸ le_max_left _ _
  have hq : 0 ≤ rb := hbr ▸ le_max_left _ _
  have h1 : (H-B)/K ≤ 1-ra := by
    rw [har, max_def]
    split_ifs
    · rw [show (1:ℚ) = K/K from (div_self hk.ne').symm, ← sub_div]
      apply (div_le_div_iff_of_pos_right hk).2
      linarith
    · simpa using (div_le_iff₀ hk).2 (show H-B ≤ 1*K by linarith)
  have h2 : (H-A)/K ≤ 1-rb := by
    rw [hbr, max_def]
    split_ifs
    · rw [show (1:ℚ) = K/K from (div_self hk.ne').symm, ← sub_div]
      apply (div_le_div_iff_of_pos_right hk).2
      linarith
    · simpa using (div_le_iff₀ hk).2 (show H-A ≤ 1*K by linarith)
  have hmA := (div_pos hposA hk)
  have hmB := (div_pos hposB hk)
  have hs : 0 ≤ (H-A)/K*u := mul_nonneg hmA.le hu
  have hv : 0 ≤ (H-B)/K*z := mul_nonneg hmB.le hz
  have hxy : t*t < (((H-A)/K)*u)*(((H-B)/K)*z) := by
    exact (mul_le_mul_of_nonneg_left hcz.le ht).trans_lt
      (mul_lt_mul_of_pos_right hcu (ht.trans_lt hcz))
  have hcross : 2*t < ((H-B)/K)*u+((H-A)/K)*z := by
    by_contra! hbad
    have ha := mul_nonneg hmB.le hu
    have hb := mul_nonneg hmA.le hz
    have hnn := mul_nonneg (show 0 ≤ 2*t-(((H-B)/K)*u+((H-A)/K)*z) by linarith)
      (show 0 ≤ 2*t+(((H-B)/K)*u+((H-A)/K)*z) by linarith)
    nlinarith [sq_nonneg (((H-B)/K)*u-((H-A)/K)*z)]
  have hcross' : 2*t < (1-ra)*u+(1-rb)*z := by
    have hA := mul_le_mul_of_nonneg_right h1 hu
    have hB := mul_le_mul_of_nonneg_right h2 hz
    linarith
  have hmass' : min 1 (W/K) ≤ 1-ra-rb := by
    rw [har,hbr,max_def,max_def]
    split_ifs
    · refine (min_le_right (1:ℚ) (W/K)).trans ?_
      rw [show (1:ℚ) = K/K from (div_self hk.ne').symm, ← sub_div, ← sub_div]
      exact (div_le_div_iff_of_pos_right hk).2 (by linarith)
    · refine (min_le_right (1:ℚ) (W/K)).trans ?_
      rw [show (1:ℚ) = K/K from (div_self hk.ne').symm, sub_zero, ← sub_div]
      exact (div_le_div_iff_of_pos_right hk).2 (by linarith)
    · refine (min_le_right (1:ℚ) (W/K)).trans ?_
      rw [show (1:ℚ) = K/K from (div_self hk.ne').symm, sub_zero, ← sub_div]
      exact (div_le_div_iff_of_pos_right hk).2 (by linarith)
    · exact (by simpa only [sub_zero] using (min_le_left (1:ℚ) (W/K)))
  have ha := mul_le_mul_of_nonneg_right hmass' ho
  linarith

private lemma add_cycle_cut
    (t μ δ w u v c p : ℚ) (hμ : 0 ≤ μ) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hd : 0 ≤ δ) (hw : 0 < w) (hdw : δ ≤ w)
    (hcap : v+c+2*p ≤ μ*w) (hcut : t < u+(δ/w)*(v+c)+(δ/w)^2*p) :
    t-μ*δ < u := by
  have hθ := div_nonneg hd hw.le
  have hθ₁ : δ/w ≤ 1 := (div_le_iff₀ hw).2 (by linarith)
  have hθ₂ : (δ/w)^2*p ≤ (δ/w)*(2*p) := by
    have hθ₃ := mul_le_mul_of_nonneg_right hθ₁ (show 0 ≤ δ/w * p by positivity)
    nlinarith [mul_nonneg hθ hp]
  have he := mul_le_mul_of_nonneg_left hcap hθ
  have hm : (δ/w)*(μ*w) = μ*δ := by field_simp <;> ring
  rw [hm] at he
  linarith

private lemma cuts_lower_bounded
    (t x u z v l o p e a b U Z : ℚ)
    (ha₁ : a ≤ 1) (hb₁ : b ≤ 1)
    (hx : U ≤ u) (hy : Z ≤ z)
    (he : e=x+u+z+v+l+o+p)
    (hcv : t < v+a*(u+o)+p) (hcl : t < l+b*(z+o)+p) :
    2*t+x+(1-a-b)*o-p+(1-a)*U+(1-b)*Z < e := by
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha₁)
  have h₂ := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb₁)
  linarith

private lemma both_roots_with_remainder
    (t x u z v l o p e a b β X U Z : ℚ)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hl : 0 ≤ l) (hb : 0 ≤ β) (hb₁ : β ≤ 1)
    (ha : a ≤ β) (hb' : b ≤ β)
    (hX : X ≤ x) (hU : U ≤ u) (hZ : Z ≤ z)
    (he : e=x+u+z+v+l+o+p)
    (h₁ : t < v+a*(x+l)+p) (h₂ : t < l+b*(x+v)+p) :
    o+U+Z+(2*t+(1-β)*(X-p))/(1+β) < e := by
  have h₃ := mul_le_mul_of_nonneg_right ha (show 0 ≤ x+l by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hb' (show 0 ≤ x+v by positivity)
  have hX' := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hb₁)
  have hp : 0 < 1+β := by positivity
  suffices hh : (2*t+(1-β)*(X-p))/(1+β) < e-(o+U+Z) by linarith
  apply (div_lt_iff₀ hp).2
  nlinarith [mul_nonneg (show 0 ≤ u-U by linarith) hb,
    mul_nonneg (show 0 ≤ z-Z by linarith) hb]

private lemma cycle_edges_lower
    (A B t x f g E e X emax : ℚ)
    (hA : 0 < A) (hB : 0 < B)
    (hs : 1/2 ≤ A+B) (hx : X ≤ x) (hem : e ≤ emax)
    (hf : e=x+f+g+E)
    (h₁ : t < E+(A+B-1/2)/A*f) (h₂ : t < E+(A+B-1/2)/B*g) :
    2*(A+B)*t-(2*(A+B)-1)*(emax-X) < E := by
  have h₃ := mul_lt_mul_of_pos_left h₁ hA
  have h₄ := mul_lt_mul_of_pos_left h₂ hB
  have fA : A*((A+B-1/2)/A*f) = (A+B-1/2)*f := by field_simp
  have fB : B*((A+B-1/2)/B*g) = (A+B-1/2)*g := by field_simp
  rw [mul_add, fA] at h₃
  rw [mul_add, fB] at h₄
  have h₅ := mul_le_mul_of_nonneg_left (show f+g+E ≤ emax-X by linarith)
    (show 0 ≤ A+B-1/2 by linarith)
  linarith

private lemma fill_fraction (m d : ℚ) (hd : 0 < d) (h : m ≤ d) :
    0 ≤ max 0 (m/d) ∧ max 0 (m/d) ≤ 1 ∧ m ≤ d*max 0 (m/d) := by
  refine ⟨le_max_left _ _, max_le (by norm_num) ((div_le_iff₀ hd).2 (by simpa using h)), ?_⟩
  have hm := mul_le_mul_of_nonneg_left (le_max_right 0 (m/d)) hd.le
  have he : d*(m/d)=m := by field_simp
  rwa [he] at hm

set_option maxHeartbeats 800000 in
private lemma triple_rows (A B H K W X U Z V L O P e : ℚ)
    (hA : 0 < A) (hB : A ≤ B) (hH : B < H) (hh : H ≤ 1/2)
    (hk : 0 < K) (hkmax : K ≤ 1/2) (hw : 0 < W) (hm : A+B+K+W=1)
    (hn : 0 ≤ X ∧ 0 ≤ U ∧ 0 ≤ Z ∧ 0 ≤ V ∧ 0 ≤ L ∧ 0 ≤ O ∧ 0 ≤ P)
    (hcapA : U+O ≤ (1/2-B)*K ∧ V+O+2*P ≤ (1/2-B)*W)
    (hcapB : Z+O ≤ (1/2-A)*K ∧ L+O+2*P ≤ (1/2-A)*W)
    (he : e=X+U+Z+V+L+O+P) (hemax : e ≤ 1/9)
    (hcut : ∀ l r a b : ℚ, (0 ≤ l ∧ l ≤ 1) → (0 ≤ r ∧ r ≤ 1) →
      (0 ≤ a ∧ a ≤ 1) → (0 ≤ b ∧ b ≤ 1) →
      H ≤ l*A+r*B+a*K+b*W →
      1/50 < X*l*r+l*(a*U+b*V)+r*(a*Z+b*L)+a*b*O+b^2*P) :
    let t : ℚ := 1/50
    let lo (D M : ℚ) := if H-D ≤ K then t*K/(H-D) else max 0 (t-(1/2-M)*(H-D-K))
    let a := max 0 ((H-A-W)/K)
    let b := max 0 ((H-B-W)/K)
    let q := max 0 ((H-A-W)/B)
    O+lo A B ≤ (1/2-B)*K ∧
    2*t+X+(1-a-b)*O-P+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
    O+lo A B+lo B A+(2*t+(1-q)*(X-P))/(1+q) < 1/9 ∧
    (H-A ≤ K → 4*t+X+min 1 (W/K)*O-P < 1/9) := by
  let t : ℚ := 1/50
  let lo (D M : ℚ) := if H-D ≤ K then t*K/(H-D) else max 0 (t-(1/2-M)*(H-D-K))
  let a := max 0 ((H-A-W)/K)
  let b := max 0 ((H-B-W)/K)
  let q := max 0 ((H-A-W)/B)
  have hpB : 0 < B := hA.trans_le hB
  have hposA : 0 < H-A := by linarith
  have hposB : 0 < H-B := by linarith
  obtain ⟨hX,hU,hZ,hV,hL,hO,hP⟩ := hn
  have hbase : ∀ D M Y F : ℚ, D+M+K+W=1 → 0 < H-D → M ≤ 1/2 → 0 ≤ Y → 0 ≤ F →
      F+O+2*P ≤ (1/2-M)*W →
      (∀ a b : ℚ, (0 ≤ a ∧ a ≤ 1) → (0 ≤ b ∧ b ≤ 1) →
         H ≤ D+a*K+b*W → t < a*Y+b*F+a*b*O+b^2*P) →
      lo D M ≤ Y := by
    intro D M Y F hsum hd hM hY hF hc hc'
    by_cases h : H-D ≤ K
    · have hfrac := fill_fraction (H-D) K hk h
      have hcut₁ := hc' ((H-D)/K) 0
        ⟨div_nonneg hd.le hk.le, (div_le_iff₀ hk).2 (by simpa using h)⟩
        (by norm_num) (by field_simp <;> ring_nf <;> linarith)
      simp only [mul_zero, zero_add, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul] at hcut₁
      simp only [lo, if_pos h]
      apply (div_le_iff₀ hd).2
      have hcK := mul_lt_mul_of_pos_right hcut₁ hk
      have heq : ((H-D)/K)*Y*K=(H-D)*Y := by field_simp
      rw [heq] at hcK
      linarith
    · have hd' : 0 ≤ H-D-K := by linarith
      have hw' : H-D-K ≤ W := by linarith
      have hfrac := fill_fraction (H-D-K) W hw hw'
      have hcut₁ := hc' 1 ((H-D-K)/W) (by norm_num)
        ⟨div_nonneg hd' hw.le, (div_le_iff₀ hw).2 (by simpa using hw')⟩
        (by field_simp <;> ring_nf <;> linarith)
      have hcut₂ : t < Y+((H-D-K)/W)*(F+O)+((H-D-K)/W)^2*P := by
        linear_combination hcut₁
      simp only [lo, if_neg h]
      exact max_le hY (add_cycle_cut t (1/2-M) (H-D-K) W Y F O P
        (by linarith) hF hO hP hd' hw hw' hc hcut₂).le
  have hu : lo A B ≤ U := by
    apply hbase A B U V hm hposA (by linarith only [hH,hh]) hU hV hcapA.2
    intro c d hc hd hmass
    have h := hcut 1 0 c d (by norm_num) (by norm_num) hc hd (by simpa using hmass)
    dsimp [t]
    linear_combination h
  have hz : lo B A ≤ Z := by
    apply hbase B A Z L (by linarith only [hm]) hposB (by linarith only [hB,hH,hh]) hZ hL hcapB.2
    intro c d hc hd hmass
    have h := hcut 0 1 c d (by norm_num) (by norm_num) hc hd (by simpa using hmass)
    dsimp [t]
    linear_combination h
  have ha := fill_fraction (H-A-W) K hk (by linarith : H-A-W ≤ K)
  have hb := fill_fraction (H-B-W) K hk (by linarith : H-B-W ≤ K)
  have ha' : 0 ≤ a ∧ a ≤ 1 := ⟨ha.1,ha.2.1⟩
  have hb' : 0 ≤ b ∧ b ≤ 1 := ⟨hb.1,hb.2.1⟩
  have hv : t < V+a*(U+O)+P := by
    have h := hcut 1 0 a 1 (by norm_num) (by norm_num) ha' (by norm_num)
      (by change H ≤ 1*A+0*B+a*K+1*W; have hhf := ha.2.2; change _ ≤ _*a at hhf; nlinarith only [hhf])
    dsimp [t]
    linear_combination h
  have hl : t < L+b*(Z+O)+P := by
    have h := hcut 0 1 b 1 (by norm_num) (by norm_num) hb' (by norm_num)
      (by change H ≤ 0*A+1*B+b*K+1*W; have hhf := hb.2.2; change _ ≤ _*b at hhf; nlinarith only [hhf])
    dsimp [t]
    linear_combination h
  have hq := fill_fraction (H-A-W) B hpB (by linarith : H-A-W ≤ B)
  let p := max 0 ((H-B-W)/A)
  have hp := fill_fraction (H-B-W) A hA (by linarith : H-B-W ≤ A)
  have hpq : p ≤ q := by
    simp only [p,q]
    apply max_le_max_left
    rw [div_le_div_iff₀ hA hpB]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ A+B+W-H by linarith)]
  have hvr : t < V+q*(X+L)+P := by
    have h := hcut 1 q 0 1 (by norm_num) ⟨hq.1,hq.2.1⟩ (by norm_num) (by norm_num)
      (by change H ≤ 1*A+q*B+0*K+1*W; have hhf := hq.2.2; change _ ≤ _*q at hhf; nlinarith only [hhf])
    dsimp [t]
    linear_combination h
  have hlr : t < L+p*(X+V)+P := by
    have h := hcut p 1 0 1 ⟨hp.1,hp.2.1⟩ (by norm_num) (by norm_num) (by norm_num)
      (by change H ≤ p*A+1*B+0*K+1*W; have hhf := hp.2.2; change _ ≤ _*p at hhf; nlinarith only [hhf])
    dsimp [t]
    linear_combination h
  change O+lo A B ≤ (1/2-B)*K ∧ _ ∧ _ ∧ _
  refine ⟨by linarith only [hu,hcapA.1], ?_, ?_, ?_⟩
  · exact (cuts_lower_bounded t X U Z V L O P e a b (lo A B) (lo B A)
      ha'.2 hb'.2 hu hz he hv hl).trans_le hemax
  · exact (both_roots_with_remainder t X U Z V L O P e q p q X (lo A B) (lo B A)
      hX hV hL hq.1 hq.2.1 le_rfl hpq le_rfl hu hz he hvr hlr).trans_le hemax
  · intro hK
    have hK' : H-B ≤ K := by linarith
    have hcuts (c d : ℚ) (hc : 0 ≤ c∧c ≤ 1) (hd : 0 ≤ d∧d ≤ 1) :
        (H ≤ A+c*K → t < c*U) ∧ (H ≤ B+d*K → t < d*Z) := by
      constructor
      · intro h
        have hh' := hcut 1 0 c 0 (by norm_num) (by norm_num) hc (by norm_num) (by simpa using h)
        dsimp [t]
        linear_combination hh'
      · intro h
        have hh' := hcut 0 1 d 0 (by norm_num) (by norm_num) hd (by norm_num) (by simpa using h)
        dsimp [t]
        linear_combination hh'
    have ⟨hc, hd⟩ := hcuts ((H-A)/K) ((H-B)/K)
      ⟨div_nonneg hposA.le hk.le,(div_le_iff₀ hk).2 (by simpa using hK)⟩
      ⟨div_nonneg hposB.le hk.le,(div_le_iff₀ hk).2 (by simpa using hK')⟩
    exact (cuts_lower A B K W H a b P X U Z V L O t e hB hh hposA hposB hK hm
      (by norm_num [t]) hO hU hZ he rfl rfl
      (hc (by rw [div_mul_cancel₀ _ hk.ne']; linarith))
      (hd (by rw [div_mul_cancel₀ _ hk.ne']; linarith)) hv hl).trans_le hemax
def H1 : Prop :=
  ∀ (A B H x : ℚ) (s : Fin 7 → ℚ) (j : Fin 7),
  let K i := s i+s (i+2)+s (i+4)
  let E := ∑ i : Fin 7,s i*s (i+1)
  let t : ℚ := 1/50
  0 < A → A ≤ B → B ≤ 7/25 → 6/13 ≤ H → H ≤ 1/2 → 1/2 ≤ A+B →
  (∀ i,0 < s i) → A+B+(∑ i,s i)=1 →
  (∀ i,K i ≤ K j) → K j ≤ A → H ≤ A+K j →
  (3/500 < E ∧ E < 11/250) → t*A/(H-B) < x →
  2*(A+B)*t-(2*(A+B)-1)*(1/9-x) < E →
  (∀ i,
    let k := K i
    let w := s (i+1)+s (i+3)+s (i+5)+s (i+6)
    let p := s (i+5)*s (i+6)
    let o := E-p
    let lo (D M : ℚ) := if H-D ≤ k then t*k/(H-D) else max 0 (t-(1/2-M)*(H-D-k))
    let a := max 0 ((H-A-w)/k)
    let b := max 0 ((H-B-w)/k)
    let q := max 0 ((H-A-w)/B)
    o+lo A B ≤ (1/2-B)*k ∧
    2*t+x+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
    o+lo A B+lo B A+(2*t+(1-q)*(x-p))/(1+q) < 1/9 ∧
    (H-A ≤ k → 4*t+x+min 1 (w/k)*o-p < 1/9)) →
  A ≤ 13/50 → False

def H2 : Prop :=
  ∀ (A B H x : ℚ) (s : Fin 7 → ℚ) (j : Fin 7),
  let K i := s i+s (i+2)+s (i+4)
  let E := ∑ i : Fin 7,s i*s (i+1)
  let t : ℚ := 1/50
  0 < A → A ≤ B → B ≤ 7/25 → 6/13 ≤ H → H ≤ 1/2 → 1/2 ≤ A+B →
  (∀ i,0 < s i) → A+B+(∑ i,s i)=1 →
  (∀ i,K i ≤ K j) → K j ≤ A → H ≤ A+K j →
  (3/500 < E ∧ E < 11/250) → t*A/(H-B) < x →
  2*(A+B)*t-(2*(A+B)-1)*(1/9-x) < E →
  (∀ i,
    let k := K i
    let w := s (i+1)+s (i+3)+s (i+5)+s (i+6)
    let p := s (i+5)*s (i+6)
    let o := E-p
    let lo (D M : ℚ) := if H-D ≤ k then t*k/(H-D) else max 0 (t-(1/2-M)*(H-D-k))
    let a := max 0 ((H-A-w)/k)
    let b := max 0 ((H-B-w)/k)
    let q := max 0 ((H-A-w)/B)
    o+lo A B ≤ (1/2-B)*k ∧
    2*t+x+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
    o+lo A B+lo B A+(2*t+(1-q)*(x-p))/(1+q) < 1/9 ∧
    (H-A ≤ k → 4*t+x+min 1 (w/k)*o-p < 1/9)) →
  (13/50 < A ∧ A ≤ 267/1000) → False

def H3 : Prop :=
  ∀ (A B H x : ℚ) (s : Fin 7 → ℚ) (j : Fin 7),
  let K i := s i+s (i+2)+s (i+4)
  let E := ∑ i : Fin 7,s i*s (i+1)
  let t : ℚ := 1/50
  0 < A → A ≤ B → B ≤ 7/25 → 6/13 ≤ H → H ≤ 1/2 → 1/2 ≤ A+B →
  (∀ i,0 < s i) → A+B+(∑ i,s i)=1 →
  (∀ i,K i ≤ K j) → K j ≤ A → H ≤ A+K j →
  (3/500 < E ∧ E < 11/250) → t*A/(H-B) < x →
  2*(A+B)*t-(2*(A+B)-1)*(1/9-x) < E →
  (∀ i,
    let k := K i
    let w := s (i+1)+s (i+3)+s (i+5)+s (i+6)
    let p := s (i+5)*s (i+6)
    let o := E-p
    let lo (D M : ℚ) := if H-D ≤ k then t*k/(H-D) else max 0 (t-(1/2-M)*(H-D-k))
    let a := max 0 ((H-A-w)/k)
    let b := max 0 ((H-B-w)/k)
    let q := max 0 ((H-A-w)/B)
    o+lo A B ≤ (1/2-B)*k ∧
    2*t+x+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
    o+lo A B+lo B A+(2*t+(1-q)*(x-p))/(1+q) < 1/9 ∧
    (H-A ≤ k → 4*t+x+min 1 (w/k)*o-p < 1/9)) →
  (267/1000 < A ∧ A ≤ 273/1000) → False

def H4 : Prop :=
  ∀ (A B H x : ℚ) (s : Fin 7 → ℚ) (j : Fin 7),
  let K i := s i+s (i+2)+s (i+4)
  let E := ∑ i : Fin 7,s i*s (i+1)
  let t : ℚ := 1/50
  0 < A → A ≤ B → B ≤ 7/25 → 6/13 ≤ H → H ≤ 1/2 → 1/2 ≤ A+B →
  (∀ i,0 < s i) → A+B+(∑ i,s i)=1 →
  (∀ i,K i ≤ K j) → K j ≤ A → H ≤ A+K j →
  (3/500 < E ∧ E < 11/250) → t*A/(H-B) < x →
  2*(A+B)*t-(2*(A+B)-1)*(1/9-x) < E →
  (∀ i,
    let k := K i
    let w := s (i+1)+s (i+3)+s (i+5)+s (i+6)
    let p := s (i+5)*s (i+6)
    let o := E-p
    let lo (D M : ℚ) := if H-D ≤ k then t*k/(H-D) else max 0 (t-(1/2-M)*(H-D-k))
    let a := max 0 ((H-A-w)/k)
    let b := max 0 ((H-B-w)/k)
    let q := max 0 ((H-A-w)/B)
    o+lo A B ≤ (1/2-B)*k ∧
    2*t+x+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
    o+lo A B+lo B A+(2*t+(1-q)*(x-p))/(1+q) < 1/9 ∧
    (H-A ≤ k → 4*t+x+min 1 (w/k)*o-p < 1/9)) →
  273/1000 < A → False

section
set_option maxHeartbeats 650000 in
private lemma normalized (cert1 : H1) (cert2 : H2) (cert3 : H3) (cert4 : H4)
    (A B H x en : ℚ) (s u z : Fin 7 → ℚ) (j : Fin 7)
    (hApos : 0 < A) (hab : A ≤ B) (hb28 : B ≤ 7/25) (hHlo : 6/13 ≤ H)
    (hHhi : H ≤ 1/2) (hS : 1/2 ≤ A+B) (hspos : ∀ i, 0 < s i)
    (hmt : A+B+(∑ i,s i)=1)
    (hshift : ∀ i : Fin 7, s i+s (i+2)+s (i+4)+(s (i+1)+s (i+3)+s (i+5)+s (i+6))
      = ∑ p : Fin 7,s p)
    (hp : 0 ≤ x) (hu : ∀ i, 0 ≤ u i) (hz : ∀ i, 0 ≤ z i)
    (hen : en ≤ 1/9)
    (capU : ∀ i, u i+s i*(B+s (i+1)+s (i-1)) ≤ s i/2)
    (capZ : ∀ i, z i+s i*(A+s (i+1)+s (i-1)) ≤ s i/2)
    (cut : ∀ (l r : ℚ) (f : Fin 7 → ℚ), (0 ≤ l ∧ l ≤ 1) → (0 ≤ r ∧ r ≤ 1) →
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
      H ≤ l*A+r*B+∑ i,s i*f i →
      1/50 < x*l*r+∑ i : Fin 7,(u i*l*f i+z i*r*f i+s i*s (i+1)*f i*f (i+1))) :
    let E := ∑ i : Fin 7,s i*s (i+1)
    let K (i : Fin 7) := s i+s (i+2)+s (i+4)
    (∀ i,K i ≤ K j) → K j ≤ A → H ≤ A+K j →
    (3/500 < E ∧ E < 11/250) →
    en = x+(∑ i,(u i+z i))+E →
    False := by
  intro E K hkmax hkA hkH hEn htotal
  have hBpos : 0 < B := hApos.trans_le hab
  have hHB : B < H := by linarith only [hb28,hHlo]
  have hx : (1/50 : ℚ)*A/(H-B) < x := by
    have hd : 0 < H-B := sub_pos.mpr hHB
    have hr := fill_fraction (H-B) A hApos (by linarith only [hHhi,hS] : H-B ≤ A)
    have hfrac : (H-B)/A = max 0 ((H-B)/A) :=
      (max_eq_right (div_nonneg hd.le hApos.le)).symm
    have htest := cut ((H-B)/A) 1 (fun _ => 0)
      (by rw [hfrac]; exact ⟨hr.1,hr.2.1⟩) (by norm_num) (fun _ => by norm_num)
      (by simp [div_mul_cancel₀ _ hApos.ne'])
    simp only [mul_one, mul_zero, zero_add, Finset.sum_const_zero, add_zero] at htest
    apply (div_lt_iff₀ hd).2
    have hh := mul_lt_mul_of_pos_right htest hApos
    have hh' : x*((H-B)/A)*A = x*(H-B) := by field_simp
    rwa [hh'] at hh
  have hva : 0 ≤ (A+B-1/2)/A ∧ (A+B-1/2)/A ≤ 1 :=
    ⟨div_nonneg (by linarith only [hS]) hApos.le, (div_le_iff₀ hApos).2 (by linarith only [hb28])⟩
  have hvb : 0 ≤ (A+B-1/2)/B ∧ (A+B-1/2)/B ≤ 1 :=
    ⟨div_nonneg (by linarith only [hS]) hBpos.le, (div_le_iff₀ hBpos).2 (by linarith only [hab,hb28])⟩
  have hpA : ((A+B-1/2)/A)*A = A+B-1/2 := div_mul_cancel₀ _ hApos.ne'
  have hpB : ((A+B-1/2)/B)*B = A+B-1/2 := div_mul_cancel₀ _ hBpos.ne'
  have hcu := cut ((A+B-1/2)/A) 0 (fun _ => 1) hva (by norm_num) (by simp)
    (by simp only [hpA,zero_mul,add_zero,mul_one]; linarith only [hHhi,hmt])
  have hcz := cut 0 ((A+B-1/2)/B) (fun _ => 1) (by norm_num) hvb (by simp)
    (by simp only [hpB,zero_mul,zero_add,mul_one]; linarith only [hHhi,hmt])
  have hcel : 2*(A+B)*(1/50)-(2*(A+B)-1)*(1/9-x) < E := by
    apply cycle_edges_lower A B (1/50) x (∑ i,u i) (∑ i,z i) E en x (1/9)
      hApos hBpos hS le_rfl hen
    · simpa [sum_add_distrib,add_assoc] using htotal
    · simpa only [E,zero_mul,mul_zero,zero_add,add_zero,mul_one,sum_add_distrib,← sum_mul,
        add_comm, mul_comm ((A+B-1/2)/A)] using hcu
    · simpa only [E,zero_mul,mul_zero,zero_add,add_zero,mul_one,sum_add_distrib,← sum_mul,
        add_comm, mul_comm ((A+B-1/2)/B)] using hcz
  have rows (i : Fin 7) :
      let k := K i
      let w := s (i+1)+s (i+3)+s (i+5)+s (i+6)
      let p := s (i+5)*s (i+6)
      let o := E-p
      let t : ℚ := 1/50
      let lo (D M : ℚ) := if H-D ≤ k then t*k/(H-D) else max 0 (t-(1/2-M)*(H-D-k))
      let a := max 0 ((H-A-w)/k)
      let b := max 0 ((H-B-w)/k)
      let q := max 0 ((H-A-w)/B)
      o+lo A B ≤ (1/2-B)*k ∧
      2*t+x+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
      o+lo A B+lo B A+(2*t+(1-q)*(x-p))/(1+q) < 1/9 ∧
      (H-A ≤ k → 4*t+x+min 1 (w/k)*o-p < 1/9) := by
    let w := s (i+1)+s (i+3)+s (i+5)+s (i+6)
    let p := s (i+5)*s (i+6)
    let o := E-p
    let U := u i+u (i+2)+u (i+4)
    let V := u (i+1)+u (i+3)+u (i+5)+u (i+6)
    let Z := z i+z (i+2)+z (i+4)
    let L := z (i+1)+z (i+3)+z (i+5)+z (i+6)
    apply triple_rows A B H (K i) w x U Z V L o p en
      hApos hab hHB hHhi (add_pos (add_pos (hspos i) (hspos _)) (hspos _))
      (by linarith only [hkmax i,hkA,hab,hb28])
      (add_pos (add_pos (add_pos (hspos _) (hspos _)) (hspos _)) (hspos _)) (by dsimp [w]; linarith only [hmt,hshift i]) 
    · refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact add_nonneg (add_nonneg (hu _) (hu _)) (hu _)
      · exact add_nonneg (add_nonneg (hz _) (hz _)) (hz _)
      · exact add_nonneg (add_nonneg (add_nonneg (hu _) (hu _)) (hu _)) (hu _)
      · exact add_nonneg (add_nonneg (add_nonneg (hz _) (hz _)) (hz _)) (hz _)
      · exact sub_nonneg.mpr (cycle_block_nonneg s (fun i => (hspos i).le) i)
      · exact mul_nonneg (hspos _).le (hspos _).le
    · exact root_caps s u B i capU
    · exact root_caps s z A i capZ
    · have hsplitU (j : Fin 7) : (∑ i,u i) =
          u j+u (j+2)+u (j+4)+(u (j+1)+u (j+3)+u (j+5)+u (j+6)) := by
        revert j
        apply for_seven <;> simp only [sum_seven, Fin.reduceAdd] <;> ring
      have hsplitZ (j : Fin 7) : (∑ i,z i) =
          z j+z (j+2)+z (j+4)+(z (j+1)+z (j+3)+z (j+5)+z (j+6)) := by
        revert j
        apply for_seven <;> simp only [sum_seven, Fin.reduceAdd] <;> ring
      dsimp [U,V,Z,L,o]
      rw [sum_add_distrib,hsplitU i,hsplitZ i] at htotal
      linarith only [htotal]
    · exact hen
    · intro l r a b hl hr ha hb hfill'
      let f : Fin 7 → ℚ := fun j => if j=i ∨ j=i+2 ∨ j=i+4 then a else b
      have hf (j : Fin 7) : 0 ≤ f j ∧ f j ≤ 1 := by
        dsimp [f]
        split <;> assumption
      have hblk := four_blocks s u z x i l r a b
      have hh := cut l r f hl hr hf (by rw [hblk.1]; simpa only [K,w,add_assoc] using hfill')
      rwa [hblk.2] at hh
  by_cases h1 : A ≤ 13/50
  · exact cert1 A B H x s j hApos hab hb28 hHlo hHhi hS hspos hmt hkmax hkA hkH hEn hx hcel rows h1
  by_cases h2 : A ≤ 267/1000
  · exact cert2 A B H x s j hApos hab hb28 hHlo hHhi hS hspos hmt hkmax hkA hkH hEn hx hcel rows
      ⟨lt_of_not_ge h1,h2⟩
  by_cases h3 : A ≤ 273/1000
  · exact cert3 A B H x s j hApos hab hb28 hHlo hHhi hS hspos hmt hkmax hkA hkH hEn hx hcel rows
      ⟨lt_of_not_ge h2,h3⟩
  · exact cert4 A B H x s j hApos hab hb28 hHlo hHhi hS hspos hmt hkmax hkA hkH hEn hx hcel rows (lt_of_not_ge h3)

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro cert1 cert2 cert3 cert4 n e mass edges
  dsimp only
  intro hn hmass hs _hel hemax hedges hAl hAB _hB0 hsum _hsu hEl hEu hb hll hrr hc
    _hd hcapU hcapZ _hpair hB j hj hfill hkle
  by_contra hbad
  let N : ℚ := n
  let A : ℚ := (mass (.inl false) : ℚ)/N
  let B : ℚ := (mass (.inl true) : ℚ)/N
  let H : ℚ := (↑(n/2) : ℚ)/N
  let s (i : Fin 7) : ℚ := (mass (.inr i) : ℚ)/N
  let m (i q : Bool ⊕ Fin 7) : ℚ := (edges i q : ℚ)/N^2
  let x := m (.inl false) (.inl true)
  let u (i : Fin 7) := m (.inl false) (.inr i)
  let z (i : Fin 7) := m (.inl true) (.inr i)
  let E := ∑ i : Fin 7, s i*s (i+1)
  let en : ℚ := (e : ℚ)/N^2
  let K (i : Fin 7) := s i+s (i+2)+s (i+4)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hN2 : 0 < N^2 := by positivity
  have hApos : 0 < A := by
    apply div_pos _ hN
    exact_mod_cast (show 0 < mass (.inl false) by omega)
  have hab : A ≤ B := by
    apply (div_le_div_iff_of_pos_right hN).2
    exact_mod_cast hAB
  have hBpos : 0 < B := hApos.trans_le hab
  have hb28 : B ≤ 7/25 := by
    apply (div_le_iff₀ hN).2
    have h : (25:ℚ)*mass (.inl true) ≤ 7*N := by dsimp [N]; exact_mod_cast hB
    linarith only [h]
  have hHlo : 6/13 ≤ H := by
    apply (le_div_iff₀ hN).2
    have hh : (6:ℚ)*N ≤ 13*(↑(n/2) : ℚ) := by
      dsimp [N]
      exact_mod_cast (show 6*n ≤ 13*(n/2) by omega)
    linarith only [hh]
  have hHhi : H ≤ 1/2 := by
    apply (div_le_iff₀ hN).2
    have hh : (2:ℚ)*(↑(n/2) : ℚ) ≤ N := by
      dsimp [N]
      exact_mod_cast (show 2*(n/2) ≤ n by omega)
    linarith only [hh]
  have hHB : B < H := by linarith only [hb28,hHlo]
  have hS : 1/2 ≤ A+B := by
    dsimp [A,B]
    rw [← add_div]
    apply (le_div_iff₀ hN).2
    have hh : N < 2*((mass (.inl false) : ℚ)+mass (.inl true)) := by dsimp [N]; exact_mod_cast hsum
    linarith only [hh]
  have hspos (i : Fin 7) : 0 < s i := div_pos (by exact_mod_cast hs i) hN
  have hm (i q : Bool ⊕ Fin 7) : 0 ≤ m i q := by dsimp [m]; positivity
  have hmt : A+B+(∑ i,s i)=1 := by
    have hh := congrArg (fun k : ℕ => (k : ℚ)) hmass
    push_cast at hh
    rw [Fintype.sum_sum_type,Fintype.sum_bool] at hh
    dsimp [A,B,s]
    rw [← Finset.sum_div, ← add_div, ← add_div, add_comm ((mass (.inl false) : ℚ)), hh, div_self hN.ne']
  have hshift (i : Fin 7) :
      K i + (s (i+1)+s (i+3)+s (i+5)+s (i+6)) = ∑ p : Fin 7,s p := by
    revert i
    apply for_seven <;> dsimp only [K] <;> simp only [sum_seven, Fin.reduceAdd] <;> ring
  have hkmax (i : Fin 7) : K i ≤ K j := by
    dsimp [K,s]
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hN).2
    exact_mod_cast hj i
  have hkA : K j ≤ A := by
    dsimp [K,s,A]
    rw [← add_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hN).2
    exact_mod_cast hkle
  have hkH : H ≤ A+K j := by
    dsimp [H,K,s,A]
    rw [← add_div, ← add_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hN).2
    exact_mod_cast hfill
  have hsym (i q : Bool ⊕ Fin 7) : m i q=m q i := by unfold m; rw [(hb i q).1]
  have hmll : m (.inl false) (.inl false) = 0 := by simp [m,hll]
  have hmrr : m (.inl true) (.inl true) = 0 := by simp [m,hrr]
  have hmc (i q : Fin 7) : m (.inr i) (.inr q)=if i+1=q∨q+1=i then s i*s q else 0 := by
    simp only [m,hc,s]
    split_ifs <;> push_cast
    · ring
    · exact zero_div _
  have hEraw : E = (↑(∑ i : Fin 7,mass (.inr i)*mass (.inr (i+1))) : ℚ)/N^2 := by
    simp only [E,s,Nat.cast_sum,Nat.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hEn : 3/500 < E ∧ E < 11/250 := by
    rw [hEraw]
    constructor
    · apply (lt_div_iff₀ hN2).2
      have h : (3:ℚ)*N^2 < 500*(↑(∑ i : Fin 7,mass (.inr i)*mass (.inr (i+1))) : ℚ) := by
        dsimp [N]
        exact_mod_cast hEl
      linarith only [h]
    · apply (div_lt_iff₀ hN2).2
      have h : (250:ℚ)*(↑(∑ i : Fin 7,mass (.inr i)*mass (.inr (i+1))) : ℚ) < 11*N^2 := by
        dsimp [N]
        exact_mod_cast hEu
      linarith only [h]
  have hen : en ≤ 1/9 := by
    apply (div_le_iff₀ hN2).2
    have h : (9:ℚ)*e ≤ N^2 := by dsimp [N]; exact_mod_cast hemax
    linarith only [h]
  have htotal : en = x+(∑ i : Fin 7,(u i+z i))+E := by
    have hh := unordered_cut m s (fun _ => 1) 1 1 hsym hmll hmrr hmc
    let w : Bool ⊕ Fin 7 → ℚ := Sum.elim (fun q => if q then 1 else 1) (fun _ => 1)
    change (∑ i,∑ q,m i q*w i*w q) = _ at hh
    have hw (i : Bool ⊕ Fin 7) : w i=1 := by cases i <;> simp [w]
    simp only [hw, mul_one, sum_add_distrib] at hh
    have hc' : (∑ i,∑ q,m i q) = 2*en := by
      dsimp only [m,en]
      rw [← mul_div_assoc]
      simp_rw [← Finset.sum_div, ← Nat.cast_sum]
      rw [hedges]
      push_cast
      ring
    rw [hc'] at hh
    simp only [x,u,z,E,sum_add_distrib]
    linarith only [hh]
  have capU (i : Fin 7) : u i+s i*(B+s (i+1)+s (i-1)) ≤ s i/2 := by
    have h : 2*((edges (.inl false) (.inr i) : ℚ)+(mass (.inr i) : ℚ)*
        ((mass (.inl true) : ℚ)+mass (.inr (i+1))+mass (.inr (i-1)))) ≤ N*mass (.inr i) := by
      dsimp [N]
      exact_mod_cast (hcapU i).le
    dsimp only [u,m,s,B]
    refine le_of_mul_le_mul_right ?_ hN2
    field_simp [hN.ne']
    nlinarith only [h]
  have capZ (i : Fin 7) : z i+s i*(A+s (i+1)+s (i-1)) ≤ s i/2 := by
    have h : 2*((edges (.inl true) (.inr i) : ℚ)+(mass (.inr i) : ℚ)*
        ((mass (.inl false) : ℚ)+mass (.inr (i+1))+mass (.inr (i-1)))) ≤ N*mass (.inr i) := by
      dsimp [N]
      exact_mod_cast (hcapZ i).le
    dsimp only [z,m,s,A]
    refine le_of_mul_le_mul_right ?_ hN2
    field_simp [hN.ne']
    nlinarith only [h]
  have cut (l r : ℚ) (f : Fin 7 → ℚ)
      (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
      (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
      (hfill' : H ≤ l*A+r*B+∑ i,s i*f i) :
      1/50 < x*l*r+∑ i : Fin 7,(u i*l*f i+z i*r*f i+s i*s (i+1)*f i*f (i+1)) := by
    let w : Bool ⊕ Fin 7 → ℚ := Sum.elim (fun q => if q then r else l) f
    have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := by
      rintro (q|i)
      · cases q <;> assumption
      · exact hf i
    have hwM : (↑(n/2) : ℚ) ≤ ∑ i,(mass i : ℚ)*w i := by
      apply (div_le_div_iff_of_pos_right hN).mp
      change H ≤ _
      rw [Fintype.sum_sum_type,Fintype.sum_bool]
      change H ≤ ((mass (.inl true) : ℚ)*r+(mass (.inl false) : ℚ)*l+∑ i,(mass (.inr i) : ℚ)*f i)/N
      convert hfill' using 1
      dsimp [A,B,s]
      rw [add_div,add_div,Finset.sum_div]
      simp_rw [div_mul_eq_mul_div]
      ring
    have h : (n : ℚ)^2 < 25*(∑ i,∑ q,(edges i q : ℚ)*w i*w q) :=
      lt_of_not_ge (fun he => hbad ⟨w,hw,hwM,he⟩)
    have hraw : (∑ i,∑ q,m i q*w i*w q) = (∑ i,∑ q,(edges i q : ℚ)*w i*w q)/N^2 := by
      simp_rw [m,div_mul_eq_mul_div,Finset.sum_div]
    have hcost := unordered_cut m s f l r hsym hmll hmrr hmc
    change (∑ i,∑ q,m i q*w i*w q) = _ at hcost
    rw [hraw] at hcost
    have hi : (1/25 : ℚ) < (∑ i,∑ q,(edges i q : ℚ)*w i*w q)/N^2 := by
      apply (lt_div_iff₀ hN2).2
      linarith only [h]
    rw [hcost] at hi
    dsimp only [x,u,z]
    linarith only [hi]
  exact normalized cert1 cert2 cert3 cert4 A B H x en s u z j hApos hab hb28 hHlo hHhi hS
    hspos hmt hshift (hm _ _) (fun _ => hm _ _) (fun _ => hm _ _) hen capU capZ cut
    hkmax hkA hkH hEn htotal
end

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
