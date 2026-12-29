import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Increase the required cut mass to its largest admissible value and replace
the root edge count by its lower bound. The two cases fix which mass bound
is active. The maximal triple gives a quadratic lower bound on cycle
edges. All seven triples remain in the scalar system.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

private lemma lower_mono (d D k c t : ℚ) (hd : 0 < d) (h : d ≤ D) (hk : 0 ≤ k)
    (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (if D ≤ k then t*k/D else max 0 (t-c*(D-k))) ≤
      (if d ≤ k then t*k/d else max 0 (t-c*(d-k))) := by
  split_ifs with hD hdK hdK
  · exact div_le_div_of_nonneg_left (mul_nonneg ht hk) hd h
  · exact (hdK (h.trans hD)).elim
  · refine max_le (div_nonneg (mul_nonneg ht hk) hd.le) ?_
    have htk : t ≤ t*k/d := (le_div_iff₀ hd).2 (mul_le_mul_of_nonneg_left hdK ht)
    exact (sub_le_self _ (mul_nonneg hc (sub_nonneg.mpr (le_of_not_ge hD)))).trans htk
  · exact max_le_max_left _ (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h k) hc) _)

private lemma fraction_mono (q Q X x p t : ℚ) (hq : 0 ≤ q) (hqQ : q ≤ Q)
    (hQ : Q ≤ 1) (hX : X ≤ x) :
    min (2*t+X-p) ((2*t+(1-Q)*(X-p))/(1+Q)) ≤
      (2*t+(1-q)*(x-p))/(1+q) := by
  have hqp : 0 < 1+q := by linarith
  have hQp : 0 < 1+Q := by linarith
  have hmono : (2*t+(1-q)*(X-p))/(1+q) ≤ (2*t+(1-q)*(x-p))/(1+q) := by
    apply (div_le_div_iff_of_pos_right hqp).2
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hX p) (sub_nonneg.mpr (hqQ.trans hQ)))
  refine le_trans (show _ ≤ (2*t+(1-q)*(X-p))/(1+q) from ?_) hmono
  by_cases hsign : 0 ≤ t+X-p
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ hQp hqp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hqQ) hsign]
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hqp]
    nlinarith only [mul_nonneg hq (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hsign)))]

private lemma sum_seven (f : Fin 7 → ℚ) :
    (∑ i,f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [show (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0)))))) by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl]
  rw [add_zero]

private lemma seven (s : Fin 7 → ℚ) (i : Fin 7) :
    (∑ r,s r) = s i+s (i+2)+s (i+4)+(s (i+1)+s (i+3)+s (i+5)+s (i+6)) := by
  have hi : ∀ r : Fin 7, r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by decide
  rcases hi i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [sum_seven, Fin.reduceAdd] <;> ring

private lemma opposite (s : Fin 7 → ℚ) (hs : ∀ i, 0 ≤ s i) (i : Fin 7) :
    s (i+5)*s (i+6) ≤ ∑ r : Fin 7,s r*s (r+1) := by
  simpa only [add_assoc, show (5:Fin 7)+1=6 by decide] using
    (Finset.single_le_sum (f := fun r : Fin 7 => s r*s (r+1))
      (fun r _ => mul_nonneg (hs r) (hs _)) (mem_univ (i+5)))


private lemma cycle_expand (s : Fin 7 → ℚ) (i : Fin 7) :
    (∑ r,s r*s (r+1)) = s i*s (i+1)+s (i+1)*s (i+2)+s (i+2)*s (i+3)+
      s (i+3)*s (i+4)+s (i+4)*s (i+5)+s (i+5)*s (i+6)+s (i+6)*s i := by
  have hi : ∀ r : Fin 7, r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by decide
  rcases hi i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [sum_seven, Fin.reduceAdd] <;> ring

private lemma max_geometry (s : Fin 7 → ℚ) (j : Fin 7) (hs : ∀ i, 0 < s i)
    (hm : ∀ i, s i+s (i+2)+s (i+4) ≤ s j+s (j+2)+s (j+4)) :
    s (j+1)^2+s (j+3)^2+s (j+5)^2+s (j+6)^2+
      s (j+1)*s (j+6)+s (j+3)*s (j+5)+s (j+5)*s (j+6) ≤
      ∑ r,s r*s (r+1) := by
  have h2 := hm (j+2)
  have h3 := hm (j+3)
  have h4 := hm (j+4)
  have h5 := hm (j+5)
  simp only [add_assoc, Fin.reduceAdd, add_zero] at h2 h3 h4 h5
  rw [cycle_expand s j]
  nlinarith only [
    mul_nonneg (hs (j+1)).le
      (show 0 ≤ s j+s (j+2)-s (j+6)-s (j+1) by linarith only [h4]),
    mul_nonneg (hs (j+3)).le
      (show 0 ≤ s (j+2)+s (j+4)-s (j+5)-s (j+3) by linarith only [h3]),
    mul_nonneg (hs (j+5)).le
      (show 0 ≤ s (j+4)-s (j+5) by linarith only [h5]),
    mul_nonneg (hs (j+6)).le
      (show 0 ≤ s j-s (j+6) by linarith only [h2])]


def H1 : Prop :=
  ∀ (A B : ℚ) (s : Fin 7 → ℚ) (j : Fin 7),
  let K (i : Fin 7) := s i+s (i+2)+s (i+4)
  let E := ∑ i : Fin 7,s i*s (i+1)
  let t : ℚ := 1/50
  let h : ℚ := A+K j
  let X := t*A/(h-B)
  0 < A → A ≤ B → B ≤ 7/25 → A ≤ 13/50 → 1/2 ≤ A+B →
  (∀ i,0 < s i) → A+B+(∑ i,s i)=1 →
  (∀ i,K i ≤ K j) → K j ≤ A → A+K j ≤ 1/2 → 6/13 ≤ h →
  (3/500 < E ∧ E < 11/250) →
  s (j+1)^2+s (j+3)^2+s (j+5)^2+s (j+6)^2+
    s (j+1)*s (j+6)+s (j+3)*s (j+5)+s (j+5)*s (j+6) ≤ E →
  2*(A+B)*t-(2*(A+B)-1)*(1/9-X) < E →
  (∀ i,
    let k := K i
    let w := 1-A-B-k
    let p := s (i+5)*s (i+6)
    let o := E-p
    let lo (D M : ℚ) := if h-D ≤ k then t*k/(h-D) else max 0 (t-(1/2-M)*(h-D-k))
    let a := max 0 ((h-A-w)/k)
    let b := max 0 ((h-B-w)/k)
    let q := max 0 ((h-A-w)/B)
    o+lo A B ≤ (1/2-B)*k ∧
    2*t+X+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
    o+lo A B+lo B A+min (2*t+X-p) ((2*t+(1-q)*(X-p))/(1+q)) < 1/9 ∧
    (h-A ≤ k → 4*t+X+min 1 (w/k)*o-p < 1/9)) →
  False


def H2 : Prop :=
  ∀ (A B : ℚ) (s : Fin 7 → ℚ) (j : Fin 7),
  let K (i : Fin 7) := s i+s (i+2)+s (i+4)
  let E := ∑ i : Fin 7,s i*s (i+1)
  let t : ℚ := 1/50
  let h : ℚ := 1/2
  let X := t*A/(h-B)
  0 < A → A ≤ B → B ≤ 7/25 → A ≤ 13/50 → 1/2 ≤ A+B →
  (∀ i,0 < s i) → A+B+(∑ i,s i)=1 →
  (∀ i,K i ≤ K j) → K j ≤ A → 1/2 ≤ A+K j → 6/13 ≤ h →
  (3/500 < E ∧ E < 11/250) →
  s (j+1)^2+s (j+3)^2+s (j+5)^2+s (j+6)^2+
    s (j+1)*s (j+6)+s (j+3)*s (j+5)+s (j+5)*s (j+6) ≤ E →
  2*(A+B)*t-(2*(A+B)-1)*(1/9-X) < E →
  (∀ i,
    let k := K i
    let w := 1-A-B-k
    let p := s (i+5)*s (i+6)
    let o := E-p
    let lo (D M : ℚ) := if h-D ≤ k then t*k/(h-D) else max 0 (t-(1/2-M)*(h-D-k))
    let a := max 0 ((h-A-w)/k)
    let b := max 0 ((h-B-w)/k)
    let q := max 0 ((h-A-w)/B)
    o+lo A B ≤ (1/2-B)*k ∧
    2*t+X+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
    o+lo A B+lo B A+min (2*t+X-p) ((2*t+(1-q)*(X-p))/(1+q)) < 1/9 ∧
    (h-A ≤ k → 4*t+X+min 1 (w/k)*o-p < 1/9)) →
  False


theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro cert1 cert2 A B H x s j K E t hA hAB hB hHlo hHhi hS hs hm hj hk hh hE hx he rows hAhi
  have hHP : 0 < H-B := by linarith only [hHlo,hB]
  have hHA : 0 < H-A := by linarith only [hHP,hAB]
  have hBpos : 0 < B := hA.trans_le hAB
  have transfer (h : ℚ) (hH : H ≤ h) (hhU : h ≤ 1/2) :
      let X := t*A/(h-B)
      2*(A+B)*t-(2*(A+B)-1)*(1/9-X) < E ∧
      (∀ i,
        let k := K i
        let w := 1-A-B-k
        let p := s (i+5)*s (i+6)
        let o := E-p
        let lo (D M : ℚ) := if h-D ≤ k then t*k/(h-D) else max 0 (t-(1/2-M)*(h-D-k))
        let a := max 0 ((h-A-w)/k)
        let b := max 0 ((h-B-w)/k)
        let q := max 0 ((h-A-w)/B)
        o+lo A B ≤ (1/2-B)*k ∧
        2*t+X+(1-a-b)*o-p+(1-a)*lo A B+(1-b)*lo B A < 1/9 ∧
        o+lo A B+lo B A+min (2*t+X-p) ((2*t+(1-q)*(X-p))/(1+q)) < 1/9 ∧
        (h-A ≤ k → 4*t+X+min 1 (w/k)*o-p < 1/9)) := by
    dsimp only
    have hX : t*A/(h-B) ≤ x :=
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num [t]) hA.le) hHP
        (sub_le_sub_right hH B)).trans hx.le
    have he' : 2*(A+B)*t-(2*(A+B)-1)*(1/9-t*A/(h-B)) < E :=
      lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_left hX _) (by linarith only [hS])) _) he
    refine ⟨he', ?_⟩
    intro i
    let k := K i
    let w := 1-A-B-k
    let p := s (i+5)*s (i+6)
    let o := E-p
    let lo (h D M : ℚ) := if h-D ≤ k then t*k/(h-D) else max 0 (t-(1/2-M)*(h-D-k))
    let a (h : ℚ) := max 0 ((h-A-w)/k)
    let b (h : ℚ) := max 0 ((h-B-w)/k)
    let q (h : ℚ) := max 0 ((h-A-w)/B)
    have kw : (∑ r,s r) = k+(s (i+1)+s (i+3)+s (i+5)+s (i+6)) := seven s i
    have hw : s (i+1)+s (i+3)+s (i+5)+s (i+6) = w := by
      dsimp only [w]
      linarith only [kw,hm]
    have hw0 : 0 ≤ w := by rw [← hw]; exact add_nonneg (add_nonneg (add_nonneg (hs _).le (hs _).le) (hs _).le) (hs _).le
    have hk0 : 0 < k := by dsimp only [k,K]; exact add_pos (add_pos (hs _ ) (hs _)) (hs _)
    have ho : 0 ≤ o := sub_nonneg.mpr (opposite s (fun r => (hs r).le) i)
    have hrow := rows i
    dsimp only at hrow
    rw [hw] at hrow
    change o+lo H A B ≤ (1/2-B)*k ∧
      2*t+x+(1-a H-b H)*o-p+(1-a H)*lo H A B+(1-b H)*lo H B A < 1/9 ∧
      o+lo H A B+lo H B A+(2*t+(1-q H)*(x-p))/(1+q H) < 1/9 ∧
      (H-A ≤ k → 4*t+x+min 1 (w/k)*o-p < 1/9) at hrow
    have hla : lo h A B ≤ lo H A B :=
      lower_mono _ _ _ _ _ hHA (sub_le_sub_right hH _) hk0.le (by linarith only [hB]) (by norm_num [t])
    have hlb : lo h B A ≤ lo H B A :=
      lower_mono _ _ _ _ _ hHP (sub_le_sub_right hH _) hk0.le (by linarith only [hAB,hB]) (by norm_num [t])
    have lo0 (l M : ℚ) (hd : 0 < h-l) : 0 ≤ lo h l M := by
      dsimp only [lo]
      split_ifs
      · exact div_nonneg (mul_nonneg (by norm_num [t]) hk0.le) hd.le
      · exact le_max_left _ _
    have aa : a H ≤ a h := max_le_max_left _ (div_le_div_of_nonneg_right
      (sub_le_sub_right (sub_le_sub_right hH A) w) hk0.le)
    have bb : b H ≤ b h := max_le_max_left _ (div_le_div_of_nonneg_right
      (sub_le_sub_right (sub_le_sub_right hH B) w) hk0.le)
    have qq : q H ≤ q h := max_le_max_left _ (div_le_div_of_nonneg_right
      (sub_le_sub_right (sub_le_sub_right hH A) w) hBpos.le)
    have aa1 : a h ≤ 1 := max_le (by norm_num) ((div_le_iff₀ hk0).2 (by
      dsimp only [w]
      linarith only [hhU,hB]))
    have bb1 : b h ≤ 1 := max_le (by norm_num) ((div_le_iff₀ hk0).2 (by
      dsimp only [w]
      linarith only [hhU,hAB,hB]))
    have qq1 : q h ≤ 1 := max_le (by norm_num) ((div_le_iff₀ hBpos).2 (by
      linarith only [hhU,hS,hw0]))
    have hoa : (1-a h-b h)*o ≤ (1-a H-b H)*o :=
      mul_le_mul_of_nonneg_right (by linarith only [aa,bb]) ho
    have hua : (1-a h)*lo h A B ≤ (1-a H)*lo H A B :=
      mul_le_mul (by linarith only [aa]) hla
        (lo0 A B (lt_of_lt_of_le hHA (sub_le_sub_right hH A))) (by linarith only [aa,aa1])
    have hub : (1-b h)*lo h B A ≤ (1-b H)*lo H B A :=
      mul_le_mul (by linarith only [bb]) hlb
        (lo0 B A (lt_of_lt_of_le hHP (sub_le_sub_right hH B))) (by linarith only [bb,bb1])
    have hfrac := fraction_mono (q H) (q h) (t*A/(h-B)) x p t
      (le_max_left _ _) qq qq1 hX
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [hrow.1,hla]
    · linarith only [hrow.2.1,hX,hoa,hua,hub]
    · linarith only [hrow.2.2.1,hla,hlb,hfrac]
    · intro hk'
      have hr := hrow.2.2.2 (le_trans (sub_le_sub_right hH A) hk')
      linarith only [hr,hX]
  have hg := max_geometry s j hs hj
  by_cases hcase : A+K j ≤ 1/2
  · have ht := transfer (A+K j) hh hcase
    exact cert1 A B s j hA hAB hB hAhi hS hs hm hj hk hcase (hHlo.trans hh) hE hg ht.1 ht.2
  · have ht := transfer (1/2) hHhi le_rfl
    exact cert2 A B s j hA hAB hB hAhi hS hs hm hj hk (le_of_not_ge hcase) (hHlo.trans hHhi) hE hg ht.1 ht.2


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
