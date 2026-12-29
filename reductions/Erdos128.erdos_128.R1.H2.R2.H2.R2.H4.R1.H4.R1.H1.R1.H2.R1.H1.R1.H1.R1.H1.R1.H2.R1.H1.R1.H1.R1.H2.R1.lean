import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Normalize the nine class sizes and edge counts by the graph size.
The first hypothesis supplies a balanced split of the seven cycle classes.
The second hypothesis rules out the scalar cut inequalities in six bands.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

set_option maxHeartbeats 1000000 in
private lemma massCuts (l r z : ℚ) (s L R v : Fin 7 → ℚ)
  (hS : (∑ i,s i)=1-l-r) (hsp : ∀ i, 0<s i)
  (hv : ∀ i,0 ≤ v i ∧ v i ≤ s i)
  (hvm : (∑ i,v i)=(1-l-r)/2) (hl : 0<l) (hlr : l≤r)
  (hr : r < min (1/2) (2*l)) (hrhi : r≤69/200)
  (bad : ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
        (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → (∀ i,0 ≤ w i ∧ w i ≤ 1) →
        min (1/2) (2*l) ≤ l*u+r*v+∑ i,s i*w i →
        (1/50 : ℚ) < z*u*v + (∑ i,L i*w i)*u + (∑ i,R i*w i)*v +
          (∑ i,s i*s (i+1)*w i*w (i+1)))  : let S := 1-l-r
  let h := min (1/2) (2*l)
  let p := (h-l)/S
  let q := (h-r)/S
  let E := ∑ i,s i*s (i+1)
  let W := ∑ i,(v i*v (i+1) + (s i-v i)*(s (i+1)-v (i+1)))
  let X := ∑ i,L i
  let Y := ∑ i,R i
  (1/50 : ℚ) < ((h-r)/l)*z ∧
  (1/50 : ℚ) < q*Y+2*q^2*W ∧
  (1/50 : ℚ) < p*X+max 0 (2*p-1)*E+2*(min p (1-p))^2*W ∧
  (S≤h → (1/50 : ℚ) < E+((h-S)/l)*X) ∧
  (h≤S → (1/50 : ℚ) < E) := by
  dsimp only
  let S : ℚ := 1-l-r
  let h : ℚ := min (1/2) (2*l)
  let p : ℚ := (h-l)/S
  let q : ℚ := (h-r)/S
  let E : ℚ := ∑ i,s i*s (i+1)
  let W : ℚ := ∑ i,(v i*v (i+1) + (s i-v i)*(s (i+1)-v (i+1)))
  let X : ℚ := ∑ i,L i
  let Y : ℚ := ∑ i,R i
  change (1/50 : ℚ) < ((h-r)/l)*z ∧
      (1/50 : ℚ) < q*Y+2*q^2*W ∧
      (1/50 : ℚ) < p*X+max 0 (2*p-1)*E+2*(min p (1-p))^2*W ∧
      (S≤h → (1/50 : ℚ) < E+((h-S)/l)*X) ∧ (h≤S → (1/50 : ℚ) < E)
  have hs : 0<S := by dsimp [S]; linarith only [hlr,hrhi]
  have hh : h≤1/2 := min_le_left _ _
  have hR : r<h := hr
  have hp : 0≤p := div_nonneg (by linarith only [hlr,hR]) hs.le
  have hP : p≤1 := (div_le_iff₀ hs).mpr (by dsimp [S]; linarith only [hh,hrhi])
  have hq : 0≤q := div_nonneg (sub_pos.mpr hR).le hs.le
  have hQ : q≤1/2 := (div_le_iff₀ hs).mpr (by dsimp [S]; linarith only [hh,hlr])
  have hQB : q*S=h-r := div_mul_cancel₀ _ hs.ne'
  have hPB : p*S=h-l := div_mul_cancel₀ _ hs.ne'
  have no (u v : ℚ) (a : Fin 7 → ℚ)
      (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (ha : ∀ i,0≤a i ∧ a i ≤ s i)
      (hm : h ≤ l*u+r*v+∑ i,a i) :
      (1/50 : ℚ) < z*u*v + (∑ i,(L i/s i)*a i)*u + (∑ i,(R i/s i)*a i)*v +
        ∑ i,a i*a (i+1) := by
    let w (i : Fin 7) := a i/s i
    have hw (i : Fin 7) : 0≤w i ∧ w i≤1 :=
      ⟨div_nonneg (ha i).1 (hsp i).le,(div_le_one (hsp i)).mpr (ha i).2⟩
    have H (i : Fin 7) : s i*w i=a i := by
      dsimp [w]
      field_simp [ne_of_gt (hsp i)]
    have H' (i : Fin 7) : s i*s (i+1)*w i*w (i+1)=a i*a (i+1) := by
      calc
        _ = (s i*w i)*(s (i+1)*w (i+1)) := by ring
        _ = _ := by rw [H,H]
    have hm' : h≤l*u+r*v+∑ i,s i*w i := by simpa only [H] using hm
    simpa only [H',div_mul_eq_mul_div,mul_div_assoc,w] using bad u v w hu hv hw hm'
  let vb (j : Fin 7) := s j-v j
  have vbm : ∑ i,vb i = S/2 := by
    simp only [vb,sum_sub_distrib,hS,hvm]; dsimp [S]; ring 
  have hvb (j : Fin 7) : 0≤vb j ∧ vb j ≤ s j :=
    ⟨sub_nonneg.mpr (hv j).2,sub_le_self _ (hv j).1⟩
  have aux (a : Fin 7 → ℚ) (hA : ∀ i,0≤a i ∧ a i ≤ s i)
      (aM : (∑ i,a i)=S/2) (t : ℚ) (hT : 0≤t ∧ t≤1) :
      (∀ i,0≤t*a i ∧ t*a i ≤ s i) ∧ (∑ i,t*a i)=t*(S/2) := by
    refine ⟨fun i => ⟨mul_nonneg hT.1 (hA i).1,?_⟩,?_⟩
    · exact (mul_le_of_le_one_left (hA i).1 hT.2).trans (hA i).2
    · rw [←mul_sum,aM]
  have aux' (a b : Fin 7 → ℚ) (hA : ∀ i,0≤a i) (hB : ∀ i,0≤b i)
      (hav : ∀ i,a i+b i=s i) (am : (∑ i,a i)=S/2) (bm : (∑ i,b i)=S/2)
      (t : ℚ) (hT : 0≤t ∧ t≤1) :
      (∀ i,0≤a i+t*b i ∧ a i+t*b i ≤ s i) ∧ (∑ i,(a i+t*b i))=(1+t)*(S/2) := by
    refine ⟨fun i => ⟨add_nonneg (hA i) (mul_nonneg hT.1 (hB i)),?_⟩,?_⟩
    · rw [← hav i]
      exact add_le_add_right (mul_le_of_le_one_left (hB i) hT.2) _
    · rw [sum_add_distrib,←mul_sum,am,bm]
      ring
  have z0 : (0:ℚ)≤0 ∧ (0:ℚ)≤1 := by norm_num
  have z1 : (0:ℚ)≤1 ∧ (1:ℚ)≤1 := by norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ha : 0 ≤ (h-r)/l ∧ (h-r)/l ≤ 1 := ⟨div_nonneg (sub_pos.mpr hR).le hl.le,
      (div_le_one hl).mpr (by have hhl : h≤2*l := min_le_right _ _; linarith only [hhl,hlr])⟩
    have m := no ((h-r)/l) 1 (fun _ => 0) ha z1 (fun i => ⟨le_rfl,(hsp i).le⟩)
    simp only [mul_one,mul_zero,sum_const_zero,add_zero] at m
    have hc : h ≤ l*((h-r)/l)+r := le_of_eq (by field_simp; ring)
    simpa only [mul_comm z,sum_const_zero,add_zero,zero_mul] using m (by simpa only [sum_const_zero,add_zero] using hc)
  · obtain ⟨ha,hm⟩ := aux v hv hvm (2*q) ⟨by positivity,by linarith only [hQ]⟩
    obtain ⟨ha',hm'⟩ := aux vb hvb vbm (2*q) ⟨by positivity,by linarith only [hQ]⟩
    have H : h ≤ l*0+r*1+2*q*(S/2) := by linarith only [hQB]
    have c := no 0 1 _ z0 z1 ha (by simpa only [hm] using H)
    have c' := no 0 1 _ z0 z1 ha' (by simpa only [hm'] using H)
    simp only [mul_zero,mul_one,zero_add] at c c'
    have hform (j : Fin 7) :
        (R j/s j)*(2*q*v j)+(2*q*v j)*(2*q*v (j+1))+
        ((R j/s j)*(2*q*vb j)+(2*q*vb j)*(2*q*vb (j+1))) =
        2*(q*R j+2*q^2*(v j*v (j+1)+vb j*vb (j+1))) := by
      dsimp [vb]; field_simp [ne_of_gt (hsp j)]; ring
    have HH := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin 7))) => hform j
    simp only [sum_add_distrib,←mul_sum] at HH
    change (1/50 : ℚ) < q*Y+2*q^2*W
    have HW : W = (∑ j, v j*v (j+1)) + ∑ j,vb j*vb (j+1) := sum_add_distrib
    rw [HW]
    dsimp only [Y]
    linarith only [c,c',HH]
  · by_cases hp' : p ≤ 1/2
    · rw [max_eq_left (by linarith only [hp'] : 2*p-1 ≤ 0),
        min_eq_left (by linarith only [hp'] : p ≤ 1-p),zero_mul,add_zero]
      obtain ⟨ha,hm⟩ := aux v hv hvm (2*p) ⟨by positivity,by linarith only [hp']⟩
      obtain ⟨ha',hm'⟩ := aux vb hvb vbm (2*p) ⟨by positivity,by linarith only [hp']⟩
      have H : h ≤ l*1+r*0+2*p*(S/2) := by linarith only [hPB]
      have c := no 1 0 _ z1 z0 ha (by simpa only [hm] using H)
      have c' := no 1 0 _ z1 z0 ha' (by simpa only [hm'] using H)
      simp only [mul_zero,mul_one,zero_add,add_zero] at c c'
      have hform (j : Fin 7) :
          (L j/s j)*(2*p*v j)+(2*p*v j)*(2*p*v (j+1))+
          ((L j/s j)*(2*p*vb j)+(2*p*vb j)*(2*p*vb (j+1))) =
          2*(p*L j+2*p^2*(v j*v (j+1)+vb j*vb (j+1))) := by
        dsimp [vb]; field_simp [ne_of_gt (hsp j)]; ring
      have HH := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin 7))) => hform j
      simp only [sum_add_distrib,←mul_sum] at HH
      have HW : W = (∑ j, v j*v (j+1)) + ∑ j,vb j*vb (j+1) := sum_add_distrib
      rw [HW]
      dsimp only [X]
      linarith only [c,c',HH]
    · have hq' : (1/2 : ℚ)≤p := le_of_not_ge hp'
      rw [max_eq_right (by linarith only [hq'] : 0 ≤ 2*p-1),
        min_eq_right (by linarith only [hq'] : 1-p ≤ p)]
      let t := 2*p-1
      have ht : 0≤t ∧ t≤1 := ⟨by dsimp [t]; linarith only [hq'],by dsimp [t]; linarith only [hP]⟩
      obtain ⟨ha,hm⟩ := aux' v vb (fun i => (hv i).1) (fun i => (hvb i).1)
        (fun i => by dsimp [vb]; ring) hvm vbm t ht
      obtain ⟨ha',hm'⟩ := aux' vb v (fun i => (hvb i).1) (fun i => (hv i).1)
        (fun i => by dsimp [vb]; ring) vbm hvm t ht
      have H : h≤l*1+r*0+(1+t)*(S/2) := by dsimp [t]; linarith only [hPB]
      have c := no 1 0 _ z1 z0 ha (by simpa only [hm] using H)
      have c' := no 1 0 _ z1 z0 ha' (by simpa only [hm'] using H)
      simp only [mul_zero,mul_one,zero_add,add_zero] at c c'
      have hform (j : Fin 7) :
          (L j/s j)*(v j+t*vb j)+(v j+t*vb j)*(v (j+1)+t*vb (j+1))+
          ((L j/s j)*(vb j+t*v j)+(vb j+t*v j)*(vb (j+1)+t*v (j+1))) =
          2*(p*L j+t*(s j*s (j+1))+2*(1-p)^2*(v j*v (j+1)+vb j*vb (j+1))) := by
        dsimp [vb,t]; field_simp [ne_of_gt (hsp j)]; ring
      have HH := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin 7))) => hform j
      simp only [sum_add_distrib,←mul_sum] at HH
      have HW : W = (∑ j, v j*v (j+1)) + ∑ j,vb j*vb (j+1) := sum_add_distrib
      rw [HW]
      dsimp only [X,E,t] at HH ⊢
      linarith only [c,c',HH]
  · intro Slo
    have hl' : 0 ≤ (h-S)/l ∧ (h-S)/l ≤ 1 := ⟨div_nonneg (sub_nonneg.mpr Slo) hl.le,
      (div_le_one hl).mpr (by dsimp [S]; linarith only [hrhi,hh])⟩
    have hm : h ≤ l*((h-S)/l)+r*0+∑ i,s i := by
      rw [hS]
      change h ≤ l*((h-S)/l)+r*0+S
      field_simp [hl.ne']
      ring_nf <;> exact le_rfl
    have c := no _ 0 s hl' z0 (fun j => ⟨(hsp j).le,le_rfl⟩) hm
    simp only [mul_zero,zero_add,add_zero,div_mul_cancel₀ _ (hsp _).ne'] at c
    linarith only [c]
  · intro Slo
    have hm : h ≤ l*0+r*0+∑ i,s i := by simpa only [mul_zero,add_zero,zero_add,hS] using Slo
    simpa only [mul_zero,zero_add,add_zero] using no 0 0 s z0 z0 (fun j => ⟨(hsp j).le,le_rfl⟩) hm

set_option maxHeartbeats 1000000 in
private lemma padScalar
  (l r h E W X Y Z : ℚ)
  (hr : (7/25 : ℚ) ≤ r) (hls : 0 < l) (hlr : l ≤ r)
  (ht : h = min (1/2) (2*l)) (hh : r < h)
  (hS : 0 < 1-l-r) (hE : 0 ≤ E) (hX : 0 ≤ X)
  (htotal : E + X + Y + Z ≤ 1/9)
  (hcross : (1/50 : ℚ) < ((h-r)/l)*Z)
  (hright : (1/50 : ℚ) < ((h-r)/(1-l-r))*Y + 2*((h-r)/(1-l-r))^2*W)
  (hleft : (1/50 : ℚ) <
      ((h-l)/(1-l-r))*X + max 0 (2*((h-l)/(1-l-r))-1)*E
      + 2*(min ((h-l)/(1-l-r)) (1-(h-l)/(1-l-r)))^2*W)
  (hfill : 1-l-r ≤ h → (1/50 : ℚ) < E + ((h-(1-l-r))/l)*X)
  (hres : h ≤ 1-l-r → (1/50 : ℚ) < E)  : let p := (h-l)/(1-l-r)
  let q := (h-r)/(1-l-r)
  let g := (h-(1-l-r))/l
  let z := (1/50 : ℚ)*l/(h-r)
  (h ≤ 1-l-r ∧ W ≤ (29/100 : ℚ)*E → False) ∧
  (1-l-r ≤ h → ∀ (b p₀ q₀ g₀ z₀ : ℚ),
      0 ≤ b → b ≤ 1/2 → W ≤ b*E → p ≤ p₀ → q ≤ q₀ → g ≤ g₀ → z₀ ≤ z →
      (1/50 : ℚ)/p₀ + (1/50 : ℚ)/q₀ + z₀
          + (1-(2-4*b+(2*b-1)/p₀+2*b*p₀)-2*b*q₀)*E < 1/9 ∧
      (1/50 : ℚ)-g₀*(1/9-z₀-(1/50 : ℚ)/q₀) < (1-g₀*(1-2*b*q₀))*E) := by
  dsimp only
  let S : ℚ := 1-l-r
  let p : ℚ := (h-l)/S
  let q : ℚ := (h-r)/S
  let g : ℚ := (h-S)/l
  let z : ℚ := (1/50)*l/(h-r)
  change (h ≤ S ∧ W ≤ (29/100 : ℚ)*E → False) ∧
    (S ≤ h → ∀ (b p₀ q₀ g₀ z₀ : ℚ), 0 ≤ b → b ≤ 1/2 → W ≤ b*E →
      p ≤ p₀ → q ≤ q₀ → g ≤ g₀ → z₀ ≤ z → _)
  have hS' : 0 < S := hS
  have hq : 0 < q := div_pos (sub_pos.mpr hh) hS
  have hp : 0 < p := div_pos (sub_pos.mpr (hlr.trans_lt hh)) hS
  have hht : h ≤ 1/2 := ht ▸ min_le_left _ _
  have hhh : h ≤ 2*l := ht ▸ min_le_right _ _
  have hZ : z < Z := by
    apply (div_lt_iff₀ (sub_pos.mpr hh)).2
    have hc : 0 < (h-r)/l := div_pos (sub_pos.mpr hh) hls
    have heq : ((h-r)/l)*Z*l = Z*(h-r) := by field_simp
    rw [← heq]
    exact mul_lt_mul_of_pos_right hcross hls
  have hright' (b : ℚ) (hb : 0 ≤ b) (hw : W ≤ b*E) (q₀ : ℚ) (hq₀ : q ≤ q₀) :
      (1/50 : ℚ)/q₀ - 2*b*q₀*E < Y := by
    have hq₀p := hq.trans_le hq₀
    have hr' := (div_lt_iff₀ hq).2 (show (1/50 : ℚ) < (Y+2*q*W)*q from by
      change (1/50 : ℚ) < q*Y+2*q^2*W at hright
      nlinarith only [hright])
    have A := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1/50 by norm_num) hq hq₀
    have B := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*q by positivity)
    have D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq₀
      (show 0 ≤ 2*b by positivity)) hE
    nlinarith only [A,B,D,hr']
  constructor
  · rintro ⟨hs,hw⟩
    have hlo : l ≤ (1/4 : ℚ) := by
      by_contra! hll
      have h' : h = 1/2 := by rw [ht,min_eq_left]; linarith only [hll]
      rw [h'] at hs
      dsimp [S] at hs
      linarith only [hs, hll, hr]
    have hh' : h = 2*l := by rw [ht,min_eq_right]; linarith only [hlo]
    have hh48 : h ≤ (12/25 : ℚ) := by dsimp [S] at hs; linarith only [hh', hs, hr]
    have ep : p ≤ 1/2 := by
      apply (div_le_iff₀ hS).mpr
      dsimp only [S] at hs ⊢
      linarith only [hh',hs]
    have eq : q ≤ 5/12 := by
      apply (div_le_iff₀ hS).mpr
      linarith only [hs,hr,hh48]
    have zpos : (1/50 : ℚ) ≤ z := by
      apply (le_div_iff₀ (sub_pos.mpr hh)).2
      linarith only [hh', hlr]
    have hlc : (1/50 : ℚ) < (X+2*p*W)*p := by
      change (1/50 : ℚ) < p*X + max 0 (2*p-1)*E + 2*(min p (1-p))^2*W at hleft
      rw [max_eq_left (by linarith only [ep] : 2*p-1 ≤ 0),
        min_eq_left (by linarith only [ep] : p ≤ 1-p)] at hleft
      nlinarith only [hleft]
    have hlc' := (div_lt_iff₀ hp).2 hlc
    have A := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1/50 by norm_num) hp ep
    have B := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*p by positivity)
    have D := mul_le_mul_of_nonneg_right ep (show 0 ≤ (29/50 : ℚ)*E by positivity)
    have Ry := hright' (29/100) (by norm_num) hw (5/12) eq
    have Ee := hres hs
    norm_num at A D Ry
    nlinarith only [A,B,D,hlc',Ry,Ee,hZ,zpos,htotal]
  · intro hs b P Q G Z₀ hb hb' hw HP HQ HG HZ
    have HPp := hp.trans_le HP
    have hhf : (1/2 : ℚ) ≤ p := by
      apply (le_div_iff₀ hS).mpr
      by_cases H : (1/2 : ℚ) ≤ 2*l
      · have ee : h = 1/2 := ht.trans (min_eq_left H)
        change (1/2 : ℚ) * (1-l-r) ≤ h-l
        linarith only [ee,hlr]
      · have ee : h = 2*l := ht.trans (min_eq_right (le_of_not_ge H))
        linarith only [ee,hs]
    have hf : p ≤ 1 := by
      apply (div_le_iff₀ hS).mpr
      change h-l ≤ 1 * (1-l-r)
      linarith only [hht,hlr,hls,show r < (1/2:ℚ) from hh.trans_le hht]
    let B : ℚ → ℚ := fun y => 2-4*b+(2*b-1)/y+2*b*y
    have hcc : (1/50 : ℚ) < p*X + (2*p-1)*E + 2*(1-p)^2*W := by
      change (1/50 : ℚ) < p*X + max 0 (2*p-1)*E + 2*(min p (1-p))^2*W at hleft
      rwa [max_eq_right (by linarith only [hhf] : 0 ≤ 2*p-1),
        min_eq_right (by linarith only [hhf] : 1-p ≤ p)] at hleft
    have hcW := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*(1-p)^2 by positivity)
    have hBb : p*B p = 2*p-1+2*(1-p)^2*b := by
      dsimp [B]
      field_simp
      ring
    have hxp : (1/50 : ℚ)/p < X+B p*E := by
      apply (div_lt_iff₀ hp).2
      calc
        (1/50 : ℚ) < p*X + (2*p-1)*E + 2*(1-p)^2*W := hcc
        _ ≤ p*X + (2*p-1)*E + 2*(1-p)^2*(b*E) := by linarith only [hcW]
        _ = (X + B p*E)*p := by linear_combination -E * hBb
    have hB : B p ≤ B P := by
      have a := one_div_le_one_div_of_le hp HP
      have b₁ := mul_le_mul_of_nonpos_left a (show 2*b-1 ≤ 0 by linarith only [hb'])
      have b₂ := mul_le_mul_of_nonneg_left HP (show 0 ≤ 2*b by positivity)
      rw [mul_one_div, mul_one_div] at b₁
      dsimp [B]
      linarith only [b₁,b₂]
    have hhX : (1/50 : ℚ)/P - B P*E < X := by
      have h1 := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1/50 by norm_num) hp HP
      have h2 := mul_le_mul_of_nonneg_right hB hE
      linarith only [hxp,h1,h2]
    have hhY := hright' b hb hw Q HQ
    have zlt := HZ.trans_lt hZ
    have Gp : 0 ≤ G := (div_nonneg (sub_nonneg.mpr hs) hls.le).trans HG
    have hG := mul_le_mul_of_nonneg_right HG hX
    have hXbd : X < 1/9-Z₀-(1/50 : ℚ)/Q - (1-2*b*Q)*E := by linarith only [htotal,hhY,zlt]
    have hGbd := mul_le_mul_of_nonneg_left hXbd.le Gp
    have hc := hfill hs
    change (1/50 : ℚ) < E + g*X at hc
    constructor
    · change (1/50 : ℚ)/P+(1/50 : ℚ)/Q+Z₀+(1-B P-2*b*Q)*E < 1/9
      linarith only [htotal,hhY,hhX,zlt]
    · nlinarith only [hG,hGbd,hc]

def H1 : Prop :=
  ∀ (x : Fin 7 → ℚ) (band : Fin 4),
    let S := ∑ i, x i
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    let α := ![29/100, 1/5, 6/25, 11/40] band
    let β := ![21/25, 13/20, 13/20, 21/25] band
    let l := ![0, 11/200, 17/200, 11/200] band
    let u := ![1/3, 17/200, 1/10, 13/200] band
    (∀ i, 0 < x i) → 0 < S → 0 < E → l * S^2 ≤ E → E ≤ u * S^2 →
    (∀ i, x i + x (i+2) ≤ S/2) → (∀ i,K i ≤ K 0) → K 0 ≤ β*S →
    ∃ v : Fin 7 → ℚ, (∀ i, 0 ≤ v i ∧ v i ≤ x i) ∧ (∑ i,v i)=S/2 ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤ α*E

def H2 : Prop :=
  ∀ (l r h E : ℚ) (j : Fin 6),
    let S := 1-l-r
    let e₀ := ![0,1/10,11/200,17/200,11/200,13/200] j
    let e₁ := ![11/200,8/25,17/200,1/10,13/200,1/10] j
    let α := ![29/100,29/100,1/5,6/25,11/40,29/100] j
    let k := ![0,0,0,0,13/20,13/20] j
    (3/13 : ℚ) ≤ l → l ≤ r → (7/25 : ℚ) ≤ r → r ≤ 69/200 →
    (1/2 : ℚ) ≤ l+r → l+r ≤ 5/8 → h = min (1/2) (2*l) → r < h → S < h →
    (∀ (P Q G z : ℚ),
      (h-l)/S ≤ P → (h-r)/S ≤ Q → (h-S)/l ≤ G → z ≤ (1/50 : ℚ)*l/(h-r) →
      (1/50 : ℚ)/P + (1/50 : ℚ)/Q + z
        + (1-(2-4*α+(2*α-1)/P+2*α*P)-2*α*Q)*E < 1/9 ∧
      (1/50 : ℚ)-G*(1/9-z-(1/50 : ℚ)/Q) < (1-G*(1-2*α*Q))*E) →
    e₀*S^2 ≤ E → E ≤ e₁*S^2 → k*S ≤ l → False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro cycleSplit rootBound
  have certificate : ∀ (l r z : ℚ) (s L R : Fin 7 → ℚ),
        let S := ∑ i,s i
        let E := ∑ i,s i*s (i+1)
        let K (i : Fin 7) := s i+s (i+2)+s (i+4)
        let h := min (1/2) (2*l)
        (3/13 : ℚ) ≤ l → l ≤ r → (7/25 : ℚ) ≤ r → r ≤ 69/200 →
        (1/2 : ℚ) < l+r → l+r ≤ 5/8 → S=1-l-r →
        (∀ i,0<s i) → (∀ i,s i+s (i+2) ≤ (1/2 : ℚ)-r) →
        0 ≤ z → (∀ i,0 ≤ L i ∧ 0 ≤ R i) →
        0 < E → E ≤ 11/250 → z + (∑ i,L i) + (∑ i,R i) + E ≤ 1/9 →
        (∃ i, (∀ j,K j ≤ K i) ∧ K i ≤ l) →
        ∃ u v : ℚ, ∃ w : Fin 7 → ℚ,
          (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧ (∀ i,0 ≤ w i ∧ w i ≤ 1) ∧
          h ≤ l*u+r*v+∑ i,s i*w i ∧
          z*u*v + (∑ i,L i*w i)*u + (∑ i,R i*w i)*v +
            (∑ i,s i*s (i+1)*w i*w (i+1)) ≤ 1/50 := by
    intro l r z s L R
    dsimp only
    intro hl hlr hr hrhi hroot hroot' hS hpos hpair hz hpos' hEp hEhi htot hK
    let S : ℚ := 1-l-r
    let h : ℚ := min (1/2) (2*l)
    let E : ℚ := ∑ i,s i*s (i+1)
    let K (i : Fin 7) := s i+s (i+2)+s (i+4)
    have Slo : (3/8 : ℚ) ≤ S := by dsimp [S]; linarith only [hroot']
    have Sp : 0 < S := by linarith only [Slo]
    have lp : 0 < l := by linarith only [hl]
    have hh : r < h := by
      apply lt_min
      · linarith only [hrhi]
      · linarith only [hrhi,hl]
    have Emax : E ≤ (8/25 : ℚ)*S^2 := by
      have q := mul_le_mul_of_nonneg_right Slo Sp.le
      have q' := mul_le_mul_of_nonneg_left Slo (show (0:ℚ) ≤ 3/8 by norm_num)
      nlinarith only [hEhi,q,q']
    obtain ⟨i,Hi,Hi'⟩ := hK
    have Kmax : K i ≤ (21/25 : ℚ)*S := by
      dsimp only [K] at *
      linarith only [Hi', hroot', hlr,Slo]
    have pair (j : Fin 7) : s j+s (j+2) ≤ S/2 := by
      dsimp [S]
      linarith only [hpair j,hlr]
    have bal (b : Fin 4)
        (lo : ![0,11/200,17/200,11/200] b*S^2 ≤ E)
        (up : E ≤ ![1/3,17/200,1/10,13/200] b*S^2)
        (cap : K i ≤ ![21/25,13/20,13/20,21/25] b*S) :
        ∃ v : Fin 7 → ℚ, (∀ j,0 ≤ v j ∧ v j ≤ s j) ∧
          (∑ j,v j)=S/2 ∧
          (∑ j,(v j*v (j+1)+(s j-v j)*(s (j+1)-v (j+1)))) ≤ ![29/100,1/5,6/25,11/40] b*E := by
      have rot (f : Fin 7 → ℚ) : (∑ j,f (i+j)) = ∑ j,f j := Equiv.sum_comp (Equiv.addLeft i) f
      let s' (j : Fin 7) := s (i+j)
      have sr : (∑ j,s' j) = S := (rot s).trans hS
      have er : (∑ j,s' j*s' (j+1)) = E := by simpa only [s',←add_assoc,E] using rot (fun j => s j*s (j+1))
      have pr (j : Fin 7) : s' j+s' (j+2) ≤ (∑ k,s' k)/2 := by simpa only [s',sr,←add_assoc] using pair (i+j)
      have ka (j : Fin 7) : s' j+s' (j+2)+s' (j+4) ≤ s' 0+s' (0+2)+s' (0+4) := by
        simpa only [s',add_zero,zero_add,←add_assoc] using Hi (i+j)
      have kb : s' 0+s' (0+2)+s' (0+4) ≤ ![21/25,13/20,13/20,21/25] b*(∑ k,s' k) := by
        simpa only [s',sr,add_zero,zero_add,K] using cap
      obtain ⟨u,hu,hum,huW⟩ := cycleSplit s' b (fun j => hpos (i+j))
          (by simpa only [sr] using Sp) (by simpa only [er] using hEp)
          (by simpa only [sr,er] using lo) (by simpa only [sr,er] using up) pr ka kb
      let v (j : Fin 7) := u (j-i)
      have sh (j : Fin 7) : i+(j-i)=j := by abel
      have vh (j : Fin 7) : v (i+j)=u j := by dsimp [v]; congr 1; abel
      refine ⟨v,fun j => ?_,?_,?_⟩
      · simpa only [v,s',sh] using hu (j-i)
      · simpa only [←rot v,vh,sr] using hum
      · have rt := rot (fun j => v j*v (j+1)+(s j-v j)*(s (j+1)-v (j+1)))
        simp only [add_assoc,vh] at rt
        simpa only [←rt,er] using huW
    by_contra! bad
    have finish (v : Fin 7 → ℚ) (hv : ∀ j,0 ≤ v j ∧ v j ≤ s j) (hm : (∑ j,v j)=S/2)
        (j : Fin 6) :
        let W := ∑ j,(v j*v (j+1)+(s j-v j)*(s (j+1)-v (j+1)))
        let e₀ := ![0,1/10,11/200,17/200,11/200,13/200] j
        let e₁ := ![11/200,8/25,17/200,1/10,13/200,1/10] j
        let α := ![29/100,29/100,1/5,6/25,11/40,29/100] j
        let k := ![0,0,0,0,13/20,13/20] j
        e₀*S^2 ≤ E → E ≤ e₁*S^2 → k*S ≤ l → W ≤ α*E → False := by
      dsimp only
      intro elo eup kl wup
      let W : ℚ := ∑ j,(v j*v (j+1)+(s j-v j)*(s (j+1)-v (j+1)))
      let α : ℚ := ![29/100,29/100,1/5,6/25,11/40,29/100] j
      have αup : α ≤ 29/100 := by
        fin_cases j <;> norm_num [α]
      obtain ⟨cross,right,left,fill,res⟩ := massCuts l r z s L R v hS hpos hv hm lp hlr hh hrhi bad
      have Hpad := padScalar l r h E W (∑ i,L i) (∑ i,R i) z hr lp hlr rfl hh Sp hEp.le
        (Finset.sum_nonneg fun j _ => (hpos' j).1) (by linarith only [htot]) cross right left fill res
      by_cases hs : h ≤ S
      · exact Hpad.1 ⟨hs,wup.trans (mul_le_mul_of_nonneg_right αup hEp.le)⟩
      have αlo : (0 : ℚ) ≤ α := by
        fin_cases j <;> norm_num [α]
      have αhalf : α ≤ 1/2 := αup.trans (by norm_num)
      exact rootBound l r h E j hl hlr hr hrhi hroot.le hroot' rfl hh (lt_of_not_ge hs)
        (fun P Q G zz hp hq hg hz' =>
          Hpad.2 (le_of_lt (lt_of_not_ge hs)) α P Q G zz αlo αhalf wup hp hq hg hz') elo eup kl
    have Eg : E ≤ (1/3 : ℚ)*S^2 := Emax.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg S))
    have kn : (0:ℚ)*S ≤ l := by simpa using lp.le
    by_cases ea : E ≤ (11/200 : ℚ)*S^2
    · obtain ⟨v,vg,vm,vW⟩ := bal 0 (by simpa using hEp.le) (by simpa using Eg) (by simpa using Kmax)
      exact finish v vg vm 0 (by simpa using hEp.le) (by simpa using ea) (by simpa using kn) (by simpa using vW)
    by_cases eb : (1/10 : ℚ)*S^2 ≤ E
    · obtain ⟨v,vg,vm,vW⟩ := bal 0 (by simpa using hEp.le) (by simpa using Eg) (by simpa using Kmax)
      exact finish v vg vm 1 (by simpa using eb) (by simpa using Emax) (by simpa using kn) (by simpa using vW)
    by_cases kc : K i ≤ (13/20 : ℚ)*S
    · by_cases ec : E ≤ (17/200 : ℚ)*S^2
      · obtain ⟨v,vg,vm,vW⟩ := bal 1 (by simpa using le_of_not_ge ea) (by simpa using ec) (by simpa using kc)
        exact finish v vg vm 2 (by simpa using le_of_not_ge ea) (by simpa using ec) (by simpa using kn) (by simpa using vW)
      · obtain ⟨v,vg,vm,vW⟩ := bal 2 (by simpa using le_of_not_ge ec) (by simpa using le_of_not_ge eb) (by simpa using kc)
        exact finish v vg vm 3 (by simpa using le_of_not_ge ec) (by simpa using le_of_not_ge eb) (by simpa using kn) (by simpa using vW)
    have kL : (13/20 : ℚ)*S ≤ l := (le_of_not_ge kc).trans Hi'
    by_cases ed : E ≤ (13/200 : ℚ)*S^2
    · obtain ⟨v,vg,vm,vW⟩ := bal 3 (by simpa using le_of_not_ge ea) (by simpa using ed) (by simpa using Kmax)
      exact finish v vg vm 4 (by simpa using le_of_not_ge ea) (by simpa using ed) (by simpa using kL) (by simpa using vW)
    · obtain ⟨v,vg,vm,vW⟩ := bal 0 (by simpa using hEp.le) (by simpa using Eg) (by simpa using Kmax)
      exact finish v vg vm 5 (by simpa using le_of_not_ge ed) (by simpa using le_of_not_ge eb) (by simpa using kL) (by simpa using vW)
  intro n e a b _left _right _p _s _d _E hn ha hp helo hehi hbs hlo hlr hr hsl hsh hElo hEhi
    hsym hll hrr hcycle _hd hcap _hcap' _hpair hR i _k hk hi hk'
  let l₀ := a (Sum.inl false)
  let r₀ := a (Sum.inl true)
  let s₀ (j : Fin 7) := a (Sum.inr j)
  let z₀ := b (Sum.inl false) (Sum.inl true)
  let L₀ (j : Fin 7) := b (Sum.inl false) (Sum.inr j)
  let R₀ (j : Fin 7) := b (Sum.inl true) (Sum.inr j)
  let N : ℚ := n
  have Np : 0 < N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have N₂ : 0 < N^2 := by positivity
  let l : ℚ := l₀/N
  let r : ℚ := r₀/N
  let s (j : Fin 7) : ℚ := s₀ j/N
  let z : ℚ := z₀/N^2
  let L (j : Fin 7) : ℚ := L₀ j/N^2
  let R (j : Fin 7) : ℚ := R₀ j/N^2
  have hhalf₀ : 2*(n/2) ≤ n := by omega
  have hhalf₁ : 6*n ≤ 13*(n/2) := by omega
  have h2l : n/2 ≤ 2*l₀ := by
    change n/2 ≤ l₀ + _k at hi
    change _k ≤ l₀ at hk'
    omega
  have hsmall : (3/13 : ℚ) ≤ l := by
    have H : (6:ℚ)*N ≤ 13*((n/2 : ℕ) : ℚ) := by dsimp [N]; exact_mod_cast hhalf₁
    have H' : ((n/2 : ℕ) : ℚ) ≤ 2*(l₀ : ℚ) := by exact_mod_cast h2l
    apply (le_div_iff₀ Np).mpr
    linarith only [H,H']
  have hlr' : l ≤ r := div_le_div_of_nonneg_right (by exact_mod_cast hlr) Np.le
  have hrlo : (7/25 : ℚ) ≤ r := by
    have H : (7:ℚ)*N ≤ 25*(r₀ : ℚ) := by dsimp [N]; exact_mod_cast Nat.le_of_lt hR
    apply (le_div_iff₀ Np).mpr
    linarith only [H]
  have hrhi : r ≤ (69/200 : ℚ) := by
    have H : (200:ℚ)*(r₀ : ℚ) ≤ 69*N := by dsimp [N]; exact_mod_cast Nat.le_of_lt hr
    apply (div_le_iff₀ Np).mpr
    linarith only [H]
  have hnroot : l+r = ((l₀ : ℚ)+(r₀ : ℚ))/N := (add_div _ _ _).symm
  have hrootMin : (1/2 : ℚ) < l+r := by
    rw [hnroot,lt_div_iff₀ Np]
    have H : N < 2*((l₀ : ℚ)+(r₀ : ℚ)) := by dsimp [N]; exact_mod_cast hsl
    linarith only [H]
  have hrootMax : l+r ≤ (5/8 : ℚ) := by
    rw [hnroot,div_le_iff₀ Np]
    have H : (8:ℚ)*((l₀ : ℚ)+(r₀ : ℚ)) ≤ 5*N := by dsimp [N]; exact_mod_cast Nat.le_of_lt hsh
    linarith only [H]
  have ha₀ : l₀+r₀+∑ j,s₀ j=n := by
    simpa only [Fintype.sum_sum_type,Fintype.sum_bool,Nat.add_comm (a (Sum.inl true)) (a (Sum.inl false)),
      l₀,r₀,s₀] using ha
  have hsum : (∑ j,s j)=1-l-r := by
    simp only [s, ←Finset.sum_div]
    have H : (l₀ : ℚ)+(r₀ : ℚ)+(∑ j,(s₀ j : ℚ))=N := by dsimp [N]; exact_mod_cast ha₀
    dsimp [l,r]
    field_simp
    linarith only [H]
  have hps : ∀ j, 0<s j := fun j => div_pos (by exact_mod_cast hp j) Np
  have hps₂ (j : Fin 7) : s j+s (j+2) ≤ (1/2 : ℚ)-r := by
    have H := hcap (j+1)
    have H0 : (2:ℕ)*(s₀ (j+1)*(r₀+s₀ (j+2)+s₀ j)) ≤ n*s₀ (j+1) := by
      have H' : 2*(L₀ (j+1)+s₀ (j+1)*(r₀+s₀ (j+2)+s₀ j)) < n*s₀ (j+1) := by
        simpa only [add_assoc, show (1+1 : Fin 7)=2 by decide,
          show (j+1 : Fin 7)-1=j by exact add_sub_cancel_right _ _,L₀,s₀,r₀] using H
      omega
    have H1 : 2*(r₀+s₀ (j+2)+s₀ j) ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ (hp (j+1))
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using H0
    have Hr : (2:ℚ)*((r₀ : ℚ)+(s₀ (j+2):ℚ)+(s₀ j:ℚ)) ≤ N := by dsimp [N]; exact_mod_cast H1
    have Hsum : (s₀ j : ℚ)/N+(s₀ (j+2):ℚ)/N+(r₀:ℚ)/N ≤ 1/2 := by
      rw [← add_div, ← add_div, div_le_iff₀ Np]
      linarith only [Hr]
    linarith only [Hsum]
  have hEeq : (∑ j,s j*s (j+1)) = ((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)/N^2 := by
    simp only [Nat.cast_sum, Nat.cast_mul, s, div_mul_div_comm, pow_two, Finset.sum_div]
  have hEpos : 0 < ∑ j,s j*s (j+1) :=
    Finset.sum_pos (fun j _ => mul_pos (hps j) (hps (j+1))) Finset.univ_nonempty
  have hEup : (∑ j,s j*s (j+1)) ≤ (11/250 : ℚ) := by
    rw [hEeq,div_le_iff₀ N₂]
    have H : (250:ℚ)*((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ) ≤ 11*N^2 := by
      dsimp [N]; exact_mod_cast Nat.le_of_lt hEhi
    linarith only [H]
  have ks (j : Fin 7) : s j+s (j+2)+s (j+4) =
      ((s₀ j+s₀ (j+2)+s₀ (j+4) : ℕ) : ℚ)/N := by
    simp only [s,Nat.cast_add,add_div]
  have hK : ∃ i, (∀ j,s j+s (j+2)+s (j+4) ≤ s i+s (i+2)+s (i+4)) ∧
      s i+s (i+2)+s (i+4) ≤ l := by
    refine ⟨i,fun j => ?_,?_⟩
    · rw [ks j,ks i]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk j) Np.le
    · rw [ks i]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk') Np.le
  have hsymmetric (x y : Bool ⊕ Fin 7) : b x y=b y x := (hsym x y).1
  have hcycle' (u v : Fin 7) : b (Sum.inr u) (Sum.inr v) =
      if u+1=v∨v+1=u then s₀ u*s₀ v else 0 := hcycle u v
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let w' : Bool ⊕ Fin 7 → ℚ := Sum.elim (fun j => if j then v else u) w
      (∑ x,∑ y,(b x y : ℚ)*w' x*w' y) =
        2*((z₀ : ℚ)*u*v + (∑ j,(L₀ j : ℚ)*w j)*u +
          (∑ j,(R₀ j : ℚ)*w j)*v + ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    simp only [Fintype.sum_sum_type,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,if_false,if_true]
    have ex (f : Fin 7 → ℚ) : (∑ i,f i) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
      simp [Fin.sum_univ_succ]
      <;> abel
    simp_rw [ex]
    have f0 : (0 : Fin 7)+1 = 1 := by decide
    have f1 : (1 : Fin 7)+1 = 2 := by decide
    have f2 : (2 : Fin 7)+1 = 3 := by decide
    have f3 : (3 : Fin 7)+1 = 4 := by decide
    have f4 : (4 : Fin 7)+1 = 5 := by decide
    have f5 : (5 : Fin 7)+1 = 6 := by decide
    have f6 : (6 : Fin 7)+1 = 0 := by decide
    have hll0 : b (Sum.inl false) (Sum.inl false) = 0 := hll
    have hrr0 : b (Sum.inl true) (Sum.inl true) = 0 := hrr
    norm_num [hll0,hrr0,←hsymmetric (Sum.inl false) (Sum.inl true),
      ←hsymmetric (Sum.inl false) (Sum.inr _),←hsymmetric (Sum.inl true) (Sum.inr _),
      hcycle',f0,f1,f2,f3,f4,f5,f6,L₀,R₀,z₀]
    ring
  have hedges : z + (∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ 1/9 := by
    have Hsum : (∑ j : Bool ⊕ Fin 7,∑ k : Bool ⊕ Fin 7,(b j k : ℚ)) = 2*(e : ℚ) := by exact_mod_cast hbs
    have He : (9:ℚ)*(e:ℚ) ≤ N^2 := by dsimp [N]; exact_mod_cast hehi
    have Hquad := qform 1 1 (fun _ => 1)
    dsimp only at Hquad
    have hconst (j : Bool ⊕ Fin 7) :
        Sum.elim (fun q : Bool => if q then (1 : ℚ) else 1) (fun _ => 1) j = 1 := by
      cases j <;> simp
    simp only [hconst,mul_one] at Hquad
    rw [Hsum] at Hquad
    simp only [z,L,R,hEeq,← Finset.sum_div,Nat.cast_sum,Nat.cast_mul,←add_div]
    rw [div_le_iff₀ N₂]
    linarith only [He,Hquad]
  obtain ⟨u,v,w,hu,hv,hw,hm,hc⟩ := certificate l r z s L R hsmall hlr' hrlo hrhi
    hrootMin hrootMax hsum hps hps₂ (by dsimp [z]; positivity)
    (fun j => ⟨by dsimp [L]; positivity,by dsimp [R]; positivity⟩) hEpos hEup hedges hK
  let w' : Bool ⊕ Fin 7 → ℚ := Sum.elim (fun j => if j then v else u) w
  refine ⟨w',fun j => ?_,?_,?_⟩
  · cases j with
    | inl j => cases j <;> assumption
    | inr j => exact hw j
  · have Nhalf : ((n/2 : ℕ) : ℚ)/N ≤ min (1/2) (2*l) := by
      rw [le_min_iff]
      constructor
      · apply (div_le_iff₀ Np).mpr
        have H : (2:ℚ)*((n/2 : ℕ) : ℚ) ≤ N := by dsimp [N]; exact_mod_cast hhalf₀
        linarith only [H]
      · dsimp [l]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h2l) Np.le
    have hmass := Nhalf.trans hm
    simp only [s,l,r,div_mul_eq_mul_div,←Finset.sum_div,←add_div] at hmass
    rw [div_le_div_iff_of_pos_right Np] at hmass
    simpa only [Fintype.sum_sum_type,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,if_false,if_true,w',
      add_comm ((r₀ : ℚ)*v) ((l₀ : ℚ)*u),l₀,r₀,s₀] using hmass
  · rw [qform u v w]
    have cyc (j : Fin 7) : s j*s (j+1)*w j*w (j+1) =
        ((s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
      dsimp [s]
      field_simp
    simp only [z,L,R,cyc,div_mul_eq_mul_div,←Finset.sum_div,←add_div] at hc
    rw [div_le_iff₀ N₂] at hc
    change _ ≤ N^2
    linarith only [hc]


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
