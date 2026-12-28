import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Split the residual cycle at each class. The remaining path has two independent triples.
Average the fractional halves obtained by putting each triple on either side.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
  (ncard_neighborSet_eq_card_filter two_mul_edgeSet_ncard not_adj_of_cliqueFree_three)

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  have certificate (a b z : ℚ) (s L B : Fin 7 → ℚ)
      (ha : 0<a) (hab : a ≤ b) (hb : b<1/2) (hbig : 1/2<a+b)
      (hsum : (∑ i,s i)=1-a-b) (hpos : ∀ i,0<s i)
      (hshort : ∀ i,b+s i+s (i+2)+s (i+4) ≤ 1/2)
      (hL : ∀ i,L i/s i+b+s (i+1)+s (i-1) ≤ 1/2)
      (hB : ∀ i,0 ≤ B i)
      (htotal : z + (∑ i,L i) + (∑ i,B i) + (∑ i,s i*s (i+1)) ≤ 1/9)
      (bad : ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
        (0 ≤ u∧u ≤ 1) → (0 ≤ v∧v ≤ 1) → (∀ i,0 ≤ w i∧w i ≤ 1) →
        1/2 ≤ a*u+b*v+∑ i,s i*w i →
        (1/50 : ℚ) < z*u*v + (∑ i,L i*w i)*u + (∑ i,B i*w i)*v +
          (∑ i,s i*s (i+1)*w i*w (i+1))) : False := by
    let r := ∑ i,s i
    let g := b-a
    let e := ∑ i,s i*s (i+1)
    let q := ∑ i,s i^2
    let X := ∑ i,L i
    let Y := ∑ i,B i
    have hrg : r=1-a-b := hsum
    have hr0 : 0<r := by dsimp [r]; exact sum_pos (fun i _ => hpos i) univ_nonempty
    have hrh : r ≤ 1/2 := by linarith only [hrg,hbig]
    have hg : 0 ≤ g := sub_nonneg.mpr hab
    have rot (j : Fin 7) (f : Fin 7 → ℚ) : (∑ i,f (j+i))=∑ i,f i :=
      Equiv.sum_comp (Equiv.addLeft j) f
    have ex (f : Fin 7 → ℚ) : (∑ i,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
      simp [Fin.sum_univ_succ]
      <;> abel
    have hgap : 7*g ≤ r := by
      have h0 := hshort 0
      have h1 := hshort 1
      have h2 := hshort 2
      have h3 := hshort 3
      have h4 := hshort 4
      have h5 := hshort 5
      have h6 := hshort 6
      change b+s 0+s 2+s 4 ≤ _ at h0
      change b+s 1+s 3+s 5 ≤ _ at h1
      change b+s 2+s 4+s 6 ≤ _ at h2
      change b+s 3+s 5+s 0 ≤ _ at h3
      change b+s 4+s 6+s 1 ≤ _ at h4
      change b+s 5+s 0+s 2 ≤ _ at h5
      change b+s 6+s 1+s 3 ≤ _ at h6
      have hr' := ex s
      change r = _ at hr'
      dsimp only [g]
      linarith only [h0,h1,h2,h3,h4,h5,h6,hr',hrg]
    have zfloor : (1/50 : ℚ)*a < z*(1/2-b) := by
      let u := (1/2-b)/a
      have hu : 0 ≤ u∧u ≤ 1 :=
        ⟨div_nonneg (by linarith only [hb]) ha.le,
          (div_le_one ha).mpr (by linarith only [hbig])⟩
      have hmass : a*u=1/2-b := by dsimp [u]; rw [mul_div_cancel₀ _ ha.ne']
      have hz := bad u 1 (fun _ => 0) hu (by norm_num) (fun _ => by norm_num)
        (by simp [hmass])
      simp only [mul_one,mul_zero,sum_const_zero,zero_mul,add_zero] at hz
      have hh := mul_lt_mul_of_pos_right hz ha
      dsimp only [u] at hh
      rwa [(mul_assoc z _ _), div_mul_cancel₀ _ ha.ne'] at hh
    have zlin : 1/50+(2/25)*(1/2-r) ≤ z := by
      have h1 : (1/50)*(a+b-1/2) < (z-1/50)*(1/2-b) := by linarith only [zfloor]
      have h2 : 0 ≤ z-1/50 := by
        by_contra hn
        have hneg := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hn))
          (show 0 ≤ (1/2:ℚ)-b by linarith only [hb])
        linarith only [hneg,h1,hbig]
      have h3 : 1/2-b ≤ 1/4 := by linarith only [hbig,hab]
      have h4 := mul_le_mul_of_nonneg_left h3 h2
      linarith only [h1,h4,hrg]
    have no (u v : ℚ) (m : Fin 7 → ℚ)
        (hu : 0 ≤ u∧u ≤ 1) (hv : 0 ≤ v∧v ≤ 1) (hm : ∀ i,0 ≤ m i∧m i ≤ s i)
        (h : 1/2 ≤ a*u+b*v+∑ i,m i) :
        (1/50 : ℚ) < z*u*v + (∑ i,(L i/s i)*m i)*u + (∑ i,(B i/s i)*m i)*v +
          ∑ i,m i*m (i+1) := by
      let w (i : Fin 7) := m i/s i
      have hw (i : Fin 7) : 0 ≤ w i∧w i ≤ 1 :=
        ⟨div_nonneg (hm i).1 (hpos i).le,(div_le_one (hpos i)).mpr (hm i).2⟩
      have H (i : Fin 7) : s i*w i=m i := by
        dsimp [w]
        field_simp [(hpos i).ne']
      have H' (i : Fin 7) : s i*s (i+1)*w i*w (i+1)=m i*m (i+1) := by
        calc
          _ = (s i*w i)*(s (i+1)*w (i+1)) := by ring
          _ = _ := by rw [H,H]
      have hm' : (1/2:ℚ) ≤ a*u+b*v+∑ i,s i*w i := by simpa only [H] using h
      simpa only [H',div_mul_eq_mul_div,mul_div_assoc,w] using bad u v w hu hv hw hm'
    have pivot (j : Fin 7) :
        (2/25 : ℚ) < X+Y + g*((L j-B j)/s j) + s j*(s (j+1)+s (j+6)) +
          (s (j+2)+s (j+4)+s (j+6)-(s (j+1)+s (j+3)+s (j+5)))*
            (s (j+1)-s (j+6)) := by
      let S (i : Fin 7) := s (j+i)
      let U (i : Fin 7) := L (j+i)/S i
      let W (i : Fin 7) := B (j+i)/S i
      let O := S 1+S 3+S 5
      let D := S 2+S 4+S 6
      have hj : S 0+O+D=r := by
        have hh := (ex S).symm.trans (rot j s)
        dsimp only [O,D,r]
        linarith only [hh]
      have hO : b+O ≤ 1/2 := by
        simpa only [O,S,add_assoc,show (1+2 : Fin 7)=3 by decide,
          show (1+4 : Fin 7)=5 by decide] using (hshort (j+1))
      have hD : b+D ≤ 1/2 := by
        simpa only [D,S,add_assoc,show (2+2 : Fin 7)=4 by decide,
          show (2+4 : Fin 7)=6 by decide] using (hshort (j+2))
      have cut (u v : ℚ) (m : Fin 7 → ℚ)
          (hu : 0 ≤ u∧u ≤ 1) (hv : 0 ≤ v∧v ≤ 1) (hm : ∀ i,0 ≤ m i∧m i ≤ S i)
          (hw : 1/2 ≤ a*u+b*v+∑ i,m i) :
          (1/50 : ℚ) < z*u*v + (∑ i,U i*m i)*u + (∑ i,W i*m i)*v + ∑ i,m i*m (i+1) := by
        let m' (i : Fin 7) := m (i-j)
        have shift (i : Fin 7) : j+(i-j)=i := by abel
        have hshift (i : Fin 7) : m' (j+i)=m i := by dsimp [m']; congr 1; abel
        have hA (i : Fin 7) : 0 ≤ m' i∧m' i ≤ s i := by simpa only [S,shift] using hm (i-j)
        have hM : (∑ i,m' i)=∑ i,m i := by rw [← rot j m']; simp only [hshift]
        have hU : (∑ i,(L i/s i)*m' i)=∑ i,U i*m i := by
          rw [← rot j (fun i => (L i/s i)*m' i)]
          simp only [hshift,U,S]
        have hW : (∑ i,(B i/s i)*m' i)=∑ i,W i*m i := by
          rw [← rot j (fun i => (B i/s i)*m' i)]
          simp only [hshift,W,S]
        have hE : (∑ i,m' i*m' (i+1))=∑ i,m i*m (i+1) := by
          rw [← rot j (fun i => m' i*m' (i+1))]
          simp only [add_assoc,hshift]
        simpa only [hU,hW,hE] using no u v m' hu hv hA (by rwa [hM])
      have odd (u v k : ℚ) (hu : 0 ≤ u∧u ≤ 1) (hv : 0 ≤ v∧v ≤ 1)
          (hk : 0 ≤ k∧k ≤ S 0) (hm : 1/2 ≤ a*u+b*v+k+O) :
          (1/50 : ℚ) < z*u*v + (U 0*k+L (j+1)+L (j+3)+L (j+5))*u +
            (W 0*k+B (j+1)+B (j+3)+B (j+5))*v + k*S 1 := by
        let m : Fin 7 → ℚ := ![k,S 1,0,S 3,0,S 5,0]
        have hbox (i : Fin 7) : 0 ≤ m i ∧ m i ≤ S i := by
          fin_cases i <;> simp [m,hk,S,(hpos _).le]
          simpa [S] using hk.2
        have hw : (∑ i,m i)=k+O := by rw [ex]; simp [m,O]; ring
        have he : (∑ i,m i*m (i+1))=k*S 1 := by
          rw [ex]
          change k*S 1+S 1*0+0*S 3+S 3*0+0*S 5+S 5*0+0*k=_
          ring
        have hU : (∑ i,U i*m i)=U 0*k+L (j+1)+L (j+3)+L (j+5) := by
          rw [ex]
          simp [m,U,S,(hpos _).ne']
        have hW : (∑ i,W i*m i)=W 0*k+B (j+1)+B (j+3)+B (j+5) := by
          rw [ex]
          simp [m,W,S,(hpos _).ne']
        rw [← he,← hW,← hU]
        exact cut u v m hu hv hbox (by rw [hw]; linarith only [hm])
      have even (u v k : ℚ) (hu : 0 ≤ u∧u ≤ 1) (hv : 0 ≤ v∧v ≤ 1)
          (hk : 0 ≤ k∧k ≤ S 0) (hm : 1/2 ≤ a*u+b*v+k+D) :
          (1/50 : ℚ) < z*u*v + (U 0*k+L (j+2)+L (j+4)+L (j+6))*u +
            (W 0*k+B (j+2)+B (j+4)+B (j+6))*v + k*S 6 := by
        let m : Fin 7 → ℚ := ![k,0,S 2,0,S 4,0,S 6]
        have hbox (i : Fin 7) : 0 ≤ m i ∧ m i ≤ S i := by
          fin_cases i <;> simp [m,hk,S,(hpos _).le]
          simpa [S] using hk.2
        have hw : (∑ i,m i)=k+D := by rw [ex]; simp [m,D]; ring
        have he : (∑ i,m i*m (i+1))=k*S 6 := by
          rw [ex]
          change k*0+0*S 2+S 2*0+0*S 4+S 4*0+0*S 6+S 6*k=_
          ring
        have hU : (∑ i,U i*m i)=U 0*k+L (j+2)+L (j+4)+L (j+6) := by
          rw [ex]
          simp [m,U,S,(hpos _).ne']
        have hW : (∑ i,W i*m i)=W 0*k+B (j+2)+B (j+4)+B (j+6) := by
          rw [ex]
          simp [m,W,S,(hpos _).ne']
        rw [← he,← hW,← hU]
        exact cut u v m hu hv hbox (by rw [hw]; linarith only [hm])
      have h1 := odd 1 0 (1/2-a-O) (by norm_num) (by norm_num)
        (by constructor <;> linarith only [hO,hD,hab,hj,hrg]) (by ring_nf; norm_num)
      have h2 := odd 0 1 (1/2-b-O) (by norm_num) (by norm_num)
        (by constructor <;> linarith only [hO,hD,hab,hj,hrg]) (by ring_nf; norm_num)
      have h3 := even 1 0 (1/2-a-D) (by norm_num) (by norm_num)
        (by constructor <;> linarith only [hO,hD,hab,hj,hrg]) (by ring_nf; norm_num)
      have h4 := even 0 1 (1/2-b-D) (by norm_num) (by norm_num)
        (by constructor <;> linarith only [hO,hD,hab,hj,hrg]) (by ring_nf; norm_num)
      simp only [mul_zero,mul_one,add_zero,zero_add] at h1 h2 h3 h4
      have hX : X = L j+L (j+1)+L (j+2)+L (j+3)+L (j+4)+L (j+5)+L (j+6) := by
        change (∑ i,L i) = _
        rw [← rot j L,ex]
        simp
      have hY : Y = B j+B (j+1)+B (j+2)+B (j+3)+B (j+4)+B (j+5)+B (j+6) := by
        change (∑ i,B i) = _
        rw [← rot j B,ex]
        simp
      have hUL : S 0*U 0=L j := by simp [U,S,mul_div_cancel₀,(hpos _).ne']
      have hWB : S 0*W 0=B j := by simp [W,S,mul_div_cancel₀,(hpos _).ne']
      have hg' : (L j-B j)/s j=U 0-W 0 := by simp [U,W,S,sub_div]
      change (2/25 : ℚ) < X+Y+g*((L j-B j)/s j)+s j*(S 1+S 6)+(D-O)*(S 1-S 6)
      rw [hg', ← show S 0=s j by simp [S]]
      have hj' : S 0+O+D=1-a-b := hj.trans hrg
      dsimp only [g]
      nlinarith only [h1,h2,h3,h4,hX,hY,hUL,hWB,
        congrArg (fun t : ℚ => t*U 0) hj', congrArg (fun t : ℚ => t*W 0) hj',
        congrArg (fun t : ℚ => t*S 1) hj', congrArg (fun t : ℚ => t*S 6) hj']
    have hLsum : (∑ i,(L i-B i)/s i) ≤ (3/2)*r-(7/2)*g := by
      have hop (i : Fin 7) : (L i-B i)/s i ≤ 1/2-b-s (i+1)-s (i-1) := by
        rw [sub_div]
        have hh := div_nonneg (hB i) (hpos i).le
        linarith only [hh,hL i]
      have h := sum_le_sum (s := univ) (fun i _ => hop i)
      simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
      have hplus := (Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) s)
      have hminus := (Equiv.sum_comp (Equiv.addRight (-1 : Fin 7)) s)
      change (∑ i,s (i+1))=r at hplus
      change (∑ i,s (i+(-1)))=r at hminus
      simp only [sub_eq_add_neg,hplus,hminus] at h
      simp only [sub_eq_add_neg]
      dsimp only [g]
      linarith only [h,hrg]
    have hbias : (∑ i,g*((L i-B i)/s i)) ≤ r^2/7 := by
      rw [← mul_sum]
      have h1 := mul_le_mul_of_nonneg_left hLsum hg
      have h2 : 0 ≤ (r-7*g)*(r-(7/2)*g) :=
        mul_nonneg (by linarith only [hgap]) (by linarith only [hgap,hg])
      nlinarith only [h1,h2]
    let J (j : Fin 7) := s j*(s (j+1)+s (j+6)) +
      (s (j+2)+s (j+4)+s (j+6)-(s (j+1)+s (j+3)+s (j+5)))*(s (j+1)-s (j+6))
    have hcycle : (∑ j,J j) = 4*e-2*q := by
      dsimp only [e,q]
      simp_rw [ex]
      change ((s 0*(s 1+s 6) + (s 2+s 4+s 6-(s 1+s 3+s 5))*(s 1-s 6)) +
        (s 1*(s 2+s 0) + (s 3+s 5+s 0-(s 2+s 4+s 6))*(s 2-s 0)) +
        (s 2*(s 3+s 1) + (s 4+s 6+s 1-(s 3+s 5+s 0))*(s 3-s 1)) +
        (s 3*(s 4+s 2) + (s 5+s 0+s 2-(s 4+s 6+s 1))*(s 4-s 2)) +
        (s 4*(s 5+s 3) + (s 6+s 1+s 3-(s 5+s 0+s 2))*(s 5-s 3)) +
        (s 5*(s 6+s 4) + (s 0+s 2+s 4-(s 6+s 1+s 3))*(s 6-s 4)) +
        (s 6*(s 0+s 5) + (s 1+s 3+s 5-(s 0+s 2+s 4))*(s 0-s 5))) = 4*((s 0*s 1) +
        (s 1*s 2) +
        (s 2*s 3) +
        (s 3*s 4) +
        (s 4*s 5) +
        (s 5*s 6) +
        (s 6*s 0))-2*((s 0^2) +
        (s 1^2) +
        (s 2^2) +
        (s 3^2) +
        (s 4^2) +
        (s 5^2) +
        (s 6^2))
      ring
    have hsquare : (∑ j,(s j+s (j+1))^2)=2*q+2*e := by
      dsimp only [q,e]
      simp_rw [ex]
      change (((s 0+s 1)^2) +
        ((s 1+s 2)^2) +
        ((s 2+s 3)^2) +
        ((s 3+s 4)^2) +
        ((s 4+s 5)^2) +
        ((s 5+s 6)^2) +
        ((s 6+s 0)^2))=2*((s 0^2) +
        (s 1^2) +
        (s 2^2) +
        (s 3^2) +
        (s 4^2) +
        (s 5^2) +
        (s 6^2))+2*((s 0*s 1) +
        (s 1*s 2) +
        (s 2*s 3) +
        (s 3*s 4) +
        (s 4*s 5) +
        (s 5*s 6) +
        (s 6*s 0))
      ring
    have hmass : (∑ j,(s j+s (j+1)))=2*r := by
      rw [sum_add_distrib]
      have hplus := (Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) s)
      change (∑ i,s (i+1))=r at hplus
      rw [hplus]
      change r+r=2*r
      ring
    have hcauchy := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 7)))
      (f := fun j => s j+s (j+1))
    simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat,hmass,hsquare] at hcauchy
    have he0 : 0 ≤ e := sum_nonneg fun i _ => mul_nonneg (hpos i).le (hpos (i+1)).le
    have hp (j : Fin 7) : (2/25 : ℚ) < (X+Y)+g*((L j-B j)/s j)+J j := by
      dsimp only [J]
      linarith only [pivot j]
    have haver := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 7)))
      univ_nonempty (fun j _ => hp j)
    rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,hcycle,
      card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at haver
    simp only [nsmul_eq_mul,Nat.cast_ofNat] at haver
    change z+X+Y+e ≤ 1/9 at htotal
    nlinarith only [htotal,haver,hbias,hcauchy,he0,zlin,hrh,sq_nonneg (r-1/2)]
  have sum_fibers_gen {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
      [AddCommMonoid M] (g : V → K) (f : V → M) :
      ∑ x : V, f x = ∑ i : K, ∑ x ∈ univ.filter (g · = i), f x := by
      exact (Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset K))
        (fun _ _ => Finset.mem_univ _) f).symm

  have part_row_eq {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
      (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (i : K) :
      (∑ j : K, ∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) =
        ∑ x ∈ univ.filter (g · = i), (G.neighborSet x).ncard := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
      have hpart := (sum_fibers_gen g (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hpart
      simp only [Finset.card_filter]

  have part_weight_mass {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
      (g : V → K) (w : K → ℚ) :
      ∑ x : V, w (g x) = ∑ i : K, (#(univ.filter (g · = i)) : ℚ) * w i := by
      rw [sum_fibers_gen g (fun x => w (g x))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcon : ∑ x ∈ univ.filter (g · = i), w (g x) =
          ∑ _x ∈ univ.filter (g · = i), w i :=
        Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2
      rw [hcon, Finset.sum_const, nsmul_eq_mul]

  have part_weight_quad {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
      (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (w : K → ℚ) :
      (∑ x : V, ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
        ∑ i : K, ∑ j : K,
          (((∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) : ℕ) : ℚ) *
            w i * w j := by
      rw [sum_fibers_gen g (fun x => ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx1 : (∑ x ∈ univ.filter (g · = i), ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
          ∑ x ∈ univ.filter (g · = i), ∑ j : K,
            ∑ y ∈ univ.filter (g · = j), if G.Adj x y then w i * w j else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [sum_fibers_gen g (fun y => if G.Adj x y then w (g x) * w (g y) else 0)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => ?_
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
      rw [hx1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

  intro V _ G _ u v n e N d t E R htri hn hel hehi _h4 _ht _hind _hc5 hpair
    _hm1 _hm2 _hcomp hdeg _hmin huv hdu hsum hlo _hmax _hhi _hERlo _hERhi _hsmall _h3 _hcycle
    c size hsurj hc _hnb hER hdegree _hRsz _hpal hshort _m _hm _hmiss hcut
  have root_cap (x : R) (a : V) (ha : a=u∨a=v) :
      2*((N a).ncard+((N x.1\R)\N a).ncard+size (c x+1)+size (c x-1)) <
        Fintype.card V := by
    have hx : x.1 ∉ N u ∪ N v := x.property.2
    have hdis : Disjoint (N a) R := by
      apply Set.disjoint_left.mpr
      intro z hz hzR
      rcases ha with rfl | rfl
      · exact hzR.2 (Or.inl hz)
      · exact hzR.2 (Or.inr hz)
    have hnon : ¬G.Adj a x.1 := by
      intro h
      rcases ha with rfl | rfl
      · exact hx (Or.inl h)
      · exact hx (Or.inr h)
    have h := hpair a x.1 hnon
    have hh : (N a ∪ N x.1) ∩ R = N x.1 ∩ R := by
      ext z
      constructor
      · rintro ⟨hz|hz, hzR⟩
        · exact (Set.disjoint_left.mp hdis hz hzR).elim
        · exact ⟨hz,hzR⟩
      · rintro ⟨hz,hzR⟩
        exact ⟨Or.inr hz,hzR⟩
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N a ∪ N x.1) R
    have himage :
        Subtype.val '' (G.induce R).neighborSet x = N x.1 ∩ R := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw,w.property⟩
      · rintro ⟨hz,hzR⟩
        exact ⟨⟨z,hzR⟩,hz,rfl⟩
    have hcount := hdegree x
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himage] at hcount
    have hout : (N a ∪ N x.1) \ R = N a ∪ ((N x.1 \ R) \ N a) := by
      ext z
      have hd (hz : z∈N a) : z∉R := fun hr => Set.disjoint_left.mp hdis hz hr
      by_cases hz : z∈N a <;> simp [hz, hd]
    have hd' : Disjoint (N a) ((N x.1 \ R) \ N a) := by
      exact Set.disjoint_left.mpr fun _ hz ht => ht.2 hz
    rw [hh, hout, Set.ncard_union_eq hd'] at hsplit
    change 2*(N a∪N x.1).ncard < Fintype.card V at h
    change _ = size (c x+1) + size (c x-1) at hcount
    omega
  let g : V → Bool ⊕ Fin 7 := fun x =>
    if hu : x ∈ N u then Sum.inl false
    else if hv : x ∈ N v then Sum.inl true
    else Sum.inr (c ⟨x, by
      simpa only [R, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and, not_or] using
        And.intro hu hv⟩)
  let C : Bool ⊕ Fin 7 → Finset V := fun j => univ.filter (g · = j)
  let a (j : Bool ⊕ Fin 7) := #(C j)
  let b (j q : Bool ⊕ Fin 7) := ∑ x ∈ C j, #((C q).filter (G.Adj x))
  have hdj : Disjoint (N u) (N v) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact not_adj_of_cliqueFree_three htri huv hy hx
  have hgl (x : V) : g x = Sum.inl false ↔ x ∈ N u := by
    by_cases hx : x ∈ N u
    · simp [g, hx]
    · by_cases hy : x ∈ N v <;> simp [g, hx, hy]
  have hgr (x : V) : g x = Sum.inl true ↔ x ∈ N v := by
    by_cases hx : x ∈ N u
    · have hy : x ∉ N v := fun h => Set.disjoint_left.mp hdj hx h
      simp [g, hx, hy]
    · by_cases hy : x ∈ N v <;> simp [g, hx, hy]
  have hgp (x : V) (j : Fin 7) :
      g x = Sum.inr j ↔ ∃ hx : x ∈ R, c ⟨x,hx⟩ = j := by
    by_cases hx : x ∈ N u
    · simp [g, hx, R]
    · by_cases hy : x ∈ N v <;> simp [g, hx, hy, R]
  have hCl : (C (Sum.inl false) : Set V) = N u := by
    ext x
    simpa [C] using hgl x
  have hCr : (C (Sum.inl true) : Set V) = N v := by
    ext x
    simpa [C] using hgr x
  have hal : a (Sum.inl false) = d u := by
    change a (Sum.inl false) = (N u).ncard
    rw [← hCl, Set.ncard_coe_finset]
  have har : a (Sum.inl true) = d v := by
    change a (Sum.inl true) = (N v).ncard
    rw [← hCr, Set.ncard_coe_finset]
  have hap (j : Fin 7) : a (Sum.inr j) = size j := by
    let equiv : (C (Sum.inr j) : Set V) ≃ {x : R // c x = j} :=
      { toFun := fun x =>
          let h := (hgp x.1 j).mp (mem_filter.mp x.2).2
          ⟨⟨x.1, h.choose⟩, h.choose_spec⟩
        invFun := fun y => ⟨y.1.1, mem_filter.mpr ⟨mem_univ _, (hgp y.1.1 j).mpr ⟨y.1.2,y.2⟩⟩⟩
        left_inv := fun x => by apply Subtype.ext; rfl
        right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl }
    change #(C (Sum.inr j)) = Nat.card {x : R // c x = j}
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_congr equiv
  have hasum : ∑ j,a j = n := by
    simpa [a, C, n] using (sum_fibers_gen g (fun _ => (1 : ℕ))).symm
  have hbrow (j : Bool ⊕ Fin 7) : ∑ q,b j q = ∑ x ∈ C j,d x :=
    part_row_eq G g j
  have hbsum : (∑ j,∑ q,b j q) = 2*e := by
    simp_rw [hbrow]
    rw [← sum_fibers_gen g d]
    exact (two_mul_edgeSet_ncard G).symm
  have hb_formula (j q : Bool ⊕ Fin 7) :
      b j q = ∑ x ∈ C j,∑ y ∈ C q,if G.Adj x y then 1 else 0 := by
    simp only [b, card_filter]
  have hsym (j q : Bool ⊕ Fin 7) : b j q = b q j := by
    rw [hb_formula, hb_formula, sum_comm]
    simp only [G.adj_comm]
  have hcap (j q : Bool ⊕ Fin 7) : b j q ≤ a j*a q := by
    calc
      b j q ≤ ∑ _x ∈ C j, #(C q) := sum_le_sum fun _ _ => card_filter_le _ _
      _ = a j*a q := by simp [a]
  have hins (z : V) (j : Bool ⊕ Fin 7) (hz : (C j : Set V) = N z) : b j j = 0 := by
    rw [hb_formula]
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    have hx' : x ∈ N z := hz ▸ hx
    have hy' : y ∈ N z := hz ▸ hy
    have hxy : ¬ G.Adj x y := fun h => not_adj_of_cliqueFree_three htri hx' h hy'
    simp [hxy]
  have hres (j q : Fin 7) :
      b (Sum.inr j) (Sum.inr q) = if j+1=q∨q+1=j then size j*size q else 0 := by
    rw [hb_formula]
    have hterm : ∀ x ∈ C (Sum.inr j), ∀ y ∈ C (Sum.inr q),
        G.Adj x y ↔ j+1=q∨q+1=j := by
      intro x hx y hy
      obtain ⟨hx, hcx⟩ := (hgp x j).mp (mem_filter.mp hx).2
      obtain ⟨hy, hcy⟩ := (hgp y q).mp (mem_filter.mp hy).2
      simpa only [hcx, hcy] using hc ⟨x,hx⟩ ⟨y,hy⟩
    split_ifs with hh
    · trans ∑ _x ∈ C (Sum.inr j), #(C (Sum.inr q))
      · apply sum_congr rfl
        intro x hx
        trans ∑ _y ∈ C (Sum.inr q), (1 : ℕ)
        · exact sum_congr rfl fun y hy => if_pos ((hterm x hx y hy).2 hh)
        · simp
      · simp [← hap, a]
    · exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (hh ∘ (hterm x hx y hy).1)
  have hpos (j : Fin 7) : 0 < a (Sum.inr j) := by
    obtain ⟨x,hx⟩ := hsurj j
    exact card_pos.mpr ⟨x.1, mem_filter.mpr ⟨mem_univ _, (hgp x.1 j).mpr ⟨x.2,hx⟩⟩⟩
  have hrootcell (j : Fin 7) (q : Bool) :
      2*(b (Sum.inl (!q)) (Sum.inr j)+a (Sum.inr j)*
        (a (Sum.inl q)+a (Sum.inr (j+1))+a (Sum.inr (j-1)))) < n*a (Sum.inr j) := by
    let z := if q then v else u
    have hz : z=u ∨ z=v := by cases q <;> simp [z]
    have hzC : (C (Sum.inl q) : Set V) = N z := by
      cases q
      · exact hCl
      · exact hCr
    have hout : (C (Sum.inl (!q)) : Set V) = (Set.univ \ R) \ N z := by
      cases q
      · change (C (Sum.inl true) : Set V) = (Set.univ \ R) \ N u
        rw [hCr]
        ext x
        simp only [R, Set.mem_sdiff, Set.mem_univ,
          Set.mem_union, true_and, not_not]
        exact ⟨fun hx => ⟨Or.inr hx, fun hu' => Set.disjoint_left.mp hdj hu' hx⟩,
          fun h => h.1.resolve_left h.2⟩
      · change (C (Sum.inl false) : Set V) = (Set.univ \ R) \ N v
        rw [hCl]
        ext x
        simp only [R, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and, not_not]
        exact ⟨fun hx => ⟨Or.inl hx, Set.disjoint_left.mp hdj hx⟩,
          fun h => h.1.resolve_right h.2⟩
    have hcardz : a (Sum.inl q) = d z := by
      change a (Sum.inl q) = (N z).ncard
      rw [← hzC, Set.ncard_coe_finset]
    have hpt (x : V) (hx : x ∈ C (Sum.inr j)) :
        2*(#((C (Sum.inl (!q))).filter (G.Adj x))+
          (a (Sum.inl q)+a (Sum.inr (j+1))+a (Sum.inr (j-1)))) < n := by
      obtain ⟨hxR,hcx⟩ := (hgp x j).mp (mem_filter.mp hx).2
      have heq : (((C (Sum.inl (!q))).filter (G.Adj x)) : Set V) = (N x \ R) \ N z := by
        ext y
        rw [Finset.mem_coe, Finset.mem_filter]
        change (y ∈ (C (Sum.inl (!q)) : Set V) ∧ G.Adj x y) ↔ _
        rw [hout]
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, N, SimpleGraph.mem_neighborSet]
        exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩, fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
      have hh := root_cap ⟨x,hxR⟩ z hz
      rw [hcx] at hh
      rw [← heq, Set.ncard_coe_finset] at hh
      simpa only [hcardz, hap, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    let f (x : V) := #((C (Sum.inl (!q))).filter (G.Adj x))
    let B := a (Sum.inl q)+a (Sum.inr (j+1))+a (Sum.inr (j-1))
    have hh : (∑ x ∈ C (Sum.inr j), 2*(f x+B)) < ∑ _x ∈ C (Sum.inr j), n :=
      sum_lt_sum_of_nonempty (card_pos.mp (hpos j)) hpt
    rw [← mul_sum, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
    rw [hsym, Nat.mul_comm n]
    exact hh
  let l₀ := a (Sum.inl false)
  let r₀ := a (Sum.inl true)
  let s₀ (j : Fin 7) := a (Sum.inr j)
  let z₀ := b (Sum.inl false) (Sum.inl true)
  let L₀ (j : Fin 7) := b (Sum.inl false) (Sum.inr j)
  let R₀ (j : Fin 7) := b (Sum.inl true) (Sum.inr j)
  let nQ : ℚ := n
  have Np : 0 < nQ := by dsimp [nQ]; exact_mod_cast (show 0<n by omega)
  have N₂ : 0 < nQ^2 := by positivity
  let l : ℚ := l₀/nQ
  let r : ℚ := r₀/nQ
  let s (j : Fin 7) : ℚ := s₀ j/nQ
  let z : ℚ := z₀/nQ^2
  let L (j : Fin 7) : ℚ := L₀ j/nQ^2
  let B (j : Fin 7) : ℚ := R₀ j/nQ^2
  have hlp : 0 < l := by
    have hp : 0 < l₀ := by
      change 0 < a (Sum.inl false)
      rw [hal]
      clear * - hlo
      omega
    exact div_pos (by exact_mod_cast hp) Np
  have hrhi : r < (1/2 : ℚ) := by
    have hNat : 200*r₀ < 69*n := by simpa [r₀,har] using hdeg v
    have H : (200:ℚ)*(r₀ : ℚ) < 69*nQ := by dsimp [nQ]; exact_mod_cast hNat
    apply (div_lt_iff₀ Np).mpr
    linarith only [H,Np]
  have hlr' : l ≤ r := by
    apply div_le_div_of_nonneg_right _ Np.le
    exact_mod_cast (show l₀ ≤ r₀ by simpa [l₀,r₀,hal,har] using hdu)
  have hnroot : l+r = ((l₀ : ℚ)+(r₀ : ℚ))/nQ := (add_div _ _ _).symm
  have hrootMin : (1/2 : ℚ) < l+r := by
    rw [hnroot,lt_div_iff₀ Np]
    have H : nQ < 2*((l₀ : ℚ)+(r₀ : ℚ)) := by dsimp [nQ]; exact_mod_cast (show n<2*(l₀+r₀) by simpa [l₀,r₀,hal,har] using hsum)
    linarith only [H]
  have ha₀ : l₀+r₀+∑ j,s₀ j=n := by
    simpa only [Fintype.sum_sum_type,Fintype.sum_bool,Nat.add_comm (a (Sum.inl true)) (a (Sum.inl false)),
      l₀,r₀,s₀] using hasum
  have hsum : (∑ j,s j)=1-l-r := by
    simp only [s, ←Finset.sum_div]
    have H : (l₀ : ℚ)+(r₀ : ℚ)+(∑ j,(s₀ j : ℚ))=nQ := by dsimp [nQ]; exact_mod_cast ha₀
    dsimp [l,r]
    field_simp
    linarith only [H]
  have hps : ∀ j, 0<s j := fun j => div_pos (by exact_mod_cast hpos j) Np
  have hEeq : (∑ j,s j*s (j+1)) = ((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)/nQ^2 := by
    simp only [Nat.cast_sum, Nat.cast_mul, s, div_mul_div_comm, pow_two, Finset.sum_div]
  have htrips (j : Fin 7) : r+s j+s (j+2)+s (j+4) ≤ (1/2 : ℚ) := by
    have hnat : 2*(r₀+s₀ j+s₀ (j+2)+s₀ (j+4)) ≤ n := by
      simp only [r₀,har,s₀,hap]
      have ht := hshort j
      clear * - ht
      omega
    have hQ : 2*((r₀ : ℚ)+(s₀ j : ℚ)+(s₀ (j+2) : ℚ)+(s₀ (j+4) : ℚ)) ≤ nQ := by
      dsimp [nQ]
      exact_mod_cast hnat
    dsimp only [r,s]
    rw [← add_div,← add_div,← add_div,div_le_iff₀ Np]
    linarith only [hQ]
  have hLeft (j : Fin 7) : L j/s j+r+s (j+1)+s (j-1) ≤ (1/2 : ℚ) := by
    have hnat : 2*(L₀ j+s₀ j*(r₀+s₀ (j+1)+s₀ (j-1))) ≤ n*s₀ j :=
      Nat.le_of_lt (hrootcell j true)
    have hQ : 2*((L₀ j : ℚ)+(s₀ j : ℚ)*((r₀ : ℚ)+(s₀ (j+1) : ℚ)+(s₀ (j-1) : ℚ))) ≤
        nQ*(s₀ j : ℚ) := by dsimp [nQ]; exact_mod_cast hnat
    have hj : (0 : ℚ)<(s₀ j : ℚ) := by exact_mod_cast hpos j
    have hA : (L₀ j : ℚ)/(s₀ j : ℚ)+(r₀ : ℚ)+(s₀ (j+1) : ℚ)+(s₀ (j-1) : ℚ) ≤ nQ/2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℚ)<2)).mpr
      have H : (L₀ j : ℚ)/(s₀ j : ℚ)*(s₀ j : ℚ)=L₀ j :=
        div_mul_cancel₀ _ hj.ne'
      apply le_of_mul_le_mul_right _ hj
      nlinarith only [hQ, H]
    have hscale : L j/s j = ((L₀ j : ℚ)/(s₀ j : ℚ))/nQ := by
      dsimp [L,s]
      field_simp [Np.ne',hj.ne']
    rw [hscale]
    dsimp only [r,s]
    rw [← add_div,← add_div,← add_div,div_le_iff₀ Np]
    linarith only [hA]
  have hsymmetric (x y : Bool ⊕ Fin 7) : b x y=b y x := hsym x y
  have hcycle' (u v : Fin 7) : b (Sum.inr u) (Sum.inr v) =
      if u+1=v∨v+1=u then s₀ u*s₀ v else 0 := by simpa only [s₀,hap] using hres u v
  have hll := hins u _ hCl
  have hrr := hins v _ hCr
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let w' : Bool ⊕ Fin 7 → ℚ := Sum.elim (fun j => if j then v else u) w
      (∑ x,∑ y,(b x y : ℚ)*w' x*w' y) =
        2*((z₀ : ℚ)*u*v + (∑ j,(L₀ j : ℚ)*w j)*u +
          (∑ j,(R₀ j : ℚ)*w j)*v + ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    clear * - hll hrr hsymmetric hcycle'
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
  have hedges : z + (∑ j,L j)+(∑ j,B j)+(∑ j,s j*s (j+1)) ≤ 1/9 := by
    have Hsum : (∑ j : Bool ⊕ Fin 7,∑ k : Bool ⊕ Fin 7,(b j k : ℚ)) = 2*(e : ℚ) := by exact_mod_cast hbsum
    have He : (9:ℚ)*(e:ℚ) ≤ nQ^2 := by dsimp [nQ]; exact_mod_cast hehi
    have Hquad := qform 1 1 (fun _ => 1)
    dsimp only at Hquad
    have hconst (j : Bool ⊕ Fin 7) :
        Sum.elim (fun q : Bool => if q then (1 : ℚ) else 1) (fun _ => 1) j = 1 := by
      cases j <;> simp
    simp only [hconst,mul_one] at Hquad
    rw [Hsum] at Hquad
    simp only [z,L,B,hEeq,← Finset.sum_div,Nat.cast_sum,Nat.cast_mul,←add_div]
    rw [div_le_iff₀ N₂]
    linarith only [He,Hquad]
  have hBpos (j : Fin 7) : 0 ≤ B j := div_nonneg (Nat.cast_nonneg _) N₂.le
  exfalso
  refine certificate l r z s L B hlp hlr' hrhi hrootMin hsum hps htrips hLeft hBpos hedges ?_
  intro ua vb w ha hb hw hmass
  let w' : Bool ⊕ Fin 7 → ℚ := Sum.elim (fun j => if j then vb else ua) w
  have hbox (i : Bool ⊕ Fin 7) : 0 ≤ w' i ∧ w' i ≤ 1 := by
    cases i with
    | inl j => cases j <;> assumption
    | inr j => exact hw j
  have hhalf : (↑(n/2) : ℚ) ≤ nQ/2 := by
    have h : 2*((n/2 : ℕ) : ℚ) ≤ nQ := by dsimp [nQ]; exact_mod_cast Nat.mul_div_le n 2
    linarith only [h]
  have hm' : (↑(n/2) : ℚ)/nQ ≤ l*ua+r*vb+∑ i,s i*w i :=
    ((div_le_iff₀ Np).mpr (by linarith only [hhalf])).trans hmass
  simp only [s,l,r,div_mul_eq_mul_div,←Finset.sum_div,←add_div] at hm'
  rw [div_le_div_iff_of_pos_right Np] at hm'
  have hMass : (↑(n/2) : ℚ) ≤ ∑ x,w' (g x) := by
    rw [part_weight_mass]
    change (↑(n/2) : ℚ) ≤ ∑ i,(a i : ℚ)*w' i
    simp only [Fintype.sum_sum_type,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,if_false,if_true,w']
    rw [add_comm ((a (Sum.inl true) : ℚ)*vb) ((a (Sum.inl false) : ℚ)*ua)]
    exact hm'
  have hh := hcut (w' ∘ g) (fun x => hbox (g x)) hMass
  change nQ^2 < 25*(∑ x,∑ y,if G.Adj x y then w' (g x)*w' (g y) else 0) at hh
  rw [part_weight_quad] at hh
  change nQ^2 < 25*(∑ i,∑ j,(b i j : ℚ)*w' i*w' j) at hh
  rw [qform ua vb w] at hh
  have cyc (j : Fin 7) : s j*s (j+1)*w j*w (j+1) =
      ((s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/nQ^2 := by
    dsimp [s]
    field_simp
  simp only [z,L,B,cyc,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
  rw [lt_div_iff₀ N₂]
  linarith only [hh]
