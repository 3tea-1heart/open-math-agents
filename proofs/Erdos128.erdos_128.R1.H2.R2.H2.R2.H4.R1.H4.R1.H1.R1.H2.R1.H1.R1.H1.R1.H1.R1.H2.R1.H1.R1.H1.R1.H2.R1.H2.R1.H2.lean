import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Clear the positive denominators in the two scalar cut inequalities.
For each energy band, divide the feasible region in `(l, S)` into triangles.
On each triangle, the displayed polynomial has nonnegative coefficients in
barycentric coordinates. It contradicts one cut or a combination of both.
-/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
  intro l r h E j
  dsimp only
  intro hband hl hlr hrlo hrhi hsumlo hsumhi hh hrh hSh bad eLo eHi hk
  let S : ℚ := 1 - l - r
  change S < h at hSh
  have hslo : (3/8 : ℚ) ≤ S := by dsimp [S]; linarith only [hsumhi]
  have hshi : S ≤ 1/2 := by dsimp [S]; linarith only [hsumlo]
  have hrl : r = 1-l-S := by dsimp [S]; ring
  have hs : 0 < S := by linarith only [hslo]
  have hL : 0 < l := by linarith only [hl]
  have hh₁ : h ≤ 1/2 := hh.trans_le (min_le_left _ _)
  have hh₂ : h ≤ 2*l := hh.trans_le (min_le_right _ _)
  let p := h-l
  let q := h-r
  let g := h-S
  have hq : 0 < q := sub_pos.mpr hrh
  have hqp : q ≤ p := by dsimp [q,p]; linarith only [hlr]
  have hp : 0 < p := hq.trans_le hqp
  have hg : 0 ≤ g := (sub_pos.mpr hSh).le
  have hlg : 0 ≤ l-g := by dsimp [g]; linarith only [hslo,hl,hh₁]
  have hpS : p ≤ (5/8 : ℚ)*S := by
    dsimp only [p,S]
    by_cases hquarter : l ≤ 1/4
    · linarith only [hh₂, hrhi, hquarter]
    · linarith only [hh₁, hrhi, hquarter]
  let A := (1/50 : ℚ)*S*q + (1/50)*(S+l)*p - (1/9)*p*q
  let C (a : ℚ) := (4*a-1)*S*p+(1-2*a)*S^2-2*a*(p+q)*p
  let V := (1/50 : ℚ)*l*q - g*((1/9)*q-(1/50)*(l+S))
  let D (a : ℚ) := l*S-g*(S-2*a*q)
  -- These polynomials are the two cut inequalities with positive denominators cleared.
  have exclude (a e₀ e₁ : ℚ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 29/100)
      (elo : e₀*S^2 ≤ E) (ehi : E ≤ e₁*S^2)
      (H : (1/50 : ℚ)/(p/S) + (1/50)/(q/S) + (1/50)*l/q
          + (1-(2-4*a+(2*a-1)/(p/S)+2*a*(p/S))-2*a*(q/S))*E < 1/9 ∧
        (1/50 : ℚ)-(g/l)*(1/9-(1/50)*l/q-(1/50)/(q/S)) < (1-(g/l)*(1-2*a*(q/S)))*E)
      (cert : 0 ≤ A+q*C a*e₀*S ∨ 0 ≤ V-q*D a*e₁*S ∨ 0 ≤ A*D a+C a*V) : False := by
    have hC : 0 ≤ C a := by
      have b₁ : 0 ≤ 1-2*a+(3/2*a-1)*(5/8) := by linarith only [ha₁]
      have b₂ : 0 ≤ 1-3/2*a := by linarith only [ha₁]
      have b₃ : 0 ≤ (5/8 : ℚ)*S-p := sub_nonneg.mpr hpS
      have b₄ : 0 ≤ (5/4 : ℚ)*S-(p+q) := by linarith only [hpS,hqp]
      calc
        C a = (1-2*a+(3/2*a-1)*(5/8))*S^2 +
            (1-3/2*a)*S*((5/8)*S-p) + 2*a*((5/4)*S-(p+q))*p := by dsimp only [C]; ring
        _ ≥ 0 := add_nonneg (add_nonneg (mul_nonneg b₁ (sq_nonneg S))
          (mul_nonneg (mul_nonneg b₂ hs.le) b₃)) (by positivity)
    have hD : 0 ≤ D a := by
      calc
        D a = (l-g)*S+2*a*q*g := by dsimp only [D]; ring
        _ ≥ 0 := add_nonneg (mul_nonneg hlg hs.le) (by positivity)
    have cutA : S*A+q*C a*E < 0 := calc
      _ = ((1/50)/(p/S)+(1/50)/(q/S)+(1/50)*l/q
          + (1-(2-4*a+(2*a-1)/(p/S)+2*a*(p/S))-2*a*(q/S))*E-1/9)*(S*p*q) := by
            dsimp only [A,C]
            field_simp [hs.ne',hp.ne',hq.ne']
            <;> ring
      _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr H.1) (by positivity)
    have cutB : S*V-q*D a*E < 0 := calc
      _ = ((1/50)-(g/l)*(1/9-(1/50)*l/q-(1/50)/(q/S))
          -(1-(g/l)*(1-2*a*(q/S)))*E)*(l*S*q) := by
            dsimp only [V,D]
            field_simp [hs.ne',hL.ne',hq.ne']
            <;> ring
      _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr H.2) (by positivity)
    rcases cert with hA | hV | hAV
    · have b := mul_nonneg hs.le hA
      have c := mul_nonneg (mul_nonneg hq.le hC) (sub_nonneg.mpr elo)
      refine (not_lt_of_ge ?_) cutA
      calc
        S*A+q*C a*E = S*(A+q*C a*e₀*S)+q*C a*(E-e₀*S^2) := by ring
        _ ≥ 0 := add_nonneg b c
    · have b := mul_nonneg hs.le hV
      have c := mul_nonneg (mul_nonneg hq.le hD) (sub_nonneg.mpr ehi)
      refine (not_lt_of_ge ?_) cutB
      calc
        S*V-q*D a*E = S*(V-q*D a*e₁*S)+q*D a*(e₁*S^2-E) := by ring
        _ ≥ 0 := add_nonneg b c
    · have dpos : 0 < D a := by
        have hlg' : 0 < l-g := by dsimp [g]; linarith only [hslo,hl,hh₁]
        calc
          D a = (l-g)*S+2*a*q*g := by dsimp only [D]; ring
          _ > 0 := add_pos_of_pos_of_nonneg (mul_pos hlg' hs) (by positivity)
      have b := mul_nonneg hs.le hAV
      have c := mul_neg_of_pos_of_neg dpos cutA
      have d := mul_nonpos_of_nonneg_of_nonpos hC cutB.le
      refine (not_lt_of_ge b) ?_
      calc
        S*(A*D a+C a*V) = D a*(S*A+q*C a*E)+C a*(S*V-q*D a*E) := by ring
        _ < 0 := add_neg_of_neg_of_nonpos c d
  have cuts := bad (p/S) (q/S) (g/l) ((1/50)*l/q) le_rfl le_rfl le_rfl le_rfl
  clear bad
  fin_cases j
  · norm_num at hband
  · norm_num at hband
  ·
    have hk' : 0*S ≤ l := by exact hk
    refine exclude (1/5) (11/200) (17/200) (by norm_num) (by norm_num) eLo eHi cuts ?_
    by_cases hquarter : l ≤ 1/4
    ·
      have hcase : h = 2*l := hh.trans (min_eq_right (by linarith only [hquarter]))
      by_cases hx0 : 0 ≤ (119/2600)*l - (1/52)*S - (1/416)
      ·
        right; right
        let u : ℚ := -52*l + 13
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := (476/13)*l - (200/13)*S - (25/13)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := (200/13)*l + (200/13)*S - (131/13)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (26600829559/228488000000000)*u^4 +
              (5062202059/13182000000000)*u^3*w +
              (430112909/1014000000000)*u^2*w^2 +
              (1862761/11700000000)*u*w^3 +
              (1441/562500000)*w^4 +
              (5057414471/13182000000000)*u^3*v +
              (870357277/1014000000000)*u^2*v*w +
              (11623337/23400000000)*u*v*w^2 +
              (9337/500000000)*v*w^3 +
              (899009953/2028000000000)*u^2*v^2 +
              (5190751/9360000000)*u*v^2*w +
              (1307507/18000000000)*v^2*w^2 +
              (9644027/46800000000)*u*v^3 +
              (511339/6000000000)*v^3*w +
              (2151803/72000000000)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        by_cases hx1 : 0 ≤ (29/520)*l - (3/325)*S - (291/32500)
        ·
          right; right
          let u : ℚ := -(200/13)*l - (200/13)*S + (144/13)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (14500/169)*l - (2400/169)*S - (2328/169)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(11900/169)*l + (5000/169)*S + (625/169)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (26600829559/228488000000000)*u^4 +
                (140611152029/329550000000000)*u^3*w +
                (303375431/528125000000)*u^2*w^2 +
                (859903/2539062500)*u*w^3 +
                (732/9765625)*w^4 +
                (5062202059/13182000000000)*u^3*v +
                (4229601171/4225000000000)*u^2*v*w +
                (25612207/30468750000)*u*v*w^2 +
                (22347/97656250)*v*w^3 +
                (430112909/1014000000000)*u^2*v^2 +
                (482973143/731250000000)*u*v^2*w +
                (91653/390625000)*v^2*w^2 +
                (1862761/11700000000)*u*v^3 +
                (292943/3515625000)*v^3*w +
                (1441/562500000)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
        ·
          left
          let u : ℚ := (5200/97)*l - (2600/97)*S
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (325/3)*l - 25
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(47125/291)*l + (2600/97)*S + 26
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (53781659875673/45697600000000000)*u^4 +
                (3034418820941/685464000000000)*u^3*w +
                (1790424327/285610000000)*u^2*w^2 +
                (1416167/357012500)*u*w^3 +
                (4061/4284150)*w^4 +
                (78651449167/20280000000000)*u^3*v +
                (72079065439/6591000000000)*u^2*v*w +
                (170480231/16477500000)*u*v*w^2 +
                (67783/20596875)*v*w^3 +
                (29445354461/6337500000000)*u^2*v^2 +
                (277324981/31687500000)*u*v^2*w +
                (55004/13203125)*v^2*w^2 +
                (9035387/3808593750)*u*v^3 +
                (171452/76171875)*v^3*w +
                (12536/29296875)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
    ·
      have hcase : h = 1/2 := hh.trans (min_eq_left (by linarith only [hquarter]))
      by_cases hx0 : 0 ≤ -(3/100)*l - (1/16)*S + (21/640)
      ·
        left
        let u : ℚ := (100/3)*S - (25/2)
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := -(400/13)*l - (2500/39)*S + (875/26)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := (400/13)*l + (400/13)*S - (262/13)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (5111820937/14400000000000)*u^4 +
              (658270043/576000000000)*u^3*w +
              (134782669/92160000000)*u^2*w^2 +
              (187573/204800000)*u*w^3 +
              (3953/16384000)*w^4 +
              (2576432303/1800000000000)*u^3*v +
              (45124789/12800000000)*u^2*v*w +
              (142123999/46080000000)*u*v*w^2 +
              (202707/204800000)*v*w^3 +
              (5195620777/2400000000000)*u^2*v^2 +
              (695805079/192000000000)*u*v^2*w +
              (149561557/92160000000)*v^2*w^2 +
              (104801789/72000000000)*u*v^3 +
              (28602791/23040000000)*v^3*w +
              (8458033/23040000000)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        by_cases hx1 : 0 ≤ (7/200)*l - (3/100)*S + (17/5000)
        ·
          left
          let u : ℚ := -(400/19)*l - (200/19)*S + (200/19)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (2800/247)*l - (2400/247)*S + (272/247)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := (2400/247)*l + (5000/247)*S - (2625/247)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (5111820937/14400000000000)*u^4 +
                (1493291491/1800000000000)*u^3*w +
                (187425647/300000000000)*u^2*w^2 +
                (10428901/56250000000)*u*w^3 +
                (498377/14062500000)*w^4 +
                (658270043/576000000000)*u^3*v +
                (304509893/144000000000)*u^2*v*w +
                (23977919/18000000000)*u*v*w^2 +
                (205273/562500000)*v*w^3 +
                (134782669/92160000000)*u^2*v^2 +
                (3966389/1920000000)*u*v^2*w +
                (625429/720000000)*v^2*w^2 +
                (187573/204800000)*u*v^3 +
                (29963/38400000)*v^3*w +
                (3953/16384000)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
        ·
          right; right
          let u : ℚ := -(200/13)*l - (200/13)*S + (144/13)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (100/3)*l - (25/3)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(700/39)*l + (200/13)*S - (68/39)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (2151803/72000000000)*u^4 +
                (511339/6000000000)*u^3*w +
                (1307507/18000000000)*u^2*w^2 +
                (9337/500000000)*u*w^3 +
                (1441/562500000)*w^4 +
                (1013719/12000000000)*u^3*v +
                (2682709/18000000000)*u^2*v*w +
                (50341/750000000)*u*v*w^2 +
                (9163/562500000)*v*w^3 +
                (687601/9000000000)*u^2*v^2 +
                (117331/1500000000)*u*v^2*w +
                (6281/187500000)*v^2*w^2 +
                (2233/75000000)*u*v^3 +
                (15961/562500000)*v^3*w +
                (121/14062500)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
  ·
    have hk' : 0*S ≤ l := by exact hk
    refine exclude (6/25) (17/200) (1/10) (by norm_num) (by norm_num) eLo eHi cuts ?_
    by_cases hquarter : l ≤ 1/4
    ·
      have hcase : h = 2*l := hh.trans (min_eq_right (by linarith only [hquarter]))
      by_cases hx0 : 0 ≤ (119/2600)*l - (1/52)*S - (1/416)
      ·
        left
        let u : ℚ := -52*l + 13
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := (476/13)*l - (200/13)*S - (25/13)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := (200/13)*l + (200/13)*S - (131/13)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (283061817918901/228488000000000000)*u^4 +
              (50293272920669/13182000000000000)*u^3*w +
              (11994013067929/3042000000000000)*u^2*w^2 +
              (40828349791/29250000000000)*u*w^3 +
              (33137821/1125000000000)*w^4 +
              (9311460942201/2197000000000000)*u^3*v +
              (3017202432363/338000000000000)*u^2*v*w +
              (582672309133/117000000000000)*u*v*w^2 +
              (655705807/2250000000000)*v*w^3 +
              (31383259625983/6084000000000000)*u^2*v^2 +
              (1440583951609/234000000000000)*u*v^2*w +
              (1819135049/2000000000000)*v^2*w^2 +
              (299287823711/117000000000000)*u*v^3 +
              (18826793581/18000000000000)*v^3*w +
              (28736885669/72000000000000)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        by_cases hx1 : 0 ≤ (29/520)*l - (3/325)*S - (291/32500)
        ·
          left
          let u : ℚ := -(200/13)*l - (200/13)*S + (144/13)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (14500/169)*l - (2400/169)*S - (2328/169)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(11900/169)*l + (5000/169)*S + (625/169)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (283061817918901/228488000000000000)*u^4 +
                (5520893293127/1318200000000000)*u^3*w +
                (165391697647/31687500000000)*u^2*w^2 +
                (432461057/152343750000)*u*w^3 +
                (83362/146484375)*w^4 +
                (50293272920669/13182000000000000)*u^3*v +
                (87415928137/9506250000000)*u^2*v*w +
                (1631914573/228515625000)*u*v*w^2 +
                (31139729/17578125000)*v*w^3 +
                (11994013067929/3042000000000000)*u^2*v^2 +
                (11111851991/1950000000000)*u*v^2*w +
                (262277641/140625000000)*v^2*w^2 +
                (40828349791/29250000000000)*u*v^3 +
                (77863477/112500000000)*v^3*w +
                (33137821/1125000000000)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
        ·
          left
          let u : ℚ := (5200/97)*l - (2600/97)*S
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (325/3)*l - 25
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(47125/291)*l + (2600/97)*S + 26
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (283061817918901/228488000000000000)*u^4 +
                (16151674005817/3427320000000000)*u^3*w +
                (19313733243/2856100000000)*u^2*w^2 +
                (1938901/446265625)*u*w^3 +
                (22627/21420750)*w^4 +
                (5520893293127/1318200000000000)*u^3*v +
                (395567446013/32955000000000)*u^2*v*w +
                (238297213/20596875000)*u*v*w^2 +
                (773977/205968750)*v*w^3 +
                (165391697647/31687500000000)*u^2*v^2 +
                (398617013/39609375000)*u*v^2*w +
                (649031/132031250)*v^2*w^2 +
                (432461057/152343750000)*u*v^3 +
                (1060084/380859375)*v^3*w +
                (83362/146484375)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
    ·
      have hcase : h = 1/2 := hh.trans (min_eq_left (by linarith only [hquarter]))
      by_cases hx0 : 0 ≤ -(3/100)*l - (1/16)*S + (21/640)
      ·
        left
        let u : ℚ := (100/3)*S - (25/2)
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := -(400/13)*l - (2500/39)*S + (875/26)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := (400/13)*l + (400/13)*S - (262/13)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (28736885669/72000000000000)*u^4 +
              (3834268591/2880000000000)*u^3*w +
              (812229593/460800000000)*u^2*w^2 +
              (1154081/1024000000)*u*w^3 +
              (24301/81920000)*w^4 +
              (14412204211/9000000000000)*u^3*v +
              (260418593/64000000000)*u^2*v*w +
              (843356963/230400000000)*u*v*w^2 +
              (1220679/1024000000)*v*w^3 +
              (28923399749/12000000000000)*u^2*v^2 +
              (3980508923/960000000000)*u*v^2*w +
              (875128769/460800000000)*v^2*w^2 +
              (580677193/360000000000)*u*v^3 +
              (162278347/115200000000)*v^3*w +
              (46649261/115200000000)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        by_cases hx1 : 0 ≤ (7/200)*l - (3/100)*S + (17/5000)
        ·
          left
          let u : ℚ := -(400/19)*l - (200/19)*S + (200/19)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (2800/247)*l - (2400/247)*S + (272/247)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := (2400/247)*l + (5000/247)*S - (2625/247)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (28736885669/72000000000000)*u^4 +
                (9457158167/9000000000000)*u^3*w +
                (1556989939/1500000000000)*u^2*w^2 +
                (148072337/281250000000)*u*w^3 +
                (9870949/70312500000)*w^4 +
                (3834268591/2880000000000)*u^3*v +
                (2029709041/720000000000)*u^2*v*w +
                (198376003/90000000000)*u*v*w^2 +
                (2032601/2812500000)*v*w^3 +
                (812229593/460800000000)*u^2*v^2 +
                (26967073/9600000000)*u*v^2*w +
                (4773713/3600000000)*v^2*w^2 +
                (1154081/1024000000)*u*v^3 +
                (199711/192000000)*v^3*w +
                (24301/81920000)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
        ·
          left
          let u : ℚ := -(200/13)*l - (200/13)*S + (144/13)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (100/3)*l - (25/3)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(700/39)*l + (200/13)*S - (68/39)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (28736885669/72000000000000)*u^4 +
                (18826793581/18000000000000)*u^3*w +
                (1819135049/2000000000000)*u^2*w^2 +
                (655705807/2250000000000)*u*w^3 +
                (33137821/1125000000000)*w^4 +
                (9457158167/9000000000000)*u^3*v +
                (1459953827/750000000000)*u^2*v*w +
                (829962023/750000000000)*u*v*w^2 +
                (127591313/562500000000)*v*w^3 +
                (1556989939/1500000000000)*u^2*v^2 +
                (167708831/125000000000)*u*v^2*w +
                (189628991/375000000000)*v^2*w^2 +
                (148072337/281250000000)*u*v^3 +
                (63097169/140625000000)*v^3*w +
                (9870949/70312500000)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
  ·
    have hk' : (13/20)*S ≤ l := by exact hk
    refine exclude (11/40) (11/200) (13/200) (by norm_num) (by norm_num) eLo eHi cuts ?_
    by_cases hquarter : l ≤ 1/4
    ·
      have hcase : h = 2*l := hh.trans (min_eq_right (by linarith only [hquarter]))
      exfalso
      linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk']
    ·
      have hcase : h = 1/2 := hh.trans (min_eq_left (by linarith only [hquarter]))
      by_cases hx0 : 0 ≤ (11/184)*l - (3/1150)*S - (29/1840)
      ·
        right; right
        let u : ℚ := -(400/13)*l - (200/13)*S + (200/13)
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := (400/13)*l - (192/143)*S - (1160/143)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := (184/11)*S - (69/11)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (7720457/288000000000)*u^4 +
              (14245301/184000000000)*u^3*w +
              (51273799/761760000000)*u^2*w^2 +
              (15881/973360000)*u*w^3 +
              (139/402971040)*w^4 +
              (52840339/576000000000)*u^3*v +
              (50054777/264960000000)*u^2*v*w +
              (3258947/30470400000)*u*v*w^2 +
              (6181/350409600)*v*w^3 +
              (1798843/15360000000)*u^2*v^2 +
              (280253/1766400000)*u*v^2*w +
              (27399/541696000)*v^2*w^2 +
              (27749/409600000)*u*v^3 +
              (9189/188416000)*v^3*w +
              (51/3276800)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        right; right
        let u : ℚ := (800/29)*l - (520/29)*S
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := (4600/287)*l + (4600/287)*S - (3013/287)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := -(363000/8323)*l + (15840/8323)*S + (3300/287)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (7720457/288000000000)*u^4 +
              (1018862089/9504000000000)*u^3*w +
              (509311927/3168000000000)*u^2*w^2 +
              (339461873/3168000000000)*u*w^3 +
              (127268423/4752000000000)*w^4 +
              (14245301/184000000000)*u^3*v +
              (24805595747/109296000000000)*u^2*v*w +
              (3028258139/13662000000000)*u*v*w^2 +
              (7882178159/109296000000000)*v*w^3 +
              (51273799/761760000000)*u^2*v^2 +
              (2914223/23760000000)*u*v^2*w +
              (1391212567/25138080000000)*v^2*w^2 +
              (15881/973360000)*u*v^3 +
              (714983/72271980000)*v^3*w +
              (139/402971040)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
  ·
    have hk' : (13/20)*S ≤ l := by exact hk
    refine exclude (29/100) (13/200) (1/10) (by norm_num) (by norm_num) eLo eHi cuts ?_
    by_cases hquarter : l ≤ 1/4
    ·
      have hcase : h = 2*l := hh.trans (min_eq_right (by linarith only [hquarter]))
      exfalso
      linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk']
    ·
      have hcase : h = 1/2 := hh.trans (min_eq_left (by linarith only [hquarter]))
      by_cases hx0 : 0 ≤ (11/184)*l - (3/1150)*S - (29/1840)
      ·
        left
        let u : ℚ := -(400/13)*l - (200/13)*S + (200/13)
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := (400/13)*l - (192/143)*S - (1160/143)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := (184/11)*S - (69/11)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (80143393/230400000000)*u^4 +
              (60175997/66240000000)*u^3*w +
              (3903691/5078400000)*u^2*w^2 +
              (459997/2190060000)*u*w^3 +
              (59/25185690)*w^4 +
              (266419511/230400000000)*u^3*v +
              (301983319/132480000000)*u^2*v*w +
              (413377/304704000)*u*v*w^2 +
              (42149/175204800)*v*w^3 +
              (1366020997/921600000000)*u^2*v^2 +
              (1198467/588800000)*u*v^2*w +
              (10507/15235200)*v^2*w^2 +
              (1816227/2048000000)*u*v^3 +
              (23473/35328000)*v^3*w +
              (34913/163840000)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        left
        let u : ℚ := (800/29)*l - (520/29)*S
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := (4600/287)*l + (4600/287)*S - (3013/287)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := -(363000/8323)*l + (15840/8323)*S + (3300/287)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (80143393/230400000000)*u^4 +
              (26225862089/19008000000000)*u^3*w +
              (1430462885713/696960000000000)*u^2*w^2 +
              (118226999617/87120000000000)*u*w^3 +
              (43975179499/130680000000000)*w^4 +
              (60175997/66240000000)*u^3*v +
              (28453681231/10929600000000)*u^2*v*w +
              (149214722081/60112800000000)*u*v*w^2 +
              (11832298147/15028200000000)*v*w^3 +
              (3903691/5078400000)*u^2*v^2 +
              (83675617/62845200000)*u*v^2*w +
              (778944673/1382594400000)*v^2*w^2 +
              (459997/2190060000)*u*v^3 +
              (8293561/72271980000)*v^3*w +
              (59/25185690)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
