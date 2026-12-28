import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Clear the positive denominators in the two scalar cut inequalities.
For each energy band, divide the feasible region in `(l, S)` into triangles.
On each triangle, the displayed polynomial has nonnegative coefficients in
barycentric coordinates. It contradicts one cut or a combination of both.
-/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1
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
  ·
    have hk' : 0*S ≤ l := by exact hk
    refine exclude (29/100) 0 (11/200) (by norm_num) (by norm_num) eLo eHi cuts ?_
    by_cases hquarter : l ≤ 1/4
    ·
      have hcase : h = 2*l := hh.trans (min_eq_right (by linarith only [hquarter]))
      by_cases hx0 : 0 ≤ (119/2600)*l - (1/52)*S - (1/416)
      ·
        right; left
        let u : ℚ := -52*l + 13
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let v : ℚ := (476/13)*l - (200/13)*S - (25/13)
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        let w : ℚ := (200/13)*l + (200/13)*S - (131/13)
        have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0]
        calc
          _ = (429771371176267/1370928000000000000)*u^4 +
              (43751540854049/39546000000000000)*u^3*w +
              (8937883611731/6084000000000000)*u^2*w^2 +
              (50619298499/58500000000000)*u*w^3 +
              (141645773/750000000000)*w^4 +
              (102955382426927/79092000000000000)*u^3*v +
              (4536688895347/1521000000000000)*u^2*v*w +
              (165600962929/78000000000000)*u*v*w^2 +
              (1953236423/4500000000000)*v*w^3 +
              (2436625352293/1352000000000000)*u^2*v^2 +
              (514057489813/234000000000000)*u*v^2*w +
              (15334660099/36000000000000)*v^2*w^2 +
              (148370206811/156000000000000)*u*v^3 +
              (358140187/1125000000000)*v^3*w +
              (19751502341/144000000000000)*v^4 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        by_cases hx1 : 0 ≤ (29/520)*l - (3/325)*S - (291/32500)
        ·
          right; left
          let u : ℚ := -(200/13)*l - (200/13)*S + (144/13)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (14500/169)*l - (2400/169)*S - (2328/169)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(11900/169)*l + (5000/169)*S + (625/169)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (429771371176267/1370928000000000000)*u^4 +
                (5346177961703/4943250000000000)*u^3*w +
                (120459553151/76050000000000)*u^2*w^2 +
                (8540099/7312500000)*u*w^3 +
                (687/1953125)*w^4 +
                (43751540854049/39546000000000000)*u^3*v +
                (197289834647/63375000000000)*u^2*v*w +
                (2429197787/731250000000)*u*v*w^2 +
                (122357/93750000)*v*w^3 +
                (8937883611731/6084000000000000)*u^2*v^2 +
                (22081544509/7312500000000)*u*v^2*w +
                (65408567/37500000000)*v^2*w^2 +
                (50619298499/58500000000000)*u*v^3 +
                (45922787/46875000000)*v^3*w +
                (141645773/750000000000)*v^4 := by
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
            _ = (346009/338000000)*u^2 +
                (8449/5070000)*u*w +
                (17/25350)*w^2 +
                (10207/9750000)*u*v +
                (6/8125)*v*w +
                (2/46875)*v^2 := by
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
          _ = (4049/18000000)*u^2 +
              (11/80000)*u*w +
              (1/12800)*w^2 +
              (173/360000)*u*v +
              (19/80000)*v*w +
              (4601/18000000)*v^2 := by
              dsimp only [A, C, V, D, p, q, g, u, v, w]
              rw [hcase, hrl] <;> ring
          _ ≥ 0 := by positivity
      ·
        by_cases hx1 : 0 ≤ (7/200)*l - (3/100)*S + (17/5000)
        ·
          by_cases hx2 : 0 ≤ -(1/400)*l + (37/800)*S - (2897/160000)
          ·
            by_cases hx3 : 0 ≤ (27/800)*l - (11/1600)*S - (257/40000)
            ·
              by_cases hx4 : 0 ≤ -(7/400)*l + (3/200)*S - (841/640000)
              ·
                right; left
                let u : ℚ := -(800/19)*l - (400/19)*S + (400/19)
                have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3, hx4]
                let v : ℚ := (21600/247)*l - (4400/247)*S - (4112/247)
                have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3, hx4]
                let w : ℚ := -(11200/247)*l + (9600/247)*S - (841/247)
                have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3, hx4]
                calc
                  _ = (4248499763/78643200000000)*u^4 +
                      (3490774547/24576000000000)*u^3*w +
                      (6322653137/32000000000000)*u^2*w^2 +
                      (548455241/3000000000000)*u*w^3 +
                      (6863399/93750000000)*w^4 +
                      (20833251569/147456000000000)*u^3*v +
                      (3064315489709/9216000000000000)*u^2*v*w +
                      (61565703403/144000000000000)*u*v*w^2 +
                      (2105034937/9000000000000)*v*w^3 +
                      (10550889840827/73728000000000000)*u^2*v^2 +
                      (990380298073/3072000000000000)*u*v^2*w +
                      (77750982757/288000000000000)*v^2*w^2 +
                      (1432594970047/18432000000000000)*u*v^3 +
                      (1208753506387/9216000000000000)*v^3*w +
                      (1075064251787/49152000000000000)*v^4 := by
                      dsimp only [A, C, V, D, p, q, g, u, v, w]
                      rw [hcase, hrl] <;> ring
                  _ ≥ 0 := by positivity
              ·
                right; right
                let u : ℚ := -(800/19)*l - (400/19)*S + (400/19)
                have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3, hx4]
                let v : ℚ := (11200/247)*l - (9600/247)*S + (841/247)
                have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3, hx4]
                let w : ℚ := -(800/247)*l + (14800/247)*S - (5794/247)
                have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3, hx4]
                calc
                  _ = (6539194837/491520000000000)*u^4 +
                      (1843172647/49152000000000)*u^3*w +
                      (875887843/24576000000000)*u^2*w^2 +
                      (1088296559/81920000000000)*u*w^3 +
                      (306111237/163840000000000)*w^4 +
                      (15766651463/368640000000000)*u^3*v +
                      (16117722463/184320000000000)*u^2*v*w +
                      (6830961893/122880000000000)*u*v*w^2 +
                      (62813649/5120000000000)*v*w^3 +
                      (791509811/15360000000000)*u^2*v^2 +
                      (13073549609/184320000000000)*u*v^2*w +
                      (522144713/20480000000000)*v^2*w^2 +
                      (35161219/1228800000000)*u*v^3 +
                      (99741493/4608000000000)*v^3*w +
                      (603674249/92160000000000)*v^4 := by
                      dsimp only [A, C, V, D, p, q, g, u, v, w]
                      rw [hcase, hrl] <;> ring
                  _ ≥ 0 := by positivity
            ·
              right; left
              let u : ℚ := -(10800/247)*l + (2200/247)*S + (2056/247)
              have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3]
              let v : ℚ := (11200/247)*l - (9600/247)*S + (1088/247)
              have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3]
              let w : ℚ := -(400/247)*l + (7400/247)*S - (2897/247)
              have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2, hx3]
              calc
                _ = (19751502341/144000000000000)*u^4 +
                    (11255834951/36000000000000)*u^3*w +
                    (2635734313/9000000000000)*u^2*w^2 +
                    (429051697/2250000000000)*u*w^3 +
                    (6863399/93750000000)*w^4 +
                    (87917969969/192000000000000)*u^3*v +
                    (21686441807/28800000000000)*u^2*v*w +
                    (17413476091/36000000000000)*u*v*w^2 +
                    (548455241/3000000000000)*v*w^3 +
                    (1715315893963/3072000000000000)*u^2*v^2 +
                    (1341864989561/2304000000000000)*u*v^2*w +
                    (6322653137/32000000000000)*v^2*w^2 +
                    (43005640589/147456000000000)*u*v^3 +
                    (3490774547/24576000000000)*v^3*w +
                    (4248499763/78643200000000)*v^4 := by
                    dsimp only [A, C, V, D, p, q, g, u, v, w]
                    rw [hcase, hrl] <;> ring
                _ ≥ 0 := by positivity
          ·
            right; right
            let u : ℚ := -(400/19)*l - (200/19)*S + (200/19)
            have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2]
            let v : ℚ := (400/247)*l - (7400/247)*S + (2897/247)
            have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2]
            let w : ℚ := (4800/247)*l + (10000/247)*S - (5250/247)
            have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1, hx2]
            calc
              _ = (18828191/720000000000)*u^4 +
                  (217146361/2880000000000)*u^3*w +
                  (283155517/3840000000000)*u^2*w^2 +
                  (1429742927/46080000000000)*u*w^3 +
                  (603674249/92160000000000)*w^4 +
                  (4915201/57600000000)*u^3*v +
                  (519647621/2880000000000)*u^2*v*w +
                  (2889313157/23040000000000)*u*v*w^2 +
                  (813607817/23040000000000)*v*w^3 +
                  (807557/7680000000)*u^2*v^2 +
                  (23876599/153600000000)*u*v^2*w +
                  (211461/3200000000)*v^2*w^2 +
                  (12499/204800000)*u*v^3 +
                  (53583/1024000000)*v^3*w +
                  (123/8192000)*v^4 := by
                  dsimp only [A, C, V, D, p, q, g, u, v, w]
                  rw [hcase, hrl] <;> ring
              _ ≥ 0 := by positivity
        ·
          right; left
          let u : ℚ := -(200/13)*l - (200/13)*S + (144/13)
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let v : ℚ := (100/3)*l - (25/3)
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          let w : ℚ := -(700/39)*l + (200/13)*S - (68/39)
          have hw : 0 ≤ w := by dsimp only [w]; linarith only [hl, hlr, hrlo, hrhi, hslo, hshi, hrl, hSh, hcase, hquarter, hk', hx0, hx1]
          calc
            _ = (19751502341/144000000000000)*u^4 +
                (358140187/1125000000000)*u^3*w +
                (15334660099/36000000000000)*u^2*w^2 +
                (1953236423/4500000000000)*u*w^3 +
                (141645773/750000000000)*w^4 +
                (11255834951/36000000000000)*u^3*v +
                (12947789311/18000000000000)*u^2*v*w +
                (530106299/500000000000)*u*v*w^2 +
                (120149797/187500000000)*v*w^3 +
                (2635734313/9000000000000)*u^2*v^2 +
                (612637277/750000000000)*u*v^2*w +
                (197056083/250000000000)*v^2*w^2 +
                (429051697/2250000000000)*u*v^3 +
                (153561013/375000000000)*v^3*w +
                (6863399/93750000000)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
  ·
    have hk' : 0*S ≤ l := by exact hk
    refine exclude (29/100) (1/10) (8/25) (by norm_num) (by norm_num) eLo eHi cuts ?_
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
          _ = (28447121102701/22848800000000000)*u^4 +
              (5048823890369/1318200000000000)*u^3*w +
              (1196543713129/304200000000000)*u^2*w^2 +
              (3961728091/2925000000000)*u*w^3 +
              (667621/112500000000)*w^4 +
              (934391447251/219700000000000)*u^3*v +
              (301591766763/33800000000000)*u^2*v*w +
              (57224482033/11700000000000)*u*v*w^2 +
              (48992407/225000000000)*v*w^3 +
              (3139880741383/608400000000000)*u^2*v^2 +
              (142580518309/23400000000000)*u*v^2*w +
              (164661249/200000000000)*v^2*w^2 +
              (29756354261/11700000000000)*u*v^3 +
              (1802161381/1800000000000)*v^3*w +
              (2811267869/7200000000000)*v^4 := by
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
            _ = (28447121102701/22848800000000000)*u^4 +
                (554717710727/131820000000000)*u^3*w +
                (16584708997/3168750000000)*u^2*w^2 +
                (43126907/15234375000)*u*w^3 +
                (16424/29296875)*w^4 +
                (5048823890369/1318200000000000)*u^3*v +
                (139960727917/15210000000000)*u^2*v*w +
                (5182575761/731250000000)*u*v*w^2 +
                (3030929/1757812500)*v*w^3 +
                (1196543713129/304200000000000)*u^2*v^2 +
                (273523979/48750000000)*u*v^2*w +
                (49852757/28125000000)*v^2*w^2 +
                (3961728091/2925000000000)*u*v^3 +
                (3458351/5625000000)*v^3*w +
                (667621/112500000000)*v^4 := by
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
            _ = (28447121102701/22848800000000000)*u^4 +
                (1623627412417/342732000000000)*u^3*w +
                (3883334271/571220000000)*u^2*w^2 +
                (6236717/1428050000)*u*w^3 +
                (4547/4284150)*w^4 +
                (554717710727/131820000000000)*u^3*v +
                (9933586697/823875000000)*u^2*v*w +
                (191381309/16477500000)*u*v*w^2 +
                (155249/41193750)*v*w^3 +
                (16584708997/3168750000000)*u^2*v^2 +
                (319368679/31687500000)*u*v^2*w +
                (64886/13203125)*v^2*w^2 +
                (43126907/15234375000)*u*v^3 +
                (210818/76171875)*v^3*w +
                (16424/29296875)*v^4 := by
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
          _ = (2811267869/7200000000000)*u^4 +
              (372762391/288000000000)*u^3*w +
              (78506033/46080000000)*u^2*w^2 +
              (111161/102400000)*u*w^3 +
              (2341/8192000)*w^4 +
              (1411166011/900000000000)*u^3*v +
              (25358393/6400000000)*u^2*v*w +
              (81728363/23040000000)*u*v*w^2 +
              (117999/102400000)*v*w^3 +
              (2834485949/1200000000000)*u^2*v^2 +
              (388200323/96000000000)*u*v^2*w +
              (85011929/46080000000)*v^2*w^2 +
              (56954593/36000000000)*u*v^3 +
              (15849427/11520000000)*v^3*w +
              (4579301/11520000000)*v^4 := by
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
            _ = (2811267869/7200000000000)*u^4 +
                (906612767/900000000000)*u^3*w +
                (143523139/150000000000)*u^2*w^2 +
                (12922937/28125000000)*u*w^3 +
                (842149/7031250000)*w^4 +
                (372762391/288000000000)*u^3*v +
                (193008841/72000000000)*u^2*v*w +
                (18295903/9000000000)*u*v*w^2 +
                (733979/1125000000)*v*w^3 +
                (78506033/46080000000)*u^2*v^2 +
                (2556553/960000000)*u*v^2*w +
                (111257/90000000)*v^2*w^2 +
                (111161/102400000)*u*v^3 +
                (18991/19200000)*v^3*w +
                (2341/8192000)*v^4 := by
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
            _ = (2811267869/7200000000000)*u^4 +
                (1802161381/1800000000000)*u^3*w +
                (164661249/200000000000)*u^2*w^2 +
                (48992407/225000000000)*u*w^3 +
                (667621/112500000000)*w^4 +
                (906612767/900000000000)*u^3*v +
                (133441427/75000000000)*u^2*v*w +
                (66929423/75000000000)*u*v*w^2 +
                (7635713/56250000000)*v*w^3 +
                (143523139/150000000000)*u^2*v^2 +
                (14176631/12500000000)*u*v^2*w +
                (14004791/37500000000)*v^2*w^2 +
                (12922937/28125000000)*u*v^3 +
                (5110619/14062500000)*v^3*w +
                (842149/7031250000)*v^4 := by
                dsimp only [A, C, V, D, p, q, g, u, v, w]
                rw [hcase, hrl] <;> ring
            _ ≥ 0 := by positivity
  · norm_num at hband
  · norm_num at hband
  · norm_num at hband
  · norm_num at hband
