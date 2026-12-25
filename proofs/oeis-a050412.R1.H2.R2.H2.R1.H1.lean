import OMAReductions.R_oeis_a050412_R1_H2_R2_H2_R1

-- Step oeis-a050412.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a050412.R1.H2.R2.H2.R1
-- Credit: @Stewasev

private abbrev p191 : ℕ := 191 * 4 ^ 113 - 1
private abbrev Q3 (q : ℕ) := QuadraticAlgebra (ZMod q) 3 0

private def qMul (a b : ℕ × ℕ) (m : ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + 3 * a.2 * b.2) % m, (a.1 * b.2 + a.2 * b.1) % m)

private def qPowFuel : ℕ → ℕ × ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, m => (1 % m, 0)
  | fuel + 1, a, e, m =>
    if e = 0 then (1 % m, 0)
    else
      let h := qPowFuel fuel a (e / 2) m
      let hh := qMul h h m
      if e % 2 = 0 then hh else qMul a hh m

private def qSq1 (a : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := qMul a a m
private def qSq5 (a : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := qSq1 (qSq1 (qSq1 (qSq1 (qSq1 a m) m) m) m) m
private def qSq25 (a : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := qSq5 (qSq5 (qSq5 (qSq5 (qSq5 a m) m) m) m) m
private def qSq75 (a : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := qSq25 (qSq25 (qSq25 a m) m) m
private def qSq225 (a : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := qSq75 (qSq75 (qSq75 a m) m) m

private def toQ3 (q : ℕ) (a : ℕ × ℕ) : Q3 q := ⟨(a.1 : ZMod q), (a.2 : ZMod q)⟩

private theorem natCast_mod_of_dvd {q m : ℕ} (hqm : q ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod q) = (x : ZMod q) := by
  have hdiv : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have hm0 : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).mpr hqm
  have := congrArg (fun t : ℕ => (t : ZMod q)) hdiv
  push_cast at this
  rw [hm0, zero_mul, zero_add] at this
  exact this

private theorem toQ3_qMul {q m : ℕ} (hqm : q ∣ m) (a b : ℕ × ℕ) :
    toQ3 q (qMul a b m) = toQ3 q a * toQ3 q b := by
  ext
  · simp only [toQ3, qMul, QuadraticAlgebra.re_mul, natCast_mod_of_dvd hqm]; push_cast; ring
  · simp only [toQ3, qMul, QuadraticAlgebra.im_mul, natCast_mod_of_dvd hqm]; push_cast; ring

private theorem toQ3_qPowFuel {q m : ℕ} (hqm : q ∣ m) (fuel : ℕ) (a : ℕ × ℕ) (e : ℕ)
    (he : e < 2 ^ fuel) :
    toQ3 q (qPowFuel fuel a e m) = (toQ3 q a) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    ext
    · simp [toQ3, qPowFuel, natCast_mod_of_dvd hqm, QuadraticAlgebra.re_one]
    · simp [toQ3, qPowFuel, QuadraticAlgebra.im_one]
  | succ fuel ih =>
    unfold qPowFuel
    split_ifs with he0 hee
    · subst he0
      ext
      · simp [toQ3, natCast_mod_of_dvd hqm, QuadraticAlgebra.re_one]
      · simp [toQ3, QuadraticAlgebra.im_one]
    · have hed : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [toQ3_qMul hqm, ih (e / 2) hed, ← pow_add]
      congr 1; omega
    · have hed : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [toQ3_qMul hqm, toQ3_qMul hqm, ih (e / 2) hed, ← pow_add, ← pow_succ']
      congr 1; omega

private theorem toQ3_qSq1 {q m : ℕ} (hqm : q ∣ m) (a : ℕ × ℕ) :
    toQ3 q (qSq1 a m) = (toQ3 q a) ^ 2 := by
  simp only [qSq1, toQ3_qMul hqm, sq]

private theorem toQ3_qSq5 {q m : ℕ} (hqm : q ∣ m) (a : ℕ × ℕ) :
    toQ3 q (qSq5 a m) = (toQ3 q a) ^ (2 ^ 5) := by
  simp only [qSq5, toQ3_qSq1 hqm, ← pow_mul]; rfl

private theorem toQ3_qSq25 {q m : ℕ} (hqm : q ∣ m) (a : ℕ × ℕ) :
    toQ3 q (qSq25 a m) = (toQ3 q a) ^ (2 ^ 25) := by
  simp only [qSq25, toQ3_qSq5 hqm, ← pow_mul]; rfl

private theorem toQ3_qSq75 {q m : ℕ} (hqm : q ∣ m) (a : ℕ × ℕ) :
    toQ3 q (qSq75 a m) = (toQ3 q a) ^ (2 ^ 75) := by
  simp only [qSq75, toQ3_qSq25 hqm, ← pow_mul]; rfl

private theorem toQ3_qSq225 {q m : ℕ} (hqm : q ∣ m) (a : ℕ × ℕ) :
    toQ3 q (qSq225 a m) = (toQ3 q a) ^ (2 ^ 225) := by
  simp only [qSq225, toQ3_qSq75 hqm, ← pow_mul]; rfl

private theorem q191_witness :
    qSq225 (qPowFuel 8 (2, 1) 191 p191) p191 = (p191 - 1, 0) := by
  have h0 : qPowFuel 8 (2, 1) 191 p191 = (12357684884094679735500843746233942235717273174625766592459929975383936, 12444150718519315231976466183149310443962878661574306017880837872217829) := by decide
  have h1 : qSq25 (12357684884094679735500843746233942235717273174625766592459929975383936, 12444150718519315231976466183149310443962878661574306017880837872217829) p191 = (563807540338364726759676888247692465682862939977441170958729783750166, 15706168244010414224842304675749642651284991588058230526414658896534841) := by decide
  have h2 : qSq25 (563807540338364726759676888247692465682862939977441170958729783750166, 15706168244010414224842304675749642651284991588058230526414658896534841) p191 = (18541971858773866356719378649567763205266872548744324411514260121689177, 2197475895668596384050364650007732764764537897635751423842559078738749) := by decide
  have h3 : qSq25 (18541971858773866356719378649567763205266872548744324411514260121689177, 2197475895668596384050364650007732764764537897635751423842559078738749) p191 = (12899850973723045062592199940521577029752350512442201473450136229048479, 18560885449872372623013973104907383738955679900064730445785903820610291) := by decide
  have h4 : qSq25 (12899850973723045062592199940521577029752350512442201473450136229048479, 18560885449872372623013973104907383738955679900064730445785903820610291) p191 = (4001285867405318045719220519452455774294387239370549814703533543819971, 12937288422345845907239190146443215118273864762197529209846733698595391) := by decide
  have h5 : qSq25 (4001285867405318045719220519452455774294387239370549814703533543819971, 12937288422345845907239190146443215118273864762197529209846733698595391) p191 = (5974440358042778640332291864106773311991773716977370938283845018170528, 13493387471148355614403298148480572899342021478966173018702736059490867) := by decide
  have h6 : qSq25 (5974440358042778640332291864106773311991773716977370938283845018170528, 13493387471148355614403298148480572899342021478966173018702736059490867) p191 = (1237176371330064812988026896048353906558685500194361476849644224959391, 10107605354254253321588868093941170043748940921115980069421570646508402) := by decide
  have h7 : qSq25 (1237176371330064812988026896048353906558685500194361476849644224959391, 10107605354254253321588868093941170043748940921115980069421570646508402) p191 = (6491893561686271878943770121326824153896591207755709392781360920268075, 4788510026762758285612187669829543380713298434914025015674058071469323) := by decide
  have h8 : qSq25 (6491893561686271878943770121326824153896591207755709392781360920268075, 4788510026762758285612187669829543380713298434914025015674058071469323) p191 = (5281014060923905134377332877399398107243579303317954444391016958258934, 13404082623070236853288461761243077522500987983171364733800249283284400) := by decide
  have h9 : qSq25 (5281014060923905134377332877399398107243579303317954444391016958258934, 13404082623070236853288461761243077522500987983171364733800249283284400) p191 = (p191 - 1, 0) := by decide
  simp only [qSq225, qSq75, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem prime_191 : Nat.Prime p191 := by
  have hp_gt1 : 1 < p191 := by
    have : 4 ^ 113 ≥ 4 := Nat.le_self_pow (by omega) 4
    dsimp [p191]; omega
  rw [Nat.prime_def_lt']
  refine ⟨by omega, ?_⟩
  intro q hq_ge2 hq_lt hqp
  have hmin : ∀ r : ℕ, r.Prime → r ∣ p191 → 2 ^ 226 - 1 ≤ r := by
    intro r hr hrp
    haveI : Fact r.Prime := ⟨hr⟩
    haveI : CharP (Q3 r) r := by
      refine ⟨fun n => ?_⟩
      constructor
      · intro h
        have hre : (n : ZMod r) = 0 := by simpa using congrArg QuadraticAlgebra.re h
        exact (ZMod.natCast_eq_zero_iff n r).mp hre
      · intro hdvd
        ext
        · simpa using (ZMod.natCast_eq_zero_iff n r).mpr hdvd
        · simp
    have hr2 : r ≠ 2 := by
      intro h2
      subst h2
      have hodd : p191 % 2 = 1 := by decide
      omega
    have hr3 : r ≠ 3 := by
      intro h3
      subst h3
      have hmod3 : p191 % 3 = 1 := by decide
      omega
    have hr_odd : r % 2 = 1 := by
      have := hr.eq_two_or_odd
      omega
    let u : Q3 r := ⟨2, 1⟩
    let uinv : Q3 r := ⟨2, -1⟩
    have hu_inv : u * uinv = 1 := by
      ext
      · simp [u, uinv, QuadraticAlgebra.re_one]; ring
      · simp [u, uinv, QuadraticAlgebra.im_one]
    have hu_pow : u ^ (191 * 2 ^ 225) = -1 := by
      have hw := congrArg (toQ3 r) q191_witness
      rw [toQ3_qSq225 hrp, toQ3_qPowFuel hrp 8 (2, 1) 191 (by omega), ← pow_mul] at hw
      have hu_eq : toQ3 r (2, 1) = u := by ext <;> simp [toQ3, u]
      rw [hu_eq] at hw
      rw [hw]
      ext
      · simp only [toQ3, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]
        have hp0 : (p191 : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p191 r).mpr hrp
        have hsub : ((p191 - 1 : ℕ) : ZMod r) + 1 = (p191 : ZMod r) := by
          have h1 : p191 - 1 + 1 = p191 := by omega
          have := congrArg (fun t : ℕ => (t : ZMod r)) h1
          rw [Nat.cast_add, Nat.cast_one] at this
          exact this
        rw [hp0] at hsub
        exact eq_neg_of_add_eq_zero_left hsub
      · simp [toQ3, QuadraticAlgebra.im_one]
    have hfrob : u ^ r = u ∨ u ^ r = uinv := by
      have hsplit : u = (⟨2, 0⟩ : Q3 r) + ⟨0, 1⟩ := by ext <;> simp [u]
      rw [hsplit, add_pow_char]
      have h2pow : (⟨2, 0⟩ : Q3 r) ^ r = ⟨2, 0⟩ := by
        have hnat : ∀ k : ℕ, (⟨2, 0⟩ : Q3 r) ^ k = ⟨(2 : ZMod r) ^ k, 0⟩ := by
          intro k
          induction k with
          | zero => ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
          | succ k ih => rw [pow_succ, ih, pow_succ]; ext <;> simp
        rw [hnat r, ZMod.pow_card]
      have hi_sq : (⟨0, 1⟩ : Q3 r) ^ 2 = ⟨3, 0⟩ := by
        rw [sq]; ext <;> simp
      have h3pow : ∀ k : ℕ, (⟨3, 0⟩ : Q3 r) ^ k = ⟨(3 : ZMod r) ^ k, 0⟩ := by
        intro k
        induction k with
        | zero => ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
        | succ k ih => rw [pow_succ, ih, pow_succ]; ext <;> simp
      have hipow : (⟨0, 1⟩ : Q3 r) ^ r = ⟨0, (3 : ZMod r) ^ ((r - 1) / 2)⟩ := by
        have hr_eq : 2 * ((r - 1) / 2) + 1 = r := by omega
        calc (⟨0, 1⟩ : Q3 r) ^ r
            = (⟨0, 1⟩ : Q3 r) ^ (2 * ((r - 1) / 2) + 1) := congrArg _ hr_eq.symm
          _ = ((⟨0, 1⟩ : Q3 r) ^ 2) ^ ((r - 1) / 2) * ⟨0, 1⟩ := by rw [pow_succ, pow_mul]
          _ = ⟨(3 : ZMod r) ^ ((r - 1) / 2), 0⟩ * ⟨0, 1⟩ := by rw [hi_sq, h3pow]
          _ = ⟨0, (3 : ZMod r) ^ ((r - 1) / 2)⟩ := by ext <;> simp
      rw [h2pow, hipow]
      set z : ZMod r := (3 : ZMod r) ^ ((r - 1) / 2)
      have h3ne : (3 : ZMod r) ≠ 0 := by
        intro h0
        have h3dvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h0
        have := Nat.le_of_dvd (by omega) h3dvd
        have := hr.two_le
        omega
      have hz2 : z ^ 2 = 1 := by
        change ((3 : ZMod r) ^ ((r - 1) / 2)) ^ 2 = 1
        rw [← pow_mul]
        have h2e : (r - 1) / 2 * 2 = r - 1 := by omega
        rw [h2e]
        exact ZMod.pow_card_sub_one_eq_one h3ne
      have hz_pm : z = 1 ∨ z = -1 := sq_eq_one_iff.mp hz2
      rcases hz_pm with hz1 | hzm1
      · left; exact QuadraticAlgebra.ext (by simp [u]) (by simp [u, hz1])
      · right; exact QuadraticAlgebra.ext (by simp [uinv]) (by simp [uinv, hzm1])
    let uu : (Q3 r)ˣ := ⟨u, uinv, hu_inv, by rw [mul_comm]; exact hu_inv⟩
    have huu_pow : uu ^ (191 * 2 ^ 225) = -1 := Units.ext hu_pow
    have huu_pow2 : uu ^ (191 * 2 ^ 226) = 1 := by
      have h226 : 191 * 2 ^ 226 = 191 * 2 ^ 225 * 2 := by ring
      rw [h226, pow_mul, huu_pow]
      simp
    have huu_ne1 : uu ^ (191 * 2 ^ 225) ≠ 1 := by
      rw [huu_pow]
      intro h1
      have hre : (-1 : ZMod r) = 1 := by
        simpa [QuadraticAlgebra.re_one] using congrArg (fun x : (Q3 r)ˣ => (x : Q3 r).re) h1
      have h20 : (2 : ZMod r) = 0 := by
        have : (1 : ZMod r) + 1 = 0 := by linear_combination -hre
        simpa [one_add_one_eq_two] using this
      have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h20
      have := Nat.le_of_dvd (by omega) h2dvd
      have := hr.two_le
      omega
    have hord_dvd : orderOf uu ∣ 191 * 2 ^ 226 := orderOf_dvd_of_pow_eq_one huu_pow2
    have hord_ndvd : ¬ (orderOf uu ∣ 191 * 2 ^ 225) := fun hd =>
      huu_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    have h226_dvd : 2 ^ 226 ∣ orderOf uu := by
      rcases Nat.dvd_mul.mp hord_dvd with ⟨a, b, ha, hb, hab⟩
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hb with ⟨v, hv_le, rfl⟩
      by_cases hv : v = 226
      · subst hv; exact ⟨a, by rw [← hab, mul_comm]⟩
      · exfalso
        apply hord_ndvd
        rw [← hab]
        exact Nat.mul_dvd_mul ha (Nat.pow_dvd_pow 2 (by omega))
    have hord_r : orderOf uu ∣ r - 1 ∨ orderOf uu ∣ r + 1 := by
      rcases hfrob with hf | hf
      · left
        apply orderOf_dvd_of_pow_eq_one
        have h1 : uu ^ (r - 1) * uu = 1 * uu := by
          rw [← pow_succ, Nat.sub_add_cancel hr.one_le, one_mul]
          exact Units.ext hf
        exact mul_right_cancel h1
      · right
        apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        change u ^ (r + 1) = 1
        rw [pow_succ, hf, mul_comm]
        exact hu_inv
    rcases hord_r with h1 | h2
    · have hd : 2 ^ 226 ∣ r - 1 := dvd_trans h226_dvd h1
      have hpos : 0 < r - 1 := by have := hr.two_le; omega
      have hle := Nat.le_of_dvd hpos hd
      omega
    · have hd : 2 ^ 226 ∣ r + 1 := dvd_trans h226_dvd h2
      have hle := Nat.le_of_dvd (by omega) hd
      omega
  rcases hqp with ⟨c, hc⟩
  have hc_ge2 : 2 ≤ c := by
    by_contra hclt
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl
    · rw [mul_zero] at hc; omega
    · rw [mul_one] at hc; omega
  obtain ⟨r1, hr1p, hr1q⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  obtain ⟨r2, hr2p, hr2c⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
  have h1 := hmin r1 hr1p (dvd_trans hr1q ⟨c, hc⟩)
  have h2 := hmin r2 hr2p (dvd_trans hr2c ⟨q, by rw [mul_comm]; exact hc⟩)
  have hq_ge : 2 ^ 226 - 1 ≤ q := le_trans h1 (Nat.le_of_dvd (by omega) hr1q)
  have hc_ge : 2 ^ 226 - 1 ≤ c := le_trans h2 (Nat.le_of_dvd (by omega) hr2c)
  have hprod : (2 ^ 226 - 1) * (2 ^ 226 - 1) ≤ p191 := by
    rw [hc]
    exact Nat.mul_le_mul hq_ge hc_ge
  have hcontra : p191 < (2 ^ 226 - 1) * (2 ^ 226 - 1) := by decide
  omega

theorem OMA.solution : OMA.R_oeis_a050412_R1_H2_R2_H2_R1.H1 := by
  intro n hn300 _ hodd hmod3
  have hn_cases : n = 5 ∨ n = 11 ∨ n = 17 ∨ n = 23 ∨ n = 29 ∨ n = 35 ∨ n = 41 ∨ n = 47 ∨
      n = 53 ∨ n = 59 ∨ n = 65 ∨ n = 71 ∨ n = 77 ∨ n = 83 ∨ n = 89 ∨ n = 95 ∨ n = 101 ∨
      n = 107 ∨ n = 113 ∨ n = 119 ∨ n = 125 ∨ n = 131 ∨ n = 137 ∨ n = 143 ∨ n = 149 ∨
      n = 155 ∨ n = 161 ∨ n = 167 ∨ n = 173 ∨ n = 179 ∨ n = 185 ∨ n = 191 ∨ n = 197 ∨
      n = 203 ∨ n = 209 ∨ n = 215 ∨ n = 221 ∨ n = 227 ∨ n = 233 ∨ n = 239 ∨ n = 245 ∨
      n = 251 ∨ n = 257 ∨ n = 263 ∨ n = 269 ∨ n = 275 ∨ n = 281 ∨ n = 287 ∨ n = 293 ∨
      n = 299 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨6, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨5, by omega, by norm_num⟩
  · exact ⟨5, by omega, by norm_num⟩
  · exact ⟨4, by omega, by norm_num⟩
  · exact ⟨6, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨4, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨113, by omega, prime_191⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨3, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨4, by omega, by norm_num⟩
  · exact ⟨3, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
