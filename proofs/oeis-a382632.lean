import OMAStatements.S_oeis_a382632
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Adapted from the original proof's double Pythagorean descent.
open OMA.S_oeis_a382632

-- The descent only needs the two opposite pairs coprime.
lemma splitProduct {a b c d : ℕ} (ha : 0<a) (hc : 0<c) (hd : 0<d)
    (hab : Nat.Coprime a b) (e : a*b = c*d) :
    ∃ p q r s, 0<p ∧ 0<q ∧ 0<r ∧ 0<s ∧
      a=p*q ∧ b=r*s ∧ c=p*r ∧ d=q*s ∧ Nat.Coprime p s ∧ Nat.Coprime q r := by
  let p := a.gcd c
  have hp : 0<p := Nat.gcd_pos_of_pos_left c ha
  obtain ⟨q,hq⟩ : p ∣ a := Nat.gcd_dvd_left _ _
  obtain ⟨r,hr⟩ : p ∣ c := Nat.gcd_dvd_right _ _
  have qr : Nat.Coprime q r := by
    have z := Nat.coprime_div_gcd_div_gcd hp (m:=a) (n:=c)
    change Nat.Coprime (a/p) (c/p) at z
    rwa [hq,hr,Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel_left _ hp] at z
  rw [hq,hr,mul_assoc,mul_assoc] at e
  have eq := Nat.eq_of_mul_eq_mul_left hp e
  obtain ⟨s,hs⟩ := qr.dvd_of_dvd_mul_left (show q ∣ r*d from ⟨b,eq.symm⟩)
  have l : 0<q := by nlinarith only [ha,hq,hp]
  have k : b=r*s := by
    apply Nat.eq_of_mul_eq_mul_left l
    rw [eq,hs,mul_left_comm]
  rw [hq,k,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hab
  exact ⟨p,q,r,s,hp,l,by nlinarith only [hc,hr,hp],by nlinarith only [hd,hs,l],
    hq,k,hr,hs,hab.1.2,qr⟩

lemma coprime_sq_add_four_sq {a d : ℕ} (had : Nat.Coprime a d) :
    Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) := by
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
  have hsub : p ∣ 3 * a ^ 2 := by
    have h : 4 * a ^ 2 + d ^ 2 = (a ^ 2 + d ^ 2) + 3 * a ^ 2 := by ring
    rw [h] at hp2
    exact (Nat.dvd_add_right hp1).mp hp2
  rcases hp.dvd_mul.mp hsub with hp3 | hpa2
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hm : (a ^ 2 + d ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp1
    have h1 : a % 3 = 0 ∧ d % 3 = 0 := by
      have ha3 : a % 3 < 3 := Nat.mod_lt a (by omega)
      have hd3 : d % 3 < 3 := Nat.mod_lt d (by omega)
      have hsq : (a ^ 2 + d ^ 2) % 3 = ((a % 3) ^ 2 + (d % 3) ^ 2) % 3 := by
        simp [sq, Nat.add_mod, Nat.mul_mod]
      rw [hsq] at hm
      interval_cases ha' : a % 3 <;> interval_cases hd' : d % 3 <;> simp_all
    have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero h1.1
    have h3d : 3 ∣ d := Nat.dvd_of_mod_eq_zero h1.2
    exact hp.not_dvd_one (had.gcd_eq_one ▸ Nat.dvd_gcd h3a h3d)
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpd2 : p ∣ d ^ 2 := (Nat.dvd_add_right (dvd_pow hpa two_ne_zero)).mp hp1
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    exact hp.not_dvd_one (had.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd)

lemma eq_of_coprime_sq_mul {b c x y : ℕ}
    (hbc : Nat.Coprime b c) (hxy : Nat.Coprime x y)
    (heq : b ^ 2 * x = c ^ 2 * y) : x = c ^ 2 ∧ y = b ^ 2 := by
  have h1 : c ^ 2 ∣ x := (hbc.pow 2 2).symm.dvd_of_dvd_mul_left ⟨y, by linarith only [heq]⟩
  have h2 : x ∣ c ^ 2 := hxy.dvd_of_dvd_mul_right ⟨b ^ 2, by linarith only [heq]⟩
  have hx : x = c ^ 2 := Nat.dvd_antisymm h2 h1
  have hy : y = b ^ 2 := by
    by_cases hc : c = 0
    · subst hc
      simp at hbc
      subst hbc
      simp at hx
      subst hx
      simp at hxy
      omega
    · have hc2 : 0 < c ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 hc)
      rw [hx] at heq
      exact (Nat.eq_of_mul_eq_mul_left hc2 (by linarith only [heq])).symm
  exact ⟨hx, hy⟩

/-- Step from two primitive Pythagorean triples sharing an odd leg `x` and having legs `y` and `2y`. -/
lemma descent_from_double_pythagorean {x y b c : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : Nat.Coprime x y) (hx_odd : x % 2 = 1)
    (h1 : x ^ 2 + y ^ 2 = b ^ 2) (h2 : x ^ 2 + (2 * y) ^ 2 = c ^ 2) :
    ∃ M N m n : ℕ, 0 < M ∧ 0 < N ∧ 0 < m ∧ 0 < n ∧
      Nat.Coprime M N ∧ Nat.Coprime m n ∧
      M * N = y ∧ M * N = 2 * m * n ∧
      (M : ℤ) ^ 2 - (N : ℤ) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
  have classify (l t : ℕ) (hl : 0<l) (cp : Nat.Coprime x l) (p : x^2+l^2=t^2) :
      ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ Nat.Coprime i j ∧ l=2*i*j ∧
        (x:ℤ)=(i:ℤ)^2-(j:ℤ)^2 := by
    have tr : PythagoreanTriple (x:ℤ) l t := by
      rw [PythagoreanTriple,← sq,← sq,← sq]
      exact_mod_cast p
    have ht : 0<t := by nlinarith only [p,hx]
    obtain ⟨i,j,a,b,_,c,_,d⟩ := tr.coprime_classification'
      (by rw [Int.gcd_natCast_natCast]; exact cp.gcd_eq_one) (by omega) (by omega)
    have g : 0 < (l:ℤ) := by omega
    have hi : 0 < i := by
      rcases d.eq_or_lt with h|h
      · rw [← h] at b; simp at b; omega
      · exact h
    have hj : 0 < j := by nlinarith only [g,b,hi]
    lift i to ℕ using hi.le
    lift j to ℕ using hj.le
    exact ⟨i,j,by omega,by omega,Nat.coprime_iff_gcd_eq_one.mpr (by
      simpa only [Int.gcd_natCast_natCast] using c),by exact_mod_cast b,a⟩
  obtain ⟨m,n,hm,hn,e,f,g⟩ := classify y b hy hxy h1
  obtain ⟨M,N,hM,hN,u,v,w⟩ := classify (2*y) c (by omega)
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hx_odd)).mul_right hxy) h2
  have eq : M*N=y := by linarith only [v]
  exact ⟨M,N,m,n,hM,hN,hm,hn,u,e,eq,eq.trans f,w.symm.trans g⟩

lemma pq_uv_step_even {p' q u v : ℕ}
    (hp' : 0 < p') (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hq_odd : q % 2 = 1) (hp'q : Nat.Coprime p' q) (huv : Nat.Coprime u v)
    (hmul : p' * q = u * v)
    (hdiff : (2 * (p' : ℤ)) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2) :
    ∃ M N m n : ℕ, 0 < M ∧ 0 < N ∧ 0 < m ∧ 0 < n ∧
      Nat.Coprime M N ∧ Nat.Coprime m n ∧
      M * N < 2 * p' * q ∧ M * N = 2 * m * n ∧
      (M : ℤ) ^ 2 - (N : ℤ) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hp'_eq, hq_eq, hu_eq, hv_eq,
    had,hbc⟩ :=
    splitProduct hp' hu hv hp'q hmul
  have hrel : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + d ^ 2) := by
    have hrel_z : ((b ^ 2 * (4 * a ^ 2 + d ^ 2) : ℕ) : ℤ) =
        ((c ^ 2 * (a ^ 2 + d ^ 2) : ℕ) : ℤ) := by
      rw [hp'_eq, hq_eq, hu_eq, hv_eq] at hdiff
      push_cast at hdiff ⊢
      linarith only [hdiff]
    exact_mod_cast hrel_z
  have hcop_sq : Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) :=
    coprime_sq_add_four_sq had
  have ⟨h4, h1⟩ := eq_of_coprime_sq_mul hbc hcop_sq.symm hrel
  have hd_odd : d % 2 = 1 := by
    have hcd_odd : (c * d) % 2 = 1 := hq_eq ▸ hq_odd
    rw [Nat.mul_mod] at hcd_odd
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp_all
  have hpyth1 : d ^ 2 + a ^ 2 = b ^ 2 := by linarith only [h1]
  have hpyth2 : d ^ 2 + (2 * a) ^ 2 = c ^ 2 := by linarith only [h4]
  obtain ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hMN_a, hMN_2mn, hsq_eq⟩ :=
    descent_from_double_pythagorean hd ha had.symm hd_odd hpyth1 hpyth2
  have hlt : M * N < 2 * p' * q := by
    rw [hMN_a, hp'_eq]
    have hbq : 1 ≤ b * q := Nat.mul_pos hb hq
    have hassoc : 2 * (a * b) * q = 2 * a * (b * q) := by ring
    nlinarith only [ha, hbq, hassoc]
  exact ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hlt, hMN_2mn, hsq_eq⟩

/-- Infinite descent: there are no positive coprime pairs `(p, q)` and `(u, v)` with
`p * q = 2 * u * v` and `p^2 - q^2 = u^2 - v^2`. -/
lemma no_pq_uv :
    ∀ S : ℕ, ∀ p q u v : ℕ,
      p * q = S → 0 < p → 0 < q → 0 < u → 0 < v →
      Nat.Coprime p q → Nat.Coprime u v →
      p * q = 2 * u * v →
      (p : ℤ) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 → False := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro p q u v hS hp hq hu hv hpq huv hmul hdiff
    have hpq_even : p % 2 = 0 ∨ q % 2 = 0 := by
      have h2 : 2 ∣ p * q := ⟨u * v, by linarith only [hmul]⟩
      rcases Nat.prime_two.dvd_mul.mp h2 with h | h <;> omega
    have hnot_both_even : ¬ (p % 2 = 0 ∧ q % 2 = 0) := by
      rintro ⟨hpe, hqe⟩
      have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hpe) (Nat.dvd_of_mod_eq_zero hqe)
      rw [hpq.gcd_eq_one] at h2g
      omega
    rcases hpq_even with hpe | hqe
    · have hqo : q % 2 = 1 := by omega
      obtain ⟨p', rfl⟩ : ∃ p', p = 2 * p' := ⟨p / 2, by omega⟩
      have hp'_pos : 0 < p' := by omega
      have hp'q : Nat.Coprime p' q := (Nat.coprime_mul_iff_left.mp hpq).2
      have hmul' : p' * q = u * v := by linarith only [hmul]
      have hdiff' : (2 * (p' : ℤ)) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
        simpa using hdiff
      obtain ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hlt, hMN_2mn, hsq_eq⟩ :=
        pq_uv_step_even hp'_pos hq hu hv hqo hp'q huv hmul' hdiff'
      exact ih (M * N) (hS ▸ hlt) M N m n rfl hM hN hm hn hMN_cop hmn_cop hMN_2mn hsq_eq
    · have hpo : p % 2 = 1 := by omega
      obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' := ⟨q / 2, by omega⟩
      have hq'_pos : 0 < q' := by omega
      have hq'p : Nat.Coprime q' p := (Nat.coprime_mul_iff_right.mp hpq).2.symm
      have hmul' : q' * p = v * u := by linarith only [hmul]
      have hdiff' : (2 * (q' : ℤ)) ^ 2 - (p : ℤ) ^ 2 = (v : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
        have : (p : ℤ) ^ 2 - (2 * (q' : ℤ)) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
          simpa using hdiff
        linarith only [this]
      obtain ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hlt, hMN_2mn, hsq_eq⟩ :=
        pq_uv_step_even hq'_pos hp hv hu hpo hq'p huv.symm hmul' hdiff'
      have hlt' : M * N < S := by linarith only [hlt, hS]
      exact ih (M * N) hlt' M N m n rfl hM hN hm hn hMN_cop hmn_cop hMN_2mn hsq_eq

lemma no_r_s_p_q {r s p q : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (hrs : Nat.Coprime r s) (hpq : Nat.Coprime p q)
    (h1 : (r : ℤ) ^ 2 - (s : ℤ) ^ 2 = 2 * (p : ℤ) * (q : ℤ))
    (h2 : (p : ℤ) ^ 2 - (q : ℤ) ^ 2 = (r : ℤ) * (s : ℤ)) : False := by
  have hrs_lt : s < r := by
    have : (s : ℤ) ^ 2 < (r : ℤ) ^ 2 := by nlinarith only [h1, hp, hq]
    nlinarith only [this, hr, hs]
  have hparity : (r - s) % 2 = 0 := by
    have h2dvd : (2 : ℤ) ∣ (r : ℤ) ^ 2 - (s : ℤ) ^ 2 := ⟨(p : ℤ) * (q : ℤ), by linarith only [h1]⟩
    have hsq : ((r : ℤ) ^ 2 - (s : ℤ) ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2 <;>
      rcases Nat.mod_two_eq_zero_or_one s with hs2 | hs2
    · omega
    · obtain ⟨r1, rfl⟩ : ∃ r1, r = 2 * r1 := ⟨r / 2, by omega⟩
      obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 + 1 := ⟨s / 2, by omega⟩
      have hcalc : ((2 * r1 : ℕ) : ℤ) ^ 2 - ((2 * s1 + 1 : ℕ) : ℤ) ^ 2 =
          2 * (2 * (r1 : ℤ) ^ 2 - 2 * (s1 : ℤ) ^ 2 - 2 * (s1 : ℤ) - 1) + 1 := by push_cast; ring
      rw [hcalc] at hsq; omega
    · obtain ⟨r1, rfl⟩ : ∃ r1, r = 2 * r1 + 1 := ⟨r / 2, by omega⟩
      obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 := ⟨s / 2, by omega⟩
      have hcalc : ((2 * r1 + 1 : ℕ) : ℤ) ^ 2 - ((2 * s1 : ℕ) : ℤ) ^ 2 =
          2 * (2 * (r1 : ℤ) ^ 2 + 2 * (r1 : ℤ) - 2 * (s1 : ℤ) ^ 2) + 1 := by push_cast; ring
      rw [hcalc] at hsq; omega
    · omega
  let u := (r + s) / 2
  let v := (r - s) / 2
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hr_eq : r = u + v := by omega
  have hs_eq : s = u - v := by omega
  have huv_cop : Nat.Coprime u v := by
    refine Nat.coprime_of_dvd fun t ht htu htv => ?_
    have htr : t ∣ r := hr_eq ▸ dvd_add htu htv
    have hts : t ∣ s := hs_eq ▸ Nat.dvd_sub htu htv
    exact ht.not_dvd_one (hrs.gcd_eq_one ▸ Nat.dvd_gcd htr hts)
  have hr' : (r : ℤ) = (u : ℤ) + (v : ℤ) := by omega
  have hs' : (s : ℤ) = (u : ℤ) - (v : ℤ) := by omega
  have hmul : p * q = 2 * u * v := by
    have hz : (p : ℤ) * (q : ℤ) = 2 * (u : ℤ) * (v : ℤ) := by nlinarith only [h1, hr', hs']
    exact_mod_cast hz
  have hdiff : (p : ℤ) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
    nlinarith only [h2, hr', hs']
  exact no_pq_uv (p * q) p q u v rfl hp hq hu_pos hv_pos hpq huv_cop hmul hdiff

lemma no_g_system {g1 g2 g3 g4 : ℕ}
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hg3 : 0 < g3) (hg4 : 0 < g4)
    (h14 : Nat.Coprime g1 g4) (h23 : Nat.Coprime g2 g3)
    (heq : ((g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2) * ((g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2) =
      2 * (g1 : ℤ) * (g2 : ℤ) * (g3 : ℤ) * (g4 : ℤ))
    (hpos1 : g4 < g1) (hpos2 : g2 < g3) : False := by
  let A : ℕ := g1 ^ 2 - g4 ^ 2
  let B : ℕ := g3 ^ 2 - g2 ^ 2
  have hle1 : g4 ^ 2 ≤ g1 ^ 2 := by nlinarith only [hpos1]
  have hle2 : g2 ^ 2 ≤ g3 ^ 2 := by nlinarith only [hpos2]
  have hA_z : (A : ℤ) = (g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2 := by
    dsimp [A]; rw [Nat.cast_sub hle1]; push_cast; rfl
  have hB_z : (B : ℤ) = (g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2 := by
    dsimp [B]; rw [Nat.cast_sub hle2]; push_cast; rfl
  have hAB : A * B = 2 * (g1 * g4) * (g2 * g3) := by
    have hz : ((A * B : ℕ) : ℤ) = ((2 * (g1 * g4) * (g2 * g3) : ℕ) : ℤ) := by
      push_cast; rw [hA_z, hB_z]; linarith only [heq]
    exact_mod_cast hz
  have cop {i j : ℕ} (h : Nat.Coprime i j) (le : j^2 ≤ i^2) :
      Nat.Coprime (i^2-j^2) (i*j) := by
    have e : Nat.Coprime (i^2-j^2) (i^2*j^2) :=
      Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_self_sub_left le).mpr (h.pow 2 2).symm,
        (Nat.coprime_sub_self_left le).mpr (h.pow 2 2)⟩
    exact e.of_dvd_right (mul_dvd_mul (dvd_pow_self _ two_ne_zero) (dvd_pow_self _ two_ne_zero))
  have hcopA := cop h14 hle1
  have hcopB : Nat.Coprime B (g2*g3) := mul_comm g3 g2 ▸ cop h23.symm hle2
  have hdivA : g2 * g3 ∣ A := hcopB.symm.dvd_of_dvd_mul_right ⟨2 * (g1 * g4), by linarith only [hAB]⟩
  have hdivB : g1 * g4 ∣ B := hcopA.symm.dvd_of_dvd_mul_left ⟨2 * (g2 * g3), by linarith only [hAB]⟩
  obtain ⟨k1, hk1⟩ := hdivA
  obtain ⟨k2, hk2⟩ := hdivB
  have hk_mul : k1 * k2 = 2 := by
    have hpos : 0 < (g1 * g4) * (g2 * g3) := by positivity
    have h1 : (g1 * g4) * (g2 * g3) * (k1 * k2) = (g1 * g4) * (g2 * g3) * 2 := by
      calc (g1 * g4) * (g2 * g3) * (k1 * k2)
          = (g2 * g3 * k1) * (g1 * g4 * k2) := by ring
        _ = A * B := by rw [← hk1, ← hk2]
        _ = (g1 * g4) * (g2 * g3) * 2 := by linarith only [hAB]
    exact Nat.eq_of_mul_eq_mul_left hpos h1
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) := by
    have hk1_le : k1 ≤ 2 := Nat.le_of_dvd (by omega) ⟨k2, hk_mul.symm⟩
    interval_cases k1 <;> omega
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_r_s_p_q hg1 hg4 hg3 hg2 h14 h23.symm
      (by rw [← hA_z, hk1]; push_cast; ring)
      (by rw [← hB_z, hk2]; push_cast; ring)
  · exact no_r_s_p_q hg3 hg2 hg1 hg4 h23.symm h14
      (by rw [← hB_z, hk2]; push_cast; ring)
      (by rw [← hA_z, hk1]; push_cast; ring)

lemma primitive {w x y z D : ℕ}
    (ow : Odd w) (ox : Odd x) (oy : Odd y) (oz : Odd z)
    (hD : 0<D) (hwx : x^2=w^2+D) (hxy : y^2=x^2+D) (hyz : z^2=y^2+D)
    (hcop_xy : Nat.Coprime x y) : False := by
  rw [Nat.odd_iff] at ow ox oy oz
  have hcop_wy : Nat.Coprime w y := by
    refine Nat.coprime_of_dvd fun p hp hpw hpy => ?_
    have hp_ne2 : p ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hpw; omega
    have h2x2 : p ∣ 2 * x ^ 2 := by
      have : 2 * x ^ 2 = w ^ 2 + y ^ 2 := by linarith only [hwx, hxy]
      rw [this]; exact dvd_add (dvd_pow hpw two_ne_zero) (dvd_pow hpy two_ne_zero)
    have hpx2 : p ∣ x ^ 2 := (hp.dvd_mul.mp h2x2).resolve_left fun h2 =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    exact hp.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpx2) hpy)
  have hwlt : w < x := by nlinarith only [hwx, hD]
  have hxlt : x < y := by nlinarith only [hxy, hD]
  have hylt : y < z := by nlinarith only [hyz, hD]
  let a := (y + w) / 2
  let b := (y - w) / 2
  let c := (z + x) / 2
  let d := (z - x) / 2
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := by omega
  have hy_eq_ab : y = a + b := by omega
  have hw_eq_ab : w = a - b := by omega
  have hz_eq_cd : z = c + d := by omega
  have hx_eq_cd : x = c - d := by omega
  have hab_cop : Nat.Coprime a b := by
    refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
    exact hp.not_dvd_one (hcop_wy.gcd_eq_one ▸
      Nat.dvd_gcd (hw_eq_ab ▸ Nat.dvd_sub hpa hpb) (hy_eq_ab ▸ dvd_add hpa hpb))
  have aw : a=w+b := by omega
  have cx : c=x+d := by omega
  have hab_eq_cd : a*b=c*d := by
    rw [hy_eq_ab,aw] at hxy
    rw [hy_eq_ab,aw,hz_eq_cd,cx] at hyz
    rw [aw,cx]
    nlinarith only [hwx,hxy,hyz]
  have hy2_eq : y^2=c^2+d^2 := by
    rw [hz_eq_cd,cx] at hyz
    rw [cx]
    nlinarith only [hxy,hyz]
  obtain ⟨g1, g2, g3, g4, hg1, hg2, hg3, hg4, ha_eq, hb_eq, hc_eq, hd_eq,
    h14,h23⟩ :=
    splitProduct ha_pos hc_pos hd_pos hab_cop hab_eq_cd
  have hprod : ((g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2) * ((g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2) =
      2 * (g1 : ℤ) * (g2 : ℤ) * (g3 : ℤ) * (g4 : ℤ) := by
    have h1 : (g1 * g2 + g3 * g4) ^ 2 = (g1 * g3) ^ 2 + (g2 * g4) ^ 2 := by
      rw [← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq, ← hy_eq_ab, hy2_eq]
    have h1z : ((g1 : ℤ) * (g2 : ℤ) + (g3 : ℤ) * (g4 : ℤ)) ^ 2 =
        ((g1 : ℤ) * (g3 : ℤ)) ^ 2 + ((g2 : ℤ) * (g4 : ℤ)) ^ 2 := by exact_mod_cast h1
    linarith only [h1z]
  have hpos_rhs : (0 : ℤ) < 2 * (g1 : ℤ) * (g2 : ℤ) * (g3 : ℤ) * (g4 : ℤ) := by positivity
  rcases lt_trichotomy g4 g1 with h41 | rfl | h14_lt
  · have h23_lt : g2 < g3 := by
      have hpos1 : (0 : ℤ) < (g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2 := by nlinarith only [h41]
      have hpos2 : (0 : ℤ) < (g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2 := by nlinarith only [hpos1, hprod, hpos_rhs]
      nlinarith only [hpos2]
    exact no_g_system hg1 hg2 hg3 hg4 h14 h23 hprod h41 h23_lt
  · simp at hprod; omega
  · have h32_lt : g3 < g2 := by
      have hneg1 : (g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2 < 0 := by nlinarith only [h14_lt]
      have hneg2 : (g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2 < 0 := by nlinarith only [hneg1, hprod, hpos_rhs]
      nlinarith only [hneg2]
    have hprod' : ((g4 : ℤ) ^ 2 - (g1 : ℤ) ^ 2) * ((g2 : ℤ) ^ 2 - (g3 : ℤ) ^ 2) =
        2 * (g4 : ℤ) * (g3 : ℤ) * (g2 : ℤ) * (g1 : ℤ) := by linarith only [hprod]
    exact no_g_system hg4 hg3 hg2 hg1 h14.symm h23.symm hprod' h14_lt h32_lt

-- Triangular numbers give odd square roots. This survives removal
-- of any common prime, so it suffices to descend on the first root.
lemma impossible (w x y z D : ℕ) (hw : Odd w) (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (hD : 0<D) (hwx : x^2=w^2+D) (hxy : y^2=x^2+D) (hyz : z^2=y^2+D) : False := by
  induction w using Nat.strong_induction_on generalizing x y z D with
  | h w ih =>
  suffices h : Nat.Coprime x y from primitive hw hx hy hz hD hwx hxy hyz h
  refine Nat.coprime_of_dvd fun p hp a b => ?_
  have c : p^2 ∣ D := (Nat.dvd_add_right (pow_dvd_pow_of_dvd a 2)).mp
    (hxy ▸ pow_dvd_pow_of_dvd b 2)
  have d : p ∣ D := dvd_trans (dvd_pow_self p two_ne_zero) c
  have e : p ∣ w := hp.dvd_of_dvd_pow ((Nat.dvd_add_left d).mp (hwx ▸ dvd_pow a two_ne_zero))
  have g : p ∣ z := hp.dvd_of_dvd_pow (hyz ▸ dvd_add (dvd_pow b two_ne_zero) d)
  obtain ⟨i,rfl⟩ := e
  obtain ⟨j,rfl⟩ := a
  obtain ⟨k,rfl⟩ := b
  obtain ⟨l,rfl⟩ := g
  obtain ⟨r,rfl⟩ := c
  have hi : 0 < i := by have := Nat.odd_iff.mp (Nat.odd_mul.mp hw).2; omega
  have h : i < p*i := by nlinarith only [hi,hp.two_le]
  have t := pow_pos hp.pos 2
  simp only [mul_pow,← mul_add] at hwx hxy hyz
  exact ih i h j k l r (Nat.odd_mul.mp hw).2 (Nat.odd_mul.mp hx).2 (Nat.odd_mul.mp hy).2 (Nat.odd_mul.mp hz).2
    (by by_contra! he; have := Nat.eq_zero_of_le_zero he; simp [this] at hD)
    (Nat.eq_of_mul_eq_mul_left t hwx) (Nat.eq_of_mul_eq_mul_left t hxy)
    (Nat.eq_of_mul_eq_mul_left t hyz)

theorem OMA.solution : type_of% @OMA.S_oeis_a382632.main := by
  intro s hs
  constructor
  · rintro ⟨n,_,f,r,hr,_,_,J⟩
    by_contra hn
    have sq (i) (h : i<s) : ∃ w : ℕ, Odd w ∧ w^2=8*(f+i*r)+1 := by
      obtain ⟨j,_,e⟩ := J i h
      refine ⟨2*j+1,⟨j,rfl⟩,?_⟩
      rw [← e]
      have a : 2*joint j = j*(j+1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
      nlinarith only [a]
    obtain ⟨w,a,e⟩ := sq 0 (by omega)
    obtain ⟨x,b,g⟩ := sq 1 (by omega)
    obtain ⟨y,c,i⟩ := sq 2 (by omega)
    obtain ⟨z,d,j⟩ := sq 3 (by omega)
    exact impossible w x y z (8*r) a b c d (by omega) (by omega) (by omega) (by omega)
  · rintro (rfl|rfl)
    · refine ⟨3,by decide,0,3,by decide,by decide,by decide,?_⟩
      intro i h
      interval_cases i
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
    · refine ⟨9,by decide,6,15,by decide,by decide,by decide,?_⟩
      intro i h
      interval_cases i
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨6,by decide,by decide⟩
      · exact ⟨8,by decide,by decide⟩
