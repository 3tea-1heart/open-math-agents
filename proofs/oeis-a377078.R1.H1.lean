import OMAReductions.R_oeis_a377078_R1

-- OEIS A377078, Scott R. Shannon. Credit: @bjquinn.
-- Statement by Sudharsan Rajendiran. Uses the greedy extension and validity
-- lemmas from @survexman's R1. See also @deepakdgupta1 on the remainder guard.
namespace RemainderWalk

open OMA.S_oeis_a377078 OMA.R_oeis_a377078_R1

structure Walk where
  a : ℕ → ℕ
  lex : IsLexEarliest a
  D : ℕ
  two : 2 ≤ D
  missing : ∀ i, 1 ≤ i → ¬ D ∣ a i

namespace Walk

variable (w : Walk)

def rem (i : ℕ) := w.a (i-2) % w.a (i-1)

lemma valid : Valid w.a := lex_valid _ w.lex

lemma pos {i : ℕ} (hi : 1 ≤ i) : 2 ≤ w.a i := by
  have := w.valid.2.2.1 i hi
  have := valid_ne_one _ w.valid i hi
  omega

lemma inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : w.a i = w.a j) : i = j :=
  w.valid.2.1 _ _ hi hj h

lemma guard_ne {i : ℕ} (hi : 2 ≤ i) : w.a (i-1) % w.a i ≠ 1 := by
  have h := w.valid.2.2.2 (i+1) (by omega)
  rw [show i+1-2 = i-1 by omega, Nat.add_sub_cancel] at h
  intro he
  rw [he, Nat.gcd_one_right] at h
  omega

lemma earlier {i v q : ℕ} (hi : 3 ≤ i) (hv : v < w.a i) (hq : 2 ≤ q)
    (hd : q ∣ w.rem i) (hdv : q ∣ v) (hv2 : 2 ≤ v) (hg : w.a (i-1) % v ≠ 1) :
    ∃ j, 1 ≤ j ∧ j < i ∧ w.a j = v := by
  by_contra! hn
  have hp := Nat.gcd_pos_of_pos_left (w.rem i) (show 0 < v by omega)
  have hs := Nat.le_of_dvd hp (Nat.dvd_gcd hdv hd)
  obtain ⟨f,hf,hfa,hfv⟩ := extend _ i hi v (lex_prefix _ w.lex i) hv2 hn
    (show 1 < Nat.gcd v (w.rem i) by omega) hg
  have hle : w.a i ≤ v := by
    rw [w.lex i]
    exact Nat.sInf_le ⟨f,hf,hfa,hfv⟩
  omega

lemma blocked {i q v : ℕ} (hi : 3 ≤ i) (hq : 2 ≤ q) (hd : q ∣ w.rem i)
    (hv : 2 ≤ v) (hlt : v < w.a i) (h1 : q ∣ v) (h2 : w.D ∣ v) :
    w.a (i-1) % v = 1 := by
  by_contra hg
  obtain ⟨j,hj,_,he⟩ := w.earlier hi hlt hq hd h1 hv hg
  exact w.missing j hj (he.symm ▸ h2)

lemma minus_one {y v : ℕ} (h : y % v = 1) : v ∣ y - 1 := by
  have e := Nat.mod_add_div y v
  exact ⟨y / v, by omega⟩

lemma mod_one {y v : ℕ} (hy : 2 ≤ y) (hv : 2 ≤ v) (h : v ∣ y-1) : y % v = 1 := by
  obtain ⟨t, ht⟩ := h
  rw [show y = 1 + v*t by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma cofactor {i K q : ℕ} (hi : 3 ≤ i) (hk : 1 ≤ K)
    (hy : w.a (i-1) ≤ K * w.a i) (hq : 2 ≤ q) (hd : q ∣ w.rem i) :
    w.a i ≤ ((2*K+3)*w.D) * q := by
  let b := w.D * q
  have hb : 2 ≤ b := by have := w.two; unfold b; nlinarith
  by_contra! hz
  rw [Nat.mul_assoc] at hz
  let t := (w.a i - 1) / b
  have ht : 2*K+3 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by
    change (2*K+3)*b < w.a i at hz
    omega)
  have htz : t*b ≤ w.a i - 1 := Nat.div_mul_le_self _ _
  have hzt : w.a i ≤ (t+1)*b := by
    have := Nat.mod_add_div (w.a i - 1) b
    have := Nat.mod_lt (w.a i - 1) (show 0 < b by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t b]
    unfold t
    omega
  have hh : ∀ j, 1 ≤ j → j ≤ t → j*b ∣ w.a (i-1) - 1 := by
    intro j hj hjt
    have hm := Nat.mul_le_mul_right b hjt
    have hjb : 2 ≤ j*b := by nlinarith
    apply minus_one
    apply w.blocked hi hq hd hjb (by omega)
    · exact dvd_mul_of_dvd_right (dvd_mul_left q w.D) j
    · exact dvd_mul_of_dvd_right (dvd_mul_right w.D q) j
  obtain ⟨c,hc⟩ := hh t (by omega) le_rfl
  have hx := hh (t-1) (by omega) (by omega)
  rw [hc, mul_right_comm t b c] at hx
  have hxc : t-1 ∣ t*c := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < b) hx
  have cop : Nat.Coprime (t-1) t := by
    have h : Nat.Coprime (t-1) (t-1+1) := Nat.coprime_self_add_right.mpr (by simp)
    simpa [Nat.sub_add_cancel (show 1 ≤ t by omega)] using h
  have hcd := cop.dvd_of_dvd_mul_left hxc
  have hcpos : 0 < c := by
    have := w.pos (i:=i-1) (by omega)
    by_contra! hc0
    rw [show c = 0 by omega, Nat.mul_zero] at hc
    omega
  have hcle := Nat.le_of_dvd hcpos hcd
  have hle : K * (t+1) ≤ t*c := by
    have hm := Nat.mul_le_mul_left t (show 2*K ≤ c by omega)
    nlinarith only [hm, Nat.mul_le_mul_left K (show 1 ≤ t by omega)]
  have hbig := Nat.mul_le_mul_right b hle
  rw [mul_assoc, mul_right_comm t c b] at hbig
  have := Nat.mul_le_mul_left K hzt
  have := w.pos (i:=i-1) (by omega)
  omega

def regular (C i : ℕ) := 3 ≤ i ∧ (w.rem i).Prime ∧ w.rem i ∣ w.a i ∧
    w.a i ≤ C * w.rem i

lemma regularity (K : ℕ) (hk : 1 ≤ K) :
    ∃ C, 2 ≤ C ∧ ∀ i, C ≤ w.a i → w.a (i-1) ≤ K*w.a i → w.regular C i := by
  let B := (2*K+3)*w.D
  let C := B * (K*B + 3) + w.a 1 + w.a 2 + 10
  have hb : 2 ≤ B := by unfold B; have := w.two; nlinarith
  have hl : B * (K*B + 3) < C := by unfold C; omega
  have hc : B ≤ C := by nlinarith [Nat.zero_le (B*(K*B))]
  refine ⟨C, by omega, ?_⟩
  intro i hi hy
  have hi3 : 3 ≤ i := by
    have h0 := w.valid.1
    unfold C at hi
    by_contra! h
    interval_cases i <;> omega
  have hh : 1 < Nat.gcd (w.a i) (w.rem i) := w.valid.2.2.2 i hi3
  have hr : w.rem i ≠ 1 := by
    intro e
    rw [e,Nat.gcd_one_right] at hh
    omega
  let q := (w.rem i).minFac
  have qp : q.Prime := Nat.minFac_prime hr
  have hq : q ∣ w.rem i := Nat.minFac_dvd _
  have hz : w.a i ≤ B*q := w.cofactor hi3 hk hy qp.two_le hq
  have hbig : K*B+3 < q := by
    by_contra! h
    have := Nat.mul_le_mul_left B h
    omega
  have hqp : 2 < q := by omega
  have rp : (w.rem i).Prime := by
    by_contra h
    have hpos : 0 < w.rem i := by
      by_contra! h0
      unfold q at hqp
      rw [show w.rem i = 0 by omega] at hqp
      norm_num at hqp
    have hm : q^2 ≤ w.rem i := Nat.minFac_sq_le_self hpos h
    have hrlt : w.rem i < w.a (i-1) := Nat.mod_lt _ (by have := w.pos (i:=i-1) (by omega); omega)
    have hx := Nat.mul_le_mul_left K hz
    rw [← mul_assoc] at hx
    have := Nat.mul_le_mul_right q (show K*B ≤ q by omega)
    rw [sq] at hm
    omega
  have e : q = w.rem i := (Nat.dvd_prime rp).mp hq |>.resolve_left (by omega)
  have he := (Nat.dvd_prime rp).mp (Nat.gcd_dvd_right (w.a i) (w.rem i)) |>.resolve_left (by omega)
  have hd := Nat.gcd_dvd_left (w.a i) (w.rem i)
  rw [he] at hd
  rw [e] at hz
  exact ⟨hi3,rp,hd,hz.trans (Nat.mul_le_mul_right _ hc)⟩

lemma tail (B : ℕ) : ∃ n, ∀ i ≥ n, B < w.a i := by
  induction B with
  | zero => exact ⟨1, fun i hi => by have := w.pos hi; omega⟩
  | succ B ih =>
    obtain ⟨n,h⟩ := ih
    by_cases e : ∃ j, 1 ≤ j ∧ w.a j = B+1
    · obtain ⟨j,hj,he⟩ := e
      refine ⟨n+j+1, fun i hi => ?_⟩
      have := h i (by omega)
      by_contra! hh
      have := w.inj (i:=i) (by omega) hj (by omega)
      omega
    · push Not at e
      exact ⟨n+1, fun i hi => by have := h i (by omega); have := e i (by omega); omega⟩

lemma ascent_avoid (C : ℕ) :
    ∃ T, ∀ i, T ≤ w.a i → ∀ d e, 2 ≤ d → d ≤ C → 2 ≤ e → e ≤ C →
      d ∣ w.rem (i+1) → e ∣ w.a i → False := by
  obtain ⟨n,hn⟩ := w.tail (w.D*C*C)
  let T := 1 + ∑ j ∈ Finset.range (n+3), w.a j
  refine ⟨T, ?_⟩
  intro i hi d e hd hdc he hec h1 h2
  have hi3 : n+3 ≤ i := by
    by_contra! h
    have := Finset.single_le_sum (f := w.a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    unfold T at hi
    omega
  have hmult := Nat.mul_le_mul (Nat.mul_le_mul_left w.D hdc) hec
  have hv : 2 ≤ w.D*d*e := by
    have := w.two
    have : 2 ≤ w.D*d := by nlinarith
    nlinarith
  have hm := w.blocked (i:=i+1) (by omega) hd h1 hv
    (hmult.trans_lt (hn _ (by omega))) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [Nat.add_sub_cancel] at hm
  have h3 : e ∣ w.a i % (w.D*d*e) := (Nat.dvd_mod_iff (dvd_mul_left _ _)).mpr h2
  rw [hm] at h3
  have := Nat.le_of_dvd (by decide : 0 < 1) h3
  omega


lemma regular.lt {i C : ℕ} (h : w.regular C i) : w.rem i < w.a (i-1) :=
  Nat.mod_lt _ (by have := w.pos (i:=i-1) (by have := h.1; omega); omega)

lemma regular.small {i C : ℕ} (h : w.regular C i) (hn : ¬ (w.a i).Prime) :
    ∃ d, 2 ≤ d ∧ d ≤ C ∧ d ∣ w.a i := by
  obtain ⟨hi,hp,⟨d,he⟩,hm⟩ := h
  have ht := hp.two_le
  have hd : d ≤ C := Nat.le_of_mul_le_mul_left
    (show w.rem i * d ≤ w.rem i * C by rw [← he, mul_comm]; exact hm) (by omega)
  have ha := w.pos (i:=i) (by omega)
  refine ⟨d,?_,hd,he.symm ▸ dvd_mul_left _ _⟩
  by_contra! h1
  interval_cases d
  · simp at he; omega
  · simp at he; exact hn (he.symm ▸ hp)

structure Shape (i : ℕ) : Prop where
  idx : 3 ≤ i
  val : 2 < w.a i
  rbig : 2 < w.rem i
  prime : (w.rem i).Prime
  dvd : w.rem i ∣ w.a i
  oddprev : 2 ∣ w.a i → ¬ 2 ∣ w.a (i-1)
  fall : ¬ (w.a i).Prime → w.a (i+1) < w.a i

lemma shapes (K : ℕ) (hk : 1 ≤ K) :
    ∃ T, ∀ i, T ≤ w.a i → w.a (i-1) ≤ K*w.a i → w.Shape i := by
  obtain ⟨C,hc,reg⟩ := w.regularity K hk
  obtain ⟨B,hb⟩ := w.ascent_avoid C
  refine ⟨B+2*C+3, ?_⟩
  intro i hi hy
  have h := reg i (by omega) hy
  have hi3 := h.1
  have hrbig : 2 < w.rem i := by
    by_contra! hf
    have := h.2.2.2.trans (Nat.mul_le_mul_left C hf)
    rw [mul_two] at this
    omega
  refine ⟨hi3,by omega,hrbig,h.2.1,h.2.2.1,?_,?_⟩
  · intro he hf
    apply hb i (by omega) 2 2 le_rfl hc le_rfl hc _ he
    unfold rem
    rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel]
    exact (Nat.dvd_mod_iff he).mpr hf
  · intro hn
    by_contra! hle
    have hlt : w.a i < w.a (i+1) := by
      by_contra! hge
      have := w.inj (i:=i) (j:=i+1) (by omega) (by omega) (by omega)
      omega
    have hnext := reg (i+1) (by omega) (by
      rw [Nat.add_sub_cancel]
      exact hle.trans (Nat.le_mul_of_pos_left _ hk))
    have hsmall := regular.lt w hnext
    rw [Nat.add_sub_cancel] at hsmall
    have hn' : ¬ (w.a (i+1)).Prime := by
      intro p
      rcases (Nat.dvd_prime p).mp hnext.2.2.1 with h1|h1
      · have := hnext.2.1.two_le; omega
      · omega
    obtain ⟨d,hd,hcd,hda⟩ := regular.small w h hn
    obtain ⟨e,he,hce,hea⟩ := regular.small w hnext hn'
    apply hb (i+1) (by omega) d e hd hcd he hce _ hea
    unfold rem
    rw [show i+1+1-2=i by omega, Nat.add_sub_cancel, Nat.mod_eq_of_lt hlt]
    exact hda

-- Select a prefix whose maximum dwarfs all fixed thresholds.
structure Frame where
  N : ℕ
  M : ℕ
  maxAt : ∃ i, i ≤ N ∧ w.a i = M
  bound : ∀ i ≤ N, w.a i ≤ M
  positive : 10 < M
  shape : ∀ i ≤ N, M ≤ 2*w.a i → w.Shape i
  same : ∀ i ≤ N, M ≤ 2*w.a i → ∀ j ≤ N, M ≤ 2*w.a j → w.rem i ∣ w.a j → w.rem j = w.rem i
  near : ∀ i ≤ N, M ≤ 2*w.a i → ∀ j ≤ N+1, w.rem i ≤ w.a j → w.Shape j

lemma frame : Nonempty (w.Frame) := by
  obtain ⟨C,hc,reg⟩ := w.regularity 2 (by decide)
  obtain ⟨T,ht⟩ := w.shapes (2*C) (by omega)
  obtain ⟨N,hn⟩ := w.tail (2*C*T+2*C+10+2*(C*C))
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (N+1)) w.a
    ⟨N,Finset.mem_range.mpr (by omega)⟩
  have hb : ∀ j ≤ N, w.a j ≤ w.a i :=
    fun j hj => hm _ (Finset.mem_range.mpr (by omega))
  have hm0 := (hn N le_rfl).trans_le (hb N le_rfl)
  have hs : ∀ j ≤ N+1, w.a i ≤ 2*C*w.a j → w.Shape j := by
    intro j hj hjm
    apply ht j _ ((hb (j-1) (by omega)).trans hjm)
    by_contra! h
    have := Nat.mul_le_mul_left (2*C) h.le
    omega
  refine ⟨⟨N,w.a i,⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),rfl⟩,hb,by omega,?_,?_,?_⟩⟩
  · intro j hj h
    apply hs j (by omega)
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  · intro k hk hl j hj hmj hd
    have sk := reg k (by omega) ((hb (k-1) (by omega)).trans hl)
    have sj := reg j (by omega) ((hb (j-1) (by omega)).trans hmj)
    have hbig : C < w.rem k := by
      by_contra! h
      have := sk.2.2.2.trans (Nat.mul_le_mul_left C h)
      omega
    obtain ⟨d,he⟩ := sj.2.2.1
    have hjp := sj.2.1.two_le
    have hle : d ≤ C := Nat.le_of_mul_le_mul_left
      (show w.rem j * d ≤ w.rem j * C by rw [← he, mul_comm]; exact sj.2.2.2) (by omega)
    rw [he] at hd
    rcases sk.2.1.dvd_mul.mp hd with hd|hd
    · exact (((Nat.dvd_prime sj.2.1).mp hd).resolve_left (by omega)).symm
    · have hpos : 0 < d := by
        by_contra! h
        rw [show d=0 by omega,mul_zero] at he
        omega
      have := Nat.le_of_dvd hpos hd
      omega
  · intro k hk hl j hj hr
    have hkreg := reg k (by omega) ((hb (k-1) (by omega)).trans hl)
    apply hs _ hj
    rw [Nat.mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left 2 (hkreg.2.2.2.trans (Nat.mul_le_mul_left C hr)))

variable {w : Walk}

lemma oddprime {p : ℕ} (hp : p.Prime) (h : 2 < p) : ¬ 2 ∣ p := by
  intro d
  have := (Nat.dvd_prime hp).mp d
  omega

lemma Shape.rlt {i : ℕ} (s : w.Shape i) : w.rem i < w.a (i-1) :=
  Nat.mod_lt _ (by have := w.pos (i:=i-1) (by have := s.idx; omega); omega)

lemma Shape.notprime {i : ℕ} (s : w.Shape i) (h : w.a (i-1) < w.a i) :
    ¬(w.a i).Prime := by
  intro p
  have := (Nat.dvd_prime p).mp s.dvd
  have := s.rbig
  have := s.rlt
  omega

-- If a prime v is still unused, taking 2v via v would need an even
-- predecessor. Consecutive even terms have been excluded at this scale.
lemma no_double {i j : ℕ} (hj : 1 ≤ j) (hij : i < j) (s : w.Shape i)
    (pv : (w.a j).Prime) (he : w.a i = 2*w.a j) : False := by
  have hr := s.dvd
  rw [he] at hr
  rcases s.prime.dvd_mul.mp hr with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := s.rbig
    omega
  have er := ((Nat.dvd_prime pv).mp h).resolve_left (by have := s.rbig; omega)
  have h1 : w.a (i-1) % w.a j = 1 := by
    by_contra hn
    have hv := pv.two_le
    obtain ⟨k,hk,hki,heq⟩ := w.earlier s.idx (by omega : w.a j < w.a i)
      hv (by rw [er]) (dvd_refl _) hv hn
    have := w.inj hk hj heq
    omega
  have ho := s.oddprev (by rw [he]; exact dvd_mul_right _ _)
  have h2 := w.guard_ne (i:=i) (by have := s.idx; omega)
  rw [he] at h2
  have d := minus_one h1
  have dd : 2 ∣ w.a (i-1) - 1 := by omega
  apply h2
  exact mod_one (w.pos (by have := s.idx; omega)) (by have := pv.two_le; omega)
    ((show Nat.Coprime 2 (w.a j) by
      have hne : 2 ≠ w.a j := by
        intro e
        have := s.rbig
        omega
      exact (Nat.coprime_primes Nat.prime_two pv).mpr hne).mul_dvd_of_dvd_of_dvd dd d)

structure Peak (w : Walk) (i : ℕ) : Prop where
  shape : w.Shape i
  rise : w.a (i-1) < w.a i
  odd : ¬ 2 ∣ w.a i
  nextlow : w.a (i+1) < w.a i
  nexthi : 2*w.a (i-1) ≤ w.a (i+1)
  nextdvd : w.a (i-1) ∣ w.a (i+1)
  prev : ∃ j, 1 ≤ j ∧ j < i ∧ w.a j + w.rem i = w.a i ∧ 2 ∣ w.a j

lemma Frame.peak (f : w.Frame) {i : ℕ} (hi : i ≤ f.N) (hm : f.M ≤ 2*w.a i)
    (hr : w.a (i-1) < w.a i) : Peak w i := by
  have s := f.shape i hi hm
  have hi3 := s.idx
  have hl := s.rlt
  have ps := f.near i hi hm (i-1) (by omega) hl.le
  have hp : (w.a (i-1)).Prime := by
    by_contra h
    have := ps.fall h
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  have hn := s.fall (s.notprime hr)
  have hg := w.valid.2.2.2 (i+1) (by omega)
  rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel, Nat.mod_eq_of_lt hr] at hg
  have hd : w.a (i-1) ∣ w.a (i+1) := by
    have he := ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (w.a (i+1)) (w.a (i-1)))).resolve_left
      (by omega)
    have hd0 := Nat.gcd_dvd_left (w.a (i+1)) (w.a (i-1))
    rwa [he] at hd0
  have h2 : 2*w.a (i-1) ≤ w.a (i+1) := by
    by_contra! h
    have he := Nat.eq_of_dvd_of_lt_two_mul (by have := w.pos (i:=i+1) (by omega); omega) hd h
    have := w.inj (i:=i+1) (j:=i-1) (by omega) (by omega) he
    omega
  have ho : ¬ 2 ∣ w.a i := by
    intro he
    have hnshape := f.near i hi hm
    have hmod : w.a i % (2*w.a (i-1)) ≠ 1 := by
      intro hh
      have ht := (Nat.dvd_mod_iff (dvd_mul_right 2 (w.a (i-1)))).mpr he
      rw [hh] at ht
      omega
    have hneq : 2*w.a (i-1) ≠ w.a (i+1) := by
      intro e
      have hnext : 2 ∣ w.a (i+1) := by omega
      have hsh := hnshape (i+1) (by omega) (by omega)
      have := hsh.oddprev hnext
      rw [Nat.add_sub_cancel] at this
      contradiction
    have hr1 : w.rem (i+1) = w.a (i-1) := by
      unfold rem
      rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel, Nat.mod_eq_of_lt hr]
    obtain ⟨j,hj,hji,hjv⟩ := w.earlier (i:=i+1) (by omega) (by omega : 2*w.a (i-1) < w.a (i+1))
      hp.two_le (by rw [hr1]) (dvd_mul_left _ _) (by omega) (by rwa [Nat.add_sub_cancel])
    have hji' : j < i-1 := by
      by_contra! h
      rcases (show j = i-1 ∨ j = i by omega) with rfl|rfl <;> omega
    exact no_double (by omega) hji' (hnshape j (by omega) (by omega)) hp hjv
  refine ⟨s,hr,ho,hn,h2,hd,?_⟩
  have hro := oddprime s.prime s.rbig
  have hrp := s.rbig
  have hv : 2 ≤ w.a i - w.rem i := by omega
  have hdiv := Nat.dvd_sub s.dvd (dvd_refl (w.rem i))
  obtain ⟨j,hj,hji,e⟩ := w.earlier hi3 (by omega : w.a i - w.rem i < w.a i)
    s.prime.two_le (dvd_refl _) hdiv hv (by rw [Nat.mod_eq_of_lt (by omega)]; have := ps.val; omega)
  exact ⟨j,hj,hji,by omega,by omega⟩

lemma Peak.triple {i : ℕ} (h : Peak w i) : 3*w.rem i ≤ w.a i := by
  have hlt := h.shape.rlt
  have hl := h.nextlow
  have hb := h.nexthi
  obtain ⟨k,hk⟩ := h.shape.dvd
  have hk3 : 3 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp [mul_two] at hk <;> omega
  have := Nat.mul_le_mul_left (w.rem i) hk3
  rw [mul_comm _ 3, ← hk] at this
  exact this

structure Top {w : Walk} (f : w.Frame) where
  e : ℕ
  le : e ≤ f.N
  ev : 2 ∣ w.a e
  limit : ∀ i ≤ f.N, 2 ∣ w.a i → w.a i ≤ w.a e
  size : 2*f.M ≤ 3*w.a e

lemma Frame.top (f : w.Frame) : Nonempty (Top f) := by
  obtain ⟨i,hi,he⟩ := f.maxAt
  have s := f.shape i hi (by omega)
  have hi3 := s.idx
  have hlt : w.a (i-1) < w.a i := by
    have := f.bound (i-1) (by omega)
    by_contra! h
    have := w.inj (i:=i-1) (j:=i) (by omega) (by omega) (by omega)
    omega
  have hp := f.peak hi (by omega) hlt
  obtain ⟨j,_,hj,hje,hjeven⟩ := hp.prev
  let S := (Finset.range (f.N+1)).filter (fun k => 2 ∣ w.a k)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjeven⟩
  obtain ⟨e,hmem,hmax⟩ := Finset.exists_max_image S w.a ⟨j,hjS⟩
  obtain ⟨heN,hev⟩ := Finset.mem_filter.mp hmem
  have het := Finset.mem_range.mp heN
  have := hmax j hjS
  have := hp.triple
  exact ⟨⟨e,by omega,hev,fun k hk hk2 =>
    hmax k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk2⟩),by omega⟩⟩

variable {f : w.Frame}

-- An even multiple near the top can be triggered only by the prime itself
-- two places earlier, or by a difference that would require a larger even term.
lemma Top.even_step (t : Top f) {i : ℕ} (hi : i ≤ f.N) (hm : f.M < 2*w.a i)
    (hev : 2 ∣ w.a i) (he : w.a t.e < w.a i + w.rem i) :
    w.a (i-2) = w.rem i ∧ Peak w (i-1) ∧
    (w.a i = 2*w.rem i ∨ w.a i + w.rem i < w.a (i-1)) := by
  have s := f.shape i hi hm.le
  have hi3 := s.idx
  have ho := s.oddprev hev
  have hx : w.a i < w.a (i-1) := by
    by_contra! hge
    have hh : w.a (i-1) < w.a i := by omega
    exact (f.peak hi hm.le hh).odd hev
  have hodd := oddprime s.prime s.rbig
  have hw := f.bound (i-2) (by omega)
  have hr : w.a (i-2) = w.rem i := by
    unfold rem
    by_cases hh : w.a (i-2) < w.a (i-1)
    · exact (Nat.mod_eq_of_lt hh).symm
    have hsub : w.rem i = w.a (i-2) - w.a (i-1) := by
      unfold rem
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have := t.limit (i-2) (by omega) (by omega)
    omega
  have hlt := s.rlt
  have hpeak := f.peak (i:=i-1) (by omega) (by omega)
    (by rw [show i-1-1=i-2 by omega]; omega)
  refine ⟨hr,hpeak,?_⟩
  have hr2 := s.rbig
  have hdiv : 2*w.rem i ∣ w.a i :=
    ((Nat.coprime_primes Nat.prime_two s.prime).mpr (by omega)).mul_dvd_of_dvd_of_dvd hev s.dvd
  have hz := s.val
  have hl := Nat.le_of_dvd (show 0 < w.a i by omega) hdiv
  by_cases h : w.a i = 2*w.rem i
  · exact Or.inl h
  right
  have hmod : w.a (i-1) % (2*w.rem i) = 1 := by
    by_contra hg
    obtain ⟨j,hj,hji,hjv⟩ := w.earlier hi3 (by omega : 2*w.rem i < w.a i)
      s.prime.two_le (dvd_refl _) (dvd_mul_left _ _) (by omega) hg
    have hj2 : j < i-2 := by
      by_contra! hle
      have hcases : j = i-2 ∨ j = i-1 := by omega
      rcases hcases with e|e <;> rw [e] at hjv <;> omega
    have hp : (w.a (i-2)).Prime := hr.symm ▸ s.prime
    exact no_double (by omega) hj2 (f.near i hi hm.le j (by omega) (by omega)) hp (by omega)
  have hne := w.guard_ne (i:=i) (by omega)
  by_contra! hle
  have hh := Nat.mod_mod_of_dvd (w.a (i-1)) hdiv
  rw [hmod, Nat.mod_eq_sub_mod hx.le, Nat.mod_eq_of_lt (show w.a (i-1) - w.a i < w.a i by omega), Nat.mod_eq_of_lt (by omega)] at hh
  rw [Nat.mod_eq_sub_mod hx.le, Nat.mod_eq_of_lt (by omega)] at hne
  contradiction

-- Each peak above the largest even value has multiplier exactly three.
lemma Top.triples (t : Top f) (i : ℕ) (hi : i ≤ f.N)
    (ht : w.a t.e < w.a i) (hp : Peak w i) : w.a i = 3*w.rem i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra hne
    have hl := hp.triple
    have h4 : 4*w.rem i ≤ w.a i := by
      obtain ⟨k,hk⟩ := hp.shape.dvd
      have hk4 : 4 ≤ k := by
        by_contra! hh
        interval_cases k <;> omega
      have := Nat.mul_le_mul_left (w.rem i) hk4
      rw [mul_comm _ 4, ← hk] at this
      exact this
    obtain ⟨j,hj,hji,hje,hev⟩ := hp.prev
    have hsize := t.size
    have hm : f.M < 2*w.a j := by omega
    have sj := f.shape j (by omega) hm.le
    have he : w.rem j = w.rem i := by
      have hdiv := Nat.dvd_sub hp.shape.dvd (dvd_refl (w.rem i))
      rw [← hje, Nat.add_sub_cancel] at hdiv
      exact f.same i hi (by omega) j (by omega) hm.le hdiv
    obtain ⟨ha,hb,hc⟩ := t.even_step (i:=j) (by omega) hm hev (by omega)
    have hx := hb.shape.rlt
    rw [show j-1-1=j-2 by omega] at hx
    have := ih (j-1) (by omega) (by omega) (by omega) hb
    omega

lemma Top.after (t : Top f) {i : ℕ} (hi : i ≤ f.N) (ht : w.a t.e < w.a i)
    (hp : Peak w i) : w.a (i+1) = 2*w.a (i-1) := by
  have he := t.triples i hi ht hp
  have hlt := hp.shape.rlt
  have hhi := hp.nexthi
  have hlo := hp.nextlow
  obtain ⟨k,hk⟩ := hp.nextdvd
  have h3 : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (w.a (i-1)) h
    omega
  interval_cases k <;> simp [mul_two] at hk <;> omega

lemma Top.high (t : Top f) (i : ℕ) (hi : i ≤ f.N) (ht : w.a t.e < w.a i) :
    Peak w i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have := t.size
    have hm : f.M ≤ 2*w.a i := by omega
    have h3 := (f.shape i hi hm).idx
    apply f.peak hi hm
    by_contra! h
    have hne : w.a i ≠ w.a (i-1) := by
      intro he
      have := w.inj (i:=i) (j:=i-1) (by omega) (by omega) he
      omega
    have hp := ih (i-1) (by omega) (by omega) (by omega)
    have h2 := t.after (i:=i-1) (by omega) (by omega) hp
    rw [Nat.sub_add_cancel (by omega)] at h2
    have := t.limit i hi (by omega)
    omega

lemma Top.impossible (t : Top f) : False := by
  have hm := t.size
  have hm0 := f.positive
  have hbig : f.M < 2*w.a t.e := by omega
  have s := f.shape t.e t.le hbig.le
  have h3 := s.idx
  have hr := s.rbig
  have hn := t.le
  obtain ⟨ha,hb,hc⟩ := t.even_step t.le hbig t.ev (by omega)
  have hb1 := hb.shape.rlt
  rw [show t.e-1-1=t.e-2 by omega] at hb1
  have he : w.a t.e = 2*w.rem t.e := by
    rcases hc with h|h
    · exact h
    obtain ⟨j,_,hj,hjv,hev⟩ := hb.prev
    have := t.limit j (by omega) hev
    omega
  have sv := f.near t.e hn hbig.le (t.e-2) (by omega) ha.ge
  have hj3 := sv.idx
  have hprime : (w.a (t.e-2)).Prime := ha.symm ▸ s.prime
  have hvr := ((Nat.dvd_prime hprime).mp sv.dvd).resolve_left (by have := sv.rbig; omega)
  have hx := sv.rlt
  rw [show t.e-2-1=t.e-3 by omega] at hx
  unfold rem at hvr
  rw [show t.e-2-2=t.e-4 by omega, show t.e-2-1=t.e-3 by omega] at hvr
  have hx' : w.a (t.e-2) < w.a (t.e-3) := by
    unfold rem at hx
    rw [show t.e-2-2=t.e-4 by omega, show t.e-2-1=t.e-3 by omega] at hx
    omega
  have hge : w.a (t.e-3) ≤ w.a (t.e-4) := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at hvr
    have := w.inj (i:=t.e-4) (j:=t.e-2) (by omega) (by omega) hvr
    omega
  have hlarge : w.a t.e < w.a (t.e-4) := by
    rw [Nat.mod_eq_sub_mod hge] at hvr
    have := Nat.mod_le (w.a (t.e-4)-w.a (t.e-3)) (w.a (t.e-3))
    omega
  have hp := t.high (t.e-4) (by omega) hlarge
  have htr := t.triples _ (by omega) hlarge hp
  have hd := t.after (by omega) hlarge hp
  rw [show t.e-4+1=t.e-3 by omega] at hd
  have hh := hp.shape.rlt
  have := t.limit (t.e-3) (by omega) (by omega)
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hvr
  omega

end Walk
end RemainderWalk

open RemainderWalk OMA.R_oeis_a377078_R1

theorem OMA.solution : OMA.R_oeis_a377078_R1.H1 := by
  intro a ha p hp N
  by_contra! h
  let B := 1 + ∑ j ∈ Finset.range (N+1), a j
  have hb : 1 ≤ B := by unfold B; omega
  have hp2 := hp.two_le
  have hD : 2 ≤ p*B := by nlinarith
  have hmiss : ∀ i, 1 ≤ i → ¬ p*B ∣ a i := by
    intro i hi hd
    by_cases hle : i ≤ N
    · have hs := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (show i < N+1 by omega))
      have hl := Nat.le_of_dvd ((lex_valid _ ha).2.2.1 i hi) hd
      have hB : B ≤ p*B := by nlinarith
      unfold B at hB hl
      omega
    · exact h i (by omega) (dvd_trans (dvd_mul_right p B) hd)
  let w : Walk := ⟨a,ha,p*B,hD,hmiss⟩
  obtain ⟨f⟩ := w.frame
  obtain ⟨t⟩ := f.top
  exact t.impossible
