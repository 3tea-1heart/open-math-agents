import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/concludeTop/chkE/pL/srch framework for 3 * 5^e5 * 7 * 43^e43 * 4 primes (depth-15 H1).

open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) &&
      testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (mp : 0 < M) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  have vM : v ≤ M := Nat.le_of_dvd mp dvd
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,dB,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have lt2 : d*v < B*M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right dB pos) (Nat.mul_le_mul_left B vM)
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) lt2 bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma sig_pow_succ {s : ℕ} (hs : s.Prime) (h : ℕ) :
    sig (s^(h+1)) = 1 + s * sig (s^h) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hs, Nat.sum_divisors_prime_pow hs,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sig_eq (n : ℕ) : sig n = ∑ i ∈ n.properDivisors, i + n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma sig_ge (B M : ℕ) (hM : 0 < M) (hB : 0 < B) : sig B * M ≤ sig (B*M) := by
  unfold sig
  rw [Finset.sum_mul]
  have inj : Set.InjOn (fun d => d*M) (B.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hM hxy
  rw [← Finset.sum_image (f := fun x => x) (g := fun d => d*M) (fun x hx y hy h => inj hx hy h)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  have := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul this.1 (dvd_refl M), by positivity⟩

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private def geo (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo q e * q + 1

private lemma sig_pow_geo {q : ℕ} (hq : q.Prime) : ∀ e, sig (q^e) = geo q e
  | 0 => by simp [sig, geo]
  | e+1 => by rw [sig_pow_succ hq, sig_pow_geo hq e, geo]; ring

private lemma geo_mul (q : ℕ) (hq : 1 ≤ q) : ∀ e, (q - 1) * geo q e + 1 = q^(e+1)
  | 0 => by simp [geo]; omega
  | e+1 => by
    have ih := geo_mul q hq e
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q-1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    simp only [geo]
    rw [pow_succ, ← ih]; ring

private lemma pow_le_geo (q : ℕ) : ∀ e, q^e ≤ geo q e
  | 0 => by simp [geo]
  | e+1 => by
    have := pow_le_geo q e
    rw [geo, pow_succ]; nlinarith

private lemma mem_pd {x n : ℕ} (hd : x ∣ n) (hlt : x < n) : x ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, hlt⟩

private lemma nearPerfect {m s h : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (ab : 2*(m*s^h) < sig (m*s^h)) : 2*m*(s-1) < s * sig m := by
  have s2 : 2 ≤ s := sP.two_le
  have copp : Nat.Coprime m (s^h) := Nat.Coprime.pow_right _ cop
  rw [sig_mul copp, sig_pow_geo sP] at ab
  have g := geo_mul s (by omega) h
  rw [pow_succ] at g
  set A := geo s h
  set T := s^h
  set sm := sig m
  have k1 : 2*(m*T)*(s-1) < sm*A*(s-1) := Nat.mul_lt_mul_of_pos_right ab (by omega)
  have k2 : sm*A*(s-1) ≤ sm*(s*T) := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm A]
    have : T*s = s*T := mul_comm _ _
    omega
  have k3 : (2*m*(s-1))*T < (s*sm)*T := by
    calc (2*m*(s-1))*T = 2*(m*T)*(s-1) := by ring
      _ < sm*A*(s-1) := k1
      _ ≤ sm*(s*T) := k2
      _ = (s*sm)*T := by ring
  exact Nat.lt_of_mul_lt_mul_right k3

private lemma concludeTopD {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 71 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 72*L ≤ 70*S)
    (big_or_D : (s+2)*L ≤ S*M ∨ ¬ (0 < 2*(B*M) - sig (B*M) ∧ 2*(B*M) - sig (B*M) ≤ 38))
    (hD_imp : ¬ ((s+2)*L ≤ S*M) → 0 < 2*(B*M) - sig (B*M) → 2*(B*M) - sig (B*M) ≤ 38)
    (hfull : ∀ z : Finset ℕ, (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → K+2*L ≤ wt z → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) → hits b E)
    (hw : (B*M*s^h).Weird) (defi : ∀ d ∈ (B*M*s^h).properDivisors, d.Deficient) : False := by
  classical
  have np : 0 < B*M*s^h := hw.1.pos
  have spos : 0 < s := sP.pos
  have mpos : 0 < B*M := Nat.pos_of_mul_pos_right np
  have Bpos : 0 < B := Nat.pos_of_mul_pos_right mpos
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have mn : B*M < B*M*s^h := by
    have : B*M*1 < B*M*s^h := Nat.mul_lt_mul_of_pos_left (by omega) mpos
    simpa using this
  let m := B*M
  have defm_d : m.Deficient := defi m (Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, mn⟩)
  have defm_sig : sig m < 2*m := by unfold Nat.Deficient at defm_d; have := sig_eq m; omega
  have big : (s+2)*L ≤ S*M := by
    rcases big_or_D with hbig | hnotD
    · exact hbig
    · by_contra hnb
      exact hnotD ⟨Nat.sub_pos_of_lt defm_sig, hD_imp hnb (Nat.sub_pos_of_lt defm_sig)⟩
  let family := m.properDivisors.powerset.filter (fun u => band u L)
  have bsub : b ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨d1,d2⟩ := sb d hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left d1 M, ?_⟩
    exact lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right B mp)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr bsub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (hxl : x < B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx,hxl⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx mpos
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := hfull z closed (wi.trans (maxz b hmc))
  have allin : m.properDivisors ⊆ z := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨k,hk⟩ := xd
    have k2 : 3 ≤ k := by
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · rw [h0] at hk; simp at hk; omega
        · exact h0
      have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
      have kodd : Odd k := by
        have : Odd (x*k) := hk ▸ oddm
        exact (Nat.odd_mul.mp this).2
      rcases kodd with ⟨j,rfl⟩
      omega
    have x3 : 3*x ≤ B*M := by
      calc 3*x ≤ k*x := Nat.mul_le_mul_right x k2
        _ = B*M := by rw [mul_comm]; exact hk.symm
    have c1 := Nat.mul_le_mul_right M cap1
    have c2 := Nat.mul_le_mul_left (6*L) (show 1 ≤ M from mp)
    rw [mul_one] at c2
    apply closed x ⟨k,hk⟩ xl
    have : (B + 6*L)*M = B*M + 6*L*M := by ring
    have : 3*S*M = 3*(S*M) := by ring
    omega
  have zeq : z = m.properDivisors := Finset.Subset.antisymm hsub allin
  set P := ∑ i ∈ m.properDivisors, i with hPdef
  have wz : wt z = P := by rw [zeq]; rfl
  have bandP : band m.properDivisors L := zeq ▸ bz
  have wP : wt m.properDivisors = P := rfl
  have hsm : sig m = P + m := sig_eq m
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  obtain ⟨h',rfl⟩ : ∃ h', h = h'+1 := ⟨h-1, by omega⟩
  set n' := B*M*s^h' with hn'
  have nn : n = n'*s := by rw [hn, hn', pow_succ]; ring
  have n'lt : n' < n := by
    rw [nn]
    have : n'*1 < n'*s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simpa using this
  have n'mem : n' ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨s, nn⟩, n'lt⟩
  have dn' := defi n' n'mem
  unfold Nat.Deficient at dn'
  have sign' : sig n' + 1 ≤ 2*n' := by rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have Ebound : E1 + s ≤ sig (B*M) := by
    have t1 := Nat.mul_le_mul_left s sign'
    have t2 : s*(2*n') = 2*n := by rw [nn]; ring
    rw [mul_add, mul_one, t2] at t1
    omega
  change sig (B*M) = P + B*M at hsm
  have mdvd : B*M ∣ n := ⟨s^(h'+1), by rw [hn]⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    push_neg at c1 c2
    have Pbig : (s+2)*L ≤ P := big.trans PSM
    set T := E1 + L - P with hT
    set y0 := (T + s - 1)/s with hy0
    have dm := Nat.div_add_mod (T + s - 1) s
    have mlt := Nat.mod_lt (T + s - 1) spos
    have up0 : s*y0 ≤ T + s - 1 := by rw [hy0]; omega
    have lo0 : T ≤ s*y0 := by rw [hy0]; omega
    set y := max L y0 with hy
    have yL : L ≤ y := le_max_left _ _
    have y0y : y0 ≤ y := le_max_right _ _
    have sy_lo : T ≤ s*y := lo0.trans (Nat.mul_le_mul_left s y0y)
    have sL : s*L + L + L ≤ P := by
      have : (s+2)*L = s*L + L + L := by ring
      omega
    have sy_up : s*y + L ≤ E1 := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have : s ≤ s*L := Nat.le_mul_of_pos_right s (by omega)
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    have y_up : y + L ≤ P := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have m_le : B*M + 72*L ≤ 70*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (72*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 72*L)*M = B*M + 72*L*M := by ring
          have : 70*S*M = 70*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 71*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨X,hX,eX⟩ := bandP x xL (by rw [wP]; omega)
    obtain ⟨Y,hY,eY⟩ := bandP y yL (by rw [wP]; omega)
    let Ys := Y.image (fun d => s*d)
    have disj : Disjoint X Ys := by
      rw [Finset.disjoint_left]
      intro a ha hb'
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨ad,_⟩ := Nat.mem_properDivisors.mp (hX ha)
      have : s ∣ B*M := dvd_trans (dvd_mul_right s d) ad
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm cop) this
      exact sP.one_lt.ne' this
    have wYs : wt Ys = s * wt Y := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left spos h), Finset.mul_sum]
    refine ⟨X ∪ Ys, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h1|h1
      · exact pd_m_sub (hX h1)
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hY hd)
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · rw [hn, pow_succ]
          exact dvd_trans (Nat.mul_dvd_mul (dvd_refl s) dd) ⟨s^h', by ring⟩
        · rw [nn]
          have : s*d < s*(B*M) := Nat.mul_lt_mul_of_pos_left dl spos
          have : s*(B*M) ≤ n'*s := by
            rw [hn', mul_comm]
            exact Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by positivity))
          omega
    · show wt (X ∪ Ys) = E1
      rw [show wt (X ∪ Ys) = wt X + wt Ys from Finset.sum_union disj, wYs, eX, eY]
      omega
  obtain ⟨w,hw',e⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at e
  omega

private def chkE (Bd m sm p E : ℕ) : Bool :=
  if 2*m ≤ sm then true else
  if 2*m ≤ p*(2*m - sm) then true else
  (decide (sm ≤ E) || ((sm - E) % (2*m - sm) != 0) || decide ((sm - E)/(2*m - sm) < p) ||
      decide (Bd ≤ m * ((sm-E)/(2*m - sm)))) &&
  (decide (sm/(2*m - sm) + 1 < p) || decide (Bd ≤ m*(sm/(2*m - sm) + 1)*(sm/(2*m - sm) + 1)) ||
      decide (sm ≤ E) || ((sm - E) % (sm/(2*m - sm) + 1) != 0) ||
      (((sm-E)/(sm/(2*m - sm) + 1) + E) % (sm/(2*m - sm) + 1) != 0))

private lemma chkE_sound {Bd m s h p E : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s) (hh : 0 < h)
    (hps : p ≤ s) (top : m * s^h < Bd)
    (eqn : sig (m*s^h) = 2*(m*s^h) + E) (Epos : 0 < E)
    (defm : sig m < 2*m) (defn : sig (m*s^(h-1)) < 2*(m*s^(h-1)))
    (chk : chkE Bd m (sig m) p E = true) : False := by
  have np := nearPerfect sP cop (by omega : 2*(m*s^h) < sig (m*s^h))
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  simp only [Nat.add_sub_cancel] at defn
  rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_succ sP] at eqn
  rw [sig_mul (Nat.Coprime.pow_right _ cop)] at defn
  set sm := sig m with hsm
  set A := sig (s^h') with hA
  set T := s^h' with hT
  have hsT : s^(h'+1) = s*T := by rw [pow_succ, mul_comm]
  rw [hsT] at eqn top
  obtain ⟨D, hD⟩ : ∃ D, 2*m = sm + D := ⟨2*m - sm, by omega⟩
  have Dpos : 0 < D := by omega
  obtain ⟨Dn, hDn⟩ : ∃ Dn, 2*(m*T) = sm*A + Dn := ⟨2*(m*T) - sm*A, by omega⟩
  have Dnpos : 0 < Dn := by omega
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by have := sP.one_lt; omega⟩
  have r1 : 1 ≤ r := by have := sP.one_lt; omega
  simp only [Nat.add_sub_cancel] at np
  have key : sm = E + (r+1)*Dn := by
    have e1 : sm * (1 + (r+1)*A) = sm + (r+1)*(sm*A) := by ring
    have e2 : 2*(m*((r+1)*T)) = (r+1)*(2*(m*T)) := by ring
    have e3 : (r+1)*(2*(m*T)) = (r+1)*(sm*A) + (r+1)*Dn := by rw [hDn]; ring
    omega
  have e4 : 2*m*r = sm*r + D*r := by rw [hD]; ring
  have rD : D*r < sm := by
    have : sm*r + D*r < (r+1)*sm := by rw [← e4]; exact np
    have e5 : (r+1)*sm = sm*r + sm := by ring
    omega
  unfold chkE at chk
  rw [if_neg (by omega)] at chk
  have hD' : 2*m - sm = D := by omega
  rw [hD'] at chk
  have pD : p*D < 2*m := by
    have : p*D ≤ (r+1)*D := Nat.mul_le_mul_right D (by omega)
    have e6 : (r+1)*D = D*r + D := by ring
    omega
  rw [if_neg (by omega)] at chk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨c1, c2⟩ := chk
  have s30 : sm - E = (r+1)*Dn := by omega
  have rDn : 0 < (r+1)*Dn := Nat.mul_pos (by omega) Dnpos
  rcases Nat.eq_zero_or_pos h' with h0 | hpos
  · subst h0
    have T1 : T = 1 := by rw [hT]; simp
    have A1 : A = 1 := by rw [hA, T1]; simp [sig]
    rw [T1, A1] at hDn
    have DnD : Dn = D := by omega
    rw [DnD] at s30
    rcases c1 with ((c | c) | c) | c
    · omega
    · apply c; rw [s30]; simp
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c; omega
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c
      rw [T1] at top; simp only [mul_one] at top; omega
  · obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h'-1, by omega⟩
    have hA2 : A = 1 + (r+1) * sig ((r+1)^h'') := by rw [hA, sig_pow_succ sP]
    set A' := sig ((r+1)^h'') with hA'def
    set T' := (r+1)^h'' with hT'
    have hTT : T = (r+1)*T' := by rw [hT, hT', pow_succ]; ring
    have gm := geo_mul (r+1) (by omega) h''
    rw [← sig_pow_geo sP, ← hA'def, pow_succ] at gm
    simp only [Nat.add_sub_cancel] at gm
    rw [← hT'] at gm
    have A'ge : T' ≤ A' := by
      rw [hA'def, hT', sig_pow_geo sP]; exact pow_le_geo _ _
    have T'pos : 0 < T' := by rw [hT']; positivity
    have hA3 : A = A' + (r+1)*T' := by
      rw [hA2]
      have : (r+1)*A' = r*A' + A' := by ring
      have : T'*(r+1) = (r+1)*T' := by ring
      omega
    have lower : sm < (r+1)*D := by
      have e7 : 2*(m*T) = (sm + D)*((r+1)*T') := by rw [hTT, ← hD]; ring
      have e8 : (sm + D)*((r+1)*T') = sm*((r+1)*T') + D*(r+1)*T' := by ring
      have e9 : sm*A = sm*A' + sm*((r+1)*T') := by rw [hA3]; ring
      have e10 : sm*T' ≤ sm*A' := Nat.mul_le_mul_left _ A'ge
      have e11 : sm*T' < ((r+1)*D)*T' := by
        have : D*(r+1)*T' = ((r+1)*D)*T' := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right e11
    have sdiv : sm / D = r := by
      apply Nat.div_eq_of_lt_le
      · have : r*D = D*r := by ring
        omega
      · omega
    rw [sdiv] at c2
    have s30' : (sm - E) / (r+1) = Dn := by rw [s30, Nat.mul_div_cancel_left _ (by omega)]
    rcases c2 with ((((c | c) | c) | c) | c)
    · omega
    · have : m*(r+1)*(r+1) ≤ m*((r+1)*T) := by
        rw [hTT]
        have : (r+1) ≤ (r+1)*T' := Nat.le_mul_of_pos_right _ T'pos
        calc m*(r+1)*(r+1) = m*(r+1)*(r+1) := rfl
          _ ≤ m*(r+1)*((r+1)*T') := Nat.mul_le_mul_left _ this
          _ = m*((r+1)*((r+1)*T')) := by ring
      omega
    · omega
    · apply c; rw [s30]; simp
    · apply c
      rw [s30']
      have e12 : 2*(m*T) = sm*A + Dn := hDn
      rw [hTT, hA2, key] at e12
      have e13 : Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (r+1)*(2*m*T') := by
        rw [show Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (E + (r+1)*Dn)*(1 + (r+1)*A') + Dn by ring,
          ← e12]
        ring
      have e14 : (Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A')) % (r+1) = 0 := by
        rw [e13]; simp
      rwa [Nat.add_mul_mod_self_left] at e14

private def eLoop (T W q F S : ℕ) (k : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, qk, sq => if W*qk < T then k (F*qk) (S*sq) && eLoop T W q F S k f (qk*q) (sq*q+1) else true

private lemma eLoop_sound {T W q F S : ℕ} {k : ℕ → ℕ → Bool} (hq : 1 ≤ q) :
    ∀ f e, eLoop T W q F S k f (q^e) (geo q e) = true →
      ∀ j, W*q^(e+j) < T → k (F*q^(e+j)) (S*geo q (e+j)) = true := by
  intro f
  induction f with
  | zero => intro e h; simp [eLoop] at h
  | succ f ih =>
    intro e h j hj
    simp only [eLoop] at h
    by_cases hb : W*q^e < T
    · rw [if_pos hb] at h
      simp only [Bool.and_eq_true] at h
      rcases j with _ | j
      · simpa using h.1
      · have h2 : eLoop T W q F S k f (q^(e+1)) (geo q (e+1)) = true := by
          rw [pow_succ]; exact h.2
        have := ih (e+1) h2 j (by rw [show e+1+j = e+(j+1) by omega]; exact hj)
        rwa [show e+1+j = e+(j+1) by omega] at this
    · exfalso; apply hb
      have : q^e ≤ q^(e+j) := Nat.pow_le_pow_right hq (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left W this) hj

private def start0 : Finset ℕ := {25,21,15,7,5,3,1}
private lemma init0 : band start0 18 := by
  intro i lo hi
  change i+18 ≤ 77 at hi
  have u : i ≤ 59 := by omega
  interval_cases i
  · exact ⟨{3,15},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{7,15},by decide,by decide⟩
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{5,21},by decide,by decide⟩
  · exact ⟨{5,7,15},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{3,5,21},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{3,7,21},by decide,by decide⟩
  · exact ⟨{7,25},by decide,by decide⟩
  · exact ⟨{5,7,21},by decide,by decide⟩
  · exact ⟨{1,5,7,21},by decide,by decide⟩
  · exact ⟨{3,7,25},by decide,by decide⟩
  · exact ⟨{15,21},by decide,by decide⟩
  · exact ⟨{1,15,21},by decide,by decide⟩
  · exact ⟨{1,5,7,25},by decide,by decide⟩
  · exact ⟨{3,15,21},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{5,15,21},by decide,by decide⟩
  · exact ⟨{1,5,15,21},by decide,by decide⟩
  · exact ⟨{7,15,21},by decide,by decide⟩
  · exact ⟨{3,5,15,21},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{21,25},by decide,by decide⟩
  · exact ⟨{7,15,25},by decide,by decide⟩
  · exact ⟨{5,7,15,21},by decide,by decide⟩
  · exact ⟨{3,21,25},by decide,by decide⟩
  · exact ⟨{3,7,15,25},by decide,by decide⟩
  · exact ⟨{5,21,25},by decide,by decide⟩
  · exact ⟨{5,7,15,25},by decide,by decide⟩
  · exact ⟨{7,21,25},by decide,by decide⟩
  · exact ⟨{3,5,21,25},by decide,by decide⟩
  · exact ⟨{3,5,7,15,25},by decide,by decide⟩
  · exact ⟨{3,7,21,25},by decide,by decide⟩
  · exact ⟨{1,3,7,21,25},by decide,by decide⟩
  · exact ⟨{5,7,21,25},by decide,by decide⟩
  · exact ⟨{1,5,7,21,25},by decide,by decide⟩

private lemma small_hits0 (E : ℕ) (h0 : 0 < E) (h1 : E < 18)
    (hE : ¬ (E = 2 ∨ E = 14 ∨ E = 17)) : hits start0 E := by
  interval_cases E
  · exact ⟨{1},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{7},by decide,by decide⟩
  · exact ⟨{3,5},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{1,3,7},by decide,by decide⟩
  · exact ⟨{5,7},by decide,by decide⟩
  · exact ⟨{1,5,7},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{15},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exfalso; exact hE (by simp)

private def okm (chk7 : Bool) (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 43 != 0 && (!chk7 || x % 7 != 0)

private lemma okm_true {x N E sR : ℕ} {chk7 : Bool} (dN : 4515 ∣ N) (eq : x * sR = 2*N + E)
    (hE : (chk7 = true ∧ E = 2) ∨ (chk7 = false ∧ E = 14)) : okm chk7 x = true := by
  have d3 : 3 ∣ N := dvd_trans ⟨1505, by norm_num⟩ dN
  have d5 : 5 ∣ N := dvd_trans ⟨903, by norm_num⟩ dN
  have d7 : 7 ∣ N := dvd_trans ⟨645, by norm_num⟩ dN
  have d43 : 43 ∣ N := dvd_trans ⟨105, by norm_num⟩ dN
  have nd3 : x % 3 ≠ 0 := fun h => by
    have h1 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR
    have h2 := dvd_mul_of_dvd_right d3 2
    rcases hE with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (have := (Nat.dvd_add_right h2).mp (eq ▸ h1); omega)
  have nd5 : x % 5 ≠ 0 := fun h => by
    have h1 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR
    have h2 := dvd_mul_of_dvd_right d5 2
    rcases hE with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (have := (Nat.dvd_add_right h2).mp (eq ▸ h1); omega)
  have nd43 : x % 43 ≠ 0 := fun h => by
    have h1 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR
    have h2 := dvd_mul_of_dvd_right d43 2
    rcases hE with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (have := (Nat.dvd_add_right h2).mp (eq ▸ h1); omega)
  simp only [okm, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨nd3, nd5⟩, nd43⟩, ?_⟩
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · right
    intro h
    have h1 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR
    have h2 := dvd_mul_of_dvd_right d7 2
    have := (Nat.dvd_add_right h2).mp (eq ▸ h1); omega
  · left; rfl

private def PL : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 69 ≤ p) :
    Nat.gcd p 1309720258513377842646515 = 1 := by
  have hd : PL.prod = 1309720258513377842646515 := by decide
  rw [← hd]
  have h1 : ∀ q ∈ PL, q.Prime := by decide
  have h2 : ∀ q ∈ PL, q < p := fun q hq => lt_of_le_of_lt (by
    have : ∀ x ∈ PL, x ≤ 67 := by decide
    exact this q hq) (by omega)
  suffices ∀ (L : List ℕ), (∀ q ∈ L, q.Prime ∧ q < p) → Nat.gcd p L.prod = 1 from
    this PL (fun q hq => ⟨h1 q hq, h2 q hq⟩)
  intro L
  induction L with
  | nil => intro _; simp
  | cons q qs ih =>
    intro hq
    simp only [List.prod_cons]
    have c1 : Nat.Coprime p q := (Nat.coprime_primes hp (hq q (by simp)).1).mpr (by have := (hq q (by simp)).2; omega)
    have c2 : Nat.Coprime p qs.prod := ih (fun x hx => hq x (by simp [hx]))
    exact c1.mul_right c2

private lemma sig22575 : sig 22575 = 43648 := by
  have c1 : Nat.Coprime 3 25 := by norm_num
  have c2 : Nat.Coprime (3*25) 7 := by norm_num
  have c3 : Nat.Coprime (3*25*7) 43 := by norm_num
  rw [show (22575:ℕ) = 3*25*7*43 by norm_num, sig_mul c3, sig_mul c2, sig_mul c1,
      sig_prime (by norm_num : Nat.Prime 3),
      show (25:ℕ) = 5^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 5),
      sig_prime (by norm_num : Nat.Prime 7), sig_prime (by norm_num : Nat.Prime 43)]
  decide

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h; have := sig_eq d; omega

private def Rest : ℕ → ℕ → ℕ → Prop
  | 0, p0, R => ∃ s h, s.Prime ∧ p0 ≤ s ∧ 0 < h ∧ R = s^h
  | j+1, p0, R => ∃ p e R', p.Prime ∧ p0 ≤ p ∧ 0 < e ∧ Rest j (p+2) R' ∧ R = p^e * R'

private lemma rest_zero {s h p0 : ℕ} (sP : s.Prime) (hs : p0 ≤ s) (hh : 0 < h) :
    Rest 0 p0 (s^h) := by
  simp only [Rest]; exact ⟨s, h, sP, hs, hh, rfl⟩

private lemma rest_succ {j p0 p e R' : ℕ} (pP : p.Prime) (hp : p0 ≤ p) (he : 0 < e)
    (hR : Rest j (p+2) R') : Rest (j+1) p0 (p^e*R') := by
  simp only [Rest]; exact ⟨p, e, R', pP, hp, he, hR, rfl⟩

private lemma rest_ndvd : ∀ j p0 R, Rest j p0 R → ∀ q, q.Prime → q < p0 → ¬ q ∣ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, _, rfl⟩ := h
    have := (Nat.prime_dvd_prime_iff_eq qP sP).mp (qP.dvd_of_dvd_pow hd)
    omega
  | succ j ih =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    rcases (Nat.Prime.dvd_mul qP).mp hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq qP pP).mp (qP.dvd_of_dvd_pow h1); omega
    · exact ih (p+2) R' hR' q qP (by omega) h1

private lemma rest_ge : ∀ j p0 R, Rest j p0 R → p0^(j+1) ≤ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, hh, rfl⟩ := h
    have : s ≤ s^h := Nat.le_self_pow (by omega) s
    simpa using hs.trans this
  | succ j ih =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := h
    have a1 := ih (p+2) R' hR'
    have a2 : p0^(j+1) ≤ (p+2)^(j+1) := Nat.pow_le_pow_left (by omega) _
    have a3 : p ≤ p^e := Nat.le_self_pow (by omega) p
    rw [pow_succ']
    exact Nat.mul_le_mul (hp.trans a3) (a2.trans a1)

private lemma pp_bound {p x : ℕ} (pP : p.Prime) (hx : 2 ≤ x) (hxp : x ≤ p) (e : ℕ) :
    sig (p^e) * (x-1) ≤ x * p^e := by
  rw [sig_pow_geo pP]
  have gm := geo_mul p (by omega) e
  rw [pow_succ] at gm
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p-1, by have := pP.two_le; omega⟩
  simp only [Nat.add_sub_cancel] at gm ⊢
  set G := geo (r+1) e
  set u := (r+1)^e
  have hyr : y ≤ r := by omega
  have h1 : G*y*(r+1) ≤ (G*r)*(y+1) := by
    have := Nat.mul_le_mul_left G hyr
    nlinarith
  have e1 : (G*r)*(y+1) + (y+1) = ((y+1)*u)*(r+1) := by
    calc (G*r)*(y+1) + (y+1) = (r*G+1)*(y+1) := by ring
      _ = (u*(r+1))*(y+1) := by rw [gm]
      _ = ((y+1)*u)*(r+1) := by ring
  have h3 : G*y*(r+1) < ((y+1)*u)*(r+1) := by omega
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)

private lemma rest_sig : ∀ j p0 R, Rest j p0 R → ∀ x, 2 ≤ x → x ≤ p0 →
    sig R * (x-1)^(j+1) ≤ x^(j+1) * R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨s, k, sP, hs, _, rfl⟩ := h
    simpa using pp_bound sP hx (by omega) k
  | succ j ih =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    have cop : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left e
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cop]
    have a1 := pp_bound pP hx (by omega) e
    have a2 := ih (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^(j+1+1)
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^(j+1)) := by ring
      _ ≤ (x * p^e) * (x^(j+1) * R') := Nat.mul_le_mul a1 a2
      _ = x^(j+1+1) * (p^e * R') := by ring

private def pL (Bd c sc j : ℕ) (chk7 : Bool) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 1309720258513377842646515 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm chk7 sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j chk7 k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (chk7 : Bool) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 69 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 1309720258513377842646515 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm chk7 (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (chk7 : Bool) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j chk7 k p

private lemma pL_sound {Bd c sc j cap : ℕ} {chk7 : Bool} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j chk7 k cap f y = true → 69 ≤ y → Cover Bd c sc j chk7 k cap y := by
  intro f
  induction f with
  | zero => intro y h; simp [pL] at h
  | succ f ih =>
    intro y h hy p hp hpc hmod
    unfold Concl
    simp only [pL] at h
    split_ifs at h with hs
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with (h1 | h1) | h1
      · omega
      · left; exact ⟨y, hy, hp, Or.inl h1⟩
      · left; exact ⟨y, hy, hp, Or.inr h1⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hp with rfl | hlt
      · right
        rcases h.1 with g | g
        · left; exact g
        · right
          intro i hi
          exact eLoop_sound (k := fun c' sc' => !okm chk7 sc' || k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold Concl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leafB (Bd E c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || chkE Bd c sc p0 E

private def step (Bd : ℕ) (chk7 : Bool) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j chk7 g Bd 3000 (st 1 p0 c sc) && pL Bd c sc j chk7 g Bd 3000 (st 5 p0 c sc))

private def srch (Bd E : ℕ) (chk7 : Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd E
  | j+1 => step Bd chk7 (srch Bd E chk7 j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 69 ≤ p0 → 0 < c → 4515 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : 0 < E) : Good Bd E 0 (leafB Bd E) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [Rest] at hR
  obtain ⟨s, h, sP, hps, hh, rfl⟩ := hR
  have s2 := sP.two_le
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have defm : sig c < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have cs : Nat.Coprime c s := Nat.Coprime.coprime_dvd_right (dvd_pow_self s (by omega)) cop
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  have defn : sig (c*s^(h'+1-1)) < 2*(c*s^(h'+1-1)) := by
    simp only [Nat.add_sub_cancel]
    apply defi
    apply mem_pd
    · exact mul_dvd_mul_left c (pow_dvd_pow s (by omega))
    · have : c*s^h' * 1 < c*s^h' * s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      rw [pow_succ, ← mul_assoc]; simpa using this
  simp only [leafB, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | h2
  · omega
  · exact chkE_sound sP cs (by omega) hps top eqn hE defm defn h2

private lemma step_core {Bd E j : ℕ} {chk7 : Bool} {g : ℕ → ℕ → ℕ → Bool}
    (hE : (chk7 = true ∧ E = 2) ∨ (chk7 = false ∧ E = 14))
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover Bd c (sig c) j chk7 g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover Bd c (sig c) j chk7 g Bd (st 5 p0 c (sig c)))
    (hp0 : 69 ≤ p0) (cpos : 0 < c) (dc : 4515 ∣ c) (cop : Nat.Coprime c R)
    (hR : Rest (j+1) p0 R) (top : c*R < Bd) (eqn : sig (c*R) = 2*(c*R) + E)
    (defi : ∀ d ∈ (c*R).properDivisors, sig d < 2*d) : False := by
  have Epos : 0 < E := by rcases hE with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  simp only [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have R'ge := rest_ge j (p+2) R' hR'
  have p2 := pP.two_le
  have pR'1 : p+2 ≤ (p+2)^(j+1) := Nat.le_self_pow (by omega) _
  have pe1 : p ≤ p^e := Nat.le_self_pow (by omega) p
  set sc := sig c with hsc
  have bigR : 2*p ≤ p^e*R' := by nlinarith
  have defm : sc < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have copp : Nat.Coprime c p :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R') cop
  have hjump : sc/(2*c - sc) + 1 ≤ p := by
    by_contra hlt
    push Not at hlt
    obtain ⟨D, hD⟩ : ∃ D, 2*c = sc + D := ⟨2*c - sc, by omega⟩
    rw [show 2*c - sc = D by omega] at hlt
    have hpD : p*D ≤ sc := by
      have h1 := Nat.div_mul_le_self sc D
      have h2 : p*D ≤ (sc/D)*D := Nat.mul_le_mul_right _ (by omega)
      omega
    have dcp : sig (c*p) < 2*(c*p) := by
      apply defi
      apply mem_pd (mul_dvd_mul_left c (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R'))
      have : p < p^e*R' := by omega
      exact Nat.mul_lt_mul_of_pos_left this cpos
    rw [sig_mul copp, sig_prime pP] at dcp
    change sc * (1+p) < 2*(c*p) at dcp
    have e1 : 2*(c*p) = sc*p + p*D := by rw [show 2*(c*p) = (2*c)*p by ring, hD]; ring
    have e2 : sc*(1+p) = sc + sc*p := by ring
    omega
  have p6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pP).mp hd; omega
    have h3 : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pP).mp hd; omega
    omega
  have pBd : p < Bd := by
    have : p ≤ c*(p^e*R') := by nlinarith
    omega
  have hmx : max p0 (sc/(2*c - sc) + 1) ≤ p := max_le hp hjump
  have conc : Concl Bd c sc j chk7 g p := by
    rcases p6 with h | h
    · exact cov1 p (by unfold st; omega) pBd (by unfold st; omega)
    · exact cov5 p (by unfold st; omega) pBd (by unfold st; omega)
  unfold Concl at conc
  rcases conc with ⟨x, hx1, hx2, hx3 | hx3⟩ | hg' | hloop
  · have rs : sig (p^e*R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e*R') :=
      rest_sig (j+1) p (p^e*R') (rest_succ pP le_rfl he hR') x (by omega) hx2
    have Ypos : 0 < (x-1)^(j+2) := pow_pos (by omega) _
    have e1 : sig (c*(p^e*R')) = sc * sig (p^e*R') := sig_mul cop
    have k1 : sc * sig (p^e*R') * (x-1)^(j+2) ≤ sc * (x^(j+2) * (p^e*R')) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left sc rs
    have k2 : sc * (x^(j+2) * (p^e*R')) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      have := Nat.mul_le_mul_right (p^e*R') hx3
      calc sc * (x^(j+2) * (p^e*R')) = sc*x^(j+2)*(p^e*R') := by ring
        _ ≤ 2*c*(x-1)^(j+2)*(p^e*R') := this
    have k3 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      rw [← eqn, e1]; exact k1.trans k2
    have k4 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2)
        = 2*c*(x-1)^(j+2)*(p^e*R') + E*(x-1)^(j+2) := by ring
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos Epos Ypos
    omega
  · have a1 : x^(j+1) ≤ R' := (Nat.pow_le_pow_left (by omega : x ≤ p+2) _).trans R'ge
    have a2 : x ≤ p^e := hx2.trans pe1
    have a3 : x^(j+2) ≤ p^e*R' := by
      rw [show x^(j+2) = x * x^(j+1) by ring]; exact Nat.mul_le_mul a2 a1
    have := Nat.mul_le_mul_left c a3
    omega
  · exact hg' (cop_PRM pP (by omega))
  · obtain ⟨i, rfl⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
    have hb : c*(p+2)^(j+1)*p^(1+i) < Bd := by
      have h1 : (p+2)^(j+1)*p^(1+i) ≤ p^(1+i)*R' := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ R'ge
      have h2 := Nat.mul_le_mul_left c h1
      calc c*(p+2)^(j+1)*p^(1+i) = c*((p+2)^(j+1)*p^(1+i)) := by ring
        _ ≤ c*(p^(1+i)*R') := h2
        _ < Bd := top
    have hl := hloop i hb
    have copp' : Nat.Coprime c (p^(1+i)) := Nat.Coprime.pow_right _ copp
    have copR' : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    have cop2 : Nat.Coprime (c*p^(1+i)) R' :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
    have hsig : sig (c*p^(1+i)) = sc * geo p (1+i) := by rw [sig_mul copp', sig_pow_geo pP]
    have hN : c*(p^(1+i)*R') = c*p^(1+i)*R' := by ring
    rw [hN] at top eqn defi
    have hok : okm chk7 (sc * geo p (1+i)) = true := by
      apply okm_true (N := c*p^(1+i)*R') (sR := sig R')
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _ hE
      rw [← hsig, ← sig_mul cop2]; exact eqn
    rw [hok] at hl
    simp only [Bool.not_true, Bool.false_or] at hl
    rw [← hsig] at hl
    exact hg (c*p^(1+i)) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
      (dvd_mul_of_dvd_left dc _) cop2 hR' top eqn defi

private lemma step_good {Bd E j : ℕ} {chk7 : Bool} {g : ℕ → ℕ → ℕ → Bool}
    (hE : (chk7 = true ∧ E = 2) ∨ (chk7 = false ∧ E = 14))
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd chk7 g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 69 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 69 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} {chk7 : Bool}
    (hE : (chk7 = true ∧ E = 2) ∨ (chk7 = false ∧ E = 14)) : ∀ j, Good Bd E j (srch Bd E chk7 j)
  | 0 => leaf_good (by rcases hE with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
  | j+1 => step_good hE (srch_good hE j)

-- Separate kernel checks for E = 2 (keeps CI RAM low)
set_option maxHeartbeats 0 in
private lemma srch_E2_2_1 : srch (10^21) 2 true 3 (3*5^2*7*43^1) (4*geo 5 2*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_2_4 : srch (10^21) 2 true 3 (3*5^2*7*43^4) (4*geo 5 2*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_4_1 : srch (10^21) 2 true 3 (3*5^4*7*43^1) (4*geo 5 4*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_4_4 : srch (10^21) 2 true 3 (3*5^4*7*43^4) (4*geo 5 4*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_6_1 : srch (10^21) 2 true 3 (3*5^6*7*43^1) (4*geo 5 6*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_6_4 : srch (10^21) 2 true 3 (3*5^6*7*43^4) (4*geo 5 6*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_8_1 : srch (10^21) 2 true 3 (3*5^8*7*43^1) (4*geo 5 8*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_8_4 : srch (10^21) 2 true 3 (3*5^8*7*43^4) (4*geo 5 8*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_10_1 : srch (10^21) 2 true 3 (3*5^10*7*43^1) (4*geo 5 10*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_12_1 : srch (10^21) 2 true 3 (3*5^12*7*43^1) (4*geo 5 12*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E2_14_1 : srch (10^21) 2 true 3 (3*5^14*7*43^1) (4*geo 5 14*8*geo 43 1) 71 = true := by decide +kernel

-- Separate kernel checks for E = 14 (keeps CI RAM low)
set_option maxHeartbeats 0 in
private lemma srch_E14_2_1 : srch (10^21) 14 false 3 (3*5^2*7*43^1) (4*geo 5 2*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_2_4 : srch (10^21) 14 false 3 (3*5^2*7*43^4) (4*geo 5 2*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_2_6 : srch (10^21) 14 false 3 (3*5^2*7*43^6) (4*geo 5 2*8*geo 43 6) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_4_1 : srch (10^21) 14 false 3 (3*5^4*7*43^1) (4*geo 5 4*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_4_4 : srch (10^21) 14 false 3 (3*5^4*7*43^4) (4*geo 5 4*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_6_1 : srch (10^21) 14 false 3 (3*5^6*7*43^1) (4*geo 5 6*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_6_4 : srch (10^21) 14 false 3 (3*5^6*7*43^4) (4*geo 5 6*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_8_1 : srch (10^21) 14 false 3 (3*5^8*7*43^1) (4*geo 5 8*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_8_4 : srch (10^21) 14 false 3 (3*5^8*7*43^4) (4*geo 5 8*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_10_1 : srch (10^21) 14 false 3 (3*5^10*7*43^1) (4*geo 5 10*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_12_1 : srch (10^21) 14 false 3 (3*5^12*7*43^1) (4*geo 5 12*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srch_E14_14_1 : srch (10^21) 14 false 3 (3*5^14*7*43^1) (4*geo 5 14*8*geo 43 1) 71 = true := by decide +kernel

private lemma excl_even_pair {E : ℕ} {chk7 : Bool} {a b R : ℕ}
    (hE : (chk7 = true ∧ E = 2) ∨ (chk7 = false ∧ E = 14))
    (hR : Rest 3 71 R) (top : 3*5^(2+a)*7*43^(1+b)*R < 10^21)
    (eqn : sig (3*5^(2+a)*7*43^(1+b)*R) = 2*(3*5^(2+a)*7*43^(1+b)*R) + E)
    (defi : ∀ d ∈ (3*5^(2+a)*7*43^(1+b)*R).properDivisors, sig d < 2*d)
    (hsrch : srch (10^21) E chk7 3 (3*5^(2+a)*7*43^(1+b)) (4*geo 5 (2+a)*8*geo 43 (1+b)) 71 = true) : False := by
  have cpR : ∀ q, q.Prime → q < 71 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 71 R hR q hq hlt)
  have c1 : Nat.Coprime 3 (5^(2+a)) := Nat.Coprime.pow_right _ (by norm_num)
  have c2 : Nat.Coprime (3*5^(2+a)) 7 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have c3 : Nat.Coprime (3*5^(2+a)*7) (43^(1+b)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))) (by norm_num))
  have hsig : sig (3*5^(2+a)*7*43^(1+b)) = 4*geo 5 (2+a)*8*geo 43 (1+b) := by
    rw [sig_mul c3, sig_mul c2, sig_mul c1, sig_prime (by norm_num : Nat.Prime 3),
        sig_pow_geo (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
        sig_pow_geo (by norm_num : Nat.Prime 43)]
  have cop : Nat.Coprime (3*5^(2+a)*7*43^(1+b)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (cpR 3 (by norm_num) (by norm_num)) (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (cpR 7 (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
  have dK : 4515 ∣ 3*5^(2+a)*7*43^(1+b) := by
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h4 : 43 ∣ 43^(1+b) := dvd_pow_self 43 (by omega)
    exact dvd_trans (by norm_num : 4515 ∣ 3*5*7*43)
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) h2) (dvd_refl 7)) h4)
  exact srch_good hE 3 _ 71 R (by rw [hsig]; exact hsrch) (by norm_num) (by positivity) dK cop hR top eqn defi

private lemma rest3_ge {R : ℕ} (hR : Rest 3 71 R) : 71*73*79*83 ≤ R := by
  simp only [Rest] at hR
  obtain ⟨p1, e1, R1, P1, hp1, he1, hR1, rfl⟩ := hR
  obtain ⟨p2, e2, R2, P2, hp2, he2, hR2, rfl⟩ := hR1
  obtain ⟨p3, e3, R3, P3, hp3, he3, hR3, rfl⟩ := hR2
  obtain ⟨p4, e4, P4, hp4, he4, rfl⟩ := hR3
  have h2 : 73 ≤ p2 := by by_contra hlt; interval_cases p2 <;> omega
  have h3 : 79 ≤ p3 := by by_contra hlt; interval_cases p3 <;> first | omega | norm_num at P3
  have h4 : 83 ≤ p4 := by by_contra hlt; interval_cases p4 <;> first | omega | norm_num at P4
  have f1 : 71 ≤ p1^e1 := le_trans hp1 (Nat.le_self_pow (by omega) p1)
  have f2 : 73 ≤ p2^e2 := le_trans h2 (Nat.le_self_pow (by omega) p2)
  have f3 : 79 ≤ p3^e3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
  have f4 : 83 ≤ p4^e4 := le_trans h4 (Nat.le_self_pow (by omega) p4)
  have hm := Nat.mul_le_mul f1 (Nat.mul_le_mul f2 (Nat.mul_le_mul f3 f4))
  simpa [mul_assoc] using hm

private lemma ab_bounds {a b R : ℕ} (hR : Rest 3 71 R) (top : 3*5^(2+a)*7*43^(1+b)*R < 10^21) :
    a ≤ 13 ∧ b ≤ 5 := by
  have Rge := rest3_ge hR
  constructor
  · by_contra hgt
    have h5 : 5^16 ≤ 5^(2+a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h43 : 43 ≤ 43^(1+b) := le_trans (by norm_num) (Nat.le_self_pow (by omega) 43)
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5)) h43) Rge
    norm_num at hle top; linarith
  · by_contra hgt
    have h5 : 5^2 ≤ 5^(2+a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h43 : 43^7 ≤ 43^(1+b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5)) h43) Rge
    norm_num at hle top; linarith

private lemma excl_E2 {a b R : ℕ} (hR : Rest 3 71 R)
    (top : 3*5^(2+a)*7*43^(1+b)*R < 10^21)
    (eqn : sig (3*5^(2+a)*7*43^(1+b)*R) = 2*(3*5^(2+a)*7*43^(1+b)*R) + 2)
    (defi : ∀ d ∈ (3*5^(2+a)*7*43^(1+b)*R).properDivisors, sig d < 2*d) : False := by
  obtain ⟨ha, hb⟩ := ab_bounds hR top
  have Rge := rest3_ge hR
  have cpR : ∀ q, q.Prime → q < 71 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 71 R hR q hq hlt)
  have c1 : Nat.Coprime 3 (5^(2+a)) := Nat.Coprime.pow_right _ (by norm_num)
  have c2 : Nat.Coprime (3*5^(2+a)) 7 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have c3 : Nat.Coprime (3*5^(2+a)*7) (43^(1+b)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))) (by norm_num))
  have hsig : sig (3*5^(2+a)*7*43^(1+b)) = 4*geo 5 (2+a)*8*geo 43 (1+b) := by
    rw [sig_mul c3, sig_mul c2, sig_mul c1, sig_prime (by norm_num : Nat.Prime 3),
        sig_pow_geo (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
        sig_pow_geo (by norm_num : Nat.Prime 43)]
  have cop : Nat.Coprime (3*5^(2+a)*7*43^(1+b)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (cpR 3 (by norm_num) (by norm_num)) (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (cpR 7 (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
  have dK : 4515 ∣ 3*5^(2+a)*7*43^(1+b) := by
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h4 : 43 ∣ 43^(1+b) := dvd_pow_self 43 (by omega)
    exact dvd_trans (by norm_num : 4515 ∣ 3*5*7*43)
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) h2) (dvd_refl 7)) h4)
  have hok : okm true (sig (3*5^(2+a)*7*43^(1+b))) = true :=
    okm_true (N := 3*5^(2+a)*7*43^(1+b)*R) (sR := sig R) (dvd_mul_of_dvd_left dK R) (by rw [← sig_mul cop]; exact eqn) (Or.inl ⟨rfl, rfl⟩)
  interval_cases a <;> interval_cases b
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_2_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_2_4
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_4_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_4_4
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^4*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^5*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_6_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_6_4
  · have hle := Nat.mul_le_mul_left (3*5^6*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^6*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^7*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^7*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_8_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_8_4
  · have hle := Nat.mul_le_mul_left (3*5^8*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^8*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_10_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_12_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inl ⟨rfl, rfl⟩) hR top eqn defi srch_E2_14_1
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^6) Rge; norm_num at hle top; linarith

private lemma excl_E14 {a b R : ℕ} (hR : Rest 3 71 R)
    (top : 3*5^(2+a)*7*43^(1+b)*R < 10^21)
    (eqn : sig (3*5^(2+a)*7*43^(1+b)*R) = 2*(3*5^(2+a)*7*43^(1+b)*R) + 14)
    (defi : ∀ d ∈ (3*5^(2+a)*7*43^(1+b)*R).properDivisors, sig d < 2*d) : False := by
  obtain ⟨ha, hb⟩ := ab_bounds hR top
  have Rge := rest3_ge hR
  have cpR : ∀ q, q.Prime → q < 71 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 71 R hR q hq hlt)
  have c1 : Nat.Coprime 3 (5^(2+a)) := Nat.Coprime.pow_right _ (by norm_num)
  have c2 : Nat.Coprime (3*5^(2+a)) 7 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have c3 : Nat.Coprime (3*5^(2+a)*7) (43^(1+b)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))) (by norm_num))
  have hsig : sig (3*5^(2+a)*7*43^(1+b)) = 4*geo 5 (2+a)*8*geo 43 (1+b) := by
    rw [sig_mul c3, sig_mul c2, sig_mul c1, sig_prime (by norm_num : Nat.Prime 3),
        sig_pow_geo (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
        sig_pow_geo (by norm_num : Nat.Prime 43)]
  have cop : Nat.Coprime (3*5^(2+a)*7*43^(1+b)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (cpR 3 (by norm_num) (by norm_num)) (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (cpR 7 (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
  have dK : 4515 ∣ 3*5^(2+a)*7*43^(1+b) := by
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h4 : 43 ∣ 43^(1+b) := dvd_pow_self 43 (by omega)
    exact dvd_trans (by norm_num : 4515 ∣ 3*5*7*43)
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) h2) (dvd_refl 7)) h4)
  have hok : okm false (sig (3*5^(2+a)*7*43^(1+b))) = true :=
    okm_true (N := 3*5^(2+a)*7*43^(1+b)*R) (sR := sig R) (dvd_mul_of_dvd_left dK R) (by rw [← sig_mul cop]; exact eqn) (Or.inr ⟨rfl, rfl⟩)
  interval_cases a <;> interval_cases b
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_2_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_2_4
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_2_6
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_4_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_4_4
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^4*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^5*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_6_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_6_4
  · have hle := Nat.mul_le_mul_left (3*5^6*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^6*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^7*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^7*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_8_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_8_4
  · have hle := Nat.mul_le_mul_left (3*5^8*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^8*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_10_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_12_1
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^6) Rge; norm_num at hle top; linarith
  · exact excl_even_pair (Or.inr ⟨rfl, rfl⟩) hR top eqn defi srch_E14_14_1
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^6) Rge; norm_num at hle top; linarith
  · rw [hsig] at hok; exfalso; revert hok; decide +kernel
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^6) Rge; norm_num at hle top; linarith

private def chkD_one (Bd m sm p D : ℕ) : Bool :=
  let D2 := 2*m - sm
  let p3 := (sm + D) / D2
  decide (sm + D < p * D2) ||
    ((sm + D) % D2 != 0) ||
    decide (Bd ≤ m * p3) ||
    (Nat.gcd p3 1309720258513377842646515 != 1) ||
    (p3 % 2 == 0) ||
    (p3 % 3 == 0)

private def chkD_e2 (Bd m sm D2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p =>
    if decide (sm + 38 ≤ D2 * (p - 1)) || decide (Bd ≤ m * p * p) then true
    else (if decide (sm < D2 * p) && Nat.gcd p 1309720258513377842646515 == 1 && p % 2 == 1 && p % 3 != 0
          then eLoop Bd m p m sm (fun c' sc' => decide (sc' + 39 ≤ 2 * c' || 2 * c' ≤ sc')) 80 (p * p) (geo p 2)
          else true) && chkD_e2 Bd m sm D2 f (p + 1)

private def chkD (Bd m sm p : ℕ) : Bool :=
  if 2*m ≤ sm then true else
  let D2 := 2*m - sm
  if sm + 38 ≤ D2 * (p - 1) then true else
  chkD_one Bd m sm p 2 && chkD_one Bd m sm p 6 && chkD_one Bd m sm p 10 &&
  chkD_one Bd m sm p 14 && chkD_one Bd m sm p 18 && chkD_one Bd m sm p 22 &&
  chkD_one Bd m sm p 26 && chkD_one Bd m sm p 30 && chkD_one Bd m sm p 34 &&
  chkD_one Bd m sm p 38 &&
  chkD_e2 Bd m sm D2 25 (max p (sm / D2 + 1))

private lemma chkD_one_sound {Bd m s p D : ℕ} (sP : s.Prime) (hps : p ≤ s) (hs69 : 69 ≤ s)
    (top : m * s < Bd) (defm : sig m < 2*m)
    (eqn : 2*(m*s) = sig m * (1+s) + D) (chk : chkD_one Bd m (sig m) p D = true) : False := by
  set sm := sig m with hsm
  set D2 := 2*m - sm with hD2
  have hD2_eq : 2*m = sm + D2 := by omega
  have D2pos : 0 < D2 := by omega
  have hmul : s * D2 = sm + D := by
    have : 2*(m*s) = (2*m)*s := by ring
    rw [this, hD2_eq] at eqn; nlinarith
  unfold chkD_one at chk
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at chk
  have hp3 : (sm + D) / D2 = s := by rw [← hmul, Nat.mul_div_cancel _ D2pos]
  rw [hp3] at chk
  rcases chk with ((((c | c) | c) | c) | c) | c
  · have hpd : p * D2 ≤ s * D2 := Nat.mul_le_mul_right _ hps
    have hlt' : sm + D < p * D2 := by simpa [D2] using c
    omega
  · apply c; rw [← hmul]; exact Nat.mul_mod_left s D2
  · omega
  · exact c (cop_PRM sP hs69)
  · have : 2 ∣ s := Nat.dvd_of_mod_eq_zero c
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two sP).mp this; omega
  · have : 3 ∣ s := Nat.dvd_of_mod_eq_zero c
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three sP).mp this; omega

private lemma sig_pos_of_pos {m : ℕ} (hm : 0 < m) : 0 < sig m := by
  unfold sig
  have : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩
  have hle : 1 ≤ ∑ d ∈ m.divisors, d :=
    Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) this
  omega

private lemma D_gt_38_of_ge {m s h D2 : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (hh : 0 < h) (hD2_eq : 2*m = sig m + D2)
    (hge : sig m + 38 ≤ D2 * (s - 1)) : 38 < 2*(m*s^h) - sig (m*s^h) := by
  set sm := sig m
  have gm := geo_mul s (by have := sP.two_le; omega) h
  rw [pow_succ] at gm
  have hsm_eq : sig (m*s^h) = sm * geo s h := by rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_geo sP]
  have hs_pos : 1 ≤ s := sP.pos
  have hmul_sub : (s - 1) * (sig (m*s^h)) + sm = sm * (s^h * s) := by
    rw [hsm_eq]
    calc (s - 1) * (sm * geo s h) + sm = sm * ((s - 1) * geo s h + 1) := by ring
      _ = sm * (s^h * s) := by rw [gm]
  have hs_split : s^h * s = s^h * (s - 1) + s^h := by
    calc s^h * s = s^h * ((s - 1) + 1) := by rw [Nat.sub_add_cancel hs_pos]
      _ = s^h * (s - 1) + s^h := by ring
  have htwo_split : 2*(m*s^h)*(s - 1) = sm * (s^h * (s - 1)) + D2 * (s - 1) * s^h := by
    calc 2*(m*s^h)*(s - 1) = (2*m) * (s^h * (s - 1)) := by ring
      _ = (sm + D2) * (s^h * (s - 1)) := by rw [hD2_eq]
      _ = sm * (s^h * (s - 1)) + D2 * (s - 1) * s^h := by ring
  have hdiff : sig (m*s^h) * (s - 1) + 38 * s^h ≤ 2*(m*s^h)*(s - 1) := by
    have h1 : (sm + 38) * s^h ≤ D2 * (s - 1) * s^h := Nat.mul_le_mul_right _ hge
    have h2 : (sm + 38) * s^h = sm * s^h + 38 * s^h := by ring
    have h3 : sm * (s^h * s) = sm * (s^h * (s - 1)) + sm * s^h := by rw [hs_split]; ring
    linarith
  have hsh : s - 1 < s^h := lt_of_lt_of_le (by have := sP.two_le; omega) (Nat.le_self_pow (by omega) s)
  have hlt_mul : 38 * (s - 1) < (2*(m*s^h) - sig (m*s^h)) * (s - 1) := by
    have hsub : sig (m*s^h) ≤ 2*(m*s^h) := by
      have := Nat.mul_le_mul_right (s - 1) (show 0 ≤ 0 by omega)
      nlinarith [show 0 < s - 1 by have := sP.two_le; omega]
    have hmul_eq : (2*(m*s^h) - sig (m*s^h)) * (s - 1) + sig (m*s^h) * (s - 1) = 2*(m*s^h)*(s - 1) := by
      rw [← add_mul, Nat.sub_add_cancel hsub]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right hlt_mul

private lemma geo_ge_two_pow {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    s^(k+2) + s^(k+1) + 1 ≤ geo s (k+2) := by
  induction k with
  | zero =>
    simp only [geo, pow_succ, pow_zero, one_mul]
    nlinarith
  | succ k ih =>
    have h1 : geo s (k+3) = geo s (k+2) * s + 1 := rfl
    have h2 : s^(k+3) = s^(k+2) * s := by rw [pow_succ]
    have h3 : s^(k+2) = s^(k+1) * s := by rw [pow_succ]
    rw [h1, h2, h3]
    have h4 := Nat.mul_le_mul_right s ih
    nlinarith

private lemma chkD_e2_sound {Bd m s h p : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (hh : 2 ≤ h) (hs69 : 69 ≤ s) (top : m * s^h < Bd)
    (defm : sig m < 2*m) (defn : sig (m*s^h) < 2*(m*s^h))
    (hD_le : 2*(m*s^h) - sig (m*s^h) ≤ 38) :
    ∀ f y, chkD_e2 Bd m (sig m) (2*m - sig m) f y = true → y ≤ s → False := by
  have mpos : 0 < m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at defm
  have smpos : 0 < sig m := sig_pos_of_pos mpos
  set sm := sig m with hsm
  set D2 := 2*m - sm with hD2
  have D2pos : 0 < D2 := by omega
  have hD2_eq : 2*m = sm + D2 := by omega
  have hgt : sm < D2 * s := by
    by_contra hle; push Not at hle
    have hs1 : s^h = s * s^(h-1) := by
      have : h = (h-1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hg : s^h + s^(h-1) + 1 ≤ geo s h := by
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
      simpa using geo_ge_two_pow sP.two_le k
    have hab : 2*(m*s^h) < sig (m*s^h) := by
      rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_geo sP]
      have e1 : 2*(m*s^h) = sm*s^h + D2*s^h := by
        calc 2*(m*s^h) = (2*m)*s^h := by ring
          _ = (sm + D2)*s^h := by rw [hD2_eq]
          _ = sm*s^h + D2*s^h := by ring
      have e2 : D2*s^h = (D2*s)*s^(h-1) := by rw [hs1]; ring
      have e3 : (D2*s)*s^(h-1) ≤ sm*s^(h-1) := Nat.mul_le_mul_right _ hle
      have e4 : sm*(s^h + s^(h-1) + 1) ≤ sm*geo s h := Nat.mul_le_mul_left sm hg
      nlinarith
    omega
  have hlt : D2 * (s - 1) < sm + 38 := by
    by_contra hge; push Not at hge
    have := D_gt_38_of_ge sP cop (by omega : 0 < h) hD2_eq hge
    omega
  have hms2 : m * s * s < Bd := by
    have : s^2 ≤ s^h := Nat.pow_le_pow_right sP.pos hh
    have : m * (s*s) ≤ m * s^h := by rw [show s*s = s^2 by ring]; exact Nat.mul_le_mul_left m this
    linarith
  intro f
  induction f with
  | zero => intro y h; simp [chkD_e2] at h
  | succ f ih =>
    intro y hy hys
    simp only [chkD_e2] at hy
    split_ifs at hy with hstop hcond
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with h1 | h1
      · have : D2 * (y - 1) ≤ D2 * (s - 1) := Nat.mul_le_mul_left D2 (by omega); omega
      · have hmy : m * y * y ≤ m * s * s := Nat.mul_le_mul (Nat.mul_le_mul_left m hys) hys
        omega
    · simp only [Bool.and_eq_true] at hy
      rcases Nat.eq_or_lt_of_le hys with rfl | hlt'
      · obtain ⟨j, rfl⟩ : ∃ j, h = 2 + j := ⟨h - 2, by omega⟩
        have hok := eLoop_sound (k := fun c' sc' => decide (sc' + 39 ≤ 2 * c' || 2 * c' ≤ sc'))
          sP.pos 80 2 (by simpa [pow_two] using hy.1) j (by simpa [one_mul] using top)
        simp only [decide_eq_true_eq, Bool.or_eq_true] at hok
        have hsig_eq : sig (m * y^(2+j)) = sm * geo y (2+j) := by
          rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_geo sP]
        rcases hok with hok | hok <;> omega
      · exact ih (y + 1) hy.2 (by omega)
    · simp only [Bool.true_and] at hy
      rcases Nat.eq_or_lt_of_le hys with rfl | hlt'
      · exfalso; apply hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
        refine ⟨⟨⟨hgt, cop_PRM sP hs69⟩, ?_⟩, ?_⟩
        · exact Nat.odd_iff.mp (sP.odd_of_ne_two (by omega))
        · intro hm3; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three sP).mp (Nat.dvd_of_mod_eq_zero hm3); omega
      · exact ih (y + 1) hy (by omega)

private lemma chkD_sound {Bd m s h p : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (hh : 0 < h) (hps : p ≤ s) (hs69 : 69 ≤ s) (top : m * s^h < Bd)
    (defm : sig m < 2*m) (defn : sig (m*s^h) < 2*(m*s^h))
    (hD_pos : 0 < 2*(m*s^h) - sig (m*s^h)) (hD_le : 2*(m*s^h) - sig (m*s^h) ≤ 38)
    (hD_mod : (2*(m*s^h) - sig (m*s^h)) % 4 = 2)
    (chk : chkD Bd m (sig m) p = true) : False := by
  have mpos : 0 < m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at defm
  have smpos : 0 < sig m := sig_pos_of_pos mpos
  unfold chkD at chk
  rw [if_neg (by omega)] at chk
  set sm := sig m with hsm
  set D2 := 2*m - sm with hD2
  have hD2_eq : 2*m = sm + D2 := by omega
  have D2pos : 0 < D2 := by omega
  by_cases hstop : sm + 38 ≤ D2 * (p - 1)
  · have hge : sm + 38 ≤ D2 * (s - 1) := hstop.trans (Nat.mul_le_mul_left D2 (by omega))
    have := D_gt_38_of_ge sP cop hh hD2_eq hge
    omega
  · rw [if_neg hstop] at chk
    simp only [Bool.and_eq_true] at chk
    rcases Nat.eq_or_lt_of_le hh with rfl | h2
    · rw [pow_one] at top defn hD_pos hD_le hD_mod
      have hsm_s : sig (m*s) = sm * (1+s) := by rw [sig_mul cop, sig_prime sP]
      set D := 2*(m*s) - sig (m*s) with hD_def
      have heqn : 2*(m*s) = sm*(1+s) + D := by rw [← hsm_s]; omega
      have hDs : D = 2 ∨ D = 6 ∨ D = 10 ∨ D = 14 ∨ D = 18 ∨ D = 22 ∨ D = 26 ∨ D = 30 ∨ D = 34 ∨ D = 38 := by omega
      rcases hDs with hD|hD|hD|hD|hD|hD|hD|hD|hD|hD <;> rw [hD] at heqn
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.1.1.1.1.1.1.1
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.1.1.1.1.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.1.1.1.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.1.1.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.1.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.1.2
      · exact chkD_one_sound sP hps hs69 top defm heqn chk.1.2
    · have hgt : sm < D2 * s := by
        by_contra hle; push Not at hle
        have hs1 : s^h = s * s^(h-1) := by
          have : h = (h-1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        have hg : s^h + s^(h-1) + 1 ≤ geo s h := by
          obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
          simpa using geo_ge_two_pow sP.two_le k
        have hab : 2*(m*s^h) < sig (m*s^h) := by
          rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_geo sP]
          have e1 : 2*(m*s^h) = sm*s^h + D2*s^h := by
            calc 2*(m*s^h) = (2*m)*s^h := by ring
              _ = (sm + D2)*s^h := by rw [hD2_eq]
              _ = sm*s^h + D2*s^h := by ring
          have e2 : D2*s^h = (D2*s)*s^(h-1) := by rw [hs1]; ring
          have e3 : (D2*s)*s^(h-1) ≤ sm*s^(h-1) := Nat.mul_le_mul_right _ hle
          have e4 : sm*(s^h + s^(h-1) + 1) ≤ sm*geo s h := Nat.mul_le_mul_left sm hg
          nlinarith
        omega
      have hsdiv : sm / D2 + 1 ≤ s := by
        have := Nat.div_mul_le_self sm D2; nlinarith
      exact chkD_e2_sound (p := p) sP cop (by omega) hs69 top defm defn hD_le 25 (max p (sm / D2 + 1)) chk.2 (max_le hps hsdiv)

private def pLD (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) + 38 ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 1309720258513377842646515 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pLD Bd c sc j k cap f (p+6)

private def ConclD (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 69 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) + 38 ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 1309720258513377842646515 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd → k (c*p^(1+i)) (sc*geo p (1+i)) (p+2) = true)

private def CoverD (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → ConclD Bd c sc j k p

private lemma pLD_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pLD Bd c sc j k cap f y = true → 69 ≤ y → CoverD Bd c sc j k cap y := by
  intro f
  induction f with
  | zero => intro y h; simp [pLD] at h
  | succ f ih =>
    intro y h hy p hp hpc hmod
    unfold ConclD
    simp only [pLD] at h
    split_ifs at h with hs
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with (h1 | h1) | h1
      · omega
      · left; exact ⟨y, hy, hp, Or.inl h1⟩
      · left; exact ⟨y, hy, hp, Or.inr h1⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hp with rfl | hlt
      · right
        rcases h.1 with g | g
        · left; exact g
        · right
          intro i hi
          exact eLoop_sound (k := fun c' sc' => k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold ConclD at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private def stepD (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pLD Bd c sc j g Bd 3000 (st 1 p0 c sc) && pLD Bd c sc j g Bd 3000 (st 5 p0 c sc))

private def srchD (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => fun c sc p0 => decide (2*c ≤ sc) || chkD Bd c sc p0
  | j+1 => stepD Bd (srchD Bd j) j

private def GoodD (Bd j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 69 ≤ p0 → 0 < c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) < 2*(c*R) →
    0 < 2*(c*R) - sig (c*R) → 2*(c*R) - sig (c*R) ≤ 38 → (2*(c*R) - sig (c*R)) % 4 = 2 →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma srchD_good {Bd : ℕ} (hBd : 38 ≤ Bd) : ∀ j, GoodD Bd j (srchD Bd j)
  | 0 => by
    intro c p0 R hs hp0 cpos cop hR top defn hDpos hDle hDmod defi
    simp only [Rest] at hR
    obtain ⟨s, h, sP, hps, hh, rfl⟩ := hR
    have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
    have s2 := sP.two_le
    have defm : sig c < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
    simp only [srchD, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hs | h2
    · omega
    · have cs : Nat.Coprime c s := Nat.Coprime.coprime_dvd_right (dvd_pow_self s (by omega)) cop
      exact chkD_sound sP cs hh hps (by omega) top defm defn hDpos hDle hDmod h2
  | j+1 => by
    intro c p0 R hs hp0 cpos cop hR top defn hDpos hDle hDmod defi
    simp only [srchD, stepD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hR2 := rest_ge (j+1) p0 R hR
    have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
    rcases hs with hs | ⟨h1, h5⟩
    · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith)); omega
    · have st1 : 69 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
      have st5 : 69 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
      have cov1 := pLD_sound 3000 _ h1 st1
      have cov5 := pLD_sound 3000 _ h5 st5
      simp only [Rest] at hR
      obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
      have R'ge := rest_ge j (p+2) R' hR'
      have p2 := pP.two_le
      have pR'1 : p+2 ≤ (p+2)^(j+1) := Nat.le_self_pow (by omega) _
      have pe1 : p ≤ p^e := Nat.le_self_pow (by omega) p
      set sc := sig c with hsc
      have bigR : 2*p ≤ p^e*R' := by nlinarith
      have defm : sc < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
      have copp : Nat.Coprime c p :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R') cop
      have hjump : sc/(2*c - sc) + 1 ≤ p := by
        by_contra hlt; push Not at hlt
        obtain ⟨D, hD⟩ : ∃ D, 2*c = sc + D := ⟨2*c - sc, by omega⟩
        rw [show 2*c - sc = D by omega] at hlt
        have hpD : p*D ≤ sc := by
          have h1 := Nat.div_mul_le_self sc D
          have h2 : p*D ≤ (sc/D)*D := Nat.mul_le_mul_right _ (by omega); omega
        have dcp : sig (c*p) < 2*(c*p) := by
          apply defi; apply mem_pd (mul_dvd_mul_left c (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R'))
          exact Nat.mul_lt_mul_of_pos_left (by omega) cpos
        rw [sig_mul copp, sig_prime pP] at dcp
        change sc * (1+p) < 2*(c*p) at dcp
        have e1 : 2*(c*p) = sc*p + p*D := by rw [show 2*(c*p) = (2*c)*p by ring, hD]; ring
        have e2 : sc*(1+p) = sc + sc*p := by ring
        omega
      have p6 : p % 6 = 1 ∨ p % 6 = 5 := by
        have h2 : ¬ 2 ∣ p := fun hd => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pP).mp hd; omega
        have h3 : ¬ 3 ∣ p := fun hd => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pP).mp hd; omega
        omega
      have pBd : p < Bd := by have : p ≤ c*(p^e*R') := by nlinarith
                              exact lt_of_le_of_lt this top
      have hmx : max p0 (sc/(2*c - sc) + 1) ≤ p := max_le hp hjump
      have conc : ConclD Bd c sc j (srchD Bd j) p := by
        rcases p6 with h | h
        · exact cov1 p (by unfold st; omega) pBd (by unfold st; omega)
        · exact cov5 p (by unfold st; omega) pBd (by unfold st; omega)
      unfold ConclD at conc
      rcases conc with ⟨x, hx1, hx2, hx3 | hx3⟩ | hg' | hloop
      · have rs : sig (p^e*R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e*R') :=
          rest_sig (j+1) p (p^e*R') (rest_succ pP le_rfl he hR') x (by omega) hx2
        have Ypos : 0 < (x-1)^(j+2) := pow_pos (by omega) _
        have a1 : x^(j+1) ≤ R' := (Nat.pow_le_pow_left (by omega : x ≤ p+2) _).trans R'ge
        have a2 : x ≤ p^e := hx2.trans pe1
        have a3 : x^(j+2) ≤ p^e*R' := by rw [show x^(j+2) = x * x^(j+1) by ring]; exact Nat.mul_le_mul a2 a1
        have hlt_xy : (x-1)^(j+2) < p^e*R' :=
          lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega : x - 1 < x) (by omega)) a3
        have e1 : sig (c*(p^e*R')) = sc * sig (p^e*R') := sig_mul cop
        have k1 : sig (c*(p^e*R')) * (x-1)^(j+2) ≤ sc * x^(j+2) * (p^e*R') := by
          rw [e1, mul_assoc]
          exact le_trans (Nat.mul_le_mul_left sc rs) (by rw [mul_assoc])
        have k2 : sc * x^(j+2) * (p^e*R') + 38 * (p^e*R') ≤ 2 * c * (x-1)^(j+2) * (p^e*R') := by
          have := Nat.mul_le_mul_right (p^e*R') hx3
          rwa [add_mul] at this
        have k3 : 38 * (x-1)^(j+2) < 38 * (p^e*R') := Nat.mul_lt_mul_of_pos_left hlt_xy (by norm_num)
        have k4 : (sig (c*(p^e*R')) + 38) * (x-1)^(j+2) < (2*(c*(p^e*R'))) * (x-1)^(j+2) := by
          rw [add_mul]
          calc sig (c*(p^e*R')) * (x-1)^(j+2) + 38 * (x-1)^(j+2)
              < sig (c*(p^e*R')) * (x-1)^(j+2) + 38 * (p^e*R') := by omega
            _ ≤ sc * x^(j+2) * (p^e*R') + 38 * (p^e*R') := by omega
            _ ≤ 2 * c * (x-1)^(j+2) * (p^e*R') := k2
            _ = (2*(c*(p^e*R'))) * (x-1)^(j+2) := by ring
        have k5 : sig (c*(p^e*R')) + 38 < 2*(c*(p^e*R')) := Nat.lt_of_mul_lt_mul_right k4
        omega
      · have a1 : x^(j+1) ≤ R' := (Nat.pow_le_pow_left (by omega : x ≤ p+2) _).trans R'ge
        have a2 : x ≤ p^e := hx2.trans pe1
        have a3 : x^(j+2) ≤ p^e*R' := by rw [show x^(j+2) = x * x^(j+1) by ring]; exact Nat.mul_le_mul a2 a1
        have := Nat.mul_le_mul_left c a3; omega
      · exact hg' (cop_PRM pP (by omega))
      · obtain ⟨i, rfl⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
        have hb : c*(p+2)^(j+1)*p^(1+i) < Bd := by
          have h1 : (p+2)^(j+1)*p^(1+i) ≤ p^(1+i)*R' := by rw [mul_comm]; exact Nat.mul_le_mul_left _ R'ge
          calc c*(p+2)^(j+1)*p^(1+i) = c*((p+2)^(j+1)*p^(1+i)) := by ring
            _ ≤ c*(p^(1+i)*R') := Nat.mul_le_mul_left c h1
            _ < Bd := top
        have hl := hloop i hb
        have copp' : Nat.Coprime c (p^(1+i)) := Nat.Coprime.pow_right _ copp
        have copR' : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
          ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
        have cop2 : Nat.Coprime (c*p^(1+i)) R' :=
          Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
        have hsig : sig (c*p^(1+i)) = sc * geo p (1+i) := by rw [sig_mul copp', sig_pow_geo pP]
        have hN : c*(p^(1+i)*R') = c*p^(1+i)*R' := by ring
        rw [hN] at top defn hDpos hDle hDmod defi
        rw [← hsig] at hl
        exact srchD_good hBd j (c*p^(1+i)) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
          cop2 hR' top defn hDpos hDle hDmod defi

-- Separate kernel checks for D <= 38 (keeps CI RAM low)
set_option maxHeartbeats 0 in
private lemma srchD_2_1 : srchD (10^21 / 71) 2 (3*5^2*7*43^1) (4*geo 5 2*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_2_2 : srchD (10^21 / 71) 2 (3*5^2*7*43^2) (4*geo 5 2*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_2_3 : srchD (10^21 / 71) 2 (3*5^2*7*43^3) (4*geo 5 2*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_2_4 : srchD (10^21 / 71) 2 (3*5^2*7*43^4) (4*geo 5 2*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_2_5 : srchD (10^21 / 71) 2 (3*5^2*7*43^5) (4*geo 5 2*8*geo 43 5) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_2_6 : srchD (10^21 / 71) 2 (3*5^2*7*43^6) (4*geo 5 2*8*geo 43 6) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_3_1 : srchD (10^21 / 71) 2 (3*5^3*7*43^1) (4*geo 5 3*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_3_2 : srchD (10^21 / 71) 2 (3*5^3*7*43^2) (4*geo 5 3*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_3_3 : srchD (10^21 / 71) 2 (3*5^3*7*43^3) (4*geo 5 3*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_3_4 : srchD (10^21 / 71) 2 (3*5^3*7*43^4) (4*geo 5 3*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_3_5 : srchD (10^21 / 71) 2 (3*5^3*7*43^5) (4*geo 5 3*8*geo 43 5) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_3_6 : srchD (10^21 / 71) 2 (3*5^3*7*43^6) (4*geo 5 3*8*geo 43 6) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_4_1 : srchD (10^21 / 71) 2 (3*5^4*7*43^1) (4*geo 5 4*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_4_2 : srchD (10^21 / 71) 2 (3*5^4*7*43^2) (4*geo 5 4*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_4_3 : srchD (10^21 / 71) 2 (3*5^4*7*43^3) (4*geo 5 4*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_4_4 : srchD (10^21 / 71) 2 (3*5^4*7*43^4) (4*geo 5 4*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_4_5 : srchD (10^21 / 71) 2 (3*5^4*7*43^5) (4*geo 5 4*8*geo 43 5) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_5_1 : srchD (10^21 / 71) 2 (3*5^5*7*43^1) (4*geo 5 5*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_5_2 : srchD (10^21 / 71) 2 (3*5^5*7*43^2) (4*geo 5 5*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_5_3 : srchD (10^21 / 71) 2 (3*5^5*7*43^3) (4*geo 5 5*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_5_4 : srchD (10^21 / 71) 2 (3*5^5*7*43^4) (4*geo 5 5*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_5_5 : srchD (10^21 / 71) 2 (3*5^5*7*43^5) (4*geo 5 5*8*geo 43 5) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_6_1 : srchD (10^21 / 71) 2 (3*5^6*7*43^1) (4*geo 5 6*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_6_2 : srchD (10^21 / 71) 2 (3*5^6*7*43^2) (4*geo 5 6*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_6_3 : srchD (10^21 / 71) 2 (3*5^6*7*43^3) (4*geo 5 6*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_6_4 : srchD (10^21 / 71) 2 (3*5^6*7*43^4) (4*geo 5 6*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_7_1 : srchD (10^21 / 71) 2 (3*5^7*7*43^1) (4*geo 5 7*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_7_2 : srchD (10^21 / 71) 2 (3*5^7*7*43^2) (4*geo 5 7*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_7_3 : srchD (10^21 / 71) 2 (3*5^7*7*43^3) (4*geo 5 7*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_7_4 : srchD (10^21 / 71) 2 (3*5^7*7*43^4) (4*geo 5 7*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_8_1 : srchD (10^21 / 71) 2 (3*5^8*7*43^1) (4*geo 5 8*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_8_2 : srchD (10^21 / 71) 2 (3*5^8*7*43^2) (4*geo 5 8*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_8_3 : srchD (10^21 / 71) 2 (3*5^8*7*43^3) (4*geo 5 8*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_8_4 : srchD (10^21 / 71) 2 (3*5^8*7*43^4) (4*geo 5 8*8*geo 43 4) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_9_1 : srchD (10^21 / 71) 2 (3*5^9*7*43^1) (4*geo 5 9*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_9_2 : srchD (10^21 / 71) 2 (3*5^9*7*43^2) (4*geo 5 9*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_9_3 : srchD (10^21 / 71) 2 (3*5^9*7*43^3) (4*geo 5 9*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_10_1 : srchD (10^21 / 71) 2 (3*5^10*7*43^1) (4*geo 5 10*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_10_2 : srchD (10^21 / 71) 2 (3*5^10*7*43^2) (4*geo 5 10*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_10_3 : srchD (10^21 / 71) 2 (3*5^10*7*43^3) (4*geo 5 10*8*geo 43 3) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_11_1 : srchD (10^21 / 71) 2 (3*5^11*7*43^1) (4*geo 5 11*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_11_2 : srchD (10^21 / 71) 2 (3*5^11*7*43^2) (4*geo 5 11*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_12_1 : srchD (10^21 / 71) 2 (3*5^12*7*43^1) (4*geo 5 12*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_12_2 : srchD (10^21 / 71) 2 (3*5^12*7*43^2) (4*geo 5 12*8*geo 43 2) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_13_1 : srchD (10^21 / 71) 2 (3*5^13*7*43^1) (4*geo 5 13*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_14_1 : srchD (10^21 / 71) 2 (3*5^14*7*43^1) (4*geo 5 14*8*geo 43 1) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma srchD_15_1 : srchD (10^21 / 71) 2 (3*5^15*7*43^1) (4*geo 5 15*8*geo 43 1) 71 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma excl_D {a b R : ℕ} (hR : Rest 2 71 R)
    (top : 3*5^(2+a)*7*43^(1+b)*R < 10^21 / 71)
    (defn : sig (3*5^(2+a)*7*43^(1+b)*R) < 2*(3*5^(2+a)*7*43^(1+b)*R))
    (hDpos : 0 < 2*(3*5^(2+a)*7*43^(1+b)*R) - sig (3*5^(2+a)*7*43^(1+b)*R))
    (hDle : 2*(3*5^(2+a)*7*43^(1+b)*R) - sig (3*5^(2+a)*7*43^(1+b)*R) ≤ 38)
    (hDmod : (2*(3*5^(2+a)*7*43^(1+b)*R) - sig (3*5^(2+a)*7*43^(1+b)*R)) % 4 = 2)
    (defi : ∀ d ∈ (3*5^(2+a)*7*43^(1+b)*R).properDivisors, sig d < 2*d) : False := by
  have Rge : 71*73*79 ≤ R := by
    simp only [Rest] at hR
    obtain ⟨p1, e1, R1, P1, hp1, he1, hR1, rfl⟩ := hR
    obtain ⟨p2, e2, R2, P2, hp2, he2, hR2, rfl⟩ := hR1
    obtain ⟨p3, e3, P3, hp3, he3, rfl⟩ := hR2
    have h2 : 73 ≤ p2 := by by_contra hlt; interval_cases p2 <;> omega
    have h3 : 79 ≤ p3 := by by_contra hlt; interval_cases p3 <;> first | omega | norm_num at P3
    have f1 : 71 ≤ p1^e1 := le_trans hp1 (Nat.le_self_pow (by omega) p1)
    have f2 : 73 ≤ p2^e2 := le_trans h2 (Nat.le_self_pow (by omega) p2)
    have f3 : 79 ≤ p3^e3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
    have hm := Nat.mul_le_mul f1 (Nat.mul_le_mul f2 f3)
    simpa [mul_assoc] using hm
  have ha : a ≤ 13 := by
    by_contra hgt
    have h5 : 5^16 ≤ 5^(2+a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h43 : 43 ≤ 43^(1+b) := le_trans (by norm_num) (Nat.le_self_pow (by omega) 43)
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5)) h43) Rge
    norm_num at hle top; linarith
  have hb : b ≤ 6 := by
    by_contra hgt
    have h5 : 5^2 ≤ 5^(2+a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h43 : 43^8 ≤ 43^(1+b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5)) h43) Rge
    norm_num at hle top; linarith
  have cpR : ∀ q, q.Prime → q < 71 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 2 71 R hR q hq hlt)
  have c1 : Nat.Coprime 3 (5^(2+a)) := Nat.Coprime.pow_right _ (by norm_num)
  have c2 : Nat.Coprime (3*5^(2+a)) 7 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have c3 : Nat.Coprime (3*5^(2+a)*7) (43^(1+b)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))) (by norm_num))
  have hsig : sig (3*5^(2+a)*7*43^(1+b)) = 4*geo 5 (2+a)*8*geo 43 (1+b) := by
    rw [sig_mul c3, sig_mul c2, sig_mul c1, sig_prime (by norm_num : Nat.Prime 3),
        sig_pow_geo (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
        sig_pow_geo (by norm_num : Nat.Prime 43)]
  have cop : Nat.Coprime (3*5^(2+a)*7*43^(1+b)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (cpR 3 (by norm_num) (by norm_num)) (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (cpR 7 (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
  have run (h : srchD (10^21 / 71) 2 (3*5^(2+a)*7*43^(1+b)) (4*geo 5 (2+a)*8*geo 43 (1+b)) 71 = true) : False :=
    srchD_good (by norm_num) 2 _ 71 R (by rw [hsig]; exact h) (by norm_num) (by positivity) cop hR top defn hDpos hDle hDmod defi
  interval_cases a <;> interval_cases b

  · exact run srchD_2_1
  · exact run srchD_2_2
  · exact run srchD_2_3
  · exact run srchD_2_4
  · exact run srchD_2_5
  · exact run srchD_2_6
  · have hle := Nat.mul_le_mul_left (3*5^2*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_3_1
  · exact run srchD_3_2
  · exact run srchD_3_3
  · exact run srchD_3_4
  · exact run srchD_3_5
  · exact run srchD_3_6
  · have hle := Nat.mul_le_mul_left (3*5^3*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_4_1
  · exact run srchD_4_2
  · exact run srchD_4_3
  · exact run srchD_4_4
  · exact run srchD_4_5
  · have hle := Nat.mul_le_mul_left (3*5^4*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^4*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_5_1
  · exact run srchD_5_2
  · exact run srchD_5_3
  · exact run srchD_5_4
  · exact run srchD_5_5
  · have hle := Nat.mul_le_mul_left (3*5^5*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^5*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_6_1
  · exact run srchD_6_2
  · exact run srchD_6_3
  · exact run srchD_6_4
  · have hle := Nat.mul_le_mul_left (3*5^6*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^6*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^6*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_7_1
  · exact run srchD_7_2
  · exact run srchD_7_3
  · exact run srchD_7_4
  · have hle := Nat.mul_le_mul_left (3*5^7*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^7*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^7*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_8_1
  · exact run srchD_8_2
  · exact run srchD_8_3
  · exact run srchD_8_4
  · have hle := Nat.mul_le_mul_left (3*5^8*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^8*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^8*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_9_1
  · exact run srchD_9_2
  · exact run srchD_9_3
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^9*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_10_1
  · exact run srchD_10_2
  · exact run srchD_10_3
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^10*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_11_1
  · exact run srchD_11_2
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^11*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_12_1
  · exact run srchD_12_2
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^12*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_13_1
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^13*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_14_1
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^14*7*43^7) Rge; norm_num at hle top; linarith
  · exact run srchD_15_1
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^2) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^3) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^4) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^5) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^6) Rge; norm_num at hle top; linarith
  · have hle := Nat.mul_le_mul_left (3*5^15*7*43^7) Rge; norm_num at hle top; linarith

private lemma sig_ratio_cut {b5 b43 e1 e2 e3 e4 p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ha1 : 2 ≤ a1) (ha2 : 2 ≤ a2) (ha3 : 2 ≤ a3) (ha4 : 2 ≤ a4)
    (hp1 : a1 ≤ p1) (hp2 : a2 ≤ p2) (hp3 : a3 ≤ p3) (hp4 : a4 ≤ p4)
    (hbd : 4*8*5*43*a1*a2*a3*a4 ≤ 2*3*7*(4*42*(a1-1)*(a2-1)*(a3-1)*(a4-1)))
    (h71 : 71 ≤ a1) :
    sig (3*5^b5*7*43^b43*p1^e1*p2^e2*p3^e3*p4^e4) ≤ 2*(3*5^b5*7*43^b43*p1^e1*p2^e2*p3^e3*p4^e4) := by
  have cop_p : ∀ {x y : ℕ}, x.Prime → y.Prime → x < y → Nat.Coprime x y := fun hx hy hxy =>
    (Nat.coprime_primes hx hy).mpr (by omega)
  have c5 : Nat.Coprime 3 (5^b5) := Nat.Coprime.pow_right _ (by norm_num)
  have c7 : Nat.Coprime (3*5^b5) 7 := Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have c43 : Nat.Coprime (3*5^b5*7) (43^b43) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))) (by norm_num))
  have cp_pre : ∀ {q : ℕ}, q.Prime → 71 ≤ q → Nat.Coprime (3*5^b5*7*43^b43) q := fun {q} hq hq' =>
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (cop_p (by norm_num) hq (by omega)) (Nat.Coprime.pow_left _ (cop_p (by norm_num) hq (by omega))))
      (cop_p (by norm_num) hq (by omega))) (Nat.Coprime.pow_left _ (cop_p (by norm_num) hq (by omega)))
  have c1 : Nat.Coprime (3*5^b5*7*43^b43) (p1^e1) := Nat.Coprime.pow_right _ (cp_pre P1 (by omega))
  have c2 : Nat.Coprime (3*5^b5*7*43^b43*p1^e1) (p2^e2) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (cp_pre P2 (by omega)) (Nat.Coprime.pow_left _ (cop_p P1 P2 h12)))
  have c3 : Nat.Coprime (3*5^b5*7*43^b43*p1^e1*p2^e2) (p3^e3) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P3 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P3 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P3 h23)))
  have c4 : Nat.Coprime (3*5^b5*7*43^b43*p1^e1*p2^e2*p3^e3) (p4^e4) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P4 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P4 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P4 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P4 h34)))
  set n := 3*5^b5*7*43^b43*p1^e1*p2^e2*p3^e3*p4^e4 with hn
  have hsn : sig n = 4*sig (5^b5)*8*sig (43^b43)*sig (p1^e1)*sig (p2^e2)*sig (p3^e3)*sig (p4^e4) := by
    rw [hn, sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1, sig_mul c43, sig_mul c7, sig_mul c5,
        sig_prime (by norm_num : Nat.Prime 3), sig_prime (by norm_num : Nat.Prime 7)]
  have r5 := pp_bound (by norm_num : Nat.Prime 5) (by norm_num : 2 ≤ 5) le_rfl b5
  have r43 := pp_bound (by norm_num : Nat.Prime 43) (by norm_num : 2 ≤ 43) le_rfl b43
  have r1 := pp_bound P1 ha1 hp1 e1
  have r2 := pp_bound P2 ha2 hp2 e2
  have r3 := pp_bound P3 ha3 hp3 e3
  have r4 := pp_bound P4 ha4 hp4 e4
  set D := 4*42*(a1-1)*(a2-1)*(a3-1)*(a4-1) with hD
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r5 r43) r1) r2) r3) r4
  have hprod : sig n * D ≤ (2*n) * D := by
    calc sig n * D
        = 4*8*((sig (5^b5)*4)*(sig (43^b43)*42)*(sig (p1^e1)*(a1-1))*(sig (p2^e2)*(a2-1))*(sig (p3^e3)*(a3-1))*(sig (p4^e4)*(a4-1))) := by rw [hsn, hD]; ring
      _ ≤ 4*8*((5*5^b5)*(43*43^b43)*(a1*p1^e1)*(a2*p2^e2)*(a3*p3^e3)*(a4*p4^e4)) := Nat.mul_le_mul_left _ hmul
      _ = (4*8*5*43*a1*a2*a3*a4)*(5^b5*43^b43*p1^e1*p2^e2*p3^e3*p4^e4) := by ring
      _ ≤ (2*3*7*D)*(5^b5*43^b43*p1^e1*p2^e2*p3^e3*p4^e4) := Nat.mul_le_mul_right _ hbd
      _ = (2*n)*D := by rw [hn]; ring
  have Dpos : 0 < D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)) (by omega)
  exact Nat.le_of_mul_le_mul_right hprod Dpos

private def ds22575 : List ℕ := [1,3,5,7,15,21,25,35,43,75,105,129,175,215,301,525,645,903,1075,1505,3225,4515,7525]
private lemma cert22575 : testChain 22575 25 18 21073 0 0 ds22575 = true := by decide +kernel

private lemma excl_all {E a b R : ℕ} (hE : E = 2 ∨ E = 14 ∨ E = 17) (hR : Rest 3 71 R)
    (top : 3*5^(2+a)*7*43^(1+b)*R < 10^21)
    (eqn : sig (3*5^(2+a)*7*43^(1+b)*R) = 2*(3*5^(2+a)*7*43^(1+b)*R) + E)
    (defi : ∀ d ∈ (3*5^(2+a)*7*43^(1+b)*R).properDivisors, sig d < 2*d) : False := by
  rcases hE with rfl | rfl | rfl
  · exact excl_E2 hR top eqn defi
  · exact excl_E14 hR top eqn defi
  · have cpR : ∀ q, q.Prime → q < 71 → Nat.Coprime q R := fun q hq hlt =>
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 71 R hR q hq hlt)
    have c3 : Nat.Coprime 3 (5^(2+a)*7*43^(1+b)*R) :=
      Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (by norm_num))
          (Nat.Coprime.pow_right _ (by norm_num)))
        (cpR 3 (by norm_num) (by norm_num))
    have h4 : 2 ∣ sig (3*5^(2+a)*7*43^(1+b)*R) := by
      rw [show 3*5^(2+a)*7*43^(1+b)*R = 3*(5^(2+a)*7*43^(1+b)*R) by ring, sig_mul c3,
          sig_prime (by norm_num : Nat.Prime 3)]
      exact dvd_mul_of_dvd_left ⟨2, by norm_num⟩ _
    rw [eqn] at h4; omega

private lemma mod4_of_odd_dvd4 {m s : ℕ} (ho : Odd m) (h4 : 4 ∣ s) (hpos : 0 < 2*m - s) :
    (2*m - s) % 4 = 2 := by
  obtain ⟨k, rfl⟩ := ho
  obtain ⟨j, rfl⟩ := h4
  omega

set_option maxHeartbeats 800000 in
private lemma box_22575 {a b e1 e2 e3 e4 p1 p2 p3 p4 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (hp1 : 71 ≤ p1) (hp2 : p1+2 ≤ p2) (hp3 : p2+2 ≤ p3) (hp4 : p3+2 ≤ p4)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (top : 3*5^a*7*43^b*p1^e1*p2^e2*p3^e3*p4^e4 < 10^21)
    (hw : (3*5^a*7*43^b*p1^e1*p2^e2*p3^e3*p4^e4).Weird)
    (hdef : ∀ x ∈ (3*5^a*7*43^b*p1^e1*p2^e2*p3^e3*p4^e4).properDivisors, x.Deficient) : False := by
  by_cases h151 : 151 ≤ p1
  · have h2 : 157 ≤ p2 := by by_contra hlt; interval_cases p2 <;> first | omega | norm_num at P2
    have h3 : 163 ≤ p3 := by by_contra hlt; interval_cases p3 <;> first | omega | norm_num at P3
    have h4 : 167 ≤ p4 := by by_contra hlt; interval_cases p4 <;> first | omega | norm_num at P4
    have hsig := sig_ratio_cut (b5:=a) (b43:=b) (e1:=e1) (e2:=e2) (e3:=e3) (e4:=e4)
      P1 P2 P3 P4 (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h151 h2 h3 h4 (by norm_num) (by norm_num)
    have hab : 3*5^a*7*43^b*p1^e1*p2^e2*p3^e3*p4^e4 <
        ∑ i ∈ (3*5^a*7*43^b*p1^e1*p2^e2*p3^e3*p4^e4).properDivisors, i := hw.1
    rw [sig_eq] at hsig; omega
  have hp1_le : p1 ≤ 150 := by omega
  by_cases h277 : 277 ≤ p2
  · have h3 : 281 ≤ p3 := by by_contra hlt; interval_cases p3 <;> first | omega | norm_num at P3
    have h4 : 283 ≤ p4 := by by_contra hlt; interval_cases p4 <;> first | omega | norm_num at P4
    have hsig := sig_ratio_cut (b5:=a) (b43:=b) (e1:=e1) (e2:=e2) (e3:=e3) (e4:=e4)
      P1 P2 P3 P4 (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hp1 h277 h3 h4 (by norm_num) (by norm_num)
    have hab : 3*5^a*7*43^b*p1^e1*p2^e2*p3^e3*p4^e4 <
        ∑ i ∈ (3*5^a*7*43^b*p1^e1*p2^e2*p3^e3*p4^e4).properDivisors, i := hw.1
    rw [sig_eq] at hsig; omega
  have hp2_le : p2 ≤ 276 := by omega
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 + a' := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 1 + b' := ⟨b - 1, by omega⟩
  set B := 22575 with hB
  set M := 5^a'*43^b'*p1^e1*p2^e2*p3^e3 with hM
  have en : 3*5^(2+a')*7*43^(1+b')*p1^e1*p2^e2*p3^e3*p4^e4 = B*M*p4^e4 := by simp only [hB, hM]; ring
  have Mpos : 0 < M := by simp only [hM]; have := P1.pos; have := P2.pos; have := P3.pos; positivity
  have hp2_73 : 73 ≤ p2 := by by_contra hlt; interval_cases p2 <;> omega
  have hp3_79 : 79 ≤ p3 := by by_contra hlt; interval_cases p3 <;> first | omega | norm_num at P3
  have hp3_le : p3 ≤ 2923448 := by
    have f1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
    have f2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
    have f3 : p3 ≤ p3^e3 := Nat.le_self_pow (by omega) p3
    have f4 : p4 ≤ p4^e4 := Nat.le_self_pow (by omega) p4
    have h5' : 25 ≤ 5^(2+a') := by
      calc 25 = 5^2 := by norm_num
        _ ≤ 5^(2+a') := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h43' : 43 ≤ 43^(1+b') := le_trans (by norm_num) (Nat.le_self_pow (by omega) 43)
    have hprod : 22575 * 71 * 73 * p3 * p3 ≤ 3*5^(2+a')*7*43^(1+b')*p1^e1*p2^e2*p3^e3*p4^e4 := by
      have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num : 3 ≤ 3) h5') (by norm_num : 7 ≤ 7)) h43')
        (le_trans hp1 f1)) (le_trans hp2_73 f2)) f3
      have hm2 := Nat.mul_le_mul hm1 (le_trans (by omega : p3 ≤ p4) f4)
      calc 22575 * 71 * 73 * p3 * p3 = 3 * 25 * 7 * 43 * 71 * 73 * p3 * p3 := by norm_num
        _ ≤ 3 * 5^(2+a') * 7 * 43^(1+b') * p1^e1 * p2^e2 * p3^e3 * p4^e4 := by simpa [mul_assoc] using hm2
    by_contra hgt
    have : 2923449 * 2923449 ≤ p3 * p3 := Nat.mul_le_mul (by omega) (by omega)
    have hbig : 22575 * 71 * 73 * (2923449 * 2923449) ≤ 22575 * 71 * 73 * p3 * p3 := by
      calc 22575 * 71 * 73 * (2923449 * 2923449) ≤ 22575 * 71 * 73 * (p3 * p3) := Nat.mul_le_mul_left _ this
        _ = 22575 * 71 * 73 * p3 * p3 := by ring
    norm_num at hbig; linarith
  have hfull : ∀ z : Finset ℕ, (∀ x, x ∣ B*M → x < B*M → x+2*18 ≤ wt z → x ∈ z) →
      25+2*18 ≤ wt z → 21073*M ≤ wt z := by
    intro z closed init
    obtain ⟨e1', rfl⟩ : ∃ e1', e1 = e1' + 1 := ⟨e1 - 1, by omega⟩
    obtain ⟨e2', rfl⟩ : ∃ e2', e2 = e2' + 1 := ⟨e2 - 1, by omega⟩
    set M' := 5^a'*43^b'*p1^e1'*p2^e2'*p3^e3 with hM'
    have hMM' : M = p1 * p2 * M' := by simp only [hM, hM', pow_succ]; ring
    have M'pos : 0 < M' := by simp only [hM']; have := P1.pos; have := P2.pos; have := P3.pos; positivity
    have mx' : bounded 2923448 M' := by
      simp only [hM']
      exact bound_prod (bound_prod (bound_prod (bound_prod
        (bound_pwr (by norm_num) (by omega) _)
        (bound_pwr (by norm_num) (by omega) _))
        (bound_pwr P1 (by omega) _))
        (bound_pwr P2 (by omega) _))
        (bound_pwr P3 (by omega) _)
    have base1 : 21073 ≤ wt z := by
      have := chain closed (one_dvd M) (by norm_num) Mpos (by simpa using init) ds22575 cert22575
      simpa using this
    have step_p1 : 21073 * p1 ≤ wt z :=
      chain closed (hMM' ▸ ⟨p2*M', by ring⟩) P1.pos Mpos (by omega) ds22575 cert22575
    have step_p1p2 : 21073 * (p1 * p2) ≤ wt z :=
      chain closed (hMM' ▸ dvd_mul_right (p1*p2) M') (Nat.mul_pos P1.pos P2.pos) Mpos (by nlinarith) ds22575 cert22575
    suffices ∀ u, u ∣ M' → 21073 * (p1 * p2 * u) ≤ wt z by
      rw [hMM']; exact this M' (dvd_refl _)
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu
      have up := Nat.pos_of_dvd_of_pos hu M'pos
      have dv : p1 * p2 * u ∣ M := by rw [hMM']; exact Nat.mul_dvd_mul_left (p1*p2) hu
      refine chain closed dv (by have := P1.pos; have := P2.pos; positivity) Mpos ?_ ds22575 cert22575
      by_cases one : u = 1
      · subst one; rw [mul_one]; calc 25 * (p1 * p2) + 2 * 18 ≤ 21073 * (p1 * p2) := by nlinarith
          _ ≤ wt z := step_p1p2
      obtain ⟨p, pr, pd⟩ := Nat.exists_prime_and_dvd one
      have lim := mx' p pr (dvd_trans pd hu)
      obtain ⟨w, rfl⟩ := pd
      have wp := Nat.pos_of_mul_pos_left up
      have wl : w < p * w := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt wp
      have sm := ih w wl (dvd_trans (dvd_mul_left _ _) hu)
      have dv_pw : p * w ∣ M := by rw [hMM']; exact dvd_mul_of_dvd_right hu (p1*p2)
      have dv_p2pw : p2 * (p * w) ∣ M := by rw [hMM', mul_assoc]; exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left p2 hu) p1
      have step_pw : 21073 * (p * w) ≤ wt z := by
        refine chain closed dv_pw (by have := pr.pos; positivity) Mpos ?_ ds22575 cert22575
        have h25p : 25 * p + 2 * 18 ≤ 21073 * (p1 * p2) := by nlinarith
        nlinarith
      have step_p2pw : 21073 * (p2 * (p * w)) ≤ wt z := by
        refine chain closed dv_p2pw (by have := P2.pos; have := pr.pos; positivity) Mpos ?_ ds22575 cert22575
        have h25p2 : 25 * p2 + 2 * 18 ≤ 21073 := by omega
        nlinarith
      have h25p1 : 25 * p1 + 2 * 18 ≤ 21073 := by omega
      nlinarith
  have oP : ∀ {q}, q.Prime → 71 ≤ q → Odd q := fun hq h => hq.odd_of_ne_two (by omega)
  have cp : ∀ {q}, q.Prime → q < p4 → Nat.Coprime q p4 := fun hq hlt => (Nat.coprime_primes hq P4).mpr (by omega)
  have cop : Nat.Coprime (B*M) p4 := by
    rw [show B*M = 3*5^2*7*43*(5^a'*43^b'*p1^e1*p2^e2*p3^e3) by simp only [hB, hM]; ring]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (cp (by norm_num) (by omega)) (Nat.Coprime.pow_left 2 (cp (by norm_num) (by omega))))
        (cp (by norm_num) (by omega))) (cp (by norm_num) (by omega)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ (cp (by norm_num) (by omega)))
        (Nat.Coprime.pow_left _ (cp (by norm_num) (by omega))))
        (Nat.Coprime.pow_left _ (cp P1 (by omega))))
        (Nat.Coprime.pow_left _ (cp P2 (by omega))))
        (Nat.Coprime.pow_left _ (cp P3 (by omega))))
  have oddm : Odd (B*M) := by
    rw [hB, hM]
    exact Odd.mul (by norm_num : Odd 22575)
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul
        (Odd.pow (by decide)) (Odd.pow (by decide)))
        (Odd.pow (oP P1 hp1))) (Odd.pow (oP P2 (by omega)))) (Odd.pow (oP P3 (by omega))))
  have hD_imp : ¬ ((p4+2)*18 ≤ 21073*M) → 0 < 2*(B*M) - sig (B*M) → 2*(B*M) - sig (B*M) ≤ 38 := by
    intro hnb hDpos
    push Not at hnb
    have hab_n : 2*(B*M*p4^e4) < sig (B*M*p4^e4) := by
      have hw1 : B*M*p4^e4 < ∑ i ∈ (B*M*p4^e4).properDivisors, i := by
        have := hw.1; rwa [en] at this
      rw [sig_eq]; omega
    have np := nearPerfect P4 cop hab_n
    set D := 2*(B*M) - sig (B*M) with hD
    have hD_eq : 2*(B*M) = sig (B*M) + D := by omega
    have hDp4 : D * p4 < 2*(B*M) := by
      have h1 : p4 * (sig (B*M) + D) = 2*(B*M) * p4 := by rw [← hD_eq]; ring
      have h2 : 2*(B*M)*(p4 - 1) + 2*(B*M) = 2*(B*M)*p4 := by
        calc 2*(B*M)*(p4 - 1) + 2*(B*M) = 2*(B*M)*((p4 - 1) + 1) := by ring
          _ = 2*(B*M)*p4 := by rw [Nat.sub_add_cancel P4.pos]
      rw [mul_add] at h1
      rw [mul_comm D p4]; omega
    have Mge : 71*73*79 ≤ M := by
      have f1 : 71 ≤ p1^e1 := le_trans hp1 (Nat.le_self_pow (by omega) p1)
      have f2 : 73 ≤ p2^e2 := le_trans hp2_73 (Nat.le_self_pow (by omega) p2)
      have f3 : 79 ≤ p3^e3 := le_trans hp3_79 (Nat.le_self_pow (by omega) p3)
      have h1 : 1 ≤ 5^a'*43^b' := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3
      calc 71*73*79 ≤ p1^e1*p2^e2*p3^e3 := by simpa [mul_assoc] using hm
        _ = 1*(p1^e1*p2^e2*p3^e3) := by ring
        _ ≤ (5^a'*43^b')*(p1^e1*p2^e2*p3^e3) := Nat.mul_le_mul_right _ h1
        _ = M := by simp only [hM]; ring
    by_contra hgt; push Not at hgt
    have h39 : 39 ≤ D := by omega
    have k1 : 39 * (21073*M - 36) ≤ D * (p4 * 18) := by
      have hp4_lo : 21073*M - 36 ≤ p4 * 18 := by omega
      exact Nat.mul_le_mul h39 hp4_lo
    have k2 : D * (p4 * 18) < 2 * B * M * 18 := by
      calc D * (p4 * 18) = (D * p4) * 18 := by ring
        _ < (2*(B*M)) * 18 := Nat.mul_lt_mul_of_pos_right hDp4 (by norm_num)
        _ = 2 * B * M * 18 := by ring
    have k3 : 2 * B * M * 18 ≤ 39 * (21073*M - 36) := by
      rw [hB]
      have hM : 409457 ≤ M := by norm_num at Mge; exact Mge
      omega
    omega
  have hnotD : ¬ (0 < 2*(B*M) - sig (B*M) ∧ 2*(B*M) - sig (B*M) ≤ 38) := by
    intro ⟨hDpos, hDle⟩
    have hR2 : Rest 2 71 (p1^e1*(p2^e2*p3^e3)) :=
      rest_succ P1 hp1 he1 (rest_succ P2 (by omega) he2 (rest_zero P3 (by omega) he3))
    have enR : 3*5^(2+a')*7*43^(1+b')*(p1^e1*(p2^e2*p3^e3)) = B*M := by simp only [hB, hM]; ring
    have htop_m : B*M < 10^21 / 71 := by
      have : B*M*71 ≤ B*M*p4^e4 := Nat.mul_le_mul_left _ (le_trans (by omega : 71 ≤ p4) (Nat.le_self_pow (by omega) p4))
      rw [en] at top; omega
    have h4' : 4 ∣ sig (B*M) := by
      have c3 : Nat.Coprime 3 (5^(2+a')*7*43^(1+b')*(p1^e1*(p2^e2*p3^e3))) := by
        have cp3 : ∀ {q}, q.Prime → 71 ≤ q → Nat.Coprime 3 q := fun hq h => (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
        exact Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (by norm_num))
            (Nat.Coprime.pow_right _ (by norm_num)))
          (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (cp3 P1 hp1))
            (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (cp3 P2 (by omega))) (Nat.Coprime.pow_right _ (cp3 P3 (by omega)))))
      have h4_eq : B*M = 3*(5^(2+a')*7*43^(1+b')*(p1^e1*(p2^e2*p3^e3))) := by rw [← enR]; ring
      rw [h4_eq, sig_mul c3, sig_prime (by norm_num : Nat.Prime 3)]; exact dvd_mul_right 4 _
    have hmod : (2*(B*M) - sig (B*M)) % 4 = 2 := mod4_of_odd_dvd4 oddm h4' hDpos
    have hdef_m : ∀ d ∈ (3*5^(2+a')*7*43^(1+b')*(p1^e1*(p2^e2*p3^e3))).properDivisors, sig d < 2*d := by
      intro d hd
      apply deficient_sig
      apply hdef d
      rw [en, ← enR]
      obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
      have hp4e_pos : 0 < p4^e4 := pow_pos P4.pos e4
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd1 (dvd_mul_right _ _),
        lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right _ hp4e_pos)⟩
    have hBpos : 0 < B := by rw [hB]; norm_num
    have hsig_lt : sig (B*M) < 2*(B*M) := by
      have hd_bm : B*M ∈ (B*M*p4^e4).properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, ?_⟩
        have h1 : 1 < p4^e4 := lt_of_lt_of_le P4.one_lt (Nat.le_self_pow (by omega) p4)
        have h2 : B*M * 1 < B*M * p4^e4 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos hBpos Mpos)
        simpa using h2
      exact deficient_sig (hdef (B*M) (by rwa [en]))
    have hDpos' := hDpos
    have hDle' := hDle
    have hmod' := hmod
    exact excl_D hR2 (enR.symm ▸ htop_m) (enR.symm ▸ hsig_lt) (enR.symm ▸ hDpos') (enR.symm ▸ hDle') (enR.symm ▸ hmod') hdef_m
  have small_ok : ∀ E : ℕ, 0 < E → E < 18 → 2*(B*M*p4^e4)+E = sig (B*M*p4^e4) → hits start0 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 14 ∨ E = 17
    · exfalso
      have hR : Rest 3 71 (p1^e1*(p2^e2*(p3^e3*p4^e4))) :=
        rest_succ P1 hp1 he1 (rest_succ P2 (by omega) he2 (rest_succ P3 (by omega) he3 (rest_zero P4 (by omega) he4)))
      have enR : 3*5^(2+a')*7*43^(1+b')*(p1^e1*(p2^e2*(p3^e3*p4^e4))) = B*M*p4^e4 := by simp only [hB, hM]; ring
      exact excl_all hE hR (by rw [enR, ← en]; exact top) (by rw [enR]; exact heq.symm)
        (fun d hd => deficient_sig (hdef d (by rwa [en, ← enR])))
    · exact small_hits0 E h0 h1 hE
  exact concludeTopD (B:=B) (K:=25) (L:=18) (S:=21073) (M:=M) (s:=p4) (h:=e4)
    P4 cop he4 (by omega) Mpos oddm (by norm_num)
    (by rw [hB, sig22575])
    (by rw [hB]; norm_num)
    (by rw [hB]; norm_num)
    (Or.inr hnotD) hD_imp hfull start0
    (by intro d hd; simp only [start0, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by rw [hB]; norm_num, by rw [hB]; norm_num⟩)
    init0
    (by decide)
    small_ok
    (by rwa [← en])
    (by intro x hx; exact hdef x (by rwa [en]))

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro xs ys ⟨hslots, hys, hlen⟩ ⟨_, hpair⟩
  dsimp only
  intro hlt hweird hdef
  match xs, hslots with
  | [x3, x5, x7, x43], .cons h3 (.cons h5 (.cons h7 (.cons h43 .nil))) =>
    match ys, hlen, hys with
    | [y1, y2, y3, y4], _, hy =>
      simp only [List.foldr_cons, List.foldr_nil] at hy
      obtain ⟨h1lo, _, P1, _, e1pos, h2lo, _, P2, _, e2pos, h3lo, _, P3, _, e3pos,
              h4lo, _, P4, _, e4pos, _⟩ := hy
      rcases h3 with ⟨_, h3p, h3e, h3f⟩
      rcases h5 with ⟨_, h5p, h5e, _⟩
      rcases h7 with ⟨_, h7p, h7e, h7f⟩
      rcases h43 with ⟨_, h43p, h43e, _⟩
      have h3e' : x3.2 = 1 := (h3f rfl).symm
      have h7e' : x7.2 = 1 := (h7f rfl).symm
      have hp1_71 : 71 ≤ y1.1 := by
        by_contra hlt'
        interval_cases y1.1 <;> try omega
        all_goals norm_num at P1
      have h3p' : x3.1 = 3 := h3p.symm
      have h5p' : x5.1 = 5 := h5p.symm
      have h7p' : x7.1 = 7 := h7p.symm
      have h43p' : x43.1 = 43 := h43p.symm
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p', h3e', h5p', h7p', h7e', h43p'] at hlt hweird hdef
      norm_num at hlt hweird hdef
      have en : 3 * (5 ^ x5.2 * (7 * (43 ^ x43.2 * (y1.1 ^ y1.2 * (y2.1 ^ y2.2 * (y3.1 ^ y3.2 * y4.1 ^ y4.2)))))) =
          3 * 5 ^ x5.2 * 7 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by ring
      rw [en] at hlt hweird hdef
      exact box_22575 P1 P2 P3 P4 hp1_71 h2lo h3lo h4lo h5e h43e
        e1pos e2pos e3pos e4pos hlt hweird
        (fun d hd => hdef d (Nat.mem_properDivisors.mp hd).1 (Nat.mem_properDivisors.mp hd).2)
