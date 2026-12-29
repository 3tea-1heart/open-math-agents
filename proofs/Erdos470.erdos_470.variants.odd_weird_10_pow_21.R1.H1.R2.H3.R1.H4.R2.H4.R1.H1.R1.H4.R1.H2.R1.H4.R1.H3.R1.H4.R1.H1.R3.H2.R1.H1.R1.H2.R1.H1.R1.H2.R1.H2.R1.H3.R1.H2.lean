import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTop/srch/excl framework for depth-19 Erdos470 leaf H2.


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

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp hp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

/-- sum of divisors of a prime power, peeled once. -/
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

/-- sigma (B*M) ≥ sigma B * M. -/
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

private lemma concludeTopGen {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 55 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 56*L ≤ 54*S)
    (big : (s+2)*L ≤ S*M)
    (getFull : ∀ z : Finset ℕ, K+2*L ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → S*M ≤ wt z)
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
  -- maximal band among proper divisors of m
  let m := B*M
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
  have full := getFull z (wi.trans (maxz b hmc)) closed
  -- every proper divisor of m is in z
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
  -- P ≥ S*M
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  -- excess
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  -- hE : Q = n + E + 1
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  -- deficiency of n' = m * s^(h-1)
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
  -- representation of E1 by proper divisors of n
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
    -- large case: E1 = x + s*y
    push Not at c1 c2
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
        -- s*y0 ≤ P + m + L ≤ s*(P - L)
        have m_le : B*M + 56*L ≤ 54*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (56*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 56*L)*M = B*M + 56*L*M := by ring
          have : 54*S*M = 54*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 55*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private def start : Finset ℕ := {45,37,25,15,9,5,3,1}
private lemma initial : band start 37 := by
  intro i lo hi
  change i+37 ≤ 140 at hi
  have u : i ≤ 103 := by omega
  interval_cases i
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,37},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,37},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,15,37},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,45},by decide,by decide⟩
  · exact ⟨{3,5,15,37},by decide,by decide⟩
  · exact ⟨{1,3,5,15,37},by decide,by decide⟩
  · exact ⟨{1,9,15,37},by decide,by decide⟩
  · exact ⟨{1,25,37},by decide,by decide⟩
  · exact ⟨{3,9,15,37},by decide,by decide⟩
  · exact ⟨{1,3,9,15,37},by decide,by decide⟩
  · exact ⟨{5,9,15,37},by decide,by decide⟩
  · exact ⟨{1,5,9,15,37},by decide,by decide⟩
  · exact ⟨{1,5,25,37},by decide,by decide⟩
  · exact ⟨{3,5,9,15,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,37},by decide,by decide⟩
  · exact ⟨{1,3,5,25,37},by decide,by decide⟩
  · exact ⟨{1,9,25,37},by decide,by decide⟩
  · exact ⟨{1,3,9,15,45},by decide,by decide⟩
  · exact ⟨{3,9,25,37},by decide,by decide⟩
  · exact ⟨{1,3,9,25,37},by decide,by decide⟩
  · exact ⟨{5,9,25,37},by decide,by decide⟩
  · exact ⟨{1,5,9,25,37},by decide,by decide⟩
  · exact ⟨{1,15,25,37},by decide,by decide⟩
  · exact ⟨{3,5,9,25,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,37},by decide,by decide⟩
  · exact ⟨{1,3,15,25,37},by decide,by decide⟩
  · exact ⟨{5,15,25,37},by decide,by decide⟩
  · exact ⟨{1,5,15,25,37},by decide,by decide⟩
  · exact ⟨{5,9,25,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,37},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,37},by decide,by decide⟩
  · exact ⟨{1,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37},by decide,by decide⟩
  · exact ⟨{5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{5,9,37,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,15,37,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
private lemma small_hits (E : ℕ) (h0 : 0 < E) (h1 : E < 37)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)) : hits start E := by
  interval_cases E
  · exact ⟨{1},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,5},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{1,9},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exact ⟨{5,9},by decide,by decide⟩
  · exact ⟨{1,5,9},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exact ⟨{3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exfalso; exact hE (by simp)
private lemma cop_small {x i : ℕ} (X : x.Prime) (lo : 0 < i) (hi : i < x) : i.Coprime x :=
  (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd lo h; omega)).symm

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

/-- near-perfect inequality: abundance of `m*s^h` forces `2m(s-1) < s*sig m`. -/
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

/-! ## leaf check for excess E (largest prime s ≥ p) -/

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
  · -- h = 1
    subst h0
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
  · -- h ≥ 2
    obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h'-1, by omega⟩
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

/-- generic exponent loop: `W*q^e < T` bound, continuation gets `F*q^e`, `S*geo q e`. -/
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


/-! ## congruence filters:
- For E ∈ {2, 7, 11, 22}: 3, 5, 37, 43 ∤ sigma of a unitary part.
- For E = 36: 4, 5, 37, 43 ∤ sigma of a unitary part (since N is odd, 2N + 36 ≡ 2 (mod 4)). -/

private def okm1 (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 37 != 0 && x % 43 != 0

private lemma okm1_true {x N E sR : ℕ} (dN : 23865 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : okm1 x = true := by
  simp only [okm1, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

private def okm36 (x : ℕ) : Bool := x % 4 != 0 && x % 5 != 0 && x % 37 != 0 && x % 43 != 0

private lemma okm36_true {x N sR : ℕ} (dN : 7955 ∣ N) (oddN : Odd N) (eq : x * sR = 2*N + 36) :
    okm36 x = true := by
  simp only [okm36, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro hx; obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
    rcases oddN with ⟨j, hj⟩; rw [mul_assoc] at eq; omega
  · intro hx; obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx; rw [mul_assoc] at eq; omega
  · intro hx; obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx; rw [mul_assoc] at eq; omega
  · intro hx; obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx; rw [mul_assoc] at eq; omega

private def okmNone (_ : ℕ) : Bool := true

/-! ## primes ≥ 47 are coprime to the product of the odd primes 5..43 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 47 ≤ p) :
    Nat.gcd p 2180460221945005 = 1 := by
  have e : PL.prod = 2180460221945005 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 47 := by decide
  obtain ⟨h1, h2⟩ := hb n hn
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by have := Nat.le_of_dvd h1 hd; omega)

/-! ## the remaining part: j+1 prime powers with increasing primes ≥ p0 -/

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


/-! ## prime loop over one residue class mod 6, parameterized by filter `flt` -/

private def pL (flt : ℕ → Bool) (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 2180460221945005 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !flt sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL flt Bd c sc j k cap f (p+6)

private def Concl (flt : ℕ → Bool) (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 47 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 2180460221945005 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!flt (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (flt : ℕ → Bool) (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl flt Bd c sc j k p

private lemma pL_sound {flt : ℕ → Bool} {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL flt Bd c sc j k cap f y = true → 47 ≤ y → Cover flt Bd c sc j k cap y := by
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
          exact eLoop_sound (k := fun c' sc' => !flt sc' || k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold Concl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

/-! ## generic step core for increasing prime powers -/

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private lemma step_core_gen {flt : ℕ → Bool} {Bd j : ℕ} {g : ℕ → ℕ → ℕ → Bool}
    {c p0 R : ℕ}
    (cov1 : Cover flt Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover flt Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 47 ≤ p0) (cpos : 0 < c) (cop : Nat.Coprime c R)
    (hR : Rest (j+1) p0 R) (top : c*R < Bd)
    (defi : ∀ d ∈ (c*R).properDivisors, sig d < 2*d)
    (ab : 2*(c*R) < sig (c*R))
    (use_k : ∀ p e R', p.Prime → p0 ≤ p → 0 < e → Rest j (p+2) R' → R = p^e*R' →
      (!flt (sig (c*p^e)) || g (c*p^e) (sig (c*p^e)) (p+2)) = true → False) : False := by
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
  have conc : Concl flt Bd c sc j g p := by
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
    have k3 : 2*(c*(p^e*R')) * (x-1)^(j+2) < sc * sig (p^e*R') * (x-1)^(j+2) := by
      rw [← e1]; exact Nat.mul_lt_mul_of_pos_right ab Ypos
    have k4 : 2*(c*(p^e*R')) * (x-1)^(j+2) = 2*c*(x-1)^(j+2)*(p^e*R') := by ring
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
    have hsig : sig (c*p^(1+i)) = sc * geo p (1+i) := by rw [sig_mul copp', sig_pow_geo pP]
    rw [← hsig] at hl
    exact use_k p (1+i) R' pP hp (by omega) hR' rfl hl

/-! ## srch1 for E ∈ {2, 7, 11, 22} (with okm1) -/

private def leaf1 (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 7 && chkE Bd c sc p0 11 && chkE Bd c sc p0 22)

private def step1 (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL okm1 Bd c sc j g Bd 4000 (st 1 p0 c sc) && pL okm1 Bd c sc j g Bd 4000 (st 5 p0 c sc))

private def srch1 (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leaf1 Bd
  | j+1 => step1 Bd (srch1 Bd j) j

private def Good1 (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 47 ≤ p0 → 0 < c → 23865 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf1_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : Good1 Bd E 0 (leaf1 Bd) := by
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
  simp only [leaf1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | ⟨⟨⟨h2, h7⟩, h11⟩, h22⟩
  · omega
  · rcases hE with rfl | rfl | rfl | rfl
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h7
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h11
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h22

private lemma step1_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hg : Good1 Bd E j g) : Good1 Bd E (j+1) (step1 Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 47 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 47 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have ab : 2*(c*R) < sig (c*R) := by
      have : 0 < E := by rcases hE with h|h|h|h <;> omega
      omega
    exact step_core_gen (pL_sound 4000 _ h1 st1) (pL_sound 4000 _ h5 st5)
      hp0 cpos cop hR top defi ab (fun p e R' pP hp he hR' heqR hl => by
        rw [heqR] at cop top eqn defi
        have copp : Nat.Coprime c (p^e) :=
          Nat.Coprime.coprime_dvd_right (dvd_mul_right (p^e) R') cop
        have copR' : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
          ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
        have cop2 : Nat.Coprime (c*p^e) R' :=
          Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
        have hN : c*(p^e*R') = c*p^e*R' := by ring
        rw [hN] at top eqn defi
        have hok : okm1 (sig (c*p^e)) = true := by
          apply okm1_true (N := c*p^e*R') (sR := sig R')
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _ hE
          rw [← sig_mul cop2]; exact eqn
        rw [hok] at hl
        simp only [Bool.not_true, Bool.false_or] at hl
        exact hg (c*p^e) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
          (dvd_mul_of_dvd_left dc _) cop2 hR' top eqn defi)

private lemma srch1_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : ∀ j, Good1 Bd E j (srch1 Bd j)
  | 0 => leaf1_good hE
  | j+1 => step1_good hE (srch1_good hE j)

/-! ## srch36 for E = 36 (with okm36: 4, 5, 37, 43 ∤ sigma) -/

private def leaf36 (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || chkE Bd c sc p0 36

private def step36 (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL okm36 Bd c sc j g Bd 4000 (st 1 p0 c sc) && pL okm36 Bd c sc j g Bd 4000 (st 5 p0 c sc))

private def srch36 (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leaf36 Bd
  | j+1 => step36 Bd (srch36 Bd j) j

private def Good36 (Bd j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 47 ≤ p0 → 0 < c → 7955 ∣ c → Odd (c*R) → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + 36 →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf36_good {Bd : ℕ} : Good36 Bd 0 (leaf36 Bd) := by
  intro c p0 R hs hp0 cpos dc oddN cop hR top eqn defi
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
  simp only [leaf36, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | h36
  · omega
  · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h36

private lemma step36_good {Bd j : ℕ} {g : ℕ → ℕ → ℕ → Bool}
    (hg : Good36 Bd j g) : Good36 Bd (j+1) (step36 Bd g j) := by
  intro c p0 R hs hp0 cpos dc oddN cop hR top eqn defi
  simp only [step36, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 47 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 47 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have ab : 2*(c*R) < sig (c*R) := by omega
    exact step_core_gen (pL_sound 4000 _ h1 st1) (pL_sound 4000 _ h5 st5)
      hp0 cpos cop hR top defi ab (fun p e R' pP hp he hR' heqR hl => by
        rw [heqR] at oddN cop top eqn defi
        have copR' : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
          ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
        have cop2 : Nat.Coprime (c*p^e) R' :=
          Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
        have hN : c*(p^e*R') = c*p^e*R' := by ring
        rw [hN] at oddN top eqn defi
        have hok : okm36 (sig (c*p^e)) = true := by
          apply okm36_true (N := c*p^e*R') (sR := sig R')
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) oddN
          rw [← sig_mul cop2]; exact eqn
        rw [hok] at hl
        simp only [Bool.not_true, Bool.false_or] at hl
        exact hg (c*p^e) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
          (dvd_mul_of_dvd_left dc _) oddN cop2 hR' top eqn defi)

private lemma srch36_good {Bd : ℕ} : ∀ j, Good36 Bd j (srch36 Bd j)
  | 0 => leaf36_good
  | j+1 => step36_good (srch36_good j)

/-! ## rbound: proves t ≤ 7343 and r ≤ 21051 directly from deficiency + size -/

private def rLeaf (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || (decide (p0 ≤ 7345) && (decide (Bd ≤ c*21052*21054) || decide (sc*21052^2 ≤ 2*c*21051^2)))

private def rStep (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL okmNone Bd c sc j g Bd 4000 (st 1 p0 c sc) && pL okmNone Bd c sc j g Bd 4000 (st 5 p0 c sc))

private def rBound (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => rLeaf Bd
  | j+1 => rStep Bd (rBound Bd j) (j+1)

private lemma rLeaf_good {Bd : ℕ} (c p0 r g1 s h : ℕ)
    (hs : rLeaf Bd c (sig c) p0 = true) (hp0 : 47 ≤ p0) (cpos : 0 < c)
    (rP : r.Prime) (sP : s.Prime) (hpr : p0 ≤ r) (hg1 : 0 < g1) (hh : 0 < h) (hrs : r + 2 ≤ s)
    (cop : Nat.Coprime c (r^g1 * s^h))
    (top : c * (r^g1 * s^h) < Bd) (ab : 2*(c*(r^g1*s^h)) < sig (c*(r^g1*s^h)))
    (defi : ∀ d ∈ (c*(r^g1*s^h)).properDivisors, sig d < 2*d) : p0 ≤ 7345 ∧ r ≤ 21051 := by
  have r1 : r ≤ r^g1 := Nat.le_self_pow (by omega) r
  have s1 : s ≤ s^h := Nat.le_self_pow (by omega) s
  simp only [rLeaf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with h1 | ⟨hp0le, h1 | h1⟩
  · exfalso
    have hr2 : 2 ≤ r := rP.two_le
    have hs2 : 2 ≤ s := sP.two_le
    have hR2 : 2 ≤ r^g1 * s^h := by nlinarith
    have := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
    omega
  · refine ⟨hp0le, ?_⟩
    by_contra hbig; push Not at hbig
    have := Nat.mul_le_mul_left c (Nat.mul_le_mul ((show 21052 ≤ r by omega).trans r1) ((show 21054 ≤ s by omega).trans s1))
    omega
  · refine ⟨hp0le, ?_⟩
    by_contra hbig; push Not at hbig
    have hR : Rest 1 21052 (r^g1 * s^h) := rest_succ rP (by omega) hg1 (rest_zero sP (by omega) hh)
    have rs := rest_sig 1 21052 (r^g1 * s^h) hR 21052 (by norm_num) le_rfl
    have e1 : sig (c * (r^g1 * s^h)) = sig c * sig (r^g1 * s^h) := sig_mul cop
    have Ypos : 0 < (21052 - 1)^2 := by norm_num
    have k1 : sig c * sig (r^g1 * s^h) * 21051^2 ≤ sig c * (21052^2 * (r^g1 * s^h)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left (sig c) rs
    have k2 : sig c * (21052^2 * (r^g1 * s^h)) ≤ 2*c*21051^2*(r^g1 * s^h) := by
      have := Nat.mul_le_mul_right (r^g1 * s^h) h1
      calc sig c * (21052^2 * (r^g1 * s^h)) = sig c * 21052^2 * (r^g1 * s^h) := by ring
        _ ≤ 2*c*21051^2*(r^g1 * s^h) := this
    have k3 : 2*(c*(r^g1*s^h)) * 21051^2 < sig c * sig (r^g1 * s^h) * 21051^2 := by
      rw [← e1]; exact Nat.mul_lt_mul_of_pos_right ab Ypos
    have k4 : 2*(c*(r^g1*s^h)) * 21051^2 = 2*c*21051^2*(r^g1 * s^h) := by ring
    omega

private lemma rest_head_eq {j p1 e1 R1 p2 e2 R2 : ℕ}
    (p1P : p1.Prime) (he1 : 0 < e1) (hR1 : Rest j (p1+2) R1)
    (p2P : p2.Prime) (he2 : 0 < e2) (hR2 : Rest j (p2+2) R2)
    (heq : p1^e1 * R1 = p2^e2 * R2) : p1 = p2 ∧ e1 = e2 ∧ R1 = R2 := by
  have dp1 : p1 ∣ p2^e2 * R2 := heq ▸ dvd_mul_of_dvd_left (dvd_pow_self p1 (by omega)) _
  have dp2 : p2 ∣ p1^e1 * R1 := heq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p2 (by omega)) _
  have h12 : p1 = p2 := by
    by_contra hne
    have hlt1 : ¬ p1 ∣ p2^e2 := fun hd => hne ((Nat.prime_dvd_prime_iff_eq p1P p2P).mp (p1P.dvd_of_dvd_pow hd))
    have hlt2 : ¬ p2 ∣ p1^e1 := fun hd => hne ((Nat.prime_dvd_prime_iff_eq p2P p1P).mp (p2P.dvd_of_dvd_pow hd)).symm
    have hd1 : p1 ∣ R2 := ((Nat.Prime.dvd_mul p1P).mp dp1).resolve_left hlt1
    have hd2 : p2 ∣ R1 := ((Nat.Prime.dvd_mul p2P).mp dp2).resolve_left hlt2
    rcases lt_or_gt_of_ne hne with h | h
    · exact rest_ndvd j (p2+2) R2 hR2 p1 p1P (by omega) hd1
    · exact rest_ndvd j (p1+2) R1 hR1 p2 p2P (by omega) hd2
  subst h12
  have cp1 : Nat.Coprime p1 R1 := (Nat.Prime.coprime_iff_not_dvd p1P).mpr (rest_ndvd j (p1+2) R1 hR1 p1 p1P (by omega))
  have cp2 : Nat.Coprime p1 R2 := (Nat.Prime.coprime_iff_not_dvd p1P).mpr (rest_ndvd j (p1+2) R2 hR2 p1 p1P (by omega))
  have hR1pos : 0 < R1 := lt_of_lt_of_le (pow_pos (by omega : 0 < p1+2) (j+1)) (rest_ge j (p1+2) R1 hR1)
  have hR2pos : 0 < R2 := lt_of_lt_of_le (pow_pos (by omega : 0 < p1+2) (j+1)) (rest_ge j (p1+2) R2 hR2)
  have he : e1 = e2 := by
    have v1 : Nat.factorization (p1^e1 * R1) p1 = e1 := by
      rw [Nat.factorization_mul (pow_ne_zero _ p1P.ne_zero) hR1pos.ne']
      simp [Nat.Prime.factorization_pow p1P, Nat.factorization_eq_zero_of_not_dvd (Nat.Prime.coprime_iff_not_dvd p1P |>.mp cp1)]
    have v2 : Nat.factorization (p1^e2 * R2) p1 = e2 := by
      rw [Nat.factorization_mul (pow_ne_zero _ p1P.ne_zero) hR2pos.ne']
      simp [Nat.Prime.factorization_pow p1P, Nat.factorization_eq_zero_of_not_dvd (Nat.Prime.coprime_iff_not_dvd p1P |>.mp cp2)]
    rw [heq] at v1; exact v1.symm.trans v2
  subst he
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left (pow_pos p1P.pos _) heq⟩

set_option maxHeartbeats 800000 in
private lemma rStep_3_good {Bd : ℕ} (c p0 p q t r g1 s h d e f : ℕ)
    (hs : rBound Bd 3 c (sig c) p0 = true)
    (hp0 : 47 ≤ p0) (cpos : 0 < c)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (hp : p0 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs' : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg1 : 0 < g1) (hh : 0 < h)
    (cop : Nat.Coprime c (p^d*q^e*t^f*r^g1*s^h))
    (top : c*(p^d*q^e*t^f*r^g1*s^h) < Bd)
    (ab : 2*(c*(p^d*q^e*t^f*r^g1*s^h)) < sig (c*(p^d*q^e*t^f*r^g1*s^h)))
    (defi : ∀ x ∈ (c*(p^d*q^e*t^f*r^g1*s^h)).properDivisors, sig x < 2*x) :
    t ≤ 7343 ∧ r ≤ 21051 := by
  by_contra hbad
  have hR1_0 : Rest 1 (t+2) (r^g1*s^h) := rest_succ Rp hr hg1 (rest_zero Sp hs' hh)
  have hR2_0 : Rest 2 (q+2) (t^f*(r^g1*s^h)) := rest_succ T ht hf hR1_0
  have hR3_0 : Rest 3 (p+2) (q^e*(t^f*(r^g1*s^h))) := rest_succ Q hq he hR2_0
  have hR4 : Rest 4 p0 (p^d*(q^e*(t^f*(r^g1*s^h)))) := rest_succ P hp hd hR3_0
  have heq4 : p^d*q^e*t^f*r^g1*s^h = p^d*(q^e*(t^f*(r^g1*s^h))) := by ring
  rw [heq4] at cop top ab defi
  change rStep Bd (rBound Bd 2) 3 c (sig c) p0 = true at hs
  simp only [rStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with h1 | ⟨ha1, ha5⟩
  · have hge := rest_ge 4 p0 _ hR4
    have : 2 ≤ p^d*(q^e*(t^f*(r^g1*s^h))) := by
      have : 47^5 ≤ p^d*(q^e*(t^f*(r^g1*s^h))) := (Nat.pow_le_pow_left hp0 5).trans hge
      omega
    have := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
    omega
  · have st1a : 47 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5a : 47 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core_gen (pL_sound 4000 _ ha1 st1a) (pL_sound 4000 _ ha5 st5a)
      hp0 cpos cop hR4 top defi ab (fun p1 e1 R1 p1P hp1 he1 hR1 heq1 hl1 => by
        simp only [okmNone, Bool.not_true, Bool.false_or] at hl1
        obtain ⟨rfl, rfl, rfl⟩ := rest_head_eq P hd hR3_0 p1P he1 hR1 heq1
        set c1 := c * p^d with hc1
        have heq_c1 : c*(p^d*(q^e*(t^f*(r^g1*s^h)))) = c1*(q^e*(t^f*(r^g1*s^h))) := by rw [hc1]; ring
        rw [heq_c1] at top ab defi
        have cop1 : Nat.Coprime c1 (q^e*(t^f*(r^g1*s^h))) :=
          Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) cop)
            (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd P).mpr (rest_ndvd 3 (p+2) _ hR3_0 p P (by omega))))
        change rStep Bd (rBound Bd 1) 2 c1 (sig c1) (p+2) = true at hl1
        simp only [rStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl1
        rcases hl1 with hl1 | ⟨hb1, hb5⟩
        · have : 47^4 ≤ q^e*(t^f*(r^g1*s^h)) := (Nat.pow_le_pow_left (by omega : 47 ≤ p+2) 4).trans (rest_ge 3 (p+2) _ hR3_0)
          have := defi c1 (mem_pd (dvd_mul_right c1 _) (by nlinarith [Nat.mul_pos cpos (pow_pos P.pos d)]))
          omega
        · have st1b : 47 ≤ st 1 (p+2) c1 (sig c1) := by unfold st; have := le_max_left (p+2) (sig c1/(2*c1-sig c1)+1); omega
          have st5b : 47 ≤ st 5 (p+2) c1 (sig c1) := by unfold st; have := le_max_left (p+2) (sig c1/(2*c1-sig c1)+1); omega
          exact step_core_gen (pL_sound 4000 _ hb1 st1b) (pL_sound 4000 _ hb5 st5b)
            (by omega) (Nat.mul_pos cpos (pow_pos P.pos d)) cop1 hR3_0 top defi ab
            (fun q1 e2 R2 q1P hq1 he2 hR2 heq2 hl2 => by
              simp only [okmNone, Bool.not_true, Bool.false_or] at hl2
              obtain ⟨rfl, rfl, rfl⟩ := rest_head_eq Q he hR2_0 q1P he2 hR2 heq2
              set c2 := c1 * q^e with hc2
              have heq_c2 : c1*(q^e*(t^f*(r^g1*s^h))) = c2*(t^f*(r^g1*s^h)) := by rw [hc2]; ring
              rw [heq_c2] at top ab defi
              have cop2 : Nat.Coprime c2 (t^f*(r^g1*s^h)) :=
                Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) cop1)
                  (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Q).mpr (rest_ndvd 2 (q+2) _ hR2_0 q Q (by omega))))
              change rStep Bd (rLeaf Bd) 1 c2 (sig c2) (q+2) = true at hl2
              simp only [rStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl2
              rcases hl2 with hl2 | ⟨hc1', hc5'⟩
              · have : 47^3 ≤ t^f*(r^g1*s^h) := (Nat.pow_le_pow_left (by omega : 47 ≤ q+2) 3).trans (rest_ge 2 (q+2) _ hR2_0)
                have := defi c2 (mem_pd (dvd_mul_right c2 _) (by nlinarith [Nat.mul_pos (Nat.mul_pos cpos (pow_pos P.pos d)) (pow_pos Q.pos e)]))
                omega
              · have st1c : 47 ≤ st 1 (q+2) c2 (sig c2) := by unfold st; have := le_max_left (q+2) (sig c2/(2*c2-sig c2)+1); omega
                have st5c : 47 ≤ st 5 (q+2) c2 (sig c2) := by unfold st; have := le_max_left (q+2) (sig c2/(2*c2-sig c2)+1); omega
                exact step_core_gen (pL_sound 4000 _ hc1' st1c) (pL_sound 4000 _ hc5' st5c)
                  (by omega) (Nat.mul_pos (Nat.mul_pos cpos (pow_pos P.pos d)) (pow_pos Q.pos e)) cop2 hR2_0 top defi ab
                  (fun t1 e3 R3 t1P ht1 he3 hR3 heq3 hl3 => by
                    simp only [okmNone, Bool.not_true, Bool.false_or] at hl3
                    obtain ⟨rfl, rfl, rfl⟩ := rest_head_eq T hf hR1_0 t1P he3 hR3 heq3
                    set c3 := c2 * t^f with hc3
                    have heq_c3 : c2*(t^f*(r^g1*s^h)) = c3*(r^g1*s^h) := by rw [hc3]; ring
                    rw [heq_c3] at top ab defi
                    have cop3 : Nat.Coprime c3 (r^g1*s^h) :=
                      Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) cop2)
                        (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd T).mpr (rest_ndvd 1 (t+2) _ hR1_0 t T (by omega))))
                    have ⟨ht2, r_le⟩ := rLeaf_good c3 (t+2) r g1 s h hl3 (by omega)
                      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos cpos (pow_pos P.pos d)) (pow_pos Q.pos e)) (pow_pos T.pos f))
                      Rp Sp hr hg1 hh hs' cop3 top ab defi
                    exact hbad ⟨by omega, r_le⟩)))


/-! ## Main proof for B = 3^2 * 5^2 * 37 * 43 = 357975 + 5 free primes ≥ 47 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig9 : sig 9 = 13 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,37,43,45,75,111,129,185,215,225,333,387,555,645,925,1075,1591,1665,1935,2775,3225,4773,7955,8325,9675,14319,23865,39775,71595,119325]

private lemma certB : testChain 357975 43 37 315841 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 357975 = 673816 := by
  change sig (9*25*37*43) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*37) 43)]
  rw [sig_mul (by decide : Nat.Coprime (9*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 9 25)]
  rw [sig9, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 43)]

private def tupc1 : Bool :=
  eLoop (10^21) (9*37*43*47^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*43*47^5) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*47^5) 43 F2 S2 (fun F3 S3 =>
        !okm1 S3 || srch1 (10^21) 4 F3 S3 47) 40 (43^1) (geo 43 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc1_ok : tupc1 = true := by decide +kernel

private def tupc36 : Bool :=
  eLoop (10^21) (9*37*43*47^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*43*47^5) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*47^5) 43 F2 S2 (fun F3 S3 =>
        !okm36 S3 || srch36 (10^21) 4 F3 S3 47) 40 (43^1) (geo 43 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc36_ok : tupc36 = true := by decide +kernel

private def tupR : Bool :=
  eLoop (10^21) (9*37*43*47^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*43*47^5) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*47^5) 43 F2 S2 (fun F3 S3 =>
        rBound (10^21) 3 F3 S3 47) 40 (43^1) (geo 43 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupR_ok : tupR = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)
    (oddN : Odd (9*5^(2+x)*37^(1+y)*43^(1+z) * R)) (hR : Rest 4 47 R)
    (top : 9*5^(2+x)*37^(1+y)*43^(1+z) * R < 10^21)
    (eqn : sig (9*5^(2+x)*37^(1+y)*43^(1+z) * R)
      = 2*(9*5^(2+x)*37^(1+y)*43^(1+z) * R) + E)
    (defi : ∀ d ∈ (9*5^(2+x)*37^(1+y)*43^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 47 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 47 R hR q hq hlt)
  have c9 : Nat.Coprime 9 R := by
    rw [show (9:ℕ) = 3^2 by norm_num]
    exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 9 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (9*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c43 : Nat.Coprime (9*5^(2+x)*37^(1+y)) (43^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (9*5^(2+x)*37^(1+y)*43^(1+z))
      = 13*geo 5 (2+x)*geo 37 (1+y)*geo 43 (1+z) := by
    rw [sig_mul c43, sig_mul c37, sig_mul c5, sig9, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (9*5^(2+x)*37^(1+y)*43^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c9
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
  have Rge : 47^(4+1) ≤ R := rest_ge 4 47 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p43 : 43 ≤ 43^(1+z) := Nat.le_self_pow (by omega) 43
  have bx : 9*37*43*47^5*5^(2+x) < 10^21 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+x)) p37) p43) Rge
    calc 9*37*43*47^5*5^(2+x) = 9*5^(2+x)*37*43*47^(4+1) := by ring
      _ ≤ 9*5^(2+x)*37^(1+y)*43^(1+z)*R := this
      _ < 10^21 := top
  have by_ : 9*5^(2+x)*43*47^5*37^(1+y) < 10^21 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+x)*37^(1+y)) p43) Rge
    calc 9*5^(2+x)*43*47^5*37^(1+y) = 9*5^(2+x)*37^(1+y)*43*47^(4+1) := by ring
      _ ≤ 9*5^(2+x)*37^(1+y)*43^(1+z)*R := this
      _ < 10^21 := top
  have bz : 9*5^(2+x)*37^(1+y)*47^5*43^(1+z) < 10^21 := by
    have := Nat.mul_le_mul_left (9*5^(2+x)*37^(1+y)*43^(1+z)) Rge
    calc 9*5^(2+x)*37^(1+y)*47^5*43^(1+z) = 9*5^(2+x)*37^(1+y)*43^(1+z)*47^(4+1) := by ring
      _ ≤ 9*5^(2+x)*37^(1+y)*43^(1+z)*R := this
      _ < 10^21 := top
  have dK36 : 7955 ∣ 9*5^(2+x)*37^(1+y)*43^(1+z) := by
    rw [show (7955:ℕ) = 5*37*43 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 9)
      (dvd_pow_self 37 (by omega))) (dvd_pow_self 43 (by omega))
  rcases hE with rfl | rfl | rfl | rfl | rfl
  · have hE1 : (2:ℕ) = 2 ∨ 2 = 7 ∨ 2 = 11 ∨ 2 = 22 := Or.inl rfl
    have dK1 : 23865 ∣ 9*5^(2+x)*37^(1+y)*43^(1+z) := by
      rw [show (23865:ℕ) = 3*5*37*43 by norm_num]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by norm_num : (3:ℕ) ∣ 9) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega))) (dvd_pow_self 43 (by omega))
    have t0 := tupc1_ok; unfold tupc1 at t0
    have t3 := eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 2 t0 x bx) y by_) z bz
    have hok : okm1 (13*geo 5 (2+x)*geo 37 (1+y)*geo 43 (1+z)) = true := by
      apply okm1_true (N := 9*5^(2+x)*37^(1+y)*43^(1+z)*R) (sR := sig R) (dvd_mul_of_dvd_left dK1 _) _ hE1
      rw [← hsig, ← sig_mul cop]; exact eqn
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srch1_good hE1 4 _ 47 R t3 (by norm_num) (by positivity) dK1 cop hR top eqn defi
  · have hE1 : (7:ℕ) = 2 ∨ 7 = 7 ∨ 7 = 11 ∨ 7 = 22 := Or.inr (Or.inl rfl)
    have dK1 : 23865 ∣ 9*5^(2+x)*37^(1+y)*43^(1+z) := by
      rw [show (23865:ℕ) = 3*5*37*43 by norm_num]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by norm_num : (3:ℕ) ∣ 9) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega))) (dvd_pow_self 43 (by omega))
    have t0 := tupc1_ok; unfold tupc1 at t0
    have t3 := eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 2 t0 x bx) y by_) z bz
    have hok : okm1 (13*geo 5 (2+x)*geo 37 (1+y)*geo 43 (1+z)) = true := by
      apply okm1_true (N := 9*5^(2+x)*37^(1+y)*43^(1+z)*R) (sR := sig R) (dvd_mul_of_dvd_left dK1 _) _ hE1
      rw [← hsig, ← sig_mul cop]; exact eqn
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srch1_good hE1 4 _ 47 R t3 (by norm_num) (by positivity) dK1 cop hR top eqn defi
  · have hE1 : (11:ℕ) = 2 ∨ 11 = 7 ∨ 11 = 11 ∨ 11 = 22 := Or.inr (Or.inr (Or.inl rfl))
    have dK1 : 23865 ∣ 9*5^(2+x)*37^(1+y)*43^(1+z) := by
      rw [show (23865:ℕ) = 3*5*37*43 by norm_num]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by norm_num : (3:ℕ) ∣ 9) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega))) (dvd_pow_self 43 (by omega))
    have t0 := tupc1_ok; unfold tupc1 at t0
    have t3 := eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 2 t0 x bx) y by_) z bz
    have hok : okm1 (13*geo 5 (2+x)*geo 37 (1+y)*geo 43 (1+z)) = true := by
      apply okm1_true (N := 9*5^(2+x)*37^(1+y)*43^(1+z)*R) (sR := sig R) (dvd_mul_of_dvd_left dK1 _) _ hE1
      rw [← hsig, ← sig_mul cop]; exact eqn
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srch1_good hE1 4 _ 47 R t3 (by norm_num) (by positivity) dK1 cop hR top eqn defi
  · have hE1 : (22:ℕ) = 2 ∨ 22 = 7 ∨ 22 = 11 ∨ 22 = 22 := Or.inr (Or.inr (Or.inr rfl))
    have dK1 : 23865 ∣ 9*5^(2+x)*37^(1+y)*43^(1+z) := by
      rw [show (23865:ℕ) = 3*5*37*43 by norm_num]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by norm_num : (3:ℕ) ∣ 9) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega))) (dvd_pow_self 43 (by omega))
    have t0 := tupc1_ok; unfold tupc1 at t0
    have t3 := eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 2 t0 x bx) y by_) z bz
    have hok : okm1 (13*geo 5 (2+x)*geo 37 (1+y)*geo 43 (1+z)) = true := by
      apply okm1_true (N := 9*5^(2+x)*37^(1+y)*43^(1+z)*R) (sR := sig R) (dvd_mul_of_dvd_left dK1 _) _ hE1
      rw [← hsig, ← sig_mul cop]; exact eqn
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srch1_good hE1 4 _ 47 R t3 (by norm_num) (by positivity) dK1 cop hR top eqn defi
  · have t0 := tupc36_ok; unfold tupc36 at t0
    have t3 := eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 2 t0 x bx) y by_) z bz
    have hok : okm36 (13*geo 5 (2+x)*geo 37 (1+y)*geo 43 (1+z)) = true := by
      apply okm36_true (N := 9*5^(2+x)*37^(1+y)*43^(1+z)*R) (sR := sig R) (dvd_mul_of_dvd_left dK36 _) oddN
      rw [← hsig, ← sig_mul cop]; exact eqn
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srch36_good 4 _ 47 R t3 (by norm_num) (by positivity) dK36 oddN cop hR top eqn defi

private def smallU : Finset ℕ := {1,3,5,9,15}

set_option maxHeartbeats 4000000 in
private lemma boxH2 (a b c d e f g h p q t r s : ℕ)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oR : Odd r) (oS : Odd s)
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 9*5^a*37^b*43^c*p^d*q^e*t^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h43 : 1 ≤ 43^c' := Nat.one_le_pow _ _ (by norm_num)
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) p
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) q
  have htf : t ≤ t^f := Nat.le_self_pow (by omega) t
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have hsh : s ≤ s^h := Nat.le_self_pow (by omega) s
  set M' := 5^a'*37^b'*43^c'*p^d*q^e*t^f with hM'
  set M := M'*r^g with hM
  have en : n = 357975 * M * s^h := by simp only [n, hM, hM']; ring
  have ppos : 0 < p := P.pos
  have qpos : 0 < q := Q.pos
  have tpos : 0 < t := T.pos
  have rpos : 0 < r := Rp.pos
  have M'pos : 0 < M' := by simp only [hM']; positivity
  have Mpos : 0 < M := by simp only [hM]; positivity
  have defi : ∀ x ∈ n.properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x hx)
  have ⟨htMax, hrMax⟩ : t ≤ 7343 ∧ r ≤ 21051 := by
    set c0 := 9*5^(2+a')*37^(1+b')*43^(1+c') with hc0
    have hR4 : Rest 4 47 (p^d*q^e*t^f*r^g*s^h) := by
      have : p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) := by ring
      rw [this]
      exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp (by omega) hh))))
    have Rge : 47^(4+1) ≤ p^d*q^e*t^f*r^g*s^h := rest_ge 4 47 _ hR4
    have p37 : 37 ≤ 37^(1+b') := Nat.le_self_pow (by omega) 37
    have p43 : 43 ≤ 43^(1+c') := Nat.le_self_pow (by omega) 43
    have en0 : n = c0*(p^d*q^e*t^f*r^g*s^h) := by simp only [n, hc0]; ring
    have r0 := tupR_ok
    unfold tupR at r0
    have r1 := eLoop_sound (by norm_num) 40 2 r0 a' (by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')) p37) p43) Rge
      calc 9*37*43*47^5*5^(2+a') = 9*5^(2+a')*37*43*47^(4+1) := by ring
        _ ≤ c0*(p^d*q^e*t^f*r^g*s^h) := by rw [hc0]; exact this
        _ < 10^21 := en0 ▸ top)
    have r2 := eLoop_sound (by norm_num) 40 1 r1 b' (by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')*37^(1+b')) p43) Rge
      calc 9*5^(2+a')*43*47^5*37^(1+b') = 9*5^(2+a')*37^(1+b')*43*47^(4+1) := by ring
        _ ≤ c0*(p^d*q^e*t^f*r^g*s^h) := by rw [hc0]; exact this
        _ < 10^21 := en0 ▸ top)
    have r3 := eLoop_sound (by norm_num) 40 1 r2 c' (by
      have := Nat.mul_le_mul_left c0 Rge
      calc 9*5^(2+a')*37^(1+b')*47^5*43^(1+c') = c0*47^(4+1) := by rw [hc0]; ring
        _ ≤ c0*(p^d*q^e*t^f*r^g*s^h) := this
        _ < 10^21 := en0 ▸ top)
    have cpR : ∀ u, u.Prime → u < 47 → Nat.Coprime u (p^d*q^e*t^f*r^g*s^h) := fun u hu hlt =>
      (Nat.Prime.coprime_iff_not_dvd hu).mpr (rest_ndvd 4 47 _ hR4 u hu hlt)
    have cop0 : Nat.Coprime c0 (p^d*q^e*t^f*r^g*s^h) := by
      rw [hc0]
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
        (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
        (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
    have hsig0 : sig c0 = 13*geo 5 (2+a')*geo 37 (1+b')*geo 43 (1+c') := by
      have c5 : Nat.Coprime 9 (5^(2+a')) := Nat.Coprime.pow_right _ (by norm_num)
      have c37 : Nat.Coprime (9*5^(2+a')) (37^(1+b')) := Nat.Coprime.pow_right _
        (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      have c43 : Nat.Coprime (9*5^(2+a')*37^(1+b')) (43^(1+c')) := Nat.Coprime.pow_right _
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
          (Nat.Coprime.pow_left _ (by norm_num)))
      rw [hc0, sig_mul c43, sig_mul c37, sig_mul c5, sig9, sig_pow_geo (by norm_num),
        sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
    rw [← hsig0] at r3
    have ab0 : 2*(c0*(p^d*q^e*t^f*r^g*s^h)) < sig (c0*(p^d*q^e*t^f*r^g*s^h)) := by
      rw [← en0]; have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
    exact rStep_3_good c0 47 p q t r g s h d e f r3 (by norm_num) (by positivity)
      P Q T Rp Sp hp hq ht hr (by omega) hd he hf hg hh cop0 (en0 ▸ top) ab0 (en0 ▸ defi)
  have mx' : bounded 7343 M' := by
    have hp' : p ≤ 7343 := by omega
    have hq' : q ≤ 7343 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c'))
      (bound_pwr P hp' d)) (bound_pwr Q hq' e)) (bound_pwr T htMax f)
  have M4 : 47*49*51*53 ≤ M := by
    have k1 : 47*49*51*53 ≤ p*q*t*r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    have k2 : p*q*t*r ≤ M := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h37) h43) hpd) hqe) htf) hrg
      simpa [hM, hM'] using this
    omega
  have top' : 357975 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hsh) (en ▸ top)
  have big : (s+2)*37 ≤ 315841*M := by
    by_contra hc
    push Not at hc
    have k1 : 315841*(47*49*51*53) ≤ 315841*M := Nat.mul_le_mul_left _ M4
    have k2 : 53129795434 ≤ s := by omega
    have k3 : 357975 * (47*49*51*53) * 53129795434 ≤ 357975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have getFull : ∀ z : Finset ℕ, 43+2*37 ≤ wt z →
      (∀ x, x ∣ 357975*M → x < 357975*M → x+2*37 ≤ wt z → x ∈ z) → 315841*M ≤ wt z := by
    intro z hinit hclosed
    by_cases hrW : r ≤ 7343
    · have mx : bounded 7343 M := by
        rw [hM]; exact bound_prod mx' (bound_pwr Rp hrW g)
      exact extendChain hclosed hinit (by norm_num) chainB certB mx Mpos
    · have hg1 : g = 1 := by
        by_contra hne
        have hg2 : 2 ≤ g := by omega
        have r2 : r*r ≤ r^g := by
          calc r*r = r^2 := by ring
            _ ≤ r^g := Nat.pow_le_pow_right (by omega) hg2
        have k1 : 47*49*51 ≤ p*q*t :=
          Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
        have k2 : 7344*7344*7346 ≤ r*r*s :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        have pqt : p*q*t ≤ M' := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h37) h43) hpd) hqe) htf
          simpa [hM'] using this
        have k3 : (p*q*t)*(r*r*s) ≤ M*s^h := by
          calc (p*q*t)*(r*r*s) = (p*q*t)*(r*r)*s := by ring
            _ ≤ M'*r^g*s^h := Nat.mul_le_mul (Nat.mul_le_mul pqt r2) hsh
            _ = M*s^h := by rw [hM]
        have k4 : 357975*((p*q*t)*(r*r*s)) ≤ 357975*M*s^h := by
          have := Nat.mul_le_mul_left 357975 k3; linarith
        have k5 : (47*49*51)*(7344*7344*7346) ≤ (p*q*t)*(r*r*s) := Nat.mul_le_mul k1 k2
        have := en ▸ top
        omega
      have hM_eq : M = M' * r := by rw [hM, hg1, pow_one]
      have closed' : ∀ x, x ∣ 357975*M' → x < 357975*M' → x+2*37 ≤ wt z → x ∈ z := by
        intro x hx hxl hb'
        refine hclosed x (dvd_trans hx (by rw [hM_eq]; exact mul_dvd_mul_left 357975 (dvd_mul_right M' r))) ?_ hb'
        rw [hM_eq]; exact lt_of_lt_of_le hxl (by
          have := Nat.mul_le_mul_left (357975*M') (show 1 ≤ r by omega)
          linarith)
      have sM' : 315841*M' ≤ wt z := extendChain closed' hinit (by norm_num) chainB certB mx' M'pos
      have oddM' : Odd (357975*M') := by
        have o5 : Odd (5^a') := Odd.pow (by decide)
        have o37 : Odd (37^b') := Odd.pow (by decide)
        have o43 : Odd (43^c') := Odd.pow (by decide)
        exact Odd.mul (by decide) (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul o5 o37) o43) (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT))
      have pd_sub : (357975*M').properDivisors ⊆ z := by
        intro x hx
        obtain ⟨xd, xl⟩ := Nat.mem_properDivisors.mp hx
        obtain ⟨k, hk⟩ := xd
        have k3 : 3 ≤ k := by
          have kpos : 0 < k := by rcases Nat.eq_zero_or_pos k with h0|h0 <;> [rw [h0] at hk; exact h0]; simp at hk; omega
          have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
          have kodd : Odd k := (Nat.odd_mul.mp (hk ▸ oddM')).2
          rcases kodd with ⟨j, rfl⟩; omega
        have x3 : 3*x ≤ 357975*M' := by
          calc 3*x ≤ k*x := Nat.mul_le_mul_right x k3
            _ = 357975*M' := by rw [mul_comm]; exact hk.symm
        have c1 := Nat.mul_le_mul_right M' (show 357975 + 6*37 ≤ 3*315841 by norm_num)
        have c2 := Nat.mul_le_mul_left (6*37) (show 1 ≤ M' from M'pos)
        rw [mul_one] at c2
        apply closed' x ⟨k, hk⟩ xl
        have : (357975 + 6*37)*M' = 357975*M' + 6*37*M' := by ring
        have : 3*315841*M' = 3*(315841*M') := by ring
        omega
      have img_sub : smallU.image (· * M) ⊆ z := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        have hu_d : u ∣ 357975 := (by decide : ∀ v ∈ smallU, v ∣ 357975) u hu
        have hu_le : u ≤ 15 := (by decide : ∀ v ∈ smallU, v ≤ 15) u hu
        refine hclosed (u * M) (mul_dvd_mul_right hu_d M) (Nat.mul_lt_mul_of_pos_right (by omega) Mpos) ?_
        have : u * M = (u * r) * M' := by rw [hM_eq]; ring
        rw [this]
        have k1 : u * r ≤ 15 * 21051 := Nat.mul_le_mul hu_le hrMax
        have k2 : (u * r) * M' ≤ (15 * 21051) * M' := Nat.mul_le_mul_right M' k1
        have k3 : 15 * 21051 + 2*37 ≤ 315841 := by norm_num
        have k4 := Nat.mul_le_mul_right M' k3
        have k5 := Nat.mul_le_mul_left (2*37) (show 1 ≤ M' from M'pos)
        rw [add_mul] at k4; rw [mul_one] at k5
        omega
      have disj : Disjoint (357975*M').properDivisors (smallU.image (· * M)) := by
        rw [Finset.disjoint_left]
        intro a ha hb'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb'
        obtain ⟨ad, _⟩ := Nat.mem_properDivisors.mp ha
        have hr_dvd : r ∣ 357975*M' := dvd_trans (by rw [hM_eq]; exact ⟨u*M', by ring⟩) ad
        have cop_r : Nat.Coprime r (357975*M') := by
          have : ∀ x : ℕ, 0 < x → x ≤ 7343 → x.Coprime r := fun x h1 h2 => cop_small Rp h1 (by omega)
          rw [show 357975*M' = (9*5^2*37*43)*M' by norm_num]
          exact Nat.Coprime.symm (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
              (this 9 (by norm_num) (by norm_num))
              (Nat.Coprime.pow_left 2 (this 5 (by norm_num) (by norm_num))))
              (this 37 (by norm_num) (by norm_num)))
              (this 43 (by norm_num) (by norm_num)))
            (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
              (Nat.Coprime.pow_left _ (this 5 (by norm_num) (by norm_num)))
              (Nat.Coprime.pow_left _ (this 37 (by norm_num) (by norm_num))))
              (Nat.Coprime.pow_left _ (this 43 (by norm_num) (by norm_num))))
              (Nat.Coprime.pow_left _ (cop_small Rp P.pos (by omega))))
              (Nat.Coprime.pow_left _ (cop_small Rp Q.pos (by omega))))
              (Nat.Coprime.pow_left _ (cop_small Rp T.pos (by omega)))))
        exact Rp.one_lt.ne' (cop_r.eq_one_of_dvd hr_dvd)
      have wt_img : wt (smallU.image (· * M)) = 33 * M := by
        unfold wt
        rw [Finset.sum_image (by intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_right Mpos hab), ← Finset.sum_mul]
        rw [show ∑ x ∈ smallU, x = 33 by decide]
      have w_pd : 315841*M' ≤ wt (357975*M').properDivisors := by
        have h1 := sig_ge 357975 M' M'pos (by norm_num)
        have h2 := Nat.mul_le_mul_right M' (show 315841 + 357975 ≤ sig 357975 by rw [sigB])
        rw [add_mul] at h2
        have h3 : sig (357975*M') = wt (357975*M').properDivisors + 357975*M' := sig_eq _
        omega
      have initM : 43 * M + 2 * 37 ≤ wt z := by
        have hunion : (357975*M').properDivisors ∪ smallU.image (· * M) ⊆ z := Finset.union_subset pd_sub img_sub
        have wle : wt ((357975*M').properDivisors ∪ smallU.image (· * M)) ≤ wt z := sum_le_sum_of_subset hunion
        rw [show wt ((357975*M').properDivisors ∪ smallU.image (· * M)) = wt (357975*M').properDivisors + wt (smallU.image (· * M)) from Finset.sum_union disj, wt_img] at wle
        have h1 := Nat.mul_le_mul_right M' (show 10 * 21051 + 2*37 ≤ 315841 by norm_num)
        have h2 := Nat.mul_le_mul_left (2*37) (show 1 ≤ M' from M'pos)
        rw [add_mul] at h1; rw [mul_one] at h2
        have h3 : 10 * r ≤ 10 * 21051 := Nat.mul_le_mul_left 10 hrMax
        have h4 := Nat.mul_le_mul_right M' h3
        have h5 : 43 * M = 43 * (r * M') := by rw [hM_eq]; ring
        have h6 : 33 * M = 33 * (r * M') := by rw [hM_eq]; ring
        have h7 : 10 * r * M' = 10 * (r * M') := by ring
        omega
      exact chain hclosed (dvd_refl M) Mpos Mpos initM chainB certB
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 55) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (357975 * M) s := by
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes Rp Sp).mpr (by omega)
    rw [show 357975*M = 9*25*37*43 * (5^a'*37^b'*43^c'*p^d*q^e*t^f*r^g) by simp only [hM, hM']]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (cps (by norm_num) (by norm_num)) (cps (by norm_num) (by norm_num)))
        (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
        (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ ctS))
        (Nat.Coprime.pow_left _ crS))
  have oddm : Odd (357975 * M) := by
    have o5 : Odd (5^a') := Odd.pow (by decide)
    have o37 : Odd (37^b') := Odd.pow (by decide)
    have o43 : Odd (43^c') := Odd.pow (by decide)
    exact Odd.mul (by decide) (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul o5 o37) o43) (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT)) (Odd.pow oR))
  have oddN : Odd (357975 * M * s^h) := Odd.mul oddm (Odd.pow oS)
  have sb : ∀ x ∈ start, x ∣ 357975 ∧ x < 357975 := by decide
  have wi : 43 + 2*37 ≤ wt start := by decide
  have small : ∀ E : ℕ, 0 < E → E < 37 → 2*(357975*M*s^h)+E = sig (357975*M*s^h) → hits start E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36
    · exfalso
      have hR4 : Rest 4 47 (p^d*q^e*t^f*r^g*s^h) := by
        have : p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) := by ring
        rw [this]
        exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp (by omega) hh))))
      have en' : 9*5^(2+a')*37^(1+b')*43^(1+c') * (p^d*q^e*t^f*r^g*s^h) = 357975*M*s^h := by
        simp only [hM, hM']; ring
      exact excl hE (en' ▸ oddN) hR4 (en' ▸ en ▸ top) (en' ▸ heq.symm) (en' ▸ en ▸ defi)
    · exact small_hits E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := 357975) (K := 43) (L := 37) (S := 315841)
    Sp cop hh (by omega) Mpos oddm (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big getFull start sb initial wi small hw hdef

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, he3, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p5, e5⟩, _, ⟨_, rfl, he5, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p37, e37⟩, _, ⟨_, rfl, he37, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p43, e43⟩, _, ⟨_, rfl, he43, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p, d⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q, e⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨t, f⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨r, g⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s, h⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, P, oP, hd, hq, _, Q, oQ, he, ht', _, T, oT, hf, hr, _, Rp, oR, hg, hs, _, Sp, oS, hh, _⟩
  have eq0 : 2 = e3 := g0 rfl
  subst e3
  have hp47 : 47 ≤ p := by
    by_contra hlt
    have : p = 45 := by rcases oP with ⟨k, rfl⟩; omega
    subst this
    exact (by decide : ¬ Nat.Prime 45) P
  intro n top hw hdef
  have en : n = 9*5^e5*37^e37*43^e43*p^d*q^e*t^f*r^g*s^h := by
    simp [n]; ring
  rw [en] at top hw hdef
  exact boxH2 e5 e37 e43 d e f g h p q t r s P Q T Rp Sp oP oQ oT oR oS
    hp47 hq ht' hr hs he5 he37 he43 hd he hf hg hh top hw hdef
