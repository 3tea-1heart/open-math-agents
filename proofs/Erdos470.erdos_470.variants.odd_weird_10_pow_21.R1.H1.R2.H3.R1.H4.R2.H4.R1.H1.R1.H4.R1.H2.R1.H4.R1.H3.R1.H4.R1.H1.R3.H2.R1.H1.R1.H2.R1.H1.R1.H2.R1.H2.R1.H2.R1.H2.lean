import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTop/srch/excl framework for depth-19 Erdos470 leaf H2.H2.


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

private def start41 : Finset ℕ := {45,41,25,15,9,5,3,1}
private lemma init41 : band start41 37 := by
  intro i lo hi
  change i+37 ≤ 144 at hi
  have u : i ≤ 107 := by omega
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
  · exact ⟨{1,5,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,9,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,41},by decide,by decide⟩
  · exact ⟨{1,3,15,41},by decide,by decide⟩
  · exact ⟨{5,15,41},by decide,by decide⟩
  · exact ⟨{1,5,15,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,5,15,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,41},by decide,by decide⟩
  · exact ⟨{1,9,15,41},by decide,by decide⟩
  · exact ⟨{1,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,41},by decide,by decide⟩
  · exact ⟨{5,9,15,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,41},by decide,by decide⟩
  · exact ⟨{1,5,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,41},by decide,by decide⟩
  · exact ⟨{1,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,45},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,41},by decide,by decide⟩
  · exact ⟨{5,9,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,41},by decide,by decide⟩
  · exact ⟨{1,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,41,45},by decide,by decide⟩
  · exact ⟨{1,3,15,41,45},by decide,by decide⟩
  · exact ⟨{5,15,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,41,45},by decide,by decide⟩

private lemma small_hits41 (E : ℕ) (h0 : 0 < E) (h1 : E < 37)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)) : hits start41 E := by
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

private def start43 : Finset ℕ := {45,43,25,15,9,5,3,1}
private lemma init43 : band start43 37 := by
  intro i lo hi
  change i+37 ≤ 146 at hi
  have u : i ≤ 109 := by omega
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
  · exact ⟨{1,3,43},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,43},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,43},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{3,5,9,43},by decide,by decide⟩
  · exact ⟨{1,3,5,9,43},by decide,by decide⟩
  · exact ⟨{1,3,15,43},by decide,by decide⟩
  · exact ⟨{5,15,43},by decide,by decide⟩
  · exact ⟨{1,5,15,43},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{3,5,15,43},by decide,by decide⟩
  · exact ⟨{1,3,5,15,43},by decide,by decide⟩
  · exact ⟨{1,9,15,43},by decide,by decide⟩
  · exact ⟨{1,25,43},by decide,by decide⟩
  · exact ⟨{3,9,15,43},by decide,by decide⟩
  · exact ⟨{1,3,9,15,43},by decide,by decide⟩
  · exact ⟨{5,9,15,43},by decide,by decide⟩
  · exact ⟨{1,5,9,15,43},by decide,by decide⟩
  · exact ⟨{1,5,25,43},by decide,by decide⟩
  · exact ⟨{3,5,9,15,43},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,43},by decide,by decide⟩
  · exact ⟨{1,3,5,25,43},by decide,by decide⟩
  · exact ⟨{1,9,25,43},by decide,by decide⟩
  · exact ⟨{1,3,5,25,45},by decide,by decide⟩
  · exact ⟨{3,9,25,43},by decide,by decide⟩
  · exact ⟨{1,3,9,25,43},by decide,by decide⟩
  · exact ⟨{5,9,25,43},by decide,by decide⟩
  · exact ⟨{1,5,9,25,43},by decide,by decide⟩
  · exact ⟨{1,15,25,43},by decide,by decide⟩
  · exact ⟨{3,5,9,25,43},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,43},by decide,by decide⟩
  · exact ⟨{1,3,15,25,43},by decide,by decide⟩
  · exact ⟨{5,15,25,43},by decide,by decide⟩
  · exact ⟨{1,5,15,25,43},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,43},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,43},by decide,by decide⟩
  · exact ⟨{1,9,15,25,43},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,43},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,43},by decide,by decide⟩
  · exact ⟨{5,9,15,25,43},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,43},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,43},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,43},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,15,43,45},by decide,by decide⟩
  · exact ⟨{3,5,9,43,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,43,45},by decide,by decide⟩
  · exact ⟨{1,3,15,43,45},by decide,by decide⟩
  · exact ⟨{5,15,43,45},by decide,by decide⟩
  · exact ⟨{1,5,15,43,45},by decide,by decide⟩

private lemma small_hits43 (E : ℕ) (h0 : 0 < E) (h1 : E < 37)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)) : hits start43 E := by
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

private def start47 : Finset ℕ := {47,45,25,15,9,5,3,1}
private lemma init47 : band start47 37 := by
  intro i lo hi
  change i+37 ≤ 150 at hi
  have u : i ≤ 113 := by omega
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
  · exact ⟨{47},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,47},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,45},by decide,by decide⟩
  · exact ⟨{1,5,9,45},by decide,by decide⟩
  · exact ⟨{1,15,45},by decide,by decide⟩
  · exact ⟨{3,5,9,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{1,3,15,45},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{1,5,15,45},by decide,by decide⟩
  · exact ⟨{5,15,47},by decide,by decide⟩
  · exact ⟨{3,5,15,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,45},by decide,by decide⟩
  · exact ⟨{1,9,15,45},by decide,by decide⟩
  · exact ⟨{1,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,45},by decide,by decide⟩
  · exact ⟨{5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,5,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,45},by decide,by decide⟩
  · exact ⟨{1,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,47},by decide,by decide⟩
  · exact ⟨{3,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45},by decide,by decide⟩
  · exact ⟨{5,15,25,47},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,47},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,47},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,47},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,47},by decide,by decide⟩
  · exact ⟨{5,9,45,47},by decide,by decide⟩
  · exact ⟨{1,5,9,45,47},by decide,by decide⟩
  · exact ⟨{1,15,45,47},by decide,by decide⟩
  · exact ⟨{3,5,9,45,47},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45,47},by decide,by decide⟩
  · exact ⟨{1,3,15,45,47},by decide,by decide⟩
  · exact ⟨{5,15,45,47},by decide,by decide⟩
  · exact ⟨{1,5,15,45,47},by decide,by decide⟩

private lemma small_hits47 (E : ℕ) (h0 : 0 < E) (h1 : E < 37)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)) : hits start47 E := by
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

private def start53 : Finset ℕ := {75,53,45,25,15,9,5,3,1}
private lemma init53 : band start53 48 := by
  intro i lo hi
  change i+48 ≤ 231 at hi
  have u : i ≤ 183 := by omega
  interval_cases i
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,53},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,45},by decide,by decide⟩
  · exact ⟨{1,5,9,45},by decide,by decide⟩
  · exact ⟨{1,15,45},by decide,by decide⟩
  · exact ⟨{3,5,9,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{1,3,15,45},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{1,5,15,45},by decide,by decide⟩
  · exact ⟨{5,9,53},by decide,by decide⟩
  · exact ⟨{3,5,15,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,45},by decide,by decide⟩
  · exact ⟨{1,9,15,45},by decide,by decide⟩
  · exact ⟨{1,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,45},by decide,by decide⟩
  · exact ⟨{5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,5,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,45},by decide,by decide⟩
  · exact ⟨{1,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,53},by decide,by decide⟩
  · exact ⟨{3,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,53},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,53},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,53},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,45,53},by decide,by decide⟩
  · exact ⟨{3,9,15,25,53},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,53},by decide,by decide⟩
  · exact ⟨{5,9,15,25,53},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,53},by decide,by decide⟩
  · exact ⟨{1,3,5,25,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,53},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,53},by decide,by decide⟩
  · exact ⟨{5,9,45,53},by decide,by decide⟩
  · exact ⟨{1,5,9,45,53},by decide,by decide⟩
  · exact ⟨{1,15,45,53},by decide,by decide⟩
  · exact ⟨{3,5,9,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45,53},by decide,by decide⟩
  · exact ⟨{1,3,15,45,53},by decide,by decide⟩
  · exact ⟨{5,15,45,53},by decide,by decide⟩
  · exact ⟨{1,5,15,45,53},by decide,by decide⟩
  · exact ⟨{5,15,25,75},by decide,by decide⟩
  · exact ⟨{3,5,15,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,15,45,53},by decide,by decide⟩
  · exact ⟨{1,9,15,45,53},by decide,by decide⟩
  · exact ⟨{1,25,45,53},by decide,by decide⟩
  · exact ⟨{3,9,15,45,53},by decide,by decide⟩
  · exact ⟨{1,3,9,15,45,53},by decide,by decide⟩
  · exact ⟨{5,9,15,45,53},by decide,by decide⟩
  · exact ⟨{1,5,9,15,45,53},by decide,by decide⟩
  · exact ⟨{1,5,25,45,53},by decide,by decide⟩
  · exact ⟨{3,5,9,15,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,25,45,53},by decide,by decide⟩
  · exact ⟨{1,9,25,45,53},by decide,by decide⟩
  · exact ⟨{5,9,45,75},by decide,by decide⟩
  · exact ⟨{3,9,25,45,53},by decide,by decide⟩
  · exact ⟨{1,3,9,25,45,53},by decide,by decide⟩
  · exact ⟨{5,9,25,45,53},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45,53},by decide,by decide⟩
  · exact ⟨{1,15,25,45,53},by decide,by decide⟩
  · exact ⟨{3,5,9,25,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45,53},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45,53},by decide,by decide⟩
  · exact ⟨{5,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,9,15,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45,53},by decide,by decide⟩
  · exact ⟨{5,9,15,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,53},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,53},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45,53},by decide,by decide⟩
  · exact ⟨{3,9,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,25,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45,75},by decide,by decide⟩
  · exact ⟨{1,15,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45,75},by decide,by decide⟩
  · exact ⟨{5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,53,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,53,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,53,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,45,53,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,53,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,53,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,53,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,53,75},by decide,by decide⟩

private lemma small_hits53 (E : ℕ) (h0 : 0 < E) (h1 : E < 48)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36 ∨ E = 47)) : hits start53 E := by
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


/-! ## Generic congruence filters and prime coprimality -/

private def okm1_2 (p1 p2 x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % p1 != 0 && x % p2 != 0
private def okm36_2 (p1 p2 x : ℕ) : Bool := x % 4 != 0 && x % 5 != 0 && x % p1 != 0 && x % p2 != 0
private def okmNone (_ : ℕ) : Bool := true

private lemma ndvd_of_eq {q x N E sR : ℕ} (hq : q ∣ N) (eq : x * sR = 2*N + E)
    (hE : ¬ q ∣ E) : x % q ≠ 0 := by
  intro hx
  have hx' : q ∣ x := Nat.dvd_of_mod_eq_zero hx
  have h1 : q ∣ 2*N + E := eq ▸ dvd_mul_of_dvd_left hx' sR
  have h2 : q ∣ 2*N := dvd_mul_of_dvd_right hq 2
  exact hE ((Nat.dvd_add_right h2).mp h1)

private lemma ndvd4_of_eq {x N sR : ℕ} (oddN : Odd N) (eq : x * sR = 2*N + 36) : x % 4 ≠ 0 := by
  intro hx
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
  rcases oddN with ⟨j, hj⟩
  rw [mul_assoc] at eq
  omega

private lemma okm1_2_true {p1 p2 x N E sR : ℕ} (d3 : 3 ∣ N) (d5 : 5 ∣ N) (dp1 : p1 ∣ N) (dp2 : p2 ∣ N)
    (eq : x * sR = 2*N + E) (h3 : ¬ 3 ∣ E) (h5 : ¬ 5 ∣ E) (hp1 : ¬ p1 ∣ E) (hp2 : ¬ p2 ∣ E) :
    okm1_2 p1 p2 x = true := by
  simp only [okm1_2, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨ndvd_of_eq d3 eq h3, ndvd_of_eq d5 eq h5⟩, ndvd_of_eq dp1 eq hp1⟩, ndvd_of_eq dp2 eq hp2⟩

private lemma okm36_2_true {p1 p2 x N sR : ℕ} (oddN : Odd N) (d5 : 5 ∣ N) (dp1 : p1 ∣ N) (dp2 : p2 ∣ N)
    (eq : x * sR = 2*N + 36) (hp1 : ¬ p1 ∣ 36) (hp2 : ¬ p2 ∣ 36) : okm36_2 p1 p2 x = true := by
  simp only [okm36_2, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨ndvd4_of_eq oddN eq, ndvd_of_eq d5 eq (by norm_num)⟩, ndvd_of_eq dp1 eq hp1⟩, ndvd_of_eq dp2 eq hp2⟩

private lemma cop_PL {pMin prm p : ℕ} (PL : List ℕ) (hprod : PL.prod = prm)
    (hb : ∀ n ∈ PL, 0 < n ∧ n < pMin) (hp : p.Prime) (h : pMin ≤ p) :
    Nat.gcd p prm = 1 := by
  rw [← hprod]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  obtain ⟨h1, h2⟩ := hb n hn
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by have := Nat.le_of_dvd h1 hd; omega)

private def PL47 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
private lemma cop_PRM47 (p : ℕ) (hp : p.Prime) (h : 47 ≤ p) : Nat.gcd p 2180460221945005 = 1 := cop_PL PL47 (by decide) (by decide) hp h
private def PL53 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]
private lemma cop_PRM53 (p : ℕ) (hp : p.Prime) (h : 53 ≤ p) : Nat.gcd p 102481630431415235 = 1 := cop_PL PL53 (by decide) (by decide) hp h
private def PL59 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53]
private lemma cop_PRM59 (p : ℕ) (hp : p.Prime) (h : 59 ≤ p) : Nat.gcd p 5431526412865007455 = 1 := cop_PL PL59 (by decide) (by decide) hp h
private def PL61 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
private lemma cop_PRM61 (p : ℕ) (hp : p.Prime) (h : 61 ≤ p) : Nat.gcd p 320460058359035439845 = 1 := cop_PL PL61 (by decide) (by decide) hp h
private def PL67 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
private lemma cop_PRM67 (p : ℕ) (hp : p.Prime) (h : 67 ≤ p) : Nat.gcd p 19548063559901161830545 = 1 := cop_PL PL67 (by decide) (by decide) hp h
private def PL71 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
private lemma cop_PRM71 (p : ℕ) (hp : p.Prime) (h : 71 ≤ p) : Nat.gcd p 1309720258513377842646515 = 1 := cop_PL PL71 (by decide) (by decide) hp h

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


/-! ## Generic prime loop parameterized by (pMin, prm, flt) -/

private def pL (pMin prm : ℕ) (flt : ℕ → Bool) (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p prm != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !flt sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL pMin prm flt Bd c sc j k cap f (p+6)

private def Concl (pMin prm : ℕ) (flt : ℕ → Bool) (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, pMin ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p prm ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!flt (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (pMin prm : ℕ) (flt : ℕ → Bool) (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl pMin prm flt Bd c sc j k p

private lemma pL_sound {pMin prm : ℕ} {flt : ℕ → Bool} {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (hpM : 47 ≤ pMin) :
    ∀ f y, pL pMin prm flt Bd c sc j k cap f y = true → pMin ≤ y → Cover pMin prm flt Bd c sc j k cap y := by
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

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private lemma step_core_gen {pMin prm : ℕ} {flt : ℕ → Bool} {Bd j : ℕ} {g : ℕ → ℕ → ℕ → Bool}
    {c p0 R : ℕ}
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (cov1 : Cover pMin prm flt Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover pMin prm flt Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : pMin ≤ p0) (hpM : 47 ≤ pMin) (cpos : 0 < c) (cop : Nat.Coprime c R)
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
  have conc : Concl pMin prm flt Bd c sc j g p := by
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
  · exact hg' (hcopPrm p pP (by omega))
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

private def stepG (pMin prm : ℕ) (flt : ℕ → Bool) (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL pMin prm flt Bd c sc j g Bd 4000 (st 1 p0 c sc) &&
     pL pMin prm flt Bd c sc j g Bd 4000 (st 5 p0 c sc))

private def srchG (pMin prm : ℕ) (flt : ℕ → Bool) (leaf : ℕ → ℕ → ℕ → Bool) (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leaf
  | j+1 => stepG pMin prm flt Bd (srchG pMin prm flt leaf Bd j) j

private def GoodG (pMin : ℕ) (dK E Bd j : ℕ) (oddReq : Bool) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → pMin ≤ p0 → 0 < c → dK ∣ c →
    (oddReq = true → Odd (c*R)) → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma stepG_good {pMin prm dK E Bd j : ℕ} {flt : ℕ → Bool} {oddReq : Bool}
    {g : ℕ → ℕ → ℕ → Bool}
    (hpM : 47 ≤ pMin) (hEpos : 0 < E)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (hok : ∀ c R, dK ∣ c → (oddReq = true → Odd (c*R)) → sig (c*R) = 2*(c*R) + E →
      Nat.Coprime c R → flt (sig c) = true)
    (hg : GoodG pMin dK E Bd j oddReq g) :
    GoodG pMin dK E Bd (j+1) oddReq (stepG pMin prm flt Bd g j) := by
  intro c p0 R hs hp0 cpos dc oddN cop hR top eqn defi
  simp only [stepG, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith)); omega
  · have st1 : pMin ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : pMin ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have ab : 2*(c*R) < sig (c*R) := by omega
    exact step_core_gen hcopPrm (pL_sound hpM 4000 _ h1 st1) (pL_sound hpM 4000 _ h5 st5)
      hp0 hpM cpos cop hR top defi ab (fun p e R' pP hp he hR' heqR hl => by
        rw [heqR] at oddN cop top eqn defi
        have copR' : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
          ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
        have cop2 : Nat.Coprime (c*p^e) R' :=
          Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
        have hN : c*(p^e*R') = c*p^e*R' := by ring
        rw [hN] at oddN top eqn defi
        have dc2 : dK ∣ c*p^e := dvd_mul_of_dvd_left dc _
        have hok' : flt (sig (c*p^e)) = true := hok (c*p^e) R' dc2 oddN eqn cop2
        rw [hok'] at hl
        simp only [Bool.not_true, Bool.false_or] at hl
        exact hg (c*p^e) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
          dc2 oddN cop2 hR' top eqn defi)

private lemma srchG_good {pMin prm dK E Bd : ℕ} {flt : ℕ → Bool} {oddReq : Bool}
    {leaf : ℕ → ℕ → ℕ → Bool}
    (hpM : 47 ≤ pMin) (hEpos : 0 < E)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (hok : ∀ c R, dK ∣ c → (oddReq = true → Odd (c*R)) → sig (c*R) = 2*(c*R) + E →
      Nat.Coprime c R → flt (sig c) = true)
    (hleaf : GoodG pMin dK E Bd 0 oddReq leaf) :
    ∀ j, GoodG pMin dK E Bd j oddReq (srchG pMin prm flt leaf Bd j)
  | 0 => hleaf
  | j+1 => stepG_good hpM hEpos hcopPrm hok (srchG_good hpM hEpos hcopPrm hok hleaf j)

private def leaf4 (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 7 && chkE Bd c sc p0 11 && chkE Bd c sc p0 22)

private def leaf5 (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 7 && chkE Bd c sc p0 11 && chkE Bd c sc p0 22 && chkE Bd c sc p0 47)

private def leaf36 (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || chkE Bd c sc p0 36

private lemma leaf_chk_aux {Bd c p0 R E : ℕ} (hp0 : 47 ≤ p0) (cpos : 0 < c)
    (cop : Nat.Coprime c R) (hR : Rest 0 p0 R) (top : c*R < Bd)
    (eqn : sig (c*R) = 2*(c*R) + E) (hEpos : 0 < E)
    (defi : ∀ d ∈ (c*R).properDivisors, sig d < 2*d)
    (hchk : chkE Bd c (sig c) p0 E = true) : False := by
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
    apply mem_pd (mul_dvd_mul_left c (pow_dvd_pow s (by omega)))
    have : c*s^h' * 1 < c*s^h' * s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [pow_succ, ← mul_assoc]; simpa using this
  exact chkE_sound sP cs (by omega) hps top eqn hEpos defm defn hchk

private lemma leaf4_good {pMin dK E Bd : ℕ} (hpM : 47 ≤ pMin) (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) :
    GoodG pMin dK E Bd 0 false (leaf4 Bd) := by
  intro c p0 R hs hp0 cpos _ _ cop hR top eqn defi
  simp only [leaf4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | ⟨⟨⟨h2, h7⟩, h11⟩, h22⟩
  · have hRge := rest_ge 0 p0 R hR
    have hR2 : 2 ≤ R := le_trans (by omega : 2 ≤ p0) (by simpa using hRge)
    have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith)); omega
  · rcases hE with rfl | rfl | rfl | rfl
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h2
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h7
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h11
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h22

private lemma leaf5_good {pMin dK E Bd : ℕ} (hpM : 47 ≤ pMin) (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 47) :
    GoodG pMin dK E Bd 0 false (leaf5 Bd) := by
  intro c p0 R hs hp0 cpos _ _ cop hR top eqn defi
  simp only [leaf5, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | ⟨⟨⟨⟨h2, h7⟩, h11⟩, h22⟩, h47⟩
  · have hRge := rest_ge 0 p0 R hR
    have hR2 : 2 ≤ R := le_trans (by omega : 2 ≤ p0) (by simpa using hRge)
    have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith)); omega
  · rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h2
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h7
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h11
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h22
    · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h47

private lemma leaf36_good {pMin dK Bd : ℕ} (hpM : 47 ≤ pMin) :
    GoodG pMin dK 36 Bd 0 true (leaf36 Bd) := by
  intro c p0 R hs hp0 cpos _ _ cop hR top eqn defi
  simp only [leaf36, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | h36
  · have hRge := rest_ge 0 p0 R hR
    have hR2 : 2 ≤ R := le_trans (by omega : 2 ≤ p0) (by simpa using hRge)
    have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith)); omega
  · exact leaf_chk_aux (by omega) cpos cop hR top eqn (by norm_num) defi h36

/-! ## Pure ratio helper for bounding primes without search -/

private lemma sig_pow_le {q e : ℕ} (hq : q.Prime) : sig (q^e) * (q - 1) ≤ q * q^e := by
  have q2 := hq.two_le
  rw [sig_pow_geo hq]
  have gm := geo_mul q (by omega) e
  rw [pow_succ] at gm
  have : (q - 1) * geo q e = geo q e * (q - 1) := mul_comm _ _
  have : q^e * q = q * q^e := mul_comm _ _
  omega

private lemma frac_mono {q0 q : ℕ} (h0 : 2 ≤ q0) (hle : q0 ≤ q) : q * (q0 - 1) ≤ q0 * (q - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = q0 + d := ⟨q - q0, by omega⟩
  have e1 : (q0 + d) * (q0 - 1) = q0 * (q0 - 1) + d * (q0 - 1) := by ring
  have e2 : q0 * (q0 + d - 1) = q0 * (q0 - 1) + q0 * d := by
    rw [show q0 + d - 1 = (q0 - 1) + d by omega]; ring
  rw [e1, e2]
  have : d * (q0 - 1) ≤ q0 * d := by rw [mul_comm q0 d]; exact Nat.mul_le_mul_left d (by omega)
  omega

private lemma sig_pow_ratio_le {q q0 e : ℕ} (hq : q.Prime) (h0 : 2 ≤ q0) (hle : q0 ≤ q) :
    sig (q^e) * (q0 - 1) ≤ q0 * q^e := by
  have h1 := sig_pow_le hq (e := e)
  have h2 := frac_mono h0 hle
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have k1 : (sig (q^e) * (q0 - 1)) * (q - 1) ≤ (q0 * q^e) * (q - 1) := by
    calc (sig (q^e) * (q0 - 1)) * (q - 1) = (sig (q^e) * (q - 1)) * (q0 - 1) := by ring
      _ ≤ (q * q^e) * (q0 - 1) := Nat.mul_le_mul_right _ h1
      _ = (q * (q0 - 1)) * q^e := by ring
      _ ≤ (q0 * (q - 1)) * q^e := Nat.mul_le_mul_right _ h2
      _ = (q0 * q^e) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right k1 hq1

private lemma sig_ratio_7 {a1 a2 a3 a4 a5 a6 a7 e1 e2 e3 e4 e5 e6 e7 p1 p2 p3 p4 p5 p6 p7 b5 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime) (P6 : p6.Prime) (P7 : p7.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (ha1 : 2 ≤ a1) (ha2 : 2 ≤ a2) (ha3 : 2 ≤ a3) (ha4 : 2 ≤ a4) (ha5 : 2 ≤ a5) (ha6 : 2 ≤ a6) (ha7 : 2 ≤ a7)
    (hle1 : a1 ≤ p1) (hle2 : a2 ≤ p2) (hle3 : a3 ≤ p3) (hle4 : a4 ≤ p4) (hle5 : a5 ≤ p5) (hle6 : a6 ≤ p6) (hle7 : a7 ≤ p7)
    (hp1 : 7 ≤ p1)
    (hbound : 13 * 5 * a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤
      2 * 9 * 4 * (a1-1) * (a2-1) * (a3-1) * (a4-1) * (a5-1) * (a6-1) * (a7-1)) :
    let n := 9 * 5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6 * p7^e7
    sig n ≤ 2 * n := by
  intro n
  have cop_p : ∀ {x y : ℕ}, x.Prime → y.Prime → x < y → Nat.Coprime x y := fun hx hy hxy =>
    (Nat.coprime_primes hx hy).mpr (by omega)
  have c5 : Nat.Coprime 9 (5^b5) := Nat.Coprime.pow_right _ (by norm_num)
  have c1 : Nat.Coprime (9 * 5^b5) (p1^e1) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) P1 (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) P1 (by omega))))
  have c2 : Nat.Coprime (9 * 5^b5 * p1^e1) (p2^e2) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) P2 (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) P2 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P1 P2 h12)))
  have c3 : Nat.Coprime (9 * 5^b5 * p1^e1 * p2^e2) (p3^e3) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) P3 (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) P3 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P1 P3 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P2 P3 h23)))
  have c4 : Nat.Coprime (9 * 5^b5 * p1^e1 * p2^e2 * p3^e3) (p4^e4) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) P4 (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) P4 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P1 P4 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P2 P4 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P4 h34)))
  have c5' : Nat.Coprime (9 * 5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4) (p5^e5) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) P5 (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) P5 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P1 P5 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P2 P5 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P5 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P4 P5 h45)))
  have c6 : Nat.Coprime (9 * 5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5) (p6^e6) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) P6 (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P1 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P2 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P4 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P5 P6 h56)))
  have c7 : Nat.Coprime (9 * 5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) (p7^e7) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cop_p (by norm_num) P7 (by omega)))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) P7 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P1 P7 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P2 P7 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P7 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P4 P7 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P5 P7 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P6 P7 h67)))
  have hsig : sig n = sig 9 * sig (5^b5) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5) * sig (p6^e6) * sig (p7^e7) := by
    simp only [n]
    rw [sig_mul c7, sig_mul c6, sig_mul c5', sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1, sig_mul c5]
  have s9 : sig 9 = 13 := by decide
  have r0 := sig_pow_le (by norm_num : Nat.Prime 5) (e := b5)
  have r1 := sig_pow_ratio_le P1 ha1 hle1 (e := e1)
  have r2 := sig_pow_ratio_le P2 ha2 hle2 (e := e2)
  have r3 := sig_pow_ratio_le P3 ha3 hle3 (e := e3)
  have r4 := sig_pow_ratio_le P4 ha4 hle4 (e := e4)
  have r5 := sig_pow_ratio_le P5 ha5 hle5 (e := e5)
  have r6 := sig_pow_ratio_le P6 ha6 hle6 (e := e6)
  have r7 := sig_pow_ratio_le P7 ha7 hle7 (e := e7)
  set D := 9 * 4 * (a1-1) * (a2-1) * (a3-1) * (a4-1) * (a5-1) * (a6-1) * (a7-1)
  have Dpos : 0 < D := by
    dsimp [D]
    have : 0 < a1-1 := by omega
    have : 0 < a2-1 := by omega
    have : 0 < a3-1 := by omega
    have : 0 < a4-1 := by omega
    have : 0 < a5-1 := by omega
    have : 0 < a6-1 := by omega
    have : 0 < a7-1 := by omega
    positivity
  have hmul : sig n * D ≤ (2 * n) * D := by
    rw [hsig, s9]
    have m0 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r0 r1) r2) r3) r4) r5) r6) r7
    have m1 := Nat.mul_le_mul_left (13 * 9) m0
    have m2 := Nat.mul_le_mul_right (5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6 * p7^e7) hbound
    calc (13 * sig (5^b5) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5) * sig (p6^e6) * sig (p7^e7)) * D
        = 13 * 9 * (sig (5^b5) * (5 - 1) * (sig (p1^e1) * (a1 - 1)) * (sig (p2^e2) * (a2 - 1)) * (sig (p3^e3) * (a3 - 1)) *
            (sig (p4^e4) * (a4 - 1)) * (sig (p5^e5) * (a5 - 1)) * (sig (p6^e6) * (a6 - 1)) * (sig (p7^e7) * (a7 - 1))) := by dsimp [D]; ring
      _ ≤ 13 * 9 * (5 * 5^b5 * (a1 * p1^e1) * (a2 * p2^e2) * (a3 * p3^e3) * (a4 * p4^e4) * (a5 * p5^e5) * (a6 * p6^e6) * (a7 * p7^e7)) := m1
      _ = 9 * (13 * 5 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * (5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6 * p7^e7)) := by ring
      _ ≤ 9 * (2 * 9 * 4 * (a1-1) * (a2-1) * (a3-1) * (a4-1) * (a5-1) * (a6-1) * (a7-1) * (5^b5 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6 * p7^e7)) := Nat.mul_le_mul_left 9 m2
      _ = (2 * n) * D := by dsimp [n, D]; ring
  exact Nat.le_of_mul_le_mul_right hmul Dpos

/-! ## Shared helpers for all 16 pair boxes -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h; have := sig_eq d; omega

private lemma sig9 : sig 9 = 13 := by decide
private lemma sig25 : sig 25 = 31 := by decide
private def smallU : Finset ℕ := {1,3,5,9,15}

private lemma excl_2_gen {p1 p2 pMin prm E x y z R : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime)
    (hp1_37 : 37 ≤ p1) (hp2_lt : p1 < p2) (hp2_m : p2 < pMin) (hpM : 47 ≤ pMin)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (h1_ok : ∀ F1 S1 F2 S2 F3 S3, F1 = 9*5^(2+x) → S1 = 13*geo 5 (2+x) →
      F2 = F1*p1^(1+y) → S2 = S1*geo p1 (1+y) →
      F3 = F2*p2^(1+z) → S3 = S2*geo p2 (1+z) →
      (!okm1_2 p1 p2 S3 || srchG pMin prm (okm1_2 p1 p2) (leaf5 (10^21)) (10^21) 4 F3 S3 pMin) = true)
    (h36_ok : ∀ F1 S1 F2 S2 F3 S3, F1 = 9*5^(2+x) → S1 = 13*geo 5 (2+x) →
      F2 = F1*p1^(1+y) → S2 = S1*geo p1 (1+y) →
      F3 = F2*p2^(1+z) → S3 = S2*geo p2 (1+z) →
      (!okm36_2 p1 p2 S3 || srchG pMin prm (okm36_2 p1 p2) (leaf36 (10^21)) (10^21) 4 F3 S3 pMin) = true)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ (E = 47 ∧ 53 ≤ p1) ∨ E = 36)
    (oddN : Odd (9*5^(2+x)*p1^(1+y)*p2^(1+z) * R)) (hR : Rest 4 pMin R)
    (top : 9*5^(2+x)*p1^(1+y)*p2^(1+z) * R < 10^21)
    (eqn : sig (9*5^(2+x)*p1^(1+y)*p2^(1+z) * R) = 2*(9*5^(2+x)*p1^(1+y)*p2^(1+z) * R) + E)
    (defi : ∀ d ∈ (9*5^(2+x)*p1^(1+y)*p2^(1+z) * R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < pMin → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 pMin R hR q hq hlt)
  have c9 : Nat.Coprime 9 R := by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by omega))
  have c5 : Nat.Coprime 9 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c1 : Nat.Coprime (9*5^(2+x)) (p1^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) P1).mpr (by omega)))
      (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) P1).mpr (by omega))))
  have c2 : Nat.Coprime (9*5^(2+x)*p1^(1+y)) (p2^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) P2).mpr (by omega)))
      (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) P2).mpr (by omega))))
      (Nat.Coprime.pow_left _ ((Nat.coprime_primes P1 P2).mpr (by omega))))
  have hsig : sig (9*5^(2+x)*p1^(1+y)*p2^(1+z)) = 13*geo 5 (2+x)*geo p1 (1+y)*geo p2 (1+z) := by
    rw [sig_mul c2, sig_mul c1, sig_mul c5, sig9, sig_pow_geo (by norm_num), sig_pow_geo P1, sig_pow_geo P2]
  have cop : Nat.Coprime (9*5^(2+x)*p1^(1+y)*p2^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c9
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by omega))))
      (Nat.Coprime.pow_left _ (cpR p1 P1 (by omega))))
      (Nat.Coprime.pow_left _ (cpR p2 P2 hp2_m))
  have dK : 3*5*p1*p2 ∣ 9*5^(2+x)*p1^(1+y)*p2^(1+z) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by norm_num : (3:ℕ) ∣ 9) (dvd_pow_self 5 (by omega)))
      (dvd_pow_self p1 (by omega))) (dvd_pow_self p2 (by omega))
  have dK36 : 5*p1*p2 ∣ 9*5^(2+x)*p1^(1+y)*p2^(1+z) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 9)
      (dvd_pow_self p1 (by omega))) (dvd_pow_self p2 (by omega))
  have ndvd_gt : ∀ q E', 0 < E' → E' < q → ¬ q ∣ E' := fun q E' h0 h1 hd => by have := Nat.le_of_dvd h0 hd; omega
  have hp1pos : 0 < p1 := P1.pos
  have hp2pos : 0 < p2 := P2.pos
  rcases hE with rfl | rfl | rfl | rfl | ⟨rfl, hp1_53⟩ | rfl
  · have t3 := h1_ok _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    have hok : okm1_2 p1 p2 (13*geo 5 (2+x)*geo p1 (1+y)*geo p2 (1+z)) = true :=
      okm1_2_true (dvd_trans (by exact ⟨5*p1*p2, by ring⟩) (dvd_mul_of_dvd_left dK _))
        (dvd_trans (by exact ⟨3*p1*p2, by ring⟩) (dvd_mul_of_dvd_left dK _))
        (dvd_trans (by exact ⟨3*5*p2, by ring⟩) (dvd_mul_of_dvd_left dK _))
        (dvd_trans (by exact ⟨3*5*p1, by ring⟩) (dvd_mul_of_dvd_left dK _))
        (by rw [← hsig, ← sig_mul cop]; exact eqn) (by norm_num) (by norm_num)
        (ndvd_gt p1 2 (by norm_num) (by omega)) (ndvd_gt p2 2 (by norm_num) (by omega))
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srchG_good hpM (by norm_num) hcopPrm
      (fun c R dc _ heq cR => okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (by rw [← sig_mul cR]; exact heq) (by norm_num) (by norm_num)
        (ndvd_gt p1 2 (by norm_num) (by omega)) (ndvd_gt p2 2 (by norm_num) (by omega)))
      (leaf5_good hpM (Or.inl rfl)) 4 _ pMin R t3 le_rfl (by positivity) dK (by simp) cop hR top eqn defi
  · have t3 := h1_ok _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    have hok : okm1_2 p1 p2 (13*geo 5 (2+x)*geo p1 (1+y)*geo p2 (1+z)) = true :=
      okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (by rw [← hsig, ← sig_mul cop]; exact eqn) (by norm_num) (by norm_num)
        (ndvd_gt p1 7 (by norm_num) (by omega)) (ndvd_gt p2 7 (by norm_num) (by omega))
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srchG_good hpM (by norm_num) hcopPrm
      (fun c R dc _ heq cR => okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (by rw [← sig_mul cR]; exact heq) (by norm_num) (by norm_num)
        (ndvd_gt p1 7 (by norm_num) (by omega)) (ndvd_gt p2 7 (by norm_num) (by omega)))
      (leaf5_good hpM (Or.inr (Or.inl rfl))) 4 _ pMin R t3 le_rfl (by positivity) dK (by simp) cop hR top eqn defi
  · have t3 := h1_ok _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    have hok : okm1_2 p1 p2 (13*geo 5 (2+x)*geo p1 (1+y)*geo p2 (1+z)) = true :=
      okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (by rw [← hsig, ← sig_mul cop]; exact eqn) (by norm_num) (by norm_num)
        (ndvd_gt p1 11 (by norm_num) (by omega)) (ndvd_gt p2 11 (by norm_num) (by omega))
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srchG_good hpM (by norm_num) hcopPrm
      (fun c R dc _ heq cR => okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (by rw [← sig_mul cR]; exact heq) (by norm_num) (by norm_num)
        (ndvd_gt p1 11 (by norm_num) (by omega)) (ndvd_gt p2 11 (by norm_num) (by omega)))
      (leaf5_good hpM (Or.inr (Or.inr (Or.inl rfl)))) 4 _ pMin R t3 le_rfl (by positivity) dK (by simp) cop hR top eqn defi
  · have t3 := h1_ok _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    have hok : okm1_2 p1 p2 (13*geo 5 (2+x)*geo p1 (1+y)*geo p2 (1+z)) = true :=
      okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (by rw [← hsig, ← sig_mul cop]; exact eqn) (by norm_num) (by norm_num)
        (ndvd_gt p1 22 (by norm_num) (by omega)) (ndvd_gt p2 22 (by norm_num) (by omega))
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srchG_good hpM (by norm_num) hcopPrm
      (fun c R dc _ heq cR => okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (by rw [← sig_mul cR]; exact heq) (by norm_num) (by norm_num)
        (ndvd_gt p1 22 (by norm_num) (by omega)) (ndvd_gt p2 22 (by norm_num) (by omega)))
      (leaf5_good hpM (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) 4 _ pMin R t3 le_rfl (by positivity) dK (by simp) cop hR top eqn defi
  · have t3 := h1_ok _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    have hok : okm1_2 p1 p2 (13*geo 5 (2+x)*geo p1 (1+y)*geo p2 (1+z)) = true :=
      okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dK _))
        (by rw [← hsig, ← sig_mul cop]; exact eqn) (by norm_num) (by norm_num)
        (ndvd_gt p1 47 (by norm_num) (by omega)) (ndvd_gt p2 47 (by norm_num) (by omega))
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srchG_good hpM (by norm_num) hcopPrm
      (fun c R dc _ heq cR => okm1_2_true (dvd_trans ⟨5*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨3*5*p1, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (by rw [← sig_mul cR]; exact heq) (by norm_num) (by norm_num)
        (ndvd_gt p1 47 (by norm_num) (by omega)) (ndvd_gt p2 47 (by norm_num) (by omega)))
      (leaf5_good hpM (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) 4 _ pMin R t3 le_rfl (by positivity) dK (by simp) cop hR top eqn defi
  · have t3 := h36_ok _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    have hok : okm36_2 p1 p2 (13*geo 5 (2+x)*geo p1 (1+y)*geo p2 (1+z)) = true :=
      okm36_2_true oddN (dvd_trans ⟨p1*p2, by ring⟩ (dvd_mul_of_dvd_left dK36 _))
        (dvd_trans ⟨5*p2, by ring⟩ (dvd_mul_of_dvd_left dK36 _))
        (dvd_trans ⟨5*p1, by ring⟩ (dvd_mul_of_dvd_left dK36 _))
        (by rw [← hsig, ← sig_mul cop]; exact eqn)
        (ndvd_gt p1 36 (by norm_num) (by omega)) (ndvd_gt p2 36 (by norm_num) (by omega))
    rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
    exact srchG_good hpM (by norm_num) hcopPrm
      (fun c R dc oddR heq cR => okm36_2_true (oddR rfl)
        (dvd_trans ⟨p1*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨5*p2, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (dvd_trans ⟨5*p1, by ring⟩ (dvd_mul_of_dvd_left dc _))
        (by rw [← sig_mul cR]; exact heq)
        (ndvd_gt p1 36 (by norm_num) (by omega)) (ndvd_gt p2 36 (by norm_num) (by omega)))
      (leaf36_good hpM) 4 _ pMin R t3 le_rfl (by positivity) dK36 (fun _ => oddN) cop hR top eqn defi

private lemma box_2_direct {p1 p2 pMin prm K L S W a b c d e f g h p q t r s : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (oP1 : Odd p1) (oP2 : Odd p2)
    (hp1_37 : 37 ≤ p1) (hp2_lt : p1 < p2) (hp2_m : p2 < pMin) (hpM : 47 ≤ pMin) (hL : 1 ≤ L)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oR : Odd r) (oS : Odd s)
    (hp : pMin ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ds : List ℕ) (cert : testChain (9*25*p1*p2) K L S 0 0 ds = true)
    (hS : S + 9*25*p1*p2 ≤ sig (9*25*p1*p2))
    (cap1 : 9*25*p1*p2 + 6*L ≤ 3*S) (cap2 : 9*25*p1*p2 + 56*L ≤ 54*S)
    (step : K*W + 2*L ≤ S) (hp2W : p2 ≤ W)
    (hbig : ∀ M, pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ M → 9*25*p1*p2*M*s < 10^21 → (s+2)*L ≤ S*M)
    (hrW : 9*5^a*p1^b*p2^c*p^d*q^e*t^f*r^g*s^h < 10^21 →
      (9*5^a*p1^b*p2^c*p^d*q^e*t^f*r^g*s^h).Weird → r ≤ W)
    (start : Finset ℕ) (sb : ∀ x ∈ start, x ∣ 9*25*p1*p2 ∧ x < 9*25*p1*p2)
    (hinit : band start L) (wi : K + 2*L ≤ wt start)
    (shits : ∀ E, 0 < E → E < L → ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ (E = 47 ∧ 53 ≤ p1) ∨ E = 36) → hits start E)
    (htup1 : eLoop (10^21) (9*p1*p2*pMin^5) 5 9 13 (fun F1 S1 =>
      eLoop (10^21) (F1*p2*pMin^5) p1 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*pMin^5) p2 F2 S2 (fun F3 S3 =>
          !okm1_2 p1 p2 S3 || srchG pMin prm (okm1_2 p1 p2) (leaf5 (10^21)) (10^21) 4 F3 S3 pMin) 40 (p2^1) (geo p2 1))
        40 (p1^1) (geo p1 1))
      40 (5^2) (geo 5 2) = true)
    (htup36 : eLoop (10^21) (9*p1*p2*pMin^5) 5 9 13 (fun F1 S1 =>
      eLoop (10^21) (F1*p2*pMin^5) p1 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*pMin^5) p2 F2 S2 (fun F3 S3 =>
          !okm36_2 p1 p2 S3 || srchG pMin prm (okm36_2 p1 p2) (leaf36 (10^21)) (10^21) 4 F3 S3 pMin) 40 (p2^1) (geo p2 1))
        40 (p1^1) (geo p1 1))
      40 (5^2) (geo 5 2) = true) :
    let n := 9*5^a*p1^b*p2^c*p^d*q^e*t^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hp1_ : 1 ≤ p1^b' := Nat.one_le_pow _ _ P1.pos
  have hp2_ : 1 ≤ p2^c' := Nat.one_le_pow _ _ P2.pos
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) p
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) q
  have htf : t ≤ t^f := Nat.le_self_pow (by omega) t
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have hsh : s ≤ s^h := Nat.le_self_pow (by omega) s
  set B := 9*25*p1*p2 with hB
  set M := 5^a'*p1^b'*p2^c'*p^d*q^e*t^f*r^g with hM
  have en : n = B * M * s^h := by simp only [n, hB, hM]; ring
  have Mpos : 0 < M := by simp only [hM]; have := P1.pos; have := P2.pos; have := P.pos; have := Q.pos; have := T.pos; have := Rp.pos; positivity
  have defi : ∀ x ∈ n.properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x hx)
  have M4 : pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ M := by
    have k1 : pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ p*q*t*r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    have k2 : p*q*t*r ≤ M := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hp1_) hp2_) hpd) hqe) htf) hrg
      simpa [hM] using this
    exact k1.trans k2
  have top' : B * M * s < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hsh) (en ▸ top)
  have big : (s+2)*L ≤ S*M := hbig M M4 top'
  have hrle : r ≤ W := hrW top hw
  have mx : bounded W M := by
    rw [hM]
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by omega) a') (bound_pwr P1 (by omega) b'))
      (bound_pwr P2 hp2W c'))
      (bound_pwr P (by omega) d)) (bound_pwr Q (by omega) e)) (bound_pwr T (by omega) f))
      (bound_pwr Rp hrle g)
  have getFull : ∀ z : Finset ℕ, K+2*L ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → S*M ≤ wt z :=
    fun z hinitZ hclosed => extendChain hclosed hinitZ step ds cert mx Mpos
  have cps : ∀ {i : ℕ}, 0 < i → i < pMin+6 → i.Coprime s := fun lo hi => cop_small Sp lo (by omega)
  have cop : Nat.Coprime (B * M) s := by
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes Rp Sp).mpr (by omega)
    rw [show B*M = 9*25*p1*p2 * (5^a'*p1^b'*p2^c'*p^d*q^e*t^f*r^g) by simp only [hB, hM]]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (cps (by norm_num) (by omega)) (cps (by norm_num) (by omega)))
        (cps P1.pos (by omega))) (cps P2.pos (by omega)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by omega)))
        (Nat.Coprime.pow_left _ (cps P1.pos (by omega))))
        (Nat.Coprime.pow_left _ (cps P2.pos (by omega))))
        (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ ctS))
        (Nat.Coprime.pow_left _ crS))
  have oddm : Odd (B * M) :=
    Odd.mul (Odd.mul (Odd.mul (by decide) oP1) oP2)
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.pow (by decide)) (Odd.pow oP1)) (Odd.pow oP2)) (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT)) (Odd.pow oR))
  have oddN : Odd (B * M * s^h) := Odd.mul oddm (Odd.pow oS)
  have small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) → hits start E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ (E = 47 ∧ 53 ≤ p1) ∨ E = 36
    · exfalso
      have hR4 : Rest 4 pMin (p^d*q^e*t^f*r^g*s^h) := by
        have : p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) := by ring
        rw [this]
        exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp (by omega) hh))))
      have en' : 9*5^(2+a')*p1^(1+b')*p2^(1+c') * (p^d*q^e*t^f*r^g*s^h) = B*M*s^h := by
        simp only [hB, hM]; ring
      have Rge : pMin^5 ≤ p^d*q^e*t^f*r^g*s^h := rest_ge 4 pMin _ hR4
      have p1_ : p1 ≤ p1^(1+b') := Nat.le_self_pow (by omega) p1
      have p2_ : p2 ≤ p2^(1+c') := Nat.le_self_pow (by omega) p2
      have bx : 9*p1*p2*pMin^5*5^(2+a') < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')) p1_) p2_) Rge
        calc 9*p1*p2*pMin^5*5^(2+a') = 9*5^(2+a')*p1*p2*pMin^5 := by ring
          _ ≤ 9*5^(2+a')*p1^(1+b')*p2^(1+c')*(p^d*q^e*t^f*r^g*s^h) := this
          _ < 10^21 := en' ▸ en ▸ top
      have by_ : 9*5^(2+a')*p2*pMin^5*p1^(1+b') < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')*p1^(1+b')) p2_) Rge
        calc 9*5^(2+a')*p2*pMin^5*p1^(1+b') = 9*5^(2+a')*p1^(1+b')*p2*pMin^5 := by ring
          _ ≤ 9*5^(2+a')*p1^(1+b')*p2^(1+c')*(p^d*q^e*t^f*r^g*s^h) := this
          _ < 10^21 := en' ▸ en ▸ top
      have bz : 9*5^(2+a')*p1^(1+b')*pMin^5*p2^(1+c') < 10^21 := by
        have := Nat.mul_le_mul_left (9*5^(2+a')*p1^(1+b')*p2^(1+c')) Rge
        calc 9*5^(2+a')*p1^(1+b')*pMin^5*p2^(1+c') = 9*5^(2+a')*p1^(1+b')*p2^(1+c')*pMin^5 := by ring
          _ ≤ 9*5^(2+a')*p1^(1+b')*p2^(1+c')*(p^d*q^e*t^f*r^g*s^h) := this
          _ < 10^21 := en' ▸ en ▸ top
      have h1k : ∀ F1 S1 F2 S2 F3 S3, F1 = 9*5^(2+a') → S1 = 13*geo 5 (2+a') →
          F2 = F1*p1^(1+b') → S2 = S1*geo p1 (1+b') →
          F3 = F2*p2^(1+c') → S3 = S2*geo p2 (1+c') →
          (!okm1_2 p1 p2 S3 || srchG pMin prm (okm1_2 p1 p2) (leaf5 (10^21)) (10^21) 4 F3 S3 pMin) = true := by
        rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        exact eLoop_sound (by omega) 40 1 (eLoop_sound (by omega) 40 1 (eLoop_sound (by norm_num) 40 2 htup1 a' bx) b' by_) c' bz
      have h36k : ∀ F1 S1 F2 S2 F3 S3, F1 = 9*5^(2+a') → S1 = 13*geo 5 (2+a') →
          F2 = F1*p1^(1+b') → S2 = S1*geo p1 (1+b') →
          F3 = F2*p2^(1+c') → S3 = S2*geo p2 (1+c') →
          (!okm36_2 p1 p2 S3 || srchG pMin prm (okm36_2 p1 p2) (leaf36 (10^21)) (10^21) 4 F3 S3 pMin) = true := by
        rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        exact eLoop_sound (by omega) 40 1 (eLoop_sound (by omega) 40 1 (eLoop_sound (by norm_num) 40 2 htup36 a' bx) b' by_) c' bz
      exact excl_2_gen P1 P2 hp1_37 hp2_lt hp2_m hpM hcopPrm h1k h36k hE (en' ▸ oddN) hR4 (en' ▸ en ▸ top) (en' ▸ heq.symm) (en' ▸ en ▸ defi)
    · exact shits E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := B) (K := K) (L := L) (S := S)
    Sp cop hh (by omega) Mpos oddm hL hS cap1 cap2 big getFull start sb hinit wi small hw hdef

/-! ## rBound helper for (41, 43) proving p6 ≤ 23199 (uses Bd' = 10^21 / (23200*23202) + 1) -/

private def BdR4143 : ℕ := 1857747102658

private def rpL (pMin prm Bd' c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+3) ≤ 2*c*(p-1)^(j+3)) || decide (Bd' ≤ c*p^(j+1))
      then true
      else (Nat.gcd p prm != 1 ||
          eLoop Bd' (c*(p+2)^j) p c sc (fun c' sc' => k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        rpL pMin prm Bd' c sc j k cap f (p+6)

private def rConcl (pMin prm Bd' c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, pMin ≤ x ∧ x ≤ p ∧ (sc*x^(j+3) ≤ 2*c*(x-1)^(j+3) ∨ Bd' ≤ c*x^(j+1))) ∨
  Nat.gcd p prm ≠ 1 ∨
  (∀ i, c*(p+2)^j*p^(1+i) < Bd' → k (c*p^(1+i)) (sc*geo p (1+i)) (p+2) = true)

private def rCover (pMin prm Bd' c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → rConcl pMin prm Bd' c sc j k p

private lemma rpL_sound {pMin prm Bd' c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (hpM : 47 ≤ pMin) :
    ∀ f y, rpL pMin prm Bd' c sc j k cap f y = true → pMin ≤ y → rCover pMin prm Bd' c sc j k cap y := by
  intro f
  induction f with
  | zero => intro y h; simp [rpL] at h
  | succ f ih =>
    intro y h hy p hp hpc hmod
    unfold rConcl
    simp only [rpL] at h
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
        · right; intro i hi
          exact eLoop_sound (k := fun c' sc' => k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold rConcl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private def rLeaf4143 (c sc _p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || decide (BdR4143 ≤ c) || decide (sc * 23200^2 ≤ 2*c*23199^2)

private def rStep4143 (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (rpL 47 2180460221945005 BdR4143 c sc j g BdR4143 4000 (st 1 p0 c sc) &&
     rpL 47 2180460221945005 BdR4143 c sc j g BdR4143 4000 (st 5 p0 c sc))

private def rBound4143 (c sc p0 : ℕ) : Bool :=
  rStep4143 (fun c1 sc1 p1 => rStep4143 (fun c2 sc2 p2 => rStep4143 rLeaf4143 0 c2 sc2 p2) 1 c1 sc1 p1) 2 c sc p0

private lemma rpL_step {c p0 p R_tail rs j : ℕ} {g : ℕ → ℕ → ℕ → Bool}
    (hs : rStep4143 g j c (sig c) p0 = true)
    (hp0 : 47 ≤ p0) (cpos : 0 < c)
    (P : p.Prime) (hp : p0 ≤ p) {e : ℕ} (he : 0 < e)
    (hR_full : Rest (j+2) p (p^e * R_tail * rs))
    (hRtail_ge : (p+2)^j ≤ R_tail)
    (hrs_ge : 2 ≤ rs)
    (cop_all : Nat.Coprime c (p^e * R_tail * rs))
    (top' : c * (p^e * R_tail) < BdR4143)
    (ab : 2*(c*(p^e*R_tail*rs)) < sig (c*(p^e*R_tail*rs)))
    (defi : ∀ x ∈ (c*(p^e*R_tail*rs)).properDivisors, sig x < 2*x)
    (k_use : g (c*p^e) (sig (c*p^e)) (p+2) = true → False) : False := by
  have p2 := P.two_le
  have pe1 : p ≤ p^e := Nat.le_self_pow (by omega) p
  set sc := sig c with hsc
  have hRt1 : 1 ≤ R_tail := le_trans (Nat.one_le_pow j (p+2) (by omega)) hRtail_ge
  have hpe_ge : 1 ≤ p^e := Nat.one_le_pow e p P.pos
  have hRprod_ge : 2 ≤ p^e * R_tail * rs := by
    have h1 : 1 ≤ p^e * R_tail := Nat.mul_pos hpe_ge hRt1
    nlinarith
  have defm : sc < 2*c := defi c (mem_pd (dvd_mul_right c _) (lt_mul_of_one_lt_right cpos (by omega)))
  have copp : Nat.Coprime c p :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _) cop_all
  simp only [rStep4143, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with h1 | ⟨ha1, ha5⟩
  · omega
  · have hjump : sc/(2*c - sc) + 1 ≤ p := by
      by_contra hlt; push Not at hlt
      obtain ⟨D, hD⟩ : ∃ D, 2*c = sc + D := ⟨2*c - sc, by omega⟩
      rw [show 2*c - sc = D by omega] at hlt
      have hpD : p*D ≤ sc := by have h1 := Nat.div_mul_le_self sc D; have h2 : p*D ≤ (sc/D)*D := Nat.mul_le_mul_right _ (by omega); omega
      have dcp : sig (c*p) < 2*(c*p) := by
        apply defi; apply mem_pd (mul_dvd_mul_left c (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _))
        have h1 : p ≤ p^e * R_tail := le_trans pe1 (Nat.le_mul_of_pos_right _ hRt1)
        have h2 : p < p^e * R_tail * rs := by nlinarith
        exact Nat.mul_lt_mul_of_pos_left h2 cpos
      rw [sig_mul copp, sig_prime P] at dcp; change sc*(1+p) < 2*(c*p) at dcp
      have e1 : 2*(c*p) = sc*p + p*D := by rw [show 2*(c*p) = (2*c)*p by ring, hD]; ring
      have e2 : sc*(1+p) = sc + sc*p := by ring
      omega
    have p6 : p % 6 = 1 ∨ p % 6 = 5 := by
      have h2 : ¬ 2 ∣ p := fun hd => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two P).mp hd; omega
      have h3 : ¬ 3 ∣ p := fun hd => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P).mp hd; omega
      omega
    have pBd : p < BdR4143 := by
      have h1 : p ≤ p^e * R_tail := le_trans pe1 (Nat.le_mul_of_pos_right _ hRt1)
      have h2 : p ≤ c * (p^e * R_tail) := Nat.le_trans h1 (Nat.le_mul_of_pos_left _ cpos)
      omega
    have hmx : max p0 (sc/(2*c-sc)+1) ≤ p := max_le hp hjump
    have st1 : 47 ≤ st 1 p0 c sc := by unfold st; have := le_max_left p0 (sc/(2*c-sc)+1); omega
    have st5 : 47 ≤ st 5 p0 c sc := by unfold st; have := le_max_left p0 (sc/(2*c-sc)+1); omega
    have conc : rConcl 47 2180460221945005 BdR4143 c sc j g p := by
      rcases p6 with h | h
      · exact rpL_sound (by norm_num) 4000 _ ha1 st1 p (by unfold st; omega) pBd (by unfold st; omega)
      · exact rpL_sound (by norm_num) 4000 _ ha5 st5 p (by unfold st; omega) pBd (by unfold st; omega)
    unfold rConcl at conc
    rcases conc with ⟨x, hx1, hx2, hx3 | hx3⟩ | hg' | hloop
    · have rs_ineq : sig (p^e*R_tail*rs) * (x-1)^(j+3) ≤ x^(j+3) * (p^e*R_tail*rs) :=
        rest_sig (j+2) p (p^e*R_tail*rs) hR_full x (by omega) hx2
      have Ypos : 0 < (x-1)^(j+3) := pow_pos (by omega) _
      have e1 : sig (c*(p^e*R_tail*rs)) = sc * sig (p^e*R_tail*rs) := sig_mul cop_all
      have k1 : sc * sig (p^e*R_tail*rs) * (x-1)^(j+3) ≤ sc * (x^(j+3) * (p^e*R_tail*rs)) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left sc rs_ineq
      have k2 : sc * (x^(j+3) * (p^e*R_tail*rs)) ≤ 2*c*(x-1)^(j+3)*(p^e*R_tail*rs) := by
        have := Nat.mul_le_mul_right (p^e*R_tail*rs) hx3
        calc sc * (x^(j+3) * (p^e*R_tail*rs)) = sc*x^(j+3)*(p^e*R_tail*rs) := by ring
          _ ≤ 2*c*(x-1)^(j+3)*(p^e*R_tail*rs) := this
      have k3 : 2*(c*(p^e*R_tail*rs)) * (x-1)^(j+3) < sc * sig (p^e*R_tail*rs) * (x-1)^(j+3) := by
        rw [← e1]; exact Nat.mul_lt_mul_of_pos_right ab Ypos
      have k4 : 2*(c*(p^e*R_tail*rs)) * (x-1)^(j+3) = 2*c*(x-1)^(j+3)*(p^e*R_tail*rs) := by ring
      omega
    · have a1 : x^j ≤ R_tail := (Nat.pow_le_pow_left (by omega : x ≤ p+2) _).trans hRtail_ge
      have a2 : x ≤ p^e := hx2.trans pe1
      have a3 : x^(j+1) ≤ p^e*R_tail := by rw [show x^(j+1) = x * x^j by ring]; exact Nat.mul_le_mul a2 a1
      have := Nat.mul_le_mul_left c a3; omega
    · exact hg' (cop_PRM47 p P (by omega))
    · obtain ⟨i, rfl⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
      have hb : c*(p+2)^j*p^(1+i) < BdR4143 := by
        have h1 : (p+2)^j*p^(1+i) ≤ p^(1+i)*R_tail := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hRtail_ge
        calc c*(p+2)^j*p^(1+i) = c*((p+2)^j*p^(1+i)) := by ring
          _ ≤ c*(p^(1+i)*R_tail) := Nat.mul_le_mul_left c h1
          _ < BdR4143 := top'
      have hl := hloop i hb
      have hsig : sig (c*p^(1+i)) = sc * geo p (1+i) := by rw [sig_mul (Nat.Coprime.pow_right _ copp), sig_pow_geo P]
      rw [← hsig] at hl
      exact k_use hl

private lemma rLeaf4143_good (c p0 r g1 s h : ℕ)
    (hs : rLeaf4143 c (sig c) p0 = true) (cpos : 0 < c)
    (rP : r.Prime) (sP : s.Prime) (hr : 23200 ≤ r) (hg1 : 0 < g1) (hh : 0 < h) (hrs : r + 2 ≤ s)
    (cop : Nat.Coprime c (r^g1 * s^h))
    (top' : c < BdR4143) (ab : 2*(c*(r^g1*s^h)) < sig (c*(r^g1*s^h)))
    (defi : ∀ d ∈ (c*(r^g1*s^h)).properDivisors, sig d < 2*d) : False := by
  simp only [rLeaf4143, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with (h1 | h1) | h1
  · have hr2 := rP.two_le; have hs2 := sP.two_le
    have hrg : 1 ≤ r^g1 := Nat.one_le_pow g1 r rP.pos
    have hsh : 2 ≤ s^h := hs2.trans (Nat.le_self_pow hh.ne' s)
    have hgt1 : 1 < r^g1 * s^h := by nlinarith
    have := defi c (mem_pd (dvd_mul_right c _) (lt_mul_of_one_lt_right cpos hgt1)); omega
  · omega
  · have hR : Rest 1 23200 (r^g1 * s^h) := rest_succ rP hr hg1 (rest_zero sP (by omega) hh)
    have rs := rest_sig 1 23200 (r^g1 * s^h) hR 23200 (by norm_num) le_rfl
    have e1 : sig (c * (r^g1 * s^h)) = sig c * sig (r^g1 * s^h) := sig_mul cop
    have Ypos : 0 < (23200 - 1)^2 := by norm_num
    have k1 : sig c * sig (r^g1 * s^h) * 23199^2 ≤ sig c * (23200^2 * (r^g1 * s^h)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left (sig c) rs
    have k2 : sig c * (23200^2 * (r^g1 * s^h)) ≤ 2*c*23199^2*(r^g1 * s^h) := by
      have := Nat.mul_le_mul_right (r^g1 * s^h) h1
      calc sig c * (23200^2 * (r^g1 * s^h)) = sig c * 23200^2 * (r^g1 * s^h) := by ring
        _ ≤ 2*c*23199^2*(r^g1 * s^h) := this
    have k3 : 2*(c*(r^g1*s^h)) * 23199^2 < sig c * sig (r^g1 * s^h) * 23199^2 := by
      rw [← e1]; exact Nat.mul_lt_mul_of_pos_right ab Ypos
    have k4 : 2*(c*(r^g1*s^h)) * 23199^2 = 2*c*23199^2*(r^g1 * s^h) := by ring
    omega

private lemma rStep4143_3_good (c p0 p q t r g1 s h d e f : ℕ)
    (hs : rBound4143 c (sig c) p0 = true)
    (hp0 : 47 ≤ p0) (cpos : 0 < c)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (hp : p0 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs' : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg1 : 0 < g1) (hh : 0 < h)
    (cop : Nat.Coprime c (p^d*q^e*t^f*r^g1*s^h))
    (top : c*(p^d*q^e*t^f*r^g1*s^h) < 10^21)
    (ab : 2*(c*(p^d*q^e*t^f*r^g1*s^h)) < sig (c*(p^d*q^e*t^f*r^g1*s^h)))
    (defi : ∀ x ∈ (c*(p^d*q^e*t^f*r^g1*s^h)).properDivisors, sig x < 2*x) : r ≤ 23199 := by
  by_contra hbad; push Not at hbad
  have hrs_ge : 2 ≤ r^g1 * s^h := by
    have : 2 ≤ r^g1 := (show 2 ≤ r by omega).trans (Nat.le_self_pow hg1.ne' r)
    have : 1 ≤ s^h := Nat.one_le_pow h s Sp.pos
    nlinarith
  have top' : c*(p^d*q^e*t^f) < BdR4143 := by
    have hrs : 23200 * 23202 ≤ r^g1 * s^h :=
      Nat.mul_le_mul ((show 23200 ≤ r by omega).trans (Nat.le_self_pow hg1.ne' r)) ((show 23202 ≤ s by omega).trans (Nat.le_self_pow hh.ne' s))
    have k1 : c*(p^d*q^e*t^f)*(23200*23202) ≤ c*(p^d*q^e*t^f*r^g1*s^h) := by
      calc c*(p^d*q^e*t^f)*(23200*23202) ≤ c*(p^d*q^e*t^f)*(r^g1*s^h) := Nat.mul_le_mul_left _ hrs
        _ = c*(p^d*q^e*t^f*r^g1*s^h) := by ring
    have k2 : c*(p^d*q^e*t^f)*(23200*23202) < 10^21 := lt_of_le_of_lt k1 top
    by_contra h; push Not at h
    have k3 := Nat.mul_le_mul_right (23200*23202) h
    norm_num [BdR4143] at k2 k3; omega
  have hR1 : Rest 1 (t+2) (r^g1*s^h) := rest_succ Rp hr hg1 (rest_zero Sp hs' hh)
  have hR2 : Rest 2 (q+2) (t^f*(r^g1*s^h)) := rest_succ T ht hf hR1
  have hR3 : Rest 3 (p+2) (q^e*(t^f*(r^g1*s^h))) := rest_succ Q hq he hR2
  have hR4 : Rest 4 p (p^d*(q^e*(t^f*(r^g1*s^h)))) := rest_succ P le_rfl hd hR3
  have e_p : p^d*(q^e*t^f)*(r^g1*s^h) = p^d*q^e*t^f*r^g1*s^h := by ring
  have htail_p : (p+2)^2 ≤ q^e*t^f := by
    have h1 : p+2 ≤ q^e := hq.trans (Nat.le_self_pow (by omega) q)
    have h2 : p+2 ≤ t^f := (show p+2 ≤ t by omega).trans (Nat.le_self_pow (by omega) t)
    rw [pow_two]; exact Nat.mul_le_mul h1 h2
  have hR4' : Rest 4 p (p^d*(q^e*t^f)*(r^g1*s^h)) := by
    rwa [show p^d*(q^e*t^f)*(r^g1*s^h) = p^d*(q^e*(t^f*(r^g1*s^h))) by ring]
  exact rpL_step (j:=2) hs hp0 cpos P hp (he:=hd) hR4' htail_p hrs_ge
    (e_p.symm ▸ cop) (by rw [show c*(p^d*(q^e*t^f)) = c*(p^d*q^e*t^f) by ring]; exact top')
    (e_p.symm ▸ ab) (e_p.symm ▸ defi) (fun hl1 => by
      set c1 := c*p^d with hc1
      have hR3' : Rest 3 q (q^e*(t^f*(r^g1*s^h))) := rest_succ Q le_rfl he hR2
      have e_q : q^e*t^f*(r^g1*s^h) = q^e*(t^f*(r^g1*s^h)) := by ring
      have cop1 : Nat.Coprime c1 (q^e*t^f*(r^g1*s^h)) := by
        rw [hc1, e_q]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.coprime_dvd_right (by rw [show p^d*q^e*t^f*r^g1*s^h = p^d*(q^e*(t^f*(r^g1*s^h))) by ring]; exact dvd_mul_left _ _) cop)
          (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd P).mpr (rest_ndvd 3 (p+2) _ hR3 p P (by omega))))
      have top1 : c1*(q^e*t^f) < BdR4143 := by rwa [hc1, show c*p^d*(q^e*t^f) = c*(p^d*q^e*t^f) by ring]
      have eq1 : c1*(q^e*t^f*(r^g1*s^h)) = c*(p^d*q^e*t^f*r^g1*s^h) := by rw [hc1]; ring
      have htail_q : (q+2)^1 ≤ t^f := by rw [pow_one]; exact ht.trans (Nat.le_self_pow (by omega) t)
      exact rpL_step (j:=1) hl1 (by omega) (Nat.mul_pos cpos (pow_pos P.pos d)) Q hq (he:=he)
        (e_q.symm ▸ hR3') htail_q hrs_ge cop1 top1 (eq1 ▸ ab) (eq1 ▸ defi) (fun hl2 => by
          set c2 := c1*q^e with hc2
          have hR2' : Rest 2 t (t^f*(r^g1*s^h)) := rest_succ T le_rfl hf hR1
          have cop2 : Nat.Coprime c2 (t^f*1*(r^g1*s^h)) := by
            rw [hc2, mul_one]
            exact Nat.Coprime.mul_left
              (Nat.Coprime.coprime_dvd_right (by rw [show q^e*t^f*(r^g1*s^h) = q^e*(t^f*(r^g1*s^h)) by ring]; exact dvd_mul_left _ _) cop1)
              (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Q).mpr (rest_ndvd 2 (q+2) _ hR2 q Q (by omega))))
          have top2 : c2*(t^f*1) < BdR4143 := by rw [hc2, mul_one, show c1*q^e*t^f = c1*(q^e*t^f) by ring]; exact top1
          have eq2 : c2*(t^f*1*(r^g1*s^h)) = c*(p^d*q^e*t^f*r^g1*s^h) := by rw [hc2, hc1]; ring
          have htail_t : (t+2)^0 ≤ 1 := by simp
          exact rpL_step (j:=0) hl2 (by omega) (Nat.mul_pos (Nat.mul_pos cpos (pow_pos P.pos d)) (pow_pos Q.pos e)) T ht (he:=hf)
            (by simpa using hR2') htail_t hrs_ge cop2 top2 (eq2 ▸ ab) (eq2 ▸ defi) (fun hl3 => by
              set c3 := c2*t^f with hc3
              have cop3 : Nat.Coprime c3 (r^g1*s^h) := by
                rw [hc3]
                exact Nat.Coprime.mul_left
                  (Nat.Coprime.coprime_dvd_right (by rw [mul_one]; exact dvd_mul_left _ _) cop2)
                  (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd T).mpr (rest_ndvd 1 (t+2) _ hR1 t T (by omega))))
              have eq3 : c3*(r^g1*s^h) = c*(p^d*q^e*t^f*r^g1*s^h) := by rw [hc3, hc2, hc1]; ring
              exact rLeaf4143_good c3 (t+2) r g1 s h hl3
                (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos cpos (pow_pos P.pos d)) (pow_pos Q.pos e)) (pow_pos T.pos f))
                Rp Sp hbad hg1 hh hs' cop3 (by rw [hc3, show c2*t^f = c2*(t^f*1) by ring]; exact top2) (eq3 ▸ ab) (eq3 ▸ defi))))


/-! ## Case 41_43: B=396675, S=348069, K=43, L=37 (with rBound4143 + smallU) -/

private def chain_41_43 : List ℕ := [1,3,5,9,15,25,41,43,45,75,123,129,205,215,225,369,387,615,645,1025,1075,1763,1845,1935,3075,3225,5289,8815,9225,9675,15867,26445,44075,79335,132225]
private lemma cert_41_43 : testChain 396675 43 37 348069 0 0 chain_41_43 = true := by decide +kernel
private lemma sig_41_43 : sig 396675 = 744744 := by
  change sig (9*25*41*43) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*41) 43), sig_mul (by decide : Nat.Coprime (9*25) 41),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 43)]

private def tup1_41_43 : Bool :=
  eLoop (10^21) (9*41*43*47^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*43*47^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*47^5) 43 F2 S2 (fun F3 S3 =>
        !okm1_2 41 43 S3 || srchG 47 2180460221945005 (okm1_2 41 43) (leaf5 (10^21)) (10^21) 4 F3 S3 47) 40 (43^1) (geo 43 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma tup1_41_43_ok : tup1_41_43 = true := by decide +kernel

private def tup36_41_43 : Bool :=
  eLoop (10^21) (9*41*43*47^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*43*47^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*47^5) 43 F2 S2 (fun F3 S3 =>
        !okm36_2 41 43 S3 || srchG 47 2180460221945005 (okm36_2 41 43) (leaf36 (10^21)) (10^21) 4 F3 S3 47) 40 (43^1) (geo 43 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma tup36_41_43_ok : tup36_41_43 = true := by decide +kernel

private def tupR_41_43 : Bool :=
  eLoop 1857747102658 (9*41*43*47^3) 5 9 13 (fun F1 S1 =>
    eLoop 1857747102658 (F1*43*47^3) 41 F1 S1 (fun F2 S2 =>
      eLoop 1857747102658 (F2*47^3) 43 F2 S2 (fun F3 S3 =>
        rBound4143 F3 S3 47) 40 (43^1) (geo 43 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma tupR_41_43_ok : tupR_41_43 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma box_41_43 (a b c d e f g h p q t r s : ℕ)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oR : Odd r) (oS : Odd s)
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 9*5^a*41^b*43^c*p^d*q^e*t^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h43 : 1 ≤ 43^c' := Nat.one_le_pow _ _ (by norm_num)
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) p
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) q
  have htf : t ≤ t^f := Nat.le_self_pow (by omega) t
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have hsh : s ≤ s^h := Nat.le_self_pow (by omega) s
  set M' := 5^a'*41^b'*43^c'*p^d*q^e*t^f with hM'
  set M := M'*r^g with hM
  have en : n = 396675 * M * s^h := by simp only [n, hM, hM']; ring
  have M'pos : 0 < M' := by simp only [hM']; have := P.pos; have := Q.pos; have := T.pos; positivity
  have Mpos : 0 < M := by simp only [hM]; have := Rp.pos; positivity
  have defi : ∀ x ∈ n.properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x hx)
  have hp5Max : t ≤ 224 := by
    by_contra hgt; push Not at hgt
    have hq53 : 53 ≤ q := by by_contra h; push Not at h; interval_cases q <;> first | exact absurd Q (by decide) | omega
    have := sig_ratio_7 (a1:=41) (a2:=43) (a3:=47) (a4:=53) (a5:=225) (a6:=227) (a7:=229)
      (by norm_num) (by norm_num) P Q T Rp Sp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl hp hq53 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      (e1:=1+b') (e2:=1+c') (e3:=d) (e4:=e) (e5:=f) (e6:=g) (e7:=h) (b5:=2+a')
    have en0 : 9*5^(2+a')*41^(1+b')*43^(1+c')*p^d*q^e*t^f*r^g*s^h = n := by simp only [n]; ring
    have this' : sig n ≤ 2 * n := by
      dsimp only at this; rw [en0] at this; exact this
    have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
  have hrMax : r ≤ 23199 := by
    by_contra hrgt; push Not at hrgt
    set c0 := 9*5^(2+a')*41^(1+b')*43^(1+c') with hc0
    have hR4 : Rest 4 47 (p^d*q^e*t^f*r^g*s^h) := by
      have : p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) := by ring
      rw [this]
      exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp (by omega) hh))))
    have Rge3 : 47^3 ≤ p^d*q^e*t^f := by
      have : 47*47*47 ≤ p*q*t := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
      have : p*q*t ≤ p^d*q^e*t^f := Nat.mul_le_mul (Nat.mul_le_mul hpd hqe) htf
      linarith [show 47^3 = 47*47*47 by norm_num]
    have en0 : n = c0*(p^d*q^e*t^f*r^g*s^h) := by simp only [n, hc0]; ring
    have top_c0 : c0*(p^d*q^e*t^f) < 1857747102658 := by
      have hrs : 23200 * 23202 ≤ r^g * s^h :=
        Nat.mul_le_mul ((show 23200 ≤ r by omega).trans hrg) ((show 23202 ≤ s by omega).trans hsh)
      have k1 : c0*(p^d*q^e*t^f)*(23200*23202) ≤ c0*(p^d*q^e*t^f*r^g*s^h) := by
        have := Nat.mul_le_mul_left (c0*(p^d*q^e*t^f)) hrs; linarith
      have : c0*(p^d*q^e*t^f)*(23200*23202) < 10^21 := lt_of_le_of_lt k1 (en0 ▸ top)
      omega
    have p1_ : 41 ≤ 41^(1+b') := Nat.le_self_pow (by omega) 41
    have p2_ : 43 ≤ 43^(1+c') := Nat.le_self_pow (by omega) 43
    have r0 := tupR_41_43_ok; unfold tupR_41_43 at r0
    have r1 := eLoop_sound (by norm_num) 40 2 r0 a' (by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')) p1_) p2_) Rge3
      calc 9*41*43*47^3*5^(2+a') = 9*5^(2+a')*41*43*47^3 := by ring
        _ ≤ c0*(p^d*q^e*t^f) := by rw [hc0]; exact this
        _ < 1857747102658 := top_c0)
    have r2 := eLoop_sound (by norm_num) 40 1 r1 b' (by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')*41^(1+b')) p2_) Rge3
      calc 9*5^(2+a')*43*47^3*41^(1+b') = 9*5^(2+a')*41^(1+b')*43*47^3 := by ring
        _ ≤ c0*(p^d*q^e*t^f) := by rw [hc0]; exact this
        _ < 1857747102658 := top_c0)
    have r3 := eLoop_sound (by norm_num) 40 1 r2 c' (by
      have := Nat.mul_le_mul_left c0 Rge3
      calc 9*5^(2+a')*41^(1+b')*47^3*43^(1+c') = c0*47^3 := by rw [hc0]; ring
        _ ≤ c0*(p^d*q^e*t^f) := this
        _ < 1857747102658 := top_c0)
    have cpR : ∀ u, u.Prime → u < 47 → Nat.Coprime u (p^d*q^e*t^f*r^g*s^h) := fun u hu hlt =>
      (Nat.Prime.coprime_iff_not_dvd hu).mpr (rest_ndvd 4 47 _ hR4 u hu hlt)
    have cop0 : Nat.Coprime c0 (p^d*q^e*t^f*r^g*s^h) := by
      rw [hc0]
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
        (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
        (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
    have hsig0 : sig c0 = 13*geo 5 (2+a')*geo 41 (1+b')*geo 43 (1+c') := by
      have c5 : Nat.Coprime 9 (5^(2+a')) := Nat.Coprime.pow_right _ (by norm_num)
      have c1 : Nat.Coprime (9*5^(2+a')) (41^(1+b')) := Nat.Coprime.pow_right _
        (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      have c2 : Nat.Coprime (9*5^(2+a')*41^(1+b')) (43^(1+c')) := Nat.Coprime.pow_right _
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
          (Nat.Coprime.pow_left _ (by norm_num)))
      rw [hc0, sig_mul c2, sig_mul c1, sig_mul c5, sig9, sig_pow_geo (by norm_num),
        sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
    rw [← hsig0] at r3
    have ab0 : 2*(c0*(p^d*q^e*t^f*r^g*s^h)) < sig (c0*(p^d*q^e*t^f*r^g*s^h)) := by
      rw [← en0]; have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
    have hle := rStep4143_3_good c0 47 p q t r g s h d e f r3 (by norm_num) (by positivity)
      P Q T Rp Sp hp hq ht hr (by omega) hd he hf hg hh cop0 (en0 ▸ top) ab0 (en0 ▸ defi)
    omega
  have mx' : bounded 8092 M' := by
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c'))
      (bound_pwr P (by omega) d)) (bound_pwr Q (by omega) e)) (bound_pwr T (by omega) f)
  have M4 : 47*49*51*53 ≤ M := by
    have k1 : 47*49*51*53 ≤ p*q*t*r := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    have k2 : p*q*t*r ≤ M := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h43) hpd) hqe) htf) hrg
      simpa [hM, hM'] using this
    exact k1.trans k2
  have top' : 396675 * M * s < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hsh) (en ▸ top)
  have big : (s+2)*37 ≤ 348069*M := by
    by_contra hc; push Not at hc
    have k1 : 348069*(47*49*51*53) ≤ 348069*M := Nat.mul_le_mul_left _ M4
    have k2 : 58560342096 ≤ s := by omega
    have k3 : 396675 * (47*49*51*53) * 58560342096 ≤ 396675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have getFull : ∀ z : Finset ℕ, 43+2*37 ≤ wt z →
      (∀ x, x ∣ 396675*M → x < 396675*M → x+2*37 ≤ wt z → x ∈ z) → 348069*M ≤ wt z := by
    intro z hinit hclosed
    by_cases hrW : r ≤ 8092
    · have mx : bounded 8092 M := by rw [hM]; exact bound_prod mx' (bound_pwr Rp hrW g)
      exact extendChain hclosed hinit (by norm_num) chain_41_43 cert_41_43 mx Mpos
    · have hg1 : g = 1 := by
        by_contra hne
        have hg2 : 2 ≤ g := by omega
        have r2 : r*r ≤ r^g := calc r*r = r^2 := by ring
          _ ≤ r^g := Nat.pow_le_pow_right (by omega) hg2
        have k1 : 47*49*51 ≤ p*q*t := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
        have k2 : 8093*8093*8095 ≤ r*r*s := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        have pqt : p*q*t ≤ M' := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h43) hpd) hqe) htf
          simpa [hM'] using this
        have k3 : (p*q*t)*(r*r*s) ≤ M*s^h := by
          calc (p*q*t)*(r*r*s) = (p*q*t)*(r*r)*s := by ring
            _ ≤ M'*r^g*s^h := Nat.mul_le_mul (Nat.mul_le_mul pqt r2) hsh
            _ = M*s^h := by rw [hM]
        have k4 : 396675*((p*q*t)*(r*r*s)) ≤ 396675*M*s^h := by have := Nat.mul_le_mul_left 396675 k3; linarith
        have k5 : (47*49*51)*(8093*8093*8095) ≤ (p*q*t)*(r*r*s) := Nat.mul_le_mul k1 k2
        have := en ▸ top; omega
      have hM_eq : M = M' * r := by rw [hM, hg1, pow_one]
      have closed' : ∀ x, x ∣ 396675*M' → x < 396675*M' → x+2*37 ≤ wt z → x ∈ z := by
        intro x hx hxl hb'
        refine hclosed x (dvd_trans hx (by rw [hM_eq]; exact mul_dvd_mul_left 396675 (dvd_mul_right M' r))) ?_ hb'
        rw [hM_eq]; exact lt_of_lt_of_le hxl (by have := Nat.mul_le_mul_left (396675*M') (show 1 ≤ r by omega); linarith)
      have sM' : 348069*M' ≤ wt z := extendChain closed' hinit (by norm_num) chain_41_43 cert_41_43 mx' M'pos
      have oddM' : Odd (396675*M') :=
        Odd.mul (by decide) (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow (by decide))) (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT))
      have pd_sub : (396675*M').properDivisors ⊆ z := by
        intro x hx
        obtain ⟨xd, xl⟩ := Nat.mem_properDivisors.mp hx
        obtain ⟨k, hk⟩ := xd
        have k3 : 3 ≤ k := by
          have kpos : 0 < k := by rcases Nat.eq_zero_or_pos k with h0|h0 <;> [rw [h0] at hk; exact h0]; simp at hk; omega
          have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
          have kodd : Odd k := (Nat.odd_mul.mp (hk ▸ oddM')).2
          rcases kodd with ⟨j, rfl⟩; omega
        have x3 : 3*x ≤ 396675*M' := calc 3*x ≤ k*x := Nat.mul_le_mul_right x k3
          _ = 396675*M' := by rw [mul_comm]; exact hk.symm
        have c1 := Nat.mul_le_mul_right M' (show 396675 + 6*37 ≤ 3*348069 by norm_num)
        have c2 := Nat.mul_le_mul_left (6*37) (show 1 ≤ M' from M'pos)
        rw [mul_one] at c2
        apply closed' x ⟨k, hk⟩ xl
        have : (396675 + 6*37)*M' = 396675*M' + 6*37*M' := by ring
        have : 3*348069*M' = 3*(348069*M') := by ring
        omega
      have img_sub : smallU.image (· * M) ⊆ z := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        have hu_d : u ∣ 396675 := (by decide : ∀ v ∈ smallU, v ∣ 396675) u hu
        have hu_le : u ≤ 15 := (by decide : ∀ v ∈ smallU, v ≤ 15) u hu
        refine hclosed (u * M) (mul_dvd_mul_right hu_d M) (Nat.mul_lt_mul_of_pos_right (by omega) Mpos) ?_
        have : u * M = (u * r) * M' := by rw [hM_eq]; ring
        rw [this]
        have k1 : u * r ≤ 15 * 23199 := Nat.mul_le_mul hu_le hrMax
        have k2 : (u * r) * M' ≤ (15 * 23199) * M' := Nat.mul_le_mul_right M' k1
        have k3 : 15 * 23199 + 2*37 ≤ 348069 := by norm_num
        have k4 := Nat.mul_le_mul_right M' k3
        have k5 := Nat.mul_le_mul_left (2*37) (show 1 ≤ M' from M'pos)
        rw [add_mul] at k4; rw [mul_one] at k5; omega
      have disj : Disjoint (396675*M').properDivisors (smallU.image (· * M)) := by
        rw [Finset.disjoint_left]
        intro a ha hb'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb'
        obtain ⟨ad, _⟩ := Nat.mem_properDivisors.mp ha
        have hr_dvd : r ∣ 396675*M' := dvd_trans (by rw [hM_eq]; exact ⟨u*M', by ring⟩) ad
        have cop_r : Nat.Coprime r (396675*M') := by
          have : ∀ x : ℕ, 0 < x → x ≤ 8092 → x.Coprime r := fun x h1 h2 => cop_small Rp h1 (by omega)
          rw [show 396675*M' = (9*5^2*41*43)*M' by norm_num]
          exact Nat.Coprime.symm (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
              (this 9 (by norm_num) (by norm_num))
              (Nat.Coprime.pow_left 2 (this 5 (by norm_num) (by norm_num))))
              (this 41 (by norm_num) (by norm_num)))
              (this 43 (by norm_num) (by norm_num)))
            (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
              (Nat.Coprime.pow_left _ (this 5 (by norm_num) (by norm_num)))
              (Nat.Coprime.pow_left _ (this 41 (by norm_num) (by norm_num))))
              (Nat.Coprime.pow_left _ (this 43 (by norm_num) (by norm_num))))
              (Nat.Coprime.pow_left _ (cop_small Rp P.pos (by omega))))
              (Nat.Coprime.pow_left _ (cop_small Rp Q.pos (by omega))))
              (Nat.Coprime.pow_left _ (cop_small Rp T.pos (by omega)))))
        exact Rp.one_lt.ne' (cop_r.eq_one_of_dvd hr_dvd)
      have wt_img : wt (smallU.image (· * M)) = 33 * M := by
        unfold wt
        rw [Finset.sum_image (by intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_right Mpos hab), ← Finset.sum_mul]
        rw [show ∑ x ∈ smallU, x = 33 by decide]
      have w_pd : 348069*M' ≤ wt (396675*M').properDivisors := by
        have h1 := sig_ge 396675 M' M'pos (by norm_num)
        have h2 := Nat.mul_le_mul_right M' (show 348069 + 396675 ≤ sig 396675 by rw [sig_41_43])
        rw [add_mul] at h2
        have h3 : sig (396675*M') = wt (396675*M').properDivisors + 396675*M' := sig_eq _
        omega
      have initM : 43 * M + 2 * 37 ≤ wt z := by
        have hunion : (396675*M').properDivisors ∪ smallU.image (· * M) ⊆ z := Finset.union_subset pd_sub img_sub
        have wle : wt ((396675*M').properDivisors ∪ smallU.image (· * M)) ≤ wt z := sum_le_sum_of_subset hunion
        rw [show wt ((396675*M').properDivisors ∪ smallU.image (· * M)) = wt (396675*M').properDivisors + wt (smallU.image (· * M)) from Finset.sum_union disj, wt_img] at wle
        have h1 := Nat.mul_le_mul_right M' (show 10 * 23199 + 2*37 ≤ 348069 by norm_num)
        have h2 := Nat.mul_le_mul_left (2*37) (show 1 ≤ M' from M'pos)
        rw [add_mul] at h1; rw [mul_one] at h2
        have h3 : 10 * r ≤ 10 * 23199 := Nat.mul_le_mul_left 10 hrMax
        have h4 := Nat.mul_le_mul_right M' h3
        have h5 : 43 * M = 43 * (r * M') := by rw [hM_eq]; ring
        have h6 : 33 * M = 33 * (r * M') := by rw [hM_eq]; ring
        have h7 : 10 * r * M' = 10 * (r * M') := by ring
        omega
      exact chain hclosed (dvd_refl M) Mpos Mpos initM chain_41_43 cert_41_43
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 55) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (396675 * M) s := by
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes Rp Sp).mpr (by omega)
    rw [show 396675*M = 9*25*41*43 * (5^a'*41^b'*43^c'*p^d*q^e*t^f*r^g) by simp only [hM, hM']]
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
  have oddm : Odd (396675 * M) :=
    Odd.mul (by decide) (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow (by decide))) (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT)) (Odd.pow oR))
  have oddN : Odd (396675 * M * s^h) := Odd.mul oddm (Odd.pow oS)
  have sb : ∀ x ∈ start41, x ∣ 396675 ∧ x < 396675 := by decide
  have wi : 43 + 2*37 ≤ wt start41 := by decide
  have small : ∀ E : ℕ, 0 < E → E < 37 → 2*(396675*M*s^h)+E = sig (396675*M*s^h) → hits start41 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36
    · exfalso
      have hR4 : Rest 4 47 (p^d*q^e*t^f*r^g*s^h) := by
        have : p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) := by ring
        rw [this]
        exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp (by omega) hh))))
      have en' : 9*5^(2+a')*41^(1+b')*43^(1+c') * (p^d*q^e*t^f*r^g*s^h) = 396675*M*s^h := by
        simp only [hM, hM']; ring
      have Rge : 47^5 ≤ p^d*q^e*t^f*r^g*s^h := rest_ge 4 47 _ hR4
      have p1_ : 41 ≤ 41^(1+b') := Nat.le_self_pow (by omega) 41
      have p2_ : 43 ≤ 43^(1+c') := Nat.le_self_pow (by omega) 43
      have bx : 9*41*43*47^5*5^(2+a') < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')) p1_) p2_) Rge
        calc 9*41*43*47^5*5^(2+a') = 9*5^(2+a')*41*43*47^5 := by ring
          _ ≤ 9*5^(2+a')*41^(1+b')*43^(1+c')*(p^d*q^e*t^f*r^g*s^h) := this
          _ < 10^21 := en' ▸ en ▸ top
      have by_ : 9*5^(2+a')*43*47^5*41^(1+b') < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')*41^(1+b')) p2_) Rge
        calc 9*5^(2+a')*43*47^5*41^(1+b') = 9*5^(2+a')*41^(1+b')*43*47^5 := by ring
          _ ≤ 9*5^(2+a')*41^(1+b')*43^(1+c')*(p^d*q^e*t^f*r^g*s^h) := this
          _ < 10^21 := en' ▸ en ▸ top
      have bz : 9*5^(2+a')*41^(1+b')*47^5*43^(1+c') < 10^21 := by
        have := Nat.mul_le_mul_left (9*5^(2+a')*41^(1+b')*43^(1+c')) Rge
        calc 9*5^(2+a')*41^(1+b')*47^5*43^(1+c') = 9*5^(2+a')*41^(1+b')*43^(1+c')*47^5 := by ring
          _ ≤ 9*5^(2+a')*41^(1+b')*43^(1+c')*(p^d*q^e*t^f*r^g*s^h) := this
          _ < 10^21 := en' ▸ en ▸ top
      have h1k : ∀ F1 S1 F2 S2 F3 S3, F1 = 9*5^(2+a') → S1 = 13*geo 5 (2+a') →
          F2 = F1*41^(1+b') → S2 = S1*geo 41 (1+b') →
          F3 = F2*43^(1+c') → S3 = S2*geo 43 (1+c') →
          (!okm1_2 41 43 S3 || srchG 47 2180460221945005 (okm1_2 41 43) (leaf5 (10^21)) (10^21) 4 F3 S3 47) = true := by
        rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        exact eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 2 tup1_41_43_ok a' bx) b' by_) c' bz
      have h36k : ∀ F1 S1 F2 S2 F3 S3, F1 = 9*5^(2+a') → S1 = 13*geo 5 (2+a') →
          F2 = F1*41^(1+b') → S2 = S1*geo 41 (1+b') →
          F3 = F2*43^(1+c') → S3 = S2*geo 43 (1+c') →
          (!okm36_2 41 43 S3 || srchG 47 2180460221945005 (okm36_2 41 43) (leaf36 (10^21)) (10^21) 4 F3 S3 47) = true := by
        rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        exact eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 2 tup36_41_43_ok a' bx) b' by_) c' bz
      exact excl_2_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM47 h1k h36k (by rcases hE with h|h|h|h|h <;> simp [h]) (en' ▸ oddN) hR4 (en' ▸ en ▸ top) (en' ▸ heq.symm) (en' ▸ en ▸ defi)
    · exact small_hits41 E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := 396675) (K := 43) (L := 37) (S := 348069)
    Sp cop hh (by omega) Mpos oddm (by norm_num) (by rw [sig_41_43])
    (by norm_num) (by norm_num) big getFull start41 sb init41 wi small hw hdef


private def ch_41_47 : List ℕ := [1,3,5,9,15,25,41,45,47,75,123,141,205,225,235,369,423,615,705,1025,1175,1845,1927,2115,3075,3525,5781,9225,9635,10575,17343,28905,48175,86715,144525]
private lemma ct_41_47 : testChain 433575 45 37 378873 0 0 ch_41_47 = true := by decide +kernel
private lemma sg_41_47 : sig 433575 = 812448 := by
  change sig (9*25*41*47) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*41) 47), sig_mul (by decide : Nat.Coprime (9*25) 41),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47)]
private def t1_41_47 : Bool :=
  eLoop (10^21) (9*41*47*53^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*47*53^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*53^5) 47 F2 S2 (fun F3 S3 =>
        !okm1_2 41 47 S3 || srchG 53 102481630431415235 (okm1_2 41 47) (leaf5 (10^21)) (10^21) 4 F3 S3 53) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_41_47_ok : t1_41_47 = true := by decide +kernel
private def t36_41_47 : Bool :=
  eLoop (10^21) (9*41*47*53^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*47*53^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*53^5) 47 F2 S2 (fun F3 S3 =>
        !okm36_2 41 47 S3 || srchG 53 102481630431415235 (okm36_2 41 47) (leaf36 (10^21)) (10^21) 4 F3 S3 53) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_41_47_ok : t36_41_47 = true := by decide +kernel


private def ch_41_53 : List ℕ := [1,3,5,9,15,25,41,45,53,75,123,159,205,225,265,369,477,615,795,1025,1325,1845,2173,2385,3075,3975,6519,9225,10865,11925,19557,32595,54325,97785,162975]
private lemma ct_41_53 : testChain 488925 45 37 425079 0 0 ch_41_53 = true := by decide +kernel
private lemma sg_41_53 : sig 488925 = 914004 := by
  change sig (9*25*41*53) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*41) 53), sig_mul (by decide : Nat.Coprime (9*25) 41),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 53)]
private def t1_41_53 : Bool :=
  eLoop (10^21) (9*41*53*59^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*53*59^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59^5) 53 F2 S2 (fun F3 S3 =>
        !okm1_2 41 53 S3 || srchG 59 5431526412865007455 (okm1_2 41 53) (leaf5 (10^21)) (10^21) 4 F3 S3 59) 40 (53^1) (geo 53 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_41_53_ok : t1_41_53 = true := by decide +kernel
private def t36_41_53 : Bool :=
  eLoop (10^21) (9*41*53*59^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*53*59^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59^5) 53 F2 S2 (fun F3 S3 =>
        !okm36_2 41 53 S3 || srchG 59 5431526412865007455 (okm36_2 41 53) (leaf36 (10^21)) (10^21) 4 F3 S3 59) 40 (53^1) (geo 53 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_41_53_ok : t36_41_53 = true := by decide +kernel


private def ch_41_59 : List ℕ := [1,3,5,9,15,25,41,45,59,75,123,177,205,225,295,369,531,615,885,1025,1475,1845,2419,2655,3075,4425,7257,9225,12095,13275,21771,36285,60475,108855,181425]
private lemma ct_41_59 : testChain 544275 45 37 471285 0 0 ch_41_59 = true := by decide +kernel
private lemma sg_41_59 : sig 544275 = 1015560 := by
  change sig (9*25*41*59) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*41) 59), sig_mul (by decide : Nat.Coprime (9*25) 41),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 59)]
private def t1_41_59 : Bool :=
  eLoop (10^21) (9*41*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm1_2 41 59 S3 || srchG 61 320460058359035439845 (okm1_2 41 59) (leaf5 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_41_59_ok : t1_41_59 = true := by decide +kernel
private def t36_41_59 : Bool :=
  eLoop (10^21) (9*41*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm36_2 41 59 S3 || srchG 61 320460058359035439845 (okm36_2 41 59) (leaf36 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_41_59_ok : t36_41_59 = true := by decide +kernel


private def ch_41_61 : List ℕ := [1,3,5,9,15,25,41,45,61,75,123,183,205,225,305,369,549,615,915,1025,1525,1845,2501,2745,3075,4575,7503,9225,12505,13725,22509,37515,62525,112545,187575]
private lemma ct_41_61 : testChain 562725 45 37 486687 0 0 ch_41_61 = true := by decide +kernel
private lemma sg_41_61 : sig 562725 = 1049412 := by
  change sig (9*25*41*61) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*41) 61), sig_mul (by decide : Nat.Coprime (9*25) 41),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 61)]
private def t1_41_61 : Bool :=
  eLoop (10^21) (9*41*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm1_2 41 61 S3 || srchG 67 19548063559901161830545 (okm1_2 41 61) (leaf5 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_41_61_ok : t1_41_61 = true := by decide +kernel
private def t36_41_61 : Bool :=
  eLoop (10^21) (9*41*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm36_2 41 61 S3 || srchG 67 19548063559901161830545 (okm36_2 41 61) (leaf36 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_41_61_ok : t36_41_61 = true := by decide +kernel


private def ch_41_67 : List ℕ := [1,3,5,9,15,25,41,45,67,75,123,201,205,225,335,369,603,615,1005,1025,1675,1845,2747,3015,3075,5025,8241,9225,13735,15075,24723,41205,68675,123615,206025]
private lemma ct_41_67 : testChain 618075 45 37 532893 0 0 ch_41_67 = true := by decide +kernel
private lemma sg_41_67 : sig 618075 = 1150968 := by
  change sig (9*25*41*67) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*41) 67), sig_mul (by decide : Nat.Coprime (9*25) 41),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 67)]
private def t1_41_67 : Bool :=
  eLoop (10^21) (9*41*67*71^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*67*71^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*71^5) 67 F2 S2 (fun F3 S3 =>
        !okm1_2 41 67 S3 || srchG 71 1309720258513377842646515 (okm1_2 41 67) (leaf5 (10^21)) (10^21) 4 F3 S3 71) 40 (67^1) (geo 67 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_41_67_ok : t1_41_67 = true := by decide +kernel
private def t36_41_67 : Bool :=
  eLoop (10^21) (9*41*67*71^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*67*71^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*71^5) 67 F2 S2 (fun F3 S3 =>
        !okm36_2 41 67 S3 || srchG 71 1309720258513377842646515 (okm36_2 41 67) (leaf36 (10^21)) (10^21) 4 F3 S3 71) 40 (67^1) (geo 67 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_41_67_ok : t36_41_67 = true := by decide +kernel


private def ch_43_47 : List ℕ := [1,3,5,9,15,25,43,45,47,75,129,141,215,225,235,387,423,645,705,1075,1175,1935,2021,2115,3225,3525,6063,9675,10105,10575,18189,30315,50525,90945,151575]
private lemma ct_43_47 : testChain 454725 45 37 396411 0 0 ch_43_47 = true := by decide +kernel
private lemma sg_43_47 : sig 454725 = 851136 := by
  change sig (9*25*43*47) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*43) 47), sig_mul (by decide : Nat.Coprime (9*25) 43),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 43), sig_prime (by norm_num : Nat.Prime 47)]
private def t1_43_47 : Bool :=
  eLoop (10^21) (9*43*47*53^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*47*53^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*53^5) 47 F2 S2 (fun F3 S3 =>
        !okm1_2 43 47 S3 || srchG 53 102481630431415235 (okm1_2 43 47) (leaf5 (10^21)) (10^21) 4 F3 S3 53) 40 (47^1) (geo 47 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_47_ok : t1_43_47 = true := by decide +kernel
private def t36_43_47 : Bool :=
  eLoop (10^21) (9*43*47*53^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*47*53^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*53^5) 47 F2 S2 (fun F3 S3 =>
        !okm36_2 43 47 S3 || srchG 53 102481630431415235 (okm36_2 43 47) (leaf36 (10^21)) (10^21) 4 F3 S3 53) 40 (47^1) (geo 47 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_43_47_ok : t36_43_47 = true := by decide +kernel


private def ch_43_53 : List ℕ := [1,3,5,9,15,25,43,45,53,75,129,159,215,225,265,387,477,645,795,1075,1325,1935,2279,2385,3225,3975,6837,9675,11395,11925,20511,34185,56975,102555,170925]
private lemma ct_43_53 : testChain 512775 45 37 444753 0 0 ch_43_53 = true := by decide +kernel
private lemma sg_43_53 : sig 512775 = 957528 := by
  change sig (9*25*43*53) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*43) 53), sig_mul (by decide : Nat.Coprime (9*25) 43),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 43), sig_prime (by norm_num : Nat.Prime 53)]
private def t1_43_53 : Bool :=
  eLoop (10^21) (9*43*53*59^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*53*59^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59^5) 53 F2 S2 (fun F3 S3 =>
        !okm1_2 43 53 S3 || srchG 59 5431526412865007455 (okm1_2 43 53) (leaf5 (10^21)) (10^21) 4 F3 S3 59) 40 (53^1) (geo 53 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_53_ok : t1_43_53 = true := by decide +kernel
private def t36_43_53 : Bool :=
  eLoop (10^21) (9*43*53*59^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*53*59^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59^5) 53 F2 S2 (fun F3 S3 =>
        !okm36_2 43 53 S3 || srchG 59 5431526412865007455 (okm36_2 43 53) (leaf36 (10^21)) (10^21) 4 F3 S3 59) 40 (53^1) (geo 53 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_43_53_ok : t36_43_53 = true := by decide +kernel


private def ch_43_59 : List ℕ := [1,3,5,9,15,25,43,45,59,75,129,177,215,225,295,387,531,645,885,1075,1475,1935,2537,2655,3225,4425,7611,9675,12685,13275,22833,38055,63425,114165,190275]
private lemma ct_43_59 : testChain 570825 45 37 493095 0 0 ch_43_59 = true := by decide +kernel
private lemma sg_43_59 : sig 570825 = 1063920 := by
  change sig (9*25*43*59) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*43) 59), sig_mul (by decide : Nat.Coprime (9*25) 43),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 43), sig_prime (by norm_num : Nat.Prime 59)]
private def t1_43_59 : Bool :=
  eLoop (10^21) (9*43*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm1_2 43 59 S3 || srchG 61 320460058359035439845 (okm1_2 43 59) (leaf5 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_59_ok : t1_43_59 = true := by decide +kernel
private def t36_43_59 : Bool :=
  eLoop (10^21) (9*43*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm36_2 43 59 S3 || srchG 61 320460058359035439845 (okm36_2 43 59) (leaf36 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_43_59_ok : t36_43_59 = true := by decide +kernel


private def ch_43_61 : List ℕ := [1,3,5,9,15,25,43,45,61,75,129,183,215,225,305,387,549,645,915,1075,1525,1935,2623,2745,3225,4575,7869,9675,13115,13725,23607,39345,65575,118035,196725]
private lemma ct_43_61 : testChain 590175 45 37 509209 0 0 ch_43_61 = true := by decide +kernel
private lemma sg_43_61 : sig 590175 = 1099384 := by
  change sig (9*25*43*61) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*43) 61), sig_mul (by decide : Nat.Coprime (9*25) 43),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 43), sig_prime (by norm_num : Nat.Prime 61)]
private def t1_43_61 : Bool :=
  eLoop (10^21) (9*43*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm1_2 43 61 S3 || srchG 67 19548063559901161830545 (okm1_2 43 61) (leaf5 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_61_ok : t1_43_61 = true := by decide +kernel
private def t36_43_61 : Bool :=
  eLoop (10^21) (9*43*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm36_2 43 61 S3 || srchG 67 19548063559901161830545 (okm36_2 43 61) (leaf36 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_43_61_ok : t36_43_61 = true := by decide +kernel


private def ch_43_67 : List ℕ := [1,3,5,9,15,25,43,45,67,75,129,201,215,225,335,387,603,645,1005,1075,1675,1935,2881,3015,3225,5025,8643,9675,14405,15075,25929,43215,72025,129645,216075]
private lemma ct_43_67 : testChain 648225 45 37 557551 0 0 ch_43_67 = true := by decide +kernel
private lemma sg_43_67 : sig 648225 = 1205776 := by
  change sig (9*25*43*67) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*43) 67), sig_mul (by decide : Nat.Coprime (9*25) 43),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 43), sig_prime (by norm_num : Nat.Prime 67)]
private def t1_43_67 : Bool :=
  eLoop (10^21) (9*43*67*71^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*67*71^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*71^5) 67 F2 S2 (fun F3 S3 =>
        !okm1_2 43 67 S3 || srchG 71 1309720258513377842646515 (okm1_2 43 67) (leaf5 (10^21)) (10^21) 4 F3 S3 71) 40 (67^1) (geo 67 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_67_ok : t1_43_67 = true := by decide +kernel
private def t36_43_67 : Bool :=
  eLoop (10^21) (9*43*67*71^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*67*71^5) 43 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*71^5) 67 F2 S2 (fun F3 S3 =>
        !okm36_2 43 67 S3 || srchG 71 1309720258513377842646515 (okm36_2 43 67) (leaf36 (10^21)) (10^21) 4 F3 S3 71) 40 (67^1) (geo 67 1))
      40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_43_67_ok : t36_43_67 = true := by decide +kernel


private def ch_47_53 : List ℕ := [1,3,5,9,15,25,45,47,53,75,141,159,225,235,265,423,477,705,795,1175,1325,2115,2385,2491,3525,3975,7473,10575,11925,12455,22419,37365,62275,112095,186825]
private lemma ct_47_53 : testChain 560475 53 37 484101 0 0 ch_47_53 = true := by decide +kernel
private lemma sg_47_53 : sig 560475 = 1044576 := by
  change sig (9*25*47*53) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*47) 53), sig_mul (by decide : Nat.Coprime (9*25) 47),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 47), sig_prime (by norm_num : Nat.Prime 53)]
private def t1_47_53 : Bool :=
  eLoop (10^21) (9*47*53*59^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*53*59^5) 47 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59^5) 53 F2 S2 (fun F3 S3 =>
        !okm1_2 47 53 S3 || srchG 59 5431526412865007455 (okm1_2 47 53) (leaf5 (10^21)) (10^21) 4 F3 S3 59) 40 (53^1) (geo 53 1))
      40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_47_53_ok : t1_47_53 = true := by decide +kernel
private def t36_47_53 : Bool :=
  eLoop (10^21) (9*47*53*59^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*53*59^5) 47 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59^5) 53 F2 S2 (fun F3 S3 =>
        !okm36_2 47 53 S3 || srchG 59 5431526412865007455 (okm36_2 47 53) (leaf36 (10^21)) (10^21) 4 F3 S3 59) 40 (53^1) (geo 53 1))
      40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_47_53_ok : t36_47_53 = true := by decide +kernel


private def ch_47_59 : List ℕ := [1,3,5,9,15,25,45,47,59,75,141,177,225,235,295,423,531,705,885,1175,1475,2115,2655,2773,3525,4425,8319,10575,13275,13865,24957,41595,69325,124785,207975]
private lemma ct_47_59 : testChain 623925 53 37 536715 0 0 ch_47_59 = true := by decide +kernel
private lemma sg_47_59 : sig 623925 = 1160640 := by
  change sig (9*25*47*59) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*47) 59), sig_mul (by decide : Nat.Coprime (9*25) 47),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 47), sig_prime (by norm_num : Nat.Prime 59)]
private def t1_47_59 : Bool :=
  eLoop (10^21) (9*47*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 47 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm1_2 47 59 S3 || srchG 61 320460058359035439845 (okm1_2 47 59) (leaf5 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_47_59_ok : t1_47_59 = true := by decide +kernel
private def t36_47_59 : Bool :=
  eLoop (10^21) (9*47*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 47 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm36_2 47 59 S3 || srchG 61 320460058359035439845 (okm36_2 47 59) (leaf36 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_47_59_ok : t36_47_59 = true := by decide +kernel


private def ch_47_61 : List ℕ := [1,3,5,9,15,25,45,47,61,75,141,183,225,235,305,423,549,705,915,1175,1525,2115,2745,2867,3525,4575,8601,10575,13725,14335,25803,43005,71675,129015,215025]
private lemma ct_47_61 : testChain 645075 61 37 554253 0 0 ch_47_61 = true := by decide +kernel
private lemma sg_47_61 : sig 645075 = 1199328 := by
  change sig (9*25*47*61) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*47) 61), sig_mul (by decide : Nat.Coprime (9*25) 47),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 47), sig_prime (by norm_num : Nat.Prime 61)]
private def t1_47_61 : Bool :=
  eLoop (10^21) (9*47*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 47 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm1_2 47 61 S3 || srchG 67 19548063559901161830545 (okm1_2 47 61) (leaf5 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_47_61_ok : t1_47_61 = true := by decide +kernel
private def t36_47_61 : Bool :=
  eLoop (10^21) (9*47*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 47 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm36_2 47 61 S3 || srchG 67 19548063559901161830545 (okm36_2 47 61) (leaf36 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_47_61_ok : t36_47_61 = true := by decide +kernel


private def ch_53_59 : List ℕ := [1,3,5,9,15,25,45,53,59,75,159,177,225,265,295,477,531,795,885,1325,1475,2385,2655,3127,3975,4425,9381,11925,13275,15635,28143,46905,78175,140715,234525]
private lemma ct_53_59 : testChain 703575 53 48 602145 0 0 ch_53_59 = true := by decide +kernel
private lemma sg_53_59 : sig 703575 = 1305720 := by
  change sig (9*25*53*59) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*53) 59), sig_mul (by decide : Nat.Coprime (9*25) 53),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 53), sig_prime (by norm_num : Nat.Prime 59)]
private def t1_53_59 : Bool :=
  eLoop (10^21) (9*53*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 53 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm1_2 53 59 S3 || srchG 61 320460058359035439845 (okm1_2 53 59) (leaf5 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (53^1) (geo 53 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_53_59_ok : t1_53_59 = true := by decide +kernel
private def t36_53_59 : Bool :=
  eLoop (10^21) (9*53*59*61^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*59*61^5) 53 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61^5) 59 F2 S2 (fun F3 S3 =>
        !okm36_2 53 59 S3 || srchG 61 320460058359035439845 (okm36_2 53 59) (leaf36 (10^21)) (10^21) 4 F3 S3 61) 40 (59^1) (geo 59 1))
      40 (53^1) (geo 53 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_53_59_ok : t36_53_59 = true := by decide +kernel


private def ch_53_61 : List ℕ := [1,3,5,9,15,25,45,53,61,75,159,183,225,265,305,477,549,795,915,1325,1525,2385,2745,3233,3975,4575,9699,11925,13725,16165,29097,48495,80825,145485,242475]
private lemma ct_53_61 : testChain 727425 61 48 621819 0 0 ch_53_61 = true := by decide +kernel
private lemma sg_53_61 : sig 727425 = 1349244 := by
  change sig (9*25*53*61) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*53) 61), sig_mul (by decide : Nat.Coprime (9*25) 53),
    sig_mul (by decide : Nat.Coprime 9 25), sig9, sig25, sig_prime (by norm_num : Nat.Prime 53), sig_prime (by norm_num : Nat.Prime 61)]
private def t1_53_61 : Bool :=
  eLoop (10^21) (9*53*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 53 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm1_2 53 61 S3 || srchG 67 19548063559901161830545 (okm1_2 53 61) (leaf5 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (53^1) (geo 53 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_53_61_ok : t1_53_61 = true := by decide +kernel
private def t36_53_61 : Bool :=
  eLoop (10^21) (9*53*61*67^5) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*61*67^5) 53 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67^5) 61 F2 S2 (fun F3 S3 =>
        !okm36_2 53 61 S3 || srchG 67 19548063559901161830545 (okm36_2 53 61) (leaf36 (10^21)) (10^21) 4 F3 S3 67) 40 (61^1) (geo 61 1))
      40 (53^1) (geo 53 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_53_61_ok : t36_53_61 = true := by decide +kernel


set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, he3, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p5, e5⟩, _, ⟨_, rfl, he5, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain rfl := List.forall₂_nil_left_iff.mp hs2
  obtain ⟨⟨p1, e1⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p2, e2⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p3', e3'⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p4, e4⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨p5', e5'⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨p6, e6⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain ⟨⟨s, hs_exp⟩, _, rfl, hl7⟩ := List.length_eq_succ_iff.mp hl6
  obtain rfl := List.length_eq_zero_iff.mp hl7
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp1_39, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
    hp4_lo, _, P4, oP4, he4, hp5_lo, _, P5, oP5, he5', hp6_lo, _, P6, oP6, he6, hs_lo, _, Sp, oS, hhs, _⟩
  have eq0 : 2 = e3 := g0 rfl
  subst e3
  intro n top hw hdef
  have en : n = 9*5^e5*p1^e1*p2^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp := by simp [n]; ring
  have hp1_41 : 41 ≤ p1 := by
    by_contra hlt; have : p1 = 39 := by rcases oP1 with ⟨k, rfl⟩; omega
    subst this; exact (by decide : ¬ Nat.Prime 39) P1
  have hp1_le : p1 ≤ 58 := by
    by_contra hgt; push Not at hgt
    have hq2 : 61 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hq3 : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hq4 : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hq5 : 73 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    have hq6 : 79 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> first | exact absurd P6 (by decide) | omega
    have hq7 : 83 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    have := sig_ratio_7 (a1:=59) (a2:=61) (a3:=67) (a4:=71) (a5:=73) (a6:=79) (a7:=83)
      P1 P2 P3 P4 P5 P6 Sp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgt hq2 hq3 hq4 hq5 hq6 hq7 (by omega) (by norm_num)
      (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
    dsimp only at this; rw [← en] at this
    have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
  have hp1_cases : p1 = 41 ∨ p1 = 43 ∨ p1 = 47 ∨ p1 = 53 := by
    have : p1 ∈ [41,43,47,53] := by
      interval_cases p1 <;> first | decide | (exfalso; revert P1; decide)
    simpa using this
  rcases hp1_cases with rfl | rfl | rfl | rfl
  · have hp2_le : p2 ≤ 70 := by
      by_contra hgt; push Not at hgt
      have hp3g : 73 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      have hp4g : 79 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
      have hp5g : 83 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
      have hp6g : 89 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> first | exact absurd P6 (by decide) | omega
      have hsg : 97 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
      have := sig_ratio_7 (a1:=41) (a2:=71) (a3:=73) (a4:=79) (a5:=83) (a6:=89) (a7:=97)
        (by norm_num) P2 P3 P4 P5 P6 Sp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hgt hp3g hp4g hp5g hp6g hsg (by norm_num) (by norm_num)
        (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
      dsimp only at this; rw [← en] at this
      have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
    have hp2_cases : p2 = 43 ∨ p2 = 47 ∨ p2 = 53 ∨ p2 = 59 ∨ p2 = 61 ∨ p2 = 67 := by
      have : p2 ∈ [43,47,53,59,61,67] := by
        interval_cases p2 <;> first | decide | (exfalso; revert P2; decide)
      simpa using this
    rcases hp2_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [en] at top hw hdef
      have hp3_47 : 47 ≤ p3' := by
        by_contra hlt; have : p3' = 45 := by rcases oP3 with ⟨k, rfl⟩; omega
        subst this; exact (by decide : ¬ Nat.Prime 45) P3
      exact box_41_43 e5 e1 e2 e3' e4 e5' e6 hs_exp p3' p4 p5' p6 s P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS
        hp3_47 hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 53 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=41) (p2:=47) (pMin:=53) (K:=45) (L:=37) (S:=378873) (W:=8417)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM53
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_41_47 ct_41_47 (by rw [sg_41_47]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 378873*9803145 ≤ 378873*M := Nat.mul_le_mul_left _ hM
          have k2 : 100382350149 ≤ s := by omega
          have k3 : 433575*9803145*100382350149 ≤ 433575*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 59 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 61 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=41) (a2:=47) (a3:=53) (a4:=59) (a5:=61) (a6:=8418) (a7:=8420)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*41^e1*47^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*41^e1*47^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*41^e1*47^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start41 (by decide) init41 (by decide) (fun E h0 h1 hE => small_hits41 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_41_47_ok t36_41_47_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 59 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=41) (p2:=53) (pMin:=59) (K:=45) (L:=37) (S:=425079) (W:=9444)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM59
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_41_53 ct_41_53 (by rw [sg_41_53]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 425079*14737905 ≤ 425079*M := Nat.mul_le_mul_left _ hM
          have k2 : 169318214039 ≤ s := by omega
          have k3 : 488925*14737905*169318214039 ≤ 488925*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 61 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 67 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=41) (a2:=53) (a3:=59) (a4:=61) (a5:=67) (a6:=9445) (a7:=9447)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*41^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*41^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*41^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start41 (by decide) init41 (by decide) (fun E h0 h1 hE => small_hits41 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_41_53_ok t36_41_53_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=41) (p2:=59) (pMin:=61) (K:=45) (L:=37) (S:=471285) (W:=10471)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM61
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_41_59 ct_41_59 (by rw [sg_41_59]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 471285*16736265 ≤ 471285*M := Nat.mul_le_mul_left _ hM
          have k2 : 213177044607 ≤ s := by omega
          have k3 : 544275*16736265*213177044607 ≤ 544275*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 71 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=41) (a2:=59) (a3:=61) (a4:=67) (a5:=71) (a6:=10472) (a7:=10474)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*41^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*41^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*41^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start41 (by decide) init41 (by decide) (fun E h0 h1 hE => small_hits41 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_41_59_ok t36_41_59_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=41) (p2:=61) (pMin:=67) (K:=45) (L:=37) (S:=486687) (W:=10813)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM67
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_41_61 ct_41_61 (by rw [sg_41_61]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 486687*23961009 ≤ 486687*M := Nat.mul_le_mul_left _ hM
          have k2 : 315175988841 ≤ s := by omega
          have k3 : 562725*23961009*315175988841 ≤ 562725*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 73 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=41) (a2:=61) (a3:=67) (a4:=71) (a5:=73) (a6:=10814) (a7:=10816)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*41^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*41^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*41^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start41 (by decide) init41 (by decide) (fun E h0 h1 hE => small_hits41 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_41_61_ok t36_41_61_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=41) (p2:=67) (pMin:=71) (K:=45) (L:=37) (S:=532893) (W:=11840)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM71
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_41_67 ct_41_67 (by rw [sg_41_67]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 532893*29931825 ≤ 532893*M := Nat.mul_le_mul_left _ hM
          have k2 : 431093514045 ≤ s := by omega
          have k3 : 618075*29931825*431093514045 ≤ 618075*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 79 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=41) (a2:=67) (a3:=71) (a4:=73) (a5:=79) (a6:=11841) (a7:=11843)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*41^e1*67^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*41^e1*67^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*41^e1*67^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start41 (by decide) init41 (by decide) (fun E h0 h1 hE => small_hits41 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_41_67_ok t36_41_67_ok top hw hdef
  · have hp2_le : p2 ≤ 70 := by
      by_contra hgt; push Not at hgt
      have hp3g : 73 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      have hp4g : 79 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
      have hp5g : 83 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
      have hp6g : 89 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> first | exact absurd P6 (by decide) | omega
      have hsg : 97 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
      have := sig_ratio_7 (a1:=43) (a2:=71) (a3:=73) (a4:=79) (a5:=83) (a6:=89) (a7:=97)
        (by norm_num) P2 P3 P4 P5 P6 Sp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hgt hp3g hp4g hp5g hp6g hsg (by norm_num) (by norm_num)
        (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
      dsimp only at this; rw [← en] at this
      have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
    have hp2_cases : p2 = 47 ∨ p2 = 53 ∨ p2 = 59 ∨ p2 = 61 ∨ p2 = 67 := by
      have : p2 ∈ [47,53,59,61,67] := by
        interval_cases p2 <;> first | decide | (exfalso; revert P2; decide)
      simpa using this
    rcases hp2_cases with rfl | rfl | rfl | rfl | rfl
    · rw [en] at top hw hdef
      have hp3_lo' : 53 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=43) (p2:=47) (pMin:=53) (K:=45) (L:=37) (S:=396411) (W:=8807)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM53
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_43_47 ct_43_47 (by rw [sg_43_47]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 396411*9803145 ≤ 396411*M := Nat.mul_le_mul_left _ hM
          have k2 : 105029040879 ≤ s := by omega
          have k3 : 454725*9803145*105029040879 ≤ 454725*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 59 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 61 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=43) (a2:=47) (a3:=53) (a4:=59) (a5:=61) (a6:=8808) (a7:=8810)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*43^e1*47^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*43^e1*47^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*43^e1*47^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start43 (by decide) init43 (by decide) (fun E h0 h1 hE => small_hits43 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_43_47_ok t36_43_47_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 59 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=43) (p2:=53) (pMin:=59) (K:=45) (L:=37) (S:=444753) (W:=9881)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM59
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_43_53 ct_43_53 (by rw [sg_43_53]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 444753*14737905 ≤ 444753*M := Nat.mul_le_mul_left _ hM
          have k2 : 177154796281 ≤ s := by omega
          have k3 : 512775*14737905*177154796281 ≤ 512775*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 61 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 67 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=43) (a2:=53) (a3:=59) (a4:=61) (a5:=67) (a6:=9882) (a7:=9884)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*43^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*43^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*43^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start43 (by decide) init43 (by decide) (fun E h0 h1 hE => small_hits43 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_43_53_ok t36_43_53_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=43) (p2:=59) (pMin:=61) (K:=45) (L:=37) (S:=493095) (W:=10956)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM61
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_43_59 ct_43_59 (by rw [sg_43_59]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 493095*16736265 ≤ 493095*M := Nat.mul_le_mul_left _ hM
          have k2 : 223042394328 ≤ s := by omega
          have k3 : 570825*16736265*223042394328 ≤ 570825*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 71 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=43) (a2:=59) (a3:=61) (a4:=67) (a5:=71) (a6:=10957) (a7:=10959)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*43^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*43^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*43^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start43 (by decide) init43 (by decide) (fun E h0 h1 hE => small_hits43 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_43_59_ok t36_43_59_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=43) (p2:=61) (pMin:=67) (K:=45) (L:=37) (S:=509209) (W:=11314)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM67
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_43_61 ct_43_61 (by rw [sg_43_61]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 509209*23961009 ≤ 509209*M := Nat.mul_le_mul_left _ hM
          have k2 : 329761119779 ≤ s := by omega
          have k3 : 590175*23961009*329761119779 ≤ 590175*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 73 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=43) (a2:=61) (a3:=67) (a4:=71) (a5:=73) (a6:=11315) (a7:=11317)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*43^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*43^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*43^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start43 (by decide) init43 (by decide) (fun E h0 h1 hE => small_hits43 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_43_61_ok t36_43_61_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=43) (p2:=67) (pMin:=71) (K:=45) (L:=37) (S:=557551) (W:=12388)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM71
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_43_67 ct_43_67 (by rw [sg_43_67]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 557551*29931825 ≤ 557551*M := Nat.mul_le_mul_left _ hM
          have k2 : 451041052987 ≤ s := by omega
          have k3 : 648225*29931825*451041052987 ≤ 648225*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 79 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=43) (a2:=67) (a3:=71) (a4:=73) (a5:=79) (a6:=12389) (a7:=12391)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*43^e1*67^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*43^e1*67^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*43^e1*67^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start43 (by decide) init43 (by decide) (fun E h0 h1 hE => small_hits43 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_43_67_ok t36_43_67_ok top hw hdef
  · have hp2_le : p2 ≤ 66 := by
      by_contra hgt; push Not at hgt
      have hp3g : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
      have hp5g : 79 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
      have hp6g : 83 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> first | exact absurd P6 (by decide) | omega
      have hsg : 89 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
      have := sig_ratio_7 (a1:=47) (a2:=67) (a3:=71) (a4:=73) (a5:=79) (a6:=83) (a7:=89)
        (by norm_num) P2 P3 P4 P5 P6 Sp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hgt hp3g hp4g hp5g hp6g hsg (by norm_num) (by norm_num)
        (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
      dsimp only at this; rw [← en] at this
      have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
    have hp2_cases : p2 = 53 ∨ p2 = 59 ∨ p2 = 61 := by
      have : p2 ∈ [53,59,61] := by
        interval_cases p2 <;> first | decide | (exfalso; revert P2; decide)
      simpa using this
    rcases hp2_cases with rfl | rfl | rfl
    · rw [en] at top hw hdef
      have hp3_lo' : 59 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=47) (p2:=53) (pMin:=59) (K:=53) (L:=37) (S:=484101) (W:=9132)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM59
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_47_53 ct_47_53 (by rw [sg_47_53]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 484101*14737905 ≤ 484101*M := Nat.mul_le_mul_left _ hM
          have k2 : 192827960766 ≤ s := by omega
          have k3 : 560475*14737905*192827960766 ≤ 560475*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 61 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 67 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=47) (a2:=53) (a3:=59) (a4:=61) (a5:=67) (a6:=9133) (a7:=9135)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*47^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*47^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*47^e1*53^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start47 (by decide) init47 (by decide) (fun E h0 h1 hE => small_hits47 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_47_53_ok t36_47_53_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=47) (p2:=59) (pMin:=61) (K:=53) (L:=37) (S:=536715) (W:=10125)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM61
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_47_59 ct_47_59 (by rw [sg_47_59]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 536715*16736265 ≤ 536715*M := Nat.mul_le_mul_left _ hM
          have k2 : 242773093768 ≤ s := by omega
          have k3 : 623925*16736265*242773093768 ≤ 623925*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 71 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=47) (a2:=59) (a3:=61) (a4:=67) (a5:=71) (a6:=10126) (a7:=10128)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*47^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*47^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*47^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start47 (by decide) init47 (by decide) (fun E h0 h1 hE => small_hits47 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_47_59_ok t36_47_59_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=47) (p2:=61) (pMin:=67) (K:=61) (L:=37) (S:=554253) (W:=9084)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM67
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_47_61 ct_47_61 (by rw [sg_47_61]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 554253*23961009 ≤ 554253*M := Nat.mul_le_mul_left _ hM
          have k2 : 358931381655 ≤ s := by omega
          have k3 : 645075*23961009*358931381655 ≤ 645075*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 73 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=47) (a2:=61) (a3:=67) (a4:=71) (a5:=73) (a6:=9085) (a7:=9087)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*47^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*47^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*47^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start47 (by decide) init47 (by decide) (fun E h0 h1 hE => small_hits47 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h <;> simp [h])) t1_47_61_ok t36_47_61_ok top hw hdef
  · have hp2_le : p2 ≤ 66 := by
      by_contra hgt; push Not at hgt
      have hp3g : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
      have hp5g : 79 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
      have hp6g : 83 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> first | exact absurd P6 (by decide) | omega
      have hsg : 89 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
      have := sig_ratio_7 (a1:=53) (a2:=67) (a3:=71) (a4:=73) (a5:=79) (a6:=83) (a7:=89)
        (by norm_num) P2 P3 P4 P5 P6 Sp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hgt hp3g hp4g hp5g hp6g hsg (by norm_num) (by norm_num)
        (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
      dsimp only at this; rw [← en] at this
      have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
    have hp2_cases : p2 = 59 ∨ p2 = 61 := by
      have : p2 ∈ [59,61] := by
        interval_cases p2 <;> first | decide | (exfalso; revert P2; decide)
      simpa using this
    rcases hp2_cases with rfl | rfl
    · rw [en] at top hw hdef
      have hp3_lo' : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=53) (p2:=59) (pMin:=61) (K:=53) (L:=48) (S:=602145) (W:=11359)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM61
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_53_59 ct_53_59 (by rw [sg_53_59]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 602145*16736265 ≤ 602145*M := Nat.mul_le_mul_left _ hM
          have k2 : 209951214341 ≤ s := by omega
          have k3 : 703575*16736265*209951214341 ≤ 703575*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 71 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=53) (a2:=59) (a3:=61) (a4:=67) (a5:=71) (a6:=11360) (a7:=11362)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*53^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*53^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*53^e1*59^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start53 (by decide) init53 (by decide) (fun E h0 h1 hE => small_hits53 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h|h <;> simp [h])) t1_53_59_ok t36_53_59_ok top hw hdef
    · rw [en] at top hw hdef
      have hp3_lo' : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
      exact box_2_direct (p1:=53) (p2:=61) (pMin:=67) (K:=61) (L:=48) (S:=621819) (W:=10192)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cop_PRM67
        P3 P4 P5 P6 Sp oP3 oP4 oP5 oP6 oS hp3_lo' hp4_lo hp5_lo hp6_lo hs_lo he5 he1 he2 he3' he4 he5' he6 hhs
        ch_53_61 ct_53_61 (by rw [sg_53_61]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have k1 : 621819*23961009 ≤ 621819*M := Nat.mul_le_mul_left _ hM
          have k2 : 310404388652 ≤ s := by omega
          have k3 : 727425*23961009*310404388652 ≤ 727425*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) k2
          norm_num at k3 htop ⊢; omega)
        (fun _ hw' => by
          by_contra hgt; push Not at hgt
          have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
          have hp5g : 73 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
          have := sig_ratio_7 (a1:=53) (a2:=61) (a3:=67) (a4:=71) (a5:=73) (a6:=10193) (a7:=10195)
            (by norm_num) (by norm_num) P3 P4 P5 P6 Sp
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl hp3_lo' hp4g hp5g hgt (by omega) (by norm_num) (by norm_num)
            (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=e6) (e7:=hs_exp) (b5:=e5)
          dsimp only at this
          have h1 : 9*5^e5*53^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp <
            ∑ i ∈ (9*5^e5*53^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp).properDivisors, i := hw'.1
          have h2 := sig_eq (9*5^e5*53^e1*61^e2*p3'^e3'*p4^e4*p5'^e5'*p6^e6*s^hs_exp); omega)
        start53 (by decide) init53 (by decide) (fun E h0 h1 hE => small_hits53 E h0 h1 (by intro hh; apply hE; rcases hh with h|h|h|h|h|h <;> simp [h])) t1_53_61_ok t36_53_61_ok top hw hdef
