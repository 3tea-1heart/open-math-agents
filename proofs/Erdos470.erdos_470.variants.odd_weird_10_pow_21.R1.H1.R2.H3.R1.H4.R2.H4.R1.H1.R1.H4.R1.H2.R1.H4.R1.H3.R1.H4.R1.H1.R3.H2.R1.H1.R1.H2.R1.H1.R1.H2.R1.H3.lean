import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen/srchG/sig_ratio_7 framework for 3^2 * 5^e * 29^a * 31^b (depth-17 H3).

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
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 46 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 47*L ≤ 45*S)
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
        have m_le : B*M + 47*L ≤ 45*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (47*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 47*L)*M = B*M + 47*L*M := by ring
          have : 45*S*M = 45*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 46*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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

private def start0 : Finset ℕ := {87,75,45,31,29,25,15,9,5,3,1}
private lemma init0 : band start0 23 := by
  intro i lo hi
  change i+23 ≤ 325 at hi
  have u : i ≤ 302 := by omega
  interval_cases i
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
  · exact ⟨{5,31},by decide,by decide⟩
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
  · exact ⟨{1,3,5,9,29},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{5,15,31},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,29},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29},by decide,by decide⟩
  · exact ⟨{1,5,25,29},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29},by decide,by decide⟩
  · exact ⟨{1,9,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,25,31},by decide,by decide⟩
  · exact ⟨{3,9,25,29},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29},by decide,by decide⟩
  · exact ⟨{5,9,25,29},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29},by decide,by decide⟩
  · exact ⟨{1,15,25,29},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29},by decide,by decide⟩
  · exact ⟨{5,15,25,29},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29},by decide,by decide⟩
  · exact ⟨{5,15,25,31},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,31},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{5,9,15,25,31},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,31},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,31},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,31},by decide,by decide⟩
  · exact ⟨{1,5,25,29,31},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,31},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,31},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,31},by decide,by decide⟩
  · exact ⟨{1,9,25,29,31},by decide,by decide⟩
  · exact ⟨{5,15,31,45},by decide,by decide⟩
  · exact ⟨{3,9,25,29,31},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,31},by decide,by decide⟩
  · exact ⟨{5,9,25,29,31},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,31},by decide,by decide⟩
  · exact ⟨{1,15,25,29,31},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,31},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,31},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,31},by decide,by decide⟩
  · exact ⟨{5,15,25,29,31},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,31},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,31},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,31},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,31},by decide,by decide⟩
  · exact ⟨{3,9,25,29,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,31},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,31},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,31},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,31},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,31},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,31},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{5,15,25,31,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,31,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,31,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,31,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,31,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,31,45},by decide,by decide⟩
  · exact ⟨{1,5,25,29,31,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,9,25,29,31,45},by decide,by decide⟩
  · exact ⟨{3,9,25,29,75},by decide,by decide⟩
  · exact ⟨{3,9,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,31,45},by decide,by decide⟩
  · exact ⟨{5,9,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{5,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,31,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,31,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,31,75},by decide,by decide⟩
  · exact ⟨{1,5,25,29,31,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,31,75},by decide,by decide⟩
  · exact ⟨{5,15,31,45,75},by decide,by decide⟩
  · exact ⟨{3,9,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,31,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{5,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{3,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,31,75},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,15,25,31,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,31,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,31,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,31,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,5,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{3,9,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{5,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,31,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,31,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,31,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,5,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{5,15,31,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{5,9,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{3,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,31,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,31,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,31,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,31,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,31,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,31,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,31,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,25,29,31,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,31,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,31,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,31,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,29,31,45,75,87},by decide,by decide⟩
private lemma small_hits0 (E : ℕ) (h0 : 0 < E) (h1 : E < 23)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)) : hits start0 E := by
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

private def PL41 : List ℕ := [5,7,11,13,17,19,23,29,31,37]
private lemma cop_PRM41 (p : ℕ) (hp : p.Prime) (h : 41 ≤ p) : Nat.gcd p 1236789689135 = 1 :=
  cop_PL PL41 (by decide) (by decide) hp h
private def PL43 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41]
private lemma cop_PRM43 (p : ℕ) (hp : p.Prime) (h : 43 ≤ p) : Nat.gcd p 50708377254535 = 1 :=
  cop_PL PL43 (by decide) (by decide) hp h
private def PL47 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
private lemma cop_PRM47 (p : ℕ) (hp : p.Prime) (h : 47 ≤ p) : Nat.gcd p 2180460221945005 = 1 :=
  cop_PL PL47 (by decide) (by decide) hp h
private def PL53 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]
private lemma cop_PRM53 (p : ℕ) (hp : p.Prime) (h : 53 ≤ p) : Nat.gcd p 102481630431415235 = 1 :=
  cop_PL PL53 (by decide) (by decide) hp h
private def PL59 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53]
private lemma cop_PRM59 (p : ℕ) (hp : p.Prime) (h : 59 ≤ p) : Nat.gcd p 5431526412865007455 = 1 :=
  cop_PL PL59 (by decide) (by decide) hp h
private def PL61 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
private lemma cop_PRM61 (p : ℕ) (hp : p.Prime) (h : 61 ≤ p) : Nat.gcd p 320460058359035439845 = 1 :=
  cop_PL PL61 (by decide) (by decide) hp h
private def PL67 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
private lemma cop_PRM67 (p : ℕ) (hp : p.Prime) (h : 67 ≤ p) : Nat.gcd p 19548063559901161830545 = 1 :=
  cop_PL PL67 (by decide) (by decide) hp h
private def PL71 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
private lemma cop_PRM71 (p : ℕ) (hp : p.Prime) (h : 71 ≤ p) : Nat.gcd p 1309720258513377842646515 = 1 :=
  cop_PL PL71 (by decide) (by decide) hp h
private def PL73 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
private lemma cop_PRM73 (p : ℕ) (hp : p.Prime) (h : 73 ≤ p) : Nat.gcd p 92990138354449826827902565 = 1 :=
  cop_PL PL73 (by decide) (by decide) hp h
private def PL79 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
private lemma cop_PRM79 (p : ℕ) (hp : p.Prime) (h : 79 ≤ p) : Nat.gcd p 6788280099874837358436887245 = 1 :=
  cop_PL PL79 (by decide) (by decide) hp h
private def PL83 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
private lemma cop_PRM83 (p : ℕ) (hp : p.Prime) (h : 83 ≤ p) : Nat.gcd p 536274127890112151316514092355 = 1 :=
  cop_PL PL83 (by decide) (by decide) hp h
private def PL89 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]
private lemma cop_PRM89 (p : ℕ) (hp : p.Prime) (h : 89 ≤ p) : Nat.gcd p 44510752614879308559270669665465 = 1 :=
  cop_PL PL89 (by decide) (by decide) hp h
private def PL97 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
private lemma cop_PRM97 (p : ℕ) (hp : p.Prime) (h : 97 ≤ p) : Nat.gcd p 3961456982724258461775089600226385 = 1 :=
  cop_PL PL97 (by decide) (by decide) hp h
private def PL101 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
private lemma cop_PRM101 (p : ℕ) (hp : p.Prime) (h : 101 ≤ p) : Nat.gcd p 384261327324253070792183691221959345 = 1 :=
  cop_PL PL101 (by decide) (by decide) hp h
private def PL103 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]
private lemma cop_PRM103 (p : ℕ) (hp : p.Prime) (h : 103 ≤ p) : Nat.gcd p 38810394059749560150010552813417893845 = 1 :=
  cop_PL PL103 (by decide) (by decide) hp h
private def PL107 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
private lemma cop_PRM107 (p : ℕ) (hp : p.Prime) (h : 107 ≤ p) : Nat.gcd p 3997470588154204695451086939782043066035 = 1 :=
  cop_PL PL107 (by decide) (by decide) hp h
private def PL109 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107]
private lemma cop_PRM109 (p : ℕ) (hp : p.Prime) (h : 109 ≤ p) : Nat.gcd p 427729352932499902413266302556678608065745 = 1 :=
  cop_PL PL109 (by decide) (by decide) hp h
private def PL113 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
private lemma cop_PRM113 (p : ℕ) (hp : p.Prime) (h : 113 ≤ p) : Nat.gcd p 46622499469642489363046026978677968279166205 = 1 :=
  cop_PL PL113 (by decide) (by decide) hp h
private def PL127 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]
private lemma cop_PRM127 (p : ℕ) (hp : p.Prime) (h : 127 ≤ p) : Nat.gcd p 5268342440069601298024201048590610415545781165 = 1 :=
  cop_PL PL127 (by decide) (by decide) hp h
private def PL131 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
private lemma cop_PRM131 (p : ℕ) (hp : p.Prime) (h : 131 ≤ p) : Nat.gcd p 669079489888839364849073533171007522774314207955 = 1 :=
  cop_PL PL131 (by decide) (by decide) hp h
private def PL137 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]
private lemma cop_PRM137 (p : ℕ) (hp : p.Prime) (h : 137 ≤ p) : Nat.gcd p 87649413175437956795228632845401985483435161242105 = 1 :=
  cop_PL PL137 (by decide) (by decide) hp h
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
    (hpM : 41 ≤ pMin) :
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
    (hp0 : pMin ≤ p0) (hpM : 41 ≤ pMin) (cpos : 0 < c) (cop : Nat.Coprime c R)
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
    (hpM : 41 ≤ pMin) (hEpos : 0 < E)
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
    (hpM : 41 ≤ pMin) (hEpos : 0 < E)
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

private lemma leaf_chk_aux {Bd c p0 R E : ℕ} (hp0 : 41 ≤ p0) (cpos : 0 < c)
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

private lemma leaf4_good {pMin dK E Bd : ℕ} (hpM : 41 ≤ pMin) (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) :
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

private lemma leaf5_good {pMin dK E Bd : ℕ} (hpM : 41 ≤ pMin) (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 47) :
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

private lemma leaf36_good {pMin dK Bd : ℕ} (hpM : 41 ≤ pMin) :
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



private lemma sig29 : sig 29 = 30 := sig_prime (by norm_num : Nat.Prime 29)
private lemma sig31 : sig 31 = 32 := sig_prime (by norm_num : Nat.Prime 31)

private lemma excl_2931_gen {p1 pMin prm E a b29 b31 b1 R : ℕ}
    (hp1 : 37 ≤ p1) (hpM : 41 ≤ pMin)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (h1k : ∀ F1 S1 F2 S2 F3 S3 F4 S4,
      F1 = 9 * 5^(2+a) → S1 = 13 * geo 5 (2+a) →
      F2 = F1 * 29^(1+b29) → S2 = S1 * geo 29 (1+b29) →
      F3 = F2 * 31^(1+b31) → S3 = S2 * geo 31 (1+b31) →
      F4 = F3 * p1^(1+b1) → S4 = S3 * geo p1 (1+b1) →
      (!okm1_2 29 31 S4 || srchG pMin prm (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 pMin) = true)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (hR : Rest 3 pMin R)
    (top : 9 * 5^(2+a) * 29^(1+b29) * 31^(1+b31) * p1^(1+b1) * R < 10^21)
    (eqn : sig (9 * 5^(2+a) * 29^(1+b29) * 31^(1+b31) * p1^(1+b1) * R)
      = 2 * (9 * 5^(2+a) * 29^(1+b29) * 31^(1+b31) * p1^(1+b1) * R) + E)
    (defi : ∀ d ∈ (9 * 5^(2+a) * 29^(1+b29) * 31^(1+b31) * p1^(1+b1) * R).properDivisors, sig d < 2*d) : False := by
  set F1 := 9 * 5^(2+a) with hF1
  set F2 := F1 * 29^(1+b29) with hF2
  set F3 := F2 * 31^(1+b31) with hF3
  set c := F3 * p1^(1+b1) with hc
  have dK : 3 * 5 * 29 * 31 ∣ c := by
    rw [hc, hF3, hF2, hF1]
    have h1 : 3 ∣ 9 := ⟨3, by norm_num⟩
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h3 : 29 ∣ 29^(1+b29) := dvd_pow_self 29 (by omega)
    have h4 : 31 ∣ 31^(1+b31) := dvd_pow_self 31 (by omega)
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) h3) h4) _
  have cpR : ∀ u, u.Prime → u < pMin → Nat.Coprime u R := fun u hu hlt =>
    (Nat.Prime.coprime_iff_not_dvd hu).mpr (rest_ndvd 3 pMin R hR u hu hlt)
  have cop : Nat.Coprime c R := by
    rw [hc, hF3, hF2, hF1]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by omega)))
            (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by omega))))
          (Nat.Coprime.pow_left _ (cpR 29 (by norm_num) (by omega))))
        (Nat.Coprime.pow_left _ (cpR 31 (by norm_num) (by omega))))
      (Nat.Coprime.pow_left _ (cpR p1 hP1 hRlt))
  have hsig1 : sig F1 = 13 * geo 5 (2+a) := by
    rw [hF1, sig_mul (Nat.Coprime.pow_right _ (by norm_num)), sig9, sig_pow_geo (by norm_num : Nat.Prime 5)]
  have hsig2 : sig F2 = sig F1 * geo 29 (1+b29) := by
    rw [hF2]
    have cp29 : Nat.Coprime F1 (29^(1+b29)) := Nat.Coprime.pow_right _
      (by rw [hF1]; exact Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
    rw [sig_mul cp29, sig_pow_geo (by norm_num : Nat.Prime 29)]
  have hsig3 : sig F3 = sig F2 * geo 31 (1+b31) := by
    rw [hF3]
    have cp31 : Nat.Coprime F2 (31^(1+b31)) := Nat.Coprime.pow_right _
      (by rw [hF2, hF1]; exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
            (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
    rw [sig_mul cp31, sig_pow_geo (by norm_num : Nat.Prime 31)]
  have hsigc : sig c = sig F3 * geo p1 (1+b1) := by
    rw [hc]
    have cp1 : Nat.Coprime F3 (p1^(1+b1)) := Nat.Coprime.pow_right _
      (by rw [hF3, hF2, hF1]; exact Nat.Coprime.mul_left
            (Nat.Coprime.mul_left
              (Nat.Coprime.mul_left
                (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega)))
                (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
              (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
            (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
    rw [sig_mul cp1, sig_pow_geo hP1]
  have cpos : 0 < c := by rw [hc, hF3, hF2, hF1]; have := hP1.pos; positivity
  have ok1 : ∀ c' R', 3 * 5 * 29 * 31 ∣ c' → (false = true → Odd (c' * R')) →
      sig (c' * R') = 2 * (c' * R') + E → Nat.Coprime c' R' → okm1_2 29 31 (sig c') = true := by
    intro c' R' hd _ heq' cp'
    rw [sig_mul cp'] at heq'
    have d3 : 3 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨5*29*31, by ring⟩ hd) R'
    have d5 : 5 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*29*31, by ring⟩ hd) R'
    have d29 : 29 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*31, by ring⟩ hd) R'
    have d31 : 31 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*29, by ring⟩ hd) R'
    exact okm1_2_true d3 d5 d29 d31 heq'
      (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
      (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
      (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
      (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
  have hok0 := ok1 c R dK (by simp) eqn cop
  have hl := h1k F1 (sig F1) F2 (sig F2) F3 (sig F3) c (sig c) hF1 hsig1 hF2 hsig2 hF3 hsig3 hc hsigc
  rw [hok0] at hl; simp only [Bool.not_true, Bool.false_or] at hl
  exact srchG_good (dK := 3*5*29*31) (E := E) (oddReq := false) hpM
    (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
    hcopPrm ok1 (leaf4_good hpM hE) 3 c pMin R hl le_rfl cpos dK (by simp) cop hR top eqn defi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma box_2931_direct {p1 pMin prm K L S W a b29 b31 b1 e2 e3 e4 eS p2 p3 p4 s : ℕ}
    (hp1_lo : 37 ≤ p1) (hpM_lo : 41 ≤ pMin)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (hL : 1 ≤ L) (hL23 : L = 23) (hK_lo : 31 ≤ K) (hK_hi : K ≤ 31)
    (hcopPrm : ∀ u, u.Prime → pMin ≤ u → Nat.gcd u prm = 1)
    (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (Sp : s.Prime)
    (oP2 : Odd p2) (oP3 : Odd p3) (oP4 : Odd p4) (oS : Odd s)
    (hp2 : pMin ≤ p2) (hp3 : p2+2 ≤ p3) (hp4 : p3+2 ≤ p4) (hs : p4+2 ≤ s)
    (ha : 2 ≤ a) (hb29 : 1 ≤ b29) (hb31 : 1 ≤ b31) (hb1 : 1 ≤ b1)
    (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (hhs : 0 < eS)
    (ds : List ℕ) (cert : testChain (9*25*29*31*p1) K L S 0 0 ds = true)
    (hS : S + 9*25*29*31*p1 ≤ sig (9*25*29*31*p1))
    (hstep : K*W + 2*L ≤ S)
    (hW_ge : pMin ≤ W)
    (hcap1 : 9*25*29*31*p1 + 6*L ≤ 3*S)
    (hcap2 : 9*25*29*31*p1 + 47*L ≤ 45*S)
    (hbig : ∀ M, pMin*(pMin+2)*(pMin+4) ≤ M → 9*25*29*31*p1 * M * s < 10^21 → (s+2)*L ≤ S*M)
    (hp4_le : 9*5^a*29^b29*31^b31*p1^b1*p2^e2*p3^e3*p4^e4*s^eS < 10^21 → p4 ≤ W)
    (t1_ok : eLoop (10^21) (9*29*31*p1*pMin^4) 5 9 13 (fun F1 S1 =>
      eLoop (10^21) (F1*31*p1*pMin^4) 29 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*p1*pMin^4) 31 F2 S2 (fun F3 S3 =>
          eLoop (10^21) (F3*pMin^4) p1 F3 S3 (fun F4 S4 =>
            !okm1_2 29 31 S4 || srchG pMin prm (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 pMin)
          40 (p1^1) (geo p1 1))
        40 (31^1) (geo 31 1))
      40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2) = true)
    (top : 9*5^a*29^b29*31^b31*p1^b1*p2^e2*p3^e3*p4^e4*s^eS < 10^21)
    (hw : (9*5^a*29^b29*31^b31*p1^b1*p2^e2*p3^e3*p4^e4*s^eS).Weird)
    (hdef : ∀ x ∈ (9*5^a*29^b29*31^b31*p1^b1*p2^e2*p3^e3*p4^e4*s^eS).properDivisors, x.Deficient) : False := by
  subst hL23
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 + a' := ⟨a - 2, by omega⟩
  obtain ⟨b29', rfl⟩ : ∃ b29', b29 = 1 + b29' := ⟨b29 - 1, by omega⟩
  obtain ⟨b31', rfl⟩ : ∃ b31', b31 = 1 + b31' := ⟨b31 - 1, by omega⟩
  obtain ⟨b1', rfl⟩ : ∃ b1', b1 = 1 + b1' := ⟨b1 - 1, by omega⟩
  have h2e : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
  have h3e : p3 ≤ p3^e3 := Nat.le_self_pow (by omega) p3
  have h4e : p4 ≤ p4^e4 := Nat.le_self_pow (by omega) p4
  have hse : s ≤ s^eS := Nat.le_self_pow (by omega) s
  set B := 9*25*29*31*p1 with hB
  set M := 5^a'*29^b29'*31^b31'*p1^b1'*p2^e2*p3^e3*p4^e4 with hM
  have en : 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*p2^e2*p3^e3*p4^e4*s^eS = B * M * s^eS := by
    simp only [hB, hM]; ring
  have p1pos : 0 < p1 := hP1.pos
  have Mpos : 0 < M := by
    simp only [hM]
    have := P2.pos; have := P3.pos; have := P4.pos
    positivity
  have Mge : pMin*(pMin+2)*(pMin+4) ≤ M := by
    have h1 : 1 ≤ 5^a' * 29^b29' * 31^b31' * p1^b1' := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h3 : pMin*(pMin+2)*(pMin+4) ≤ p2*p3*p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul hp2 (by omega)) (by omega)
    have h4 : p2*p3*p4 ≤ p2^e2*p3^e3*p4^e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul h2e h3e) h4e
    have h5 : p2^e2*p3^e3*p4^e4 ≤ M := by
      calc p2^e2*p3^e3*p4^e4 = 1 * (p2^e2*p3^e3*p4^e4) := by ring
        _ ≤ (5^a' * 29^b29' * 31^b31' * p1^b1') * (p2^e2*p3^e3*p4^e4) := Nat.mul_le_mul_right _ h1
        _ = M := by rw [hM]; ring
    exact le_trans h3 (le_trans h4 h5)
  have h4W : p4 ≤ W := hp4_le top
  have mx : bounded W M := by
    simp only [hM]
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by omega) _)
      (bound_pwr (by norm_num) (by omega) _))
      (bound_pwr (by norm_num) (by omega) _))
      (bound_pwr hP1 (by omega) _))
      (bound_pwr P2 (by omega) _))
      (bound_pwr P3 (by omega) _))
      (bound_pwr P4 h4W _)
  have big : (s+2)*23 ≤ S*M := hbig M Mge (by
    have := Nat.mul_le_mul_left (B*M) hse
    calc B*M*s ≤ B*M*s^eS := this
      _ = 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*p2^e2*p3^e3*p4^e4*s^eS := en.symm
      _ < 10^21 := top)
  have oP1 : Odd p1 := hP1.odd_of_ne_two (by omega)
  have oB : Odd B := by
    rw [hB]
    exact Odd.mul (by norm_num : Odd (9*25*29*31)) oP1
  have cop : Nat.Coprime (B*M) s := by
    have cp2 : Nat.Coprime p2 s := (Nat.coprime_primes P2 Sp).mpr (by omega)
    have cp3 : Nat.Coprime p3 s := (Nat.coprime_primes P3 Sp).mpr (by omega)
    have cp4 : Nat.Coprime p4 s := (Nat.coprime_primes P4 Sp).mpr (by omega)
    have cp1 : Nat.Coprime p1 s := (Nat.coprime_primes hP1 Sp).mpr (by omega)
    have c3 : Nat.Coprime 3 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c5 : Nat.Coprime 5 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c29 : Nat.Coprime 29 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c31 : Nat.Coprime 31 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    rw [show B*M = 3^2*5^2*29*31*p1*(5^a'*29^b29'*31^b31'*p1^b1'*p2^e2*p3^e3*p4^e4) by simp only [hB, hM]; ring]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 2 c3) (Nat.Coprime.pow_left 2 c5)) c29) c31) cp1)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left
          (Nat.Coprime.pow_left _ c5) (Nat.Coprime.pow_left _ c29))
          (Nat.Coprime.pow_left _ c31)) (Nat.Coprime.pow_left _ cp1))
        (Nat.Coprime.pow_left _ cp2)) (Nat.Coprime.pow_left _ cp3))
        (Nat.Coprime.pow_left _ cp4))
  have oddm : Odd (B*M) := by
    rw [hM]
    exact Odd.mul oB
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
        (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow (by decide)))
        (Odd.pow oP1)) (Odd.pow oP2)) (Odd.pow oP3)) (Odd.pow oP4))
  have defi : ∀ x ∈ (B*M*s^eS).properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x (en.symm ▸ hx))
  have sb : ∀ x ∈ start0, x ∣ B ∧ x < B := by
    intro x hx
    have h0 : x ∣ 9*25*29*31 ∧ x < 9*25*29*31 := by
      have : ∀ y ∈ start0, y ∣ 9*25*29*31 ∧ y < 9*25*29*31 := by decide
      exact this x hx
    exact ⟨dvd_mul_of_dvd_left h0.1 p1, lt_of_lt_of_le h0.2 (Nat.le_mul_of_pos_right _ p1pos)⟩
  have wi : K + 2*23 ≤ wt start0 := by
    have : wt start0 = 325 := by decide
    omega
  have getFull : ∀ z : Finset ℕ, K + 2*23 ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x + 2*23 ≤ wt z → x ∈ z) → S*M ≤ wt z :=
    fun z hz cl => extendChain cl hz hstep ds cert mx Mpos
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(B*M*s^eS)+E = sig (B*M*s^eS) → hits start0 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
    · exfalso
      have hR3 : Rest 3 pMin (p2^e2*p3^e3*p4^e4*s^eS) := by
        rw [show p2^e2*p3^e3*p4^e4*s^eS = p2^e2*(p3^e3*(p4^e4*s^eS)) by ring]
        exact rest_succ P2 hp2 he2 (rest_succ P3 hp3 he3 (rest_succ P4 hp4 he4 (rest_zero Sp (by omega) hhs)))
      have en' : 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*(p2^e2*p3^e3*p4^e4*s^eS) = B*M*s^eS := by
        simp only [hB, hM]; ring
      have Rge : pMin^4 ≤ p2^e2*p3^e3*p4^e4*s^eS := rest_ge 3 pMin _ hR3
      have q29 : 29 ≤ 29^(1+b29') := Nat.le_self_pow (by omega) 29
      have q31 : 31 ≤ 31^(1+b31') := Nat.le_self_pow (by omega) 31
      have qp1 : p1 ≤ p1^(1+b1') := Nat.le_self_pow (by omega) p1
      have b1_ : 9*29*31*p1*pMin^4*5^(2+a') < 10^21 := by
        have k1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (9*5^(2+a')) q29) q31) qp1) Rge
        calc 9*29*31*p1*pMin^4*5^(2+a') = 9*5^(2+a')*29*31*p1*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*(p2^e2*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have b2_ : 9*5^(2+a')*31*p1*pMin^4*29^(1+b29') < 10^21 := by
        have k1 := Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b29')) q31) qp1) Rge
        calc 9*5^(2+a')*31*p1*pMin^4*29^(1+b29') = 9*5^(2+a')*29^(1+b29')*31*p1*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*(p2^e2*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have b3_ : 9*5^(2+a')*29^(1+b29')*p1*pMin^4*31^(1+b31') < 10^21 := by
        have k1 := Nat.mul_le_mul
          (Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b29')*31^(1+b31')) qp1) Rge
        calc 9*5^(2+a')*29^(1+b29')*p1*pMin^4*31^(1+b31') = 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*(p2^e2*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have b4_ : 9*5^(2+a')*29^(1+b29')*31^(1+b31')*pMin^4*p1^(1+b1') < 10^21 := by
        have k1 := Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')) Rge
        calc 9*5^(2+a')*29^(1+b29')*31^(1+b31')*pMin^4*p1^(1+b1')
              = 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*p1^(1+b1')*(p2^e2*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have h1k : ∀ F1 S1 F2 S2 F3 S3 F4 S4,
          F1 = 9*5^(2+a') → S1 = 13*geo 5 (2+a') →
          F2 = F1*29^(1+b29') → S2 = S1*geo 29 (1+b29') →
          F3 = F2*31^(1+b31') → S3 = S2*geo 31 (1+b31') →
          F4 = F3*p1^(1+b1') → S4 = S3*geo p1 (1+b1') →
          (!okm1_2 29 31 S4 || srchG pMin prm (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 pMin) = true := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
        have s1 := eLoop_sound (by norm_num) 40 2 t1_ok a' b1_
        have s2 := eLoop_sound (by norm_num) 40 1 s1 b29' b2_
        have s3 := eLoop_sound (by norm_num) 40 1 s2 b31' b3_
        exact eLoop_sound (by omega) 40 1 s3 b1' b4_
      exact excl_2931_gen hp1_lo hpM_lo hcopPrm h1k hE hP1 hRlt hR3
        (en' ▸ en ▸ top) (en' ▸ heq.symm) (en' ▸ defi)
    · exact small_hits0 E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := B) (K := K) (L := 23) (S := S)
    Sp cop hhs (by omega) Mpos oddm (by norm_num) hS hcap1 hcap2 big getFull start0 sb init0 wi small hw hdef


private def ch_37 : List ℕ := [1,3,5,9,15,25,29,31,37,45,75,87,93,111,145,155,185,225,261,279,333,435,465,555,725,775,899,925,1073,1147,1305,1395,1665,2175,2325,2697,2775,3219,3441,4495,5365,5735,6525,6975,8091,8325,9657,10323,13485,16095,17205,22475,26825,28675,33263,40455,48285,51615,67425,80475,86025,99789,166315,202275,241425,258075,299367,498945,831575,1496835,2494725]
private lemma ct_37 : testChain 7484175 31 23 7217265 0 0 ch_37 = true := by decide +kernel
private lemma sg_37 : sig 7484175 = 14701440 := by
  change sig (9*25*29*31*37) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 37),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 37)]
private def t1_37 : Bool :=
  eLoop (10^21) (9*29*31*37*41^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*37*41^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*37*41^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*41^4) 37 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 41 1236789689135 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 41)
        40 (37^1) (geo 37 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_37_ok : t1_37 = true := by decide +kernel


private def ch_41 : List ℕ := [1,3,5,9,15,25,29,31,41,45,75,87,93,123,145,155,205,225,261,279,369,435,465,615,725,775,899,1025,1189,1271,1305,1395,1845,2175,2325,2697,3075,3567,3813,4495,5945,6355,6525,6975,8091,9225,10701,11439,13485,17835,19065,22475,29725,31775,36859,40455,53505,57195,67425,89175,95325,110577,184295,202275,267525,285975,331731,552885,921475,1658655,2764425]
private lemma ct_41 : testChain 8293275 31 23 7955685 0 0 ch_41 = true := by decide +kernel
private lemma sg_41 : sig 8293275 = 16248960 := by
  change sig (9*25*29*31*41) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 41),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 41)]
private def t1_41 : Bool :=
  eLoop (10^21) (9*29*31*41*43^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*41*43^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*41*43^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*43^4) 41 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 43 50708377254535 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 43)
        40 (41^1) (geo 41 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_41_ok : t1_41 = true := by decide +kernel


private def ch_43 : List ℕ := [1,3,5,9,15,25,29,31,43,45,75,87,93,129,145,155,215,225,261,279,387,435,465,645,725,775,899,1075,1247,1305,1333,1395,1935,2175,2325,2697,3225,3741,3999,4495,6235,6525,6665,6975,8091,9675,11223,11997,13485,18705,19995,22475,31175,33325,38657,40455,56115,59985,67425,93525,99975,115971,193285,202275,280575,299925,347913,579855,966425,1739565,2899275]
private lemma ct_43 : testChain 8697825 31 23 8324895 0 0 ch_43 = true := by decide +kernel
private lemma sg_43 : sig 8697825 = 17022720 := by
  change sig (9*25*29*31*43) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 43),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 43)]
private def t1_43 : Bool :=
  eLoop (10^21) (9*29*31*43*47^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*43*47^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*43*47^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*47^4) 43 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 47 2180460221945005 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 47)
        40 (43^1) (geo 43 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_ok : t1_43 = true := by decide +kernel


private def ch_47 : List ℕ := [1,3,5,9,15,25,29,31,45,47,75,87,93,141,145,155,225,235,261,279,423,435,465,705,725,775,899,1175,1305,1363,1395,1457,2115,2175,2325,2697,3525,4089,4371,4495,6525,6815,6975,7285,8091,10575,12267,13113,13485,20445,21855,22475,34075,36425,40455,42253,61335,65565,67425,102225,109275,126759,202275,211265,306675,327825,380277,633795,1056325,1901385,3168975]
private lemma ct_47 : testChain 9506925 31 23 9063315 0 0 ch_47 = true := by decide +kernel
private lemma sg_47 : sig 9506925 = 18570240 := by
  change sig (9*25*29*31*47) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 47),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 47)]
private def t1_47 : Bool :=
  eLoop (10^21) (9*29*31*47*53^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*47*53^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*47*53^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*53^4) 47 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 53 102481630431415235 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 53)
        40 (47^1) (geo 47 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_47_ok : t1_47 = true := by decide +kernel


private def ch_53 : List ℕ := [1,3,5,9,15,25,29,31,45,53,75,87,93,145,155,159,225,261,265,279,435,465,477,725,775,795,899,1305,1325,1395,1537,1643,2175,2325,2385,2697,3975,4495,4611,4929,6525,6975,7685,8091,8215,11925,13485,13833,14787,22475,23055,24645,38425,40455,41075,47647,67425,69165,73935,115275,123225,142941,202275,238235,345825,369675,428823,714705,1191175,2144115,3573525]
private lemma ct_53 : testChain 10720575 31 23 10170945 0 0 ch_53 = true := by decide +kernel
private lemma sg_53 : sig 10720575 = 20891520 := by
  change sig (9*25*29*31*53) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 53),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 53)]
private def t1_53 : Bool :=
  eLoop (10^21) (9*29*31*53*59^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*53*59^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*53*59^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*59^4) 53 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 59 5431526412865007455 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 59)
        40 (53^1) (geo 53 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_53_ok : t1_53 = true := by decide +kernel


private def ch_59 : List ℕ := [1,3,5,9,15,25,29,31,45,59,75,87,93,145,155,177,225,261,279,295,435,465,531,725,775,885,899,1305,1395,1475,1711,1829,2175,2325,2655,2697,4425,4495,5133,5487,6525,6975,8091,8555,9145,13275,13485,15399,16461,22475,25665,27435,40455,42775,45725,53041,67425,76995,82305,128325,137175,159123,202275,265205,384975,411525,477369,795615,1326025,2386845,3978075]
private lemma ct_59 : testChain 11934225 31 23 11278575 0 0 ch_59 = true := by decide +kernel
private lemma sg_59 : sig 11934225 = 23212800 := by
  change sig (9*25*29*31*59) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 59),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 59)]
private def t1_59 : Bool :=
  eLoop (10^21) (9*29*31*59*61^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*59*61^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59*61^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*61^4) 59 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 61 320460058359035439845 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 61)
        40 (59^1) (geo 59 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_59_ok : t1_59 = true := by decide +kernel


private def ch_61 : List ℕ := [1,3,5,9,15,25,29,31,45,61,75,87,93,145,155,183,225,261,279,305,435,465,549,725,775,899,915,1305,1395,1525,1769,1891,2175,2325,2697,2745,4495,4575,5307,5673,6525,6975,8091,8845,9455,13485,13725,15921,17019,22475,26535,28365,40455,44225,47275,54839,67425,79605,85095,132675,141825,164517,202275,274195,398025,425475,493551,822585,1370975,2467755,4112925]
private lemma ct_61 : testChain 12338775 31 23 11647785 0 0 ch_61 = true := by decide +kernel
private lemma sg_61 : sig 12338775 = 23986560 := by
  change sig (9*25*29*31*61) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 61),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 61)]
private def t1_61 : Bool :=
  eLoop (10^21) (9*29*31*61*67^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*61*67^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*61*67^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*67^4) 61 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 67 19548063559901161830545 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 67)
        40 (61^1) (geo 61 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_61_ok : t1_61 = true := by decide +kernel


private def ch_67 : List ℕ := [1,3,5,9,15,25,29,31,45,67,75,87,93,145,155,201,225,261,279,335,435,465,603,725,775,899,1005,1305,1395,1675,1943,2077,2175,2325,2697,3015,4495,5025,5829,6231,6525,6975,8091,9715,10385,13485,15075,17487,18693,22475,29145,31155,40455,48575,51925,60233,67425,87435,93465,145725,155775,180699,202275,301165,437175,467325,542097,903495,1505825,2710485,4517475]
private lemma ct_67 : testChain 13552425 31 23 12755415 0 0 ch_67 = true := by decide +kernel
private lemma sg_67 : sig 13552425 = 26307840 := by
  change sig (9*25*29*31*67) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 67),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 67)]
private def t1_67 : Bool :=
  eLoop (10^21) (9*29*31*67*71^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*67*71^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*67*71^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*71^4) 67 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 71 1309720258513377842646515 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 71)
        40 (67^1) (geo 67 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_67_ok : t1_67 = true := by decide +kernel


private def ch_71 : List ℕ := [1,3,5,9,15,25,29,31,45,71,75,87,93,145,155,213,225,261,279,355,435,465,639,725,775,899,1065,1305,1395,1775,2059,2175,2201,2325,2697,3195,4495,5325,6177,6525,6603,6975,8091,10295,11005,13485,15975,18531,19809,22475,30885,33015,40455,51475,55025,63829,67425,92655,99045,154425,165075,191487,202275,319145,463275,495225,574461,957435,1595725,2872305,4787175]
private lemma ct_71 : testChain 14361525 31 23 13493835 0 0 ch_71 = true := by decide +kernel
private lemma sg_71 : sig 14361525 = 27855360 := by
  change sig (9*25*29*31*71) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 71),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 71)]
private def t1_71 : Bool :=
  eLoop (10^21) (9*29*31*71*73^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*71*73^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*71*73^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*73^4) 71 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 73 92990138354449826827902565 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 73)
        40 (71^1) (geo 71 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_71_ok : t1_71 = true := by decide +kernel


private def ch_73 : List ℕ := [1,3,5,9,15,25,29,31,45,73,75,87,93,145,155,219,225,261,279,365,435,465,657,725,775,899,1095,1305,1395,1825,2117,2175,2263,2325,2697,3285,4495,5475,6351,6525,6789,6975,8091,10585,11315,13485,16425,19053,20367,22475,31755,33945,40455,52925,56575,65627,67425,95265,101835,158775,169725,196881,202275,328135,476325,509175,590643,984405,1640675,2953215,4922025]
private lemma ct_73 : testChain 14766075 31 23 13863045 0 0 ch_73 = true := by decide +kernel
private lemma sg_73 : sig 14766075 = 28629120 := by
  change sig (9*25*29*31*73) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 73),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 73)]
private def t1_73 : Bool :=
  eLoop (10^21) (9*29*31*73*79^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*73*79^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*73*79^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*79^4) 73 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 79 6788280099874837358436887245 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 79)
        40 (73^1) (geo 73 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_73_ok : t1_73 = true := by decide +kernel


private def ch_79 : List ℕ := [1,3,5,9,15,25,29,31,45,75,79,87,93,145,155,225,237,261,279,395,435,465,711,725,775,899,1185,1305,1395,1975,2175,2291,2325,2449,2697,3555,4495,5925,6525,6873,6975,7347,8091,11455,12245,13485,17775,20619,22041,22475,34365,36735,40455,57275,61225,67425,71021,103095,110205,171825,183675,202275,213063,355105,515475,551025,639189,1065315,1775525,3195945,5326575]
private lemma ct_79 : testChain 15979725 31 23 14970675 0 0 ch_79 = true := by decide +kernel
private lemma sg_79 : sig 15979725 = 30950400 := by
  change sig (9*25*29*31*79) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 79),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 79)]
private def t1_79 : Bool :=
  eLoop (10^21) (9*29*31*79*83^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*79*83^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*79*83^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*83^4) 79 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 83 536274127890112151316514092355 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 83)
        40 (79^1) (geo 79 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_79_ok : t1_79 = true := by decide +kernel


private def ch_83 : List ℕ := [1,3,5,9,15,25,29,31,45,75,83,87,93,145,155,225,249,261,279,415,435,465,725,747,775,899,1245,1305,1395,2075,2175,2325,2407,2573,2697,3735,4495,6225,6525,6975,7221,7719,8091,12035,12865,13485,18675,21663,22475,23157,36105,38595,40455,60175,64325,67425,74617,108315,115785,180525,192975,202275,223851,373085,541575,578925,671553,1119255,1865425,3357765,5596275]
private lemma ct_83 : testChain 16788825 31 23 15709095 0 0 ch_83 = true := by decide +kernel
private lemma sg_83 : sig 16788825 = 32497920 := by
  change sig (9*25*29*31*83) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 83),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 83)]
private def t1_83 : Bool :=
  eLoop (10^21) (9*29*31*83*89^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*83*89^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*83*89^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*89^4) 83 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 89 44510752614879308559270669665465 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 89)
        40 (83^1) (geo 83 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_83_ok : t1_83 = true := by decide +kernel


private def ch_89 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,89,93,145,155,225,261,267,279,435,445,465,725,775,801,899,1305,1335,1395,2175,2225,2325,2581,2697,2759,4005,4495,6525,6675,6975,7743,8091,8277,12905,13485,13795,20025,22475,23229,24831,38715,40455,41385,64525,67425,68975,80011,116145,124155,193575,202275,206925,240033,400055,580725,620775,720099,1200165,2000275,3600495,6000825]
private lemma ct_89 : testChain 18002475 31 23 16816725 0 0 ch_89 = true := by decide +kernel
private lemma sg_89 : sig 18002475 = 34819200 := by
  change sig (9*25*29*31*89) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 89),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 89)]
private def t1_89 : Bool :=
  eLoop (10^21) (9*29*31*89*97^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*89*97^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*89*97^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*97^4) 89 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 97 3961456982724258461775089600226385 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 97)
        40 (89^1) (geo 89 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_89_ok : t1_89 = true := by decide +kernel


private def ch_97 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,97,145,155,225,261,279,291,435,465,485,725,775,873,899,1305,1395,1455,2175,2325,2425,2697,2813,3007,4365,4495,6525,6975,7275,8091,8439,9021,13485,14065,15035,21825,22475,25317,27063,40455,42195,45105,67425,70325,75175,87203,126585,135315,202275,210975,225525,261609,436015,632925,676575,784827,1308045,2180075,3924135,6540225]
private lemma ct_97 : testChain 19620675 31 23 18293565 0 0 ch_97 = true := by decide +kernel
private lemma sg_97 : sig 19620675 = 37914240 := by
  change sig (9*25*29*31*97) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 97),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 97)]
private def t1_97 : Bool :=
  eLoop (10^21) (9*29*31*97*101^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*97*101^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*97*101^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*101^4) 97 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 101 384261327324253070792183691221959345 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 101)
        40 (97^1) (geo 97 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_97_ok : t1_97 = true := by decide +kernel


private def ch_101 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,101,145,155,225,261,279,303,435,465,505,725,775,899,909,1305,1395,1515,2175,2325,2525,2697,2929,3131,4495,4545,6525,6975,7575,8091,8787,9393,13485,14645,15655,22475,22725,26361,28179,40455,43935,46965,67425,73225,78275,90799,131805,140895,202275,219675,234825,272397,453995,659025,704475,817191,1361985,2269975,4085955,6809925]
private lemma ct_101 : testChain 20429775 31 23 19031985 0 0 ch_101 = true := by decide +kernel
private lemma sg_101 : sig 20429775 = 39461760 := by
  change sig (9*25*29*31*101) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 101),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 101)]
private def t1_101 : Bool :=
  eLoop (10^21) (9*29*31*101*103^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*101*103^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*101*103^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*103^4) 101 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 103 38810394059749560150010552813417893845 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 103)
        40 (101^1) (geo 101 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_101_ok : t1_101 = true := by decide +kernel


private def ch_103 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,103,145,155,225,261,279,309,435,465,515,725,775,899,927,1305,1395,1545,2175,2325,2575,2697,2987,3193,4495,4635,6525,6975,7725,8091,8961,9579,13485,14935,15965,22475,23175,26883,28737,40455,44805,47895,67425,74675,79825,92597,134415,143685,202275,224025,239475,277791,462985,672075,718425,833373,1388955,2314925,4166865,6944775]
private lemma ct_103 : testChain 20834325 31 23 19401195 0 0 ch_103 = true := by decide +kernel
private lemma sg_103 : sig 20834325 = 40235520 := by
  change sig (9*25*29*31*103) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 103),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 103)]
private def t1_103 : Bool :=
  eLoop (10^21) (9*29*31*103*107^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*103*107^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*103*107^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*107^4) 103 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 107 3997470588154204695451086939782043066035 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 107)
        40 (103^1) (geo 103 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_103_ok : t1_103 = true := by decide +kernel


private def ch_107 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,107,145,155,225,261,279,321,435,465,535,725,775,899,963,1305,1395,1605,2175,2325,2675,2697,3103,3317,4495,4815,6525,6975,8025,8091,9309,9951,13485,15515,16585,22475,24075,27927,29853,40455,46545,49755,67425,77575,82925,96193,139635,149265,202275,232725,248775,288579,480965,698175,746325,865737,1442895,2404825,4328685,7214475]
private lemma ct_107 : testChain 21643425 31 23 20139615 0 0 ch_107 = true := by decide +kernel
private lemma sg_107 : sig 21643425 = 41783040 := by
  change sig (9*25*29*31*107) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 107),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 107)]
private def t1_107 : Bool :=
  eLoop (10^21) (9*29*31*107*109^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*107*109^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*107*109^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*109^4) 107 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 109 427729352932499902413266302556678608065745 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 109)
        40 (107^1) (geo 107 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_107_ok : t1_107 = true := by decide +kernel


private def ch_109 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,109,145,155,225,261,279,327,435,465,545,725,775,899,981,1305,1395,1635,2175,2325,2697,2725,3161,3379,4495,4905,6525,6975,8091,8175,9483,10137,13485,15805,16895,22475,24525,28449,30411,40455,47415,50685,67425,79025,84475,97991,142245,152055,202275,237075,253425,293973,489955,711225,760275,881919,1469865,2449775,4409595,7349325]
private lemma ct_109 : testChain 22047975 31 23 20508825 0 0 ch_109 = true := by decide +kernel
private lemma sg_109 : sig 22047975 = 42556800 := by
  change sig (9*25*29*31*109) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 109),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 109)]
private def t1_109 : Bool :=
  eLoop (10^21) (9*29*31*109*113^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*109*113^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*109*113^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*113^4) 109 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 113 46622499469642489363046026978677968279166205 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 113)
        40 (109^1) (geo 109 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_109_ok : t1_109 = true := by decide +kernel


private def ch_113 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,113,145,155,225,261,279,339,435,465,565,725,775,899,1017,1305,1395,1695,2175,2325,2697,2825,3277,3503,4495,5085,6525,6975,8091,8475,9831,10509,13485,16385,17515,22475,25425,29493,31527,40455,49155,52545,67425,81925,87575,101587,147465,157635,202275,245775,262725,304761,507935,737325,788175,914283,1523805,2539675,4571415,7619025]
private lemma ct_113 : testChain 22857075 31 23 21247245 0 0 ch_113 = true := by decide +kernel
private lemma sg_113 : sig 22857075 = 44104320 := by
  change sig (9*25*29*31*113) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 113),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 113)]
private def t1_113 : Bool :=
  eLoop (10^21) (9*29*31*113*127^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*113*127^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*113*127^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*127^4) 113 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 127 5268342440069601298024201048590610415545781165 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 127)
        40 (113^1) (geo 113 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_113_ok : t1_113 = true := by decide +kernel


private def ch_127 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,127,145,155,225,261,279,381,435,465,635,725,775,899,1143,1305,1395,1905,2175,2325,2697,3175,3683,3937,4495,5715,6525,6975,8091,9525,11049,11811,13485,18415,19685,22475,28575,33147,35433,40455,55245,59055,67425,92075,98425,114173,165735,177165,202275,276225,295275,342519,570865,828675,885825,1027557,1712595,2854325,5137785,8562975]
private lemma ct_127 : testChain 25688925 31 23 23831715 0 0 ch_127 = true := by decide +kernel
private lemma sg_127 : sig 25688925 = 49520640 := by
  change sig (9*25*29*31*127) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 127),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 127)]
private def t1_127 : Bool :=
  eLoop (10^21) (9*29*31*127*131^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*127*131^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*127*131^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*131^4) 127 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 131 669079489888839364849073533171007522774314207955 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 131)
        40 (127^1) (geo 127 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_127_ok : t1_127 = true := by decide +kernel


private def ch_131 : List ℕ := [1,3,5,9,15,25,29,31,45,75,87,93,131,145,155,225,261,279,393,435,465,655,725,775,899,1179,1305,1395,1965,2175,2325,2697,3275,3799,4061,4495,5895,6525,6975,8091,9825,11397,12183,13485,18995,20305,22475,29475,34191,36549,40455,56985,60915,67425,94975,101525,117769,170955,182745,202275,284925,304575,353307,588845,854775,913725,1059921,1766535,2944225,5299605,8832675]
private lemma ct_131 : testChain 26498025 31 23 24570135 0 0 ch_131 = true := by decide +kernel
private lemma sg_131 : sig 26498025 = 51068160 := by
  change sig (9*25*29*31*131) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*31) 131),
    sig_mul (by decide : Nat.Coprime (9*25*29) 31),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig29, sig31, sig_prime (by norm_num : Nat.Prime 131)]
private def t1_131 : Bool :=
  eLoop (10^21) (9*29*31*131*137^4) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*31*131*137^4) 29 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*131*137^4) 31 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*137^4) 131 F3 S3 (fun F4 S4 =>
          !okm1_2 29 31 S4 || srchG 137 87649413175437956795228632845401985483435161242105 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 137)
        40 (131^1) (geo 131 1))
      40 (31^1) (geo 31 1))
    40 (29^1) (geo 29 1))
  40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_131_ok : t1_131 = true := by decide +kernel


private def ch_37_41 : List ℕ := [1,3,5,9,15,25,29,31,37,41,45,75,87,93,111,123,145,155,185,205,225,261,279,333,369,435,465,555,615,725,775,899,925,1025,1073,1147,1189,1271,1305,1395,1517,1665,1845,2175,2325,2697,2775,3075,3219,3441,3567,3813,4495,4551,5365,5735,5945,6355,6525,6975,7585,8091,8325,9225,9657,10323,10701,11439,13485,13653,16095,17205,17835,19065,22475,22755,26825,28675,29725,31775,33263,36859,37925,40455,43993,47027,48285,51615,53505,57195,67425,68265,80475,86025,89175,95325,99789,110577,113775,131979,141081,166315,184295,202275,219965,235135,241425,258075,267525,285975,299367,331731,341325,395937,423243,498945,552885,659895,705405,831575,921475,1099825,1175675,1363783,1496835,1658655,1979685,2116215,2494725,2764425,3299475,3527025,4091349,6818915,7484175,8293275,9898425,10581075,12274047,20456745,34094575,61370235,102283725]
private lemma ct_37_41 : testChain 306851175 31 23 310609305 0 0 ch_37_41 = true := by decide +kernel
private lemma sg_37_41 : sig 306851175 = 617460480 := by
  change sig (7484175 * 41) = _
  rw [sig_mul (by decide : Nat.Coprime 7484175 41), sg_37, sig_prime (by norm_num : Nat.Prime 41)]

private def ch_37_43 : List ℕ := [1,3,5,9,15,25,29,31,37,43,45,75,87,93,111,129,145,155,185,215,225,261,279,333,387,435,465,555,645,725,775,899,925,1073,1075,1147,1247,1305,1333,1395,1591,1665,1935,2175,2325,2697,2775,3219,3225,3441,3741,3999,4495,4773,5365,5735,6235,6525,6665,6975,7955,8091,8325,9657,9675,10323,11223,11997,13485,14319,16095,17205,18705,19995,22475,23865,26825,28675,31175,33263,33325,38657,39775,40455,46139,48285,49321,51615,56115,59985,67425,71595,80475,86025,93525,99789,99975,115971,119325,138417,147963,166315,193285,202275,230695,241425,246605,258075,280575,299367,299925,347913,357975,415251,443889,498945,579855,692085,739815,831575,966425,1153475,1233025,1430309,1496835,1739565,2076255,2219445,2494725,2899275,3460425,3699075,4290927,7151545,7484175,8697825,10381275,11097225,12872781,21454635,35757725,64363905,107273175]
private lemma ct_37_43 : testChain 321819525 31 23 325043835 0 0 ch_37_43 = true := by decide +kernel
private lemma sg_37_43 : sig 321819525 = 646863360 := by
  change sig (7484175 * 43) = _
  rw [sig_mul (by decide : Nat.Coprime 7484175 43), sg_37, sig_prime (by norm_num : Nat.Prime 43)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma box_37_p2_direct {p2 S W a b29 b31 b1 b2 e3 e4 eS p3 p4 s : ℕ}
    (P2 : p2.Prime) (hp2_lo : 41 ≤ p2) (hp2_hi : p2 ≤ 43)
    (P3 : p3.Prime) (P4 : p4.Prime) (Sp : s.Prime)
    (oP2 : Odd p2) (oP3 : Odd p3) (oP4 : Odd p4) (oS : Odd s)
    (hp3 : p2+2 ≤ p3) (hp4 : p3+2 ≤ p4) (hs : p4+2 ≤ s)
    (ha : 2 ≤ a) (hb29 : 1 ≤ b29) (hb31 : 1 ≤ b31) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (he3 : 0 < e3) (he4 : 0 < e4) (hhs : 0 < eS)
    (ds : List ℕ) (cert : testChain (9*25*29*31*37*p2) 31 23 S 0 0 ds = true)
    (hS : S + 9*25*29*31*37*p2 ≤ sig (9*25*29*31*37*p2))
    (hstep : 31*W + 46 ≤ S) (hW_ge : 43 ≤ W)
    (hcap1 : 9*25*29*31*37*p2 + 138 ≤ 3*S)
    (hcap2 : 9*25*29*31*37*p2 + 1081 ≤ 45*S)
    (hp4_le : 9*5^a*29^b29*31^b31*37^b1*p2^b2*p3^e3*p4^e4*s^eS < 10^21 → p4 ≤ W)
    (hbig : ∀ M, (p2+2)*(p2+4) ≤ M → 9*25*29*31*37*p2 * M * s < 10^21 → (s+2)*23 ≤ S*M)
    (top : 9*5^a*29^b29*31^b31*37^b1*p2^b2*p3^e3*p4^e4*s^eS < 10^21)
    (hw : (9*5^a*29^b29*31^b31*37^b1*p2^b2*p3^e3*p4^e4*s^eS).Weird)
    (hdef : ∀ x ∈ (9*5^a*29^b29*31^b31*37^b1*p2^b2*p3^e3*p4^e4*s^eS).properDivisors, x.Deficient) : False := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 + a' := ⟨a - 2, by omega⟩
  obtain ⟨b29', rfl⟩ : ∃ b29', b29 = 1 + b29' := ⟨b29 - 1, by omega⟩
  obtain ⟨b31', rfl⟩ : ∃ b31', b31 = 1 + b31' := ⟨b31 - 1, by omega⟩
  obtain ⟨b1', rfl⟩ : ∃ b1', b1 = 1 + b1' := ⟨b1 - 1, by omega⟩
  obtain ⟨b2', rfl⟩ : ∃ b2', b2 = 1 + b2' := ⟨b2 - 1, by omega⟩
  have h3e : p3 ≤ p3^e3 := Nat.le_self_pow (by omega) p3
  have h4e : p4 ≤ p4^e4 := Nat.le_self_pow (by omega) p4
  have hse : s ≤ s^eS := Nat.le_self_pow (by omega) s
  set B := 9*25*29*31*37*p2 with hB
  set M := 5^a'*29^b29'*31^b31'*37^b1'*p2^b2'*p3^e3*p4^e4 with hM
  have en : 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*p2^(1+b2')*p3^e3*p4^e4*s^eS = B * M * s^eS := by
    simp only [hB, hM]; ring
  have Mpos : 0 < M := by simp only [hM]; have := P2.pos; have := P3.pos; have := P4.pos; positivity
  have Mge : (p2+2)*(p2+4) ≤ M := by
    have h1 : 1 ≤ 5^a'*29^b29'*31^b31'*37^b1'*p2^b2' := Nat.one_le_iff_ne_zero.mpr (by have := P2.pos; positivity)
    have h3 : (p2+2)*(p2+4) ≤ p3*p4 := Nat.mul_le_mul hp3 (by omega)
    have h4 : p3*p4 ≤ p3^e3*p4^e4 := Nat.mul_le_mul h3e h4e
    calc (p2+2)*(p2+4) ≤ p3^e3*p4^e4 := le_trans h3 h4
      _ = 1*(p3^e3*p4^e4) := by ring
      _ ≤ (5^a'*29^b29'*31^b31'*37^b1'*p2^b2')*(p3^e3*p4^e4) := Nat.mul_le_mul_right _ h1
      _ = M := by rw [hM]; ring
  have h4W : p4 ≤ W := hp4_le top
  have mx : bounded W M := by
    simp only [hM]
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by omega) _)
      (bound_pwr (by norm_num) (by omega) _))
      (bound_pwr (by norm_num) (by omega) _))
      (bound_pwr (by norm_num) (by omega) _))
      (bound_pwr P2 (by omega) _))
      (bound_pwr P3 (by omega) _))
      (bound_pwr P4 h4W _)
  have big : (s+2)*23 ≤ S*M := hbig M Mge (by
    have := Nat.mul_le_mul_left (B*M) hse
    calc B*M*s ≤ B*M*s^eS := this
      _ = 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*p2^(1+b2')*p3^e3*p4^e4*s^eS := en.symm
      _ < 10^21 := top)
  have oB : Odd B := Odd.mul (by norm_num : Odd (9*25*29*31*37)) oP2
  have cop : Nat.Coprime (B*M) s := by
    have cp2 : Nat.Coprime p2 s := (Nat.coprime_primes P2 Sp).mpr (by omega)
    have cp3 : Nat.Coprime p3 s := (Nat.coprime_primes P3 Sp).mpr (by omega)
    have cp4 : Nat.Coprime p4 s := (Nat.coprime_primes P4 Sp).mpr (by omega)
    have c3 : Nat.Coprime 3 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c5 : Nat.Coprime 5 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c29 : Nat.Coprime 29 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c31 : Nat.Coprime 31 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c37 : Nat.Coprime 37 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    rw [show B*M = 3^2*5^2*29*31*37*p2*(5^a'*29^b29'*31^b31'*37^b1'*p2^b2'*p3^e3*p4^e4) by simp only [hB, hM]; ring]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 c3) (Nat.Coprime.pow_left 2 c5)) c29) c31) c37) cp2)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left
          (Nat.Coprime.pow_left _ c5) (Nat.Coprime.pow_left _ c29))
          (Nat.Coprime.pow_left _ c31)) (Nat.Coprime.pow_left _ c37))
        (Nat.Coprime.pow_left _ cp2)) (Nat.Coprime.pow_left _ cp3))
        (Nat.Coprime.pow_left _ cp4))
  have oddm : Odd (B*M) := by
    rw [hM]
    exact Odd.mul oB
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
        (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow (by decide)))
        (Odd.pow (by decide))) (Odd.pow oP2)) (Odd.pow oP3)) (Odd.pow oP4))
  have defi : ∀ x ∈ (B*M*s^eS).properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x (en.symm ▸ hx))
  have sb : ∀ x ∈ start0, x ∣ B ∧ x < B := by
    intro x hx
    have h0 : x ∣ 9*25*29*31 ∧ x < 9*25*29*31 := by
      have : ∀ y ∈ start0, y ∣ 9*25*29*31 ∧ y < 9*25*29*31 := by decide
      exact this x hx
    have hpos : 0 < 37*p2 := by have := P2.pos; positivity
    exact ⟨dvd_trans h0.1 ⟨37*p2, by rw [hB]; ring⟩,
      lt_of_lt_of_le h0.2 (by rw [show B = (9*25*29*31)*(37*p2) by rw [hB]; ring]; exact Nat.le_mul_of_pos_right _ hpos)⟩
  have wi : 31 + 2*23 ≤ wt start0 := by
    have : wt start0 = 325 := by decide
    omega
  have getFull : ∀ z : Finset ℕ, 31 + 2*23 ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x + 2*23 ≤ wt z → x ∈ z) → S*M ≤ wt z :=
    fun z hz cl => extendChain cl hz hstep ds cert mx Mpos
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(B*M*s^eS)+E = sig (B*M*s^eS) → hits start0 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
    · exfalso
      have hR3 : Rest 3 41 (p2^(1+b2')*p3^e3*p4^e4*s^eS) := by
        rw [show p2^(1+b2')*p3^e3*p4^e4*s^eS = p2^(1+b2')*(p3^e3*(p4^e4*s^eS)) by ring]
        exact rest_succ P2 hp2_lo (by omega) (rest_succ P3 (by omega) he3 (rest_succ P4 (by omega) he4 (rest_zero Sp (by omega) hhs)))
      have en' : 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*(p2^(1+b2')*p3^e3*p4^e4*s^eS) = B*M*s^eS := by
        simp only [hB, hM]; ring
      have Rge : (41:ℕ)^4 ≤ p2^(1+b2')*p3^e3*p4^e4*s^eS := rest_ge 3 41 _ hR3
      have q29 : 29 ≤ 29^(1+b29') := Nat.le_self_pow (by omega) 29
      have q31 : 31 ≤ 31^(1+b31') := Nat.le_self_pow (by omega) 31
      have q37 : 37 ≤ 37^(1+b1') := Nat.le_self_pow (by omega) 37
      have b1_ : 9*29*31*37*41^4*5^(2+a') < 10^21 := by
        have k1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (9*5^(2+a')) q29) q31) q37) Rge
        calc 9*29*31*37*41^4*5^(2+a') = 9*5^(2+a')*29*31*37*41^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*(p2^(1+b2')*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have b2_ : 9*5^(2+a')*31*37*41^4*29^(1+b29') < 10^21 := by
        have k1 := Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b29')) q31) q37) Rge
        calc 9*5^(2+a')*31*37*41^4*29^(1+b29') = 9*5^(2+a')*29^(1+b29')*31*37*41^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*(p2^(1+b2')*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have b3_ : 9*5^(2+a')*29^(1+b29')*37*41^4*31^(1+b31') < 10^21 := by
        have k1 := Nat.mul_le_mul
          (Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b29')*31^(1+b31')) q37) Rge
        calc 9*5^(2+a')*29^(1+b29')*37*41^4*31^(1+b31') = 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37*41^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*(p2^(1+b2')*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have b4_ : 9*5^(2+a')*29^(1+b29')*31^(1+b31')*41^4*37^(1+b1') < 10^21 := by
        have k1 := Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')) Rge
        calc 9*5^(2+a')*29^(1+b29')*31^(1+b31')*41^4*37^(1+b1')
              = 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*41^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b29')*31^(1+b31')*37^(1+b1')*(p2^(1+b2')*p3^e3*p4^e4*s^eS) := k1
          _ < 10^21 := en' ▸ en ▸ top
      have h1k : ∀ F1 S1 F2 S2 F3 S3 F4 S4,
          F1 = 9*5^(2+a') → S1 = 13*geo 5 (2+a') →
          F2 = F1*29^(1+b29') → S2 = S1*geo 29 (1+b29') →
          F3 = F2*31^(1+b31') → S3 = S2*geo 31 (1+b31') →
          F4 = F3*37^(1+b1') → S4 = S3*geo 37 (1+b1') →
          (!okm1_2 29 31 S4 || srchG 41 1236789689135 (okm1_2 29 31) (leaf4 (10^21)) (10^21) 3 F4 S4 41) = true := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
        have s1 := eLoop_sound (by norm_num) 40 2 t1_37_ok a' b1_
        have s2 := eLoop_sound (by norm_num) 40 1 s1 b29' b2_
        have s3 := eLoop_sound (by norm_num) 40 1 s2 b31' b3_
        exact eLoop_sound (by norm_num) 40 1 s3 b1' b4_
      exact excl_2931_gen (p1:=37) (pMin:=41) (by norm_num) (by norm_num) cop_PRM41 h1k hE (by norm_num) (by norm_num) hR3
        (en' ▸ en ▸ top) (en' ▸ heq.symm) (en' ▸ defi)
    · exact small_hits0 E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := B) (K := 31) (L := 23) (S := S)
    Sp cop hhs (by omega) Mpos oddm (by norm_num) hS hcap1 hcap2 big getFull start0 sb init0 wi small hw hdef


set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, he3, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p5, e5⟩, _, ⟨_, rfl, he5, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p29, e29⟩, _, ⟨_, rfl, he29, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p31, e31⟩, _, ⟨_, rfl, he31, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p1, e1⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p2, e2⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p3', e3'⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p4, e4⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s, hs_exp⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
    hp4_lo, _, P4, oP4, he4, hs_lo, _, Sp, oS, hhs, _⟩
  have eq0 : 2 = e3 := g0 rfl
  subst e3
  change 2 ≤ e5 at he5
  change 1 ≤ e29 at he29
  change 1 ≤ e31 at he31
  intro n top hw hdef
  have en : n = 9*5^e5*29^e29*31^e31*p1^e1*p2^e2*p3'^e3'*p4^e4*s^hs_exp := by simp [n]; ring
  have hp1_le : p1 ≤ 136 := by
    by_contra hgt; push Not at hgt
    have hq2 : 139 ≤ p2 := by omega
    have hq3 : 149 ≤ p3' := by
      have : 141 ≤ p3' := by omega
      by_contra h; push Not at h
      interval_cases p3' <;> (norm_num at P3)
    have hq4 : 151 ≤ p4 := by omega
    have hq5 : 157 ≤ s := by
      have : 153 ≤ s := by omega
      by_contra h; push Not at h
      interval_cases s <;> (norm_num at Sp)
    have := sig_ratio_7 (a1:=29) (a2:=31) (a3:=137) (a4:=139) (a5:=149) (a6:=151) (a7:=157)
      (by norm_num : Nat.Prime 29) (by norm_num : Nat.Prime 31) P1 P2 P3 P4 Sp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl hgt hq2 hq3 hq4 hq5 (by norm_num) (by norm_num)
      (e1:=e29) (e2:=e31) (e3:=e1) (e4:=e2) (e5:=e3') (e6:=e4) (e7:=hs_exp) (b5:=e5)
    have en0 : 9*5^e5*29^e29*31^e31*p1^e1*p2^e2*p3'^e3'*p4^e4*s^hs_exp = n := by rw [en]
    dsimp only at this; rw [en0] at this
    have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
  have hp1_cases : p1 = 37 ∨ p1 = 41 ∨ p1 = 43 ∨ p1 = 47 ∨ p1 = 53 ∨ p1 = 59 ∨ p1 = 61 ∨ p1 = 67 ∨ p1 = 71 ∨ p1 = 73 ∨ p1 = 79 ∨ p1 = 83 ∨ p1 = 89 ∨ p1 = 97 ∨ p1 = 101 ∨ p1 = 103 ∨ p1 = 107 ∨ p1 = 109 ∨ p1 = 113 ∨ p1 = 127 ∨ p1 = 131 := by
    have : p1 ∈ [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131] := by
      interval_cases p1 <;> first | decide | (exfalso; revert P1; decide)
    simpa using this
  rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hp2g : 41 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 43 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 47 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    by_cases hp4_sm : p4 ≤ 232813
    · rw [en] at top hw hdef
      exact box_2931_direct (p1:=37) (pMin:=41) (K:=31) (L:=23) (S:=7217265) (W:=232813)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM41
        P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
        ch_37 ct_37 (by rw [sg_37]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun M hM htop => by
          by_contra hc; push Not at hc
          have hM' : 79335 ≤ M := le_trans (by norm_num) hM
          have k1 : 7217265*79335 ≤ 7217265*M := Nat.mul_le_mul_left _ hM'
          have k2 : 24894857337 ≤ s := by omega
          have k3 : 7484175*79335*24894857337 ≤ 7484175*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
          have k4 : (10:ℕ)^21 ≤ 7484175*79335*24894857337 := by norm_num
          exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
        (fun _ => hp4_sm)
        t1_37_ok top hw hdef
    · push Not at hp4_sm
      have hp2_sm : p2 = 41 ∨ p2 = 43 := by
        by_contra hnot; push Not at hnot
        have hp2_47 : 47 ≤ p2 := by
          by_contra h; push Not at h
          interval_cases p2 <;> first | exact absurd P2 (by decide) | exact hnot.1 rfl | exact hnot.2 rfl | omega
        have hp3_53 : 53 ≤ p3' := by
          by_contra h; push Not at h
          interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 37 ≤ 37^e1 := Nat.le_self_pow (by omega) 37
        have h2_ : 47 ≤ p2^e2 := le_trans hp2_47 (Nat.le_self_pow (by omega) p2)
        have h3_ : 53 ≤ p3'^e3' := le_trans hp3_53 (Nat.le_self_pow (by omega) p3')
        have h4_ : 232814 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 232816 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have prod_le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 9 h5e) h29e) h31e) h1_) h2_) h3_) h4_) h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*37*47*53*232814*232816 := by norm_num
        rw [en] at top
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) top) (lt_irrefl _)
      rcases hp2_sm with rfl | rfl
      · rw [en] at top hw hdef
        exact box_37_p2_direct (S:=310609305) (W:=10019653)
          P2 (by norm_num) (by norm_num) P3 P4 Sp oP2 oP3 oP4 oS hp3_lo hp4_lo hs_lo
          he5 he29 he31 he1 he2 he3' he4 hhs ch_37_41 ct_37_41 (by rw [sg_37_41])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun htop => by
            by_contra hrgt; push Not at hrgt
            have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
            have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
            have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
            have h1_ : 37 ≤ 37^e1 := Nat.le_self_pow (by omega) 37
            have h2_ : 41 ≤ 41^e2 := Nat.le_self_pow (by omega) 41
            have h3_ : 43 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
            have h4_ : 10019654 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
            have h5_ : 10019656 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
            have prod_le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left 9 h5e) h29e) h31e) h1_) h2_) h3_) h4_) h5_
            have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*37*41*43*10019654*10019656 := by norm_num
            exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
          (fun M hM htop => by
            by_contra hc; push Not at hc
            have hM' : 1935 ≤ M := by norm_num at hM; exact hM
            have k1 : 310609305*1935 ≤ 310609305*M := Nat.mul_le_mul_left _ hM'
            have k2 : 26131695876 ≤ s := by omega
            have k3 : 306851175*1935*26131695876 ≤ 306851175*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
            have k4 : (10:ℕ)^21 ≤ 306851175*1935*26131695876 := by norm_num
            exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
          top hw hdef
      · rw [en] at top hw hdef
        exact box_37_p2_direct (S:=325043835) (W:=10485283)
          P2 (by norm_num) (by norm_num) P3 P4 Sp oP2 oP3 oP4 oS hp3_lo hp4_lo hs_lo
          he5 he29 he31 he1 he2 he3' he4 hhs ch_37_43 ct_37_43 (by rw [sg_37_43])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun htop => by
            by_contra hrgt; push Not at hrgt
            have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
            have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
            have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
            have h1_ : 37 ≤ 37^e1 := Nat.le_self_pow (by omega) 37
            have h2_ : 43 ≤ 43^e2 := Nat.le_self_pow (by omega) 43
            have h3_ : 47 ≤ p3'^e3' := le_trans (by
              by_contra h
              push Not at h
              have : p3' = 45 ∨ p3' = 46 := by omega
              rcases this with rfl | rfl <;> norm_num at P3) (Nat.le_self_pow (by omega) p3')
            have h4_ : 10485284 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
            have h5_ : 10485286 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
            have prod_le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left 9 h5e) h29e) h31e) h1_) h2_) h3_) h4_) h5_
            have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*37*43*47*10485284*10485286 := by norm_num
            exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
          (fun M hM htop => by
            by_contra hc; push Not at hc
            have hM' : 2115 ≤ M := by norm_num at hM; exact hM
            have k1 : 325043835*2115 ≤ 325043835*M := Nat.mul_le_mul_left _ hM'
            have k2 : 29889900478 ≤ s := by omega
            have k3 : 321819525*2115*29889900478 ≤ 321819525*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
            have k4 : (10:ℕ)^21 ≤ 321819525*2115*29889900478 := by norm_num
            exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
          top hw hdef
  · have hp2g : 43 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 47 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 53 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=41) (pMin:=43) (K:=31) (L:=23) (S:=7955685) (W:=256633)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM43
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_41 ct_41 (by rw [sg_41]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 90945 ≤ M := le_trans (by norm_num) hM
        have k1 : 7955685*90945 ≤ 7955685*M := Nat.mul_le_mul_left _ hM'
        have k2 : 31457816187 ≤ s := by omega
        have k3 : 8293275*90945*31457816187 ≤ 8293275*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 8293275*90945*31457816187 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 41 ≤ 41^e1 := Nat.le_self_pow (by omega) 41
        have h2_ : 43 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 47 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 256634 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 256636 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*41*43*47*256634*256636 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_41_ok top hw hdef
  · have hp2g : 47 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 53 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 59 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=43) (pMin:=47) (K:=31) (L:=23) (S:=8324895) (W:=268543)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM47
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_43 ct_43 (by rw [sg_43]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 117453 ≤ M := le_trans (by norm_num) hM
        have k1 : 8324895*117453 ≤ 8324895*M := Nat.mul_le_mul_left _ hM'
        have k2 : 42512343148 ≤ s := by omega
        have k3 : 8697825*117453*42512343148 ≤ 8697825*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 8697825*117453*42512343148 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 43 ≤ 43^e1 := Nat.le_self_pow (by omega) 43
        have h2_ : 47 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 53 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 268544 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 268546 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*43*47*53*268544*268546 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_43_ok top hw hdef
  · have hp2g : 53 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 59 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 61 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=47) (pMin:=53) (K:=31) (L:=23) (S:=9063315) (W:=292363)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM53
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_47 ct_47 (by rw [sg_47]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 166155 ≤ M := le_trans (by norm_num) hM
        have k1 : 9063315*166155 ≤ 9063315*M := Nat.mul_le_mul_left _ hM'
        have k2 : 65474569730 ≤ s := by omega
        have k3 : 9506925*166155*65474569730 ≤ 9506925*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 9506925*166155*65474569730 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 47 ≤ 47^e1 := Nat.le_self_pow (by omega) 47
        have h2_ : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 59 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 292364 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 292366 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*47*53*59*292364*292366 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_47_ok top hw hdef
  · have hp2g : 59 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=53) (pMin:=59) (K:=31) (L:=23) (S:=10170945) (W:=328093)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM59
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_53 ct_53 (by rw [sg_53]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 226737 ≤ M := le_trans (by norm_num) hM
        have k1 : 10170945*226737 ≤ 10170945*M := Nat.mul_le_mul_left _ hM'
        have k2 : 100266502454 ≤ s := by omega
        have k3 : 10720575*226737*100266502454 ≤ 10720575*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 10720575*226737*100266502454 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 53 ≤ 53^e1 := Nat.le_self_pow (by omega) 53
        have h2_ : 59 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 61 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 328094 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 328096 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*53*59*61*328094*328096 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_53_ok top hw hdef
  · have hp2g : 61 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=59) (pMin:=61) (K:=31) (L:=23) (S:=11278575) (W:=363823)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM61
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_59 ct_59 (by rw [sg_59]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 249795 ≤ M := le_trans (by norm_num) hM
        have k1 : 11278575*249795 ≤ 11278575*M := Nat.mul_le_mul_left _ hM'
        have k2 : 122492680091 ≤ s := by omega
        have k3 : 11934225*249795*122492680091 ≤ 11934225*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 11934225*249795*122492680091 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 59 ≤ 59^e1 := Nat.le_self_pow (by omega) 59
        have h2_ : 61 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 67 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 363824 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 363826 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*59*61*67*363824*363826 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_59_ok top hw hdef
  · have hp2g : 67 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=61) (pMin:=67) (K:=31) (L:=23) (S:=11647785) (W:=375733)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM67
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_61 ct_61 (by rw [sg_61]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 328233 ≤ M := le_trans (by norm_num) hM
        have k1 : 11647785*328233 ≤ 11647785*M := Nat.mul_le_mul_left _ hM'
        have k2 : 166225539734 ≤ s := by omega
        have k3 : 12338775*328233*166225539734 ≤ 12338775*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 12338775*328233*166225539734 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 61 ≤ 61^e1 := Nat.le_self_pow (by omega) 61
        have h2_ : 67 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 71 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 375734 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 375736 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*61*67*71*375734*375736 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_61_ok top hw hdef
  · have hp2g : 71 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 73 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 79 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=67) (pMin:=71) (K:=31) (L:=23) (S:=12755415) (W:=411463)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM71
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_67 ct_67 (by rw [sg_67]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 388725 ≤ M := le_trans (by norm_num) hM
        have k1 : 12755415*388725 ≤ 12755415*M := Nat.mul_le_mul_left _ hM'
        have k2 : 215580378080 ≤ s := by omega
        have k3 : 13552425*388725*215580378080 ≤ 13552425*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 13552425*388725*215580378080 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 67 ≤ 67^e1 := Nat.le_self_pow (by omega) 67
        have h2_ : 71 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 73 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 411464 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 411466 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*67*71*73*411464*411466 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_67_ok top hw hdef
  · have hp2g : 73 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 79 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 83 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=71) (pMin:=73) (K:=31) (L:=23) (S:=13493835) (W:=435283)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM73
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_71 ct_71 (by rw [sg_71]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 421575 ≤ M := le_trans (by norm_num) hM
        have k1 : 13493835*421575 ≤ 13493835*M := Nat.mul_le_mul_left _ hM'
        have k2 : 247333195221 ≤ s := by omega
        have k3 : 14361525*421575*247333195221 ≤ 14361525*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 14361525*421575*247333195221 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 71 ≤ 71^e1 := Nat.le_self_pow (by omega) 71
        have h2_ : 73 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 79 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 435284 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 435286 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*71*73*79*435284*435286 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_71_ok top hw hdef
  · have hp2g : 79 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 83 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 89 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=73) (pMin:=79) (K:=31) (L:=23) (S:=13863045) (W:=447193)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM79
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_73 ct_73 (by rw [sg_73]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 531117 ≤ M := le_trans (by norm_num) hM
        have k1 : 13863045*531117 ≤ 13863045*M := Nat.mul_le_mul_left _ hM'
        have k2 : 320126037880 ≤ s := by omega
        have k3 : 14766075*531117*320126037880 ≤ 14766075*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 14766075*531117*320126037880 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 73 ≤ 73^e1 := Nat.le_self_pow (by omega) 73
        have h2_ : 79 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 83 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 447194 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 447196 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*73*79*83*447194*447196 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_73_ok top hw hdef
  · have hp2g : 83 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 89 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 97 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=79) (pMin:=83) (K:=31) (L:=23) (S:=14970675) (W:=482923)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM83
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_79 ct_79 (by rw [sg_79]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 613785 ≤ M := le_trans (by norm_num) hM
        have k1 : 14970675*613785 ≤ 14970675*M := Nat.mul_le_mul_left _ hM'
        have k2 : 399511989341 ≤ s := by omega
        have k3 : 15979725*613785*399511989341 ≤ 15979725*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 15979725*613785*399511989341 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 79 ≤ 79^e1 := Nat.le_self_pow (by omega) 79
        have h2_ : 83 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 89 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 482924 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 482926 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*79*83*89*482924*482926 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_79_ok top hw hdef
  · have hp2g : 89 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 97 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 101 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=83) (pMin:=89) (K:=31) (L:=23) (S:=15709095) (W:=506743)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM89
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_83 ct_83 (by rw [sg_83]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 753207 ≤ M := le_trans (by norm_num) hM
        have k1 : 15709095*753207 ≤ 15709095*M := Nat.mul_le_mul_left _ hM'
        have k2 : 514443492071 ≤ s := by omega
        have k3 : 16788825*753207*514443492071 ≤ 16788825*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 16788825*753207*514443492071 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 83 ≤ 83^e1 := Nat.le_self_pow (by omega) 83
        have h2_ : 89 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 97 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 506744 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 506746 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*83*89*97*506744*506746 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_83_ok top hw hdef
  · have hp2g : 97 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 101 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 103 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=89) (pMin:=97) (K:=31) (L:=23) (S:=16816725) (W:=542473)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM97
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_89 ct_89 (by rw [sg_89]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 969903 ≤ M := le_trans (by norm_num) hM
        have k1 : 16816725*969903 ≤ 16816725*M := Nat.mul_le_mul_left _ hM'
        have k2 : 709156175115 ≤ s := by omega
        have k3 : 18002475*969903*709156175115 ≤ 18002475*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 18002475*969903*709156175115 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 89 ≤ 89^e1 := Nat.le_self_pow (by omega) 89
        have h2_ : 97 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 101 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 542474 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 542476 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*89*97*101*542474*542476 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_89_ok top hw hdef
  · have hp2g : 101 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 103 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 107 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=97) (pMin:=101) (K:=31) (L:=23) (S:=18293565) (W:=590113)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM101
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_97 ct_97 (by rw [sg_97]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1092315 ≤ M := le_trans (by norm_num) hM
        have k1 : 18293565*1092315 ≤ 18293565*M := Nat.mul_le_mul_left _ hM'
        have k2 : 868797193606 ≤ s := by omega
        have k3 : 19620675*1092315*868797193606 ≤ 19620675*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 19620675*1092315*868797193606 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 97 ≤ 97^e1 := Nat.le_self_pow (by omega) 97
        have h2_ : 101 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 103 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 590114 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 590116 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*97*101*103*590114*590116 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_97_ok top hw hdef
  · have hp2g : 103 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 107 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 109 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=101) (pMin:=103) (K:=31) (L:=23) (S:=19031985) (W:=613933)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM103
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_101 ct_101 (by rw [sg_101]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1157205 ≤ M := le_trans (by norm_num) hM
        have k1 : 19031985*1157205 ≤ 19031985*M := Nat.mul_le_mul_left _ hM'
        have k2 : 957561226169 ≤ s := by omega
        have k3 : 20429775*1157205*957561226169 ≤ 20429775*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 20429775*1157205*957561226169 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 101 ≤ 101^e1 := Nat.le_self_pow (by omega) 101
        have h2_ : 103 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 107 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 613934 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 613936 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*101*103*107*613934*613936 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_101_ok top hw hdef
  · have hp2g : 107 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 109 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 113 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=103) (pMin:=107) (K:=31) (L:=23) (S:=19401195) (W:=625843)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM107
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_103 ct_103 (by rw [sg_103]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1294593 ≤ M := le_trans (by norm_num) hM
        have k1 : 19401195*1294593 ≤ 19401195*M := Nat.mul_le_mul_left _ hM'
        have k2 : 1092028314722 ≤ s := by omega
        have k3 : 20834325*1294593*1092028314722 ≤ 20834325*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 20834325*1294593*1092028314722 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 103 ≤ 103^e1 := Nat.le_self_pow (by omega) 103
        have h2_ : 107 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 109 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 625844 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 625846 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*103*107*109*625844*625846 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_103_ok top hw hdef
  · have hp2g : 109 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 113 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 127 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=107) (pMin:=109) (K:=31) (L:=23) (S:=20139615) (W:=649663)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM109
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_107 ct_107 (by rw [sg_107]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1367187 ≤ M := le_trans (by norm_num) hM
        have k1 : 20139615*1367187 ≤ 20139615*M := Nat.mul_le_mul_left _ hM'
        have k2 : 1197157383173 ≤ s := by omega
        have k3 : 21643425*1367187*1197157383173 ≤ 21643425*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 21643425*1367187*1197157383173 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 107 ≤ 107^e1 := Nat.le_self_pow (by omega) 107
        have h2_ : 109 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 113 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 649664 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 649666 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*107*109*113*649664*649666 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_107_ok top hw hdef
  · have hp2g : 113 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 127 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 131 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=109) (pMin:=113) (K:=31) (L:=23) (S:=20508825) (W:=661573)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM113
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_109 ct_109 (by rw [sg_109]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1520415 ≤ M := le_trans (by norm_num) hM
        have k1 : 20508825*1520415 ≤ 20508825*M := Nat.mul_le_mul_left _ hM'
        have k2 : 1355735876624 ≤ s := by omega
        have k3 : 22047975*1520415*1355735876624 ≤ 22047975*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 22047975*1520415*1355735876624 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 109 ≤ 109^e1 := Nat.le_self_pow (by omega) 109
        have h2_ : 113 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 127 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 661574 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 661576 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*109*113*127*661574*661576 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_109_ok top hw hdef
  · have hp2g : 127 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 131 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 137 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=113) (pMin:=127) (K:=31) (L:=23) (S:=21247245) (W:=685393)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM127
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_113 ct_113 (by rw [sg_113]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 2146173 ≤ M := le_trans (by norm_num) hM
        have k1 : 21247245*2146173 ≤ 21247245*M := Nat.mul_le_mul_left _ hM'
        have k2 : 1982620154059 ≤ s := by omega
        have k3 : 22857075*2146173*1982620154059 ≤ 22857075*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 22857075*2146173*1982620154059 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 113 ≤ 113^e1 := Nat.le_self_pow (by omega) 113
        have h2_ : 127 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 131 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 685394 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 685396 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*113*127*131*685394*685396 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_113_ok top hw hdef
  · have hp2g : 131 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 137 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 139 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=127) (pMin:=131) (K:=31) (L:=23) (S:=23831715) (W:=768763)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM131
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_127 ct_127 (by rw [sg_127]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 2352105 ≤ M := le_trans (by norm_num) hM
        have k1 : 23831715*2352105 ≤ 23831715*M := Nat.mul_le_mul_left _ hM'
        have k2 : 2437160696089 ≤ s := by omega
        have k3 : 25688925*2352105*2437160696089 ≤ 25688925*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 25688925*2352105*2437160696089 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 127 ≤ 127^e1 := Nat.le_self_pow (by omega) 127
        have h2_ : 131 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 137 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 768764 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 768766 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*127*131*137*768764*768766 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_127_ok top hw hdef
  · have hp2g : 137 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 139 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 149 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    rw [en] at top hw hdef
    exact box_2931_direct (p1:=131) (pMin:=137) (K:=31) (L:=23) (S:=24570135) (W:=792583)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM137
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo he5 he29 he31 he1 he2 he3' he4 hhs
      ch_131 ct_131 (by rw [sg_131]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 2685063 ≤ M := le_trans (by norm_num) hM
        have k1 : 24570135*2685063 ≤ 24570135*M := Nat.mul_le_mul_left _ hM'
        have k2 : 2868363495368 ≤ s := by omega
        have k3 : 26498025*2685063*2868363495368 ≤ 26498025*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        have k4 : (10:ℕ)^21 ≤ 26498025*2685063*2868363495368 := by norm_num
        exact absurd (lt_of_le_of_lt (k4.trans k3) htop) (lt_irrefl _))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by omega) 29
        have h31e : 31 ≤ 31^e31 := Nat.le_self_pow (by omega) 31
        have h1_ : 131 ≤ 131^e1 := Nat.le_self_pow (by omega) 131
        have h2_ : 137 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 139 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 792584 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 792586 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 := Nat.mul_le_mul_left 9 h5e
        have hL1 := Nat.mul_le_mul hL0 h29e
        have hL2 := Nat.mul_le_mul hL1 h31e
        have hL3 := Nat.mul_le_mul hL2 h1_
        have hL4 := Nat.mul_le_mul hL3 h2_
        have hL5 := Nat.mul_le_mul hL4 h3_
        have hL6 := Nat.mul_le_mul hL5 h4_
        have prod_le := Nat.mul_le_mul hL6 h5_
        have hbig0 : (10:ℕ)^21 ≤ 9*25*29*31*131*137*139*792584*792586 := by norm_num
        exact absurd (lt_of_le_of_lt (hbig0.trans prod_le) htop) (lt_irrefl _))
      t1_131_ok top hw hdef
