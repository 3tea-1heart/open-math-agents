import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen/srchG/sig_ratio_7 framework for 3^2 * 5^e * 29^f * 37^g (depth-17 H1).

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

private def start0 : Finset ℕ := {111,87,75,45,37,29,25,15,9,5,3,1}
private lemma init0 : band start0 37 := by
  intro i lo hi
  change i+37 ≤ 442 at hi
  have u : i ≤ 405 := by omega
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
  · exact ⟨{1,3,5,9,29},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,37},by decide,by decide⟩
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
  · exact ⟨{1,3,9,15,37},by decide,by decide⟩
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
  · exact ⟨{5,9,25,37},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,37},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{3,5,15,25,37},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37},by decide,by decide⟩
  · exact ⟨{5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{3,9,15,29,37},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,37},by decide,by decide⟩
  · exact ⟨{1,5,25,29,37},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,37},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,37},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,37,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,37,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{3,9,15,29,37,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,37,45},by decide,by decide⟩
  · exact ⟨{1,5,25,29,37,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,75},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37,45},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,37,75},by decide,by decide⟩
  · exact ⟨{1,5,25,29,37,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,37,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,37,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,37,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,29,37,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,5,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37,45,87},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,5,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,75,111},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,75,111},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37,45,75,111},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37,45,87,111},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,45,75,111},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,75,87,111},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,45,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,5,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,9,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,75,87,111},by decide,by decide⟩
  · exact ⟨{3,9,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{5,9,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{5,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,37,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,37,45,75,87,111},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,15,25,37,45,75,87,111},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75,87,111},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75,87,111},by decide,by decide⟩
private lemma small_hits0 (E : ℕ) (h0 : 0 < E) (h1 : E < 37)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)) : hits start0 E := by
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

private def PL43 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41]
private lemma cop_PRM43 (p : ℕ) (hp : p.Prime) (h : 43 ≤ p) : Nat.gcd p 50708377254535 = 1 :=
  cop_PL PL43 (by decide) (by decide) hp h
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
    (hpM : 43 ≤ pMin) :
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
    (hp0 : pMin ≤ p0) (hpM : 43 ≤ pMin) (cpos : 0 < c) (cop : Nat.Coprime c R)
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
    (hpM : 43 ≤ pMin) (hEpos : 0 < E)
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
    (hpM : 43 ≤ pMin) (hEpos : 0 < E)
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

private lemma leaf_chk_aux {Bd c p0 R E : ℕ} (hp0 : 43 ≤ p0) (cpos : 0 < c)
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

private lemma leaf4_good {pMin dK E Bd : ℕ} (hpM : 43 ≤ pMin) (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) :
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

private lemma leaf5_good {pMin dK E Bd : ℕ} (hpM : 43 ≤ pMin) (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 47) :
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

private lemma leaf36_good {pMin dK Bd : ℕ} (hpM : 43 ≤ pMin) :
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


private def okm1_3 (p1 p2 p3 x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % p1 != 0 && x % p2 != 0 && x % p3 != 0
private def okm36_3 (p1 p2 p3 x : ℕ) : Bool := x % 4 != 0 && x % 5 != 0 && x % p1 != 0 && x % p2 != 0 && x % p3 != 0

private lemma okm1_3_true {p1 p2 p3 x N E sR : ℕ}
    (d3 : 3 ∣ N) (d5 : 5 ∣ N) (dp1 : p1 ∣ N) (dp2 : p2 ∣ N) (dp3 : p3 ∣ N)
    (eq : x * sR = 2*N + E) (h3 : ¬ 3 ∣ E) (h5 : ¬ 5 ∣ E) (hp1 : ¬ p1 ∣ E) (hp2 : ¬ p2 ∣ E) (hp3 : ¬ p3 ∣ E) :
    okm1_3 p1 p2 p3 x = true := by
  simp only [okm1_3, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨ndvd_of_eq d3 eq h3, ndvd_of_eq d5 eq h5⟩, ndvd_of_eq dp1 eq hp1⟩, ndvd_of_eq dp2 eq hp2⟩, ndvd_of_eq dp3 eq hp3⟩

private lemma okm36_3_true {p1 p2 p3 x N sR : ℕ}
    (oddN : Odd N) (d5 : 5 ∣ N) (dp1 : p1 ∣ N) (dp2 : p2 ∣ N) (dp3 : p3 ∣ N)
    (eq : x * sR = 2*N + 36) (hp1 : ¬ p1 ∣ 36) (hp2 : ¬ p2 ∣ 36) (hp3 : ¬ p3 ∣ 36) :
    okm36_3 p1 p2 p3 x = true := by
  simp only [okm36_3, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨ndvd4_of_eq oddN eq, ndvd_of_eq d5 eq (by norm_num)⟩, ndvd_of_eq dp1 eq hp1⟩, ndvd_of_eq dp2 eq hp2⟩, ndvd_of_eq dp3 eq hp3⟩

private lemma excl_29_37_gen {p1 pMin prm E a b c d R : ℕ}
    (hp1 : 41 ≤ p1) (hpM : 43 ≤ pMin)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (h1k : ∀ F0 S0 F1 S1 F2 S2 F3 S3,
      F0 = 9 * 5^(2+a) → S0 = 13 * geo 5 (2+a) →
      F1 = F0 * 29^(1+b) → S1 = S0 * geo 29 (1+b) →
      F2 = F1 * 37^(1+c) → S2 = S1 * geo 37 (1+c) →
      F3 = F2 * p1^(1+d) → S3 = S2 * geo p1 (1+d) →
      (!okm1_3 29 37 p1 S3 || srchG pMin prm (okm1_3 29 37 p1) (leaf4 (10^21)) (10^21) 3 F3 S3 pMin) = true)
    (h36k : ∀ F0 S0 F1 S1 F2 S2 F3 S3,
      F0 = 9 * 5^(2+a) → S0 = 13 * geo 5 (2+a) →
      F1 = F0 * 29^(1+b) → S1 = S0 * geo 29 (1+b) →
      F2 = F1 * 37^(1+c) → S2 = S1 * geo 37 (1+c) →
      F3 = F2 * p1^(1+d) → S3 = S2 * geo p1 (1+d) →
      (!okm36_3 29 37 p1 S3 || srchG pMin prm (okm36_3 29 37 p1) (leaf36 (10^21)) (10^21) 3 F3 S3 pMin) = true)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (oddN : Odd (9 * 5^(2+a) * 29^(1+b) * 37^(1+c) * p1^(1+d) * R))
    (hR : Rest 3 pMin R)
    (top : 9 * 5^(2+a) * 29^(1+b) * 37^(1+c) * p1^(1+d) * R < 10^21)
    (eqn : sig (9 * 5^(2+a) * 29^(1+b) * 37^(1+c) * p1^(1+d) * R) = 2 * (9 * 5^(2+a) * 29^(1+b) * 37^(1+c) * p1^(1+d) * R) + E)
    (defi : ∀ x ∈ (9 * 5^(2+a) * 29^(1+b) * 37^(1+c) * p1^(1+d) * R).properDivisors, sig x < 2*x) : False := by
  set F0 := 9 * 5^(2+a) with hF0
  set F1 := F0 * 29^(1+b) with hF1
  set F2 := F1 * 37^(1+c) with hF2
  set F3 := F2 * p1^(1+d) with hF3
  have dK : 3 * 5 * 29 * 37 * p1 ∣ F3 := by
    rw [hF3, hF2, hF1, hF0]
    have h1 : 3 ∣ 9 := ⟨3, by norm_num⟩
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h3 : 29 ∣ 29^(1+b) := dvd_pow_self 29 (by omega)
    have h4 : 37 ∣ 37^(1+c) := dvd_pow_self 37 (by omega)
    have h5 : p1 ∣ p1^(1+d) := dvd_pow_self p1 (by omega)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) h3) h4) h5
  have cpR : ∀ u, u.Prime → u < pMin → Nat.Coprime u R := fun u hu hlt =>
    (Nat.Prime.coprime_iff_not_dvd hu).mpr (rest_ndvd 3 pMin R hR u hu hlt)
  have cop : Nat.Coprime F3 R := by
    rw [hF3, hF2, hF1, hF0]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by omega)))
            (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by omega))))
          (Nat.Coprime.pow_left _ (cpR 29 (by norm_num) (by omega))))
        (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by omega))))
      (Nat.Coprime.pow_left _ (cpR p1 hP1 hRlt))
  have hsig0 : sig F0 = 13 * geo 5 (2+a) := by
    rw [hF0, sig_mul (Nat.Coprime.pow_right _ (by norm_num)), sig9, sig_pow_geo (by norm_num : Nat.Prime 5)]
  have hsig1 : sig F1 = sig F0 * geo 29 (1+b) := by
    rw [hF1]
    have cp : Nat.Coprime F0 (29^(1+b)) := Nat.Coprime.pow_right _ (by
      rw [hF0]
      exact Nat.Coprime.mul_left
        (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (by norm_num))
        (Nat.Coprime.pow_left _ (by norm_num)))
    rw [sig_mul cp, sig_pow_geo (by norm_num : Nat.Prime 29)]
  have hsig2 : sig F2 = sig F1 * geo 37 (1+c) := by
    rw [hF2]
    have cp : Nat.Coprime F1 (37^(1+c)) := Nat.Coprime.pow_right _ (by
      rw [hF1, hF0]
      exact Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (by norm_num))
          (Nat.Coprime.pow_left _ (by norm_num)))
        (Nat.Coprime.pow_left _ (by norm_num)))
    rw [sig_mul cp, sig_pow_geo (by norm_num : Nat.Prime 37)]
  have hsig3 : sig F3 = sig F2 * geo p1 (1+d) := by
    rw [hF3]
    have cp : Nat.Coprime F2 (p1^(1+d)) := Nat.Coprime.pow_right _ (by
      rw [hF2, hF1, hF0]
      exact Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega)))
            (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
          (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
        (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
    rw [sig_mul cp, sig_pow_geo hP1]
  have cpos : 0 < F3 := by rw [hF3, hF2, hF1, hF0]; have := hP1.pos; positivity
  have ok1 : ∀ {E0 : ℕ}, E0 = 2 ∨ E0 = 7 ∨ E0 = 11 ∨ E0 = 22 →
      (∀ c' R', 3 * 5 * 29 * 37 * p1 ∣ c' → (false = true → Odd (c' * R')) →
        sig (c' * R') = 2 * (c' * R') + E0 → Nat.Coprime c' R' → okm1_3 29 37 p1 (sig c') = true) := by
    intro E0 hE0 c' R' hd _ heq' cp'
    rw [sig_mul cp'] at heq'
    have d3 : 3 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨5*29*37*p1, by ring⟩ hd) R'
    have d5 : 5 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*29*37*p1, by ring⟩ hd) R'
    have d29 : 29 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*37*p1, by ring⟩ hd) R'
    have d37 : 37 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*29*p1, by ring⟩ hd) R'
    have dp1 : p1 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*29*37, by ring⟩ hd) R'
    exact okm1_3_true d3 d5 d29 d37 dp1 heq' (by omega) (by omega)
      (fun hd' => by have := Nat.le_of_dvd (by omega) hd'; omega)
      (fun hd' => by have := Nat.le_of_dvd (by omega) hd'; omega)
      (fun hd' => by have := Nat.le_of_dvd (by omega) hd'; omega)
  have run1 : ∀ {E0 : ℕ}, E0 = 2 ∨ E0 = 7 ∨ E0 = 11 ∨ E0 = 22 →
      sig (F3 * R) = 2 * (F3 * R) + E0 → False := by
    intro E0 hE0 heq0
    have hok0 := ok1 hE0 F3 R dK (by simp) heq0 cop
    have hl := h1k F0 (sig F0) F1 (sig F1) F2 (sig F2) F3 (sig F3) hF0 hsig0 hF1 hsig1 hF2 hsig2 hF3 hsig3
    rw [hok0] at hl; simp only [Bool.not_true, Bool.false_or] at hl
    exact srchG_good (dK := 3*5*29*37*p1) (E := E0) (oddReq := false) hpM (by rcases hE0 with rfl|rfl|rfl|rfl <;> norm_num)
      hcopPrm (ok1 hE0) (leaf4_good hpM hE0) 3 F3 pMin R hl le_rfl cpos dK (by simp) cop hR top heq0 defi
  rcases hE with rfl | rfl | rfl | rfl | rfl
  · exact run1 (Or.inl rfl) eqn
  · exact run1 (Or.inr (Or.inl rfl)) eqn
  · exact run1 (Or.inr (Or.inr (Or.inl rfl))) eqn
  · exact run1 (Or.inr (Or.inr (Or.inr rfl))) eqn
  · have ok36 : ∀ c' R', 3 * 5 * 29 * 37 * p1 ∣ c' → (true = true → Odd (c' * R')) →
        sig (c' * R') = 2 * (c' * R') + 36 → Nat.Coprime c' R' → okm36_3 29 37 p1 (sig c') = true := by
      intro c' R' hd hodd' heq' cp'
      rw [sig_mul cp'] at heq'
      have d5 : 5 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*29*37*p1, by ring⟩ hd) R'
      have d29 : 29 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*37*p1, by ring⟩ hd) R'
      have d37 : 37 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*29*p1, by ring⟩ hd) R'
      have dp1 : p1 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*29*37, by ring⟩ hd) R'
      exact okm36_3_true (hodd' rfl) d5 d29 d37 dp1 heq' (by norm_num) (by norm_num)
        (fun hd' => by have := Nat.le_of_dvd (by norm_num) hd'; omega)
    have hok0 := ok36 F3 R dK (fun _ => oddN) eqn cop
    have hl := h36k F0 (sig F0) F1 (sig F1) F2 (sig F2) F3 (sig F3) hF0 hsig0 hF1 hsig1 hF2 hsig2 hF3 hsig3
    rw [hok0] at hl; simp only [Bool.not_true, Bool.false_or] at hl
    exact srchG_good (dK := 3*5*29*37*p1) (E := 36) (oddReq := true) hpM (by norm_num)
      hcopPrm ok36 (leaf36_good hpM) 3 F3 pMin R hl le_rfl cpos dK (fun _ => oddN) cop hR top eqn defi

set_option maxHeartbeats 2000000 in
private lemma box_29_37_direct {p1 pMin prm K L S W a b c d e f g i p q t s : ℕ}
    (hp1_lo : 41 ≤ p1) (hpM_lo : 43 ≤ pMin)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (hL37 : L = 37) (hK_lo : 41 ≤ K) (hK_hi : K ≤ 41)
    (hcopPrm : ∀ u, u.Prime → pMin ≤ u → Nat.gcd u prm = 1)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Sp : s.Prime)
    (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oS : Odd s)
    (hp : pMin ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hs : t+2 ≤ s) (hs55 : 55 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hi : 0 < i)
    (ds : List ℕ) (cert : testChain (9*25*29*37*p1) K L S 0 0 ds = true)
    (hS : S + 9*25*29*37*p1 ≤ sig (9*25*29*37*p1))
    (hstep : K*W + 2*L ≤ S)
    (hcap1 : 9*25*29*37*p1 + 6*L ≤ 3*S)
    (hcap2 : 9*25*29*37*p1 + 56*L ≤ 54*S)
    (hbig : ∀ M, pMin*(pMin+2)*(pMin+4) ≤ M → 9*25*29*37*p1 * M * s < 10^21 → (s+2)*L ≤ S*M)
    (ht_le : 9*5^a*29^b*37^c*p1^d*p^e*q^f*t^g*s^i < 10^21 → t ≤ W)
    (t1_ok : eLoop (10^21) (9*29*37*p1*pMin^4) 5 9 13 (fun F0 S0 =>
      eLoop (10^21) (F0*37*p1*pMin^4) 29 F0 S0 (fun F1 S1 =>
        eLoop (10^21) (F1*p1*pMin^4) 37 F1 S1 (fun F2 S2 =>
          eLoop (10^21) (F2*pMin^4) p1 F2 S2 (fun F3 S3 =>
            !okm1_3 29 37 p1 S3 || srchG pMin prm (okm1_3 29 37 p1) (leaf4 (10^21)) (10^21) 3 F3 S3 pMin)
          40 (p1^1) (geo p1 1))
        40 (37^1) (geo 37 1))
      40 (29^1) (geo 29 1))
      40 (5^2) (geo 5 2) = true)
    (t36_ok : eLoop (10^21) (9*29*37*p1*pMin^4) 5 9 13 (fun F0 S0 =>
      eLoop (10^21) (F0*37*p1*pMin^4) 29 F0 S0 (fun F1 S1 =>
        eLoop (10^21) (F1*p1*pMin^4) 37 F1 S1 (fun F2 S2 =>
          eLoop (10^21) (F2*pMin^4) p1 F2 S2 (fun F3 S3 =>
            !okm36_3 29 37 p1 S3 || srchG pMin prm (okm36_3 29 37 p1) (leaf36 (10^21)) (10^21) 3 F3 S3 pMin)
          40 (p1^1) (geo p1 1))
        40 (37^1) (geo 37 1))
      40 (29^1) (geo 29 1))
      40 (5^2) (geo 5 2) = true)
    (top : 9*5^a*29^b*37^c*p1^d*p^e*q^f*t^g*s^i < 10^21)
    (hw : (9*5^a*29^b*37^c*p1^d*p^e*q^f*t^g*s^i).Weird)
    (hdef : ∀ x ∈ (9*5^a*29^b*37^c*p1^d*p^e*q^f*t^g*s^i).properDivisors, x.Deficient) : False := by
  subst hL37
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have htg : t ≤ t^g := Nat.le_self_pow (by omega) t
  have hsi : s ≤ s^i := Nat.le_self_pow (by omega) s
  set B := 9*25*29*37*p1 with hB
  set M := 5^a'*29^b'*37^c'*p1^d'*p^e*q^f*t^g with hM
  have en : 9*5^(a'+2)*29^(b'+1)*37^(c'+1)*p1^(d'+1)*p^e*q^f*t^g*s^i = B * M * s^i := by simp only [hB, hM]; ring
  have Mpos : 0 < M := by simp only [hM]; have := hP1.pos; have := P.pos; have := Q.pos; have := T.pos; positivity
  have Mge : pMin*(pMin+2)*(pMin+4) ≤ M := by
    have h3 : pMin*(pMin+2)*(pMin+4) ≤ p*q*t :=
      Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    have h4 : p*q*t ≤ p^e*q^f*t^g :=
      Nat.mul_le_mul (Nat.mul_le_mul hpe hqf) htg
    have h12 : 1 ≤ 5^a'*29^b'*37^c'*p1^d' := Nat.one_le_iff_ne_zero.mpr (by have := hP1.pos; positivity)
    have h5 : p^e*q^f*t^g ≤ M := by
      calc p^e*q^f*t^g = 1 * (p^e*q^f*t^g) := by ring
        _ ≤ (5^a'*29^b'*37^c'*p1^d') * (p^e*q^f*t^g) := Nat.mul_le_mul_right _ h12
        _ = M := by rw [hM]; ring
    exact le_trans h3 (le_trans h4 h5)
  have htW : t ≤ W := ht_le top
  have mx : bounded W M := by
    simp only [hM]
    have h5W : 5 ≤ W := by
      by_contra hlt; push Not at hlt
      have : t ≤ 4 := le_trans htW (by omega)
      omega
    have h29W : 29 ≤ W := by
      by_contra hlt; push Not at hlt
      have : t ≤ 28 := le_trans htW (by omega)
      omega
    have h37W : 37 ≤ W := by
      by_contra hlt; push Not at hlt
      have : t ≤ 36 := le_trans htW (by omega)
      omega
    have hp1W : p1 ≤ W := by omega
    have hpW : p ≤ W := by omega
    have hqW : q ≤ W := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (le_trans h5W (by omega)) _)
      (bound_pwr (by norm_num) (le_trans h29W (by omega)) _))
      (bound_pwr (by norm_num) (le_trans h37W (by omega)) _))
      (bound_pwr hP1 (le_trans hp1W (by omega)) _))
      (bound_pwr P hpW _))
      (bound_pwr Q hqW _))
      (bound_pwr T htW _)
  have topBM : B*M*s^i < 10^21 := by rw [← en]; exact top
  have big : (s+2)*37 ≤ S*M := hbig M Mge (lt_of_le_of_lt (Nat.mul_le_mul_left (B*M) hsi) topBM)
  have oP1 : Odd p1 := hP1.odd_of_ne_two (by omega)
  have oB : Odd B := by
    rw [hB]
    exact Odd.mul (by norm_num : Odd (9*25*29*37)) oP1
  have cop : Nat.Coprime (B*M) s := by
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have cp1S : Nat.Coprime p1 s := (Nat.coprime_primes hP1 Sp).mpr (by omega)
    have c3S : Nat.Coprime 3 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c5S : Nat.Coprime 5 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c29S : Nat.Coprime 29 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c37S : Nat.Coprime 37 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    rw [show B*M = 3^2*5^2*29*37*p1*(5^a'*29^b'*37^c'*p1^d'*p^e*q^f*t^g) by simp only [hB, hM]; ring]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 2 c3S) (Nat.Coprime.pow_left 2 c5S))
        c29S) c37S) cp1S)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ c5S) (Nat.Coprime.pow_left _ c29S))
        (Nat.Coprime.pow_left _ c37S)) (Nat.Coprime.pow_left _ cp1S))
        (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS))
        (Nat.Coprime.pow_left _ ctS))
  have oddm : Odd (B*M) := by
    rw [hM]
    exact Odd.mul oB
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
        (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow (by decide)))
        (Odd.pow oP1)) (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT))
  have oddN : Odd (B*M*s^i) := Odd.mul oddm (Odd.pow oS)
  have defi : ∀ x ∈ (B*M*s^i).properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x (en.symm ▸ hx))
  have sb : ∀ x ∈ start0, x ∣ B ∧ x < B := by
    intro x hx
    have h0 : x ∣ 9*25*29*37 ∧ x < 9*25*29*37 := by
      simp only [start0, mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨dvd_mul_of_dvd_left h0.1 p1, lt_of_lt_of_le h0.2 (Nat.le_mul_of_pos_right _ hP1.pos)⟩
  have wi : K + 2*37 ≤ wt start0 := by
    have : wt start0 = 442 := by decide
    omega
  have getFull : ∀ z : Finset ℕ, K + 2*37 ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x + 2*37 ≤ wt z → x ∈ z) → S*M ≤ wt z :=
    fun z hz cl => extendChain cl hz hstep ds cert mx Mpos
  have small : ∀ E : ℕ, 0 < E → E < 37 → 2*(B*M*s^i)+E = sig (B*M*s^i) → hits start0 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36
    · exfalso
      have hR3 : Rest 3 pMin (p^e*q^f*t^g*s^i) := by
        rw [show p^e*q^f*t^g*s^i = p^e*(q^f*(t^g*s^i)) by ring]
        exact rest_succ P hp he (rest_succ Q hq hf (rest_succ T ht hg (rest_zero Sp (by omega) hi)))
      have en' : 9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')*(p^e*q^f*t^g*s^i) = B*M*s^i := by simp only [hB, hM]; ring
      have top' : 9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')*(p^e*q^f*t^g*s^i) < 10^21 := by rw [en', ← en]; exact top
      have Rge : pMin^4 ≤ p^e*q^f*t^g*s^i := rest_ge 3 pMin _ hR3
      have h29_ : 29 ≤ 29^(1+b') := Nat.le_self_pow (by omega) 29
      have h37_ : 37 ≤ 37^(1+c') := Nat.le_self_pow (by omega) 37
      have hp1_ : p1 ≤ p1^(1+d') := Nat.le_self_pow (by omega) p1
      have b0 : 9*29*37*p1*pMin^4*5^(2+a') < 10^21 := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')) h29_) h37_) hp1_) Rge
        calc 9*29*37*p1*pMin^4*5^(2+a') = 9*5^(2+a')*29*37*p1*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')*(p^e*q^f*t^g*s^i) := hmul
          _ < 10^21 := top'
      have b1 : (9*5^(2+a'))*37*p1*pMin^4*29^(1+b') < 10^21 := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b')) h37_) hp1_) Rge
        calc (9*5^(2+a'))*37*p1*pMin^4*29^(1+b') = 9*5^(2+a')*29^(1+b')*37*p1*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')*(p^e*q^f*t^g*s^i) := hmul
          _ < 10^21 := top'
      have b2 : (9*5^(2+a')*29^(1+b'))*p1*pMin^4*37^(1+c') < 10^21 := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b')*37^(1+c')) hp1_) Rge
        calc (9*5^(2+a')*29^(1+b'))*p1*pMin^4*37^(1+c') = 9*5^(2+a')*29^(1+b')*37^(1+c')*p1*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')*(p^e*q^f*t^g*s^i) := hmul
          _ < 10^21 := top'
      have b3 : (9*5^(2+a')*29^(1+b')*37^(1+c'))*pMin^4*p1^(1+d') < 10^21 := by
        have hmul := Nat.mul_le_mul_left (9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')) Rge
        calc (9*5^(2+a')*29^(1+b')*37^(1+c'))*pMin^4*p1^(1+d') = 9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')*pMin^4 := by ring
          _ ≤ 9*5^(2+a')*29^(1+b')*37^(1+c')*p1^(1+d')*(p^e*q^f*t^g*s^i) := hmul
          _ < 10^21 := top'
      have h1k : ∀ F0 S0 F1 S1 F2 S2 F3 S3,
          F0 = 9*5^(2+a') → S0 = 13*geo 5 (2+a') →
          F1 = F0*29^(1+b') → S1 = S0*geo 29 (1+b') →
          F2 = F1*37^(1+c') → S2 = S1*geo 37 (1+c') →
          F3 = F2*p1^(1+d') → S3 = S2*geo p1 (1+d') →
          (!okm1_3 29 37 p1 S3 || srchG pMin prm (okm1_3 29 37 p1) (leaf4 (10^21)) (10^21) 3 F3 S3 pMin) = true := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
        have s0 := eLoop_sound (by norm_num) 40 2 t1_ok a' b0
        have s1 := eLoop_sound (by norm_num) 40 1 s0 b' b1
        have s2 := eLoop_sound (by norm_num) 40 1 s1 c' b2
        exact eLoop_sound (by omega) 40 1 s2 d' b3
      have h36k : ∀ F0 S0 F1 S1 F2 S2 F3 S3,
          F0 = 9*5^(2+a') → S0 = 13*geo 5 (2+a') →
          F1 = F0*29^(1+b') → S1 = S0*geo 29 (1+b') →
          F2 = F1*37^(1+c') → S2 = S1*geo 37 (1+c') →
          F3 = F2*p1^(1+d') → S3 = S2*geo p1 (1+d') →
          (!okm36_3 29 37 p1 S3 || srchG pMin prm (okm36_3 29 37 p1) (leaf36 (10^21)) (10^21) 3 F3 S3 pMin) = true := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
        have s0 := eLoop_sound (by norm_num) 40 2 t36_ok a' b0
        have s1 := eLoop_sound (by norm_num) 40 1 s0 b' b1
        have s2 := eLoop_sound (by norm_num) 40 1 s1 c' b2
        exact eLoop_sound (by omega) 40 1 s2 d' b3
      exact excl_29_37_gen hp1_lo hpM_lo hcopPrm h1k h36k hE hP1 hRlt
        (en' ▸ oddN) hR3 top' (en' ▸ heq.symm) (en' ▸ defi)
    · exact small_hits0 E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := B) (K := K) (L := 37) (S := S)
    Sp cop hi hs55 Mpos oddm (by norm_num) hS hcap1 hcap2 big getFull start0 sb init0 wi small hw hdef


private def ch_41 : List ℕ := [1,3,5,9,15,25,29,37,41,45,75,87,111,123,145,185,205,225,261,333,369,435,555,615,725,925,1025,1073,1189,1305,1517,1665,1845,2175,2775,3075,3219,3567,4551,5365,5945,6525,7585,8325,9225,9657,10701,13653,16095,17835,22755,26825,29725,37925,43993,48285,53505,68265,80475,89175,113775,131979,219965,241425,267525,341325,395937,659895,1099825,1979685,3299475]
private lemma ct_41 : testChain 9898425 41 37 9397215 0 0 ch_41 = true := by decide +kernel
private lemma sg_41 : sig 9898425 = 19295640 := by
  change sig (9*25*29*37*41) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 41),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 41)]
private def t1_41 : Bool :=
  eLoop (10^21) (9*29*37*41*43^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*41*43^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*41*43^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*43^4) 41 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 41 S3 || srchG 43 50708377254535 (okm1_3 29 37 41) (leaf4 (10^21)) (10^21) 3 F3 S3 43)
        40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_41_ok : t1_41 = true := by decide +kernel
private def t36_41 : Bool :=
  eLoop (10^21) (9*29*37*41*43^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*41*43^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*41*43^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*43^4) 41 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 41 S3 || srchG 43 50708377254535 (okm36_3 29 37 41) (leaf36 (10^21)) (10^21) 3 F3 S3 43)
        40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_41_ok : t36_41 = true := by decide +kernel


private def ch_43 : List ℕ := [1,3,5,9,15,25,29,37,43,45,75,87,111,129,145,185,215,225,261,333,387,435,555,645,725,925,1073,1075,1247,1305,1591,1665,1935,2175,2775,3219,3225,3741,4773,5365,6235,6525,7955,8325,9657,9675,11223,14319,16095,18705,23865,26825,31175,39775,46139,48285,56115,71595,80475,93525,119325,138417,230695,241425,280575,357975,415251,692085,1153475,2076255,3460425]
private lemma ct_43 : testChain 10381275 41 37 9833205 0 0 ch_43 = true := by decide +kernel
private lemma sg_43 : sig 10381275 = 20214480 := by
  change sig (9*25*29*37*43) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 43),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 43)]
private def t1_43 : Bool :=
  eLoop (10^21) (9*29*37*43*47^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*43*47^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*43*47^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*47^4) 43 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 43 S3 || srchG 47 2180460221945005 (okm1_3 29 37 43) (leaf4 (10^21)) (10^21) 3 F3 S3 47)
        40 (43^1) (geo 43 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_ok : t1_43 = true := by decide +kernel
private def t36_43 : Bool :=
  eLoop (10^21) (9*29*37*43*47^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*43*47^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*43*47^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*47^4) 43 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 43 S3 || srchG 47 2180460221945005 (okm36_3 29 37 43) (leaf36 (10^21)) (10^21) 3 F3 S3 47)
        40 (43^1) (geo 43 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_43_ok : t36_43 = true := by decide +kernel


private def ch_47 : List ℕ := [1,3,5,9,15,25,29,37,45,47,75,87,111,141,145,185,225,235,261,333,423,435,555,705,725,925,1073,1175,1305,1363,1665,1739,2115,2175,2775,3219,3525,4089,5217,5365,6525,6815,8325,8695,9657,10575,12267,15651,16095,20445,26085,26825,34075,43475,48285,50431,61335,78255,80475,102225,130425,151293,241425,252155,306675,391275,453879,756465,1260775,2269395,3782325]
private lemma ct_47 : testChain 11346975 41 37 10705185 0 0 ch_47 = true := by decide +kernel
private lemma sg_47 : sig 11346975 = 22052160 := by
  change sig (9*25*29*37*47) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 47),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 47)]
private def t1_47 : Bool :=
  eLoop (10^21) (9*29*37*47*53^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*47*53^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*47*53^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*53^4) 47 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 47 S3 || srchG 53 102481630431415235 (okm1_3 29 37 47) (leaf4 (10^21)) (10^21) 3 F3 S3 53)
        40 (47^1) (geo 47 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_47_ok : t1_47 = true := by decide +kernel
private def t36_47 : Bool :=
  eLoop (10^21) (9*29*37*47*53^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*47*53^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*47*53^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*53^4) 47 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 47 S3 || srchG 53 102481630431415235 (okm36_3 29 37 47) (leaf36 (10^21)) (10^21) 3 F3 S3 53)
        40 (47^1) (geo 47 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_47_ok : t36_47 = true := by decide +kernel


private def ch_53 : List ℕ := [1,3,5,9,15,25,29,37,45,53,75,87,111,145,159,185,225,261,265,333,435,477,555,725,795,925,1073,1305,1325,1537,1665,1961,2175,2385,2775,3219,3975,4611,5365,5883,6525,7685,8325,9657,9805,11925,13833,16095,17649,23055,26825,29415,38425,48285,49025,56869,69165,80475,88245,115275,147075,170607,241425,284345,345825,441225,511821,853035,1421725,2559105,4265175]
private lemma ct_53 : testChain 12795525 41 37 12013155 0 0 ch_53 = true := by decide +kernel
private lemma sg_53 : sig 12795525 = 24808680 := by
  change sig (9*25*29*37*53) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 53),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 53)]
private def t1_53 : Bool :=
  eLoop (10^21) (9*29*37*53*59^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*53*59^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*53*59^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*59^4) 53 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 53 S3 || srchG 59 5431526412865007455 (okm1_3 29 37 53) (leaf4 (10^21)) (10^21) 3 F3 S3 59)
        40 (53^1) (geo 53 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_53_ok : t1_53 = true := by decide +kernel
private def t36_53 : Bool :=
  eLoop (10^21) (9*29*37*53*59^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*53*59^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*53*59^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*59^4) 53 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 53 S3 || srchG 59 5431526412865007455 (okm36_3 29 37 53) (leaf36 (10^21)) (10^21) 3 F3 S3 59)
        40 (53^1) (geo 53 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_53_ok : t36_53 = true := by decide +kernel


private def ch_59 : List ℕ := [1,3,5,9,15,25,29,37,45,59,75,87,111,145,177,185,225,261,295,333,435,531,555,725,885,925,1073,1305,1475,1665,1711,2175,2183,2655,2775,3219,4425,5133,5365,6525,6549,8325,8555,9657,10915,13275,15399,16095,19647,25665,26825,32745,42775,48285,54575,63307,76995,80475,98235,128325,163725,189921,241425,316535,384975,491175,569763,949605,1582675,2848815,4748025]
private lemma ct_59 : testChain 14244075 41 37 13321125 0 0 ch_59 = true := by decide +kernel
private lemma sg_59 : sig 14244075 = 27565200 := by
  change sig (9*25*29*37*59) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 59),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 59)]
private def t1_59 : Bool :=
  eLoop (10^21) (9*29*37*59*61^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*59*61^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*59*61^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*61^4) 59 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 59 S3 || srchG 61 320460058359035439845 (okm1_3 29 37 59) (leaf4 (10^21)) (10^21) 3 F3 S3 61)
        40 (59^1) (geo 59 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_59_ok : t1_59 = true := by decide +kernel
private def t36_59 : Bool :=
  eLoop (10^21) (9*29*37*59*61^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*59*61^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*59*61^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*61^4) 59 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 59 S3 || srchG 61 320460058359035439845 (okm36_3 29 37 59) (leaf36 (10^21)) (10^21) 3 F3 S3 61)
        40 (59^1) (geo 59 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_59_ok : t36_59 = true := by decide +kernel


private def ch_61 : List ℕ := [1,3,5,9,15,25,29,37,45,61,75,87,111,145,183,185,225,261,305,333,435,549,555,725,915,925,1073,1305,1525,1665,1769,2175,2257,2745,2775,3219,4575,5307,5365,6525,6771,8325,8845,9657,11285,13725,15921,16095,20313,26535,26825,33855,44225,48285,56425,65453,79605,80475,101565,132675,169275,196359,241425,327265,398025,507825,589077,981795,1636325,2945385,4908975]
private lemma ct_61 : testChain 14726925 41 37 13757115 0 0 ch_61 = true := by decide +kernel
private lemma sg_61 : sig 14726925 = 28484040 := by
  change sig (9*25*29*37*61) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 61),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 61)]
private def t1_61 : Bool :=
  eLoop (10^21) (9*29*37*61*67^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*61*67^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*61*67^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*67^4) 61 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 61 S3 || srchG 67 19548063559901161830545 (okm1_3 29 37 61) (leaf4 (10^21)) (10^21) 3 F3 S3 67)
        40 (61^1) (geo 61 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_61_ok : t1_61 = true := by decide +kernel
private def t36_61 : Bool :=
  eLoop (10^21) (9*29*37*61*67^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*61*67^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*61*67^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*67^4) 61 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 61 S3 || srchG 67 19548063559901161830545 (okm36_3 29 37 61) (leaf36 (10^21)) (10^21) 3 F3 S3 67)
        40 (61^1) (geo 61 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_61_ok : t36_61 = true := by decide +kernel


private def ch_67 : List ℕ := [1,3,5,9,15,25,29,37,45,67,75,87,111,145,185,201,225,261,333,335,435,555,603,725,925,1005,1073,1305,1665,1675,1943,2175,2479,2775,3015,3219,5025,5365,5829,6525,7437,8325,9657,9715,12395,15075,16095,17487,22311,26825,29145,37185,48285,48575,61975,71891,80475,87435,111555,145725,185925,215673,241425,359455,437175,557775,647019,1078365,1797275,3235095,5391825]
private lemma ct_67 : testChain 16175475 41 37 15065085 0 0 ch_67 = true := by decide +kernel
private lemma sg_67 : sig 16175475 = 31240560 := by
  change sig (9*25*29*37*67) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 67),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 67)]
private def t1_67 : Bool :=
  eLoop (10^21) (9*29*37*67*71^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*67*71^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*67*71^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*71^4) 67 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 67 S3 || srchG 71 1309720258513377842646515 (okm1_3 29 37 67) (leaf4 (10^21)) (10^21) 3 F3 S3 71)
        40 (67^1) (geo 67 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_67_ok : t1_67 = true := by decide +kernel
private def t36_67 : Bool :=
  eLoop (10^21) (9*29*37*67*71^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*67*71^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*67*71^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*71^4) 67 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 67 S3 || srchG 71 1309720258513377842646515 (okm36_3 29 37 67) (leaf36 (10^21)) (10^21) 3 F3 S3 71)
        40 (67^1) (geo 67 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_67_ok : t36_67 = true := by decide +kernel


private def ch_71 : List ℕ := [1,3,5,9,15,25,29,37,45,71,75,87,111,145,185,213,225,261,333,355,435,555,639,725,925,1065,1073,1305,1665,1775,2059,2175,2627,2775,3195,3219,5325,5365,6177,6525,7881,8325,9657,10295,13135,15975,16095,18531,23643,26825,30885,39405,48285,51475,65675,76183,80475,92655,118215,154425,197025,228549,241425,380915,463275,591075,685647,1142745,1904575,3428235,5713725]
private lemma ct_71 : testChain 17141175 41 37 15937065 0 0 ch_71 = true := by decide +kernel
private lemma sg_71 : sig 17141175 = 33078240 := by
  change sig (9*25*29*37*71) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 71),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 71)]
private def t1_71 : Bool :=
  eLoop (10^21) (9*29*37*71*73^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*71*73^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*71*73^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*73^4) 71 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 71 S3 || srchG 73 92990138354449826827902565 (okm1_3 29 37 71) (leaf4 (10^21)) (10^21) 3 F3 S3 73)
        40 (71^1) (geo 71 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_71_ok : t1_71 = true := by decide +kernel
private def t36_71 : Bool :=
  eLoop (10^21) (9*29*37*71*73^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*71*73^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*71*73^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*73^4) 71 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 71 S3 || srchG 73 92990138354449826827902565 (okm36_3 29 37 71) (leaf36 (10^21)) (10^21) 3 F3 S3 73)
        40 (71^1) (geo 71 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_71_ok : t36_71 = true := by decide +kernel


private def ch_73 : List ℕ := [1,3,5,9,15,25,29,37,45,73,75,87,111,145,185,219,225,261,333,365,435,555,657,725,925,1073,1095,1305,1665,1825,2117,2175,2701,2775,3219,3285,5365,5475,6351,6525,8103,8325,9657,10585,13505,16095,16425,19053,24309,26825,31755,40515,48285,52925,67525,78329,80475,95265,121545,158775,202575,234987,241425,391645,476325,607725,704961,1174935,1958225,3524805,5874675]
private lemma ct_73 : testChain 17624025 41 37 16373055 0 0 ch_73 = true := by decide +kernel
private lemma sg_73 : sig 17624025 = 33997080 := by
  change sig (9*25*29*37*73) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 73),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 73)]
private def t1_73 : Bool :=
  eLoop (10^21) (9*29*37*73*79^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*73*79^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*73*79^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*79^4) 73 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 73 S3 || srchG 79 6788280099874837358436887245 (okm1_3 29 37 73) (leaf4 (10^21)) (10^21) 3 F3 S3 79)
        40 (73^1) (geo 73 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_73_ok : t1_73 = true := by decide +kernel
private def t36_73 : Bool :=
  eLoop (10^21) (9*29*37*73*79^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*73*79^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*73*79^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*79^4) 73 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 73 S3 || srchG 79 6788280099874837358436887245 (okm36_3 29 37 73) (leaf36 (10^21)) (10^21) 3 F3 S3 79)
        40 (73^1) (geo 73 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_73_ok : t36_73 = true := by decide +kernel


private def ch_79 : List ℕ := [1,3,5,9,15,25,29,37,45,75,79,87,111,145,185,225,237,261,333,395,435,555,711,725,925,1073,1185,1305,1665,1975,2175,2291,2775,2923,3219,3555,5365,5925,6525,6873,8325,8769,9657,11455,14615,16095,17775,20619,26307,26825,34365,43845,48285,57275,73075,80475,84767,103095,131535,171825,219225,241425,254301,423835,515475,657675,762903,1271505,2119175,3814515,6357525]
private lemma ct_79 : testChain 19072575 41 37 17681025 0 0 ch_79 = true := by decide +kernel
private lemma sg_79 : sig 19072575 = 36753600 := by
  change sig (9*25*29*37*79) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 79),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 79)]
private def t1_79 : Bool :=
  eLoop (10^21) (9*29*37*79*83^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*79*83^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*79*83^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*83^4) 79 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 79 S3 || srchG 83 536274127890112151316514092355 (okm1_3 29 37 79) (leaf4 (10^21)) (10^21) 3 F3 S3 83)
        40 (79^1) (geo 79 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_79_ok : t1_79 = true := by decide +kernel
private def t36_79 : Bool :=
  eLoop (10^21) (9*29*37*79*83^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*79*83^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*79*83^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*83^4) 79 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 79 S3 || srchG 83 536274127890112151316514092355 (okm36_3 29 37 79) (leaf36 (10^21)) (10^21) 3 F3 S3 83)
        40 (79^1) (geo 79 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_79_ok : t36_79 = true := by decide +kernel


private def ch_83 : List ℕ := [1,3,5,9,15,25,29,37,45,75,83,87,111,145,185,225,249,261,333,415,435,555,725,747,925,1073,1245,1305,1665,2075,2175,2407,2775,3071,3219,3735,5365,6225,6525,7221,8325,9213,9657,12035,15355,16095,18675,21663,26825,27639,36105,46065,48285,60175,76775,80475,89059,108315,138195,180525,230325,241425,267177,445295,541575,690975,801531,1335885,2226475,4007655,6679425]
private lemma ct_83 : testChain 20038275 41 37 18553005 0 0 ch_83 = true := by decide +kernel
private lemma sg_83 : sig 20038275 = 38591280 := by
  change sig (9*25*29*37*83) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 83),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 83)]
private def t1_83 : Bool :=
  eLoop (10^21) (9*29*37*83*89^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*83*89^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*83*89^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*89^4) 83 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 83 S3 || srchG 89 44510752614879308559270669665465 (okm1_3 29 37 83) (leaf4 (10^21)) (10^21) 3 F3 S3 89)
        40 (83^1) (geo 83 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_83_ok : t1_83 = true := by decide +kernel
private def t36_83 : Bool :=
  eLoop (10^21) (9*29*37*83*89^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*83*89^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*83*89^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*89^4) 83 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 83 S3 || srchG 89 44510752614879308559270669665465 (okm36_3 29 37 83) (leaf36 (10^21)) (10^21) 3 F3 S3 89)
        40 (83^1) (geo 83 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_83_ok : t36_83 = true := by decide +kernel


private def ch_89 : List ℕ := [1,3,5,9,15,25,29,37,45,75,87,89,111,145,185,225,261,267,333,435,445,555,725,801,925,1073,1305,1335,1665,2175,2225,2581,2775,3219,3293,4005,5365,6525,6675,7743,8325,9657,9879,12905,16095,16465,20025,23229,26825,29637,38715,48285,49395,64525,80475,82325,95497,116145,148185,193575,241425,246975,286491,477485,580725,740925,859473,1432455,2387425,4297365,7162275]
private lemma ct_89 : testChain 21486825 41 37 19860975 0 0 ch_89 = true := by decide +kernel
private lemma sg_89 : sig 21486825 = 41347800 := by
  change sig (9*25*29*37*89) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 89),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 89)]
private def t1_89 : Bool :=
  eLoop (10^21) (9*29*37*89*97^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*89*97^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*89*97^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*97^4) 89 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 89 S3 || srchG 97 3961456982724258461775089600226385 (okm1_3 29 37 89) (leaf4 (10^21)) (10^21) 3 F3 S3 97)
        40 (89^1) (geo 89 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_89_ok : t1_89 = true := by decide +kernel
private def t36_89 : Bool :=
  eLoop (10^21) (9*29*37*89*97^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*89*97^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*89*97^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*97^4) 89 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 89 S3 || srchG 97 3961456982724258461775089600226385 (okm36_3 29 37 89) (leaf36 (10^21)) (10^21) 3 F3 S3 97)
        40 (89^1) (geo 89 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_89_ok : t36_89 = true := by decide +kernel


private def ch_97 : List ℕ := [1,3,5,9,15,25,29,37,45,75,87,97,111,145,185,225,261,291,333,435,485,555,725,873,925,1073,1305,1455,1665,2175,2425,2775,2813,3219,3589,4365,5365,6525,7275,8325,8439,9657,10767,14065,16095,17945,21825,25317,26825,32301,42195,48285,53835,70325,80475,89725,104081,126585,161505,210975,241425,269175,312243,520405,632925,807525,936729,1561215,2602025,4683645,7806075]
private lemma ct_97 : testChain 23418225 41 37 21604935 0 0 ch_97 = true := by decide +kernel
private lemma sg_97 : sig 23418225 = 45023160 := by
  change sig (9*25*29*37*97) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 97),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 97)]
private def t1_97 : Bool :=
  eLoop (10^21) (9*29*37*97*101^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*97*101^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*97*101^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*101^4) 97 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 97 S3 || srchG 101 384261327324253070792183691221959345 (okm1_3 29 37 97) (leaf4 (10^21)) (10^21) 3 F3 S3 101)
        40 (97^1) (geo 97 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_97_ok : t1_97 = true := by decide +kernel
private def t36_97 : Bool :=
  eLoop (10^21) (9*29*37*97*101^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*97*101^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*97*101^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*101^4) 97 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 97 S3 || srchG 101 384261327324253070792183691221959345 (okm36_3 29 37 97) (leaf36 (10^21)) (10^21) 3 F3 S3 101)
        40 (97^1) (geo 97 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_97_ok : t36_97 = true := by decide +kernel


private def ch_101 : List ℕ := [1,3,5,9,15,25,29,37,45,75,87,101,111,145,185,225,261,303,333,435,505,555,725,909,925,1073,1305,1515,1665,2175,2525,2775,2929,3219,3737,4545,5365,6525,7575,8325,8787,9657,11211,14645,16095,18685,22725,26361,26825,33633,43935,48285,56055,73225,80475,93425,108373,131805,168165,219675,241425,280275,325119,541865,659025,840825,975357,1625595,2709325,4876785,8127975]
private lemma ct_101 : testChain 24383925 41 37 22476915 0 0 ch_101 = true := by decide +kernel
private lemma sg_101 : sig 24383925 = 46860840 := by
  change sig (9*25*29*37*101) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 101),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 101)]
private def t1_101 : Bool :=
  eLoop (10^21) (9*29*37*101*103^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*101*103^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*101*103^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*103^4) 101 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 101 S3 || srchG 103 38810394059749560150010552813417893845 (okm1_3 29 37 101) (leaf4 (10^21)) (10^21) 3 F3 S3 103)
        40 (101^1) (geo 101 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_101_ok : t1_101 = true := by decide +kernel
private def t36_101 : Bool :=
  eLoop (10^21) (9*29*37*101*103^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*101*103^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*101*103^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*103^4) 101 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 101 S3 || srchG 103 38810394059749560150010552813417893845 (okm36_3 29 37 101) (leaf36 (10^21)) (10^21) 3 F3 S3 103)
        40 (101^1) (geo 101 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_101_ok : t36_101 = true := by decide +kernel


private def ch_103 : List ℕ := [1,3,5,9,15,25,29,37,45,75,87,103,111,145,185,225,261,309,333,435,515,555,725,925,927,1073,1305,1545,1665,2175,2575,2775,2987,3219,3811,4635,5365,6525,7725,8325,8961,9657,11433,14935,16095,19055,23175,26825,26883,34299,44805,48285,57165,74675,80475,95275,110519,134415,171495,224025,241425,285825,331557,552595,672075,857475,994671,1657785,2762975,4973355,8288925]
private lemma ct_103 : testChain 24866775 41 37 22912905 0 0 ch_103 = true := by decide +kernel
private lemma sg_103 : sig 24866775 = 47779680 := by
  change sig (9*25*29*37*103) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 103),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 103)]
private def t1_103 : Bool :=
  eLoop (10^21) (9*29*37*103*107^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*103*107^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*103*107^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*107^4) 103 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 103 S3 || srchG 107 3997470588154204695451086939782043066035 (okm1_3 29 37 103) (leaf4 (10^21)) (10^21) 3 F3 S3 107)
        40 (103^1) (geo 103 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_103_ok : t1_103 = true := by decide +kernel
private def t36_103 : Bool :=
  eLoop (10^21) (9*29*37*103*107^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*103*107^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*103*107^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*107^4) 103 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 103 S3 || srchG 107 3997470588154204695451086939782043066035 (okm36_3 29 37 103) (leaf36 (10^21)) (10^21) 3 F3 S3 107)
        40 (103^1) (geo 103 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_103_ok : t36_103 = true := by decide +kernel


private def ch_107 : List ℕ := [1,3,5,9,15,25,29,37,45,75,87,107,111,145,185,225,261,321,333,435,535,555,725,925,963,1073,1305,1605,1665,2175,2675,2775,3103,3219,3959,4815,5365,6525,8025,8325,9309,9657,11877,15515,16095,19795,24075,26825,27927,35631,46545,48285,59385,77575,80475,98975,114811,139635,178155,232725,241425,296925,344433,574055,698175,890775,1033299,1722165,2870275,5166495,8610825]
private lemma ct_107 : testChain 25832475 41 37 23784885 0 0 ch_107 = true := by decide +kernel
private lemma sg_107 : sig 25832475 = 49617360 := by
  change sig (9*25*29*37*107) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 107),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 107)]
private def t1_107 : Bool :=
  eLoop (10^21) (9*29*37*107*109^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*107*109^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*107*109^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*109^4) 107 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 107 S3 || srchG 109 427729352932499902413266302556678608065745 (okm1_3 29 37 107) (leaf4 (10^21)) (10^21) 3 F3 S3 109)
        40 (107^1) (geo 107 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_107_ok : t1_107 = true := by decide +kernel
private def t36_107 : Bool :=
  eLoop (10^21) (9*29*37*107*109^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*107*109^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*107*109^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*109^4) 107 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 107 S3 || srchG 109 427729352932499902413266302556678608065745 (okm36_3 29 37 107) (leaf36 (10^21)) (10^21) 3 F3 S3 109)
        40 (107^1) (geo 107 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_107_ok : t36_107 = true := by decide +kernel


private def ch_109 : List ℕ := [1,3,5,9,15,25,29,37,45,75,87,109,111,145,185,225,261,327,333,435,545,555,725,925,981,1073,1305,1635,1665,2175,2725,2775,3161,3219,4033,4905,5365,6525,8175,8325,9483,9657,12099,15805,16095,20165,24525,26825,28449,36297,47415,48285,60495,79025,80475,100825,116957,142245,181485,237075,241425,302475,350871,584785,711225,907425,1052613,1754355,2923925,5263065,8771775]
private lemma ct_109 : testChain 26315325 41 37 24220875 0 0 ch_109 = true := by decide +kernel
private lemma sg_109 : sig 26315325 = 50536200 := by
  change sig (9*25*29*37*109) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*29*37) 109),
    sig_mul (by decide : Nat.Coprime (9*25*29) 37),
    sig_mul (by decide : Nat.Coprime (9*25) 29),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig_prime (by norm_num : Nat.Prime 29),
    sig_prime (by norm_num : Nat.Prime 37),
    sig_prime (by norm_num : Nat.Prime 109)]
private def t1_109 : Bool :=
  eLoop (10^21) (9*29*37*109*113^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*109*113^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*109*113^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*113^4) 109 F2 S2 (fun F3 S3 =>
          !okm1_3 29 37 109 S3 || srchG 113 46622499469642489363046026978677968279166205 (okm1_3 29 37 109) (leaf4 (10^21)) (10^21) 3 F3 S3 113)
        40 (109^1) (geo 109 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_109_ok : t1_109 = true := by decide +kernel
private def t36_109 : Bool :=
  eLoop (10^21) (9*29*37*109*113^4) 5 9 13 (fun F0 S0 =>
    eLoop (10^21) (F0*37*109*113^4) 29 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*109*113^4) 37 F1 S1 (fun F2 S2 =>
        eLoop (10^21) (F2*113^4) 109 F2 S2 (fun F3 S3 =>
          !okm36_3 29 37 109 S3 || srchG 113 46622499469642489363046026978677968279166205 (okm36_3 29 37 109) (leaf36 (10^21)) (10^21) 3 F3 S3 113)
        40 (109^1) (geo 109 1))
      40 (37^1) (geo 37 1))
    40 (29^1) (geo 29 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_109_ok : t36_109 = true := by decide +kernel


set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, he3, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p5, e5⟩, _, ⟨_, rfl, he5, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p29, e29⟩, _, ⟨_, rfl, he29, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p37, e37⟩, _, ⟨_, rfl, he37, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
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
  intro n top hw hdef
  have en : n = 9*5^e5*29^e29*37^e37*p1^e1*p2^e2*p3'^e3'*p4^e4*s^hs_exp := by simp [n]; ring
  have hp1_le : p1 ≤ 112 := by
    by_contra hgt; push Not at hgt
    have hq2 : 127 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hq3 : 131 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hq4 : 137 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hq5 : 139 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    have := sig_ratio_7 (a1:=29) (a2:=37) (a3:=113) (a4:=127) (a5:=131) (a6:=137) (a7:=139)
      (by norm_num : Nat.Prime 29) (by norm_num : Nat.Prime 37) P1 P2 P3 P4 Sp
      (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl hgt hq2 hq3 hq4 hq5 (by norm_num) (by norm_num)
      (e1:=e29) (e2:=e37) (e3:=e1) (e4:=e2) (e5:=e3') (e6:=e4) (e7:=hs_exp) (b5:=e5)
    have en0 : 9*5^e5*29^e29*37^e37*p1^e1*p2^e2*p3'^e3'*p4^e4*s^hs_exp = n := by rw [en]
    dsimp only at this; rw [en0] at this
    have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
  have hp1_cases : p1 = 41 ∨ p1 = 43 ∨ p1 = 47 ∨ p1 = 53 ∨ p1 = 59 ∨ p1 = 61 ∨ p1 = 67 ∨ p1 = 71 ∨ p1 = 73 ∨ p1 = 79 ∨ p1 = 83 ∨ p1 = 89 ∨ p1 = 97 ∨ p1 = 101 ∨ p1 = 103 ∨ p1 = 107 ∨ p1 = 109 := by
    have : p1 ∈ [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] := by
      interval_cases p1 <;> first | decide | (exfalso; revert P1; decide)
    simpa using this
  rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp2g : 43 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 47 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 53 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=41) (pMin:=43) (K:=41) (L:=37) (S:=9397215) (W:=229198)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM43
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_41 ct_41 (by rw [sg_41]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 90945 ≤ M := by norm_num at hM; exact hM
        have k1 : 9397215*90945 ≤ 9397215*M := Nat.mul_le_mul_left _ hM'
        have k2 : 23098100490 ≤ s := by omega
        have k3 : 9898425*90945*23098100490 ≤ 9898425*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 41 ≤ 41^e1 := Nat.le_self_pow (by omega) 41
        have h2_ : 43 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 47 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 229199 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 229201 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 41 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 41^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 41 * 43 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 41^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 41 * 43 * 47 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 41^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 41 * 43 * 47 * 229199 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 41^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 41 * 43 * 47 * 229199 * 229201 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 41^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_41_ok t36_41_ok top hw hdef
  · have hp2g : 47 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 53 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 59 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=43) (pMin:=47) (K:=41) (L:=37) (S:=9833205) (W:=239832)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM47
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_43 ct_43 (by rw [sg_43]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 117453 ≤ M := by norm_num at hM; exact hM
        have k1 : 9833205*117453 ≤ 9833205*M := Nat.mul_le_mul_left _ hM'
        have k2 : 31214579103 ≤ s := by omega
        have k3 : 10381275*117453*31214579103 ≤ 10381275*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 43 ≤ 43^e1 := Nat.le_self_pow (by omega) 43
        have h2_ : 47 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 53 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 239833 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 239835 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 43 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 43^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 43 * 47 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 43^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 43 * 47 * 53 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 43^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 43 * 47 * 53 * 239833 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 43^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 43 * 47 * 53 * 239833 * 239835 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 43^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_43_ok t36_43_ok top hw hdef
  · have hp2g : 53 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 59 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 61 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=47) (pMin:=53) (K:=41) (L:=37) (S:=10705185) (W:=261100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM53
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_47 ct_47 (by rw [sg_47]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 166155 ≤ M := by norm_num at hM; exact hM
        have k1 : 10705185*166155 ≤ 10705185*M := Nat.mul_le_mul_left _ hM'
        have k2 : 48073513882 ≤ s := by omega
        have k3 : 11346975*166155*48073513882 ≤ 11346975*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 47 ≤ 47^e1 := Nat.le_self_pow (by omega) 47
        have h2_ : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 59 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 261101 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 261103 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 47 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 47^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 47 * 53 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 47^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 47 * 53 * 59 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 47^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 47 * 53 * 59 * 261101 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 47 * 53 * 59 * 261101 * 261103 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_47_ok t36_47_ok top hw hdef
  · have hp2g : 59 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=53) (pMin:=59) (K:=41) (L:=37) (S:=12013155) (W:=293001)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM59
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_53 ct_53 (by rw [sg_53]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 226737 ≤ M := by norm_num at hM; exact hM
        have k1 : 12013155*226737 ≤ 12013155*M := Nat.mul_le_mul_left _ hM'
        have k2 : 73616938518 ≤ s := by omega
        have k3 : 12795525*226737*73616938518 ≤ 12795525*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 53 ≤ 53^e1 := Nat.le_self_pow (by omega) 53
        have h2_ : 59 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 61 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 293002 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 293004 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 53 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 53^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 53 * 59 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 53^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 53 * 59 * 61 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 53^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 53 * 59 * 61 * 293002 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 53 * 59 * 61 * 293002 * 293004 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_53_ok t36_53_ok top hw hdef
  · have hp2g : 61 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=59) (pMin:=61) (K:=41) (L:=37) (S:=13321125) (W:=324903)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM61
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_59 ct_59 (by rw [sg_59]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 249795 ≤ M := by norm_num at hM; exact hM
        have k1 : 13321125*249795 ≤ 13321125*M := Nat.mul_le_mul_left _ hM'
        have k2 : 89933795117 ≤ s := by omega
        have k3 : 14244075*249795*89933795117 ≤ 14244075*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 59 ≤ 59^e1 := Nat.le_self_pow (by omega) 59
        have h2_ : 61 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 67 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 324904 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 324906 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 59 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 59^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 59 * 61 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 59^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 59 * 61 * 67 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 59^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 59 * 61 * 67 * 324904 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 59 * 61 * 67 * 324904 * 324906 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_59_ok t36_59_ok top hw hdef
  · have hp2g : 67 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=61) (pMin:=67) (K:=41) (L:=37) (S:=13757115) (W:=335537)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM67
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_61 ct_61 (by rw [sg_61]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 328233 ≤ M := by norm_num at hM; exact hM
        have k1 : 13757115*328233 ≤ 13757115*M := Nat.mul_le_mul_left _ hM'
        have k2 : 122041598047 ≤ s := by omega
        have k3 : 14726925*328233*122041598047 ≤ 14726925*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 61 ≤ 61^e1 := Nat.le_self_pow (by omega) 61
        have h2_ : 67 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 71 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 335538 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 335540 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 61 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 61^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 61 * 67 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 61^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 61 * 67 * 71 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 61^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 61 * 67 * 71 * 335538 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 61 * 67 * 71 * 335538 * 335540 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_61_ok t36_61_ok top hw hdef
  · have hp2g : 71 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 73 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 79 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=67) (pMin:=71) (K:=41) (L:=37) (S:=15065085) (W:=367439)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM71
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_67 ct_67 (by rw [sg_67]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 388725 ≤ M := by norm_num at hM; exact hM
        have k1 : 15065085*388725 ≤ 15065085*M := Nat.mul_le_mul_left _ hM'
        have k2 : 158275004502 ≤ s := by omega
        have k3 : 16175475*388725*158275004502 ≤ 16175475*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 67 ≤ 67^e1 := Nat.le_self_pow (by omega) 67
        have h2_ : 71 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 73 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 367440 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 367442 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 67 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 67^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 67 * 71 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 67^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 67 * 71 * 73 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 67^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 67 * 71 * 73 * 367440 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 67 * 71 * 73 * 367440 * 367442 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_67_ok t36_67_ok top hw hdef
  · have hp2g : 73 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 79 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 83 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=71) (pMin:=73) (K:=41) (L:=37) (S:=15937065) (W:=388707)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM73
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_71 ct_71 (by rw [sg_71]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 421575 ≤ M := by norm_num at hM; exact hM
        have k1 : 15937065*421575 ≤ 15937065*M := Nat.mul_le_mul_left _ hM'
        have k2 : 181585626414 ≤ s := by omega
        have k3 : 17141175*421575*181585626414 ≤ 17141175*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 71 ≤ 71^e1 := Nat.le_self_pow (by omega) 71
        have h2_ : 73 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 79 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 388708 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 388710 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 71 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 71^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 71 * 73 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 71^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 71 * 73 * 79 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 71^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 71 * 73 * 79 * 388708 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 71 * 73 * 79 * 388708 * 388710 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_71_ok t36_71_ok top hw hdef
  · have hp2g : 79 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 83 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 89 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=73) (pMin:=79) (K:=41) (L:=37) (S:=16373055) (W:=399341)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM79
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_73 ct_73 (by rw [sg_73]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 531117 ≤ M := by norm_num at hM; exact hM
        have k1 : 16373055*531117 ≤ 16373055*M := Nat.mul_le_mul_left _ hM'
        have k2 : 235027239254 ≤ s := by omega
        have k3 : 17624025*531117*235027239254 ≤ 17624025*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 73 ≤ 73^e1 := Nat.le_self_pow (by omega) 73
        have h2_ : 79 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 83 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 399342 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 399344 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 73 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 73^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 73 * 79 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 73^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 73 * 79 * 83 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 73^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 73 * 79 * 83 * 399342 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 73 * 79 * 83 * 399342 * 399344 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_73_ok t36_73_ok top hw hdef
  · have hp2g : 83 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 89 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 97 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=79) (pMin:=83) (K:=41) (L:=37) (S:=17681025) (W:=431242)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM83
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_79 ct_79 (by rw [sg_79]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 613785 ≤ M := by norm_num at hM; exact hM
        have k1 : 17681025*613785 ≤ 17681025*M := Nat.mul_le_mul_left _ hM'
        have k2 : 293306700799 ≤ s := by omega
        have k3 : 19072575*613785*293306700799 ≤ 19072575*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 79 ≤ 79^e1 := Nat.le_self_pow (by omega) 79
        have h2_ : 83 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 89 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 431243 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 431245 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 79 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 79^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 79 * 83 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 79^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 79 * 83 * 89 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 79^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 79 * 83 * 89 * 431243 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 79^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 79 * 83 * 89 * 431243 * 431245 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 79^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_79_ok t36_79_ok top hw hdef
  · have hp2g : 89 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 97 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 101 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=83) (pMin:=89) (K:=41) (L:=37) (S:=18553005) (W:=452510)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM89
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_83 ct_83 (by rw [sg_83]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 753207 ≤ M := by norm_num at hM; exact hM
        have k1 : 18553005*753207 ≤ 18553005*M := Nat.mul_le_mul_left _ hM'
        have k2 : 377682519918 ≤ s := by omega
        have k3 : 20038275*753207*377682519918 ≤ 20038275*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 83 ≤ 83^e1 := Nat.le_self_pow (by omega) 83
        have h2_ : 89 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 97 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 452511 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 452513 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 83 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 83^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 83 * 89 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 83^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 83 * 89 * 97 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 83^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 83 * 89 * 97 * 452511 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 83^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 83 * 89 * 97 * 452511 * 452513 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 83^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_83_ok t36_83_ok top hw hdef
  · have hp2g : 97 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 101 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 103 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=89) (pMin:=97) (K:=41) (L:=37) (S:=19860975) (W:=484412)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM97
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_89 ct_89 (by rw [sg_89]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 969903 ≤ M := by norm_num at hM; exact hM
        have k1 : 19860975*969903 ≤ 19860975*M := Nat.mul_le_mul_left _ hM'
        have k2 : 520627546902 ≤ s := by omega
        have k3 : 21486825*969903*520627546902 ≤ 21486825*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 89 ≤ 89^e1 := Nat.le_self_pow (by omega) 89
        have h2_ : 97 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 101 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 484413 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 484415 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 89 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 89^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 89 * 97 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 89^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 89 * 97 * 101 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 89^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 89 * 97 * 101 * 484413 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 89^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 89 * 97 * 101 * 484413 * 484415 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 89^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_89_ok t36_89_ok top hw hdef
  · have hp2g : 101 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 103 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 107 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=97) (pMin:=101) (K:=41) (L:=37) (S:=21604935) (W:=526947)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM101
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_97 ct_97 (by rw [sg_97]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1092315 ≤ M := by norm_num at hM; exact hM
        have k1 : 21604935*1092315 ≤ 21604935*M := Nat.mul_le_mul_left _ hM'
        have k2 : 637821474986 ≤ s := by omega
        have k3 : 23418225*1092315*637821474986 ≤ 23418225*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 97 ≤ 97^e1 := Nat.le_self_pow (by omega) 97
        have h2_ : 101 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 103 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 526948 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 526950 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 97 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 97^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 97 * 101 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 97^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 97 * 101 * 103 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 97^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 97 * 101 * 103 * 526948 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 97^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 97 * 101 * 103 * 526948 * 526950 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 97^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_97_ok t36_97_ok top hw hdef
  · have hp2g : 103 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 107 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 109 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=101) (pMin:=103) (K:=41) (L:=37) (S:=22476915) (W:=548215)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM103
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_101 ct_101 (by rw [sg_101]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1157205 ≤ M := by norm_num at hM; exact hM
        have k1 : 22476915*1157205 ≤ 22476915*M := Nat.mul_le_mul_left _ hM'
        have k2 : 702983741149 ≤ s := by omega
        have k3 : 24383925*1157205*702983741149 ≤ 24383925*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 101 ≤ 101^e1 := Nat.le_self_pow (by omega) 101
        have h2_ : 103 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 107 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 548216 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 548218 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 101 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 101^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 101 * 103 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 101^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 101 * 103 * 107 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 101^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 101 * 103 * 107 * 548216 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 101^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 101 * 103 * 107 * 548216 * 548218 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 101^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_101_ok t36_101_ok top hw hdef
  · have hp2g : 107 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 109 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 113 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=103) (pMin:=107) (K:=41) (L:=37) (S:=22912905) (W:=558849)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM107
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_103 ct_103 (by rw [sg_103]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1294593 ≤ M := by norm_num at hM; exact hM
        have k1 : 22912905*1294593 ≤ 22912905*M := Nat.mul_le_mul_left _ hM'
        have k2 : 801699633044 ≤ s := by omega
        have k3 : 24866775*1294593*801699633044 ≤ 24866775*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 103 ≤ 103^e1 := Nat.le_self_pow (by omega) 103
        have h2_ : 107 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 109 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 558850 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 558852 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 103 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 103^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 103 * 107 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 103^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 103 * 107 * 109 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 103^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 103 * 107 * 109 * 558850 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 103^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 103 * 107 * 109 * 558850 * 558852 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 103^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_103_ok t36_103_ok top hw hdef
  · have hp2g : 109 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 113 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 127 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=107) (pMin:=109) (K:=41) (L:=37) (S:=23784885) (W:=580117)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM109
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_107 ct_107 (by rw [sg_107]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1367187 ≤ M := by norm_num at hM; exact hM
        have k1 : 23784885*1367187 ≤ 23784885*M := Nat.mul_le_mul_left _ hM'
        have k2 : 878875285634 ≤ s := by omega
        have k3 : 25832475*1367187*878875285634 ≤ 25832475*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 107 ≤ 107^e1 := Nat.le_self_pow (by omega) 107
        have h2_ : 109 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 113 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 580118 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 580120 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 107 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 107^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 107 * 109 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 107^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 107 * 109 * 113 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 107^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 107 * 109 * 113 * 580118 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 107^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 107 * 109 * 113 * 580118 * 580120 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 107^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_107_ok t36_107_ok top hw hdef
  · have hp2g : 113 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 127 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 131 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hs55 : 55 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_37_direct (p1:=109) (pMin:=113) (K:=41) (L:=37) (S:=24220875) (W:=590751)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num) (by norm_num) cop_PRM113
      P2 P3 P4 Sp oP2 oP3 oP4 oS hp2g hp3_lo hp4_lo hs_lo hs55 he5 he29 he37 he1 he2 he3' he4 hhs
      ch_109 ct_109 (by rw [sg_109]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 1520415 ≤ M := by norm_num at hM; exact hM
        have k1 : 24220875*1520415 ≤ 24220875*M := Nat.mul_le_mul_left _ hM'
        have k2 : 995291396299 ≤ s := by omega
        have k3 : 26315325*1520415*995291396299 ≤ 26315325*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop) (by norm_num))
      (fun htop => by
        by_contra htgt; push Not at htgt
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h29e : 29 ≤ 29^e29 := Nat.le_self_pow (by change 1 ≤ e29 at he29; omega) 29
        have h37e : 37 ≤ 37^e37 := Nat.le_self_pow (by change 1 ≤ e37 at he37; omega) 37
        have h1_ : 109 ≤ 109^e1 := Nat.le_self_pow (by omega) 109
        have h2_ : 113 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 127 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 590752 ≤ p4^e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5_ : 590754 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have hL0 : 9 * 25 ≤ 9 * 5^e5 := Nat.mul_le_mul_left 9 h5e
        have hL1 : 9 * 25 * 29 ≤ 9 * 5^e5 * 29^e29 := Nat.mul_le_mul hL0 h29e
        have hL2 : 9 * 25 * 29 * 37 ≤ 9 * 5^e5 * 29^e29 * 37^e37 := Nat.mul_le_mul hL1 h37e
        have hL3 : 9 * 25 * 29 * 37 * 109 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 109^e1 := Nat.mul_le_mul hL2 h1_
        have hL4 : 9 * 25 * 29 * 37 * 109 * 113 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 109^e1 * p2^e2 := Nat.mul_le_mul hL3 h2_
        have hL5 : 9 * 25 * 29 * 37 * 109 * 113 * 127 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 109^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL4 h3_
        have hL6 : 9 * 25 * 29 * 37 * 109 * 113 * 127 * 590752 ≤ 9 * 5^e5 * 29^e29 * 37^e37 * 109^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL5 h4_
        have prod_le : 9 * 25 * 29 * 37 * 109 * 113 * 127 * 590752 * 590754 ≤
            9 * 5^e5 * 29^e29 * 37^e37 * 109^e1 * p2^e2 * p3'^e3' * p4^e4 * s^hs_exp := Nat.mul_le_mul hL6 h5_
        omega)
      t1_109_ok t36_109_ok top hw hdef
