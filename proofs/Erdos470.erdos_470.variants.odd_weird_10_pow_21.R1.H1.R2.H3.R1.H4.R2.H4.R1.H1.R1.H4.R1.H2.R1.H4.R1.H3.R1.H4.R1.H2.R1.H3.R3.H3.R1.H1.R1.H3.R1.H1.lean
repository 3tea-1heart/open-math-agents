import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen/srchG/leaf4 framework for 3^4 * 5^e * 41^f (depth-16 H1).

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

private def start0 : Finset ℕ := {45,41,27,25,15,9,5,3,1}
private lemma init0 : band start0 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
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
  · exact ⟨{1,3,5,27},by decide,by decide⟩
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
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩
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


private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h; have := sig_eq d; omega

private lemma sig81 : sig 81 = 121 := by
  rw [show (81:ℕ) = 3^4 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 3)]
  decide

private lemma sig25 : sig 25 = 31 := by decide
private lemma sig41 : sig 41 = 42 := sig_prime (by norm_num : Nat.Prime 41)

private lemma sig_ratio_7_81 {a1 a2 a3 a4 a5 a6 e1 e2 e3 e4 e5 e6 p1 p2 p3 p4 p5 p6 b5 b41 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime) (P6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (ha1 : 2 ≤ a1) (ha2 : 2 ≤ a2) (ha3 : 2 ≤ a3) (ha4 : 2 ≤ a4) (ha5 : 2 ≤ a5) (ha6 : 2 ≤ a6)
    (hle1 : a1 ≤ p1) (hle2 : a2 ≤ p2) (hle3 : a3 ≤ p3) (hle4 : a4 ≤ p4) (hle5 : a5 ≤ p5) (hle6 : a6 ≤ p6)
    (hp1 : 43 ≤ p1)
    (hbound : 121 * 5 * 41 * a1 * a2 * a3 * a4 * a5 * a6 ≤
      2 * 81 * 4 * 40 * (a1-1) * (a2-1) * (a3-1) * (a4-1) * (a5-1) * (a6-1)) :
    let n := 81 * 5^b5 * 41^b41 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6
    sig n ≤ 2 * n := by
  intro n
  have cop_p : ∀ {x y : ℕ}, x.Prime → y.Prime → x < y → Nat.Coprime x y := fun hx hy hxy =>
    (Nat.coprime_primes hx hy).mpr (by omega)
  have c5 : Nat.Coprime 81 (5^b5) := Nat.Coprime.pow_right _
    (by rw [show (81:ℕ)=3^4 by norm_num]; exact Nat.Coprime.pow_left 4 (by norm_num))
  have c41 : Nat.Coprime (81 * 5^b5) (41^b41) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left
      (by rw [show (81:ℕ)=3^4 by norm_num]; exact Nat.Coprime.pow_left 4 (by norm_num))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cp_pre : ∀ {q : ℕ}, q.Prime → 43 ≤ q → Nat.Coprime (81 * 5^b5 * 41^b41) q := fun {q} hq hq43 =>
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (by rw [show (81:ℕ)=3^4 by norm_num]; exact Nat.Coprime.pow_left 4 (cop_p (by norm_num) hq (by omega)))
        (Nat.Coprime.pow_left _ (cop_p (by norm_num) hq (by omega))))
      (Nat.Coprime.pow_left _ (cop_p (by norm_num) hq (by omega)))
  have c1 : Nat.Coprime (81 * 5^b5 * 41^b41) (p1^e1) := Nat.Coprime.pow_right _ (cp_pre P1 hp1)
  have c2 : Nat.Coprime (81 * 5^b5 * 41^b41 * p1^e1) (p2^e2) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (cp_pre P2 (by omega)) (Nat.Coprime.pow_left _ (cop_p P1 P2 h12)))
  have c3 : Nat.Coprime (81 * 5^b5 * 41^b41 * p1^e1 * p2^e2) (p3^e3) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P3 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P3 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P3 h23)))
  have c4 : Nat.Coprime (81 * 5^b5 * 41^b41 * p1^e1 * p2^e2 * p3^e3) (p4^e4) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P4 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P4 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P4 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P4 h34)))
  have c5' : Nat.Coprime (81 * 5^b5 * 41^b41 * p1^e1 * p2^e2 * p3^e3 * p4^e4) (p5^e5) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P5 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P5 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P5 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P5 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P4 P5 h45)))
  have c6 : Nat.Coprime (81 * 5^b5 * 41^b41 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5) (p6^e6) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp_pre P6 (by omega))
      (Nat.Coprime.pow_left _ (cop_p P1 P6 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P2 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P3 P6 (by omega)))) (Nat.Coprime.pow_left _ (cop_p P4 P6 (by omega))))
      (Nat.Coprime.pow_left _ (cop_p P5 P6 h56)))
  have hsn : sig n = 121 * sig (5^b5) * sig (41^b41) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5) * sig (p6^e6) := by
    simp only [n]
    rw [sig_mul c6, sig_mul c5', sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1, sig_mul c41, sig_mul c5, sig81]
  have h5 := sig_pow_ratio_le (by norm_num : Nat.Prime 5) (by norm_num : 2 ≤ 5) (le_rfl : 5 ≤ 5) (e := b5)
  have h41 := sig_pow_ratio_le (by norm_num : Nat.Prime 41) (by norm_num : 2 ≤ 41) (le_rfl : 41 ≤ 41) (e := b41)
  have h1 := sig_pow_ratio_le P1 ha1 hle1 (e := e1)
  have h2 := sig_pow_ratio_le P2 ha2 hle2 (e := e2)
  have h3 := sig_pow_ratio_le P3 ha3 hle3 (e := e3)
  have h4 := sig_pow_ratio_le P4 ha4 hle4 (e := e4)
  have h5' := sig_pow_ratio_le P5 ha5 hle5 (e := e5)
  have h6 := sig_pow_ratio_le P6 ha6 hle6 (e := e6)
  set D := 4 * 40 * (a1-1) * (a2-1) * (a3-1) * (a4-1) * (a5-1) * (a6-1) with hD
  have Dpos : 0 < D := by
    have : 0 < a1-1 := by omega
    have : 0 < a2-1 := by omega
    have : 0 < a3-1 := by omega
    have : 0 < a4-1 := by omega
    have : 0 < a5-1 := by omega
    have : 0 < a6-1 := by omega
    positivity
  have hprod : sig n * D ≤ (2 * n) * D := by
    have hmul : sig (5^b5) * (5-1) * (sig (41^b41) * (41-1)) * (sig (p1^e1) * (a1-1)) * (sig (p2^e2) * (a2-1)) *
        (sig (p3^e3) * (a3-1)) * (sig (p4^e4) * (a4-1)) * (sig (p5^e5) * (a5-1)) * (sig (p6^e6) * (a6-1)) ≤
        (5 * 5^b5) * (41 * 41^b41) * (a1 * p1^e1) * (a2 * p2^e2) * (a3 * p3^e3) * (a4 * p4^e4) * (a5 * p5^e5) * (a6 * p6^e6) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h1) h2) h3) h4) h5') h6
    have k1 : sig n * D ≤ (121 * 5 * 41 * a1 * a2 * a3 * a4 * a5 * a6) * (5^b5 * 41^b41 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) := by
      have := Nat.mul_le_mul_left 121 hmul
      rw [hsn, hD]
      linarith [this]
    have k2 : (121 * 5 * 41 * a1 * a2 * a3 * a4 * a5 * a6) * (5^b5 * 41^b41 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) ≤
        (2 * 81 * D) * (5^b5 * 41^b41 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 * p6^e6) :=
      Nat.mul_le_mul_right _ (by rw [hD]; linarith [hbound])
    calc sig n * D ≤ _ := k1
      _ ≤ _ := k2
      _ = (2 * n) * D := by simp only [n]; ring
  exact Nat.le_of_mul_le_mul_right hprod Dpos

private lemma excl_41_gen {p1 pMin prm E a b c_exp R : ℕ}
    (hp1 : 47 ≤ p1) (hpM : 47 ≤ pMin)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (h1k : ∀ F0 S0 F1 S1 F2 S2,
      F0 = 81 * 5^(2+a) → S0 = 121 * geo 5 (2+a) →
      F1 = F0 * 41^(1+b) → S1 = S0 * geo 41 (1+b) →
      F2 = F1 * p1^(1+c_exp) → S2 = S1 * geo p1 (1+c_exp) →
      (!okm1_2 41 p1 S2 || srchG pMin prm (okm1_2 41 p1) (leaf4 (10^21)) (10^21) 4 F2 S2 pMin) = true)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (hR : Rest 4 pMin R)
    (top : 81 * 5^(2+a) * 41^(1+b) * p1^(1+c_exp) * R < 10^21)
    (eqn : sig (81 * 5^(2+a) * 41^(1+b) * p1^(1+c_exp) * R) = 2 * (81 * 5^(2+a) * 41^(1+b) * p1^(1+c_exp) * R) + E)
    (defi : ∀ d ∈ (81 * 5^(2+a) * 41^(1+b) * p1^(1+c_exp) * R).properDivisors, sig d < 2*d) : False := by
  set F0 := 81 * 5^(2+a) with hF0
  set F1 := F0 * 41^(1+b) with hF1
  set c := F1 * p1^(1+c_exp) with hc
  have dK : 3 * 5 * 41 * p1 ∣ c := by
    rw [hc, hF1, hF0]
    have h1 : 3 ∣ 81 := ⟨27, by norm_num⟩
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h3 : 41 ∣ 41^(1+b) := dvd_pow_self 41 (by omega)
    have h4 : p1 ∣ p1^(1+c_exp) := dvd_pow_self p1 (by omega)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) h3) h4
  have cpR : ∀ u, u.Prime → u < pMin → Nat.Coprime u R := fun u hu hlt =>
    (Nat.Prime.coprime_iff_not_dvd hu).mpr (rest_ndvd 4 pMin R hR u hu hlt)
  have cop : Nat.Coprime c R := by
    rw [hc, hF1, hF0]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (by rw [show (81:ℕ)=3^4 by norm_num]; exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by omega)))
          (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by omega))))
        (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by omega))))
      (Nat.Coprime.pow_left _ (cpR p1 hP1 hRlt))
  have hsig0 : sig F0 = 121 * geo 5 (2+a) := by
    rw [hF0]
    have c5 : Nat.Coprime 81 (5^(2+a)) := Nat.Coprime.pow_right _
      (by rw [show (81:ℕ)=3^4 by norm_num]; exact Nat.Coprime.pow_left 4 (by norm_num))
    rw [sig_mul c5, sig81, sig_pow_geo (by norm_num : Nat.Prime 5)]
  have hsig1 : sig F1 = sig F0 * geo 41 (1+b) := by
    rw [hF1]
    have c41_base : Nat.Coprime F0 41 := by
      rw [hF0]
      exact Nat.Coprime.mul_left
        (by rw [show (81:ℕ)=3^4 by norm_num]; exact Nat.Coprime.pow_left 4 (by norm_num))
        (Nat.Coprime.pow_left _ (by norm_num))
    have c41 : Nat.Coprime F0 (41^(1+b)) := Nat.Coprime.pow_right _ c41_base
    rw [sig_mul c41, sig_pow_geo (by norm_num : Nat.Prime 41)]
  have hsigc : sig c = sig F1 * geo p1 (1+c_exp) := by
    rw [hc]
    have cp1 : Nat.Coprime F1 (p1^(1+c_exp)) := Nat.Coprime.pow_right _
      (by
        rw [hF1, hF0]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (by rw [show (81:ℕ)=3^4 by norm_num]; exact Nat.Coprime.pow_left 4 ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega)))
            (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
          (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
    rw [sig_mul cp1, sig_pow_geo hP1]
  have cpos : 0 < c := by rw [hc, hF1, hF0]; have := hP1.pos; positivity
  have ok1 : ∀ c' R', 3 * 5 * 41 * p1 ∣ c' → (false = true → Odd (c' * R')) →
      sig (c' * R') = 2 * (c' * R') + E → Nat.Coprime c' R' → okm1_2 41 p1 (sig c') = true := by
    intro c' R' hd _ heq' cp'
    rw [sig_mul cp'] at heq'
    have d3 : 3 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨5*41*p1, by ring⟩ hd) R'
    have d5 : 5 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*41*p1, by ring⟩ hd) R'
    have d41 : 41 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*p1, by ring⟩ hd) R'
    have dp1 : p1 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*41, by ring⟩ hd) R'
    exact okm1_2_true d3 d5 d41 dp1 heq'
      (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
      (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
      (fun hd' => by have h0 : 0 < E := by rcases hE with rfl|rfl|rfl|rfl <;> norm_num
                     have := Nat.le_of_dvd h0 hd'; rcases hE with rfl|rfl|rfl|rfl <;> omega)
      (fun hd' => by have h0 : 0 < E := by rcases hE with rfl|rfl|rfl|rfl <;> norm_num
                     have := Nat.le_of_dvd h0 hd'; rcases hE with rfl|rfl|rfl|rfl <;> omega)
  have hok0 := ok1 c R dK (by simp) eqn cop
  have hl := h1k F0 (sig F0) F1 (sig F1) c (sig c) hF0 hsig0 hF1 hsig1 hc hsigc
  rw [hok0] at hl; simp only [Bool.not_true, Bool.false_or] at hl
  exact srchG_good (dK := 3*5*41*p1) (E := E) (oddReq := false) hpM
    (by rcases hE with rfl|rfl|rfl|rfl <;> norm_num)
    hcopPrm ok1 (leaf4_good hpM hE) 4 c pMin R hl le_rfl cpos dK (by simp) cop hR top eqn defi

set_option maxHeartbeats 2000000 in
private lemma box_41_direct {p1 pMin prm K L S W a b c_exp c d e f g p q t r s : ℕ}
    (hp1_lo : 47 ≤ p1) (hpM_lo : 47 ≤ pMin)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (hL : 1 ≤ L) (hL23 : L = 23) (hK_lo : 41 ≤ K) (hK_hi : K ≤ 125)
    (hcopPrm : ∀ u, u.Prime → pMin ≤ u → Nat.gcd u prm = 1)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oR : Odd r) (_oS : Odd s)
    (hp : pMin ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hce : 1 ≤ c_exp) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (ds : List ℕ) (cert : testChain (81*25*41*p1) K L S 0 0 ds = true)
    (hS : S + 81*25*41*p1 ≤ sig (81*25*41*p1))
    (hstep : K*W + 2*L ≤ S)
    (hcap1 : 81*25*41*p1 + 6*L ≤ 3*S)
    (hcap2 : 81*25*41*p1 + 56*L ≤ 54*S)
    (hbig : ∀ M, pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ M → 81*25*41*p1 * M * s < 10^21 → (s+2)*L ≤ S*M)
    (hr_le : 81*5^a*41^b*p1^c_exp*p^c*q^d*t^e*r^f*s^g < 10^21 → r ≤ W)
    (t1_ok : eLoop (10^21) (81*41*p1*pMin^5) 5 81 121 (fun F0 S0 =>
      eLoop (10^21) (F0*p1*pMin^5) 41 F0 S0 (fun F1 S1 =>
        eLoop (10^21) (F1*pMin^5) p1 F1 S1 (fun F2 S2 =>
          !okm1_2 41 p1 S2 || srchG pMin prm (okm1_2 41 p1) (leaf4 (10^21)) (10^21) 4 F2 S2 pMin)
          40 (p1^1) (geo p1 1))
        40 (41^1) (geo 41 1))
      40 (5^2) (geo 5 2) = true)
    (top : 81*5^a*41^b*p1^c_exp*p^c*q^d*t^e*r^f*s^g < 10^21)
    (hw : (81*5^a*41^b*p1^c_exp*p^c*q^d*t^e*r^f*s^g).Weird)
    (hdef : ∀ x ∈ (81*5^a*41^b*p1^c_exp*p^c*q^d*t^e*r^f*s^g).properDivisors, x.Deficient) : False := by
  subst hL23
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c_exp = c' + 1 := ⟨c_exp - 1, by omega⟩
  have hpc : p ≤ p^c := Nat.le_self_pow (by omega) p
  have hqd : q ≤ q^d := Nat.le_self_pow (by omega) q
  have hte : t ≤ t^e := Nat.le_self_pow (by omega) t
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) r
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) s
  set B := 81*25*41*p1 with hB
  set M := 5^a'*41^b'*p1^c'*p^c*q^d*t^e*r^f with hM
  have en : 81*5^(a'+2)*41^(b'+1)*p1^(c'+1)*p^c*q^d*t^e*r^f*s^g = B * M * s^g := by simp only [hB, hM]; ring
  have Mpos : 0 < M := by simp only [hM]; have := hP1.pos; have := P.pos; have := Q.pos; have := T.pos; have := Rp.pos; positivity
  have Mge : pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ M := by
    have h3 : pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ p*q*t*r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    have h4 : p*q*t*r ≤ p^c*q^d*t^e*r^f :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpc hqd) hte) hrf
    have h12 : 1 ≤ 5^a' * 41^b' * p1^c' := Nat.one_le_iff_ne_zero.mpr (by have := hP1.pos; positivity)
    have h5 : p^c*q^d*t^e*r^f ≤ M := by
      calc p^c*q^d*t^e*r^f = 1 * (p^c*q^d*t^e*r^f) := by ring
        _ ≤ (5^a' * 41^b' * p1^c') * (p^c*q^d*t^e*r^f) := Nat.mul_le_mul_right _ h12
        _ = M := by rw [hM]; ring
    exact le_trans h3 (le_trans h4 h5)
  have hrW : r ≤ W := hr_le top
  have mx : bounded W M := by
    simp only [hM]
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by omega) _)
      (bound_pwr (by norm_num) (by omega) _))
      (bound_pwr hP1 (by omega) _))
      (bound_pwr P (by omega) _))
      (bound_pwr Q (by omega) _))
      (bound_pwr T (by omega) _))
      (bound_pwr Rp hrW _)
  have topBM : B*M*s^g < 10^21 := by rw [← en]; exact top
  have big : (s+2)*23 ≤ S*M := hbig M Mge (lt_of_le_of_lt (Nat.mul_le_mul_left (B*M) hsg) topBM)
  have oP1 : Odd p1 := hP1.odd_of_ne_two (by omega)
  have oB : Odd B := by rw [hB]; exact Odd.mul (by norm_num : Odd (81*25*41)) oP1
  have cop : Nat.Coprime (B*M) s := by
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes Rp Sp).mpr (by omega)
    have cp1S : Nat.Coprime p1 s := (Nat.coprime_primes hP1 Sp).mpr (by omega)
    have c3S : Nat.Coprime 3 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c5S : Nat.Coprime 5 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c41S : Nat.Coprime 41 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    rw [show B*M = 3^4*5^2*41*p1*(5^a'*41^b'*p1^c'*p^c*q^d*t^e*r^f) by simp only [hB, hM]; ring]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 4 c3S) (Nat.Coprime.pow_left 2 c5S)) c41S) cp1S)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ c5S) (Nat.Coprime.pow_left _ c41S)) (Nat.Coprime.pow_left _ cp1S))
        (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS))
        (Nat.Coprime.pow_left _ ctS)) (Nat.Coprime.pow_left _ crS))
  have oddm : Odd (B*M) := by
    rw [hM]
    exact Odd.mul oB
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
        (Odd.pow (by decide)) (Odd.pow (by decide))) (Odd.pow oP1))
        (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT)) (Odd.pow oR))
  have defi : ∀ x ∈ (B*M*s^g).properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x (en.symm ▸ hx))
  have sb : ∀ x ∈ start0, x ∣ B ∧ x < B := by
    intro x hx
    have h0 : x ∣ 81*25*41 ∧ x < 81*25*41 := by
      simp only [start0, mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨dvd_mul_of_dvd_left h0.1 p1, lt_of_lt_of_le h0.2 (Nat.le_mul_of_pos_right _ hP1.pos)⟩
  have wi : K + 2*23 ≤ wt start0 := by
    have : wt start0 = 171 := by decide
    omega
  have getFull : ∀ z : Finset ℕ, K + 2*23 ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x + 2*23 ≤ wt z → x ∈ z) → S*M ≤ wt z :=
    fun z hz cl => extendChain cl hz hstep ds cert mx Mpos
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(B*M*s^g)+E = sig (B*M*s^g) → hits start0 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
    · exfalso
      have hR4 : Rest 4 pMin (p^c*q^d*t^e*r^f*s^g) := by
        rw [show p^c*q^d*t^e*r^f*s^g = p^c*(q^d*(t^e*(r^f*s^g))) by ring]
        exact rest_succ P hp hc (rest_succ Q hq hd (rest_succ T ht he (rest_succ Rp hr hf (rest_zero Sp (by omega) hg))))
      have en' : 81*5^(2+a')*41^(1+b')*p1^(1+c')*(p^c*q^d*t^e*r^f*s^g) = B*M*s^g := by simp only [hB, hM]; ring
      have top' : 81*5^(2+a')*41^(1+b')*p1^(1+c')*(p^c*q^d*t^e*r^f*s^g) < 10^21 := by rw [en', ← en]; exact top
      have Rge : pMin^5 ≤ p^c*q^d*t^e*r^f*s^g := rest_ge 4 pMin _ hR4
      have h41_ : 41 ≤ 41^(1+b') := Nat.le_self_pow (by omega) 41
      have hp1_ : p1 ≤ p1^(1+c') := Nat.le_self_pow (by omega) p1
      have bx : 81*41*p1*pMin^5*5^(2+a') < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+a')) h41_) hp1_) Rge
        calc 81*41*p1*pMin^5*5^(2+a') = 81*5^(2+a')*41*p1*pMin^5 := by ring
          _ ≤ 81*5^(2+a')*41^(1+b')*p1^(1+c')*(p^c*q^d*t^e*r^f*s^g) := this
          _ < 10^21 := top'
      have by_ : 81*5^(2+a')*p1*pMin^5*41^(1+b') < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+a')*41^(1+b')) hp1_) Rge
        calc 81*5^(2+a')*p1*pMin^5*41^(1+b') = 81*5^(2+a')*41^(1+b')*p1*pMin^5 := by ring
          _ ≤ 81*5^(2+a')*41^(1+b')*p1^(1+c')*(p^c*q^d*t^e*r^f*s^g) := this
          _ < 10^21 := top'
      have bz : 81*5^(2+a')*41^(1+b')*pMin^5*p1^(1+c') < 10^21 := by
        have := Nat.mul_le_mul_left (81*5^(2+a')*41^(1+b')*p1^(1+c')) Rge
        calc 81*5^(2+a')*41^(1+b')*pMin^5*p1^(1+c') = 81*5^(2+a')*41^(1+b')*p1^(1+c')*pMin^5 := by ring
          _ ≤ 81*5^(2+a')*41^(1+b')*p1^(1+c')*(p^c*q^d*t^e*r^f*s^g) := this
          _ < 10^21 := top'
      have h1k : ∀ F0 S0 F1 S1 F2 S2,
          F0 = 81*5^(2+a') → S0 = 121*geo 5 (2+a') →
          F1 = F0*41^(1+b') → S1 = S0*geo 41 (1+b') →
          F2 = F1*p1^(1+c') → S2 = S1*geo p1 (1+c') →
          (!okm1_2 41 p1 S2 || srchG pMin prm (okm1_2 41 p1) (leaf4 (10^21)) (10^21) 4 F2 S2 pMin) = true := by
        rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        have step1 := eLoop_sound (by norm_num) 40 2 t1_ok a' bx
        have step2 := eLoop_sound (by norm_num) 40 1 step1 b' by_
        exact eLoop_sound (by omega) 40 1 step2 c' bz
      exact excl_41_gen hp1_lo hpM_lo hcopPrm h1k hE hP1 hRlt hR4 top' (en' ▸ heq.symm) (en' ▸ defi)
    · exact small_hits0 E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := B) (K := K) (L := 23) (S := S)
    Sp cop hg (by omega) Mpos oddm (by norm_num) hS hcap1 hcap2 big getFull start0 sb init0 wi small hw hdef


private def ch_47 : List ℕ := [1,3,5,9,15,25,27,41,45,47,75,81,123,135,141,205,225,235,369,405,423,615,675,705,1025,1107,1175,1269,1845,1927,2025,2115,3075,3321,3525,3807,5535,5781,6345,9225,9635,10575,16605,17343,19035,27675,28905,31725,48175,52029,83025,86715,95175,144525,156087,260145,433575,780435,1300725]
private lemma ct_47 : testChain 3902175 41 23 3659841 0 0 ch_47 = true := by decide +kernel
private lemma sg_47 : sig 3902175 = 7562016 := by
  change sig (81*25*41*47) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 47)]
private def t1_47 : Bool :=
  eLoop (10^21) (81*41*47*53^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*47*53^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*53^5) 47 F1 S1 (fun F2 S2 =>
        !okm1_2 41 47 S2 || srchG 53 102481630431415235 (okm1_2 41 47) (leaf4 (10^21)) (10^21) 4 F2 S2 53)
        40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_47_ok : t1_47 = true := by decide +kernel


private def ch_53 : List ℕ := [1,3,5,9,15,25,27,41,45,53,75,81,123,135,159,205,225,265,369,405,477,615,675,795,1025,1107,1325,1431,1845,2025,2173,2385,3075,3321,3975,4293,5535,6519,7155,9225,10865,11925,16605,19557,21465,27675,32595,35775,54325,58671,83025,97785,107325,162975,176013,293355,488925,880065,1466775]
private lemma ct_53 : testChain 4400325 41 23 4106943 0 0 ch_53 = true := by decide +kernel
private lemma sg_53 : sig 4400325 = 8507268 := by
  change sig (81*25*41*53) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 53),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 53)]
private def t1_53 : Bool :=
  eLoop (10^21) (81*41*53*59^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*53*59^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*59^5) 53 F1 S1 (fun F2 S2 =>
        !okm1_2 41 53 S2 || srchG 59 5431526412865007455 (okm1_2 41 53) (leaf4 (10^21)) (10^21) 4 F2 S2 59)
        40 (53^1) (geo 53 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_53_ok : t1_53 = true := by decide +kernel


private def ch_59 : List ℕ := [1,3,5,9,15,25,27,41,45,59,75,81,123,135,177,205,225,295,369,405,531,615,675,885,1025,1107,1475,1593,1845,2025,2419,2655,3075,3321,4425,4779,5535,7257,7965,9225,12095,13275,16605,21771,23895,27675,36285,39825,60475,65313,83025,108855,119475,181425,195939,326565,544275,979695,1632825]
private lemma ct_59 : testChain 4898475 41 23 4554045 0 0 ch_59 = true := by decide +kernel
private lemma sg_59 : sig 4898475 = 9452520 := by
  change sig (81*25*41*59) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 59),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 59)]
private def t1_59 : Bool :=
  eLoop (10^21) (81*41*59*61^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*59*61^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*61^5) 59 F1 S1 (fun F2 S2 =>
        !okm1_2 41 59 S2 || srchG 61 320460058359035439845 (okm1_2 41 59) (leaf4 (10^21)) (10^21) 4 F2 S2 61)
        40 (59^1) (geo 59 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_59_ok : t1_59 = true := by decide +kernel


private def ch_61 : List ℕ := [1,3,5,9,15,25,27,41,45,61,75,81,123,135,183,205,225,305,369,405,549,615,675,915,1025,1107,1525,1647,1845,2025,2501,2745,3075,3321,4575,4941,5535,7503,8235,9225,12505,13725,16605,22509,24705,27675,37515,41175,62525,67527,83025,112545,123525,187575,202581,337635,562725,1012905,1688175]
private lemma ct_61 : testChain 5064525 41 23 4703079 0 0 ch_61 = true := by decide +kernel
private lemma sg_61 : sig 5064525 = 9767604 := by
  change sig (81*25*41*61) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 61),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 61)]
private def t1_61 : Bool :=
  eLoop (10^21) (81*41*61*67^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*61*67^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*67^5) 61 F1 S1 (fun F2 S2 =>
        !okm1_2 41 61 S2 || srchG 67 19548063559901161830545 (okm1_2 41 61) (leaf4 (10^21)) (10^21) 4 F2 S2 67)
        40 (61^1) (geo 61 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_61_ok : t1_61 = true := by decide +kernel


private def ch_67 : List ℕ := [1,3,5,9,15,25,27,41,45,67,75,81,123,135,201,205,225,335,369,405,603,615,675,1005,1025,1107,1675,1809,1845,2025,2747,3015,3075,3321,5025,5427,5535,8241,9045,9225,13735,15075,16605,24723,27135,27675,41205,45225,68675,74169,83025,123615,135675,206025,222507,370845,618075,1112535,1854225]
private lemma ct_67 : testChain 5562675 41 23 5150181 0 0 ch_67 = true := by decide +kernel
private lemma sg_67 : sig 5562675 = 10712856 := by
  change sig (81*25*41*67) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 67),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 67)]
private def t1_67 : Bool :=
  eLoop (10^21) (81*41*67*71^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*67*71^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*71^5) 67 F1 S1 (fun F2 S2 =>
        !okm1_2 41 67 S2 || srchG 71 1309720258513377842646515 (okm1_2 41 67) (leaf4 (10^21)) (10^21) 4 F2 S2 71)
        40 (67^1) (geo 67 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_67_ok : t1_67 = true := by decide +kernel


private def ch_71 : List ℕ := [1,3,5,9,15,25,27,41,45,71,75,81,123,135,205,213,225,355,369,405,615,639,675,1025,1065,1107,1775,1845,1917,2025,2911,3075,3195,3321,5325,5535,5751,8733,9225,9585,14555,15975,16605,26199,27675,28755,43665,47925,72775,78597,83025,130995,143775,218325,235791,392985,654975,1178955,1964925]
private lemma ct_71 : testChain 5894775 41 23 5448249 0 0 ch_71 = true := by decide +kernel
private lemma sg_71 : sig 5894775 = 11343024 := by
  change sig (81*25*41*71) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 71),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 71)]
private def t1_71 : Bool :=
  eLoop (10^21) (81*41*71*73^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*71*73^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*73^5) 71 F1 S1 (fun F2 S2 =>
        !okm1_2 41 71 S2 || srchG 73 92990138354449826827902565 (okm1_2 41 71) (leaf4 (10^21)) (10^21) 4 F2 S2 73)
        40 (71^1) (geo 71 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_71_ok : t1_71 = true := by decide +kernel


private def ch_73 : List ℕ := [1,3,5,9,15,25,27,41,45,73,75,81,123,135,205,219,225,365,369,405,615,657,675,1025,1095,1107,1825,1845,1971,2025,2993,3075,3285,3321,5475,5535,5913,8979,9225,9855,14965,16425,16605,26937,27675,29565,44895,49275,74825,80811,83025,134685,147825,224475,242433,404055,673425,1212165,2020275]
private lemma ct_73 : testChain 6060825 41 23 5597283 0 0 ch_73 = true := by decide +kernel
private lemma sg_73 : sig 6060825 = 11658108 := by
  change sig (81*25*41*73) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 73),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 73)]
private def t1_73 : Bool :=
  eLoop (10^21) (81*41*73*79^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*73*79^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*79^5) 73 F1 S1 (fun F2 S2 =>
        !okm1_2 41 73 S2 || srchG 79 6788280099874837358436887245 (okm1_2 41 73) (leaf4 (10^21)) (10^21) 4 F2 S2 79)
        40 (73^1) (geo 73 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_73_ok : t1_73 = true := by decide +kernel


private def ch_79 : List ℕ := [1,3,5,9,15,25,27,41,45,75,79,81,123,135,205,225,237,369,395,405,615,675,711,1025,1107,1185,1845,1975,2025,2133,3075,3239,3321,3555,5535,5925,6399,9225,9717,10665,16195,16605,17775,27675,29151,31995,48585,53325,80975,83025,87453,145755,159975,242925,262359,437265,728775,1311795,2186325]
private lemma ct_79 : testChain 6558975 41 23 6044385 0 0 ch_79 = true := by decide +kernel
private lemma sg_79 : sig 6558975 = 12603360 := by
  change sig (81*25*41*79) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 79),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 79)]
private def t1_79 : Bool :=
  eLoop (10^21) (81*41*79*83^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*79*83^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*83^5) 79 F1 S1 (fun F2 S2 =>
        !okm1_2 41 79 S2 || srchG 83 536274127890112151316514092355 (okm1_2 41 79) (leaf4 (10^21)) (10^21) 4 F2 S2 83)
        40 (79^1) (geo 79 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_79_ok : t1_79 = true := by decide +kernel


private def ch_83 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,83,123,135,205,225,249,369,405,415,615,675,747,1025,1107,1245,1845,2025,2075,2241,3075,3321,3403,3735,5535,6225,6723,9225,10209,11205,16605,17015,18675,27675,30627,33615,51045,56025,83025,85075,91881,153135,168075,255225,275643,459405,765675,1378215,2297025]
private lemma ct_83 : testChain 6891075 41 23 6342453 0 0 ch_83 = true := by decide +kernel
private lemma sg_83 : sig 6891075 = 13233528 := by
  change sig (81*25*41*83) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 83),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 83)]
private def t1_83 : Bool :=
  eLoop (10^21) (81*41*83*89^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*83*89^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*89^5) 83 F1 S1 (fun F2 S2 =>
        !okm1_2 41 83 S2 || srchG 89 44510752614879308559270669665465 (okm1_2 41 83) (leaf4 (10^21)) (10^21) 4 F2 S2 89)
        40 (83^1) (geo 83 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_83_ok : t1_83 = true := by decide +kernel


private def ch_89 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,89,123,135,205,225,267,369,405,445,615,675,801,1025,1107,1335,1845,2025,2225,2403,3075,3321,3649,4005,5535,6675,7209,9225,10947,12015,16605,18245,20025,27675,32841,36045,54735,60075,83025,91225,98523,164205,180225,273675,295569,492615,821025,1477845,2463075]
private lemma ct_89 : testChain 7389225 41 23 6789555 0 0 ch_89 = true := by decide +kernel
private lemma sg_89 : sig 7389225 = 14178780 := by
  change sig (81*25*41*89) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 89),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 89)]
private def t1_89 : Bool :=
  eLoop (10^21) (81*41*89*97^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*89*97^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*97^5) 89 F1 S1 (fun F2 S2 =>
        !okm1_2 41 89 S2 || srchG 97 3961456982724258461775089600226385 (okm1_2 41 89) (leaf4 (10^21)) (10^21) 4 F2 S2 97)
        40 (89^1) (geo 89 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_89_ok : t1_89 = true := by decide +kernel


private def ch_97 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,97,123,135,205,225,291,369,405,485,615,675,873,1025,1107,1455,1845,2025,2425,2619,3075,3321,3977,4365,5535,7275,7857,9225,11931,13095,16605,19885,21825,27675,35793,39285,59655,65475,83025,99425,107379,178965,196425,298275,322137,536895,894825,1610685,2684475]
private lemma ct_97 : testChain 8053425 41 23 7385691 0 0 ch_97 = true := by decide +kernel
private lemma sg_97 : sig 8053425 = 15439116 := by
  change sig (81*25*41*97) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 97),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 97)]
private def t1_97 : Bool :=
  eLoop (10^21) (81*41*97*101^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*97*101^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*101^5) 97 F1 S1 (fun F2 S2 =>
        !okm1_2 41 97 S2 || srchG 101 384261327324253070792183691221959345 (okm1_2 41 97) (leaf4 (10^21)) (10^21) 4 F2 S2 101)
        40 (97^1) (geo 97 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_97_ok : t1_97 = true := by decide +kernel


private def ch_101 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,101,123,135,205,225,303,369,405,505,615,675,909,1025,1107,1515,1845,2025,2525,2727,3075,3321,4141,4545,5535,7575,8181,9225,12423,13635,16605,20705,22725,27675,37269,40905,62115,68175,83025,103525,111807,186345,204525,310575,335421,559035,931725,1677105,2795175]
private lemma ct_101 : testChain 8385525 41 23 7683759 0 0 ch_101 = true := by decide +kernel
private lemma sg_101 : sig 8385525 = 16069284 := by
  change sig (81*25*41*101) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 101),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 101)]
private def t1_101 : Bool :=
  eLoop (10^21) (81*41*101*103^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*101*103^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*103^5) 101 F1 S1 (fun F2 S2 =>
        !okm1_2 41 101 S2 || srchG 103 38810394059749560150010552813417893845 (okm1_2 41 101) (leaf4 (10^21)) (10^21) 4 F2 S2 103)
        40 (101^1) (geo 101 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_101_ok : t1_101 = true := by decide +kernel


private def ch_103 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,103,123,135,205,225,309,369,405,515,615,675,927,1025,1107,1545,1845,2025,2575,2781,3075,3321,4223,4635,5535,7725,8343,9225,12669,13905,16605,21115,23175,27675,38007,41715,63345,69525,83025,105575,114021,190035,208575,316725,342063,570105,950175,1710315,2850525]
private lemma ct_103 : testChain 8551575 41 23 7832793 0 0 ch_103 = true := by decide +kernel
private lemma sg_103 : sig 8551575 = 16384368 := by
  change sig (81*25*41*103) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 103),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 103)]
private def t1_103 : Bool :=
  eLoop (10^21) (81*41*103*107^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*103*107^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*107^5) 103 F1 S1 (fun F2 S2 =>
        !okm1_2 41 103 S2 || srchG 107 3997470588154204695451086939782043066035 (okm1_2 41 103) (leaf4 (10^21)) (10^21) 4 F2 S2 107)
        40 (103^1) (geo 103 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_103_ok : t1_103 = true := by decide +kernel


private def ch_107 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,107,123,135,205,225,321,369,405,535,615,675,963,1025,1107,1605,1845,2025,2675,2889,3075,3321,4387,4815,5535,8025,8667,9225,13161,14445,16605,21935,24075,27675,39483,43335,65805,72225,83025,109675,118449,197415,216675,329025,355347,592245,987075,1776735,2961225]
private lemma ct_107 : testChain 8883675 41 23 8130861 0 0 ch_107 = true := by decide +kernel
private lemma sg_107 : sig 8883675 = 17014536 := by
  change sig (81*25*41*107) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 107),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 107)]
private def t1_107 : Bool :=
  eLoop (10^21) (81*41*107*109^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*107*109^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*109^5) 107 F1 S1 (fun F2 S2 =>
        !okm1_2 41 107 S2 || srchG 109 427729352932499902413266302556678608065745 (okm1_2 41 107) (leaf4 (10^21)) (10^21) 4 F2 S2 109)
        40 (107^1) (geo 107 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_107_ok : t1_107 = true := by decide +kernel


private def ch_109 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,109,123,135,205,225,327,369,405,545,615,675,981,1025,1107,1635,1845,2025,2725,2943,3075,3321,4469,4905,5535,8175,8829,9225,13407,14715,16605,22345,24525,27675,40221,44145,67035,73575,83025,111725,120663,201105,220725,335175,361989,603315,1005525,1809945,3016575]
private lemma ct_109 : testChain 9049725 41 23 8279895 0 0 ch_109 = true := by decide +kernel
private lemma sg_109 : sig 9049725 = 17329620 := by
  change sig (81*25*41*109) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 109),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 109)]
private def t1_109 : Bool :=
  eLoop (10^21) (81*41*109*113^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*109*113^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*113^5) 109 F1 S1 (fun F2 S2 =>
        !okm1_2 41 109 S2 || srchG 113 46622499469642489363046026978677968279166205 (okm1_2 41 109) (leaf4 (10^21)) (10^21) 4 F2 S2 113)
        40 (109^1) (geo 109 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_109_ok : t1_109 = true := by decide +kernel


private def ch_113 : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,113,123,135,205,225,339,369,405,565,615,675,1017,1025,1107,1695,1845,2025,2825,3051,3075,3321,4633,5085,5535,8475,9153,9225,13899,15255,16605,23165,25425,27675,41697,45765,69495,76275,83025,115825,125091,208485,228825,347475,375273,625455,1042425,1876365,3127275]
private lemma ct_113 : testChain 9381825 41 23 8577963 0 0 ch_113 = true := by decide +kernel
private lemma sg_113 : sig 9381825 = 17959788 := by
  change sig (81*25*41*113) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 113),
    sig_mul (by decide : Nat.Coprime (81*25) 41),
    sig_mul (by decide : Nat.Coprime 81 25),
    sig81, sig25, sig41, sig_prime (by norm_num : Nat.Prime 113)]
private def t1_113 : Bool :=
  eLoop (10^21) (81*41*113*127^5) 5 81 121 (fun F0 S0 =>
    eLoop (10^21) (F0*113*127^5) 41 F0 S0 (fun F1 S1 =>
      eLoop (10^21) (F1*127^5) 113 F1 S1 (fun F2 S2 =>
        !okm1_2 41 113 S2 || srchG 127 5268342440069601298024201048590610415545781165 (okm1_2 41 113) (leaf4 (10^21)) (10^21) 4 F2 S2 127)
        40 (113^1) (geo 113 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_113_ok : t1_113 = true := by decide +kernel


set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, he3, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p5, e5⟩, _, ⟨_, rfl, he5, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p41, e41⟩, _, ⟨_, rfl, he41, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain rfl := List.forall₂_nil_left_iff.mp hs3
  obtain ⟨⟨p1, e1⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p2, e2⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p3', e3'⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p4, e4⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨p5', e5'⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨s, hs_exp⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain rfl := List.length_eq_zero_iff.mp hl6
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
    hp4_lo, _, P4, oP4, he4, hp5_lo, _, P5, oP5, he5', hs_lo, _, Sp, oS, hhs, _⟩
  have eq0 : 4 = e3 := g0 rfl
  subst e3
  change 2 ≤ e5 at he5
  change 1 ≤ e41 at he41
  intro n top hw hdef
  have en : n = 81*5^e5*41^e41*p1^e1*p2^e2*p3'^e3'*p4^e4*p5'^e5'*s^hs_exp := by simp [n]; ring
  have hp1_le : p1 ≤ 126 := by
    by_contra hgt; push Not at hgt
    have prime_ge : ∀ a b p : ℕ, p.Prime → a ≤ p → (∀ x, a ≤ x → x < b → ¬ x.Prime) → b ≤ p := by
      intro a b p hp ha hn; by_contra h; exact hn p ha (by omega) hp
    have hq2 : 131 ≤ p2 := prime_ge 129 131 p2 P2 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num)
    have hq3 : 137 ≤ p3' := prime_ge 133 137 p3' P3 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num)
    have hq4 : 139 ≤ p4 := by omega
    have hq5 : 149 ≤ p5' := prime_ge 141 149 p5' P5 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num)
    have hq6 : 151 ≤ s := by omega
    have := sig_ratio_7_81 (a1:=127) (a2:=131) (a3:=137) (a4:=139) (a5:=149) (a6:=151)
      P1 P2 P3 P4 P5 Sp
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgt hq2 hq3 hq4 hq5 hq6 (by omega) (by norm_num)
      (e1:=e1) (e2:=e2) (e3:=e3') (e4:=e4) (e5:=e5') (e6:=hs_exp) (b5:=e5) (b41:=e41)
    dsimp only at this; rw [← en] at this
    have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
  have hp1_cases : p1 = 47 ∨ p1 = 53 ∨ p1 = 59 ∨ p1 = 61 ∨ p1 = 67 ∨ p1 = 71 ∨ p1 = 73 ∨ p1 = 79 ∨ p1 = 83 ∨ p1 = 89 ∨ p1 = 97 ∨ p1 = 101 ∨ p1 = 103 ∨ p1 = 107 ∨ p1 = 109 ∨ p1 = 113 := by
    have : p1 ∈ [47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] := by
      interval_cases p1 <;> first | decide | (exfalso; revert P1; decide)
    simpa using this
  rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp2g : 53 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 59 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 61 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 67 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=47) (pMin:=53) (K:=41) (L:=23) (S:=3659841) (W:=89263)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM53
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_47 ct_47 (by rw [sg_47]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 9803145 ≤ M := hM
        have k1 : 3659841*9803145 ≤ 3659841*M := Nat.mul_le_mul_left _ hM'
        have k2 : 1559910956518 ≤ s := by norm_num at k1 hc; omega
        have htop' : 3902175*M*s < 10^21 := by convert htop using 1
        have k3 : 3902175*9803145*1559910956518 ≤ 3902175*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 47 ≤ 47^e1 := Nat.le_self_pow (by omega) 47
        have h2_ : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 59 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 61 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 89264 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 89266 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 47 ≤ 81 * 5^e5 * 41^e41 * 47^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 47 * 53 ≤ 81 * 5^e5 * 41^e41 * 47^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 47 * 53 * 59 ≤ 81 * 5^e5 * 41^e41 * 47^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 47 * 53 * 59 * 61 ≤ 81 * 5^e5 * 41^e41 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 47 * 53 * 59 * 61 * 89264 ≤ 81 * 5^e5 * 41^e41 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 47 * 53 * 59 * 61 * 89264 * 89266 ≤
            81 * 5^e5 * 41^e41 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_47_ok top hw hdef
  · have hp2g : 59 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 71 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=53) (pMin:=59) (K:=41) (L:=23) (S:=4106943) (W:=100168)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM59
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_53 ct_53 (by rw [sg_53]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 14737905 ≤ M := hM
        have k1 : 4106943*14737905 ≤ 4106943*M := Nat.mul_le_mul_left _ hM'
        have k2 : 2631640685843 ≤ s := by norm_num at k1 hc; omega
        have htop' : 4400325*M*s < 10^21 := by convert htop using 1
        have k3 : 4400325*14737905*2631640685843 ≤ 4400325*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 53 ≤ 53^e1 := Nat.le_self_pow (by omega) 53
        have h2_ : 59 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 61 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 67 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 100169 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 100171 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 53 ≤ 81 * 5^e5 * 41^e41 * 53^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 53 * 59 ≤ 81 * 5^e5 * 41^e41 * 53^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 53 * 59 * 61 ≤ 81 * 5^e5 * 41^e41 * 53^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 53 * 59 * 61 * 67 ≤ 81 * 5^e5 * 41^e41 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 53 * 59 * 61 * 67 * 100169 ≤ 81 * 5^e5 * 41^e41 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 53 * 59 * 61 * 67 * 100169 * 100171 ≤
            81 * 5^e5 * 41^e41 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_53_ok top hw hdef
  · have hp2g : 61 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 73 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=59) (pMin:=61) (K:=41) (L:=23) (S:=4554045) (W:=111073)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM61
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_59 ct_59 (by rw [sg_59]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 16736265 ≤ M := hM
        have k1 : 4554045*16736265 ≤ 4554045*M := Nat.mul_le_mul_left _ hM'
        have k2 : 3313813214865 ≤ s := by norm_num at k1 hc; omega
        have htop' : 4898475*M*s < 10^21 := by convert htop using 1
        have k3 : 4898475*16736265*3313813214865 ≤ 4898475*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 59 ≤ 59^e1 := Nat.le_self_pow (by omega) 59
        have h2_ : 61 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 67 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 71 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 111074 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 111076 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 59 ≤ 81 * 5^e5 * 41^e41 * 59^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 59 * 61 ≤ 81 * 5^e5 * 41^e41 * 59^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 59 * 61 * 67 ≤ 81 * 5^e5 * 41^e41 * 59^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 59 * 61 * 67 * 71 ≤ 81 * 5^e5 * 41^e41 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 59 * 61 * 67 * 71 * 111074 ≤ 81 * 5^e5 * 41^e41 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 59 * 61 * 67 * 71 * 111074 * 111076 ≤
            81 * 5^e5 * 41^e41 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_59_ok top hw hdef
  · have hp2g : 67 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 79 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=61) (pMin:=67) (K:=41) (L:=23) (S:=4703079) (W:=114708)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM67
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_61 ct_61 (by rw [sg_61]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 23961009 ≤ M := hM
        have k1 : 4703079*23961009 ≤ 4703079*M := Nat.mul_le_mul_left _ hM'
        have k2 : 4899587749856 ≤ s := by norm_num at k1 hc; omega
        have htop' : 5064525*M*s < 10^21 := by convert htop using 1
        have k3 : 5064525*23961009*4899587749856 ≤ 5064525*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 61 ≤ 61^e1 := Nat.le_self_pow (by omega) 61
        have h2_ : 67 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 71 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 73 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 114709 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 114711 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 61 ≤ 81 * 5^e5 * 41^e41 * 61^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 61 * 67 ≤ 81 * 5^e5 * 41^e41 * 61^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 61 * 67 * 71 ≤ 81 * 5^e5 * 41^e41 * 61^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 61 * 67 * 71 * 73 ≤ 81 * 5^e5 * 41^e41 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 61 * 67 * 71 * 73 * 114709 ≤ 81 * 5^e5 * 41^e41 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 61 * 67 * 71 * 73 * 114709 * 114711 ≤
            81 * 5^e5 * 41^e41 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_61_ok top hw hdef
  · have hp2g : 71 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 73 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 79 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 83 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=67) (pMin:=71) (K:=41) (L:=23) (S:=5150181) (W:=125613)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM71
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_67 ct_67 (by rw [sg_67]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 29931825 ≤ M := hM
        have k1 : 5150181*29931825 ≤ 5150181*M := Nat.mul_le_mul_left _ hM'
        have k2 : 6702361583056 ≤ s := by norm_num at k1 hc; omega
        have htop' : 5562675*M*s < 10^21 := by convert htop using 1
        have k3 : 5562675*29931825*6702361583056 ≤ 5562675*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 67 ≤ 67^e1 := Nat.le_self_pow (by omega) 67
        have h2_ : 71 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 73 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 79 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 125614 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 125616 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 67 ≤ 81 * 5^e5 * 41^e41 * 67^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 67 * 71 ≤ 81 * 5^e5 * 41^e41 * 67^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 67 * 71 * 73 ≤ 81 * 5^e5 * 41^e41 * 67^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 67 * 71 * 73 * 79 ≤ 81 * 5^e5 * 41^e41 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 67 * 71 * 73 * 79 * 125614 ≤ 81 * 5^e5 * 41^e41 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 67 * 71 * 73 * 79 * 125614 * 125616 ≤
            81 * 5^e5 * 41^e41 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_67_ok top hw hdef
  · have hp2g : 73 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 79 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 83 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 89 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=71) (pMin:=73) (K:=41) (L:=23) (S:=5448249) (W:=132883)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM73
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_71 ct_71 (by rw [sg_71]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 33304425 ≤ M := hM
        have k1 : 5448249*33304425 ≤ 5448249*M := Nat.mul_le_mul_left _ hM'
        have k2 : 7889165226165 ≤ s := by norm_num at k1 hc; omega
        have htop' : 5894775*M*s < 10^21 := by convert htop using 1
        have k3 : 5894775*33304425*7889165226165 ≤ 5894775*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 71 ≤ 71^e1 := Nat.le_self_pow (by omega) 71
        have h2_ : 73 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 79 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 83 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 132884 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 132886 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 71 ≤ 81 * 5^e5 * 41^e41 * 71^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 71 * 73 ≤ 81 * 5^e5 * 41^e41 * 71^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 71 * 73 * 79 ≤ 81 * 5^e5 * 41^e41 * 71^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 71 * 73 * 79 * 83 ≤ 81 * 5^e5 * 41^e41 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 71 * 73 * 79 * 83 * 132884 ≤ 81 * 5^e5 * 41^e41 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 71 * 73 * 79 * 83 * 132884 * 132886 ≤
            81 * 5^e5 * 41^e41 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_71_ok top hw hdef
  · have hp2g : 79 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 83 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 89 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 97 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=73) (pMin:=79) (K:=41) (L:=23) (S:=5597283) (W:=136517)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM79
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_73 ct_73 (by rw [sg_73]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 45144945 ≤ M := hM
        have k1 : 5597283*45144945 ≤ 5597283*M := Nat.mul_le_mul_left _ hM'
        have k2 : 10986479703670 ≤ s := by norm_num at k1 hc; omega
        have htop' : 6060825*M*s < 10^21 := by convert htop using 1
        have k3 : 6060825*45144945*10986479703670 ≤ 6060825*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 73 ≤ 73^e1 := Nat.le_self_pow (by omega) 73
        have h2_ : 79 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 83 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 89 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 136518 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 136520 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 73 ≤ 81 * 5^e5 * 41^e41 * 73^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 73 * 79 ≤ 81 * 5^e5 * 41^e41 * 73^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 73 * 79 * 83 ≤ 81 * 5^e5 * 41^e41 * 73^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 73 * 79 * 83 * 89 ≤ 81 * 5^e5 * 41^e41 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 73 * 79 * 83 * 89 * 136518 ≤ 81 * 5^e5 * 41^e41 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 73 * 79 * 83 * 89 * 136518 * 136520 ≤
            81 * 5^e5 * 41^e41 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_73_ok top hw hdef
  · have hp2g : 83 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 89 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 97 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 101 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=79) (pMin:=83) (K:=41) (L:=23) (S:=6044385) (W:=147422)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM83
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_79 ct_79 (by rw [sg_79]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 54626865 ≤ M := hM
        have k1 : 6044385*54626865 ≤ 6044385*M := Nat.mul_le_mul_left _ hM'
        have k2 : 14355904495782 ≤ s := by norm_num at k1 hc; omega
        have htop' : 6558975*M*s < 10^21 := by convert htop using 1
        have k3 : 6558975*54626865*14355904495782 ≤ 6558975*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 79 ≤ 79^e1 := Nat.le_self_pow (by omega) 79
        have h2_ : 83 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 89 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 97 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 147423 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 147425 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 79 ≤ 81 * 5^e5 * 41^e41 * 79^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 79 * 83 ≤ 81 * 5^e5 * 41^e41 * 79^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 79 * 83 * 89 ≤ 81 * 5^e5 * 41^e41 * 79^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 79 * 83 * 89 * 97 ≤ 81 * 5^e5 * 41^e41 * 79^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 79 * 83 * 89 * 97 * 147423 ≤ 81 * 5^e5 * 41^e41 * 79^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 79 * 83 * 89 * 97 * 147423 * 147425 ≤
            81 * 5^e5 * 41^e41 * 79^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_79_ok top hw hdef
  · have hp2g : 89 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 97 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 101 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 103 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=83) (pMin:=89) (K:=41) (L:=23) (S:=6342453) (W:=154692)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM89
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_83 ct_83 (by rw [sg_83]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 71554665 ≤ M := hM
        have k1 : 6342453*71554665 ≤ 6342453*M := Nat.mul_le_mul_left _ hM'
        have k2 : 19731830421444 ≤ s := by norm_num at k1 hc; omega
        have htop' : 6891075*M*s < 10^21 := by convert htop using 1
        have k3 : 6891075*71554665*19731830421444 ≤ 6891075*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 83 ≤ 83^e1 := Nat.le_self_pow (by omega) 83
        have h2_ : 89 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 97 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 101 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 154693 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 154695 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 83 ≤ 81 * 5^e5 * 41^e41 * 83^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 83 * 89 ≤ 81 * 5^e5 * 41^e41 * 83^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 83 * 89 * 97 ≤ 81 * 5^e5 * 41^e41 * 83^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 83 * 89 * 97 * 101 ≤ 81 * 5^e5 * 41^e41 * 83^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 83 * 89 * 97 * 101 * 154693 ≤ 81 * 5^e5 * 41^e41 * 83^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 83 * 89 * 97 * 101 * 154693 * 154695 ≤
            81 * 5^e5 * 41^e41 * 83^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_83_ok top hw hdef
  · have hp2g : 97 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 101 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 103 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 107 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=89) (pMin:=97) (K:=41) (L:=23) (S:=6789555) (W:=165597)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM97
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_89 ct_89 (by rw [sg_89]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 99900009 ≤ M := hM
        have k1 : 6789555*99900009 ≤ 6789555*M := Nat.mul_le_mul_left _ hM'
        have k2 : 29490287200259 ≤ s := by norm_num at k1 hc; omega
        have htop' : 7389225*M*s < 10^21 := by convert htop using 1
        have k3 : 7389225*99900009*29490287200259 ≤ 7389225*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 89 ≤ 89^e1 := Nat.le_self_pow (by omega) 89
        have h2_ : 97 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 101 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 103 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 165598 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 165600 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 89 ≤ 81 * 5^e5 * 41^e41 * 89^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 89 * 97 ≤ 81 * 5^e5 * 41^e41 * 89^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 89 * 97 * 101 ≤ 81 * 5^e5 * 41^e41 * 89^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 89 * 97 * 101 * 103 ≤ 81 * 5^e5 * 41^e41 * 89^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 89 * 97 * 101 * 103 * 165598 ≤ 81 * 5^e5 * 41^e41 * 89^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 89 * 97 * 101 * 103 * 165598 * 165600 ≤
            81 * 5^e5 * 41^e41 * 89^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_89_ok top hw hdef
  · have hp2g : 101 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 103 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 107 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 109 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=97) (pMin:=101) (K:=41) (L:=23) (S:=7385691) (W:=180137)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM101
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_97 ct_97 (by rw [sg_97]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 116877705 ≤ M := hM
        have k1 : 7385691*116877705 ≤ 7385691*M := Nat.mul_le_mul_left _ hM'
        have k2 : 37531417996484 ≤ s := by norm_num at k1 hc; omega
        have htop' : 8053425*M*s < 10^21 := by convert htop using 1
        have k3 : 8053425*116877705*37531417996484 ≤ 8053425*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 97 ≤ 97^e1 := Nat.le_self_pow (by omega) 97
        have h2_ : 101 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 103 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 107 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 180138 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 180140 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 97 ≤ 81 * 5^e5 * 41^e41 * 97^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 97 * 101 ≤ 81 * 5^e5 * 41^e41 * 97^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 97 * 101 * 103 ≤ 81 * 5^e5 * 41^e41 * 97^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 97 * 101 * 103 * 107 ≤ 81 * 5^e5 * 41^e41 * 97^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 97 * 101 * 103 * 107 * 180138 ≤ 81 * 5^e5 * 41^e41 * 97^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 97 * 101 * 103 * 107 * 180138 * 180140 ≤
            81 * 5^e5 * 41^e41 * 97^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_97_ok top hw hdef
  · have hp2g : 103 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 107 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 109 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 113 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=101) (pMin:=103) (K:=41) (L:=23) (S:=7683759) (W:=187407)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM103
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_101 ct_101 (by rw [sg_101]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 126135345 ≤ M := hM
        have k1 : 7683759*126135345 ≤ 7683759*M := Nat.mul_le_mul_left _ hM'
        have k2 : 42138851841818 ≤ s := by norm_num at k1 hc; omega
        have htop' : 8385525*M*s < 10^21 := by convert htop using 1
        have k3 : 8385525*126135345*42138851841818 ≤ 8385525*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 101 ≤ 101^e1 := Nat.le_self_pow (by omega) 101
        have h2_ : 103 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 107 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 109 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 187408 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 187410 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 101 ≤ 81 * 5^e5 * 41^e41 * 101^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 101 * 103 ≤ 81 * 5^e5 * 41^e41 * 101^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 101 * 103 * 107 ≤ 81 * 5^e5 * 41^e41 * 101^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 101 * 103 * 107 * 109 ≤ 81 * 5^e5 * 41^e41 * 101^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 101 * 103 * 107 * 109 * 187408 ≤ 81 * 5^e5 * 41^e41 * 101^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 101 * 103 * 107 * 109 * 187408 * 187410 ≤
            81 * 5^e5 * 41^e41 * 101^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_101_ok top hw hdef
  · have hp2g : 107 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 109 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 113 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 127 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=103) (pMin:=107) (K:=41) (L:=23) (S:=7832793) (W:=191042)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM107
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_103 ct_103 (by rw [sg_103]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 146289009 ≤ M := hM
        have k1 : 7832793*146289009 ≤ 7832793*M := Nat.mul_le_mul_left _ hM'
        have k2 : 49819631550961 ≤ s := by norm_num at k1 hc; omega
        have htop' : 8551575*M*s < 10^21 := by convert htop using 1
        have k3 : 8551575*146289009*49819631550961 ≤ 8551575*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 103 ≤ 103^e1 := Nat.le_self_pow (by omega) 103
        have h2_ : 107 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 109 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 113 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 191043 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 191045 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 103 ≤ 81 * 5^e5 * 41^e41 * 103^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 103 * 107 ≤ 81 * 5^e5 * 41^e41 * 103^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 103 * 107 * 109 ≤ 81 * 5^e5 * 41^e41 * 103^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 103 * 107 * 109 * 113 ≤ 81 * 5^e5 * 41^e41 * 103^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 103 * 107 * 109 * 113 * 191043 ≤ 81 * 5^e5 * 41^e41 * 103^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 103 * 107 * 109 * 113 * 191043 * 191045 ≤
            81 * 5^e5 * 41^e41 * 103^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_103_ok top hw hdef
  · have hp2g : 109 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 113 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 127 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 131 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=107) (pMin:=109) (K:=41) (L:=23) (S:=8130861) (W:=198312)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM109
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_107 ct_107 (by rw [sg_107]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 157226505 ≤ M := hM
        have k1 : 8130861*157226505 ≤ 8130861*M := Nat.mul_le_mul_left _ hM'
        have k2 : 55582037290034 ≤ s := by norm_num at k1 hc; omega
        have htop' : 8883675*M*s < 10^21 := by convert htop using 1
        have k3 : 8883675*157226505*55582037290034 ≤ 8883675*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 107 ≤ 107^e1 := Nat.le_self_pow (by omega) 107
        have h2_ : 109 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 113 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 127 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 198313 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 198315 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 107 ≤ 81 * 5^e5 * 41^e41 * 107^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 107 * 109 ≤ 81 * 5^e5 * 41^e41 * 107^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 107 * 109 * 113 ≤ 81 * 5^e5 * 41^e41 * 107^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 107 * 109 * 113 * 127 ≤ 81 * 5^e5 * 41^e41 * 107^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 107 * 109 * 113 * 127 * 198313 ≤ 81 * 5^e5 * 41^e41 * 107^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 107 * 109 * 113 * 127 * 198313 * 198315 ≤
            81 * 5^e5 * 41^e41 * 107^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_107_ok top hw hdef
  · have hp2g : 113 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 127 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 131 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 137 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=109) (pMin:=113) (K:=41) (L:=23) (S:=8279895) (W:=201947)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM113
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_109 ct_109 (by rw [sg_109]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 180929385 ≤ M := hM
        have k1 : 8279895*180929385 ≤ 8279895*M := Nat.mul_le_mul_left _ hM'
        have k2 : 65133752618024 ≤ s := by norm_num at k1 hc; omega
        have htop' : 9049725*M*s < 10^21 := by convert htop using 1
        have k3 : 9049725*180929385*65133752618024 ≤ 9049725*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 109 ≤ 109^e1 := Nat.le_self_pow (by omega) 109
        have h2_ : 113 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 127 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 131 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 201948 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 201950 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 109 ≤ 81 * 5^e5 * 41^e41 * 109^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 109 * 113 ≤ 81 * 5^e5 * 41^e41 * 109^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 109 * 113 * 127 ≤ 81 * 5^e5 * 41^e41 * 109^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 109 * 113 * 127 * 131 ≤ 81 * 5^e5 * 41^e41 * 109^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 109 * 113 * 127 * 131 * 201948 ≤ 81 * 5^e5 * 41^e41 * 109^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 109 * 113 * 127 * 131 * 201948 * 201950 ≤
            81 * 5^e5 * 41^e41 * 109^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_109_ok top hw hdef
  · have hp2g : 127 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 131 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 137 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 139 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_41_direct (p1:=113) (pMin:=127) (K:=41) (L:=23) (S:=8577963) (W:=209217)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM127
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he41 he1 he2 he3' he4 he5' hhs
      ch_113 ct_113 (by rw [sg_113]) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 285441009 ≤ M := hM
        have k1 : 8577963*285441009 ≤ 8577963*M := Nat.mul_le_mul_left _ hM'
        have k2 : 106456626690636 ≤ s := by norm_num at k1 hc; omega
        have htop' : 9381825*M*s < 10^21 := by convert htop using 1
        have k3 : 9381825*285441009*106456626690636 ≤ 9381825*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 113 ≤ 113^e1 := Nat.le_self_pow (by omega) 113
        have h2_ : 127 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 131 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 137 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 209218 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 209220 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h41e : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
        have h0_ : 81 * 25 * 41 ≤ 81 * 5^e5 * 41^e41 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5e) h41e
        have hL1 : 81 * 25 * 41 * 113 ≤ 81 * 5^e5 * 41^e41 * 113^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 81 * 25 * 41 * 113 * 127 ≤ 81 * 5^e5 * 41^e41 * 113^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 81 * 25 * 41 * 113 * 127 * 131 ≤ 81 * 5^e5 * 41^e41 * 113^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 81 * 25 * 41 * 113 * 127 * 131 * 137 ≤ 81 * 5^e5 * 41^e41 * 113^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 81 * 25 * 41 * 113 * 127 * 131 * 137 * 209218 ≤ 81 * 5^e5 * 41^e41 * 113^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 81 * 25 * 41 * 113 * 127 * 131 * 137 * 209218 * 209220 ≤
            81 * 5^e5 * 41^e41 * 113^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_113_ok top hw hdef
