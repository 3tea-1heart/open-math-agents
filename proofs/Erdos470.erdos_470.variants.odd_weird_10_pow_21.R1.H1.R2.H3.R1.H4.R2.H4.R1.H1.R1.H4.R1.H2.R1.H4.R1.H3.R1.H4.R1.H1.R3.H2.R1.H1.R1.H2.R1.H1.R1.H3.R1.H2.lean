import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen/srchG/sig_ratio_7 framework for 3^2 * 5^e * 29^2 (depth-17 H2).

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

private def start0 : Finset ℕ := {145,87,75,45,29,25,15,9,5,3,1}
private lemma init0 : band start0 37 := by
  intro i lo hi
  change i+37 ≤ 439 at hi
  have u : i ≤ 402 := by omega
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
  · exact ⟨{1,5,45},by decide,by decide⟩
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
  · exact ⟨{5,15,45},by decide,by decide⟩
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
  · exact ⟨{1,5,25,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,9,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,29,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,45},by decide,by decide⟩
  · exact ⟨{1,5,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,45},by decide,by decide⟩
  · exact ⟨{1,9,25,29,45},by decide,by decide⟩
  · exact ⟨{1,9,25,75},by decide,by decide⟩
  · exact ⟨{3,9,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,45},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,45},by decide,by decide⟩
  · exact ⟨{1,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,45},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,75},by decide,by decide⟩
  · exact ⟨{1,5,25,29,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,75},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,75},by decide,by decide⟩
  · exact ⟨{5,15,45,75},by decide,by decide⟩
  · exact ⟨{3,9,25,29,75},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,75},by decide,by decide⟩
  · exact ⟨{1,15,25,29,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,75},by decide,by decide⟩
  · exact ⟨{5,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,5,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,9,25,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45,75},by decide,by decide⟩
  · exact ⟨{5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,87},by decide,by decide⟩
  · exact ⟨{3,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,9,25,29,45,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,25,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,75,87},by decide,by decide⟩
  · exact ⟨{1,5,25,29,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,29,75,87},by decide,by decide⟩
  · exact ⟨{5,15,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,75,87},by decide,by decide⟩
  · exact ⟨{5,9,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,5,25,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,145},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{3,9,15,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,145},by decide,by decide⟩
  · exact ⟨{3,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,75,145},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,75,145},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,75,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75,87},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,5,25,45,75,145},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,9,25,45,75,145},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45,75,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{5,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,29,45,75,145},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,87,145},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{3,9,15,29,45,75,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,9,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,87,145},by decide,by decide⟩
  · exact ⟨{3,9,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,9,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{5,9,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,75,145},by decide,by decide⟩
  · exact ⟨{1,5,15,25,75,87,145},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,9,15,25,75,87,145},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,75,87,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,9,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{5,15,45,75,87,145},by decide,by decide⟩
  · exact ⟨{3,9,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,9,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{5,9,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,9,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{3,5,9,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{5,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{3,5,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,9,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,9,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{3,9,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,9,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{5,15,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,9,29,45,75,87,145},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,45,75,87,145},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45,75,87,145},by decide,by decide⟩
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

private def PL73 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
private lemma cop_PRM73 (p : ℕ) (hp : p.Prime) (h : 73 ≤ p) : Nat.gcd p 92990138354449826827902565 = 1 :=
  cop_PL PL73 (by decide) (by decide) hp h
private def PL79 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
private lemma cop_PRM79 (p : ℕ) (hp : p.Prime) (h : 79 ≤ p) : Nat.gcd p 6788280099874837358436887245 = 1 :=
  cop_PL PL79 (by decide) (by decide) hp h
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


private lemma sig841 : sig 841 = 871 := by
  rw [show (841:ℕ) = 29^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 29)]
  decide

private lemma excl_29_gen {p1 pMin prm E a b R : ℕ}
    (hp1 : 43 ≤ p1) (hpM : 47 ≤ pMin)
    (hcopPrm : ∀ p, p.Prime → pMin ≤ p → Nat.gcd p prm = 1)
    (h1k : ∀ F1 S1 F2 S2, F1 = 9 * 5^(2+a) * 841 → S1 = 13 * geo 5 (2+a) * 871 →
      F2 = F1 * p1^(1+b) → S2 = S1 * geo p1 (1+b) →
      (!okm1_2 29 p1 S2 || srchG pMin prm (okm1_2 29 p1) (leaf4 (10^21)) (10^21) 4 F2 S2 pMin) = true)
    (h36k : ∀ F1 S1 F2 S2, F1 = 9 * 5^(2+a) * 841 → S1 = 13 * geo 5 (2+a) * 871 →
      F2 = F1 * p1^(1+b) → S2 = S1 * geo p1 (1+b) →
      (!okm36_2 29 p1 S2 || srchG pMin prm (okm36_2 29 p1) (leaf36 (10^21)) (10^21) 4 F2 S2 pMin) = true)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (oddN : Odd (9 * 5^(2+a) * 841 * p1^(1+b) * R))
    (hR : Rest 4 pMin R)
    (top : 9 * 5^(2+a) * 841 * p1^(1+b) * R < 10^21)
    (eqn : sig (9 * 5^(2+a) * 841 * p1^(1+b) * R) = 2 * (9 * 5^(2+a) * 841 * p1^(1+b) * R) + E)
    (defi : ∀ d ∈ (9 * 5^(2+a) * 841 * p1^(1+b) * R).properDivisors, sig d < 2*d) : False := by
  set F1 := 9 * 5^(2+a) * 841 with hF1
  set c := F1 * p1^(1+b) with hc
  have dK : 3 * 5 * 29 * p1 ∣ c := by
    rw [hc, hF1]
    have h1 : 3 ∣ 9 := ⟨3, by norm_num⟩
    have h2 : 5 ∣ 5^(2+a) := dvd_pow_self 5 (by omega)
    have h3 : 29 ∣ 841 := ⟨29, by norm_num⟩
    have h4 : p1 ∣ p1^(1+b) := dvd_pow_self p1 (by omega)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) h3) h4
  have cpR : ∀ u, u.Prime → u < pMin → Nat.Coprime u R := fun u hu hlt =>
    (Nat.Prime.coprime_iff_not_dvd hu).mpr (rest_ndvd 4 pMin R hR u hu hlt)
  have cop : Nat.Coprime c R := by
    rw [hc, hF1]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by omega)))
          (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by omega))))
        (by rw [show (841:ℕ)=29^2 by norm_num]; exact Nat.Coprime.pow_left 2 (cpR 29 (by norm_num) (by omega))))
      (Nat.Coprime.pow_left _ (cpR p1 hP1 hRlt))
  have hsig1 : sig F1 = 13 * geo 5 (2+a) * 871 := by
    rw [hF1]
    have c5 : Nat.Coprime 9 (5^(2+a)) := Nat.Coprime.pow_right _ (by norm_num)
    have c29 : Nat.Coprime (9 * 5^(2+a)) 841 :=
      Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
    rw [sig_mul c29, sig_mul c5, sig9, sig_pow_geo (by norm_num : Nat.Prime 5), sig841]
  have hsigc : sig c = sig F1 * geo p1 (1+b) := by
    rw [hc]
    have cp1 : Nat.Coprime F1 (p1^(1+b)) := Nat.Coprime.pow_right _
      (by
        rw [hF1]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (by rw [show (9:ℕ)=3^2 by norm_num]; exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega)))
            (Nat.Coprime.pow_left _ ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
          (by rw [show (841:ℕ)=29^2 by norm_num]; exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hP1).mpr (by omega))))
    rw [sig_mul cp1, sig_pow_geo hP1]
  have cpos : 0 < c := by rw [hc, hF1]; have := hP1.pos; positivity
  have ok1 : ∀ {E0 : ℕ}, E0 = 2 ∨ E0 = 7 ∨ E0 = 11 ∨ E0 = 22 →
      (∀ c' R', 3 * 5 * 29 * p1 ∣ c' → (false = true → Odd (c' * R')) →
        sig (c' * R') = 2 * (c' * R') + E0 → Nat.Coprime c' R' → okm1_2 29 p1 (sig c') = true) := by
    intro E0 hE0 c' R' hd _ heq' cp'
    rw [sig_mul cp'] at heq'
    have d3 : 3 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨5*29*p1, by ring⟩ hd) R'
    have d5 : 5 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*29*p1, by ring⟩ hd) R'
    have d29 : 29 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*p1, by ring⟩ hd) R'
    have dp1 : p1 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*29, by ring⟩ hd) R'
    exact okm1_2_true d3 d5 d29 dp1 heq' (by omega) (by omega)
      (fun hd' => by have := Nat.le_of_dvd (by omega) hd'; omega)
      (fun hd' => by have := Nat.le_of_dvd (by omega) hd'; omega)
  have run1 : ∀ {E0 : ℕ}, E0 = 2 ∨ E0 = 7 ∨ E0 = 11 ∨ E0 = 22 →
      sig (c * R) = 2 * (c * R) + E0 → False := by
    intro E0 hE0 heq0
    have hok0 := ok1 hE0 c R dK (by simp) heq0 cop
    have hl := h1k F1 (sig F1) c (sig c) hF1 hsig1 hc hsigc
    rw [hok0] at hl; simp only [Bool.not_true, Bool.false_or] at hl
    exact srchG_good (dK := 3*5*29*p1) (E := E0) (oddReq := false) hpM (by rcases hE0 with rfl|rfl|rfl|rfl <;> norm_num)
      hcopPrm (ok1 hE0) (leaf4_good hpM hE0) 4 c pMin R hl le_rfl cpos dK (by simp) cop hR top heq0 defi
  rcases hE with rfl | rfl | rfl | rfl | rfl
  · exact run1 (Or.inl rfl) eqn
  · exact run1 (Or.inr (Or.inl rfl)) eqn
  · exact run1 (Or.inr (Or.inr (Or.inl rfl))) eqn
  · exact run1 (Or.inr (Or.inr (Or.inr rfl))) eqn
  · have ok36 : ∀ c' R', 3 * 5 * 29 * p1 ∣ c' → (true = true → Odd (c' * R')) →
        sig (c' * R') = 2 * (c' * R') + 36 → Nat.Coprime c' R' → okm36_2 29 p1 (sig c') = true := by
      intro c' R' hd hodd' heq' cp'
      rw [sig_mul cp'] at heq'
      have d5 : 5 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*29*p1, by ring⟩ hd) R'
      have d29 : 29 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*p1, by ring⟩ hd) R'
      have dp1 : p1 ∣ c' * R' := dvd_mul_of_dvd_left (dvd_trans ⟨3*5*29, by ring⟩ hd) R'
      exact okm36_2_true (hodd' rfl) d5 d29 dp1 heq' (by norm_num)
        (fun hd' => by have := Nat.le_of_dvd (by norm_num) hd'; omega)
    have hok0 := ok36 c R dK (fun _ => oddN) eqn cop
    have hl := h36k F1 (sig F1) c (sig c) hF1 hsig1 hc hsigc
    rw [hok0] at hl; simp only [Bool.not_true, Bool.false_or] at hl
    exact srchG_good (dK := 3*5*29*p1) (E := 36) (oddReq := true) hpM (by norm_num)
      hcopPrm ok36 (leaf36_good hpM) 4 c pMin R hl le_rfl cpos dK (fun _ => oddN) cop hR top eqn defi

set_option maxHeartbeats 2000000 in
private lemma box_29_direct {p1 pMin prm K L S W a b c d e f g p q t r s : ℕ}
    (hp1_lo : 43 ≤ p1) (hpM_lo : 47 ≤ pMin)
    (hP1 : p1.Prime) (hRlt : p1 < pMin)
    (hL : 1 ≤ L) (hL37 : L = 37) (hK_lo : 43 ≤ K) (hK_hi : K ≤ 75)
    (hcopPrm : ∀ u, u.Prime → pMin ≤ u → Nat.gcd u prm = 1)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oR : Odd r) (oS : Odd s)
    (hp : pMin ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (ds : List ℕ) (cert : testChain (9*25*841*p1) K L S 0 0 ds = true)
    (hS : S + 9*25*841*p1 ≤ sig (9*25*841*p1))
    (hstep : K*W + 2*L ≤ S)
    (hW_ge : pMin ≤ W)
    (hcap1 : 9*25*841*p1 + 6*L ≤ 3*S)
    (hcap2 : 9*25*841*p1 + 56*L ≤ 54*S)
    (hbig : ∀ M, pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ M → 9*25*841*p1 * M * s < 10^21 → (s+2)*L ≤ S*M)
    (hr_le : 9*5^a*841*p1^b*p^c*q^d*t^e*r^f*s^g < 10^21 → r ≤ W)
    (t1_ok : eLoop (10^21) (9*841*p1*pMin^5) 5 9 13 (fun F0 S0 =>
      let F1 := F0 * 841; let S1 := S0 * 871
      eLoop (10^21) (F1*pMin^5) p1 F1 S1 (fun F2 S2 =>
        !okm1_2 29 p1 S2 || srchG pMin prm (okm1_2 29 p1) (leaf4 (10^21)) (10^21) 4 F2 S2 pMin) 40 (p1^1) (geo p1 1))
      40 (5^2) (geo 5 2) = true)
    (t36_ok : eLoop (10^21) (9*841*p1*pMin^5) 5 9 13 (fun F0 S0 =>
      let F1 := F0 * 841; let S1 := S0 * 871
      eLoop (10^21) (F1*pMin^5) p1 F1 S1 (fun F2 S2 =>
        !okm36_2 29 p1 S2 || srchG pMin prm (okm36_2 29 p1) (leaf36 (10^21)) (10^21) 4 F2 S2 pMin) 40 (p1^1) (geo p1 1))
      40 (5^2) (geo 5 2) = true)
    (top : 9*5^a*841*p1^b*p^c*q^d*t^e*r^f*s^g < 10^21)
    (hw : (9*5^a*841*p1^b*p^c*q^d*t^e*r^f*s^g).Weird)
    (hdef : ∀ x ∈ (9*5^a*841*p1^b*p^c*q^d*t^e*r^f*s^g).properDivisors, x.Deficient) : False := by
  subst hL37
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hpc : p ≤ p^c := Nat.le_self_pow (by omega) p
  have hqd : q ≤ q^d := Nat.le_self_pow (by omega) q
  have hte : t ≤ t^e := Nat.le_self_pow (by omega) t
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) r
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) s
  set B := 9*25*841*p1 with hB
  set M := 5^a'*p1^b'*p^c*q^d*t^e*r^f with hM
  have en : 9*5^(a'+2)*841*p1^(b'+1)*p^c*q^d*t^e*r^f*s^g = B * M * s^g := by simp only [hB, hM]; ring
  have Mpos : 0 < M := by simp only [hM]; have := hP1.pos; have := P.pos; have := Q.pos; have := T.pos; have := Rp.pos; positivity
  have Mge : pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ M := by
    have h3 : pMin*(pMin+2)*(pMin+4)*(pMin+6) ≤ p*q*t*r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    have h4 : p*q*t*r ≤ p^c*q^d*t^e*r^f :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpc hqd) hte) hrf
    have h12 : 1 ≤ 5^a' * p1^b' := Nat.one_le_iff_ne_zero.mpr (by have := hP1.pos; positivity)
    have h5 : p^c*q^d*t^e*r^f ≤ M := by
      calc p^c*q^d*t^e*r^f = 1 * (p^c*q^d*t^e*r^f) := by ring
        _ ≤ (5^a' * p1^b') * (p^c*q^d*t^e*r^f) := Nat.mul_le_mul_right _ h12
        _ = M := by rw [hM]; ring
    exact le_trans h3 (le_trans h4 h5)
  have hrW : r ≤ W := hr_le top
  have mx : bounded W M := by
    simp only [hM]
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by omega) _)
      (bound_pwr hP1 (by omega) _))
      (bound_pwr P (by omega) _))
      (bound_pwr Q (by omega) _))
      (bound_pwr T (by omega) _))
      (bound_pwr Rp hrW _)
  have topBM : B*M*s^g < 10^21 := by rw [← en]; exact top
  have big : (s+2)*37 ≤ S*M := hbig M Mge (lt_of_le_of_lt (Nat.mul_le_mul_left (B*M) hsg) topBM)
  have oP1 : Odd p1 := hP1.odd_of_ne_two (by omega)
  have oB : Odd B := by
    rw [hB]
    exact Odd.mul (by norm_num : Odd (9*25*841)) oP1
  have cop : Nat.Coprime (B*M) s := by
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes Rp Sp).mpr (by omega)
    have cp1S : Nat.Coprime p1 s := (Nat.coprime_primes hP1 Sp).mpr (by omega)
    have c3S : Nat.Coprime 3 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c5S : Nat.Coprime 5 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    have c29S : Nat.Coprime 29 s := (Nat.coprime_primes (by norm_num) Sp).mpr (by omega)
    rw [show B*M = 3^2*5^2*29^2*p1*(5^a'*p1^b'*p^c*q^d*t^e*r^f) by simp only [hB, hM]; ring]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 2 c3S) (Nat.Coprime.pow_left 2 c5S))
        (Nat.Coprime.pow_left 2 c29S)) cp1S)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ c5S) (Nat.Coprime.pow_left _ cp1S))
        (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS))
        (Nat.Coprime.pow_left _ ctS)) (Nat.Coprime.pow_left _ crS))
  have oddm : Odd (B*M) := by
    rw [hM]
    exact Odd.mul oB
      (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
        (Odd.pow (by decide)) (Odd.pow oP1)) (Odd.pow oP)) (Odd.pow oQ)) (Odd.pow oT)) (Odd.pow oR))
  have oddN : Odd (B*M*s^g) := Odd.mul oddm (Odd.pow oS)
  have defi : ∀ x ∈ (B*M*s^g).properDivisors, sig x < 2*x := fun x hx => deficient_sig (hdef x (en.symm ▸ hx))
  have sb : ∀ x ∈ start0, x ∣ B ∧ x < B := by
    intro x hx
    have h0 : x ∣ 9*25*841 ∧ x < 9*25*841 := by
      simp only [start0, mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨dvd_mul_of_dvd_left h0.1 p1, lt_of_lt_of_le h0.2 (Nat.le_mul_of_pos_right _ hP1.pos)⟩
  have wi : K + 2*37 ≤ wt start0 := by
    have : wt start0 = 439 := by decide
    omega
  have getFull : ∀ z : Finset ℕ, K + 2*37 ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x + 2*37 ≤ wt z → x ∈ z) → S*M ≤ wt z :=
    fun z hz cl => extendChain cl hz hstep ds cert mx Mpos
  have small : ∀ E : ℕ, 0 < E → E < 37 → 2*(B*M*s^g)+E = sig (B*M*s^g) → hits start0 E := by
    intro E h0 h1 heq
    by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36
    · exfalso
      have hR4 : Rest 4 pMin (p^c*q^d*t^e*r^f*s^g) := by
        rw [show p^c*q^d*t^e*r^f*s^g = p^c*(q^d*(t^e*(r^f*s^g))) by ring]
        exact rest_succ P hp hc (rest_succ Q hq hd (rest_succ T ht he (rest_succ Rp hr hf (rest_zero Sp (by omega) hg))))
      have en' : 9*5^(2+a')*841*p1^(1+b')*(p^c*q^d*t^e*r^f*s^g) = B*M*s^g := by simp only [hB, hM]; ring
      have top' : 9*5^(2+a')*841*p1^(1+b')*(p^c*q^d*t^e*r^f*s^g) < 10^21 := by rw [en', ← en]; exact top
      have Rge : pMin^5 ≤ p^c*q^d*t^e*r^f*s^g := rest_ge 4 pMin _ hR4
      have p1_ : p1 ≤ p1^(1+b') := Nat.le_self_pow (by omega) p1
      have bx : 9*841*p1*pMin^5*5^(2+a') < 10^21 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(2+a')*841) p1_) Rge
        calc 9*841*p1*pMin^5*5^(2+a') = 9*5^(2+a')*841*p1*pMin^5 := by ring
          _ ≤ 9*5^(2+a')*841*p1^(1+b')*(p^c*q^d*t^e*r^f*s^g) := this
          _ < 10^21 := top'
      have bz : 9*5^(2+a')*841*pMin^5*p1^(1+b') < 10^21 := by
        have := Nat.mul_le_mul_left (9*5^(2+a')*841*p1^(1+b')) Rge
        calc 9*5^(2+a')*841*pMin^5*p1^(1+b') = 9*5^(2+a')*841*p1^(1+b')*pMin^5 := by ring
          _ ≤ 9*5^(2+a')*841*p1^(1+b')*(p^c*q^d*t^e*r^f*s^g) := this
          _ < 10^21 := top'
      have h1k : ∀ F1 S1 F2 S2, F1 = 9*5^(2+a')*841 → S1 = 13*geo 5 (2+a')*871 →
          F2 = F1*p1^(1+b') → S2 = S1*geo p1 (1+b') →
          (!okm1_2 29 p1 S2 || srchG pMin prm (okm1_2 29 p1) (leaf4 (10^21)) (10^21) 4 F2 S2 pMin) = true := by
        rintro _ _ _ _ rfl rfl rfl rfl
        exact eLoop_sound (by omega) 40 1 (eLoop_sound (by norm_num) 40 2 t1_ok a' bx) b' bz
      have h36k : ∀ F1 S1 F2 S2, F1 = 9*5^(2+a')*841 → S1 = 13*geo 5 (2+a')*871 →
          F2 = F1*p1^(1+b') → S2 = S1*geo p1 (1+b') →
          (!okm36_2 29 p1 S2 || srchG pMin prm (okm36_2 29 p1) (leaf36 (10^21)) (10^21) 4 F2 S2 pMin) = true := by
        rintro _ _ _ _ rfl rfl rfl rfl
        exact eLoop_sound (by omega) 40 1 (eLoop_sound (by norm_num) 40 2 t36_ok a' bx) b' bz
      exact excl_29_gen hp1_lo hpM_lo hcopPrm h1k h36k hE hP1 hRlt
        (en' ▸ oddN) hR4 top' (en' ▸ heq.symm) (en' ▸ defi)
    · exact small_hits0 E h0 h1 hE
  rw [en] at hw hdef
  exact concludeTopGen (B := B) (K := K) (L := 37) (S := S)
    Sp cop hg (by omega) Mpos oddm (by norm_num) hS hcap1 hcap2 big getFull start0 sb init0 wi small hw hdef


private def ch_43 : List ℕ := [1,3,5,9,15,25,29,43,45,75,87,129,145,215,225,261,387,435,645,725,841,1075,1247,1305,1935,2175,2523,3225,3741,4205,6235,6525,7569,9675,11223,12615,18705,21025,31175,36163,37845,56115,63075,93525,108489,180815,189225,280575,325467,542445,904075,1627335,2712225]
private lemma ct_43 : testChain 8136675 45 37 7307897 0 0 ch_43 = true := by decide +kernel
private lemma sg_43 : sig 8136675 = 15444572 := by
  change sig (9*25*841*43) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 43),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 43)]
private def t1_43 : Bool :=
  eLoop (10^21) (9*841*43*47^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*47^5) 43 F1 S1 (fun F2 S2 =>
      !okm1_2 29 43 S2 || srchG 47 2180460221945005 (okm1_2 29 43) (leaf4 (10^21)) (10^21) 4 F2 S2 47) 40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_43_ok : t1_43 = true := by decide +kernel
private def t36_43 : Bool :=
  eLoop (10^21) (9*841*43*47^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*47^5) 43 F1 S1 (fun F2 S2 =>
      !okm36_2 29 43 S2 || srchG 47 2180460221945005 (okm36_2 29 43) (leaf36 (10^21)) (10^21) 4 F2 S2 47) 40 (43^1) (geo 43 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_43_ok : t36_43 = true := by decide +kernel


private def ch_47 : List ℕ := [1,3,5,9,15,25,29,45,47,75,87,141,145,225,235,261,423,435,705,725,841,1175,1305,1363,2115,2175,2523,3525,4089,4205,6525,6815,7569,10575,12267,12615,20445,21025,34075,37845,39527,61335,63075,102225,118581,189225,197635,306675,355743,592905,988175,1778715,2964525]
private lemma ct_47 : testChain 8893575 45 37 7955049 0 0 ch_47 = true := by decide +kernel
private lemma sg_47 : sig 8893575 = 16848624 := by
  change sig (9*25*841*47) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 47),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 47)]
private def t1_47 : Bool :=
  eLoop (10^21) (9*841*47*53^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*53^5) 47 F1 S1 (fun F2 S2 =>
      !okm1_2 29 47 S2 || srchG 53 102481630431415235 (okm1_2 29 47) (leaf4 (10^21)) (10^21) 4 F2 S2 53) 40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_47_ok : t1_47 = true := by decide +kernel
private def t36_47 : Bool :=
  eLoop (10^21) (9*841*47*53^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*53^5) 47 F1 S1 (fun F2 S2 =>
      !okm36_2 29 47 S2 || srchG 53 102481630431415235 (okm36_2 29 47) (leaf36 (10^21)) (10^21) 4 F2 S2 53) 40 (47^1) (geo 47 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_47_ok : t36_47 = true := by decide +kernel


private def ch_53 : List ℕ := [1,3,5,9,15,25,29,45,53,75,87,145,159,225,261,265,435,477,725,795,841,1305,1325,1537,2175,2385,2523,3975,4205,4611,6525,7569,7685,11925,12615,13833,21025,23055,37845,38425,44573,63075,69165,115275,133719,189225,222865,345825,401157,668595,1114325,2005785,3342975]
private lemma ct_53 : testChain 10028925 45 37 8925777 0 0 ch_53 = true := by decide +kernel
private lemma sg_53 : sig 10028925 = 18954702 := by
  change sig (9*25*841*53) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 53),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 53)]
private def t1_53 : Bool :=
  eLoop (10^21) (9*841*53*59^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*59^5) 53 F1 S1 (fun F2 S2 =>
      !okm1_2 29 53 S2 || srchG 59 5431526412865007455 (okm1_2 29 53) (leaf4 (10^21)) (10^21) 4 F2 S2 59) 40 (53^1) (geo 53 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_53_ok : t1_53 = true := by decide +kernel
private def t36_53 : Bool :=
  eLoop (10^21) (9*841*53*59^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*59^5) 53 F1 S1 (fun F2 S2 =>
      !okm36_2 29 53 S2 || srchG 59 5431526412865007455 (okm36_2 29 53) (leaf36 (10^21)) (10^21) 4 F2 S2 59) 40 (53^1) (geo 53 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_53_ok : t36_53 = true := by decide +kernel


private def ch_59 : List ℕ := [1,3,5,9,15,25,29,45,59,75,87,145,177,225,261,295,435,531,725,841,885,1305,1475,1711,2175,2523,2655,4205,4425,5133,6525,7569,8555,12615,13275,15399,21025,25665,37845,42775,49619,63075,76995,128325,148857,189225,248095,384975,446571,744285,1240475,2232855,3721425]
private lemma ct_59 : testChain 11164275 61 37 9896505 0 0 ch_59 = true := by decide +kernel
private lemma sg_59 : sig 11164275 = 21060780 := by
  change sig (9*25*841*59) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 59),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 59)]
private def t1_59 : Bool :=
  eLoop (10^21) (9*841*59*61^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*61^5) 59 F1 S1 (fun F2 S2 =>
      !okm1_2 29 59 S2 || srchG 61 320460058359035439845 (okm1_2 29 59) (leaf4 (10^21)) (10^21) 4 F2 S2 61) 40 (59^1) (geo 59 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_59_ok : t1_59 = true := by decide +kernel
private def t36_59 : Bool :=
  eLoop (10^21) (9*841*59*61^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*61^5) 59 F1 S1 (fun F2 S2 =>
      !okm36_2 29 59 S2 || srchG 61 320460058359035439845 (okm36_2 29 59) (leaf36 (10^21)) (10^21) 4 F2 S2 61) 40 (59^1) (geo 59 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_59_ok : t36_59 = true := by decide +kernel


private def ch_61 : List ℕ := [1,3,5,9,15,25,29,45,61,75,87,145,183,225,261,305,435,549,725,841,915,1305,1525,1769,2175,2523,2745,4205,4575,5307,6525,7569,8845,12615,13725,15921,21025,26535,37845,44225,51301,63075,79605,132675,153903,189225,256505,398025,461709,769515,1282525,2308545,3847575]
private lemma ct_61 : testChain 11542725 61 37 10220081 0 0 ch_61 = true := by decide +kernel
private lemma sg_61 : sig 11542725 = 21762806 := by
  change sig (9*25*841*61) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 61),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 61)]
private def t1_61 : Bool :=
  eLoop (10^21) (9*841*61*67^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*67^5) 61 F1 S1 (fun F2 S2 =>
      !okm1_2 29 61 S2 || srchG 67 19548063559901161830545 (okm1_2 29 61) (leaf4 (10^21)) (10^21) 4 F2 S2 67) 40 (61^1) (geo 61 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_61_ok : t1_61 = true := by decide +kernel
private def t36_61 : Bool :=
  eLoop (10^21) (9*841*61*67^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*67^5) 61 F1 S1 (fun F2 S2 =>
      !okm36_2 29 61 S2 || srchG 67 19548063559901161830545 (okm36_2 29 61) (leaf36 (10^21)) (10^21) 4 F2 S2 67) 40 (61^1) (geo 61 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_61_ok : t36_61 = true := by decide +kernel


private def ch_67 : List ℕ := [1,3,5,9,15,25,29,45,67,75,87,145,201,225,261,335,435,603,725,841,1005,1305,1675,1943,2175,2523,3015,4205,5025,5829,6525,7569,9715,12615,15075,17487,21025,29145,37845,48575,56347,63075,87435,145725,169041,189225,281735,437175,507123,845205,1408675,2535615,4226025]
private lemma ct_67 : testChain 12678075 75 37 11190809 0 0 ch_67 = true := by decide +kernel
private lemma sg_67 : sig 12678075 = 23868884 := by
  change sig (9*25*841*67) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 67),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 67)]
private def t1_67 : Bool :=
  eLoop (10^21) (9*841*67*71^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*71^5) 67 F1 S1 (fun F2 S2 =>
      !okm1_2 29 67 S2 || srchG 71 1309720258513377842646515 (okm1_2 29 67) (leaf4 (10^21)) (10^21) 4 F2 S2 71) 40 (67^1) (geo 67 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_67_ok : t1_67 = true := by decide +kernel
private def t36_67 : Bool :=
  eLoop (10^21) (9*841*67*71^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*71^5) 67 F1 S1 (fun F2 S2 =>
      !okm36_2 29 67 S2 || srchG 71 1309720258513377842646515 (okm36_2 29 67) (leaf36 (10^21)) (10^21) 4 F2 S2 71) 40 (67^1) (geo 67 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_67_ok : t36_67 = true := by decide +kernel


private def ch_71 : List ℕ := [1,3,5,9,15,25,29,45,71,75,87,145,213,225,261,355,435,639,725,841,1065,1305,1775,2059,2175,2523,3195,4205,5325,6177,6525,7569,10295,12615,15975,18531,21025,30885,37845,51475,59711,63075,92655,154425,179133,189225,298555,463275,537399,895665,1492775,2686995,4478325]
private lemma ct_71 : testChain 13434975 75 37 11837961 0 0 ch_71 = true := by decide +kernel
private lemma sg_71 : sig 13434975 = 25272936 := by
  change sig (9*25*841*71) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 71),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 71)]
private def t1_71 : Bool :=
  eLoop (10^21) (9*841*71*73^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*73^5) 71 F1 S1 (fun F2 S2 =>
      !okm1_2 29 71 S2 || srchG 73 92990138354449826827902565 (okm1_2 29 71) (leaf4 (10^21)) (10^21) 4 F2 S2 73) 40 (71^1) (geo 71 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_71_ok : t1_71 = true := by decide +kernel
private def t36_71 : Bool :=
  eLoop (10^21) (9*841*71*73^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*73^5) 71 F1 S1 (fun F2 S2 =>
      !okm36_2 29 71 S2 || srchG 73 92990138354449826827902565 (okm36_2 29 71) (leaf36 (10^21)) (10^21) 4 F2 S2 73) 40 (71^1) (geo 71 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_71_ok : t36_71 = true := by decide +kernel


private def ch_73 : List ℕ := [1,3,5,9,15,25,29,45,73,75,87,145,219,225,261,365,435,657,725,841,1095,1305,1825,2117,2175,2523,3285,4205,5475,6351,6525,7569,10585,12615,16425,19053,21025,31755,37845,52925,61393,63075,95265,158775,184179,189225,306965,476325,552537,920895,1534825,2762685,4604475]
private lemma ct_73 : testChain 13813425 75 37 12161537 0 0 ch_73 = true := by decide +kernel
private lemma sg_73 : sig 13813425 = 25974962 := by
  change sig (9*25*841*73) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*841) 73),
    sig_mul (by decide : Nat.Coprime (9*25) 841),
    sig_mul (by decide : Nat.Coprime 9 25),
    sig9, sig25, sig841, sig_prime (by norm_num : Nat.Prime 73)]
private def t1_73 : Bool :=
  eLoop (10^21) (9*841*73*79^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*79^5) 73 F1 S1 (fun F2 S2 =>
      !okm1_2 29 73 S2 || srchG 79 6788280099874837358436887245 (okm1_2 29 73) (leaf4 (10^21)) (10^21) 4 F2 S2 79) 40 (73^1) (geo 73 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t1_73_ok : t1_73 = true := by decide +kernel
private def t36_73 : Bool :=
  eLoop (10^21) (9*841*73*79^5) 5 9 13 (fun F0 S0 =>
    let F1 := F0 * 841; let S1 := S0 * 871
    eLoop (10^21) (F1*79^5) 73 F1 S1 (fun F2 S2 =>
      !okm36_2 29 73 S2 || srchG 79 6788280099874837358436887245 (okm36_2 29 73) (leaf36 (10^21)) (10^21) 4 F2 S2 79) 40 (73^1) (geo 73 1))
    40 (5^2) (geo 5 2)
set_option maxHeartbeats 0 in
private lemma t36_73_ok : t36_73 = true := by decide +kernel


set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, he3, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p5, e5⟩, _, ⟨_, rfl, he5, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p29, e29⟩, _, ⟨_, rfl, he29, g29⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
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
  have eq0 : 2 = e3 := g0 rfl
  subst e3
  have eq29 : 2 = e29 := g29 rfl
  subst e29
  intro n top hw hdef
  have en : n = 9*5^e5*841*p1^e1*p2^e2*p3'^e3'*p4^e4*p5'^e5'*s^hs_exp := by simp [n]; ring
  have hp1_le : p1 ≤ 78 := by
    by_contra hgt; push Not at hgt
    have hq2 : 83 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hq3 : 89 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hq4 : 97 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hq5 : 101 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    have hq6 : 103 ≤ s := by by_contra h; push Not at h; interval_cases s <;> first | exact absurd Sp (by decide) | omega
    have := sig_ratio_7 (a1:=29) (a2:=79) (a3:=83) (a4:=89) (a5:=97) (a6:=101) (a7:=103)
      (by norm_num : Nat.Prime 29) P1 P2 P3 P4 P5 Sp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl hgt hq2 hq3 hq4 hq5 hq6 (by norm_num) (by norm_num)
      (e1:=2) (e2:=e1) (e3:=e2) (e4:=e3') (e5:=e4) (e6:=e5') (e7:=hs_exp) (b5:=e5)
    have en0 : 9*5^e5*29^2*p1^e1*p2^e2*p3'^e3'*p4^e4*p5'^e5'*s^hs_exp = n := by rw [en]; ring
    dsimp only at this; rw [en0] at this
    have h1 : n < ∑ i ∈ n.properDivisors, i := hw.1; have h2 := sig_eq n; omega
  have hp1_cases : p1 = 43 ∨ p1 = 47 ∨ p1 = 53 ∨ p1 = 59 ∨ p1 = 61 ∨ p1 = 67 ∨ p1 = 71 ∨ p1 = 73 := by
    have : p1 ∈ [43,47,53,59,61,67,71,73] := by
      interval_cases p1 <;> first | decide | (exfalso; revert P1; decide)
    simpa using this
  rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hp2g : 47 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 53 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 59 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 61 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=43) (pMin:=47) (K:=45) (L:=37) (S:=7307897) (W:=162396)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM47
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_43 ct_43 (by rw [sg_43]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 6225009 ≤ M := hM
        have k1 : 7307897*6225009 ≤ 7307897*M := Nat.mul_le_mul_left _ hM'
        have k2 : 1229506070163 ≤ s := by norm_num at k1 hc; omega
        have htop' : 8136675*M*s < 10^21 := by convert htop using 1
        have k3 : 8136675*6225009*1229506070163 ≤ 8136675*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 43 ≤ 43^e1 := Nat.le_self_pow (by omega) 43
        have h2_ : 47 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 53 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 59 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 162397 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 162399 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 43 ≤ 9 * 5^e5 * 841 * 43^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 43 * 47 ≤ 9 * 5^e5 * 841 * 43^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 43 * 47 * 53 ≤ 9 * 5^e5 * 841 * 43^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 43 * 47 * 53 * 59 ≤ 9 * 5^e5 * 841 * 43^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 43 * 47 * 53 * 59 * 162397 ≤ 9 * 5^e5 * 841 * 43^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 43 * 47 * 53 * 59 * 162397 * 162399 ≤
            9 * 5^e5 * 841 * 43^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_43_ok t36_43_ok top hw hdef
  · have hp2g : 53 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 59 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 61 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 67 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=47) (pMin:=53) (K:=45) (L:=37) (S:=7955049) (W:=176777)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM53
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_47 ct_47 (by rw [sg_47]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 9803145 ≤ M := hM
        have k1 : 7955049*9803145 ≤ 7955049*M := Nat.mul_le_mul_left _ hM'
        have k2 : 2107689157542 ≤ s := by norm_num at k1 hc; omega
        have htop' : 8893575*M*s < 10^21 := by convert htop using 1
        have k3 : 8893575*9803145*2107689157542 ≤ 8893575*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 47 ≤ 47^e1 := Nat.le_self_pow (by omega) 47
        have h2_ : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 59 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 61 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 176778 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 176780 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 47 ≤ 9 * 5^e5 * 841 * 47^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 47 * 53 ≤ 9 * 5^e5 * 841 * 47^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 47 * 53 * 59 ≤ 9 * 5^e5 * 841 * 47^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 47 * 53 * 59 * 61 ≤ 9 * 5^e5 * 841 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 47 * 53 * 59 * 61 * 176778 ≤ 9 * 5^e5 * 841 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 47 * 53 * 59 * 61 * 176778 * 176780 ≤
            9 * 5^e5 * 841 * 47^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_47_ok t36_47_ok top hw hdef
  · have hp2g : 59 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 61 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 67 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 71 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=53) (pMin:=59) (K:=45) (L:=37) (S:=8925777) (W:=198348)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM59
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_53 ct_53 (by rw [sg_53]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 14737905 ≤ M := hM
        have k1 : 8925777*14737905 ≤ 8925777*M := Nat.mul_le_mul_left _ hM'
        have k2 : 3555331175058 ≤ s := by norm_num at k1 hc; omega
        have htop' : 10028925*M*s < 10^21 := by convert htop using 1
        have k3 : 10028925*14737905*3555331175058 ≤ 10028925*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 53 ≤ 53^e1 := Nat.le_self_pow (by omega) 53
        have h2_ : 59 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 61 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 67 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 198349 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 198351 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 53 ≤ 9 * 5^e5 * 841 * 53^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 53 * 59 ≤ 9 * 5^e5 * 841 * 53^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 53 * 59 * 61 ≤ 9 * 5^e5 * 841 * 53^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 53 * 59 * 61 * 67 ≤ 9 * 5^e5 * 841 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 53 * 59 * 61 * 67 * 198349 ≤ 9 * 5^e5 * 841 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 53 * 59 * 61 * 67 * 198349 * 198351 ≤
            9 * 5^e5 * 841 * 53^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_53_ok t36_53_ok top hw hdef
  · have hp2g : 61 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 67 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 71 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 73 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=59) (pMin:=61) (K:=61) (L:=37) (S:=9896505) (W:=162236)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM61
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_59 ct_59 (by rw [sg_59]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 16736265 ≤ M := hM
        have k1 : 9896505*16736265 ≤ 9896505*M := Nat.mul_le_mul_left _ hM'
        have k2 : 4476500817669 ≤ s := by norm_num at k1 hc; omega
        have htop' : 11164275*M*s < 10^21 := by convert htop using 1
        have k3 : 11164275*16736265*4476500817669 ≤ 11164275*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 59 ≤ 59^e1 := Nat.le_self_pow (by omega) 59
        have h2_ : 61 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 67 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 71 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 162237 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 162239 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 59 ≤ 9 * 5^e5 * 841 * 59^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 59 * 61 ≤ 9 * 5^e5 * 841 * 59^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 59 * 61 * 67 ≤ 9 * 5^e5 * 841 * 59^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 59 * 61 * 67 * 71 ≤ 9 * 5^e5 * 841 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 59 * 61 * 67 * 71 * 162237 ≤ 9 * 5^e5 * 841 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 59 * 61 * 67 * 71 * 162237 * 162239 ≤
            9 * 5^e5 * 841 * 59^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_59_ok t36_59_ok top hw hdef
  · have hp2g : 67 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 71 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 73 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 79 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=61) (pMin:=67) (K:=61) (L:=37) (S:=10220081) (W:=167541)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM67
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_61 ct_61 (by rw [sg_61]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 23961009 ≤ M := hM
        have k1 : 10220081*23961009 ≤ 10220081*M := Nat.mul_le_mul_left _ hM'
        have k2 : 6618471697883 ≤ s := by norm_num at k1 hc; omega
        have htop' : 11542725*M*s < 10^21 := by convert htop using 1
        have k3 : 11542725*23961009*6618471697883 ≤ 11542725*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 61 ≤ 61^e1 := Nat.le_self_pow (by omega) 61
        have h2_ : 67 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 71 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 73 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 167542 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 167544 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 61 ≤ 9 * 5^e5 * 841 * 61^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 61 * 67 ≤ 9 * 5^e5 * 841 * 61^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 61 * 67 * 71 ≤ 9 * 5^e5 * 841 * 61^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 61 * 67 * 71 * 73 ≤ 9 * 5^e5 * 841 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 61 * 67 * 71 * 73 * 167542 ≤ 9 * 5^e5 * 841 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 61 * 67 * 71 * 73 * 167542 * 167544 ≤
            9 * 5^e5 * 841 * 61^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_61_ok t36_61_ok top hw hdef
  · have hp2g : 71 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 73 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 79 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 83 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=67) (pMin:=71) (K:=75) (L:=37) (S:=11190809) (W:=149209)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM71
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_67 ct_67 (by rw [sg_67]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 29931825 ≤ M := hM
        have k1 : 11190809*29931825 ≤ 11190809*M := Nat.mul_le_mul_left _ hM'
        have k2 : 9053009097199 ≤ s := by norm_num at k1 hc; omega
        have htop' : 12678075*M*s < 10^21 := by convert htop using 1
        have k3 : 12678075*29931825*9053009097199 ≤ 12678075*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 67 ≤ 67^e1 := Nat.le_self_pow (by omega) 67
        have h2_ : 71 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 73 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 79 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 149210 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 149212 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 67 ≤ 9 * 5^e5 * 841 * 67^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 67 * 71 ≤ 9 * 5^e5 * 841 * 67^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 67 * 71 * 73 ≤ 9 * 5^e5 * 841 * 67^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 67 * 71 * 73 * 79 ≤ 9 * 5^e5 * 841 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 67 * 71 * 73 * 79 * 149210 ≤ 9 * 5^e5 * 841 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 67 * 71 * 73 * 79 * 149210 * 149212 ≤
            9 * 5^e5 * 841 * 67^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_67_ok t36_67_ok top hw hdef
  · have hp2g : 73 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 79 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 83 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 89 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=71) (pMin:=73) (K:=75) (L:=37) (S:=11837961) (W:=157838)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM73
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_71 ct_71 (by rw [sg_71]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 33304425 ≤ M := hM
        have k1 : 11837961*33304425 ≤ 11837961*M := Nat.mul_le_mul_left _ hM'
        have k2 : 10655580656145 ≤ s := by norm_num at k1 hc; omega
        have htop' : 13434975*M*s < 10^21 := by convert htop using 1
        have k3 : 13434975*33304425*10655580656145 ≤ 13434975*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 71 ≤ 71^e1 := Nat.le_self_pow (by omega) 71
        have h2_ : 73 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 79 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 83 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 157839 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 157841 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 71 ≤ 9 * 5^e5 * 841 * 71^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 71 * 73 ≤ 9 * 5^e5 * 841 * 71^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 71 * 73 * 79 ≤ 9 * 5^e5 * 841 * 71^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 71 * 73 * 79 * 83 ≤ 9 * 5^e5 * 841 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 71 * 73 * 79 * 83 * 157839 ≤ 9 * 5^e5 * 841 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 71 * 73 * 79 * 83 * 157839 * 157841 ≤
            9 * 5^e5 * 841 * 71^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_71_ok t36_71_ok top hw hdef
  · have hp2g : 79 ≤ p2 := by by_contra h; push Not at h; interval_cases p2 <;> first | exact absurd P2 (by decide) | omega
    have hp3g : 83 ≤ p3' := by by_contra h; push Not at h; interval_cases p3' <;> first | exact absurd P3 (by decide) | omega
    have hp4g : 89 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> first | exact absurd P4 (by decide) | omega
    have hp5g : 97 ≤ p5' := by by_contra h; push Not at h; interval_cases p5' <;> first | exact absurd P5 (by decide) | omega
    rw [en] at top hw hdef
    exact box_29_direct (p1:=73) (pMin:=79) (K:=75) (L:=37) (S:=12161537) (W:=162152)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl (by norm_num) (by norm_num) cop_PRM79
      P2 P3 P4 P5 Sp oP2 oP3 oP4 oP5 oS hp2g hp3_lo hp4_lo hp5_lo hs_lo he5 he1 he2 he3' he4 he5' hhs
      ch_73 ct_73 (by rw [sg_73]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun M hM htop => by
        by_contra hc; push Not at hc
        have hM' : 45144945 ≤ M := hM
        have k1 : 12161537*45144945 ≤ 12161537*M := Nat.mul_le_mul_left _ hM'
        have k2 : 14838700512984 ≤ s := by norm_num at k1 hc; omega
        have htop' : 13813425*M*s < 10^21 := by convert htop using 1
        have k3 : 13813425*45144945*14838700512984 ≤ 13813425*M*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM') k2
        exact absurd (lt_of_le_of_lt k3 htop') (by norm_num))
      (fun htop => by
        by_contra hrgt; push Not at hrgt
        have h1_ : 73 ≤ 73^e1 := Nat.le_self_pow (by omega) 73
        have h2_ : 79 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
        have h3_ : 83 ≤ p3'^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3')
        have h4_ : 89 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
        have h5_ : 162153 ≤ p5'^e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5')
        have h6_ : 162155 ≤ s^hs_exp := le_trans (by omega) (Nat.le_self_pow (by omega) s)
        have h5e : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) he5
        have h0_ : 9 * 25 * 841 ≤ 9 * 5^e5 * 841 :=
          Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 h5e)
        have hL1 : 9 * 25 * 841 * 73 ≤ 9 * 5^e5 * 841 * 73^e1 := Nat.mul_le_mul h0_ h1_
        have hL2 : 9 * 25 * 841 * 73 * 79 ≤ 9 * 5^e5 * 841 * 73^e1 * p2^e2 := Nat.mul_le_mul hL1 h2_
        have hL3 : 9 * 25 * 841 * 73 * 79 * 83 ≤ 9 * 5^e5 * 841 * 73^e1 * p2^e2 * p3'^e3' := Nat.mul_le_mul hL2 h3_
        have hL4 : 9 * 25 * 841 * 73 * 79 * 83 * 89 ≤ 9 * 5^e5 * 841 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 := Nat.mul_le_mul hL3 h4_
        have hL5 : 9 * 25 * 841 * 73 * 79 * 83 * 89 * 162153 ≤ 9 * 5^e5 * 841 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' := Nat.mul_le_mul hL4 h5_
        have prod_le : 9 * 25 * 841 * 73 * 79 * 83 * 89 * 162153 * 162155 ≤
            9 * 5^e5 * 841 * 73^e1 * p2^e2 * p3'^e3' * p4^e4 * p5'^e5' * s^hs_exp := Nat.mul_le_mul hL5 h6_
        omega)
      t1_73_ok t36_73_ok top hw hdef
