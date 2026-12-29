import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTop/srch/excl framework for depth-17 Erdos470 leaf H2.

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

private lemma concludeTop {B K L S M W s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 53 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 54*L ≤ 52*S)
    (big : (s+2)*L ≤ S*M)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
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
        have m_le : B*M + 54*L ≤ 52*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (54*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 54*L)*M = B*M + 54*L*M := by ring
          have : 52*S*M = 52*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 53*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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


private def start : Finset ℕ := {29,27,23,21,9,7,3,1}
private lemma initial : band start 19 := by
  intro i lo hi
  change i+19 ≤ 120 at hi
  have u : i ≤ 101 := by omega
  interval_cases i
  · exact ⟨{3,7,9},by decide,by decide⟩
  · exact ⟨{1,3,7,9},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{1,21},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{1,3,23},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,7,21},by decide,by decide⟩
  · exact ⟨{1,3,7,21},by decide,by decide⟩
  · exact ⟨{3,9,21},by decide,by decide⟩
  · exact ⟨{1,3,9,21},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{1,7,9,21},by decide,by decide⟩
  · exact ⟨{7,9,23},by decide,by decide⟩
  · exact ⟨{3,7,9,21},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21},by decide,by decide⟩
  · exact ⟨{3,7,9,23},by decide,by decide⟩
  · exact ⟨{1,3,7,9,23},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{1,21,23},by decide,by decide⟩
  · exact ⟨{3,7,9,27},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{1,3,21,23},by decide,by decide⟩
  · exact ⟨{1,21,27},by decide,by decide⟩
  · exact ⟨{23,27},by decide,by decide⟩
  · exact ⟨{7,21,23},by decide,by decide⟩
  · exact ⟨{1,7,21,23},by decide,by decide⟩
  · exact ⟨{9,21,23},by decide,by decide⟩
  · exact ⟨{3,7,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,21,23},by decide,by decide⟩
  · exact ⟨{3,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,9,21,23},by decide,by decide⟩
  · exact ⟨{3,7,21,27},by decide,by decide⟩
  · exact ⟨{1,3,7,21,27},by decide,by decide⟩
  · exact ⟨{7,9,21,23},by decide,by decide⟩
  · exact ⟨{1,7,9,21,23},by decide,by decide⟩
  · exact ⟨{3,9,23,27},by decide,by decide⟩
  · exact ⟨{3,7,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21,23},by decide,by decide⟩
  · exact ⟨{1,7,9,21,27},by decide,by decide⟩
  · exact ⟨{7,9,23,27},by decide,by decide⟩
  · exact ⟨{3,7,9,21,27},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21,27},by decide,by decide⟩
  · exact ⟨{3,7,9,23,27},by decide,by decide⟩
  · exact ⟨{1,3,7,9,23,27},by decide,by decide⟩
  · exact ⟨{21,23,27},by decide,by decide⟩
  · exact ⟨{1,21,23,27},by decide,by decide⟩
  · exact ⟨{21,23,29},by decide,by decide⟩
  · exact ⟨{3,21,23,27},by decide,by decide⟩
  · exact ⟨{1,3,21,23,27},by decide,by decide⟩
  · exact ⟨{3,21,23,29},by decide,by decide⟩
  · exact ⟨{1,3,21,23,29},by decide,by decide⟩
  · exact ⟨{7,21,23,27},by decide,by decide⟩
  · exact ⟨{1,7,21,23,27},by decide,by decide⟩
  · exact ⟨{9,21,23,27},by decide,by decide⟩
  · exact ⟨{3,7,21,23,27},by decide,by decide⟩
  · exact ⟨{1,3,7,21,23,27},by decide,by decide⟩
  · exact ⟨{3,9,21,23,27},by decide,by decide⟩
  · exact ⟨{1,3,9,21,23,27},by decide,by decide⟩
  · exact ⟨{3,9,21,23,29},by decide,by decide⟩
  · exact ⟨{1,3,9,21,23,29},by decide,by decide⟩
  · exact ⟨{7,9,21,23,27},by decide,by decide⟩
  · exact ⟨{1,7,9,21,23,27},by decide,by decide⟩
  · exact ⟨{7,9,21,23,29},by decide,by decide⟩
  · exact ⟨{3,7,9,21,23,27},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21,23,27},by decide,by decide⟩
  · exact ⟨{3,7,9,21,23,29},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21,23,29},by decide,by decide⟩
  · exact ⟨{1,7,9,21,27,29},by decide,by decide⟩
  · exact ⟨{7,9,23,27,29},by decide,by decide⟩
  · exact ⟨{3,7,9,21,27,29},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21,27,29},by decide,by decide⟩
  · exact ⟨{3,7,9,23,27,29},by decide,by decide⟩
  · exact ⟨{1,3,7,9,23,27,29},by decide,by decide⟩
  · exact ⟨{21,23,27,29},by decide,by decide⟩
  · exact ⟨{1,21,23,27,29},by decide,by decide⟩

private lemma small_hits (E : ℕ) (h0 : 0 < E) (h1 : E < 19)
    (hE : ¬ (E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 14 ∨ E = 15 ∨ E = 18)) : hits start E := by
  interval_cases E
  · exact ⟨{1},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exfalso; exact hE (by simp)
  · exact ⟨{7},by decide,by decide⟩
  · exact ⟨{1,7},by decide,by decide⟩
  · exact ⟨{9},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{1,3,7},by decide,by decide⟩
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exfalso; exact hE (by simp)
  · exact ⟨{7,9},by decide,by decide⟩
  · exact ⟨{1,7,9},by decide,by decide⟩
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


/-! ## congruence filter: for E ∈ {2, 6, 14, 18}, 27, 23, 29 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 27 != 0 && x % 23 != 0 && x % 29 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 18009 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  have hd : x ∣ 2 * (18009 * k) + E := ⟨sR, eq.symm⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hx
    have h27 : (2 * (18009 * k) + E) % 27 = 0 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hx).trans hd)
    rcases hE with rfl | rfl | rfl | rfl <;> omega
  · intro hx
    have h23 : (2 * (18009 * k) + E) % 23 = 0 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hx).trans hd)
    rcases hE with rfl | rfl | rfl | rfl <;> omega
  · intro hx
    have h29 : (2 * (18009 * k) + E) % 29 = 0 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hx).trans hd)
    rcases hE with rfl | rfl | rfl | rfl <;> omega

/-! ## primes ≥ 37 are coprime to the product of the odd primes 5..31 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 37 ≤ p) :
    Nat.gcd p 33426748355 = 1 := by
  have e : PL.prod = 33426748355 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 37 := by decide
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


/-! ## prime loop over one residue class mod 6 -/

private def pL (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 33426748355 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 37 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 33426748355 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 37 ≤ y → Cover Bd c sc j k cap y := by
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
          exact eLoop_sound (k := fun c' sc' => !okm sc' || k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold Concl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leaf (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 6 && chkE Bd c sc p0 14 && chkE Bd c sc p0 18)

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 4000 (st 1 p0 c sc) && pL Bd c sc j g Bd 4000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leaf Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 37 ≤ p0 → 0 < c → 18009 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18) : Good Bd E 0 (leaf Bd) := by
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
  simp only [leaf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | ⟨⟨⟨h2, h6⟩, h14⟩, h18⟩
  · omega
  · rcases hE with rfl | rfl | rfl | rfl
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h6
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h14
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h18

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · simp only [Rest] at hR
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
    have st1 : 37 ≤ st 1 p0 c sc := by unfold st; have := le_max_left p0 (sc/(2*c-sc)+1); omega
    have st5 : 37 ≤ st 5 p0 c sc := by unfold st; have := le_max_left p0 (sc/(2*c-sc)+1); omega
    have conc : Concl Bd c sc j g p := by
      rcases p6 with h | h
      · exact pL_sound 4000 _ h1 st1 p (by unfold st; omega) pBd (by unfold st; omega)
      · exact pL_sound 4000 _ h5 st5 p (by unfold st; omega) pBd (by unfold st; omega)
    have ab : 2*(c*(p^e*R')) < sig (c*(p^e*R')) := by
      have : 0 < E := by rcases hE with h|h|h|h <;> omega
      omega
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
      have copR' : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
        ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
      have cop2 : Nat.Coprime (c*p^(1+i)) R' :=
        Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
      have hN : c*(p^(1+i)*R') = c*p^(1+i)*R' := by ring
      rw [hN] at top eqn defi
      have hok : okm (sig (c*p^(1+i))) = true := by
        apply okm_true (N := c*p^(1+i)*R') (sR := sig R')
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _ hE
        rw [← sig_mul cop2]; exact eqn
      rw [hok] at hl
      simp only [Bool.not_true, Bool.false_or] at hl
      exact hg (c*p^(1+i)) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
        (dvd_mul_of_dvd_left dc _) cop2 hR' top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)


/-! ## Main proof for B = 3^8 * 7 * 23 * 29 = 30633309 + 5 free primes ≥ 37 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig3_8 : sig (3^8) = 9841 := by
  rw [sig_pow_geo (by norm_num : Nat.Prime 3)]
  decide

private def chainB : List ℕ := [1,3,7,9,21,23,27,29,63,69,81,87,161,189,203,207,243,261,483,567,609,621,667,729,783,1449,1701,1827,1863,2001,2187,2349,4347,4669,5103,5481,5589,6003,6561,7047,13041,14007,15309,16443,16767,18009,21141,39123,42021,45927,49329,50301,54027,63423,117369,126063,147987,150903,162081,190269,352107,378189,443961,486243,1056321,1134567,1331883,1458729,3403701,4376187,10211103]

private lemma certB : testChain 30633309 29 19 26050851 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 30633309 = 56684160 := by
  rw [show (30633309 : ℕ) = 3^8*7*23*29 by norm_num]
  rw [sig_mul (by norm_num : Nat.Coprime (3^8*7*23) 29)]
  rw [sig_mul (by norm_num : Nat.Coprime (3^8*7) 23)]
  rw [sig_mul (by norm_num : Nat.Coprime (3^8) 7)]
  rw [sig3_8, sig_prime (by norm_num : Nat.Prime 7),
    sig_prime (by norm_num : Nat.Prime 23), sig_prime (by norm_num : Nat.Prime 29)]

private def tupc : Bool :=
  eLoop (10^21) (3^8*23*29*37^5) 7 (3^8) 9841 (fun F1 S1 =>
    eLoop (10^21) (F1*29*37^5) 23 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*37^5) 29 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 37) 40 (29^1) (geo 29 1))
      40 (23^1) (geo 23 1))
    40 (7^1) (geo 7 1)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

/-- Odd E ∈ {5, 15} forces sig n to be odd, hence every prime exponent is ≥ 2, exceeding 10^21. -/
private lemma odd_E_impossible {a b c d e f g h p q t r s E : ℕ}
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (top : 3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h < 10^21)
    (eqn : sig (3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h)
      = 2*(3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h) + E)
    (hEodd : Odd E) : False := by
  have sig_odd : Odd (sig (3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h)) := by
    rw [eqn]; rcases hEodd with ⟨k, rfl⟩
    exact ⟨3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h + k, by ring⟩
  have p_odd : ∀ {x : ℕ}, x.Prime → 3 ≤ x → Odd x := fun hx h3 =>
    hx.odd_of_ne_two (by omega)
  have hcp_lt : ∀ {x y : ℕ}, x.Prime → y.Prime → x < y → Nat.Coprime x y :=
    fun hx hy hlt => cop_small hy hx.pos hlt
  have c7 : Nat.Coprime (3^8) (7^a) := Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by norm_num))
  have c23 : Nat.Coprime (3^8*7^a) (23^b) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) (Nat.Coprime.pow_left _ (by norm_num)))
  have c29 : Nat.Coprime (3^8*7^a*23^b) (29^c) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
  have cp : ∀ {x : ℕ}, x.Prime → 37 ≤ x → Nat.Coprime (3^8*7^a*23^b*29^c) x := fun hx h37 =>
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (hcp_lt (by norm_num) hx (by omega)))
      (Nat.Coprime.pow_left _ (hcp_lt (by norm_num) hx (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt (by norm_num) hx (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt (by norm_num) hx (by omega)))
  have c_p : Nat.Coprime (3^8*7^a*23^b*29^c) (p^d) := Nat.Coprime.pow_right _ (cp P hp)
  have c_q : Nat.Coprime (3^8*7^a*23^b*29^c*p^d) (q^e) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (cp Q (by omega)) (Nat.Coprime.pow_left _ (hcp_lt P Q (by omega))))
  have c_t : Nat.Coprime (3^8*7^a*23^b*29^c*p^d*q^e) (t^f) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp T (by omega)) (Nat.Coprime.pow_left _ (hcp_lt P T (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt Q T (by omega))))
  have c_r : Nat.Coprime (3^8*7^a*23^b*29^c*p^d*q^e*t^f) (r^g) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp Rp (by omega))
      (Nat.Coprime.pow_left _ (hcp_lt P Rp (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt Q Rp (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt T Rp (by omega))))
  have c_s : Nat.Coprime (3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g) (s^h) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cp Sp (by omega))
      (Nat.Coprime.pow_left _ (hcp_lt P Sp (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt Q Sp (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt T Sp (by omega))))
      (Nat.Coprime.pow_left _ (hcp_lt Rp Sp (by omega))))
  rw [sig_mul c_s, sig_mul c_r, sig_mul c_t, sig_mul c_q, sig_mul c_p, sig_mul c29, sig_mul c23, sig_mul c7] at sig_odd
  simp only [Nat.odd_mul] at sig_odd
  have o_a : Odd (sig (7^a)) := sig_odd.1.1.1.1.1.1.1.2
  have o_b : Odd (sig (23^b)) := sig_odd.1.1.1.1.1.1.2
  have o_c : Odd (sig (29^c)) := sig_odd.1.1.1.1.1.2
  have o_d : Odd (sig (p^d)) := sig_odd.1.1.1.1.2
  have o_e : Odd (sig (q^e)) := sig_odd.1.1.1.2
  have o_f : Odd (sig (t^f)) := sig_odd.1.1.2
  have o_g : Odd (sig (r^g)) := sig_odd.1.2
  have o_h : Odd (sig (s^h)) := sig_odd.2
  have even_pow : ∀ {x k : ℕ}, x.Prime → 3 ≤ x → 0 < k → Odd (sig (x^k)) → 2 ≤ k := by
    intro x k hx h3 hk ho
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [pow_one, sig_prime hx] at ho
    rcases p_odd hx h3 with ⟨j, rfl⟩
    rcases ho with ⟨m, hm⟩
    omega
  have a2 : 2 ≤ a := even_pow (by norm_num) (by norm_num) (by omega) o_a
  have b2 : 2 ≤ b := even_pow (by norm_num) (by norm_num) (by omega) o_b
  have c2 : 2 ≤ c := even_pow (by norm_num) (by norm_num) (by omega) o_c
  have d2 : 2 ≤ d := even_pow P (by omega) hd o_d
  have e2 : 2 ≤ e := even_pow Q (by omega) he o_e
  have f2 : 2 ≤ f := even_pow T (by omega) hf o_f
  have g2 : 2 ≤ g := even_pow Rp (by omega) hg o_g
  have h2 : 2 ≤ h := even_pow Sp (by omega) hh o_h
  have k7 : 7^2 ≤ 7^a := Nat.pow_le_pow_right (by norm_num) a2
  have k23 : 23^2 ≤ 23^b := Nat.pow_le_pow_right (by norm_num) b2
  have k29 : 29^2 ≤ 29^c := Nat.pow_le_pow_right (by norm_num) c2
  have kp : 37^2 ≤ p^d := (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right P.pos d2)
  have kq : 39^2 ≤ q^e := (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right Q.pos e2)
  have kt : 41^2 ≤ t^f := (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right T.pos f2)
  have kr : 43^2 ≤ r^g := (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right Rp.pos g2)
  have ks : 45^2 ≤ s^h := (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right Sp.pos h2)
  have hmin : 3^8*7^2*23^2*29^2*37^2*39^2*41^2*43^2*45^2 ≤ 3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h := by
    apply Nat.mul_le_mul _ ks
    apply Nat.mul_le_mul _ kr
    apply Nat.mul_le_mul _ kt
    apply Nat.mul_le_mul _ kq
    apply Nat.mul_le_mul _ kp
    apply Nat.mul_le_mul _ k29
    apply Nat.mul_le_mul _ k23
    exact Nat.mul_le_mul_left (3^8) k7
  have hbig : 10^21 ≤ 3^8*7^2*23^2*29^2*37^2*39^2*41^2*43^2*45^2 := by norm_num
  omega

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18)
    (hR : Rest 4 37 R)
    (top : 3^8*7^(1+x)*23^(1+y)*29^(1+z) * R < 10^21)
    (eqn : sig (3^8*7^(1+x)*23^(1+y)*29^(1+z) * R)
      = 2*(3^8*7^(1+x)*23^(1+y)*29^(1+z) * R) + E)
    (defi : ∀ d ∈ (3^8*7^(1+x)*23^(1+y)*29^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 37 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 37 R hR q hq hlt)
  have c3 : Nat.Coprime (3^8) R := Nat.Coprime.pow_left 8 (cpR 3 (by norm_num) (by norm_num))
  have c7 : Nat.Coprime (3^8) (7^(1+x)) := Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by norm_num))
  have c23 : Nat.Coprime (3^8*7^(1+x)) (23^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) (Nat.Coprime.pow_left _ (by norm_num)))
  have c29 : Nat.Coprime (3^8*7^(1+x)*23^(1+y)) (29^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (3^8*7^(1+x)*23^(1+y)*29^(1+z))
      = 9841*geo 7 (1+x)*geo 23 (1+y)*geo 29 (1+z) := by
    rw [sig_mul c29, sig_mul c23, sig_mul c7, sig3_8, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (3^8*7^(1+x)*23^(1+y)*29^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c3
      (Nat.Coprime.pow_left _ (cpR 7 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 23 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 29 (by norm_num) (by norm_num)))
  have Rge : 37^(4+1) ≤ R := rest_ge 4 37 R hR
  have p23 : 23 ≤ 23^(1+y) := Nat.le_self_pow (by omega) 23
  have p29 : 29 ≤ 29^(1+z) := Nat.le_self_pow (by omega) 29
  have bx : 3^8*23*29*37^5*7^(1+x) < 10^21 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3^8*7^(1+x)) p23) p29) Rge
    calc 3^8*23*29*37^5*7^(1+x) = 3^8*7^(1+x)*23*29*37^(4+1) := by ring
      _ ≤ 3^8*7^(1+x)*23^(1+y)*29^(1+z)*R := this
      _ < 10^21 := top
  have by_ : 3^8*7^(1+x)*29*37^5*23^(1+y) < 10^21 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (3^8*7^(1+x)*23^(1+y)) p29) Rge
    calc 3^8*7^(1+x)*29*37^5*23^(1+y) = 3^8*7^(1+x)*23^(1+y)*29*37^(4+1) := by ring
      _ ≤ 3^8*7^(1+x)*23^(1+y)*29^(1+z)*R := this
      _ < 10^21 := top
  have bz : 3^8*7^(1+x)*23^(1+y)*37^5*29^(1+z) < 10^21 := by
    have := Nat.mul_le_mul_left (3^8*7^(1+x)*23^(1+y)*29^(1+z)) Rge
    calc 3^8*7^(1+x)*23^(1+y)*37^5*29^(1+z) = 3^8*7^(1+x)*23^(1+y)*29^(1+z)*37^(4+1) := by ring
      _ ≤ 3^8*7^(1+x)*23^(1+y)*29^(1+z)*R := this
      _ < 10^21 := top
  have dK : 18009 ∣ 3^8*7^(1+x)*23^(1+y)*29^(1+z) := by
    rw [show (18009:ℕ) = 27*23*29 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by norm_num : (27:ℕ) ∣ 3^8) _)
      (dvd_pow_self 23 (by omega))) (dvd_pow_self 29 (by omega))
  have t0 := tupc_ok; unfold tupc at t0
  have t3 := eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 (eLoop_sound (by norm_num) 40 1 t0 x bx) y by_) z bz
  have hok : okm (9841*geo 7 (1+x)*geo 23 (1+y)*geo 29 (1+z)) = true := by
    apply okm_true (N := 3^8*7^(1+x)*23^(1+y)*29^(1+z)*R) (sR := sig R) (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3; simp only [Bool.not_true, Bool.false_or] at t3; rw [← hsig] at t3
  exact srch_good hE 4 _ 37 R t3 (by norm_num) (by positivity) dK cop hR top eqn defi

private lemma boxH2 (a b c d e f g h p q t r s : ℕ)
    (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Rp : r.Prime) (Sp : s.Prime)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hr : t+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (top : 3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h < 10^21)
    (hw : (3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h).Weird)
    (defi : ∀ x ∈ (3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h).properDivisors, x.Deficient) :
    False := by
  have hodd_p : Odd p := P.odd_of_ne_two (by omega)
  have hodd_q : Odd q := Q.odd_of_ne_two (by omega)
  have hodd_t : Odd t := T.odd_of_ne_two (by omega)
  have hodd_r : Odd r := Rp.odd_of_ne_two (by omega)
  have hodd_s : Odd s := Sp.odd_of_ne_two (by omega)
  -- sharp lower bounds on q, t, r, s from being distinct primes ≥ 37
  have hq41 : 41 ≤ q := by
    by_contra hlt
    have : q = 39 := by rcases hodd_q with ⟨k, rfl⟩; omega
    subst this; exact (by norm_num : ¬ Nat.Prime 39) Q
  have ht43 : 43 ≤ t := by omega
  have hr47 : 47 ≤ r := by
    by_contra hlt
    have : r = 45 := by rcases hodd_r with ⟨k, rfl⟩; omega
    subst this; exact (by norm_num : ¬ Nat.Prime 45) Rp
  have hs53 : 53 ≤ s := by
    by_contra hlt
    have : s = 49 ∨ s = 51 := by rcases hodd_s with ⟨k, rfl⟩; omega
    rcases this with rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 49) Sp
    · exact (by norm_num : ¬ Nat.Prime 51) Sp
  -- upper bound r ≤ 25000 from r < s and top
  have r_le : r ≤ 25000 := by
    by_contra hbig
    push Not at hbig
    have kp : 37 ≤ p^d := hp.trans (Nat.le_self_pow (by omega) p)
    have kq : 41 ≤ q^e := hq41.trans (Nat.le_self_pow (by omega) q)
    have kt : 43 ≤ t^f := ht43.trans (Nat.le_self_pow (by omega) t)
    have kr : 25000+1 ≤ r^g := (by omega : 25000+1 ≤ r).trans (Nat.le_self_pow (by omega) r)
    have ks : 25000+1 ≤ s^h := (by omega : 25000+1 ≤ s).trans (Nat.le_self_pow (by omega) s)
    have k7 : 7 ≤ 7^a := Nat.le_self_pow (by omega) 7
    have k23 : 23 ≤ 23^b := Nat.le_self_pow (by omega) 23
    have k29 : 29 ≤ 29^c := Nat.le_self_pow (by omega) 29
    have h1 : 3^8*7*23*29*37*41*43*(25000+1)*(25000+1) ≤ 3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h := by
      apply Nat.mul_le_mul _ ks
      apply Nat.mul_le_mul _ kr
      apply Nat.mul_le_mul _ kt
      apply Nat.mul_le_mul _ kq
      apply Nat.mul_le_mul _ kp
      apply Nat.mul_le_mul _ k29
      apply Nat.mul_le_mul _ k23
      exact Nat.mul_le_mul_left (3^8) k7
    have h2 : 10^21 ≤ 3^8*7*23*29*37*41*43*(25000+1)*(25000+1) := by norm_num
    omega
  set M := 7^(a-1)*23^(b-1)*29^(c-1)*p^d*q^e*t^f*r^g with hM
  have eqN : 3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h = 30633309 * M * s^h := by
    obtain ⟨x, rfl⟩ : ∃ x, a = 1 + x := ⟨a-1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = 1 + y := ⟨b-1, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, c = 1 + z := ⟨c-1, by omega⟩
    simp only [hM, Nat.add_sub_cancel_left]
    rw [show (7:ℕ)^(1+x) = 7*7^x by rw [pow_add, pow_one]]
    rw [show (23:ℕ)^(1+y) = 23*23^y by rw [pow_add, pow_one]]
    rw [show (29:ℕ)^(1+z) = 29*29^z by rw [pow_add, pow_one]]
    ring
  have cop : Nat.Coprime (30633309 * M) s := by
    have hcp : ∀ {u : ℕ}, u.Prime → u < s → Nat.Coprime u s :=
      fun hu hlt => cop_small Sp hu.pos hlt
    apply Nat.Coprime.mul_left
    · change Nat.Coprime (3^8*7*23*29) s
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left _ (hcp (by norm_num) (by omega)))
        (hcp (by norm_num) (by omega))) (hcp (by norm_num) (by omega))) (hcp (by norm_num) (by omega))
    · simp only [hM]
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
          (Nat.Coprime.pow_left _ (hcp (by norm_num) (by omega)))
          (Nat.Coprime.pow_left _ (hcp (by norm_num) (by omega))))
          (Nat.Coprime.pow_left _ (hcp (by norm_num) (by omega))))
          (Nat.Coprime.pow_left _ (hcp P (by omega))))
          (Nat.Coprime.pow_left _ (hcp Q (by omega))))
          (Nat.Coprime.pow_left _ (hcp T (by omega))))
          (Nat.Coprime.pow_left _ (hcp Rp (by omega)))
  have mx : bounded 25000 M := by
    simp only [hM]
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact bound_pwr (by norm_num) (by norm_num) _
    · exact bound_pwr (by norm_num) (by norm_num) _
    · exact bound_pwr (by norm_num) (by norm_num) _
    · exact bound_pwr P (by omega) _
    · exact bound_pwr Q (by omega) _
    · exact bound_pwr T (by omega) _
    · exact bound_pwr Rp r_le _
  have oddm : Odd (30633309 * M) := by
    apply Odd.mul
    · decide
    · simp only [hM]
      refine Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · exact Odd.pow (by decide)
      · exact Odd.pow (by decide)
      · exact Odd.pow (by decide)
      · exact Odd.pow hodd_p
      · exact Odd.pow hodd_q
      · exact Odd.pow hodd_t
      · exact Odd.pow hodd_r
  have big : (s+2)*19 ≤ 26050851*M := by
    have Mge : 37*41*43*47 ≤ M := by
      simp only [hM]
      have h1 : 1 ≤ 7^(a-1)*23^(b-1)*29^(c-1) :=
        Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
      have kp : 37 ≤ p^d := hp.trans (Nat.le_self_pow (by omega) p)
      have kq : 41 ≤ q^e := hq41.trans (Nat.le_self_pow (by omega) q)
      have kt : 43 ≤ t^f := ht43.trans (Nat.le_self_pow (by omega) t)
      have kr : 47 ≤ r^g := hr47.trans (Nat.le_self_pow (by omega) r)
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul kp kq) kt) kr
      have h3 := Nat.mul_le_mul h1 h2
      simpa only [one_mul, mul_assoc] using h3
    have hs1 : s ≤ s^h := Nat.le_self_pow (by omega) s
    have : 30633309*M*s < 10^21 := by
      have := Nat.mul_le_mul_left (30633309*M) hs1
      omega
    have hSM : 37*41*43*47 ≤ M := Mge
    have hB : 30633309*37*41*43*47*s < 10^21 := by
      have := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 30633309 Mge)
      calc 30633309*37*41*43*47*s = 30633309*(37*41*43*47)*s := by ring
        _ ≤ 30633309*M*s := this
        _ < 10^21 := ‹30633309*M*s < 10^21›
    nlinarith
  have small : ∀ E : ℕ, 0 < E → E < 19 → 2*(30633309*M*s^h)+E = sig (30633309*M*s^h) → hits start E := by
    intro E h0 h1 heq
    by_contra hnh
    have hE : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 14 ∨ E = 15 ∨ E = 18 := by
      by_contra hne; exact hnh (small_hits E h0 h1 hne)
    have eqn : sig (3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h)
        = 2*(3^8*7^a*23^b*29^c*p^d*q^e*t^f*r^g*s^h) + E := by
      rw [eqN]; exact heq.symm
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, rfl⟩ : ∃ x, a = 1 + x := ⟨a-1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = 1 + y := ⟨b-1, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, c = 1 + z := ⟨c-1, by omega⟩
      have hR : Rest 4 37 (p^d*q^e*t^f*r^g*s^h) := by
        rw [show p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) by ring]
        exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp hs hh))))
      have heqa : 3^8*7^(1+x)*23^(1+y)*29^(1+z)*(p^d*q^e*t^f*r^g*s^h)
          = 3^8*7^(1+x)*23^(1+y)*29^(1+z)*p^d*q^e*t^f*r^g*s^h := by ring
      exact excl (Or.inl rfl) hR (by rw [heqa]; exact top) (by rw [heqa]; exact eqn)
        (fun x hx => deficient_sig (defi x (by rw [← heqa]; exact hx)))
    · exact odd_E_impossible P Q T Rp Sp hp hq ht hr hs ha hb hc hd he hf hg hh top eqn (by decide)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 1 + x := ⟨a-1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = 1 + y := ⟨b-1, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, c = 1 + z := ⟨c-1, by omega⟩
      have hR : Rest 4 37 (p^d*q^e*t^f*r^g*s^h) := by
        rw [show p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) by ring]
        exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp hs hh))))
      have heqa : 3^8*7^(1+x)*23^(1+y)*29^(1+z)*(p^d*q^e*t^f*r^g*s^h)
          = 3^8*7^(1+x)*23^(1+y)*29^(1+z)*p^d*q^e*t^f*r^g*s^h := by ring
      exact excl (Or.inr (Or.inl rfl)) hR (by rw [heqa]; exact top) (by rw [heqa]; exact eqn)
        (fun x hx => deficient_sig (defi x (by rw [← heqa]; exact hx)))
    · obtain ⟨x, rfl⟩ : ∃ x, a = 1 + x := ⟨a-1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = 1 + y := ⟨b-1, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, c = 1 + z := ⟨c-1, by omega⟩
      have hR : Rest 4 37 (p^d*q^e*t^f*r^g*s^h) := by
        rw [show p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) by ring]
        exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp hs hh))))
      have heqa : 3^8*7^(1+x)*23^(1+y)*29^(1+z)*(p^d*q^e*t^f*r^g*s^h)
          = 3^8*7^(1+x)*23^(1+y)*29^(1+z)*p^d*q^e*t^f*r^g*s^h := by ring
      exact excl (Or.inr (Or.inr (Or.inl rfl))) hR (by rw [heqa]; exact top) (by rw [heqa]; exact eqn)
        (fun x hx => deficient_sig (defi x (by rw [← heqa]; exact hx)))
    · exact odd_E_impossible P Q T Rp Sp hp hq ht hr hs ha hb hc hd he hf hg hh top eqn (by decide)
    · obtain ⟨x, rfl⟩ : ∃ x, a = 1 + x := ⟨a-1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = 1 + y := ⟨b-1, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, c = 1 + z := ⟨c-1, by omega⟩
      have hR : Rest 4 37 (p^d*q^e*t^f*r^g*s^h) := by
        rw [show p^d*q^e*t^f*r^g*s^h = p^d*(q^e*(t^f*(r^g*s^h))) by ring]
        exact rest_succ P hp hd (rest_succ Q hq he (rest_succ T ht hf (rest_succ Rp hr hg (rest_zero Sp hs hh))))
      have heqa : 3^8*7^(1+x)*23^(1+y)*29^(1+z)*(p^d*q^e*t^f*r^g*s^h)
          = 3^8*7^(1+x)*23^(1+y)*29^(1+z)*p^d*q^e*t^f*r^g*s^h := by ring
      exact excl (Or.inr (Or.inr (Or.inr rfl))) hR (by rw [heqa]; exact top) (by rw [heqa]; exact eqn)
        (fun x hx => deficient_sig (defi x (by rw [← heqa]; exact hx)))
  exact concludeTop (B := 30633309) (K := 29) (L := 19) (S := 26050851) (M := M) (W := 25000) (s := s) (h := h)
    Sp cop hh hs53 mx (by positivity) oddm (by norm_num) (by norm_num)
    (by rw [sigB]) (by norm_num) (by norm_num) big
    chainB certB start (by decide) initial (by decide) small
    (eqN ▸ hw) (eqN ▸ defi)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n top hw defi
  obtain ⟨⟨p1, e1⟩, xs1, h1, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨p2, e2⟩, xs2, h2, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨p3, e3⟩, xs3, h3, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain ⟨⟨p4, e4⟩, xs4, h4, hxs4, rfl⟩ := List.forall₂_cons_left_iff.mp hxs3
  obtain rfl := List.forall₂_nil_left_iff.mp hxs4
  rcases h1 with ⟨_, rfl, he1, hex1⟩
  have h_e1 : e1 = 8 := (hex1 rfl).symm
  subst h_e1
  rcases h2 with ⟨_, rfl, he2, _⟩
  rcases h3 with ⟨_, rfl, he3, _⟩
  rcases h4 with ⟨_, rfl, he4, _⟩
  rcases ys with _ | ⟨⟨p, d⟩, _ | ⟨⟨q, e⟩, _ | ⟨⟨t, f⟩, _ | ⟨⟨r, g⟩, _ | ⟨⟨s, h⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hp0, _, P, hpodd, hd, hq0, _, Q, _, he, ht0, _, T, _, hf, hr0, _, Rp, _, hg, hs0, _, Sp, _, hh, _⟩ := hys
  have hp37 : 37 ≤ p := by
    by_contra hlt
    have : p = 33 ∨ p = 35 := by rcases hpodd with ⟨k, rfl⟩; omega
    rcases this with rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 33) P
    · exact (by norm_num : ¬ Nat.Prime 35) P
  dsimp only [n] at top hw defi
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at top hw defi
  exact boxH2 e2 e3 e4 d e f g h p q t r s P Q T Rp Sp hp37 hq0 ht0 hr0 hs0 he2 he3 he4 hd he hf hg hh top hw defi
