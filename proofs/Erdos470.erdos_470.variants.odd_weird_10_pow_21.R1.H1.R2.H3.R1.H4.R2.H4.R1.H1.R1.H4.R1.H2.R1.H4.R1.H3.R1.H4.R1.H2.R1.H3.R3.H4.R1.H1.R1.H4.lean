import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H4_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen framework for 3^4 * 5^e * 23^c * p3^d (depth-15 R3.H4.R1.H1.R1.H4).
-- Both branches (p3=61, next=85 and p3=47, next=103) close directly via a single concludeTopGen call each,
-- with E in {7,11,22} ruled out by parity and 11 | sig(3^4), and E=2 ruled out by mod 3 + AM-GM abundance of m.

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

private lemma mem_pd {x n : ℕ} (hd : x ∣ n) (hlt : x < n) : x ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, hlt⟩

private lemma concludeTopGen' {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 55 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 56*L ≤ 54*S)
    (big : (s+2)*L ≤ S*M)
    (getFull : ∀ z : Finset ℕ, K+2*L ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) →
      sig (B*M) < 2*(B*M) → hits b E)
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
  have dm_def : sig (B*M) < 2*(B*M) := by
    have := defi (B*M) (mem_pd ⟨s^h, by rw [hn]⟩ mn)
    unfold Nat.Deficient at this
    have := sig_eq (B*M)
    omega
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
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm dm_def
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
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
        have m_le : B*M + 56*L ≤ 54*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (56*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 56*L)*M = B*M + 56*L*M := by ring
          have : 54*S*M = 54*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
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

private def start0 : Finset ℕ := {81,75,45,27,25,23,15,9,5,3,1}
private lemma init0 : band start0 23 := by
  intro i lo hi
  change i+23 ≤ 309 at hi
  have u : i ≤ 286 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{5,9,23},by decide,by decide⟩
  · exact ⟨{1,5,9,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,15,23},by decide,by decide⟩
  · exact ⟨{5,15,23},by decide,by decide⟩
  · exact ⟨{1,5,15,23},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,9,23,25},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25},by decide,by decide⟩
  · exact ⟨{5,9,23,25},by decide,by decide⟩
  · exact ⟨{1,5,9,23,25},by decide,by decide⟩
  · exact ⟨{1,15,23,25},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25},by decide,by decide⟩
  · exact ⟨{5,15,23,25},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25},by decide,by decide⟩
  · exact ⟨{5,15,23,27},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,27},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25},by decide,by decide⟩
  · exact ⟨{5,9,15,23,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,45},by decide,by decide⟩
  · exact ⟨{3,9,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,27},by decide,by decide⟩
  · exact ⟨{5,9,23,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,23,25,27},by decide,by decide⟩
  · exact ⟨{1,15,23,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,27},by decide,by decide⟩
  · exact ⟨{5,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,23,45},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,45},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,15,23,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,45},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,45},by decide,by decide⟩
  · exact ⟨{5,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,45},by decide,by decide⟩
  · exact ⟨{5,15,23,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,27,45},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,23,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,75},by decide,by decide⟩
  · exact ⟨{3,9,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,5,9,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,75},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,75},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,23,27,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,27,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,27,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,45,75},by decide,by decide⟩
  · exact ⟨{3,9,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,27,75},by decide,by decide⟩
  · exact ⟨{5,9,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,5,9,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{5,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{5,9,15,23,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,27,75},by decide,by decide⟩
  · exact ⟨{1,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{5,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{5,15,23,27,45,75},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,27,45,75},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,23,27,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,27,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,45,81},by decide,by decide⟩
  · exact ⟨{3,9,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{5,9,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{5,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{5,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,27,45,75},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,27,45,81},by decide,by decide⟩
  · exact ⟨{5,9,15,23,27,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,27,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,45,75,81},by decide,by decide⟩
  · exact ⟨{3,9,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{5,9,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,5,9,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{5,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{5,9,15,23,45,75,81},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,45,75,81},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,9,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,27,75,81},by decide,by decide⟩
  · exact ⟨{1,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{5,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{5,15,23,27,45,75,81},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23,27,45,75,81},by decide,by decide⟩
  · exact ⟨{3,9,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{5,9,15,23,27,45,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,25,45,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,27,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23,27,45,75,81},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45,75,81},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45,75,81},by decide,by decide⟩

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

/-! ## Helper lemmas for small E elimination -/

private lemma next_prime_ge (a b : ℕ) (h : ∀ x, a ≤ x → x < b → ¬ x.Prime)
    {p : ℕ} (hp : p.Prime) (hpa : a ≤ p) : b ≤ p := by
  by_contra hc
  exact h p hpa (by omega) hp

private lemma cop_pow_ne {p q e1 e2 : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p^e1) (q^e2) :=
  ((Nat.coprime_primes hp hq).mpr hne).pow e1 e2

private lemma dvd_sig_of_odd_exp {q e : ℕ} (hq : q.Prime) (hqodd : Odd q) (he : Odd e) :
    2 ∣ sig (q^e) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hq]
  rcases he with ⟨k, rfl⟩
  have h1 : ∀ i, (q^i) % 2 = 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases hqodd with ⟨m, hm⟩
      omega
  have hsum : (∑ i ∈ Finset.range (2*k+1+1), q^i) % 2 = 0 := by
    have : ∀ m, (∑ i ∈ Finset.range (2*m), q^i) % 2 = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2*(m+1) = 2*m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        have a := h1 (2*m)
        have b := h1 (2*m+1)
        omega
    simpa [show 2*k+1+1 = 2*(k+1) by omega] using this (k+1)
  exact Nat.dvd_of_mod_eq_zero hsum

private lemma sig_pow_mod3_q2 {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 2) :
    ∀ e, sig (q^e) % 3 = if e % 2 = 0 then 1 else 0
  | 0 => by simp [sig]
  | e+1 => by
    rw [sig_pow_succ hq, Nat.add_mod, Nat.mul_mod, sig_pow_mod3_q2 hq hmod e, hmod]
    split_ifs with h1 h2 <;> omega

private lemma sig_pow_mod3_q1 {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) :
    ∀ e, sig (q^e) % 3 = (e + 1) % 3
  | 0 => by simp [sig]
  | e+1 => by
    rw [sig_pow_succ hq, Nat.add_mod, Nat.mul_mod, sig_pow_mod3_q1 hq hmod e, hmod]
    omega

private lemma not_dvd_sig_of_mod3 {q e : ℕ} (hq : q.Prime) (h : ¬ 3 ∣ sig (q^e)) :
    (q % 3 = 2 → e % 2 = 0) ∧ (q % 3 = 1 → e % 3 ≠ 2) := by
  constructor
  · intro hq2
    have := sig_pow_mod3_q2 hq hq2 e
    split_ifs at this with he
    · exact he
    · exfalso; apply h; exact Nat.dvd_of_mod_eq_zero this
  · intro hq1 he2
    have := sig_pow_mod3_q1 hq hq1 e
    apply h; exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma amgm4_nat {a b c d : ℕ} : 256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h4 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) + b - (c + d))]
  have ha : (4 * a * b) * (4 * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
    Nat.mul_le_mul h1 h2
  have hb : 16 * ((4 * a * b) * (4 * c * d)) ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) :=
    Nat.mul_le_mul_left 16 ha
  have hc : 16 * ((a + b) ^ 2 * (c + d) ^ 2) = (4 * (a + b) * (c + d)) ^ 2 := by ring
  have hd : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h4 2
  have he : ((a + b + c + d) ^ 2) ^ 2 = (a + b + c + d) ^ 4 := by ring
  have h0 : 256 * a * b * c * d = 16 * ((4 * a * b) * (4 * c * d)) := by ring
  linarith

private lemma no_def_of_amgm4 {bval sb a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsb : sb < 2 * bval)
    (hprod : (2 * bval - sb) ^ 4 * (a * b * c * d) ≤ 256 * sb ^ 4)
    (hdef : sb * ((a + 1) * (b + 1) * (c + 1) * (d + 1)) < 2 * bval * (a * b * c * d)) : False := by
  have hexp : a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) ≤
      (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
    have : (a + 1) * (b + 1) * (c + 1) * (d + 1) =
        a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) +
        (a * b + a * c + a * d + b * c + b * d + c * d + a + b + c + d + 1) := by ring
    omega
  set P := a * b * c * d with hP
  set S := b * c * d + a * c * d + a * b * d + a * b * c with hS
  have hPpos : 0 < P := by positivity
  have hlt1 : sb * (P + S) < 2 * bval * P :=
    lt_of_le_of_lt (Nat.mul_le_mul_left sb hexp) hdef
  have hlt2 : sb * S < (2 * bval - sb) * P := by
    rw [mul_add] at hlt1
    have : (2 * bval - sb) * P + sb * P = 2 * bval * P := by
      rw [← add_mul, Nat.sub_add_cancel hsb.le]
    omega
  have hpow : (sb * S) ^ 4 < ((2 * bval - sb) * P) ^ 4 :=
    Nat.pow_lt_pow_left hlt2 (by decide)
  have hA : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_nat (a := b * c * d) (b := a * c * d) (c := a * b * d) (d := a * b * c)
    have heq : 256 * (b * c * d) * (a * c * d) * (a * b * d) * (a * b * c) = 256 * P ^ 3 := by
      rw [hP]; ring
    rw [← heq]; exact h
  have hB : 256 * sb ^ 4 * P ^ 3 ≤ (sb * S) ^ 4 := by
    calc 256 * sb ^ 4 * P ^ 3 = sb ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ sb ^ 4 * S ^ 4 := Nat.mul_le_mul_left (sb ^ 4) hA
      _ = (sb * S) ^ 4 := by ring
  have hC : ((2 * bval - sb) * P) ^ 4 = ((2 * bval - sb) ^ 4 * P) * P ^ 3 := by ring
  have hD : ((2 * bval - sb) ^ 4 * P) * P ^ 3 ≤ 256 * sb ^ 4 * P ^ 3 :=
    Nat.mul_le_mul_right (P ^ 3) hprod
  omega

private lemma sig_pow2_ge (q : ℕ) (hq : q.Prime) : q * (q + 1) ≤ sig (q ^ 2) := by
  have := sig_pow_succ hq 1
  simp only [pow_one, sig_prime hq] at this
  rw [this]
  nlinarith

/-! ## Chain certificates and base inclusions -/

private lemma sb0_61 : ∀ d ∈ start0, d ∣ 2841075 ∧ d < 2841075 := by decide
private lemma sb0_47 : ∀ d ∈ start0, d ∣ 2189025 ∧ d < 2189025 := by decide

private lemma ch_61 : testChain 2841075 45 23 2740413 0 0
    [1,3,5,9,15,23,25,27,45,61,69,75,81,115,135,183,207,225,305,345,405,549,575,621,675,915,1035,1403,1525,1647,1725,1863,2025,2745,3105,4209,4575,4941,5175,7015,8235,9315,12627,13725,15525,21045,24705,35075,37881,41175,46575,63135,105225,113643,123525,189405,315675,568215,947025] = true := by decide

private lemma ch_47 : testChain 2189025 45 23 2132127 0 0
    [1,3,5,9,15,23,25,27,45,47,69,75,81,115,135,141,207,225,235,345,405,423,575,621,675,705,1035,1081,1175,1269,1725,1863,2025,2115,3105,3243,3525,3807,5175,5405,6345,9315,9729,10575,15525,16215,19035,27025,29187,31725,46575,48645,81075,87561,95175,145935,243225,437805,729675] = true := by decide

private lemma sig_3_4 : sig (3^4) = 121 := by
  rw [sig_pow_succ (by decide) 3, sig_pow_succ (by decide) 2, sig_pow_succ (by decide) 1,
      pow_one, sig_prime (by decide : Nat.Prime 3)]

private lemma sig_5_2 : sig (5^2) = 31 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 5)]

private lemma sig_5_4 : sig (5^4) = 781 := by
  rw [sig_pow_succ (by decide) 3, sig_pow_succ (by decide) 2, sig_pow_succ (by decide) 1,
      pow_one, sig_prime (by decide : Nat.Prime 5)]

private lemma sig_23_2 : sig (23^2) = 553 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 23)]

private lemma sig_47_2 : sig (47^2) = 2257 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 47)]

private lemma sig_61_1 : sig 61 = 62 := by
  rw [sig_prime (by decide : Nat.Prime 61)]

private lemma sig_B61 : sig 2841075 = 5581488 := by
  rw [show (2841075 : ℕ) = 3^4 * (5^2 * (23 * 61)) by norm_num]
  rw [sig_mul (by decide), sig_mul (by decide), sig_mul (by decide)]
  rw [sig_3_4, sig_5_2, sig_prime (by decide : Nat.Prime 23), sig_prime (by decide : Nat.Prime 61)]

private lemma sig_B47 : sig 2189025 = 4321152 := by
  rw [show (2189025 : ℕ) = 3^4 * (5^2 * (23 * 47)) by norm_num]
  rw [sig_mul (by decide), sig_mul (by decide), sig_mul (by decide)]
  rw [sig_3_4, sig_5_2, sig_prime (by decide : Nat.Prime 23), sig_prime (by decide : Nat.Prime 47)]

/-! ## Helper for extracting product of 4 coprime primes in `sig` -/

private lemma sig_div_ge {d m : ℕ} (hd : d ∣ m) (hm : 0 < m) (hdp : 0 < d) :
    sig d * (m / d) ≤ sig m := by
  have heq : m = d * (m / d) := (Nat.mul_div_cancel' hd).symm
  conv_rhs => rw [heq]
  exact sig_ge d (m / d) (Nat.div_pos (Nat.le_of_dvd hm hd) hdp) hdp

private lemma sig_prod_ge_of_cop {a b : ℕ} (h : a.Coprime b) : sig (a * b) = sig a * sig b :=
  sig_mul h

private lemma sig_factor_ge {m n : ℕ} (h : m = n) : sig m = sig n := by rw [h]

/- Helper lemmas for prime facts and 9-factor monotonicity -/
private lemma prime3 : Nat.Prime 3 := by decide
private lemma prime5 : Nat.Prime 5 := by decide
private lemma prime11 : Nat.Prime 11 := by decide
private lemma prime23 : Nat.Prime 23 := by decide
private lemma prime47 : Nat.Prime 47 := by decide
private lemma prime61 : Nat.Prime 61 := by decide

private lemma mul_le_mul4 {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private lemma mul_le_mul5 {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) :
    a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 :=
  Nat.mul_le_mul (mul_le_mul4 h1 h2 h3 h4) h5

private lemma mul_le_mul9 {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5)
    (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) (h9 : a9 ≤ b9) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 ≤ b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8 * b9 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (mul_le_mul5 h1 h2 h3 h4 h5) h6) h7) h8) h9

private lemma mod3_of_12 {q e : ℕ} (hqp : q.Prime) (hq3 : 3 < q) (he0 : 0 < e)
    (hnd : ¬ 3 ∣ sig (q^e)) (he2 : e ≤ 2) :
    sig (q^e) % 3 = if e = 1 then 2 else 1 := by
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    by_contra hc
    have h3d : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq prime3 hqp).mp h3d
    omega
  have he12 : e = 1 ∨ e = 2 := by omega
  rcases he12 with rfl | rfl
  · rcases hqmod with h1 | h2
    · rw [sig_pow_mod3_q1 hqp h1 1]; simp
    · exfalso; have := (not_dvd_sig_of_mod3 hqp hnd).1 h2; omega
  · rcases hqmod with h1 | h2
    · exfalso; exact (not_dvd_sig_of_mod3 hqp hnd).2 h1 rfl
    · rw [sig_pow_mod3_q2 hqp h2 2]; simp

private lemma not_11_dvd_pow {q e : ℕ} (hq : q.Prime) (hne : 11 ≠ q) : ¬ 11 ∣ q ^ e := by
  intro hd
  exact hne ((Nat.prime_dvd_prime_iff_eq prime11 hq).mp (prime11.dvd_of_dvd_pow hd))

private lemma not_11_dvd_mul {a b : ℕ} (ha : ¬ 11 ∣ a) (hb : ¬ 11 ∣ b) : ¬ 11 ∣ a * b := by
  intro hd
  exact (prime11.dvd_mul.mp hd).elim ha hb

private lemma cop_pow_ne1 {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p^e) q :=
  ((Nat.coprime_primes hp hq).mpr hne).pow_left e

private lemma cop_1_pow_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime p (q^e) :=
  ((Nat.coprime_primes hp hq).mpr hne).pow_right e

private lemma one_le_pow_nat (a b : ℕ) (ha : 0 < a) : 1 ≤ a ^ b := Nat.pow_pos ha

private lemma good_prod_ge_61 {p1 e1 p2 e2 p3 e3' p4 e4 s hs : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (Sp : s.Prime)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3' : 0 < e3') (he4 : 0 < e4) (hhs : 0 < hs)
    (hp1_lo : 85 ≤ p1) (hp2_lo : p1 + 2 ≤ p2) (hp3_lo : p2 + 2 ≤ p3)
    (hp4_lo : p3 + 2 ≤ p4) (hs_lo : p4 + 2 ≤ s)
    (h3_p1 : ¬ 3 ∣ sig (p1^e1)) (h3_p2 : ¬ 3 ∣ sig (p2^e2)) (h3_p3 : ¬ 3 ∣ sig (p3^e3'))
    (h3_p4 : ¬ 3 ∣ sig (p4^e4)) (h3_s : ¬ 3 ∣ sig (s^hs))
    (h5_p1 : e1 = 1 → ¬ 5 ∣ sig p1) (h5_p2 : e2 = 1 → ¬ 5 ∣ sig p2)
    (h5_p3 : e3' = 1 → ¬ 5 ∣ sig p3) (h5_p4 : e4 = 1 → ¬ 5 ∣ sig p4)
    (h5_s : hs = 1 → ¬ 5 ∣ sig s) :
    97 * 103 * 127 * 151 * 157 ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
  by_cases hall1 : e1 = 1 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 1 ∧ hs = 1
  · obtain ⟨g1, g2, g3, g4, g5⟩ := hall1
    have gp : ∀ {q : ℕ}, q.Prime → 85 ≤ q → ¬ 3 ∣ sig (q^1) → ¬ 5 ∣ sig q →
        q % 3 = 1 ∧ q % 5 ≠ 4 := by
      intro q hq hq85 h3 h5
      have h3m : q % 3 ≠ 2 := fun h => by
        have := (not_dvd_sig_of_mod3 hq h3).1 h; omega
      have h3n : q % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq prime3 hq).mp (Nat.dvd_of_mod_eq_zero h); omega
      have h5n : q % 5 ≠ 4 := fun h => h5 (by rw [sig_prime hq]; exact Nat.dvd_of_mod_eq_zero (by omega))
      exact ⟨by omega, h5n⟩
    have next_good : ∀ a b, (∀ x, a ≤ x → x < b → x.Prime → x % 3 = 1 → x % 5 ≠ 4 → False) →
        ∀ {q : ℕ}, q.Prime ∧ q % 3 = 1 ∧ q % 5 ≠ 4 → a ≤ q → b ≤ q := by
      intro a b h q ⟨hq1, hq2, hq3⟩ hqa; by_contra hc; exact h q hqa (by omega) hq1 hq2 hq3
    have gp1 := gp P1 hp1_lo (g1 ▸ h3_p1) (h5_p1 g1)
    have gp2 := gp P2 (by omega) (g2 ▸ h3_p2) (h5_p2 g2)
    have gp3 := gp P3 (by omega) (g3 ▸ h3_p3) (h5_p3 g3)
    have gp4 := gp P4 (by omega) (g4 ▸ h3_p4) (h5_p4 g4)
    have gp5 := gp Sp (by omega) (g5 ▸ h3_s) (h5_s g5)
    have q1 : 97 ≤ p1 := next_good 85 97 (fun x h1 h2 hp hm3 hm5 => by
      have : x = 85 ∨ x = 88 ∨ x = 91 := by omega
      rcases this with rfl|rfl|rfl <;> norm_num at hp) ⟨P1, gp1⟩ hp1_lo
    have q2 : 103 ≤ p2 := next_good 99 103 (fun x h1 h2 hp hm3 hm5 => by
      have : x = 100 := by omega
      subst this; norm_num at hp) ⟨P2, gp2⟩ (by omega)
    have q3 : 127 ≤ p3 := next_good 105 127 (fun x h1 h2 hp hm3 hm5 => by
      have : x = 106 ∨ x = 112 ∨ x = 115 ∨ x = 118 ∨ x = 121 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num at hp) ⟨P3, gp3⟩ (by omega)
    have q4 : 151 ≤ p4 := next_good 129 151 (fun x h1 h2 hp hm3 hm5 => by
      have : x = 130 ∨ x = 133 ∨ x = 136 ∨ x = 142 ∨ x = 145 ∨ x = 148 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hp) ⟨P4, gp4⟩ (by omega)
    have q5 : 157 ≤ s := next_good 153 157 (fun x h1 h2 hp hm3 hm5 => by
      have : x = 154 := by omega
      subst this; norm_num at hp) ⟨Sp, gp5⟩ (by omega)
    rw [g1, g2, g3, g4, g5]; simp only [pow_one]
    exact mul_le_mul5 q1 q2 q3 q4 q5
  · have one_ge2 : 2 ≤ e1 ∨ 2 ≤ e2 ∨ 2 ≤ e3' ∨ 2 ≤ e4 ∨ 2 ≤ hs := by omega
    have hge : ∀ a b c d e, 85 ≤ a → 85 ≤ b → 85 ≤ c → 85 ≤ d → 85 ≤ e →
        a^2 * b * c * d * e ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs →
        97 * 103 * 127 * 151 * 157 ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
      intro a b c d e ha hb hc hd he hle
      have h0 : 85^2 * 85 * 85 * 85 * 85 ≤ a^2 * b * c * d * e :=
        mul_le_mul5 (Nat.pow_le_pow_left ha 2) hb hc hd he
      have h1 : 97 * 103 * 127 * 151 * 157 ≤ 85^2 * 85 * 85 * 85 * 85 := by norm_num
      omega
    rcases one_ge2 with h|h|h|h|h
    · exact hge p1 p2 p3 p4 s (by omega) (by omega) (by omega) (by omega) (by omega)
        (mul_le_mul5 (Nat.pow_le_pow_right P1.pos h) (Nat.le_self_pow (by omega) p2)
          (Nat.le_self_pow (by omega) p3) (Nat.le_self_pow (by omega) p4) (Nat.le_self_pow (by omega) s))
    · exact hge p2 p1 p3 p4 s (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show p2^2 * p1 * p3 * p4 * s = p1 * p2^2 * p3 * p4 * s by ring]
            exact mul_le_mul5 (Nat.le_self_pow (by omega) p1) (Nat.pow_le_pow_right P2.pos h)
              (Nat.le_self_pow (by omega) p3) (Nat.le_self_pow (by omega) p4) (Nat.le_self_pow (by omega) s))
    · exact hge p3 p1 p2 p4 s (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show p3^2 * p1 * p2 * p4 * s = p1 * p2 * p3^2 * p4 * s by ring]
            exact mul_le_mul5 (Nat.le_self_pow (by omega) p1) (Nat.le_self_pow (by omega) p2)
              (Nat.pow_le_pow_right P3.pos h) (Nat.le_self_pow (by omega) p4) (Nat.le_self_pow (by omega) s))
    · exact hge p4 p1 p2 p3 s (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show p4^2 * p1 * p2 * p3 * s = p1 * p2 * p3 * p4^2 * s by ring]
            exact mul_le_mul5 (Nat.le_self_pow (by omega) p1) (Nat.le_self_pow (by omega) p2)
              (Nat.le_self_pow (by omega) p3) (Nat.pow_le_pow_right P4.pos h) (Nat.le_self_pow (by omega) s))
    · exact hge s p1 p2 p3 p4 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [show s^2 * p1 * p2 * p3 * p4 = p1 * p2 * p3 * p4 * s^2 by ring]
            exact mul_le_mul5 (Nat.le_self_pow (by omega) p1) (Nat.le_self_pow (by omega) p2)
              (Nat.le_self_pow (by omega) p3) (Nat.le_self_pow (by omega) p4) (Nat.pow_le_pow_right Sp.pos h))

private lemma case1_of_mod2 {e1 e2 e3' e4 hs : ℕ}
    (c1 : e1 = 1 ∨ e1 = 2) (c2 : e2 = 1 ∨ e2 = 2) (c3 : e3' = 1 ∨ e3' = 2)
    (c4 : e4 = 1 ∨ e4 = 2) (c5 : hs = 1 ∨ hs = 2)
    (hmod : (2 * (1 * (if e1 = 1 then 2 else 1) * (if e2 = 1 then 2 else 1) *
      (if e3' = 1 then 2 else 1) * (if e4 = 1 then 2 else 1) * (if hs = 1 then 2 else 1))) % 3 = 2)
    (hsum : (e1 - 1) + (e2 - 1) + (e3' - 1) + (e4 - 1) + (hs - 1) < 3) :
    (e1 = 2 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 1 ∧ hs = 1) ∨
    (e1 = 1 ∧ e2 = 2 ∧ e3' = 1 ∧ e4 = 1 ∧ hs = 1) ∨
    (e1 = 1 ∧ e2 = 1 ∧ e3' = 2 ∧ e4 = 1 ∧ hs = 1) ∨
    (e1 = 1 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 2 ∧ hs = 1) ∨
    (e1 = 1 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 1 ∧ hs = 2) := by
  rcases c1 with rfl|rfl <;> rcases c2 with rfl|rfl <;> rcases c3 with rfl|rfl <;>
  rcases c4 with rfl|rfl <;> rcases c5 with rfl|rfl <;> simp at hmod hsum ⊢

private lemma amgm_61 {q a b c s : ℕ} (hqp : q.Prime) (hap : a.Prime) (hbp : b.Prime) (hcp : c.Prime)
    (hq85 : 85 ≤ q) (hs85 : 85 ≤ s)
    (hlt' : (81 * 25 * 23^2 * 61) * q^2 * a * b * c * s < 10^21)
    (hd' : (121 * 31 * 553 * 62) * (q * (q + 1)) * (a + 1) * (b + 1) * (c + 1) <
      2 * ((81 * 25 * 23^2 * 61) * q^2 * a * b * c)) : False := by
  have hdef' : (121 * 31 * 553 * 62) * ((q + 1) * (a + 1) * (b + 1) * (c + 1)) <
      2 * (81 * 25 * 23^2 * 61) * (q * a * b * c) := by
    have : q * ((121 * 31 * 553 * 62) * ((q + 1) * (a + 1) * (b + 1) * (c + 1))) <
        q * (2 * (81 * 25 * 23^2 * 61) * (q * a * b * c)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hprod_ub : q * a * b * c < 2119000000 := by
    have h1 : (81 * 25 * 23^2 * 61) * (85 * 85) * (q * a * b * c) ≤
        (81 * 25 * 23^2 * 61) * q^2 * a * b * c * s := by
      have : 85 * 85 ≤ q * s := Nat.mul_le_mul hq85 hs85
      calc (81 * 25 * 23^2 * 61) * (85 * 85) * (q * a * b * c)
          ≤ (81 * 25 * 23^2 * 61) * (q * s) * (q * a * b * c) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        _ = (81 * 25 * 23^2 * 61) * q^2 * a * b * c * s := by ring
    have h2 := lt_of_le_of_lt h1 hlt'
    by_contra hc; push Not at hc
    have h3 : (81 * 25 * 23^2 * 61) * (85 * 85) * 2119000000 ≤
        (81 * 25 * 23^2 * 61) * (85 * 85) * (q * a * b * c) := Nat.mul_le_mul_left _ hc
    have h4 : (10:ℕ)^21 ≤ (81 * 25 * 23^2 * 61) * (85 * 85) * 2119000000 := by norm_num
    exact absurd (lt_of_le_of_lt (le_trans h4 h3) h2) (lt_irrefl _)
  have hstep : (2 * (81 * 25 * 23^2 * 61) - 121 * 31 * 553 * 62) ^ 4 * (q * a * b * c) ≤
      (2 * (81 * 25 * 23^2 * 61) - 121 * 31 * 553 * 62) ^ 4 * 2119000000 :=
    Nat.mul_le_mul_left _ hprod_ub.le
  have hnum : (2 * (81 * 25 * 23^2 * 61) - 121 * 31 * 553 * 62) ^ 4 * 2119000000 ≤
      256 * (121 * 31 * 553 * 62) ^ 4 := by norm_num
  exact no_def_of_amgm4 (bval := 81 * 25 * 23^2 * 61) (sb := 121 * 31 * 553 * 62)
    hqp.pos hap.pos hbp.pos hcp.pos (by norm_num) (le_trans hstep hnum) hdef'

/- Branch 1: (3,4,true),(5,2,false),(23,1,false),(61,1,false), next=85, rem=5 -/

private lemma close_61 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(23,1,false),(61,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 85) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ n hlt hw hdef
  have hxs_len : xs.length = 4 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨q0, e3⟩, _ | ⟨⟨q1, e5⟩, _ | ⟨⟨q2, e23⟩, _ | ⟨⟨q3, e61⟩, _ | _⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at hxs_len
  all_goals try omega
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff] at hxs
  rcases hxs with ⟨⟨_, hq0, _, he3_eq⟩, ⟨_, hq1, he5, _⟩, ⟨_, hq2, he23, _⟩, ⟨_, hq3, he61, _⟩, _⟩
  subst hq0; subst hq1; subst hq2; subst hq3
  have he3 : e3 = 4 := (he3_eq trivial).symm
  subst he3
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3'⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨s, hs⟩, _ | _⟩⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at hlen
  all_goals try omega
  dsimp only [List.foldr] at hys
  obtain ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
          hp4_lo, _, P4, oP4, he4, hs_lo, _, Sp, oS, hhs, _⟩ := hys
  have en : n = 2841075 * (5^(e5-2) * 23^(e23-1) * 61^(e61-1) * p1^e1 * p2^e2 * p3^e3' * p4^e4) * s^hs := by
    change ((List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      [(3,4),(5,e5),(23,e23),(61,e61),(p1,e1),(p2,e2),(p3,e3'),(p4,e4),(s,hs)]).prod) = _
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    have h5e : 5^e5 = 25 * 5^(e5-2) := by
      have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
      rw [show 2+(e5-2) = e5 by omega] at this; omega
    have h23e : 23^e23 = 23 * 23^(e23-1) := by
      have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
      rw [show 1+(e23-1) = e23 by omega] at this; omega
    have h61e : 61^e61 = 61 * 61^(e61-1) := by
      have : 61^1 * 61^(e61-1) = 61^(1+(e61-1)) := (pow_add 61 1 (e61-1)).symm
      rw [show 1+(e61-1) = e61 by omega] at this; omega
    rw [h5e, h23e, h61e]; ring
  rw [en] at hlt hw hdef
  have hp1g : 89 ≤ p1 := next_prime_ge 85 89 (by decide) P1 hp1_lo
  have hp2g : 97 ≤ p2 := next_prime_ge 91 97 (by decide) P2 (by omega)
  have hp3g : 101 ≤ p3 := next_prime_ge 99 101 (by decide) P3 (by omega)
  have hp4g : 103 ≤ p4 := next_prime_ge 103 103 (by decide) P4 (by omega)
  have hsg : 107 ≤ s := next_prime_ge 105 107 (by decide) Sp (by omega)
  set M := 5^(e5-2) * 23^(e23-1) * 61^(e61-1) * p1^e1 * p2^e2 * p3^e3' * p4^e4 with hMdef
  have ha1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 61^(e61-1) :=
    Nat.mul_pos (Nat.mul_pos (one_le_pow_nat 5 _ (by decide)) (one_le_pow_nat 23 _ (by decide)))
      (one_le_pow_nat 61 _ (by decide))
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha1
      (Nat.pow_pos P1.pos)) (Nat.pow_pos P2.pos)) (Nat.pow_pos P3.pos)) (Nat.pow_pos P4.pos)
  have hp4_ub : p4 ≤ 60897 := by
    by_contra hc; push Not at hc
    have hMge : p1 * p2 * p3 * p4 ≤ M := by
      rw [hMdef]
      calc p1 * p2 * p3 * p4 = 1 * p1 * p2 * p3 * p4 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1) * 61^(e61-1)) * p1^e1 * p2^e2 * p3^e3' * p4^e4 :=
          mul_le_mul5 ha1 (Nat.le_self_pow (by omega) p1) (Nat.le_self_pow (by omega) p2)
            (Nat.le_self_pow (by omega) p3) (Nat.le_self_pow (by omega) p4)
    have h1 : 2841075 * (p1 * p2 * p3 * p4) * s ≤ 2841075 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have h2 : 2841075 * (89 * 97 * 101 * 60898) * 60900 ≤ 2841075 * (p1 * p2 * p3 * p4) * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (mul_le_mul4 hp1g hp2g hp3g (by omega))) (by omega)
    have h3 : (10:ℕ)^21 ≤ 2841075 * (89 * 97 * 101 * 60898) * 60900 := by norm_num
    omega
  have hMbd : bounded 60897 M := by
    rw [hMdef]
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact bound_pwr prime5 (by norm_num) _
    · exact bound_pwr prime23 (by norm_num) _
    · exact bound_pwr prime61 (by norm_num) _
    · exact bound_pwr P1 (by omega) _
    · exact bound_pwr P2 (by omega) _
    · exact bound_pwr P3 (by omega) _
    · exact bound_pwr P4 hp4_ub _
  have hcopBM : Nat.Coprime (2841075 * M) s := by
    have cB : Nat.Coprime 2841075 s := by
      rw [show (2841075 : ℕ) = 3^4 * (5^2 * (23^1 * 61^1)) by norm_num]
      exact (cop_pow_ne1 prime3 Sp (by omega)).mul_left
        ((cop_pow_ne1 prime5 Sp (by omega)).mul_left
          ((cop_pow_ne1 prime23 Sp (by omega)).mul_left (cop_pow_ne1 prime61 Sp (by omega))))
    rw [hMdef]
    have c5 : Nat.Coprime (5^(e5-2)) s := cop_pow_ne1 prime5 Sp (by omega)
    have c23 : Nat.Coprime (23^(e23-1)) s := cop_pow_ne1 prime23 Sp (by omega)
    have c61 : Nat.Coprime (61^(e61-1)) s := cop_pow_ne1 prime61 Sp (by omega)
    have cp1 : Nat.Coprime (p1^e1) s := cop_pow_ne1 P1 Sp (by omega)
    have cp2 : Nat.Coprime (p2^e2) s := cop_pow_ne1 P2 Sp (by omega)
    have cp3 : Nat.Coprime (p3^e3') s := cop_pow_ne1 P3 Sp (by omega)
    have cp4 : Nat.Coprime (p4^e4) s := cop_pow_ne1 P4 Sp (by omega)
    exact cB.mul_left ((((((c5.mul_left c23).mul_left c61).mul_left cp1).mul_left cp2).mul_left cp3).mul_left cp4)
  have hoddBM : Odd (2841075 * M) := by
    rw [hMdef]
    exact (by decide : Odd 2841075).mul
      (((((((by decide : Odd 5).pow.mul (by decide : Odd 23).pow).mul (by decide : Odd 61).pow).mul
        oP1.pow).mul oP2.pow).mul oP3.pow).mul oP4.pow)
  have hbig : (s + 2) * 23 ≤ 2740413 * M := by
    by_contra hc; push Not at hc
    have hMge : 89 * 97 * 101 * 103 ≤ M := by
      rw [hMdef]
      calc 89 * 97 * 101 * 103 = 1 * 89 * 97 * 101 * 103 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1) * 61^(e61-1)) * p1^e1 * p2^e2 * p3^e3' * p4^e4 :=
          mul_le_mul5 ha1 (le_trans hp1g (Nat.le_self_pow (by omega) p1))
            (le_trans hp2g (Nat.le_self_pow (by omega) p2))
            (le_trans hp3g (Nat.le_self_pow (by omega) p3))
            (le_trans hp4g (Nat.le_self_pow (by omega) p4))
    have hS : 2740413 * M < 23 * s + 46 := by omega
    have hs1 : 2740413 * (89 * 97 * 101 * 103) < 23 * s + 46 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hMge) hS
    have hmin : 2841075 * (89 * 97 * 101 * 103) * s ≤ 2841075 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have hfinal : 2841075 * (89 * 97 * 101 * 103) * 10000000000000 ≤
        2841075 * (89 * 97 * 101 * 103) * s := Nat.mul_le_mul_left _ (by omega)
    have h10 : (10:ℕ)^21 ≤ 2841075 * (89 * 97 * 101 * 103) * 10000000000000 := by norm_num
    omega
  refine concludeTopGen' (B:=2841075) (K:=45) (L:=23) (S:=2740413) (M:=M) (s:=s) (h:=hs)
    Sp hcopBM hhs (by omega) hMpos hoddBM (by norm_num)
    (by rw [sig_B61]) (by norm_num) (by norm_num) hbig
    (fun z hz ic => extendChain ic hz (by norm_num) _ ch_61 hMbd hMpos)
    start0 sb0_61 init0 (by norm_num [start0, wt]) ?_ hw hdef
  intro E hE0 hE1 heq hdefm
  by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
  · exfalso
    have hprod_eq : 2841075 * M * s^hs =
        3^4 * (5^e5 * (23^e23 * (61^e61 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs))))))) := by
      rw [hMdef]
      have h5e : 5^e5 = 25 * 5^(e5-2) := by
        have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
        rw [show 2+(e5-2) = e5 by omega] at this; omega
      have h23e : 23^e23 = 23 * 23^(e23-1) := by
        have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
        rw [show 1+(e23-1) = e23 by omega] at this; omega
      have h61e : 61^e61 = 61 * 61^(e61-1) := by
        have : 61^1 * 61^(e61-1) = 61^(1+(e61-1)) := (pow_add 61 1 (e61-1)).symm
        rw [show 1+(e61-1) = e61 by omega] at this; omega
      rw [h5e, h23e, h61e]; ring
    have hsig_fac : sig (2841075 * M * s^hs) =
        sig (3^4) * sig (5^e5) * sig (23^e23) * sig (61^e61) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (p4^e4) * sig (s^hs) := by
      rw [hprod_eq]
      have cp4x : Nat.Coprime (p4^e4) (s^hs) := cop_pow_ne P4 Sp (by omega)
      have cp3x : Nat.Coprime (p3^e3') (p4^e4 * s^hs) :=
        (cop_pow_ne P3 P4 (by omega)).mul_right (cop_pow_ne P3 Sp (by omega))
      have cp2x : Nat.Coprime (p2^e2) (p3^e3' * (p4^e4 * s^hs)) :=
        (cop_pow_ne P2 P3 (by omega)).mul_right
          ((cop_pow_ne P2 P4 (by omega)).mul_right (cop_pow_ne P2 Sp (by omega)))
      have cp1x : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3' * (p4^e4 * s^hs))) :=
        (cop_pow_ne P1 P2 (by omega)).mul_right
          ((cop_pow_ne P1 P3 (by omega)).mul_right
            ((cop_pow_ne P1 P4 (by omega)).mul_right (cop_pow_ne P1 Sp (by omega))))
      have c61x : Nat.Coprime (61^e61) (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs)))) :=
        (cop_pow_ne prime61 P1 (by omega)).mul_right
          ((cop_pow_ne prime61 P2 (by omega)).mul_right
            ((cop_pow_ne prime61 P3 (by omega)).mul_right
              ((cop_pow_ne prime61 P4 (by omega)).mul_right (cop_pow_ne prime61 Sp (by omega)))))
      have c23x : Nat.Coprime (23^e23) (61^e61 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs))))) :=
        (cop_pow_ne prime23 prime61 (by decide)).mul_right
          ((cop_pow_ne prime23 P1 (by omega)).mul_right
            ((cop_pow_ne prime23 P2 (by omega)).mul_right
              ((cop_pow_ne prime23 P3 (by omega)).mul_right
                ((cop_pow_ne prime23 P4 (by omega)).mul_right (cop_pow_ne prime23 Sp (by omega))))))
      have c5x : Nat.Coprime (5^e5) (23^e23 * (61^e61 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs)))))) :=
        (cop_pow_ne prime5 prime23 (by decide)).mul_right
          ((cop_pow_ne prime5 prime61 (by decide)).mul_right
            ((cop_pow_ne prime5 P1 (by omega)).mul_right
              ((cop_pow_ne prime5 P2 (by omega)).mul_right
                ((cop_pow_ne prime5 P3 (by omega)).mul_right
                  ((cop_pow_ne prime5 P4 (by omega)).mul_right (cop_pow_ne prime5 Sp (by omega)))))))
      have c3x : Nat.Coprime (3^4) (5^e5 * (23^e23 * (61^e61 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs))))))) :=
        (cop_pow_ne prime3 prime5 (by decide)).mul_right
          ((cop_pow_ne prime3 prime23 (by decide)).mul_right
            ((cop_pow_ne prime3 prime61 (by decide)).mul_right
              ((cop_pow_ne prime3 P1 (by omega)).mul_right
                ((cop_pow_ne prime3 P2 (by omega)).mul_right
                  ((cop_pow_ne prime3 P3 (by omega)).mul_right
                    ((cop_pow_ne prime3 P4 (by omega)).mul_right (cop_pow_ne prime3 Sp (by omega))))))))
      rw [sig_mul c3x, sig_mul c5x, sig_mul c23x, sig_mul c61x, sig_mul cp1x,
          sig_mul cp2x, sig_mul cp3x, sig_mul cp4x]
      ring
    have h11_dvd_sig : 11 ∣ sig (2841075 * M * s^hs) := by
      rw [hsig_fac, sig_3_4]
      exact ⟨11 * sig (5^e5) * sig (23^e23) * sig (61^e61) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (p4^e4) * sig (s^hs), by ring⟩
    have h11_ndvd_n : ¬ 11 ∣ (2841075 * M * s^hs) := by
      rw [hprod_eq]
      exact not_11_dvd_mul (not_11_dvd_pow prime3 (by decide))
        (not_11_dvd_mul (not_11_dvd_pow prime5 (by decide))
          (not_11_dvd_mul (not_11_dvd_pow prime23 (by decide))
            (not_11_dvd_mul (not_11_dvd_pow prime61 (by decide))
              (not_11_dvd_mul (not_11_dvd_pow P1 (by omega))
                (not_11_dvd_mul (not_11_dvd_pow P2 (by omega))
                  (not_11_dvd_mul (not_11_dvd_pow P3 (by omega))
                    (not_11_dvd_mul (not_11_dvd_pow P4 (by omega))
                      (not_11_dvd_pow Sp (by omega)))))))))
    rcases hE with rfl | rfl | rfl | rfl
    · -- E = 2
      have h3_ndvd : ¬ 3 ∣ sig (2841075 * M * s^hs) := by
        intro h3
        rcases h3 with ⟨k, hk⟩
        have : 2841075 * M * s^hs = 3 * (947025 * M * s^hs) := by ring
        omega
      have hndvd_each : ∀ a b, sig (2841075 * M * s^hs) = a * b → ¬ 3 ∣ a := by
        intro a b hab h3a; apply h3_ndvd; rw [hab]; exact dvd_mul_of_dvd_left h3a b
      have h3_5 : ¬ 3 ∣ sig (5^e5) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _) _) _)
      have h3_23 : ¬ 3 ∣ sig (23^e23) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _) _)
      have h3_61 : ¬ 3 ∣ sig (61^e61) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _)
      have h3_p1 : ¬ 3 ∣ sig (p1^e1) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right h _) _) _) _) _)
      have h3_p2 : ¬ 3 ∣ sig (p2^e2) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right h _) _) _) _)
      have h3_p3 : ¬ 3 ∣ sig (p3^e3') := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
      have h3_p4 : ¬ 3 ∣ sig (p4^e4) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
      have h3_s : ¬ 3 ∣ sig (s^hs) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_right h _)
      have he5_ev : e5 % 2 = 0 := (not_dvd_sig_of_mod3 prime5 h3_5).1 (by decide)
      have he23_ev : e23 % 2 = 0 := (not_dvd_sig_of_mod3 prime23 h3_23).1 (by decide)
      have he61_ne : e61 % 3 ≠ 2 := (not_dvd_sig_of_mod3 prime61 h3_61).2 (by decide)
      have hmin_ge : 81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs < 10^21 := by
        have h : 81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs = 2841075 * M * s^hs := by
          rw [hprod_eq]; ring
        rw [h]; exact hlt
      have h5_25 : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 5) he5
      have h23_2 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by decide : 0 < 23) (by omega)
      have h61_1 : 61 ≤ 61^e61 := Nat.le_self_pow (by omega) 61
      have hp1_e : 89 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
      have hp2_e : 97 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
      have hp3_e : 101 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
      have hp4_e : 103 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
      have hs_e : 107 ≤ s^hs := le_trans hsg (Nat.le_self_pow (by omega) s)
      have h5_ndvd : ¬ 5 ∣ sig (2841075 * M * s^hs) := by
        intro h5
        rcases h5 with ⟨k, hk⟩
        have hm : 2841075 * M * s^hs = 5 * (568215 * M * s^hs) := by ring
        have h0 : (2 * (5 * (568215 * M * s^hs)) + 2) % 5 = 0 := by rw [← hm, heq, hk]; exact Nat.mul_mod_right 5 k
        have h2 : (2 * (5 * (568215 * M * s^hs)) + 2) % 5 = 2 := by
          simp [Nat.add_mod, Nat.mul_mod]
        exact absurd (h2.symm.trans h0) (by decide)
      have good_prod_ge : 97 * 103 * 127 * 151 * 157 ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs :=
        good_prod_ge_61 P1 P2 P3 P4 Sp he1 he2 he3' he4 hhs hp1_lo hp2_lo hp3_lo hp4_lo hs_lo
          h3_p1 h3_p2 h3_p3 h3_p4 h3_s
          (fun g1 h => h5_ndvd (by
            rw [hsig_fac, g1, pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right h _) _) _) _) _))
          (fun g2 h => h5_ndvd (by
            rw [hsig_fac, g2, pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right h _) _) _) _))
          (fun g3 h => h5_ndvd (by
            rw [hsig_fac, g3, pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
          (fun g4 h => h5_ndvd (by
            rw [hsig_fac, g4, pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
          (fun g5 h => h5_ndvd (by
            rw [hsig_fac, g5, pow_one]; exact dvd_mul_of_dvd_right h _))
      have he23_2 : e23 = 2 := by
        by_contra hc
        have hbase : 81 * 25 * 23^4 * 61 ≤ 81 * 5^e5 * 23^e23 * 61^e61 :=
          mul_le_mul4 (le_refl 81) h5_25 (Nat.pow_le_pow_right (by decide : 0 < 23) (by omega : 4 ≤ e23)) h61_1
        have hb : (81 * 25 * 23^4 * 61) * (97 * 103 * 127 * 151 * 157) ≤
            81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
          simpa only [mul_assoc] using Nat.mul_le_mul hbase good_prod_ge
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have he61_1 : e61 = 1 := by
        by_contra hc
        have hbase : 81 * 25 * 23^2 * 61^3 ≤ 81 * 5^e5 * 23^e23 * 61^e61 :=
          mul_le_mul4 (le_refl 81) h5_25 h23_2 (Nat.pow_le_pow_right (by decide : 0 < 61) (by omega : 3 ≤ e61))
        have hb : (81 * 25 * 23^2 * 61^3) * (97 * 103 * 127 * 151 * 157) ≤
            81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
          simpa only [mul_assoc] using Nat.mul_le_mul hbase good_prod_ge
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have he5_le4 : e5 = 2 ∨ e5 = 4 := by
        by_contra hc
        have hbase : 81 * 5^6 * 23^2 * 61 ≤ 81 * 5^e5 * 23^e23 * 61^e61 :=
          mul_le_mul4 (le_refl 81) (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 6 ≤ e5)) h23_2 h61_1
        have hb : (81 * 5^6 * 23^2 * 61) * (97 * 103 * 127 * 151 * 157) ≤
            81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
          simpa only [mul_assoc] using Nat.mul_le_mul hbase good_prod_ge
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have no_e3 : ∀ q e a b c d, 85 ≤ q → 3 ≤ e →
          q^e * a * b * c * d = p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs →
          89 * 97 * 101 * 103 ≤ a * b * c * d → False := by
        intro q e a b c d hq he3 heqp hab
        have hq3 : 85^3 ≤ q^e := le_trans (Nat.pow_le_pow_left hq 3) (Nat.pow_le_pow_right (by omega) he3)
        have hbase : 81 * 25 * 23^2 * 61 ≤ 81 * 5^e5 * 23^e23 * 61^e61 :=
          mul_le_mul4 (le_refl 81) h5_25 h23_2 h61_1
        have hr : 85^3 * (89 * 97 * 101 * 103) ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
          rw [← heqp]
          have : q^e * (a * b * c * d) = q^e * a * b * c * d := by ring
          rw [← this]; exact Nat.mul_le_mul hq3 hab
        have hb : (81 * 25 * 23^2 * 61) * (85^3 * (89 * 97 * 101 * 103)) ≤
            81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
          have := Nat.mul_le_mul hbase hr; linarith
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have le2_1 : e1 ≤ 2 := by
        by_contra hc
        exact no_e3 p1 e1 (p2^e2) (p3^e3') (p4^e4) (s^hs) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have le2_2 : e2 ≤ 2 := by
        by_contra hc
        exact no_e3 p2 e2 (p1^e1) (p3^e3') (p4^e4) (s^hs) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have le2_3 : e3' ≤ 2 := by
        by_contra hc
        exact no_e3 p3 e3' (p1^e1) (p2^e2) (p4^e4) (s^hs) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have le2_4 : e4 ≤ 2 := by
        by_contra hc
        exact no_e3 p4 e4 (p1^e1) (p2^e2) (p3^e3') (s^hs) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have le2_s : hs ≤ 2 := by
        by_contra hc
        exact no_e3 s hs (p1^e1) (p2^e2) (p3^e3') (p4^e4) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have hm1 := mod3_of_12 P1 (by omega) he1 h3_p1 le2_1
      have hm2 := mod3_of_12 P2 (by omega) he2 h3_p2 le2_2
      have hm3 := mod3_of_12 P3 (by omega) he3' h3_p3 le2_3
      have hm4 := mod3_of_12 P4 (by omega) he4 h3_p4 le2_4
      have hms := mod3_of_12 Sp (by omega) hhs h3_s le2_s
      have hs5_m3 : sig (5^e5) % 3 = 1 := by
        rcases he5_le4 with h | h <;> rw [h]
        · rw [sig_5_2]
        · rw [sig_5_4]
      have hmod_eq : sig (2841075 * M * s^hs) % 3 = 2 := by
        have : 2841075 * M * s^hs = 3 * (947025 * M * s^hs) := by ring
        omega
      have hmod_eq2 : (2 * ((sig (5^e5) % 3) * (sig (p1^e1) % 3) * (sig (p2^e2) % 3) *
          (sig (p3^e3') % 3) * (sig (p4^e4) % 3) * (sig (s^hs) % 3))) % 3 = 2 := by
        have h1 : sig (2841075 * M * s^hs) ≡
            2 * ((sig (5^e5) % 3) * (sig (p1^e1) % 3) * (sig (p2^e2) % 3) *
                 (sig (p3^e3') % 3) * (sig (p4^e4) % 3) * (sig (s^hs) % 3)) [MOD 3] := by
          rw [hsig_fac, sig_3_4, he23_2, sig_23_2, he61_1, pow_one, sig_61_1]
          have he : 121 * sig (5^e5) * 553 * 62 * sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (p4^e4) * sig (s^hs) =
              (121 * 553 * 62) * (sig (5^e5) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (p4^e4) * sig (s^hs)) := by ring
          rw [he]
          refine Nat.ModEq.mul (by decide) ?_
          exact Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul
            (Nat.mod_modEq _ 3).symm (Nat.mod_modEq _ 3).symm) (Nat.mod_modEq _ 3).symm)
            (Nat.mod_modEq _ 3).symm) (Nat.mod_modEq _ 3).symm) (Nat.mod_modEq _ 3).symm
        change sig (2841075 * M * s^hs) % 3 = _ % 3 at h1
        rw [← h1, hmod_eq]
      clear hmod_eq
      rw [hs5_m3, hm1, hm2, hm3, hm4, hms] at hmod_eq2
      have hmod_eq := hmod_eq2
      have hcase_1 : (e1 = 2 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 1 ∧ hs = 1) ∨
                     (e1 = 1 ∧ e2 = 2 ∧ e3' = 1 ∧ e4 = 1 ∧ hs = 1) ∨
                     (e1 = 1 ∧ e2 = 1 ∧ e3' = 2 ∧ e4 = 1 ∧ hs = 1) ∨
                     (e1 = 1 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 2 ∧ hs = 1) ∨
                     (e1 = 1 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 1 ∧ hs = 2) := by
        have hsum_lt : (e1 - 1) + (e2 - 1) + (e3' - 1) + (e4 - 1) + (hs - 1) < 3 := by
          by_contra hc; push Not at hc
          have hbase : 81 * 25 * 23^2 * 61 ≤ 81 * 5^e5 * 23^e23 * 61^e61 :=
            mul_le_mul4 (le_refl 81) h5_25 h23_2 h61_1
          have hpow_ge : 85^((e1 - 1) + (e2 - 1) + (e3' - 1) + (e4 - 1) + (hs - 1)) * (85 * 85 * 85 * 85 * 85) ≤
              p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
            have h1 : 85^e1 ≤ p1^e1 := Nat.pow_le_pow_left (by omega) e1
            have h2 : 85^e2 ≤ p2^e2 := Nat.pow_le_pow_left (by omega) e2
            have h3 : 85^e3' ≤ p3^e3' := Nat.pow_le_pow_left (by omega) e3'
            have h4 : 85^e4 ≤ p4^e4 := Nat.pow_le_pow_left (by omega) e4
            have h5 : 85^hs ≤ s^hs := Nat.pow_le_pow_left (by omega) hs
            have hm := mul_le_mul5 h1 h2 h3 h4 h5
            have heq : 85^e1 * 85^e2 * 85^e3' * 85^e4 * 85^hs =
                85^((e1 - 1) + (e2 - 1) + (e3' - 1) + (e4 - 1) + (hs - 1)) * (85 * 85 * 85 * 85 * 85) := by
              repeat rw [← pow_add]
              rw [show e1 + e2 + e3' + e4 + hs =
                ((e1 - 1) + (e2 - 1) + (e3' - 1) + (e4 - 1) + (hs - 1)) + 5 by omega]
              ring
            rw [← heq]; exact hm
          have hr : 85^3 * (85 * 85 * 85 * 85 * 85) ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs :=
            le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 85) hc)) hpow_ge
          have hbt : (81 * 25 * 23^2 * 61) * (85^3 * (85 * 85 * 85 * 85 * 85)) ≤
              81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
            simpa only [mul_assoc] using Nat.mul_le_mul hbase hr
          exact absurd (lt_of_le_of_lt hbt hmin_ge) (by norm_num)
        exact case1_of_mod2 (by omega) (by omega) (by omega) (by omega) (by omega) hmod_eq hsum_lt
      have he5_2 : e5 = 2 := by
        rcases he5_le4 with h | h
        · exact h
        · exfalso
          have h5_4 : 5^e5 = 625 := by rw [h]; norm_num
          have hge_one : ∀ a b c d e, 85 ≤ a → 89 ≤ b → 97 ≤ c → 101 ≤ d → 103 ≤ e →
              a^2 * b * c * d * e = p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs → False := by
            intro a b c d e ha hb hc hd he heqp
            have hr : 85^2 * 89 * 97 * 101 * 103 ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
              rw [← heqp]
              exact mul_le_mul5 (Nat.pow_le_pow_left ha 2) hb hc hd he
            have hb' : (81 * 625 * 23^2 * 61) * (85^2 * 89 * 97 * 101 * 103) ≤
                81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
              rw [h5_4, he23_2, he61_1, pow_one]
              have hleft : (81 * 625 * 23^2 * 61) * (85^2 * 89 * 97 * 101 * 103) ≤
                  (81 * 625 * 23^2 * 61) * (p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs) :=
                Nat.mul_le_mul_left _ hr
              have heqr : (81 * 625 * 23^2 * 61) * (p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs) =
                  81 * 625 * 23^2 * 61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by ring
              rwa [heqr] at hleft
            exact absurd (lt_of_le_of_lt hb' hmin_ge) (by norm_num)
          rcases hcase_1 with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
          · exact hge_one p1 p2 p3 p4 s (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [h1,h2,h3,h4,h5]; ring)
          · exact hge_one p2 p1 p3 p4 s (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [h1,h2,h3,h4,h5]; ring)
          · exact hge_one p3 p1 p2 p4 s (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [h1,h2,h3,h4,h5]; ring)
          · exact hge_one p4 p1 p2 p3 s (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [h1,h2,h3,h4,h5]; ring)
          · exact hge_one s p1 p2 p3 p4 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [h1,h2,h3,h4,h5]; ring)
      set b1 := 81 * 25 * 23^2 * 61 with hb1_def
      set sb1 := 121 * 31 * 553 * 62 with hsb1_def
      have hM_sig_eq : sig (2841075 * M) = sb1 * sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (p4^e4) := by
        have hMeq : 2841075 * M = 3^4 * (5^2 * (23^2 * (61 * (p1^e1 * (p2^e2 * (p3^e3' * p4^e4)))))) := by
          rw [hMdef, he5_2, he23_2, he61_1]; ring
        rw [hMeq]
        have cp3 : Nat.Coprime (p3^e3') (p4^e4) := cop_pow_ne P3 P4 (by omega)
        have cp2 : Nat.Coprime (p2^e2) (p3^e3' * p4^e4) :=
          (cop_pow_ne P2 P3 (by omega)).mul_right (cop_pow_ne P2 P4 (by omega))
        have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3' * p4^e4)) :=
          (cop_pow_ne P1 P2 (by omega)).mul_right
            ((cop_pow_ne P1 P3 (by omega)).mul_right (cop_pow_ne P1 P4 (by omega)))
        have c61 : Nat.Coprime 61 (p1^e1 * (p2^e2 * (p3^e3' * p4^e4))) :=
          (cop_1_pow_ne prime61 P1 (by omega)).mul_right
            ((cop_1_pow_ne prime61 P2 (by omega)).mul_right
              ((cop_1_pow_ne prime61 P3 (by omega)).mul_right
                (cop_1_pow_ne prime61 P4 (by omega))))
        have c23 : Nat.Coprime (23^2) (61 * (p1^e1 * (p2^e2 * (p3^e3' * p4^e4)))) :=
          ((Nat.coprime_primes prime23 prime61).mpr (by decide) |>.pow_left 2).mul_right
            ((cop_pow_ne prime23 P1 (by omega)).mul_right
              ((cop_pow_ne prime23 P2 (by omega)).mul_right
                ((cop_pow_ne prime23 P3 (by omega)).mul_right (cop_pow_ne prime23 P4 (by omega)))))
        have c5 : Nat.Coprime (5^2) (23^2 * (61 * (p1^e1 * (p2^e2 * (p3^e3' * p4^e4))))) :=
          (cop_pow_ne prime5 prime23 (by decide)).mul_right
            (((Nat.coprime_primes prime5 prime61).mpr (by decide) |>.pow_left 2).mul_right
              ((cop_pow_ne prime5 P1 (by omega)).mul_right
                ((cop_pow_ne prime5 P2 (by omega)).mul_right
                  ((cop_pow_ne prime5 P3 (by omega)).mul_right (cop_pow_ne prime5 P4 (by omega))))))
        have c3 : Nat.Coprime (3^4) (5^2 * (23^2 * (61 * (p1^e1 * (p2^e2 * (p3^e3' * p4^e4)))))) :=
          (cop_pow_ne prime3 prime5 (by decide)).mul_right
            ((cop_pow_ne prime3 prime23 (by decide)).mul_right
              (((Nat.coprime_primes prime3 prime61).mpr (by decide) |>.pow_left 4).mul_right
                ((cop_pow_ne prime3 P1 (by omega)).mul_right
                  ((cop_pow_ne prime3 P2 (by omega)).mul_right
                    ((cop_pow_ne prime3 P3 (by omega)).mul_right (cop_pow_ne prime3 P4 (by omega)))))))
        rw [sig_mul c3, sig_mul c5, sig_mul c23, sig_mul c61, sig_mul cp1, sig_mul cp2, sig_mul cp3,
            sig_3_4, sig_5_2, sig_23_2, sig_61_1, hsb1_def]
        ring
      have hM_val_eq : 2841075 * M = b1 * p1^e1 * p2^e2 * p3^e3' * p4^e4 := by
        rw [hMdef, he5_2, he23_2, he61_1, hb1_def]; ring
      rw [hM_sig_eq, hM_val_eq] at hdefm
      have h_amgm : ∀ q a b c, q.Prime → a.Prime → b.Prime → c.Prime →
          85 ≤ q → 85 ≤ s →
          b1 * q^2 * a * b * c * s < 10^21 →
          sb1 * (q * (q + 1)) * (a + 1) * (b + 1) * (c + 1) < 2 * (b1 * q^2 * a * b * c) → False :=
        fun _ _ _ _ => amgm_61
      rcases hcase_1 with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
      · rw [h1,h2,h3,h4] at hdefm; rw [h1,h2,h3,h4,h5] at hmin_ge; simp only [pow_one] at hdefm hmin_ge
        rw [sig_prime P2, sig_prime P3, sig_prime P4] at hdefm
        have g := sig_pow2_ge p1 P1
        have hlt' : b1 * p1^2 * p2 * p3 * p4 * s < 10^21 := by
          rw [he5_2, he23_2, he61_1, pow_one] at hmin_ge
          rwa [hb1_def]
        exact h_amgm p1 p2 p3 p4 P1 P2 P3 P4 (by omega) (by omega) hlt'
          (lt_of_le_of_lt (by
            have hm := Nat.mul_le_mul_right ((1+p2)*(1+p3)*(1+p4)) (Nat.mul_le_mul_left sb1 g)
            have hl : sb1 * (p1 * (p1 + 1)) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
                sb1 * (p1 * (p1 + 1)) * ((1 + p2) * (1 + p3) * (1 + p4)) := by ring
            have hr : sb1 * sig (p1^2) * ((1 + p2) * (1 + p3) * (1 + p4)) =
                sb1 * sig (p1^2) * (1 + p2) * (1 + p3) * (1 + p4) := by ring
            rw [hl, ← hr]; exact hm) hdefm)
      · rw [h1,h2,h3,h4] at hdefm; rw [h1,h2,h3,h4,h5] at hmin_ge; simp only [pow_one] at hdefm hmin_ge
        rw [sig_prime P1, sig_prime P3, sig_prime P4] at hdefm
        have g := sig_pow2_ge p2 P2
        have hlt' : b1 * p2^2 * p1 * p3 * p4 * s < 10^21 := by
          rw [he5_2, he23_2, he61_1, pow_one] at hmin_ge
          have heq' : b1 * p2^2 * p1 * p3 * p4 * s = 81 * 25 * 23^2 * 61 * p1 * p2^2 * p3 * p4 * s := by
            rw [hb1_def]; ring
          rwa [heq']
        exact h_amgm p2 p1 p3 p4 P2 P1 P3 P4 (by omega) (by omega) hlt'
          (by have hm := Nat.mul_le_mul_right ((1+p1)*(1+p3)*(1+p4)) (Nat.mul_le_mul_left sb1 g)
              have hdef2 : sb1 * sig (p2^2) * ((1 + p1) * (1 + p3) * (1 + p4)) <
                  2 * (b1 * p2^2 * p1 * p3 * p4) := by
                have hl : sb1 * sig (p2^2) * ((1 + p1) * (1 + p3) * (1 + p4)) =
                    sb1 * (1 + p1) * sig (p2^2) * (1 + p3) * (1 + p4) := by ring
                have hr : 2 * (b1 * p2^2 * p1 * p3 * p4) = 2 * (b1 * p1 * p2^2 * p3 * p4) := by ring
                rw [hl, hr]; exact hdefm
              have hl' : sb1 * (p2 * (p2 + 1)) * (p1 + 1) * (p3 + 1) * (p4 + 1) =
                  sb1 * (p2 * (p2 + 1)) * ((1 + p1) * (1 + p3) * (1 + p4)) := by ring
              rw [hl']; exact lt_of_le_of_lt hm hdef2)
      · rw [h1,h2,h3,h4] at hdefm; rw [h1,h2,h3,h4,h5] at hmin_ge; simp only [pow_one] at hdefm hmin_ge
        rw [sig_prime P1, sig_prime P2, sig_prime P4] at hdefm
        have g := sig_pow2_ge p3 P3
        have hlt' : b1 * p3^2 * p1 * p2 * p4 * s < 10^21 := by
          rw [he5_2, he23_2, he61_1, pow_one] at hmin_ge
          have heq' : b1 * p3^2 * p1 * p2 * p4 * s = 81 * 25 * 23^2 * 61 * p1 * p2 * p3^2 * p4 * s := by
            rw [hb1_def]; ring
          rwa [heq']
        exact h_amgm p3 p1 p2 p4 P3 P1 P2 P4 (by omega) (by omega) hlt'
          (by have hm := Nat.mul_le_mul_right ((1+p1)*(1+p2)*(1+p4)) (Nat.mul_le_mul_left sb1 g)
              have hdef2 : sb1 * sig (p3^2) * ((1 + p1) * (1 + p2) * (1 + p4)) <
                  2 * (b1 * p3^2 * p1 * p2 * p4) := by
                have hl : sb1 * sig (p3^2) * ((1 + p1) * (1 + p2) * (1 + p4)) =
                    sb1 * (1 + p1) * (1 + p2) * sig (p3^2) * (1 + p4) := by ring
                have hr : 2 * (b1 * p3^2 * p1 * p2 * p4) = 2 * (b1 * p1 * p2 * p3^2 * p4) := by ring
                rw [hl, hr]; exact hdefm
              have hl' : sb1 * (p3 * (p3 + 1)) * (p1 + 1) * (p2 + 1) * (p4 + 1) =
                  sb1 * (p3 * (p3 + 1)) * ((1 + p1) * (1 + p2) * (1 + p4)) := by ring
              rw [hl']; exact lt_of_le_of_lt hm hdef2)
      · rw [h1,h2,h3,h4] at hdefm; rw [h1,h2,h3,h4,h5] at hmin_ge; simp only [pow_one] at hdefm hmin_ge
        rw [sig_prime P1, sig_prime P2, sig_prime P3] at hdefm
        have g := sig_pow2_ge p4 P4
        have hlt' : b1 * p4^2 * p1 * p2 * p3 * s < 10^21 := by
          rw [he5_2, he23_2, he61_1, pow_one] at hmin_ge
          have heq' : b1 * p4^2 * p1 * p2 * p3 * s = 81 * 25 * 23^2 * 61 * p1 * p2 * p3 * p4^2 * s := by
            rw [hb1_def]; ring
          rwa [heq']
        exact h_amgm p4 p1 p2 p3 P4 P1 P2 P3 (by omega) (by omega) hlt'
          (by have hm := Nat.mul_le_mul_right ((1+p1)*(1+p2)*(1+p3)) (Nat.mul_le_mul_left sb1 g)
              have hdef2 : sb1 * sig (p4^2) * ((1 + p1) * (1 + p2) * (1 + p3)) <
                  2 * (b1 * p4^2 * p1 * p2 * p3) := by
                have hl : sb1 * sig (p4^2) * ((1 + p1) * (1 + p2) * (1 + p3)) =
                    sb1 * (1 + p1) * (1 + p2) * (1 + p3) * sig (p4^2) := by ring
                have hr : 2 * (b1 * p4^2 * p1 * p2 * p3) = 2 * (b1 * p1 * p2 * p3 * p4^2) := by ring
                rw [hl, hr]; exact hdefm
              have hl' : sb1 * (p4 * (p4 + 1)) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
                  sb1 * (p4 * (p4 + 1)) * ((1 + p1) * (1 + p2) * (1 + p3)) := by ring
              rw [hl']; exact lt_of_le_of_lt hm hdef2)
      · rw [h1,h2,h3,h4] at hdefm; rw [h1,h2,h3,h4,h5] at hmin_ge; simp only [pow_one] at hdefm hmin_ge
        rw [sig_prime P1, sig_prime P2, sig_prime P3, sig_prime P4] at hdefm
        have hprod_ub : p1 * p2 * p3 * p4 < 2119000000 := by
          have h1' : b1 * (85 * 85) * (p1 * p2 * p3 * p4) ≤ b1 * p1 * p2 * p3 * p4 * s^2 := by
            have : 85 * 85 ≤ s^2 := by
              rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
            calc b1 * (85 * 85) * (p1 * p2 * p3 * p4) ≤ b1 * s^2 * (p1 * p2 * p3 * p4) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
              _ = b1 * p1 * p2 * p3 * p4 * s^2 := by ring
          rw [he5_2, he23_2, he61_1, pow_one] at hmin_ge
          have h2' : b1 * (85 * 85) * (p1 * p2 * p3 * p4) < 10^21 := by
            have heq' : b1 * p1 * p2 * p3 * p4 * s^2 = 81 * 25 * 23^2 * 61 * p1 * p2 * p3 * p4 * s^2 := by
              rw [hb1_def]
            exact lt_of_le_of_lt (heq' ▸ h1') hmin_ge
          by_contra hc; push Not at hc
          have h3' : b1 * (85 * 85) * 2119000000 ≤ b1 * (85 * 85) * (p1 * p2 * p3 * p4) :=
            Nat.mul_le_mul_left _ hc
          have h4' : (10:ℕ)^21 ≤ b1 * (85 * 85) * 2119000000 := by rw [hb1_def]; norm_num
          exact absurd (lt_of_le_of_lt (le_trans h4' h3') h2') (lt_irrefl _)
        refine no_def_of_amgm4 (bval := b1) (sb := sb1) P1.pos P2.pos P3.pos P4.pos
          (by change 121 * 31 * 553 * 62 < 2 * (81 * 25 * 23^2 * 61); norm_num) ?_
          (by calc sb1 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
                  = sb1 * (1 + p1) * (1 + p2) * (1 + p3) * (1 + p4) := by ring
                _ < 2 * (b1 * p1 * p2 * p3 * p4) := hdefm
                _ = 2 * b1 * (p1 * p2 * p3 * p4) := by ring)
        have hstep : (2 * b1 - sb1) ^ 4 * (p1 * p2 * p3 * p4) ≤ (2 * b1 - sb1) ^ 4 * 2119000000 :=
          Nat.mul_le_mul_left _ hprod_ub.le
        have hnum : (2 * b1 - sb1) ^ 4 * 2119000000 ≤ 256 * sb1 ^ 4 := by
          change (2 * (81 * 25 * 23^2 * 61) - 121 * 31 * 553 * 62)^4 * 2119000000 ≤
            256 * (121 * 31 * 553 * 62)^4
          norm_num
        exact le_trans hstep hnum
    · -- E = 7: impossible by parity (2 | sig n)
      have h2_dvd : 2 ∣ sig (2841075 * M * s^hs) := by
        rw [hsig_fac]
        have hex_odd : Odd e5 ∨ Odd e23 ∨ Odd e61 ∨ Odd e1 ∨ Odd e2 ∨ Odd e3' ∨ Odd e4 ∨ Odd hs := by
          by_contra hc; push Not at hc
          have ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hc
          have ev_ge : ∀ {x : ℕ}, 1 ≤ x → ¬ Odd x → 2 ≤ x := by
            intro x hx hno
            have : x % 2 = 0 := by rw [Nat.odd_iff] at hno; omega
            omega
          have hb := mul_le_mul9 (le_refl 81)
            (Nat.pow_le_pow_right (by decide : 0 < 5) (ev_ge (by omega) h1))
            (Nat.pow_le_pow_right (by decide : 0 < 23) (ev_ge (by omega) h2))
            (Nat.pow_le_pow_right (by decide : 0 < 61) (ev_ge (by omega) h3))
            (le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos (ev_ge (by omega) h4)))
            (le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos (ev_ge (by omega) h5)))
            (le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos (ev_ge (by omega) h6)))
            (le_trans (Nat.pow_le_pow_left hp4g 2) (Nat.pow_le_pow_right P4.pos (ev_ge (by omega) h7)))
            (le_trans (Nat.pow_le_pow_left hsg 2) (Nat.pow_le_pow_right Sp.pos (ev_ge (by omega) h8)))
          have hlt' : 81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs < 10^21 := by
            have h : 81 * 5^e5 * 23^e23 * 61^e61 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs = 2841075 * M * s^hs := by
              rw [hprod_eq]; ring
            rw [h]; exact hlt
          exact absurd (lt_of_le_of_lt hb hlt') (by norm_num)
        rcases hex_odd with h|h|h|h|h|h|h|h
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp prime5 (by decide) h) _) _) _) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp prime23 (by decide) h) _) _) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp prime61 (by decide) h) _) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P1 oP1 h) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P2 oP2 h) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P3 oP3 h) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P4 oP4 h) _) _
        · exact dvd_mul_of_dvd_right (dvd_sig_of_odd_exp Sp oS h) _
      rcases h2_dvd with ⟨k, hk⟩
      have hpar : (2 * (2841075 * M * s^hs) + 7) % 2 = 0 := by rw [heq, hk]; omega
      omega
    · apply h11_ndvd_n
      rcases h11_dvd_sig with ⟨k, hk⟩
      rw [← heq] at hk
      have h1 : 11 ∣ 2 * (2841075 * M * s^hs) := ⟨k - 1, by omega⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 11 2) h1)
    · apply h11_ndvd_n
      rcases h11_dvd_sig with ⟨k, hk⟩
      rw [← heq] at hk
      have h1 : 11 ∣ 2 * (2841075 * M * s^hs) := ⟨k - 2, by omega⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 11 2) h1)
  · exact small_hits0 E hE0 hE1 hE

/- Branch 2: (3,4,true),(5,2,false),(23,1,false),(47,1,false), next=103, rem=5 -/

private lemma close_47 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,4,true),(5,2,false),(23,1,false),(47,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 103) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ n hlt hw hdef
  have hxs_len : xs.length = 4 := by simpa using hxs.length_eq.symm
  rcases xs with _ | ⟨⟨q0, e3⟩, _ | ⟨⟨q1, e5⟩, _ | ⟨⟨q2, e23⟩, _ | ⟨⟨q3, e47⟩, _ | _⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at hxs_len
  all_goals try omega
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff] at hxs
  rcases hxs with ⟨⟨_, hq0, _, he3_eq⟩, ⟨_, hq1, he5, _⟩, ⟨_, hq2, he23, _⟩, ⟨_, hq3, he47, _⟩, _⟩
  subst hq0; subst hq1; subst hq2; subst hq3
  have he3 : e3 = 4 := (he3_eq trivial).symm
  subst he3
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3'⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨s, hs⟩, _ | _⟩⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at hlen
  all_goals try omega
  dsimp only [List.foldr] at hys
  obtain ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
          hp4_lo, _, P4, oP4, he4, hs_lo, _, Sp, oS, hhs, _⟩ := hys
  have en : n = 2189025 * (5^(e5-2) * 23^(e23-1) * 47^(e47-1) * p1^e1 * p2^e2 * p3^e3' * p4^e4) * s^hs := by
    change ((List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      [(3,4),(5,e5),(23,e23),(47,e47),(p1,e1),(p2,e2),(p3,e3'),(p4,e4),(s,hs)]).prod) = _
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    have h5e : 5^e5 = 25 * 5^(e5-2) := by
      have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
      rw [show 2+(e5-2) = e5 by omega] at this; omega
    have h23e : 23^e23 = 23 * 23^(e23-1) := by
      have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
      rw [show 1+(e23-1) = e23 by omega] at this; omega
    have h47e : 47^e47 = 47 * 47^(e47-1) := by
      have : 47^1 * 47^(e47-1) = 47^(1+(e47-1)) := (pow_add 47 1 (e47-1)).symm
      rw [show 1+(e47-1) = e47 by omega] at this; omega
    rw [h5e, h23e, h47e]; ring
  rw [en] at hlt hw hdef
  have hp1g : 103 ≤ p1 := next_prime_ge 103 103 (by decide) P1 hp1_lo
  have hp2g : 107 ≤ p2 := next_prime_ge 105 107 (by decide) P2 (by omega)
  have hp3g : 109 ≤ p3 := next_prime_ge 109 109 (by decide) P3 (by omega)
  have hp4g : 113 ≤ p4 := next_prime_ge 111 113 (by decide) P4 (by omega)
  have hsg : 127 ≤ s := next_prime_ge 115 127 (by decide) Sp (by omega)
  set M := 5^(e5-2) * 23^(e23-1) * 47^(e47-1) * p1^e1 * p2^e2 * p3^e3' * p4^e4 with hMdef
  have ha1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 47^(e47-1) :=
    Nat.mul_pos (Nat.mul_pos (one_le_pow_nat 5 _ (by decide)) (one_le_pow_nat 23 _ (by decide)))
      (one_le_pow_nat 47 _ (by decide))
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha1
      (Nat.pow_pos P1.pos)) (Nat.pow_pos P2.pos)) (Nat.pow_pos P3.pos)) (Nat.pow_pos P4.pos)
  have hp4_ub : p4 ≤ 47379 := by
    by_contra hc; push Not at hc
    have hMge : p1 * p2 * p3 * p4 ≤ M := by
      rw [hMdef]
      calc p1 * p2 * p3 * p4 = 1 * p1 * p2 * p3 * p4 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1) * 47^(e47-1)) * p1^e1 * p2^e2 * p3^e3' * p4^e4 :=
          mul_le_mul5 ha1 (Nat.le_self_pow (by omega) p1) (Nat.le_self_pow (by omega) p2)
            (Nat.le_self_pow (by omega) p3) (Nat.le_self_pow (by omega) p4)
    have h1 : 2189025 * (p1 * p2 * p3 * p4) * s ≤ 2189025 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have h2 : 2189025 * (103 * 107 * 109 * 47380) * 47382 ≤ 2189025 * (p1 * p2 * p3 * p4) * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (mul_le_mul4 hp1g hp2g hp3g (by omega))) (by omega)
    have h3 : (10:ℕ)^21 ≤ 2189025 * (103 * 107 * 109 * 47380) * 47382 := by norm_num
    omega
  have hMbd : bounded 47379 M := by
    rw [hMdef]
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact bound_pwr prime5 (by norm_num) _
    · exact bound_pwr prime23 (by norm_num) _
    · exact bound_pwr prime47 (by norm_num) _
    · exact bound_pwr P1 (by omega) _
    · exact bound_pwr P2 (by omega) _
    · exact bound_pwr P3 (by omega) _
    · exact bound_pwr P4 hp4_ub _
  have hcopBM : Nat.Coprime (2189025 * M) s := by
    have cB : Nat.Coprime 2189025 s := by
      rw [show (2189025 : ℕ) = 3^4 * (5^2 * (23^1 * 47^1)) by norm_num]
      exact (cop_pow_ne1 prime3 Sp (by omega)).mul_left
        ((cop_pow_ne1 prime5 Sp (by omega)).mul_left
          ((cop_pow_ne1 prime23 Sp (by omega)).mul_left (cop_pow_ne1 prime47 Sp (by omega))))
    rw [hMdef]
    have c5 : Nat.Coprime (5^(e5-2)) s := cop_pow_ne1 prime5 Sp (by omega)
    have c23 : Nat.Coprime (23^(e23-1)) s := cop_pow_ne1 prime23 Sp (by omega)
    have c47 : Nat.Coprime (47^(e47-1)) s := cop_pow_ne1 prime47 Sp (by omega)
    have cp1 : Nat.Coprime (p1^e1) s := cop_pow_ne1 P1 Sp (by omega)
    have cp2 : Nat.Coprime (p2^e2) s := cop_pow_ne1 P2 Sp (by omega)
    have cp3 : Nat.Coprime (p3^e3') s := cop_pow_ne1 P3 Sp (by omega)
    have cp4 : Nat.Coprime (p4^e4) s := cop_pow_ne1 P4 Sp (by omega)
    exact cB.mul_left ((((((c5.mul_left c23).mul_left c47).mul_left cp1).mul_left cp2).mul_left cp3).mul_left cp4)
  have hoddBM : Odd (2189025 * M) := by
    rw [hMdef]
    exact (by decide : Odd 2189025).mul
      (((((((by decide : Odd 5).pow.mul (by decide : Odd 23).pow).mul (by decide : Odd 47).pow).mul
        oP1.pow).mul oP2.pow).mul oP3.pow).mul oP4.pow)
  have hbig : (s + 2) * 23 ≤ 2132127 * M := by
    by_contra hc; push Not at hc
    have hMge : 103 * 107 * 109 * 113 ≤ M := by
      rw [hMdef]
      calc 103 * 107 * 109 * 113 = 1 * 103 * 107 * 109 * 113 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1) * 47^(e47-1)) * p1^e1 * p2^e2 * p3^e3' * p4^e4 :=
          mul_le_mul5 ha1 (le_trans hp1g (Nat.le_self_pow (by omega) p1))
            (le_trans hp2g (Nat.le_self_pow (by omega) p2))
            (le_trans hp3g (Nat.le_self_pow (by omega) p3))
            (le_trans hp4g (Nat.le_self_pow (by omega) p4))
    have hS : 2132127 * M < 23 * s + 46 := by omega
    have hs1 : 2132127 * (103 * 107 * 109 * 113) < 23 * s + 46 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hMge) hS
    have hmin : 2189025 * (103 * 107 * 109 * 113) * s ≤ 2189025 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have hfinal : 2189025 * (103 * 107 * 109 * 113) * 10000000000000 ≤
        2189025 * (103 * 107 * 109 * 113) * s := Nat.mul_le_mul_left _ (by omega)
    have h10 : (10:ℕ)^21 ≤ 2189025 * (103 * 107 * 109 * 113) * 10000000000000 := by norm_num
    omega
  refine concludeTopGen' (B:=2189025) (K:=45) (L:=23) (S:=2132127) (M:=M) (s:=s) (h:=hs)
    Sp hcopBM hhs (by omega) hMpos hoddBM (by norm_num)
    (by rw [sig_B47]) (by norm_num) (by norm_num) hbig
    (fun z hz ic => extendChain ic hz (by norm_num) _ ch_47 hMbd hMpos)
    start0 sb0_47 init0 (by norm_num [start0, wt]) ?_ hw hdef
  intro E hE0 hE1 heq hdefm
  by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
  · exfalso
    have hprod_eq : 2189025 * M * s^hs =
        3^4 * (5^e5 * (23^e23 * (47^e47 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs))))))) := by
      rw [hMdef]
      have h5e : 5^e5 = 25 * 5^(e5-2) := by
        have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
        rw [show 2+(e5-2) = e5 by omega] at this; omega
      have h23e : 23^e23 = 23 * 23^(e23-1) := by
        have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
        rw [show 1+(e23-1) = e23 by omega] at this; omega
      have h47e : 47^e47 = 47 * 47^(e47-1) := by
        have : 47^1 * 47^(e47-1) = 47^(1+(e47-1)) := (pow_add 47 1 (e47-1)).symm
        rw [show 1+(e47-1) = e47 by omega] at this; omega
      rw [h5e, h23e, h47e]; ring
    have hsig_fac : sig (2189025 * M * s^hs) =
        sig (3^4) * sig (5^e5) * sig (23^e23) * sig (47^e47) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (p4^e4) * sig (s^hs) := by
      rw [hprod_eq]
      have cp4x : Nat.Coprime (p4^e4) (s^hs) := cop_pow_ne P4 Sp (by omega)
      have cp3x : Nat.Coprime (p3^e3') (p4^e4 * s^hs) :=
        (cop_pow_ne P3 P4 (by omega)).mul_right (cop_pow_ne P3 Sp (by omega))
      have cp2x : Nat.Coprime (p2^e2) (p3^e3' * (p4^e4 * s^hs)) :=
        (cop_pow_ne P2 P3 (by omega)).mul_right
          ((cop_pow_ne P2 P4 (by omega)).mul_right (cop_pow_ne P2 Sp (by omega)))
      have cp1x : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3' * (p4^e4 * s^hs))) :=
        (cop_pow_ne P1 P2 (by omega)).mul_right
          ((cop_pow_ne P1 P3 (by omega)).mul_right
            ((cop_pow_ne P1 P4 (by omega)).mul_right (cop_pow_ne P1 Sp (by omega))))
      have c47x : Nat.Coprime (47^e47) (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs)))) :=
        (cop_pow_ne prime47 P1 (by omega)).mul_right
          ((cop_pow_ne prime47 P2 (by omega)).mul_right
            ((cop_pow_ne prime47 P3 (by omega)).mul_right
              ((cop_pow_ne prime47 P4 (by omega)).mul_right (cop_pow_ne prime47 Sp (by omega)))))
      have c23x : Nat.Coprime (23^e23) (47^e47 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs))))) :=
        (cop_pow_ne prime23 prime47 (by decide)).mul_right
          ((cop_pow_ne prime23 P1 (by omega)).mul_right
            ((cop_pow_ne prime23 P2 (by omega)).mul_right
              ((cop_pow_ne prime23 P3 (by omega)).mul_right
                ((cop_pow_ne prime23 P4 (by omega)).mul_right (cop_pow_ne prime23 Sp (by omega))))))
      have c5x : Nat.Coprime (5^e5) (23^e23 * (47^e47 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs)))))) :=
        (cop_pow_ne prime5 prime23 (by decide)).mul_right
          ((cop_pow_ne prime5 prime47 (by decide)).mul_right
            ((cop_pow_ne prime5 P1 (by omega)).mul_right
              ((cop_pow_ne prime5 P2 (by omega)).mul_right
                ((cop_pow_ne prime5 P3 (by omega)).mul_right
                  ((cop_pow_ne prime5 P4 (by omega)).mul_right (cop_pow_ne prime5 Sp (by omega)))))))
      have c3x : Nat.Coprime (3^4) (5^e5 * (23^e23 * (47^e47 * (p1^e1 * (p2^e2 * (p3^e3' * (p4^e4 * s^hs))))))) :=
        (cop_pow_ne prime3 prime5 (by decide)).mul_right
          ((cop_pow_ne prime3 prime23 (by decide)).mul_right
            ((cop_pow_ne prime3 prime47 (by decide)).mul_right
              ((cop_pow_ne prime3 P1 (by omega)).mul_right
                ((cop_pow_ne prime3 P2 (by omega)).mul_right
                  ((cop_pow_ne prime3 P3 (by omega)).mul_right
                    ((cop_pow_ne prime3 P4 (by omega)).mul_right (cop_pow_ne prime3 Sp (by omega))))))))
      rw [sig_mul c3x, sig_mul c5x, sig_mul c23x, sig_mul c47x, sig_mul cp1x,
          sig_mul cp2x, sig_mul cp3x, sig_mul cp4x]
      ring
    have h11_dvd_sig : 11 ∣ sig (2189025 * M * s^hs) := by
      rw [hsig_fac, sig_3_4]
      exact ⟨11 * sig (5^e5) * sig (23^e23) * sig (47^e47) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (p4^e4) * sig (s^hs), by ring⟩
    have h11_ndvd_n : ¬ 11 ∣ (2189025 * M * s^hs) := by
      rw [hprod_eq]
      exact not_11_dvd_mul (not_11_dvd_pow prime3 (by decide))
        (not_11_dvd_mul (not_11_dvd_pow prime5 (by decide))
          (not_11_dvd_mul (not_11_dvd_pow prime23 (by decide))
            (not_11_dvd_mul (not_11_dvd_pow prime47 (by decide))
              (not_11_dvd_mul (not_11_dvd_pow P1 (by omega))
                (not_11_dvd_mul (not_11_dvd_pow P2 (by omega))
                  (not_11_dvd_mul (not_11_dvd_pow P3 (by omega))
                    (not_11_dvd_mul (not_11_dvd_pow P4 (by omega))
                      (not_11_dvd_pow Sp (by omega)))))))))
    rcases hE with rfl | rfl | rfl | rfl
    · -- E = 2
      have h3_ndvd : ¬ 3 ∣ sig (2189025 * M * s^hs) := by
        intro h3
        rcases h3 with ⟨k, hk⟩
        have : 2189025 * M * s^hs = 3 * (729675 * M * s^hs) := by ring
        omega
      have h3_5 : ¬ 3 ∣ sig (5^e5) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _) _) _)
      have h3_23 : ¬ 3 ∣ sig (23^e23) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _) _)
      have h3_47 : ¬ 3 ∣ sig (47^e47) := fun h => h3_ndvd (by
        rw [hsig_fac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _)
      have he5_ev : e5 % 2 = 0 := (not_dvd_sig_of_mod3 prime5 h3_5).1 (by decide)
      have he23_ev : e23 % 2 = 0 := (not_dvd_sig_of_mod3 prime23 h3_23).1 (by decide)
      have he47_ev : e47 % 2 = 0 := (not_dvd_sig_of_mod3 prime47 h3_47).1 (by decide)
      have hmin_ge : 81 * 5^e5 * 23^e23 * 47^e47 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs < 10^21 := by
        have h : 81 * 5^e5 * 23^e23 * 47^e47 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs = 2189025 * M * s^hs := by
          rw [hprod_eq]; ring
        rw [h]; exact hlt
      have h5_25 : 25 ≤ 5^e5 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 5) he5
      have h23_2 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by decide : 0 < 23) (by omega)
      have h47_2 : 47^2 ≤ 47^e47 := Nat.pow_le_pow_right (by decide : 0 < 47) (by omega)
      have hp1_e : 103 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
      have hp2_e : 107 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
      have hp3_e : 109 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
      have hp4_e : 113 ≤ p4^e4 := le_trans hp4g (Nat.le_self_pow (by omega) p4)
      have hs_e : 127 ≤ s^hs := le_trans hsg (Nat.le_self_pow (by omega) s)
      have he5_2 : e5 = 2 := by
        by_contra hc
        have hb := mul_le_mul9 (le_refl 81) (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 4 ≤ e5))
          h23_2 h47_2 hp1_e hp2_e hp3_e hp4_e hs_e
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have he23_2 : e23 = 2 := by
        by_contra hc
        have hb := mul_le_mul9 (le_refl 81) h5_25 (Nat.pow_le_pow_right (by decide : 0 < 23) (by omega : 4 ≤ e23))
          h47_2 hp1_e hp2_e hp3_e hp4_e hs_e
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have he47_2 : e47 = 2 := by
        by_contra hc
        have hb := mul_le_mul9 (le_refl 81) h5_25 h23_2 (Nat.pow_le_pow_right (by decide : 0 < 47) (by omega : 4 ≤ e47))
          hp1_e hp2_e hp3_e hp4_e hs_e
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have no_e2 : ∀ q e a b c d, 103 ≤ q → 2 ≤ e →
          q^e * a * b * c * d = p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs →
          103 * 107 * 109 * 113 ≤ a * b * c * d → False := by
        intro q e a b c d hq he2 heqp hab
        have hq2 : 103^2 ≤ q^e := le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) he2)
        have hr : 103^2 * (103 * 107 * 109 * 113) ≤ p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
          rw [← heqp]
          have : q^e * (a * b * c * d) = q^e * a * b * c * d := by ring
          rw [← this]; exact Nat.mul_le_mul hq2 hab
        have hb : (81 * 25 * 23^2 * 47^2) * (103^2 * (103 * 107 * 109 * 113)) ≤
            81 * 5^e5 * 23^e23 * 47^e47 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs := by
          rw [he5_2, he23_2, he47_2]
          have := Nat.mul_le_mul_left (81 * 25 * 23^2 * 47^2) hr; linarith
        exact absurd (lt_of_le_of_lt hb hmin_ge) (by norm_num)
      have h1_1 : e1 = 1 := by
        by_contra hc
        exact no_e2 p1 e1 (p2^e2) (p3^e3') (p4^e4) (s^hs) hp1g (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have h1_2 : e2 = 1 := by
        by_contra hc
        exact no_e2 p2 e2 (p1^e1) (p3^e3') (p4^e4) (s^hs) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have h1_3 : e3' = 1 := by
        by_contra hc
        exact no_e2 p3 e3' (p1^e1) (p2^e2) (p4^e4) (s^hs) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      have h1_4 : e4 = 1 := by
        by_contra hc
        exact no_e2 p4 e4 (p1^e1) (p2^e2) (p3^e3') (s^hs) (by omega) (by omega) (by ring)
          (mul_le_mul4 (by omega) (by omega) (by omega) (by omega))
      set b2 := 81 * 25 * 23^2 * 47^2 with hb2_def
      set sb2 := 121 * 31 * 553 * 2257 with hsb2_def
      have hM_sig_eq : sig (2189025 * M) = sb2 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
        have hMeq : 2189025 * M = 3^4 * (5^2 * (23^2 * (47^2 * (p1 * (p2 * (p3 * p4)))))) := by
          rw [hMdef, he5_2, he23_2, he47_2, h1_1, h1_2, h1_3, h1_4]; ring
        rw [hMeq]
        have cp3 : Nat.Coprime p3 p4 := (Nat.coprime_primes P3 P4).mpr (by omega)
        have cp2 : Nat.Coprime p2 (p3 * p4) :=
          ((Nat.coprime_primes P2 P3).mpr (by omega)).mul_right ((Nat.coprime_primes P2 P4).mpr (by omega))
        have cp1 : Nat.Coprime p1 (p2 * (p3 * p4)) :=
          ((Nat.coprime_primes P1 P2).mpr (by omega)).mul_right
            (((Nat.coprime_primes P1 P3).mpr (by omega)).mul_right ((Nat.coprime_primes P1 P4).mpr (by omega)))
        have c47 : Nat.Coprime (47^2) (p1 * (p2 * (p3 * p4))) :=
          (cop_pow_ne1 prime47 P1 (by omega)).mul_right
            ((cop_pow_ne1 prime47 P2 (by omega)).mul_right
              ((cop_pow_ne1 prime47 P3 (by omega)).mul_right
                (cop_pow_ne1 prime47 P4 (by omega))))
        have c23 : Nat.Coprime (23^2) (47^2 * (p1 * (p2 * (p3 * p4)))) :=
          (cop_pow_ne prime23 prime47 (by decide)).mul_right
            ((cop_pow_ne1 prime23 P1 (by omega)).mul_right
              ((cop_pow_ne1 prime23 P2 (by omega)).mul_right
                ((cop_pow_ne1 prime23 P3 (by omega)).mul_right
                  (cop_pow_ne1 prime23 P4 (by omega)))))
        have c5 : Nat.Coprime (5^2) (23^2 * (47^2 * (p1 * (p2 * (p3 * p4))))) :=
          (cop_pow_ne prime5 prime23 (by decide)).mul_right
            ((cop_pow_ne prime5 prime47 (by decide)).mul_right
              ((cop_pow_ne1 prime5 P1 (by omega)).mul_right
                ((cop_pow_ne1 prime5 P2 (by omega)).mul_right
                  ((cop_pow_ne1 prime5 P3 (by omega)).mul_right
                    (cop_pow_ne1 prime5 P4 (by omega))))))
        have c3 : Nat.Coprime (3^4) (5^2 * (23^2 * (47^2 * (p1 * (p2 * (p3 * p4)))))) :=
          (cop_pow_ne prime3 prime5 (by decide)).mul_right
            ((cop_pow_ne prime3 prime23 (by decide)).mul_right
              ((cop_pow_ne prime3 prime47 (by decide)).mul_right
                ((cop_pow_ne1 prime3 P1 (by omega)).mul_right
                  ((cop_pow_ne1 prime3 P2 (by omega)).mul_right
                    ((cop_pow_ne1 prime3 P3 (by omega)).mul_right
                      (cop_pow_ne1 prime3 P4 (by omega)))))))
        rw [sig_mul c3, sig_mul c5, sig_mul c23, sig_mul c47, sig_mul cp1, sig_mul cp2, sig_mul cp3,
            sig_3_4, sig_5_2, sig_23_2, sig_47_2,
            sig_prime P1, sig_prime P2, sig_prime P3, sig_prime P4, hsb2_def]
        ring
      have hM_val_eq : 2189025 * M = b2 * p1 * p2 * p3 * p4 := by
        rw [hMdef, he5_2, he23_2, he47_2, h1_1, h1_2, h1_3, h1_4, hb2_def]; ring
      rw [hM_sig_eq, hM_val_eq] at hdefm
      have hprod_ub : p1 * p2 * p3 * p4 < 4103000000 := by
        rw [he5_2, he23_2, he47_2, h1_1, h1_2, h1_3, h1_4] at hmin_ge
        simp only [pow_one] at hmin_ge
        have h1' : b2 * 103 * (p1 * p2 * p3 * p4) ≤ b2 * p1 * p2 * p3 * p4 * s^hs := by
          have hs103 : 103 ≤ s^hs := le_trans (by omega : 103 ≤ s) (Nat.le_self_pow (by omega) s)
          calc b2 * 103 * (p1 * p2 * p3 * p4) ≤ b2 * s^hs * (p1 * p2 * p3 * p4) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs103)
            _ = b2 * p1 * p2 * p3 * p4 * s^hs := by ring
        have h2' : b2 * 103 * (p1 * p2 * p3 * p4) < 10^21 := by
          rw [hb2_def] at h1' ⊢; linarith
        rw [hb2_def] at h2'; omega
      refine no_def_of_amgm4 (bval := b2) (sb := sb2) P1.pos P2.pos P3.pos P4.pos
        (by rw [hb2_def, hsb2_def]; norm_num) ?_
        (by calc sb2 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
                = sb2 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by ring
              _ < 2 * (b2 * p1 * p2 * p3 * p4) := hdefm
              _ = 2 * b2 * (p1 * p2 * p3 * p4) := by ring)
      rw [hb2_def, hsb2_def]
      have : (2 * 2366336025 - 4681701871) ^ 4 * (p1 * p2 * p3 * p4) ≤
          (2 * 2366336025 - 4681701871) ^ 4 * 4103000000 := Nat.mul_le_mul_left _ hprod_ub.le
      norm_num at this ⊢; omega
    · -- E = 7: impossible by parity (2 | sig n)
      have h2_dvd : 2 ∣ sig (2189025 * M * s^hs) := by
        rw [hsig_fac]
        have hex_odd : Odd e5 ∨ Odd e23 ∨ Odd e47 ∨ Odd e1 ∨ Odd e2 ∨ Odd e3' ∨ Odd e4 ∨ Odd hs := by
          by_contra hc; push Not at hc
          have ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hc
          have ev_ge : ∀ {x : ℕ}, 1 ≤ x → ¬ Odd x → 2 ≤ x := by
            intro x hx hno
            have : x % 2 = 0 := by rw [Nat.odd_iff] at hno; omega
            omega
          have hb := mul_le_mul9 (le_refl 81)
            (Nat.pow_le_pow_right (by decide : 0 < 5) (ev_ge (by omega) h1))
            (Nat.pow_le_pow_right (by decide : 0 < 23) (ev_ge (by omega) h2))
            (Nat.pow_le_pow_right (by decide : 0 < 47) (ev_ge (by omega) h3))
            (le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos (ev_ge (by omega) h4)))
            (le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos (ev_ge (by omega) h5)))
            (le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos (ev_ge (by omega) h6)))
            (le_trans (Nat.pow_le_pow_left hp4g 2) (Nat.pow_le_pow_right P4.pos (ev_ge (by omega) h7)))
            (le_trans (Nat.pow_le_pow_left hsg 2) (Nat.pow_le_pow_right Sp.pos (ev_ge (by omega) h8)))
          have hlt' : 81 * 5^e5 * 23^e23 * 47^e47 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs < 10^21 := by
            have h : 81 * 5^e5 * 23^e23 * 47^e47 * p1^e1 * p2^e2 * p3^e3' * p4^e4 * s^hs = 2189025 * M * s^hs := by
              rw [hprod_eq]; ring
            rw [h]; exact hlt
          exact absurd (lt_of_le_of_lt hb hlt') (by norm_num)
        rcases hex_odd with h|h|h|h|h|h|h|h
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp prime5 (by decide) h) _) _) _) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp prime23 (by decide) h) _) _) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp prime47 (by decide) h) _) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P1 oP1 h) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P2 oP2 h) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P3 oP3 h) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P4 oP4 h) _) _
        · exact dvd_mul_of_dvd_right (dvd_sig_of_odd_exp Sp oS h) _
      rcases h2_dvd with ⟨k, hk⟩
      have hpar : (2 * (2189025 * M * s^hs) + 7) % 2 = 0 := by rw [heq, hk]; omega
      omega
    · apply h11_ndvd_n
      rcases h11_dvd_sig with ⟨k, hk⟩
      rw [← heq] at hk
      have h1 : 11 ∣ 2 * (2189025 * M * s^hs) := ⟨k - 1, by omega⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 11 2) h1)
    · apply h11_ndvd_n
      rcases h11_dvd_sig with ⟨k, hk⟩
      rw [← heq] at hk
      have h1 : 11 ∣ 2 * (2189025 * M * s^hs) := ⟨k - 2, by omega⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 11 2) h1)
  · exact small_hits0 E hE0 hE1 hE

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H4_R1_H1_R1.H4 := ⟨close_61, close_47⟩
