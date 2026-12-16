import OMAStatements.S_oeis_a259260

namespace WalkInc
structure Walk where
  w : ℕ → ℕ
  inj : Function.Injective w
  start : w 0 = 0
  passed : ∀ i y k, w i + y + 1 = k^2 → y < w (i+1) → ∃ j ≤ i, w j = y

lemma factor_bound {d : ℕ} (hd : d ≠ 0) (e : ℕ) : (e+1)^d ≤ d^d * 2^e := by
  let q := e/d
  have h1 : e+1 ≤ d*(q+1) := by
    have hr := Nat.mod_lt e (by omega : 0 < d)
    have he := Nat.mod_add_div e d
    dsimp only [q]; nlinarith
  have h2 : q+1 ≤ 2^q := Nat.lt_two_pow_self
  calc (e+1)^d ≤ (d*(2^q))^d := Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ h2)) _
       _ = d^d * 2^(q*d) := by rw [mul_pow, pow_mul]
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e d))
lemma divisor_power (d : ℕ) : ∃ C, ∀ n : ℕ, n ≠ 0 → n.divisors.card^d ≤ C*n := by
  by_cases hd : d=0
  · subst d; exact ⟨1,fun n hn => by simp; omega⟩
  let K := 2^d
  let C := d^d
  have hC : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  use C^K
  intro n hn
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  let S := n.primeFactors
  have h (p : ℕ) (hp : p ∈ S) : (n.factorization p+1)^d ≤ (if p < K then C else 1)*p^(n.factorization p) := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (factor_bound hd _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
    · simp only [one_mul]
      let e := n.factorization p
      have he : e+1 ≤ 2^e := Nat.lt_two_pow_self
      calc (e+1)^d ≤ (2^e)^d := Nat.pow_le_pow_left he _
           _ = K^e := by rw [← pow_mul, mul_comm, pow_mul]
           _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hb : (∏ p ∈ S, if p < K then C else 1) ≤ C^K := by
    rw [← Finset.prod_filter]; simp only [Finset.prod_const]
    apply Nat.pow_le_pow_right (by omega)
    apply le_trans (Finset.card_le_card (t := Finset.range K) ?_) (by simp)
    exact fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hp : ∏ p ∈ S, p^(n.factorization p) = n := by simpa [S,Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hprod := Finset.prod_le_prod' h
  rw [Finset.prod_mul_distrib,hp] at hprod
  exact hprod.trans (Nat.mul_le_mul_right _ hb)
lemma union_lower {S : Finset ℕ} {T : ℕ → Finset ℕ} {U : Finset ℕ} {k r D : ℕ}
    (hk : k ≤ S.card) (h : ∀ x ∈ S, r ≤ (T x).card ∧ T x ⊆ U)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((T x) ∩ (T y)).card ≤ D) : k*r ≤ U.card + k^2*D := by
  obtain ⟨Q,hQS,hQ⟩ := Finset.exists_subset_card_eq hk
  have aux (P : Finset ℕ) (hs : P ⊆ S) : P.card*r ≤ (P.biUnion T).card + P.card^2*D := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert x P hx ih =>
      have hxs := hs (Finset.mem_insert_self x P)
      have hps : P ⊆ S := fun y hy => hs (Finset.mem_insert_of_mem hy)
      have hi := ih hps
      have he : T x ∩ P.biUnion T = P.biUnion (fun y => T x ∩ T y) := by ext z; simp; aesop
      have hb : (T x ∩ P.biUnion T).card ≤ P.card*D := by
        rw [he]; refine Finset.card_biUnion_le.trans ?_
        calc ∑ y ∈ P, (T x ∩ T y).card ≤ ∑ _y ∈ P,D := Finset.sum_le_sum fun y hy => hp _ hxs _ (hps hy) (by rintro rfl; contradiction)
             _ = _ := by simp
      have hu := Finset.card_union_add_card_inter (T x) (P.biUnion T)
      rw [Finset.card_insert_of_notMem hx, Finset.biUnion_insert]; nlinarith [(h x hxs).1]
  have hsub : Q.biUnion T ⊆ U := by intro z hz; obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz; exact (h x (hQS hx)).2 hz
  have hcard := Finset.card_le_card hsub
  have := aux Q hQS
  rw [hQ] at this; omega
lemma overlap {a b : ℕ} (hab : a < b) {T : Finset ℕ} (h : ∀ z ∈ T, (∃ k : ℕ, z+a+1 = k^2) ∧ ∃ k : ℕ, z+b+1 = k^2) : T.card ≤ (b-a).divisors.card := by
  let p z := Nat.sqrt (z+a+1)
  let q z := Nat.sqrt (z+b+1)
  have pq {z : ℕ} (hz : z ∈ T) : (p z)^2 = z+a+1 ∧ (q z)^2=z+b+1 := by
    obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := h z hz; simp [p,q,hk,hl]
  have key {z : ℕ} (hz : z ∈ T) : (q z-p z)*(q z+p z) = b-a := by
    obtain ⟨h₁,h₂⟩ := pq hz
    have hx : p z ≤ q z := Nat.sqrt_le_sqrt (by omega)
    have hh := Nat.sub_add_cancel hx
    have := Nat.sub_add_cancel (Nat.le_of_lt hab)
    nlinarith only [congrArg (fun n : ℕ => n*(q z+p z)) hh,h₁,h₂,this]
  apply Finset.card_le_card_of_injOn (fun z => q z-p z)
  · intro z hz; exact Nat.mem_divisors.mpr ⟨⟨_,(key hz).symm⟩,by omega⟩
  · intro x hx y hy he
    have h1 := key hx
    have h2 := key hy
    change q x-p x = q y-p y at he
    rw [he] at h1
    have hp : 0 < q y-p y := by by_contra! hc; rw [show q y-p y = 0 by omega] at h2; simp at h2; omega
    have hv := Nat.eq_of_mul_eq_mul_left hp (h1.trans h2.symm)
    have hpx : p x ≤ q x := Nat.sqrt_le_sqrt (by omega)
    have hpy : p y ≤ q y := Nat.sqrt_le_sqrt (by omega)
    have e : p x = p y := by omega
    have h₁ := (pq hx).1
    rw [e] at h₁; have := (pq hy).1; omega
lemma incidence (U : ℕ → Finset ℕ) (record : ∀ R > 0, ∃ S : Finset ℕ, S.card = R ∧ ∀ x ∈ S, x < 200*R^2 ∧ ∃ T : Finset ℕ, 2*R ≤ T.card ∧ T ⊆ U R ∧ ∀ y ∈ T, ∃ k : ℕ, y+x+1=k^2)
    (d : ℕ) : ∃ C, ∀ R > 0, (R^2)^d ≤ C*(R^2)*((U R).card+1)^d := by
  classical
  obtain ⟨C,hC⟩ := divisor_power d
  use 200*C*4^d
  intro R hR
  obtain ⟨S,hS,hx⟩ := record R hR
  choose T hT using fun x (h : x ∈ S) => (hx x h).2
  let t x := if h : x ∈ S then T x h else ∅
  have hs {x : ℕ} (h : x ∈ S) : 2*R ≤ (t x).card ∧ t x ⊆ U R ∧ ∀ y ∈ t x, ∃ k : ℕ, y+x+1=k^2 := by simpa [t,h] using hT x h
  let G := Finset.Icc 1 (200*R^2)
  let D := G.sup fun m => m.divisors.card
  have hg : 1 ∈ G := Finset.mem_Icc.mpr ⟨le_rfl, by nlinarith [Nat.one_le_pow 2 R hR]⟩
  have hD : 1 ≤ D := by simpa only [Nat.divisors_one,Finset.card_singleton] using (Finset.le_sup (f := fun m : ℕ => m.divisors.card) hg)
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup G ⟨_, hg⟩ (fun m => m.divisors.card)
  have hd : D^d ≤ C*(200*R^2) := by
    change G.sup _ ^ d ≤ _
    rw [he]; exact (hC _ (by have := (Finset.mem_Icc.mp hm).1; omega)).trans (Nat.mul_le_mul_left C (Finset.mem_Icc.mp hm).2)
  have joint {x y : ℕ} (hx' : x ∈ S) (hy' : y ∈ S) (hxy : x < y) : ((t x) ∩ (t y)).card ≤ D := by
    apply (overlap hxy (T := t x ∩ t y) (fun z hz => ⟨(hs hx').2.2 z (Finset.mem_inter.mp hz).1, (hs hy').2.2 z (Finset.mem_inter.mp hz).2⟩)).trans
    have hmem : y-x ∈ G := by
      have := (hx y hy').1
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact Finset.le_sup (f := fun m : ℕ => m.divisors.card) hmem
  let W := (U R).card
  have cout (k : ℕ) (hk : k ≤ R) : k*(2*R) ≤ W + k^2*D := by
    apply union_lower (T := t) (S := S) (by omega) fun x hx' => ⟨(hs hx').1,(hs hx').2.1⟩
    intro x hx' y hy' hn; rcases lt_or_gt_of_ne hn with lt | gt
    · exact joint hx' hy' lt
    · rw [Finset.inter_comm]; exact joint hy' hx' gt
  have hw : 2*R ≤ W := by
    obtain ⟨x,hx'⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact (hs hx').1.trans (Finset.card_le_card (hs hx').2.1)
  have count : R^2 ≤ 4*D*(W+1) := by
    by_cases hDR : R < D
    · nlinarith [Nat.mul_le_mul hDR.le hw]
    let q := R/D
    have hq : 0 < q := Nat.div_pos (by omega) hD
    have hqr : q*D ≤ R := Nat.div_mul_le_self ..
    have hq' : q ≤ R := Nat.div_le_self ..
    have hqR : R < D*(q+1) := Nat.lt_mul_div_succ R hD
    have hh := cout q hq'
    have hqW : q*R ≤ W := by nlinarith [Nat.mul_le_mul_left q hqr]
    have hfin := Nat.mul_le_mul_right R (show R ≤ 2*q*D by nlinarith [Nat.mul_le_mul_right D hq])
    nlinarith [Nat.mul_le_mul_left D hqW]
  have p := Nat.pow_le_pow_left count d
  simp only [mul_pow] at p
  change (R^2)^d ≤ _*_*(W+1)^d
  calc (R^2)^d ≤ 4^d * D^d * (W+1)^d := p
       _ ≤ 4^d*(C*(200*R^2))*(W+1)^d := by gcongr
       _ = _ := by ring
lemma ratio_growth {a b : ℕ} (h : a < b) (c : ℕ) : ∃ n, c * a^n < b^n := by
  by_cases ha : a=0
  · exact ⟨1, by simp [ha] at *; omega⟩
  have aux : ∀ n, (a+n) * a^n ≤ a * b^n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := Nat.mul_le_mul_right b ih
      have h₂ := Nat.mul_le_mul_right ((a+n)*a^n) (by omega : a+1≤ b)
      simp only [pow_succ]
      nlinarith only [h₁,h₂,Nat.zero_le (n*a^n)]
  use c*a+1
  have := aux (c*a+1)
  have hp : 0 < a^(c*a+1) := pow_pos (by omega) _
  by_contra! hn
  nlinarith only [this,Nat.mul_le_mul_left a hn, hp, Nat.zero_le (a*a^(c*a+1))]
lemma amplify {F : ℕ → ℕ} (hs : ∀ L > 0, F (L^2) ≤ F L ^ 2)
    (hl : ∀ d, ∃ C, ∀ L > 0, (L^2)^d ≤ C*L^2*(F L)^d) (L : ℕ) : L^2 ≤ F L := by
  by_contra! hc
  have hL : L > 0 := by
    by_contra! e
    have hh : L=0 := by omega
    simp [hh] at hc
  obtain ⟨d,hd⟩ := ratio_growth hc (L^2)
  obtain ⟨C,hC⟩ := hl d
  obtain ⟨k,hk⟩ := ratio_growth hd C
  have hi : ∀ j, F (L^(2^j)) ≤ F L ^ (2^j) := by
    intro j; induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ (2:ℕ), pow_mul]; exact (hs _ (by positivity)).trans (Nat.pow_le_pow_left ih _)
  have hbad := (hC (L^(2^k)) (by positivity)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hi k) d))
  have e (a t : ℕ) : (a ^ (2^k))^t = (a^t)^(2^k) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [e L 2,e (L^2) d,e (F L) d,mul_assoc,←mul_pow] at hbad
  let A := L^2 * F L ^ d
  let B := (L^2) ^ d
  change C*A^k < B^k at hk
  change B^(2^k) ≤ C*A^(2^k) at hbad
  have hb : 0 < B := by dsimp [B]; positivity
  have hpos : 0 < B^(2^k-k) := pow_pos hb _
  have he : k + (2^k-k) = 2^k := by have := Nat.lt_two_pow_self (n := k); omega
  have hlift := Nat.mul_lt_mul_of_pos_right hk hpos
  have hA := Nat.mul_le_mul_left (C*A^k) (Nat.pow_le_pow_left hd.le (2^k-k))
  change C*A^k*A^(2^k-k) ≤ C*A^k*B^(2^k-k) at hA
  rw [he.symm, pow_add, pow_add] at hbad
  nlinarith only [hlift,hA,hbad]
lemma white_dense (W : ℕ → ℕ) (inc : Monotone W) (hs : ∀ R > 0, W (1024*(R^2)^2) ≤ W (1024*R^2) + W (1024*R^2)^2)
    (hl : ∀ d, ∃ C, ∀ R > 0, (R^2)^d ≤ C*R^2*(W (1024*R^2)+1)^d) (N : ℕ) : N ≤ 4096*(W N+1) := by
  let F R := W (1024*R^2)+1
  have h : ∀ L > 0, F (L^2) ≤ (F L)^2 := by intro L hL; dsimp [F]; nlinarith [hs L hL]
  have hq := amplify h hl
  let r := (N/1024).sqrt
  have he := hq r
  have hN : 1024*r^2 ≤ N := by
    have hr : r*r ≤ N/1024 := Nat.sqrt_le _
    have := Nat.div_mul_le_self N 1024; nlinarith
  have hb : N/1024 < (r+1)^2 := by simpa [r,pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (N/1024)
  have hw := inc hN
  change r^2 ≤ W (1024*r^2)+1 at he
  by_cases hz : r=0
  · rw [hz] at hb; omega
  have hh : 2*r ≤ 2*r^2 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) r]
  nlinarith [show N < 1024*((r+1)^2) by omega]
lemma odd_sum (R : ℕ) : ∑ r ∈ Finset.range R, (2*r+1) = R^2 := by
  induction R with
  | zero => simp
  | succ R ih => rw [Finset.sum_range_succ, ih]; ring
lemma lower_density {H : ℕ → ℕ} (inc : Monotone H) (recH : ∀ R : ℕ,
    ∑ r ∈ Finset.range R, H (2*r+1) ≤ H (R^2) + 4*R)
    (unb : ∀ c, ∃ K, c ≤ H K) : ∃ D > 0, ∀ N, N ≤ D*(H N+1) := by
  obtain ⟨K,hK⟩ := unb 16
  let D := (4*K+16)^2
  have D0 : 4 ≤ D := Nat.pow_le_pow_left (by omega : 2 ≤ 4*K+16) 2
  have DK : K^2 ≤ D := Nat.pow_le_pow_left (by omega : K ≤ 4*K+16) 2
  have hmain (N : ℕ) (hN : K ≤ N) : N + 8*D ≤ D*H N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hs : N ≤ D
      · have := Nat.mul_le_mul_left D (hK.trans (inc hN)); nlinarith
      let R := Nat.sqrt N
      have hR : R^2 ≤ N := by simpa [R,pow_two] using Nat.sqrt_le N
      have hRR : N < (R+1)^2 := by simpa [R,pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
      have hbig : 4*K+16 ≤ R := by
        by_contra! hc
        have he := Nat.pow_le_pow_left (by omega : R+1 ≤ 4*K+16) 2
        dsimp only [D] at hs
        omega
      have point (r : ℕ) (hr : r < R) : 2*r+1 + 8*D ≤ D*H (2*r+1) + (if r < K then 2*r+1+8*D else 0) := by
        split_ifs with h
        · omega
        · have hh : 2*r+1 < N := by nlinarith
          simpa using ih (2*r+1) hh (by omega)
      have tot := Finset.sum_le_sum (s := Finset.range R) (fun r hr => point r (Finset.mem_range.mp hr))
      have se (k : ℕ) : ∑ r ∈ Finset.range k, (2*r+1+8*D) = k^2+k*(8*D) := by rw [Finset.sum_add_distrib, odd_sum]; simp
      have herr : ∑ r ∈ Finset.range R, (if r < K then 2*r+1+8*D else 0) = K^2+K*(8*D) := by
        obtain ⟨s,he⟩ := Nat.exists_eq_add_of_le (by omega : K ≤ R)
        rw [he, Finset.sum_range_add]
        have hk : ∑ r ∈ Finset.range K, (if r < K then 2*r+1+8*D else 0) = ∑ r ∈ Finset.range K, (2*r+1+8*D) := by
          apply Finset.sum_congr rfl; intro r hr; simp [Finset.mem_range.mp hr]
        simp [hk,se]
      rw [se,Finset.sum_add_distrib,herr,← Finset.mul_sum] at tot
      have hrec := Nat.mul_le_mul_left D ((recH R).trans (Nat.add_le_add_right (inc hR) _))
      nlinarith [Nat.mul_le_mul_left D hbig, Nat.mul_le_mul_right R D0]
  refine ⟨D, by omega, fun N => ?_⟩
  by_cases hc : K ≤ N
  · have := hmain N hc; nlinarith
  · have : K ≤ D := by nlinarith only [DK, Nat.le_self_pow (by omega : 2 ≠ 0) K]
    nlinarith
lemma growth_impossible (H : ℕ → ℕ) (inc : Monotone H) (leN : ∀ n, H n ≤ n) (J : ℕ) (hJ : 0 < J)
    (hrec : ∀ R, (∑ r ∈ Finset.range R, H (2*r+1)) + (R/J)^2 ≤ H (R^2)+4*R+5) : False := by
  let B := 4*J^2
  have prop (t : ℕ) : ∃ K, ∀ N, t*N ≤ B*H N + K := by
    induction t with
    | zero => exact ⟨0,by simp⟩
    | succ t ih =>
      obtain ⟨K,hK⟩ := ih
      let c := K+4*B+2*(t+1)
      use c^2+6*B+t+1
      intro N
      let R := N.sqrt
      let q := R/J
      have hR : R^2 ≤ N := by simpa [R,pow_two] using Nat.sqrt_le N
      have hN : N < (R+1)^2 := by simpa [R,pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
      have he := Finset.sum_le_sum (s := Finset.range R) fun r _ => hK (2*r+1)
      rw [← Finset.mul_sum,odd_sum,Finset.sum_add_distrib,← Finset.mul_sum] at he
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
      have hs := Nat.mul_le_mul_left B ((hrec R).trans (by have hh := inc hR; omega : _ ≤ H N+4*R+5))
      have eq : R < J*(q+1) := Nat.lt_mul_div_succ _ hJ
      have e1 : (q+1)^2 ≤ 2*q^2+2 := by cases q with | zero => decide | succ q => nlinarith [sq_nonneg (q:ℤ)]
      have e2 : 2*R^2 ≤ B*q^2+B := by
        have h1 := Nat.mul_self_le_mul_self eq.le
        have h2 := Nat.mul_le_mul_left (J^2) e1
        dsimp [B]; nlinarith
      have e3 : c*R ≤ R^2+c^2 := by
        rcases le_total c R with h | h
        · nlinarith [Nat.mul_le_mul_right R h]
        · nlinarith [Nat.mul_le_mul_left c h]
      have e4 := Nat.mul_le_mul_left (t+1) hN.le
      dsimp only [c] at *
      change B*((∑ r ∈ Finset.range R, H (2*r+1))+q^2) ≤ _ at hs
      nlinarith only [he, hs, e2, e3, e4]
  obtain ⟨K,hK⟩ := prop (B+1)
  have := hK (K+1)
  nlinarith only [this, Nat.mul_le_mul_left B (leN (K+1))]

namespace Walk
variable (A : Walk)
def White (x : ℕ) := x ∈ Set.range A.w
abbrev U [DecidablePred A.White] (n : ℕ) := (Finset.range n).filter A.White
variable [DecidablePred A.White]
abbrev H (n : ℕ) := (Finset.range n).filter fun x => ¬A.White x
abbrev HP (n p : ℕ) := (A.H n).filter (fun x => x%2=p)
lemma record {b : ℕ} (hb : 0 < b) : ∃ i, (∀ j ≤ i, A.w j < b) ∧ b ≤ A.w (i+1) := by
  classical
  have h : ∃ j, b ≤ A.w j := by
    by_contra! h
    have hc := Finset.card_le_card_of_injOn (s := Finset.range (b+1)) (t := Finset.range b) A.w (fun x _ => Finset.mem_range.mpr (h x)) A.inj.injOn
    simp at hc
  let j := Nat.find h
  have hj : b ≤ A.w j := Nat.find_spec h
  have h0 : j ≠ 0 := by intro e; rw [e,A.start] at hj; omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact ⟨i,fun k hk => Nat.lt_of_not_ge (Nat.find_min h (by change k < j; omega)),by rwa [hi] at hj⟩
lemma next_cross {b i : ℕ} (hb : 0 < b) (h : ∀ j ≤ i, A.w j < b) : A.w (i+1) ≤ b+4*(b.sqrt+1)+3 := by
  let k := (A.w i + b).sqrt+1
  have hx := h i le_rfl
  have h1 : A.w i+b < k^2 := by simpa [k,pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (A.w i+b)
  let t := (A.w i+b).sqrt
  have ht : t*t ≤ A.w i+b := Nat.sqrt_le _
  have ht' : t ≤ 2*(b.sqrt+1) := by
    by_contra! hn
    have e := Nat.mul_self_le_mul_self hn.le
    have e' := Nat.lt_succ_sqrt b
    simp only [Nat.succ_eq_add_one] at e'
    nlinarith
  let y := k^2 - (A.w i+1)
  have hy : A.w i+y+1 = k^2 := by dsimp [y]; omega
  have hyl : b ≤ y := by omega
  have hyt : y ≤ b+4*(b.sqrt+1)+3 := by change A.w i+y+1=(t+1)^2 at hy; nlinarith
  by_contra! hc
  obtain ⟨j,hj,e⟩ := A.passed i y k hy (by omega)
  have := h j hj; omega
lemma record_set (R : ℕ) (hR : 0 < R) : ∃ S : Finset ℕ, S.card = R ∧ ∀ x ∈ S, x < 200*R^2 ∧ ∃ i, A.w i=x ∧ 100*R^2 ≤ A.w (i+1) := by
  classical
  let b (r : ℕ) := 100*(R+r)*R
  choose i hi using fun r : ℕ => A.record (b := b r) (by dsimp [b]; positivity)
  let S := (Finset.range R).image (fun r => A.w (i r))
  have hsz {r : ℕ} (hr : r < R) : (b r).sqrt < 15*R := by
    have he := Nat.sqrt_le (b r)
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    dsimp [b] at *
    nlinarith [Nat.mul_le_mul_right R hr.le]
  have diff {r s : ℕ} (hr : r < R) (hrs : r < s) : A.w (i r+1) < b s := by
    have := A.next_cross (b := b r) (by dsimp [b]; positivity) (hi r).1
    have := hsz hr
    dsimp only [b] at *
    nlinarith [Nat.mul_le_mul_right R (show r+1 ≤ s by omega)]
  refine ⟨S, ?_, ?_⟩
  · dsimp only [S]; rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r hr s hs e
    have e' := A.inj e
    have hh : A.w (i r+1) = A.w (i s+1) := by rw [show i r = i s from e']
    rcases lt_trichotomy r s with lt | eq | gt
    · have := diff (Finset.mem_range.mp hr) lt; have := (hi s).2; omega
    · exact eq
    · have := diff (Finset.mem_range.mp hs) gt; have := (hi r).2; omega
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    have hr := Finset.mem_range.mp hr
    have hh := (hi r).1 (i r) le_rfl
    have he := (hi r).2
    dsimp only [b] at hh he
    exact ⟨by nlinarith [Nat.mul_le_mul_right R hr.le],i r,rfl, by nlinarith [Nat.zero_le (r*R)]⟩
lemma neighbors {R x i : ℕ} (hR : 0 < R) (hx : x < 200*R^2) (hi : A.w i=x) (hh : 100*R^2 ≤ A.w (i+1)) : ∃ T : Finset ℕ, 2*R ≤ T.card ∧ T ⊆ A.U (1024*R^2) ∧ ∀ y ∈ T, ∃ k : ℕ, y+x+1=k^2 := by
  let k (r : ℕ) := x.sqrt+1+r
  let y (r : ℕ) := (k r)^2-(x+1)
  have h1 (r : ℕ) : x < (k r)^2 := by
    have := Nat.lt_succ_sqrt x; dsimp [k]; simp only [Nat.succ_eq_add_one] at this
    nlinarith [Nat.zero_le (x.sqrt*r)]
  have he (r : ℕ) : y r + x + 1 = (k r)^2 := by have := h1 r; dsimp [y]; omega
  have ht : x.sqrt ≤ 15*R := by
    by_contra! hn; have := Nat.mul_self_le_mul_self hn.le; nlinarith [Nat.sqrt_le x]
  have h2 {r : ℕ} (hr : r < 2*R) : y r < 100*R^2 := by
    have hh := he r
    dsimp only [k] at hh
    nlinarith [Nat.mul_le_mul ht (by omega : r+1 ≤ 2*R), Nat.mul_self_le_mul_self (by omega : r+1 ≤ 2*R),Nat.sqrt_le x,Nat.zero_le (R^2)]
  refine ⟨(Finset.range (2*R)).image y,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective,Finset.card_range]
    intro r s hy
    have e : (k r)^2 = (k s)^2 := by rw [←he,←he,hy]
    have eq : k r = k s := Nat.pow_left_injective (by decide : 2≠0) e
    dsimp [k] at eq; omega
  · intro v hv
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    have ht := h2 (Finset.mem_range.mp hr)
    obtain ⟨j,_,hj⟩ := A.passed i (y r) (k r) (by rw [hi]; linarith only [he r]) (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), j,hj⟩
  · intro v hv; obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv; exact ⟨_, he r⟩
def near (x : ℕ) := (x.sqrt+1)^2-(x+1)
def far (x : ℕ) := near x + 2*x.sqrt+3
lemma bounds (x : ℕ) : x + near x + 1 = (x.sqrt+1)^2 ∧ x + far x + 1 = (x.sqrt+2)^2 ∧ near x ≤ far x ∧ far x ≤ 4*x.sqrt+4 := by
  have h := Nat.lt_succ_sqrt x
  simp only [Nat.succ_eq_add_one,← pow_two] at h
  have e : x+near x+1=(x.sqrt+1)^2 := by dsimp [near]; omega
  exact ⟨e,by dsimp [far]; nlinarith,by unfold far; omega,by unfold far; nlinarith [Nat.sqrt_le x]⟩
lemma quadratic (R : ℕ) (hR : 0 < R) : (A.U (1024*(R^2)^2)).card ≤ (A.U (1024*R^2)).card + (A.U (1024*R^2)).card^2 := by
  classical
  let V := A.U (1024*R^2)
  let i x := Function.invFun A.w x
  have hi {x} (hx : x ∈ A.U (1024*(R^2)^2)) : A.w (i x)=x := Function.invFun_eq (Finset.mem_filter.mp hx).2
  let g (x : ℕ) : ℕ ⊕ ℕ × ℕ := if A.w (i x+1) < 1024*R^2 then .inl (A.w (i x+1)) else .inr (near x,far x)
  suffices h : (A.U (1024*(R^2)^2)).card ≤ (V.disjSum (V ×ˢ V)).card by simpa [sq,V] using h
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    have hh := hi hx
    dsimp only [g]; split_ifs with h
    · simpa [V,U,White,h] using (show A.w (i x+1) ∈ Set.range A.w from ⟨_,rfl⟩)
    · have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have ht : x.sqrt < 32*R^2 := by
        by_contra! hc; have := Nat.mul_self_le_mul_self hc; nlinarith [Nat.sqrt_le x]
      obtain ⟨hn,hf,hnf,hf'⟩ := bounds x
      have hf'' : far x < 1024*R^2 := by nlinarith [Nat.one_le_pow 2 R hR]
      obtain ⟨j,_,hj⟩ := A.passed (i x) (near x) _ (by rwa [hh]) (by omega)
      obtain ⟨k,_,hk⟩ := A.passed (i x) (far x) _ (by rwa [hh]) (by omega)
      have h₁ : near x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),j,hj⟩
      have h₂ : far x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf'',k,hk⟩
      simpa using And.intro h₁ h₂
  · intro x hx y hy he
    dsimp only [g] at he
    split_ifs at he with h h' h'
    · have e := Nat.succ.inj (A.inj (Sum.inl.inj he))
      simpa [hi hx, hi hy] using congrArg A.w e
    · have ep := Sum.inr.inj he
      have en : near x=near y := congrArg Prod.fst ep
      have ef : far x=far y := congrArg Prod.snd ep
      have es : x.sqrt=y.sqrt := by dsimp [far] at ef; omega
      have hh := (bounds x).1
      rw [es,en] at hh; have := (bounds y).1; omega
lemma dense (N : ℕ) : N ≤ 4096*((A.U N).card+1) := by
  apply white_dense (fun n => (A.U n).card) (fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))) A.quadratic _ N
  apply incidence
  intro R hR
  obtain ⟨S,hS,hs⟩ := A.record_set R hR
  refine ⟨S,hS,fun x hx => ?_⟩
  obtain ⟨hi,i,he,hh⟩ := hs x hx
  exact ⟨hi,A.neighbors hR hi he hh⟩
lemma charge {α : Type} {s : Finset α} {f : α → ℕ} {T : Finset ℕ} {B : ℕ}
    (hf : Set.InjOn f s) (hb : ∀ x ∈ s, ∃ y < B, ¬A.White y ∧ ∃ k : ℕ, f x+y+1=k^2)
    (ht : ∀ x ∈ s, ¬A.White (f x) → f x ∈ T) : s.card ≤ T.card+B := by
  classical
  let i x := Function.invFun A.w (f x)
  have hi {x : α} (h : A.White (f x)) : A.w (i x)=f x := Function.invFun_eq h
  let g x : ℕ ⊕ ℕ := if A.White (f x) then .inr (A.w (i x+1)) else .inl (f x)
  suffices h : s.card ≤ (T.disjSum (Finset.range B)).card by simpa using h
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    dsimp only [g]; split_ifs with h
    · obtain ⟨y,hy,hm,k,he⟩ := hb x hx
      suffices hh : A.w (i x+1) < B by simpa using hh
      by_contra! hn
      obtain ⟨j,_,hj⟩ := A.passed (i x) y k (by rwa [hi h]) (by omega)
      exact hm ⟨j,hj⟩
    · simpa using ht x hx h
  · intro x hx y hy e
    apply hf hx hy
    dsimp only [g] at e
    split_ifs at e with h h' h'
    · have he := Nat.succ.inj (A.inj (Sum.inr.inj e)); simpa [hi h,hi h'] using congrArg A.w he
    · exact Sum.inl.inj e

def tile (r u : ℕ) := r^2+2*r-u
lemma tiles {r u : ℕ} (h : u ≤ 2*r) : r^2 ≤ tile r u ∧ tile r u < (r+1)^2 ∧ tile r u+u+1=(r+1)^2 := by
  unfold tile
  have : (r+1)^2=r^2+2*r+1 := by ring
  omega
lemma ti {r u s v : ℕ} (hu : u ≤ 2*r) (hv : v ≤ 2*s) (h : tile r u = tile s v) : r = s ∧ u=v := by
  obtain ⟨h₁,h₂,h₃⟩ := tiles hu
  obtain ⟨h₄,h₅,h₆⟩ := tiles hv
  have e : r = s := by
    rcases lt_trichotomy r s with lt | e | gt
    · have := Nat.pow_le_pow_left (by omega : r+1 ≤ s) 2; omega
    · exact e
    · have := Nat.pow_le_pow_left (by omega : s+1 ≤ r) 2; omega
  subst s; exact ⟨rfl,by omega⟩
lemma rows (R B : ℕ) (T : ℕ → Finset ℕ) (h : ∀ r < R, ∀ u ∈ T r, u ≤ 2*r ∧ ∃ y < B, ¬A.White y ∧ ∃ k : ℕ, tile r u+y+1=k^2) : ∑ r ∈ Finset.range R, (T r).card ≤ (A.H (R^2)).card + B := by
  let S := (Finset.range R).sigma T
  have data {z : (_ : ℕ) × ℕ} (hz : z ∈ S) := h z.1 (Finset.mem_range.mp (Finset.mem_sigma.mp hz).1) z.2 (Finset.mem_sigma.mp hz).2
  rw [← Finset.card_sigma]
  refine A.charge (f := fun z => tile z.1 z.2) ?_ (fun x hx => (data hx).2) ?_
  · rintro ⟨r,u⟩ hx ⟨s,v⟩ hy he
    obtain ⟨a,b⟩ := ti (data hx).1 (data hy).1 he
    change r=s at a; change u=v at b; subst s; subst v; rfl
  · intro x hx hm
    have e := (tiles (data hx).1).2.1
    have hr : x.1 < R := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
    have hh : (x.1 + 1)^2 ≤ R^2 := Nat.pow_le_pow_left (by omega : x.1+1 ≤ R) 2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (e.trans_le hh),hm⟩
lemma baseline (R : ℕ) : ∑ r ∈ Finset.range R, (A.H (2*r+1)).card ≤ (A.H (R^2)).card + 4*R := by
  apply (A.rows R (4*R) _ ?_)
  intro r hr u hu
  obtain ⟨hu,hm⟩ := Finset.mem_filter.mp hu
  have hu := Finset.mem_range.mp hu
  exact ⟨by omega,u,by omega,hm,r+1,(tiles (by omega : u ≤ 2*r)).2.2⟩
lemma unb {u : ℕ} (hm : ¬A.White u) (k : ℕ) : ∃ K, k ≤ (A.H K).card := by
  let L := k+u+1
  let R := u+L
  let T (r : ℕ) : Finset ℕ := if u ≤ r then {u} else ∅
  have hh := A.rows R (u+1) T (by
    intro r hr x hx
    by_cases e : u ≤ r
    · simp [T,e] at hx; subst x; exact ⟨by omega,u,by omega,hm,r+1,(tiles (by omega : u ≤ 2*r)).2.2⟩
    · simp [T,e] at hx)
  have e : ∑ r ∈ Finset.range R, (T r).card = L := by
    dsimp only [R]; rw [Finset.sum_range_add]
    have hz : ∑ r ∈ Finset.range u, (T r).card = 0 := Finset.sum_eq_zero (by
      intro r hr; simp [T, Nat.not_le_of_gt (Finset.mem_range.mp hr)])
    rw [hz]; simp [T]
  exact ⟨R^2, by dsimp [L] at *; omega⟩
lemma par_bound (D : ℕ) (hD : ∀ N, N ≤ D*((A.H N).card+1)) : ∃ C > 0, ∀ R p, p<2 → R ≤ C*((A.HP R p).card+1) := by
  classical
  have lift (L p : ℕ) (hp : p<2) : L*(A.H L).card ≤ (A.HP (25*L^2) p).card + L := by
    let r (s u : ℕ) := 2*(L+s)+(u+p)%2
    let G := (Finset.range L) ×ˢ (A.H L)
    have data {z : ℕ × ℕ} (hz : z ∈ G) : z.2 ≤ 2*r z.1 z.2 ∧ z.2 < L ∧ ¬A.White z.2 ∧ r z.1 z.2 < 5*L := by
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hz
      have h1 := Finset.mem_range.mp h1
      obtain ⟨h2,h3⟩ := Finset.mem_filter.mp h2
      have h2 := Finset.mem_range.mp h2
      exact ⟨by dsimp [r]; omega,h2,h3,by dsimp [r]; omega⟩
    have hf : Set.InjOn (fun z : ℕ × ℕ => tile (r z.1 z.2) z.2) G := by
      intro x hx y hy he
      obtain ⟨hr,hu⟩ := ti (data hx).1 (data hy).1 he
      apply Prod.ext _ hu
      dsimp [r] at hr; omega
    have hb := A.charge (B := L) (T := A.HP (25*L^2) p) hf (by
      intro z hz; obtain ⟨ha,hb,hc,_⟩ := data hz; exact ⟨_,hb,hc,_,(tiles ha).2.2⟩) (by
      intro z hz hn
      obtain ⟨ha,hb,hc,hd⟩ := data hz
      obtain ⟨_,he,hm⟩ := tiles ha
      have hh := Nat.pow_le_pow_left (by omega : r z.1 z.2+1 ≤ 5*L) 2
      have eq : (r z.1 z.2)^2 % 2 = r z.1 z.2 % 2 := by rw [Nat.pow_mod]; have h := Nat.mod_lt (r z.1 z.2) (by decide : 0<2); interval_cases h2 : (r z.1 z.2)%2 <;> omega
      have het : (r z.1 z.2+1)^2=(r z.1 z.2)^2+2*r z.1 z.2+1 := by ring
      have hep : tile (r z.1 z.2) z.2 % 2 = p := by dsimp only [r] at eq hm het ⊢; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hn⟩,hep⟩)
    simpa [G] using hb
  have hmono {m n p : ℕ} (h : m ≤ n) : (A.HP m p).card ≤ (A.HP n p).card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (Finset.range_mono h)))
  use 1000*(D+1)^2, by positivity
  intro R p hp
  let L := (R/25).sqrt
  have h1 : 25*L^2 ≤ R := by have := Nat.div_mul_le_self R 25; have : L*L ≤ R/25 := Nat.sqrt_le _; nlinarith
  have h2 : R < 25*(L+1)^2 := by
    have hh : R/25 < (L+1)^2 := by simpa [L,pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (R/25)
    omega
  have hl := hmono (p := p) h1
  have h3 := lift L p hp
  have hh := Nat.mul_le_mul_left L (hD L)
  by_cases hc : L ≤ 4*(D+1)
  · nlinarith [Nat.mul_self_le_mul_self hc, Nat.zero_le (D^2*(A.HP R p).card), Nat.zero_le (D*(A.HP R p).card)]
  · have he := Nat.mul_le_mul_left D (show L*(A.H L).card ≤ (A.HP R p).card + L by omega)
    nlinarith [Nat.mul_le_mul_left L (by omega : 4*D+4 ≤ L), Nat.zero_le (D^2*(A.HP R p).card), Nat.zero_le (D*(A.HP R p).card)]
lemma extra (C : ℕ) (hC : 0 < C) (hpar : ∀ n p, p<2 → n ≤ C*((A.HP n p).card+1))
    (hw : ∀ N, N ≤ 4096*((A.U N).card+1)) (R : ℕ) :
    let T r := (Finset.range (2*r+1)).filter (fun u => A.White u ∧ ¬A.White (u+2*r+3))
    (R/(8*C*8192))^2 ≤ ∑ r ∈ Finset.range R,(T r).card := by
  let T r := (Finset.range (2*r+1)).filter (fun u => A.White u ∧ ¬A.White (u+2*r+3))
  let j := R/(8*C*8192)
  let K := 8192*j
  change j^2 ≤ ∑ r ∈ Finset.range R,(T r).card
  by_cases j0 : j=0
  · simp [j0]
  have hk : 8*C*K ≤ R := by dsimp only [K,j]; nlinarith [Nat.div_mul_le_self R (8*C*8192)]
  let B u := (A.HP (8*C*K) (1-u%2)).filter (fun v => 2*K+4 ≤ v)
  have hB (u : ℕ) : K ≤ (B u).card := by
    let V := A.HP (8*C*K) (1-u%2)
    have he := hpar (8*C*K) (1-u%2) (by omega)
    have h1 : 8*K ≤ V.card+1 := Nat.le_of_mul_le_mul_left (by dsimp [V]; nlinarith : C*(8*K) ≤ C*(V.card+1)) hC
    have h2 : V.card ≤ (B u).card+(2*K+4) := by
      have hsub : V ⊆ B u ∪ Finset.range (2*K+4) := by
        intro v hv; by_cases h : 2*K+4 ≤ v
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (by simp))
    dsimp only [K] at *; omega
  have huw : j ≤ (A.U K).card := by have hh := hw K; change 8192*j ≤ 4096*((A.U K).card+1) at hh; omega
  have hprod : j^2 ≤ ((A.U K).sigma B).card := by
    rw [Finset.card_sigma]
    calc j^2 ≤ (A.U K).card*K := by change _ ≤ _*(8192*j); nlinarith [Nat.mul_le_mul_right j huw]
         _ = ∑ _u ∈ A.U K, K := by simp
         _ ≤ _ := Finset.sum_le_sum fun u _ => hB u
  apply hprod.trans
  rw [←Finset.card_sigma]
  let r (u v : ℕ) := (v-u-3)/2
  have data {u v : ℕ} (hu : u ∈ A.U K) (hv : v ∈ B u) : r u v < R ∧ u ≤ 2*r u v ∧ v = u+2*r u v+3 ∧ A.White u ∧ ¬ A.White v := by
    obtain ⟨hu1,hu2⟩ := Finset.mem_filter.mp hu
    have hu1 := Finset.mem_range.mp hu1
    obtain ⟨hv1,hv2⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv1,hv3⟩ := Finset.mem_filter.mp hv1
    obtain ⟨hv1,hv4⟩ := Finset.mem_filter.mp hv1
    have hv1 := Finset.mem_range.mp hv1
    dsimp only [r]; exact ⟨by omega,by omega,by omega,hu2,hv4⟩
  apply Finset.card_le_card_of_injOn (fun z => (⟨r z.1 z.2,z.1⟩ : (_ : ℕ) × ℕ))
  · rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := Finset.mem_sigma.mp hz
    obtain ⟨h1,h2,h3,h4,h5⟩ := data hu hv
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h2), h4,h3 ▸ h5⟩⟩
  · rintro ⟨u,v⟩ hz ⟨w,t⟩ ht e
    have e1 : r u v=r w t := congrArg Sigma.fst e
    have e2 : u=w := congrArg (fun z : (_ : ℕ) × ℕ => z.2) e
    obtain ⟨hu,hv⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hw,ht⟩ := Finset.mem_sigma.mp ht
    have h1 : v=u+2*r u v+3 := (data hu hv).2.2.1
    have h2 : t=w+2*r w t+3 := (data hw ht).2.2.1
    obtain rfl : u=w := e2
    obtain rfl : v=t := by omega
    rfl
lemma increment (R k : ℕ) (h : k ≤ ∑ r ∈ Finset.range R, ((Finset.range (2*r+1)).filter (fun u => A.White u ∧ ¬A.White (u+2*r+3))).card) : (∑ r ∈ Finset.range R,(A.H (2*r+1)).card)+k ≤ (A.H (R^2)).card + 4*R+5 := by
  let T r := (Finset.range (2*r+1)).filter (fun u => A.White u ∧ ¬A.White (u+2*r+3))
  let V r := A.H (2*r+1) ∪ T r
  have ee (r : ℕ) : (V r).card = (A.H (2*r+1)).card+(T r).card := by
    apply Finset.card_union_of_disjoint; rw [Finset.disjoint_left]; intro x hx hx'; exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2.1
  have hb := A.rows R (4*R+5) V (by
    intro r hr u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨hh,hm⟩ := Finset.mem_filter.mp h1; have hh := Finset.mem_range.mp hh
      exact ⟨by omega,u,by omega,hm,r+1,(tiles (by omega : u ≤ 2*r)).2.2⟩
    · obtain ⟨hh,_,hm⟩ := Finset.mem_filter.mp h2; have hh := Finset.mem_range.mp hh
      refine ⟨by omega,u+2*r+3,by omega,hm,r+2,?_⟩
      nlinarith [(tiles (by omega : u ≤ 2*r)).2.2])
  simp only [ee,Finset.sum_add_distrib] at hb
  change k ≤ ∑ r ∈ Finset.range R, (T r).card at h
  omega
lemma every (u : ℕ) : A.White u := by
  classical
  by_contra hm
  have inc : Monotone (fun n => (A.H n).card) := fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
  obtain ⟨D,_,hD⟩ := lower_density inc A.baseline (A.unb hm)
  obtain ⟨C,hC,hp⟩ := A.par_bound D hD
  apply growth_impossible _ inc (fun n => (Finset.card_filter_le ..).trans (by simp)) (8*C*8192) (by positivity)
  intro R; exact A.increment R _ (A.extra C hC hp A.dense R)
end Walk

open OMA.S_oeis_a259260

def eligible (n m : ℕ) : Prop :=
  0 < m ∧ m ∉ pre n ∧ ∃ s : ℕ, (pre n).getLastD 0 + m = 2*s^2

lemma shift (n : ℕ) : a (n+1) = (pre n).getLastD 0 := by simp [a]

lemma first : a 1 = 1 := by simp [a, pre]

lemma exists_eligible (n : ℕ) : ∃ m, eligible n m := by
  classical
  let x := (pre n).getLastD 0
  let M := (pre n).toFinset.sup id
  let k := x+M+1
  have hk : x+M < 2*k^2 := by dsimp [k]; nlinarith
  refine ⟨2*k^2-x, by omega, ?_, k, by change x + (2*k^2-x) = _; omega⟩
  intro h
  have hh := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
  change 2*k^2-x ≤ M at hh
  omega

lemma pre_step (n : ℕ) : pre (n+1) = pre n ++ [sInf {m | eligible n m}] := by
  rw [pre]
  rfl

lemma last_step (n : ℕ) : a (n+1+1) = sInf {m | eligible n m} := by
  rw [shift, pre_step]
  simp

lemma next_spec (n : ℕ) : eligible n (a (n+1+1)) := by
  rw [last_step]
  exact Nat.sInf_mem (exists_eligible n)

lemma next_le {n m : ℕ} (h : eligible n m) : a (n+1+1) ≤ m := by
  rw [last_step]
  exact Nat.sInf_le h

lemma mem_pre {i n : ℕ} (h : i ≤ n) : a (i+1) ∈ pre n := by
  induction n with
  | zero => have := Nat.eq_zero_of_le_zero h; subst i; simp [first, pre]
  | succ n ih =>
    rw [pre_step, ← last_step, List.mem_append]
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Or.inr (by simp)
    · exact Or.inl (ih (by omega))

lemma used {n y : ℕ} (h : y ∈ pre n) : ∃ i ≤ n, a (i+1) = y := by
  induction n with
  | zero => simpa [first, pre, eq_comm] using h
  | succ n ih =>
    rw [pre_step, ← last_step, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨n+1, le_rfl, h.symm⟩

lemma odd_term (n : ℕ) : Odd (a (n+1)) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    obtain ⟨k, hk⟩ := (next_spec n).2.2
    rw [← shift] at hk
    rw [Nat.odd_iff] at ih ⊢
    omega

lemma inj : Function.Injective (fun n => a (n+1)) := by
  intro i j hij
  by_contra hne
  wlog h : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change a (i+1) = a (j+1+1) at hij
  exact (next_spec j).2.1 (hij ▸ mem_pre (by omega : i ≤ j))

lemma normalized : ∃ A : Walk, ∀ i, a (i+1) = 2*A.w i+1 := by
  let w i := a (i+1) / 2
  have e (i) : a (i+1)=2*w i+1 := by
    have := Nat.odd_iff.mp (odd_term i); dsimp [w]; omega
  refine ⟨⟨w,fun {i j} he => inj (by change a (i+1) = a (j+1); rw [e i, e j, he]),by simp [w,first],?_⟩,e⟩
  intro i y k hk hlt
  have hu : 2*y+1 ∈ pre i := by
    by_contra hc
    have := next_le (n := i) (m := 2*y+1) ⟨by omega,hc,k,by rw [← shift,e i]; omega⟩
    have := e (i+1); omega
  obtain ⟨j,hj,he⟩ := used hu
  exact ⟨j,hj,by have := e j; omega⟩
end WalkInc

open WalkInc OMA.S_oeis_a259260

theorem OMA.solution : type_of% @OMA.S_oeis_a259260.main := by
  classical
  obtain ⟨A,hA⟩ := normalized
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change Odd (a n)
    have e : n-1+1=n := by have : 1 ≤ n := hn; omega
    simpa only [e] using odd_term (n-1)
  · intro i hi j hj he
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    have e : i-1+1=i := by omega
    have e' : j-1+1=j := by omega
    have h := WalkInc.inj (show a (i-1+1) = a (j-1+1) by simpa only [e,e'] using he)
    omega
  · rintro m ⟨u,hu⟩
    obtain ⟨n,hn⟩ := A.every u
    exact ⟨n+1, by change 1 ≤ n+1; omega, by rw [hA,hn]; omega⟩