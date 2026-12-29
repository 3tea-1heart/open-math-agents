import OMAReductions.R_oeis_a218825_R1

-- Reduction oeis-a218825.R1.H2.R2 of step oeis-a218825.R1.H2
-- Source: https://oeis.org/A218825, Zhi-Wei Sun, arXiv:1211.1588, Conjecture 2.8.
-- Credit: @prathameshnium for the parent #36202.
-- Credit: @kumagi, this reduction, adapting my CRT and semiprime
-- arguments from #386913 and #386875, #386840, #386737 and #386787.

/-!
Write m for the input n and d for q. The linear and quadratic forms
are sieved simultaneously. To count composite quadratic values we
use the identity 16*(p²+60d²) = (32d-(2m-1))²+15*(2m-1)².
The absolute distance is odd and determines d even across the vertex.
-/

namespace OMA.R_oeis_a218825_R1_H2_R2
open Finset Polynomial

lemma choices (m b : ℕ) {r : ℕ} (hr : r.Prime) (hlt : 3 < r) :
    ∃ f : Fin (r-4) → ℕ, Function.Injective f ∧ ∀ i, f i < r ∧
      (6*f i+b)*((m:ZMod r)-2*(6*f i+b))*
        (((m:ZMod r)-2*(6*f i+b))^2+60*(6*f i+b)^2) ≠ 0 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have h2 : (2:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=2)]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have h6 : (6:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=6)]
    intro h
    have hh : r ∣ 2*3 := (ZMod.natCast_eq_zero_iff _ _).mp h
    rcases hr.dvd_mul.mp hh with hd|hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have h64 : (64:ZMod r) ≠ 0 := by
    rw [show (64:ZMod r)=2^6 by norm_num]
    exact pow_ne_zero _ h2
  let P : (ZMod r)[X] := X*(C (m:ZMod r)-C 2*X)*
    (C ((m:ZMod r)^2)-C (4*(m:ZMod r))*X+C 64*X^2)
  have he : P ≠ 0 := by
    unfold P
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) ?_
    · intro h
      have hh := congrArg (fun p : (ZMod r)[X] => p.coeff 1) h
      simp [h2] at hh
    intro h
    have hh := congrArg (fun p : (ZMod r)[X] => p.coeff 2) h
    simp only [coeff_add,coeff_sub,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,coeff_zero] at hh
    norm_num [h64] at hh
  have hd : P.natDegree ≤ 4 := by
    unfold P
    compute_degree!
  let T := (univ : Finset (ZMod r)) \ P.roots.toFinset
  have ht : r-4 ≤ T.card := by
    have hl := P.roots.toFinset_card_le
    have hh := P.card_roots'
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
    omega
  let g : Fin (r-4) ↪ ↥T := (Fin.castLEEmb ht).trans (equivFin T).symm.toEmbedding
  let f := fun i => ((g i).val-b)/6
  have hf i : 6*f i+b=(g i).val := by
    unfold f
    rw [mul_div_cancel₀ _ h6,sub_add_cancel]
  refine ⟨fun i => (f i).val,?_,?_⟩
  · intro i j h
    apply g.injective
    apply Subtype.ext
    rw [← hf i,← hf j,ZMod.val_injective r h]
  intro i
  have ht' := (mem_sdiff.mp (g i).property).2
  rw [Multiset.mem_toFinset,mem_roots he,IsRoot.def] at ht'
  refine ⟨ZMod.val_lt _,?_⟩
  rw [ZMod.natCast_zmod_val,hf]
  simp only [P,eval_mul,eval_X,eval_sub,eval_C,eval_add,eval_pow] at ht'
  convert ht' using 2
  ring


/-- Every combination of allowed local classes has its own residue
in a complete block. -/
lemma block (m b : ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) :
    ∃ f : (∀ r : ↥S, Fin (r.val-4)) → ℕ, Function.Injective f ∧
      ∀ x, f x < ∏ r ∈ S,r ∧ ∀ r ∈ S, let t := f x
        (6*t+b)*((m:ZMod r)-2*(6*t+b))*
        (((m:ZMod r)-2*(6*t+b))^2+60*(6*t+b)^2) ≠ 0 := by
  classical
  choose g hg hg' using fun r : ↥S => choices m b (hs r r.property).1 (hs r r.property).2
  let a := fun (x : ∀ r : ↥S, Fin (r.val-4)) (i : ℕ) =>
    if hi : i ∈ S then g ⟨i,hi⟩ (x ⟨i,hi⟩) else 0
  have h₀ (r : ℕ) (hr : r ∈ S) : r ≠ 0 := (hs r hr).1.ne_zero
  have hc : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun i => i)) :=
    fun _ hr _ ht hne => (Nat.coprime_primes (hs _ hr).1 (hs _ ht).1).mpr hne
  let f := fun x => Nat.chineseRemainderOfFinset (a x) (fun i => i) S h₀ hc
  have h (x) (r : ↥S) : (f x).val ≡ g r (x r) [MOD r.val] := by
    have hv := (f x).property r r.property
    simpa [a,r.property] using hv
  refine ⟨fun x => (f x).val,?_,?_⟩
  · intro x y he
    funext r
    apply hg r
    have ht := h x r
    change (f x).val=(f y).val at he
    rw [he] at ht
    exact (ht.symm.trans (h y r)).eq_of_lt_of_lt (hg' r (x r)).1 (hg' r (y r)).1
  intro x
  refine ⟨Nat.chineseRemainderOfFinset_lt_prod _ _ h₀ hc,?_⟩
  intro r hr t
  have he : (t:ZMod r)=↑(g ⟨r,hr⟩ (x ⟨r,hr⟩)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h x ⟨r,hr⟩)
  rw [he]
  exact (hg' ⟨r,hr⟩ (x ⟨r,hr⟩)).2

theorem block_count (m : ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) :
    let M := ∏ r ∈ S,r
    (m/(6*M)-2)*(∏ r ∈ S,(r-4)) ≤ {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d%2=1 ∧ d%3 ≠ 0 ∧ (2*m-1-2*d)%3 ≠ 0 ∧
      ∀ r ∈ S, ¬r ∣ d*(2*m-1-2*d)*((2*m-1-2*d)^2+60*d^2)}.ncard := by
  classical
  intro M
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  have hb : ∃ b : ℕ, b ≤ 5 ∧ b%2=1 ∧ b%3 ≠ 0 ∧ (2*m-1)%3 ≠ 2*b%3 := by
    by_cases h : (2*m-1)%3=2
    · exact ⟨5,by omega⟩
    exact ⟨1,by omega⟩
  obtain ⟨b,hb,hb₂,hb₃,hb₄⟩ := hb
  obtain ⟨f,hf,hf'⟩ := block (2*m-1) b S hs
  let A := Fin (m/(6*M)-2) × (∀ r : ↥S, Fin (r.val-4))
  let t := fun x : A => M*(1+x.1.val)+f x.2
  have ht (x : A) : 0 < t x ∧ 6*t x+7 ≤ m := by
    have hu : f x.2 < M := (hf' x.2).1
    have hx := x.1.isLt
    have hb := Nat.mul_le_mul_left (6*M) (show 1+x.1.val+2 ≤ m/(6*M) by omega)
    have hh := hb.trans (Nat.mul_div_le m (6*M))
    unfold t
    exact ⟨by positivity,by nlinarith⟩
  let g := fun x : A => 6*t x+b
  let G := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d%2=1 ∧ d%3 ≠ 0 ∧ (2*m-1-2*d)%3 ≠ 0 ∧
      ∀ r ∈ S, ¬r ∣ d*(2*m-1-2*d)*((2*m-1-2*d)^2+60*d^2)}
  have hmap : Set.MapsTo g Set.univ G := by
    intro x _
    obtain ⟨hl,hu⟩ := ht x
    have hg : g x+2 ≤ m := by unfold g; omega
    refine ⟨hg,by unfold g; omega,by unfold g; omega,by unfold g; omega,by unfold g; omega,?_⟩
    intro r hr
    have hrd : r ∣ M := dvd_prod_of_mem (fun r => r) hr
    have he : (t x:ZMod r)=↑(f x.2) := by
      simp only [t,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ r).mpr hrd,
        zero_mul,zero_add]
    intro hd
    have hh := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    have h₁ : 2*g x ≤ 2*m-1 := by omega
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_sub h₁,g] at hh
    rw [he] at hh
    exact (hf' x.2).2 r hr hh
  have hi : Set.InjOn g Set.univ := by
    intro x _ y _ he
    unfold g at he
    have h : t x=t y := by omega
    have hv := congrArg (· % M) h
    simp only [t,Nat.mul_add_mod] at hv
    rw [Nat.mod_eq_of_lt (show f x.2 < M from (hf' x.2).1),
      Nat.mod_eq_of_lt (show f y.2 < M from (hf' y.2).1)] at hv
    refine Prod.ext (Fin.ext ?_) (hf hv)
    unfold t at h
    rw [hv] at h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h))
  have hfG : G.Finite := (Set.finite_Iio m).subset fun u h => by
    have := h.1
    exact show u < m by omega
  have h := Set.ncard_le_ncard_of_injOn g hmap hi hfG
  unfold A at h
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  rw [← prod_coe_sort S (fun r => r-4)]
  exact h


lemma density (S : Finset ℕ) (hs : ∀ p ∈ S, 3 < p ∧ Odd p) :
    (∏ r ∈ S,r) ≤ (2*S.card+1)^2 * (∏ r ∈ S,(r-4)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hn : p ∉ S := fun h => (hlt p h).false
    have hS : ∀ r ∈ S, 3 < r ∧ Odd r := fun r hr => hs r (mem_insert_of_mem hr)
    have hp := (hs p (mem_insert_self _ _)).2
    have hcard : S.card ≤ (Ico 2 (p/2)).card := by
      apply card_le_card_of_injOn (fun r => r/2)
      · intro r hr
        have h := hlt r hr
        obtain ⟨a,ha⟩ := hp
        have := (hS r hr).1
        obtain ⟨b,hb⟩ := (hS r hr).2
        change r/2 ∈ Ico 2 (p/2)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      intro r hr t ht he
      obtain ⟨a,ha⟩ := (hS r hr).2
      obtain ⟨b,hb⟩ := (hS t ht).2
      change r/2 = t/2 at he
      omega
    rw [Nat.card_Ico] at hcard
    have hl : 2*S.card+5 ≤ p := by
      have := (hs p (mem_insert_self _ _)).1
      obtain ⟨a,ha⟩ := hp
      omega
    have h₀ : p*(2*S.card+1)^2 ≤ (2*(S.card+1)+1)^2*(p-4) := by
      have h₁ := Nat.mul_le_mul_left (S.card+1) (show 2*S.card+1 ≤ p-4 by omega)
      have h₂ : p=p-4+4 := by omega
      nth_rw 1 [h₂]
      nlinarith
    rw [prod_insert hn,prod_insert hn,card_insert_of_notMem hn]
    calc
      _ ≤ p*((2*S.card+1)^2 * ∏ r ∈ S,(r-4)) := Nat.mul_le_mul_left _ (ih hS)
      _ = p*(2*S.card+1)^2 * (∏ r ∈ S,(r-4)) := by rw [mul_assoc]
      _ ≤ _ := by rw [← mul_assoc _ (p-4)]; exact Nat.mul_le_mul_right _ h₀


theorem many (m : ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) (hu : 36*(∏ r ∈ S,r) ≤ m) :
    m ≤ 12*(2*S.card+1)^2*{d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d%2=1 ∧ d%3 ≠ 0 ∧ (2*m-1-2*d)%3 ≠ 0 ∧
      ∀ r ∈ S, ¬r ∣ d*(2*m-1-2*d)*((2*m-1-2*d)^2+60*d^2)}.ncard := by
  let M := ∏ r ∈ S,r
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  have hd := density S fun r hr =>
    ⟨(hs r hr).2,(hs r hr).1.odd_of_ne_two (by have := (hs r hr).2; omega)⟩
  have hc := block_count m S hs
  let J := m/(6*M)-2
  have hJ : m ≤ 12*M*J := by
    change 36*M ≤ m at hu
    have hh : 6 ≤ m/(6*M) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h := Nat.lt_mul_div_succ m (by positivity : 0 < 6*M)
    have := Nat.mul_le_mul_left (6*M) (show m/(6*M)+1 ≤ 2*J by unfold J; omega)
    nlinarith
  calc
    _ ≤ 12*M*J := hJ
    _ ≤ 12*((2*S.card+1)^2 * (∏ r ∈ S,(r-4)))*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = 12*(2*S.card+1)^2*(J*(∏ r ∈ S,(r-4))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc


lemma prime_pair {p : ℕ} (hp : 1 < p) (hc : ¬p.Prime) (hu : p < p.minFac^3) :
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p := by
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr' := hr.two_le
  obtain ⟨t,ht⟩ : r ∣ p := Nat.minFac_dvd p
  have hl : 1 < t := by
    by_contra! h
    have h₀ := Nat.pos_of_mul_pos_left (show 0 < r*t by omega)
    rw [show t=1 by omega,mul_one] at ht
    exact hc (ht.symm ▸ hr)
  have ht' : t < r^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    rw [← ht,← pow_succ']
    exact hu
  have hle : r ≤ t.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show t ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd t).trans (by rw [ht]; exact dvd_mul_left _ _))
  have hpr : t.Prime := by
    by_contra h
    exact ht'.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h))
  exact ⟨r,t,hr,hpr,hle.trans (Nat.minFac_le (by omega)),ht',ht.symm⟩

lemma prime_survives {p : ℕ} (hp : p.Prime) : p < p.minFac^3 := by
  rw [hp.minFac_eq]
  have := hp.two_le
  nlinarith [Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)]

lemma no_product {p : ℕ} (hp : p.Prime) :
    ¬ ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p := by
  rintro ⟨r,t,hr,ht,_,_,rfl⟩
  exact (Nat.not_prime_mul hr.ne_one ht.ne_one) hp


lemma block_unique {x y r : ℕ} (he : x/r=y/r) (hv : (x:ZMod r)=y) : x=y := by
  have hh : x%r=y%r := (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
  have hx := Nat.div_add_mod x r
  rw [he,hh] at hx
  exact hx.symm.trans (Nat.div_add_mod y r)


lemma unique_offset {x y r : ℕ} (hr : r.Prime) (ho : r ≠ 2) (hev : 2 ∣ x+y)
    (hs : (x:ZMod r)^2=(y:ZMod r)^2) (he : x/r=y/r) : x=y := by
  have : Fact r.Prime := ⟨hr⟩
  have hh : ((x:ZMod r)-y)*(x+y)=0 := by linear_combination hs
  rcases mul_eq_zero.mp hh with hm|hm
  · exact block_unique he (sub_eq_zero.mp hm)
  have hd : r ∣ x+y := (ZMod.natCast_eq_zero_iff _ r).mp (by rw [Nat.cast_add]; exact hm)
  obtain ⟨k,hk⟩ := (Nat.coprime_two_left.mpr (hr.odd_of_ne_two ho)).mul_dvd_of_dvd_of_dvd
    hev hd
  have hx₀ := Nat.div_mul_le_self x r
  have hy₀ := Nat.div_mul_le_self y r
  have hx₁ := Nat.lt_div_mul_add (a:=x) hr.pos
  have hy₁ := Nat.lt_div_mul_add (a:=y) hr.pos
  rw [he] at hx₀ hx₁
  have hk' : k ≤ y/r := by
    by_contra! h
    have := Nat.mul_le_mul_right r (show y/r+1 ≤ k by omega)
    nlinarith
  have := Nat.mul_le_mul_right r hk'
  nlinarith

lemma pair_least {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hle : r ≤ t) :
    (r*t).minFac=r := by
  have hv : 1 < r*t := by nlinarith [hr.two_le,ht.two_le]
  have h := Nat.minFac_prime (show r*t ≠ 1 by omega)
  have hu := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r t)
  rcases h.dvd_mul.mp (Nat.minFac_dvd (r*t)) with hh|hh
  · exact (Nat.prime_dvd_prime_iff_eq h hr).mp hh
  have := (Nat.prime_dvd_prime_iff_eq h ht).mp hh
  omega


lemma sq_eight {a : ℕ} (ha : a%2=1) : a^2%8=1 := by
  rw [Nat.pow_mod]
  rcases (show a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 by omega) with h|h|h|h <;> rw [h]

lemma distance {m d : ℕ} (hd : d+2 ≤ m) :
    let p := 2*m-1-2*d
    let a := 2*m-1
    let z := (32*d-a)+(a-32*d)
    z%2=1 ∧ 1 < p^2+60*d^2 ∧
    16*(p^2+60*d^2)=z^2+15*a^2 := by
  intro p a z
  have ha : a=p+2*d := by unfold a p; omega
  have hp : 3 ≤ p := by unfold p; omega
  have ho : a%2=1 := by unfold a; omega
  refine ⟨by unfold z; omega,by nlinarith,?_⟩
  have hz : z^2+2*32*d*a=(32*d)^2+a^2 := by
    rcases le_total a (32*d) with h|h
    · rw [show 32*d=z+a by unfold z; omega] -- normalize the square
      nlinarith [congrArg (fun x : ℕ => x*a) (show 32*d=z+a by unfold z; omega)]
    rw [show a=z+32*d by unfold z; omega]
    ring
  rw [ha] at hz ⊢
  nlinarith

lemma nonsquare {m d r : ℕ} (hm : 349 < m) (hd : d+2 ≤ m) (hq : d.Prime)
    (hr : r.Prime) (he : r*r=(2*m-1-2*d)^2+60*d^2) : False := by
  let p := 2*m-1-2*d
  change r*r=p^2+60*d^2 at he
  have hp : p%2=1 := by unfold p; omega
  by_cases hh : d=2
  · have hl : 690 < p := by unfold p; omega
    rw [hh] at he
    rcases le_or_gt r p with h|h
    · nlinarith
    nlinarith [Nat.pow_le_pow_left (show p+1 ≤ r by omega) 2]
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two hh
  have hd' := sq_eight (show d%2=1 by omega)
  have hp' := sq_eight hp
  rw [← sq] at he
  have hne : r ≠ 2 := by rintro rfl; norm_num at he; omega
  obtain ⟨l,hl⟩ := hr.odd_of_ne_two hne
  have hr' := sq_eight (show r%2=1 by omega)
  omega

lemma split_factor {p d r t : ℕ} (hp : p.Prime) (hd : d.Prime)
    (hr : r.Prime) (ht : t.Prime) (he : r*t=p^2+60*d^2) :
    ∃ a : ZMod r, a^2 = -60 := by
  have : Fact r.Prime := ⟨hr⟩
  have h₀ := congrArg (fun n : ℕ => (n:ZMod r)) he
  push_cast at h₀
  rw [ZMod.natCast_self,zero_mul] at h₀
  have hn : (d:ZMod r) ≠ 0 := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq hr hd).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [h] at h₀
    have h' : (p:ZMod r)=0 := by simpa using h₀.symm
    have heq' := (Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h')
    rw [← heq,← heq'] at he
    have hh : t=61*r := Nat.eq_of_mul_eq_mul_left hr.pos (by nlinarith)
    rw [hh] at ht
    exact Nat.not_prime_mul (by decide) hr.ne_one ht
  refine ⟨p/d,?_⟩
  field_simp
  linear_combination -h₀


lemma same_block {m x y r : ℕ} (hx : x+2 ≤ m) (hy : y+2 ≤ m)
    (hr : r.Prime) (ho : r ≠ 2)
    (ha : r ∣ (2*m-1-2*x)^2+60*x^2) (hb : r ∣ (2*m-1-2*y)^2+60*y^2) :
    let z := fun d : ℕ => (32*d-(2*m-1))+(2*m-1-32*d)
    z x/r=z y/r → x=y := by
  intro z he
  have hv (d : ℕ) (hd : d+2 ≤ m) (hh : r ∣ (2*m-1-2*d)^2+60*d^2) :
      z d%2=1 ∧ (z d:ZMod r)^2+15*((2*m-1:ℕ):ZMod r)^2=0 := by
    obtain ⟨ha,_,hc⟩ := distance hd
    refine ⟨ha,?_⟩
    have hu : r ∣ (z d)^2+15*(2*m-1)^2 := hc ▸ dvd_mul_of_dvd_right hh 16
    have ht := (ZMod.natCast_eq_zero_iff _ r).mpr hu
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ht
  obtain ⟨hx₁,hx₂⟩ := hv x hx ha
  obtain ⟨hy₁,hy₂⟩ := hv y hy hb
  have hs := unique_offset (x:=z x) (y:=z y) hr ho (by omega)
    (add_right_cancel (hx₂.trans hy₂.symm)) he
  unfold z at hs
  omega

/-- Composite values surviving the cube test correspond bijectively
to occupied blocks indexed by a splitting prime and a distance quotient. -/
theorem residual_count {m : ℕ} (hm : 349 < m) :
    let p := fun d : ℕ => 2*m-1-2*d
    let w := fun d : ℕ => (p d)^2+60*d^2
    let z := fun d : ℕ => (32*d-(2*m-1))+(2*m-1-32*d)
    let U := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
      w d < (w d).minFac^3}
    let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
      t < j.1^2 ∧ 15*(2*m-1)^2 < 16*j.1^3 ∧
      (∃ a : ZMod j.1, a^2 = -60) ∧ (∃ b : ZMod t, b^2 = -60) ∧
      j.1*t=w d ∧ j.2=z d/j.1}
    B.ncard = {d ∈ U | ¬(w d).Prime}.ncard := by
  intro p w z U B
  let A := {d ∈ U | ¬(w d).Prime}
  let f := fun d => ((w d).minFac,z d/(w d).minFac)
  have he : B = f '' A := by
    ext j
    constructor
    · rintro ⟨d,hd,t,hr,ht,hl,_,_,_,_,hh,hj⟩
      have h₀ : ¬(w d).Prime := by rw [← hh]; exact Nat.not_prime_mul hr.ne_one ht.ne_one
      have h₁ : (w d).minFac=j.1 := by rw [← hh,pair_least hr ht hl.le]
      refine ⟨d,⟨hd,h₀⟩,?_⟩
      unfold f
      rw [h₁,← hj]
    rintro ⟨d,⟨hd,hnp⟩,rfl⟩
    obtain ⟨h₁,h₂,ha,hb,hu⟩ := hd
    obtain ⟨_,hpos,hbound⟩ := distance h₁
    change 16*w d=(z d)^2+15*(2*m-1)^2 at hbound
    obtain ⟨r,t,hr,ht,hl,hlt,hh⟩ := prime_pair (p:=w d) hpos hnp hu
    have h₀ : (w d).minFac=r := by rw [← hh,pair_least hr ht hl]
    have hne : r ≠ t := by
      intro h
      subst t
      exact nonsquare hm h₁ ha hr hh
    have hs := split_factor hb ha hr ht hh
    have hs' := split_factor hb ha ht hr (by rw [mul_comm]; exact hh)
    rw [h₀] at hu
    refine ⟨d,⟨h₁,h₂,ha,hb,by rwa [h₀]⟩,t,?_⟩
    subst r
    dsimp only [f]
    exact ⟨hr,ht,lt_of_le_of_ne hl hne,hlt,by omega,hs,hs',hh,rfl⟩
  have hi : Set.InjOn f A := by
    intro x hx y hy he
    have he₁ : (w x).minFac=(w y).minFac := congrArg Prod.fst he
    have he₂ : z x/(w x).minFac=z y/(w y).minFac := congrArg Prod.snd he
    rw [← he₁] at he₂
    have hu : w x < (w x).minFac^3 := hx.1.2.2.2.2
    have h₀ := hx.1.1
    have h₁ : 8 < w x := by
      have : 3 ≤ p x := by unfold p; omega
      unfold w
      nlinarith
    have hp := Nat.minFac_prime (show w x ≠ 1 by omega)
    have ho : (w x).minFac ≠ 2 := by intro h; rw [h] at hu; omega
    have ha : (w x).minFac ∣ w x := Nat.minFac_dvd _
    have hb : (w x).minFac ∣ w y := he₁.symm ▸ Nat.minFac_dvd (w y)
    exact same_block h₀ hy.1.1 hp ho ha hb he₂
  rw [he,hi.ncard_image]

/-- Exact count of representations, parametrized by q, with the
quadratic primality test replaced by a subtraction of occupied blocks. -/
theorem representation_count {m : ℕ} (hm : 349 < m) :
    let p := fun d : ℕ => 2*m-1-2*d
    let w := fun d : ℕ => (p d)^2+60*d^2
    let z := fun d : ℕ => (32*d-(2*m-1))+(2*m-1-32*d)
    let U := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
      w d < (w d).minFac^3}
    let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
      t < j.1^2 ∧ 15*(2*m-1)^2 < 16*j.1^3 ∧
      (∃ a : ZMod j.1, a^2 = -60) ∧ (∃ b : ZMod t, b^2 = -60) ∧
      j.1*t=w d ∧ j.2=z d/j.1}
    {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime}.ncard
      + B.ncard = U.ncard := by
  intro p w z U B
  have hf : U.Finite := (Set.finite_Iio m).subset fun u hu => by
    have := hu.1
    exact show u < m by omega
  let A := {d ∈ U | ¬(w d).Prime}
  have he : U \ A = {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime} := by
    ext d
    constructor
    · rintro ⟨h,ha⟩
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,of_not_not fun hn => ha ⟨h,hn⟩⟩
    rintro ⟨a,b,c,e,g⟩
    exact ⟨⟨a,b,c,e,prime_survives g⟩,fun h => h.2 g⟩
  have hd : B.ncard = A.ncard := residual_count hm
  rw [← he,hd]
  exact Set.ncard_sdiff_add_ncard_of_subset (show A ⊆ U from fun _ h => h.1) hf

theorem parameter_iff : OMA.R_oeis_a218825_R1.H2 ↔
    ∀ m : ℕ, 349 < m →
    let p := fun d : ℕ => 2*m-1-2*d
    let w := fun d : ℕ => (p d)^2+60*d^2
    ∃ d : ℕ, d+2 ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime := by
  constructor
  · intro h m hm p w
    obtain ⟨u,d,he,hu,hd,hw⟩ := h m (by omega) hm
    have := hu.two_le
    have hp : p d=u := by unfold p; omega
    exact ⟨d,by omega,hd.two_le,hd,by rwa [hp],by unfold w; rwa [hp]⟩
  intro h m _ hm
  obtain ⟨d,hd,_,hq,hp,hw⟩ := h m hm
  exact ⟨2*m-1-2*d,d,by omega,hp,hq,hw⟩

/-- Lift logarithmic sieving to simultaneous cube thresholds. -/
def H1 : Prop :=
  ∀ m : ℕ, 349 < m →
    let p := fun d : ℕ => 2*m-1-2*d
    let w := fun d : ℕ => (p d)^2+60*d^2
    let S := (primorial (Nat.log 4 (m/36))).primeFactors.filter (3 < ·)
    let G := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ (d%2=0 → d=2) ∧
      (d%3=0 → d=3) ∧ (p d%3=0 → p d=3) ∧
      ∀ r ∈ S, r ∣ d*p d*w d → d=r ∨ p d=r ∨ w d=r}
    let T := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d < d.minFac^3 ∧
      p d < (p d).minFac^3 ∧ w d < (w d).minFac^3}
    m ≤ 12*(2*S.card+1)^2*G.ncard →
    {d ∈ G | d ∉ T}.ncard < G.ncard

/-- Remove offsets with either linear value semiprime. -/
def H2 : Prop :=
  ∀ m : ℕ, 349 < m →
    let p := fun d : ℕ => 2*m-1-2*d
    let w := fun d : ℕ => (p d)^2+60*d^2
    let T := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d < d.minFac^3 ∧
      p d < (p d).minFac^3 ∧ w d < (w d).minFac^3}
    let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
    T.Nonempty → {d ∈ T | D d ∨ D (p d)}.ncard < T.ncard

/-- The occupied blocks do not exhaust the remaining representations. -/
def H3 : Prop :=
  ∀ m : ℕ, 349 < m →
    let p := fun d : ℕ => 2*m-1-2*d
    let w := fun d : ℕ => (p d)^2+60*d^2
    let z := fun d : ℕ => (32*d-(2*m-1))+(2*m-1-32*d)
    let U := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
      w d < (w d).minFac^3}
    let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
      t < j.1^2 ∧ 15*(2*m-1)^2 < 16*j.1^3 ∧
      (∃ a : ZMod j.1, a^2 = -60) ∧ (∃ b : ZMod t, b^2 = -60) ∧
      j.1*t=w d ∧ j.2=z d/j.1}
    U.Nonempty → B.ncard < U.ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a218825_R1.H2 := by
  intro h₁ h₂ h₃
  apply parameter_iff.mpr
  intro m hm p w
  let S := (primorial (Nat.log 4 (m/36))).primeFactors.filter (3 < ·)
  let G := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ (d%2=0 → d=2) ∧
    (d%3=0 → d=3) ∧ (p d%3=0 → p d=3) ∧
    ∀ r ∈ S, r ∣ d*p d*w d → d=r ∨ p d=r ∨ w d=r}
  let T := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d < d.minFac^3 ∧
    p d < (p d).minFac^3 ∧ w d < (w d).minFac^3}
  have hf : G.Finite := (Set.finite_Iio m).subset fun d hd => by
    have := hd.1
    exact show d < m by omega
  have h₀ : m ≤ 12*(2*S.card+1)^2*G.ncard := by
    have hs (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 3 < r :=
      ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    have hd : (∏ r ∈ S,r) ∣ primorial (Nat.log 4 (m/36)) :=
      (prod_dvd_prod_of_subset S _ (fun r => r) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
    have hl := (Nat.le_of_dvd (primorial_pos _) hd).trans
      ((primorial_le_four_pow _).trans (Nat.pow_log_le_self 4 (by omega : m/36 ≠ 0)))
    refine (many m S hs (by omega)).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ hf))
    rintro d ⟨a,b,c,e,j,h⟩
    exact ⟨a,b,by omega,fun hc => (e hc).elim,fun hc => (j hc).elim,fun r hr hd => (h r hr hd).elim⟩
  have hg : {d ∈ G | d ∉ T}.ncard < G.ncard := h₁ m hm h₀
  have hne : T.Nonempty := by
    by_contra hh
    have he : {d ∈ G | d ∉ T} = G := by
      ext d
      exact ⟨fun h => h.1,fun h => ⟨h,fun ht => hh ⟨d,ht⟩⟩⟩
    rw [he] at hg
    exact hg.false
  let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
  have ht : {d ∈ T | D d ∨ D (p d)}.ncard < T.ncard := h₂ m hm hne
  let z := fun d : ℕ => (32*d-(2*m-1))+(2*m-1-32*d)
  let U := {d : ℕ | d+2 ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
    w d < (w d).minFac^3}
  have hu : U.Nonempty := by
    by_contra hh
    have he : {d ∈ T | D d ∨ D (p d)} = T := by
      ext d
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      obtain ⟨a,b,c,e,g⟩ := h
      by_cases hpr : d.Prime
      · exact Or.inr (prime_pair (by unfold p; omega) (fun hq => hh ⟨d,a,b,hpr,hq,g⟩) e)
      exact Or.inl (prime_pair (by omega) hpr c)
    rw [he] at ht
    exact ht.false
  let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
    t < j.1^2 ∧ 15*(2*m-1)^2 < 16*j.1^3 ∧
    (∃ a : ZMod j.1, a^2 = -60) ∧ (∃ b : ZMod t, b^2 = -60) ∧
    j.1*t=w d ∧ j.2=z d/j.1}
  have hl : B.ncard < U.ncard := h₃ m hm hu
  have hd : B.ncard = {d ∈ U | ¬(w d).Prime}.ncard := residual_count hm
  rw [hd] at hl
  by_contra hh
  have he : {d ∈ U | ¬(w d).Prime} = U := by
    ext d
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    obtain ⟨a,b,c,e,_⟩ := h
    exact fun hw => hh ⟨d,a,b,c,e,hw⟩
  rw [he] at hl
  exact hl.false

/-- The three estimates together are necessary as well as sufficient. -/
theorem equivalence : OMA.R_oeis_a218825_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  have hs := parameter_iff.mp h
  refine ⟨?_,?_,?_⟩
  · intro m hm p w S G T _
    obtain ⟨d,a,b,c,e,g⟩ := hs m hm
    have hf : G.Finite := (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
    have hg : d ∈ G := by
      refine ⟨a,b,?_,?_,?_,?_⟩
      · intro hc
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two c).mp (Nat.dvd_of_mod_eq_zero hc)).symm
      · intro hc
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three c).mp (Nat.dvd_of_mod_eq_zero hc)).symm
      · intro he
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three e).mp (Nat.dvd_of_mod_eq_zero he)).symm
      intro r hr hd
      have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1
      rcases hpr.dvd_mul.mp hd with hl|hl
      · rcases hpr.dvd_mul.mp hl with ha|ha
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr c).mp ha).symm
        exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr e).mp ha).symm)
      exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hpr g).mp hl).symm)
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh => (hh hg).2 ⟨a,b,prime_survives c,
      prime_survives e,prime_survives g⟩⟩
  · intro m hm p w T D _
    obtain ⟨d,a,b,c,e,g⟩ := hs m hm
    have hf : T.Finite := (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
    have ht : d ∈ T := ⟨a,b,prime_survives c,prime_survives e,prime_survives g⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh => (hh ht).2.elim (no_product c) (no_product e)⟩
  intro m hm p w z U B _
  obtain ⟨d,a,b,c,e,g⟩ := hs m hm
  have hf : U.Finite := (Set.finite_Iio m).subset fun u hu => by
    have := hu.1
    exact show u < m by omega
  have hu : d ∈ U := ⟨a,b,c,e,prime_survives g⟩
  have hd : B.ncard = {d ∈ U | ¬(w d).Prime}.ncard := residual_count hm
  rw [hd]
  apply Set.ncard_lt_ncard _ hf
  exact ⟨fun _ h => h.1,fun hh => (hh hu).2 g⟩

end OMA.R_oeis_a218825_R1_H2_R2
