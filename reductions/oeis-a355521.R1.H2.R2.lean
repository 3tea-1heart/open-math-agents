import OMAReductions.R_oeis_a355521_R1

-- Reduction oeis-a355521.R1.H2.R2
-- Source: https://oeis.org/A355521, J. M. Bergot and Robert Israel.
-- Credit: @jagraj28, statement. @perturbedmuffin, parent reduction #147735.
-- Credit: @kumagi, this reduction. The substitution uses the local
-- parametrization noted by @ilpoli. See also @cngilliland on sifting
-- the three forms. Counting arguments adapted from #386737 and #386787.

/-!
We count simultaneous survivors on complete blocks and estimate the loss
by a product over the odd primes above three. At the last sieve stage
the quadratic form has at most two roots per prime in each residue block.
-/

namespace OMA.R_oeis_a355521_R1_H2_R2
open OMA.S_oeis_a355521 Finset Polynomial

lemma choices {n r : ℕ} (hn : n.Prime) (hr : r.Prime) (hlt : r < n) :
    ∃ f : Fin (r-4) → ℕ, Function.Injective f ∧ ∀ i, f i < r ∧
      ((n:ZMod r)-18*f i)*(36*f i-(n:ZMod r))*
        ((n:ZMod r)^2-48*n*f i+648*(f i:ZMod r)^2) ≠ 0 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hu : (n:ZMod r) ≠ 0 := by
    intro h
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hr hn).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let P : (ZMod r)[X] := (C (n:ZMod r)-C 18*X)*(C 36*X-C (n:ZMod r))*
    (C ((n:ZMod r)^2)-C (48*(n:ZMod r))*X+C 648*X^2)
  have he : P ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    simp [P,hu] at he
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
  refine ⟨fun i => (g i).val.val,fun i j h => g.injective (Subtype.ext ?_),?_⟩
  · exact ZMod.val_injective r h
  intro i
  have ht' := (mem_sdiff.mp (g i).property).2
  rw [Multiset.mem_toFinset,mem_roots he,IsRoot.def] at ht'
  refine ⟨ZMod.val_lt _,?_⟩
  simpa [P,ZMod.natCast_zmod_val] using ht'


/-- Every combination of allowed local classes has its own residue
in a complete block. -/
lemma block {n : ℕ} (hn : n.Prime) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ r < n) :
    ∃ f : (∀ r : ↥S, Fin (r.val-4)) → ℕ, Function.Injective f ∧
      ∀ x, f x < ∏ r ∈ S,r ∧ ∀ r ∈ S, let t := f x
        ((n:ZMod r)-18*t)*(36*t-(n:ZMod r))*
        ((n:ZMod r)^2-48*n*t+648*(t:ZMod r)^2) ≠ 0 := by
  classical
  choose g hg hg' using fun r : ↥S => choices hn (hs r r.property).1 (hs r r.property).2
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

lemma forms {n t : ℕ} (hl : n+2 ≤ 36*t) (hu : 18*t+2 ≤ n) :
    ∃ p q w : ℕ, p+18*t=n ∧ 1 < p ∧ 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧ w+48*n*t=n^2+648*t^2 := by
  let p := n-18*t
  let q := 36*t-n
  have hp : 1 < p := by unfold p; omega
  have hq : 1 < q := by unfold q; omega
  have ha : p+18*t=n := by unfold p; omega
  have hb : q+n=36*t := by unfold q; omega
  have he : 2*p^2+q^2+3*(48*n*t)=3*(n^2+648*t^2) := by
    zify at ha hb ⊢
    linear_combination 2*(p+n-18*t)*ha + (q+36*t-n)*hb
  let w := n^2+648*t^2-48*n*t
  have hw : w+48*n*t=n^2+648*t^2 := by unfold w; omega
  have h₀ : 2*p^2+q^2=3*w := by omega
  exact ⟨p,q,w,ha,hp,hq,by nlinarith,by omega,h₀,hw⟩


lemma good_form {n t : ℕ} (S : Finset ℕ) (hl : n+2 ≤ 36*t) (hu : 18*t+2 ≤ n)
    (hv : ∀ r ∈ S, ((n:ZMod r)-18*t)*(36*t-(n:ZMod r))*
        ((n:ZMod r)^2-48*n*t+648*(t:ZMod r)^2) ≠ 0) :
    n-18*t ∈ {p : ℕ | 1 < p ∧ ∃ q w : ℕ, 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧
      ∀ r ∈ S, ¬ r ∣ p*q*w} := by
  obtain ⟨p,q,w,ha,hp,hq,hw,he,hf,hg⟩ := forms hl hu
  rw [show n-18*t=p by omega]
  refine ⟨hp,q,w,hq,hw,he,hf,?_⟩
  intro r hr hd
  apply hv r hr
  have h₁ : (p:ZMod r)+18*t=n := by
    simpa using congrArg (Nat.cast : ℕ → ZMod r) ha
  have h₂ : (q:ZMod r)+n=36*t := by
    simpa using congrArg (Nat.cast : ℕ → ZMod r) (show q+n=36*t by omega)
  have h₃ : (w:ZMod r)+48*n*t=(n:ZMod r)^2+648*(t:ZMod r)^2 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod r) hg
  rw [show (n:ZMod r)-18*t=p by linear_combination -h₁,
      show 36*t-(n:ZMod r)=q by linear_combination -h₂,
      show (n:ZMod r)^2-48*n*t+648*(t:ZMod r)^2=w by linear_combination -h₃]
  simpa only [Nat.cast_mul] using (ZMod.natCast_eq_zero_iff _ r).mpr hd

lemma finite_good (n : ℕ) (S : Finset ℕ) :
    {p : ℕ | 1 < p ∧ ∃ q w : ℕ, 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧
      ∀ r ∈ S, ¬ r ∣ p*q*w}.Finite := by
  apply (Set.finite_Iio n).subset
  rintro p ⟨_,q,w,_,_,he,_⟩
  exact show p < n by omega

lemma fit {n M k j : ℕ} (hm : 0 < M) (hk : k < M) (hj : j < n/(36*M)-3) :
    let t := M*(n/(36*M)+2+j)+k
    n+2 ≤ 36*t ∧ 18*t+2 ≤ n := by
  intro t
  have h := Nat.div_mul_le_self n (36*M)
  have h' := Nat.lt_div_mul_add (a:=n) (by positivity : 0 < 36*M)
  unfold t
  constructor
  · nlinarith
  have := Nat.mul_le_mul_left M (show j+4 ≤ n/(36*M) by omega)
  nlinarith

theorem block_count {n : ℕ} (hn : n.Prime) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ r < n) :
    let M := ∏ r ∈ S,r
    (n/(36*M)-3)*(∏ r ∈ S,(r-4)) ≤ {p : ℕ | 1 < p ∧ ∃ q w : ℕ, 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧
      ∀ r ∈ S, ¬ r ∣ p*q*w}.ncard := by
  classical
  intro M
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  obtain ⟨f,hf,hf'⟩ := block hn S hs
  let A := Fin (n/(36*M)-3) × (∀ r : ↥S, Fin (r.val-4))
  let t := fun x : A => M*(n/(36*M)+2+x.1.val)+f x.2
  have ht (x : A) : n+2 ≤ 36*t x ∧ 18*t x+2 ≤ n :=
    fit hm (hf' x.2).1 x.1.isLt
  let g := fun x : A => n-18*t x
  let G := {p : ℕ | 1 < p ∧ ∃ q w : ℕ, 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧
      ∀ r ∈ S, ¬ r ∣ p*q*w}
  have hmap : Set.MapsTo g Set.univ G := by
    intro x _
    apply good_form S (ht x).1 (ht x).2
    intro r hr
    have hrd : r ∣ M := dvd_prod_of_mem (fun r => r) hr
    have he : (t x:ZMod r)=↑(f x.2) := by
      simp only [t,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ r).mpr hrd,
        zero_mul,zero_add]
    rw [he]
    exact (hf' x.2).2 r hr
  have hi : Set.InjOn g Set.univ := by
    intro x _ y _ he
    have hx := (ht x).2
    have hy := (ht y).2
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
  have h := Set.ncard_le_ncard_of_injOn g hmap hi (finite_good n S)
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

/-- A lower bound independent of the sizes of the sieving primes,
as long as eight complete periods fit in n/36. -/
theorem many {n : ℕ} (hn : n.Prime) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) (hu : 288*(∏ r ∈ S,r) ≤ n) :
    n ≤ 72*(2*S.card+1)^2*{p : ℕ | 1 < p ∧ ∃ q w : ℕ, 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧
      ∀ r ∈ S, ¬ r ∣ p*q*w}.ncard := by
  let M := ∏ r ∈ S,r
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  have hl (r : ℕ) (hr : r ∈ S) : r < n := by
    have := Nat.le_of_dvd hm (dvd_prod_of_mem (fun r => r) hr)
    change 288*M ≤ n at hu
    omega
  have hd := density S fun r hr =>
    ⟨(hs r hr).2,(hs r hr).1.odd_of_ne_two (by have := (hs r hr).2; omega)⟩
  have hc := block_count hn S fun r hr => ⟨(hs r hr).1,hl r hr⟩
  let J := n/(36*M)-3
  have hJ : n ≤ 72*M*J := by
    change 288*M ≤ n at hu
    have hh : 8 ≤ n/(36*M) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h := Nat.lt_mul_div_succ n (by positivity : 0 < 36*M)
    have := Nat.mul_le_mul_left (36*M) (show n/(36*M)+1 ≤ 2*J by unfold J; omega)
    nlinarith
  calc
    _ ≤ 72*M*J := hJ
    _ ≤ 72*((2*S.card+1)^2 * (∏ r ∈ S,(r-4)))*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = 72*(2*S.card+1)^2*(J*(∏ r ∈ S,(r-4))) := by ring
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


lemma pair_least {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hle : r ≤ t) :
    (r*t).minFac=r := by
  have hv : 1 < r*t := by nlinarith [hr.two_le,ht.two_le]
  have h := Nat.minFac_prime (show r*t ≠ 1 by omega)
  have hu := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r t)
  rcases h.dvd_mul.mp (Nat.minFac_dvd (r*t)) with hh|hh
  · exact (Nat.prime_dvd_prime_iff_eq h hr).mp hh
  have := (Nat.prime_dvd_prime_iff_eq h ht).mp hh
  omega

lemma block_unique {x y r : ℕ} (he : x/r=y/r) (hv : (x:ZMod r)=y) : x=y := by
  have hh : x%r=y%r := (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
  have hx := Nat.div_add_mod x r
  rw [he,hh] at hx
  exact hx.symm.trans (Nat.div_add_mod y r)

lemma quadratic_roots {n x y z r : ℕ} (hr : r.Prime) (hl : 3 < r)
    (hx : 2*x ≤ n) (hy : 2*y ≤ n) (hz : 2*z ≤ n)
    (ha : r ∣ 2*x^2+(n-2*x)^2) (hb : r ∣ 2*y^2+(n-2*y)^2) (hc : r ∣ 2*z^2+(n-2*z)^2)
    (hu : x/r=y/r) (hv : x/r=z/r) (hne : x≠y) (hne' : x≠z) : y=z := by
  have : Fact r.Prime := ⟨hr⟩
  have h₂ : (2:ZMod r) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have h₃ : (3:ZMod r) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h)
    exact hl.not_ge (Nat.le_of_dvd (by decide) hh)
  have h (t : ℕ) (ht : 2*t ≤ n) (hd : r ∣ 2*t^2+(n-2*t)^2)
      (he : x/r=t/r) (hne : x≠t) : 3*((x:ZMod r)+t)=2*n := by
    have h₁ := (ZMod.natCast_eq_zero_iff _ r).mpr ha
    have h₄ := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hx,Nat.cast_mul,Nat.cast_ofNat] at h₁
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat] at h₄
    have h₅ : (x:ZMod r) ≠ t := fun hh => hne (block_unique he hh)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 2*((x:ZMod r)-t)*(3*(x+t)-2*n)=0 by
      linear_combination h₁-h₄)).resolve_left
    exact mul_ne_zero h₂ (sub_ne_zero.mpr h₅)
  have h₀ := (h y hy hb hu hne).trans (h z hz hc hv hne').symm
  exact block_unique (hu.symm.trans hv) (add_left_cancel (mul_left_cancel₀ h₃ h₀))



lemma double_count {B : Set ℕ} (hf : B.Finite) (f : ℕ → ℕ × ℕ)
    (h : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, f x=f y → f x=f z → x≠y → x≠z → y=z) :
    B.ncard = (f '' B).ncard +
      {r | ∃ x ∈ B, ∃ y ∈ B, x≠y ∧ f x=r ∧ f y=r}.ncard := by
  classical
  let R := f '' B
  have hR (r : ℕ × ℕ) (hr : r ∈ R) : ∃ x ∈ B, f x=r := hr
  choose! g hg hg' using hR
  let A := g '' R
  have ha : A ⊆ B := by
    rintro _ ⟨r,hr,rfl⟩
    exact hg r hr
  have hi : Set.InjOn g R := fun r hr t ht he => by
    rw [← hg' r hr,← hg' t ht,he]
  have hs (x : ℕ) (hx : x ∈ B) : g (f x) ∈ A := ⟨f x,⟨x,hx,rfl⟩,rfl⟩
  have hj : Set.InjOn f (B \ A) := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ he
    have hr : f x ∈ R := ⟨x,hx,rfl⟩
    refine h _ (hg _ hr) x hx y hy (hg' _ hr) ((hg' _ hr).trans he) ?_ ?_
    · exact fun e => hx' (e ▸ hs x hx)
    exact fun e => hy' (e ▸ hs x hx)
  have he : {r | ∃ x ∈ B, ∃ y ∈ B, x≠y ∧ f x=r ∧ f y=r} = f '' (B \ A) := by
    ext r
    constructor
    · rintro ⟨x,hx,y,hy,hne,h₁,h₂⟩
      have hm (z : ℕ) (hz : z ∈ A) (he : f z=r) : z=g r := by
        obtain ⟨t,ht,rfl⟩ := hz
        rw [← he,hg' _ ht]
      by_cases hxa : x ∈ A
      · exact ⟨y,⟨hy,fun hya => hne ((hm x hxa h₁).trans (hm y hya h₂).symm)⟩,h₂⟩
      exact ⟨x,⟨hx,hxa⟩,h₁⟩
    rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    have hr : f x ∈ R := ⟨x,hx,rfl⟩
    exact ⟨g (f x),hg _ hr,x,hx,fun e => hx' (e ▸ hs x hx),hg' _ hr,rfl⟩
  rw [he,hj.ncard_image,add_comm]
  have ht := Set.ncard_sdiff_add_ncard_of_subset ha hf
  have hh : A.ncard = (f '' B).ncard := hi.ncard_image
  rwa [hh,eq_comm] at ht


/-- The only possible odd prime factors are split primes for -2. -/
lemma residue {n p q w r : ℕ} (hn : n.Prime) (hp : p.Prime) (hq : q.Prime)
    (hs : n=2*p+q) (he : 2*p^2+q^2=3*w) (hr : r.Prime) (hl : 3 < r)
    (hd : r ∣ w) : r%8=1 ∨ r%8=3 := by
  have : Fact r.Prime := ⟨hr⟩
  have hh : r ∣ 2*p^2+q^2 := he.symm ▸ dvd_mul_of_dvd_right hd _
  have hv : (p:ZMod r) ≠ 0 := by
    intro h
    have hpd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hqd := hr.dvd_of_dvd_pow ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_pow hpd (by decide : 2 ≠ 0)) 2)).mpr hh)
    have hnd : r ∣ n := by rw [hs]; exact dvd_add (dvd_mul_of_dvd_right hpd _) hqd
    have := (Nat.prime_dvd_prime_iff_eq hr hn).mp hnd
    have := Nat.le_of_dvd hp.pos hpd
    have := hq.pos
    omega
  apply (ZMod.exists_sq_eq_neg_two_iff (by omega : r ≠ 2)).mp
  refine ⟨(q:ZMod r)/(p:ZMod r),?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hv)]
  have h := (ZMod.natCast_eq_zero_iff _ r).mpr hh
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h
  linear_combination -h

lemma large_factor {n p q w r t : ℕ} (hn : 271 < n) (hs : n=2*p+q)
    (he : 2*p^2+q^2=3*w) (hw : r*t=w) (ht : t < r^2) :
    n^2 < 9*r^3 ∧ 3 < r := by
  have h₀ : n^2 ≤ 9*w := by rw [hs]; nlinarith [sq_nonneg ((p:ℤ)-q)]
  have h₁ : w < r^3 := by
    have hr : 0 < r := by by_contra! h; simp [show r=0 by omega] at ht
    nlinarith [Nat.mul_lt_mul_of_pos_left ht hr]
  refine ⟨by omega,?_⟩
  by_contra! h
  have := Nat.pow_le_pow_left h 3
  nlinarith


/-- Count the bad quadratic values by distinct (prime, block) pairs
with a correction for blocks hit twice. Squares are allowed. -/
theorem residual_count {n : ℕ} (hn : 271 < n) :
    let q := fun p : ℕ => n-2*p
    let w := fun p : ℕ => (2*p^2+(q p)^2)/3
    let U := {p : ℕ | p.Prime ∧ (q p).Prime ∧ 1 < w p ∧ 2*p^2+(q p)^2=3*w p ∧
      w p < (w p).minFac^3}
    let B := {p ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      n^2 < 9*r^3 ∧ (r%8=1 ∨ r%8=3) ∧ (t%8=1 ∨ t%8=3) ∧ r*t=w p}
    let f := fun p => ((w p).minFac,p/(w p).minFac)
    B.ncard = (f '' B).ncard + {r | ∃ x ∈ B, ∃ y ∈ B, x≠y ∧ f x=r ∧ f y=r}.ncard := by
  intro q w U B f
  have hf : B.Finite := (Set.finite_Iio n).subset fun p hp => by
    have h : 2 ≤ n-2*p := hp.1.2.1.two_le
    exact show p < n by omega
  have info (p : ℕ) (h : p ∈ B) :
      2*p ≤ n ∧ (f p).1.Prime ∧ 3 < (f p).1 ∧
      (f p).1 ∣ 2*p^2+(n-2*p)^2 := by
    obtain ⟨⟨_,hq,_,he,_⟩,r,t,hr,ht,hl,hu,_,_,_,hv⟩ := h
    have hq' : 2 ≤ n-2*p := hq.two_le
    have hs : n=2*p+q p := by unfold q; omega
    have hh : (f p).1=r := by change (w p).minFac=r; rw [← hv,pair_least hr ht hl]
    rw [hh]
    refine ⟨by omega,hr,(large_factor hn hs he hv hu).2,?_⟩
    change r ∣ 2*p^2+(q p)^2
    rw [he,← hv]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  apply double_count hf
  intro x hx y hy z hz hxy hxz he he'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := info x hx
  obtain ⟨h₅,_,_,h₆⟩ := info y hy
  obtain ⟨h₇,_,_,h₈⟩ := info z hz
  rw [← hxy] at h₆
  rw [← hxz] at h₈
  have hu : x/(f x).1=y/(f y).1 := congrArg Prod.snd hxy
  have hv : x/(f x).1=z/(f z).1 := congrArg Prod.snd hxz
  rw [← hxy] at hu
  rw [← hxz] at hv
  exact quadratic_roots h₂ h₃ h₁ h₅ h₇ h₄ h₆ h₈ hu hv he he'

lemma bad_quadratic {n p q w : ℕ} (hn : 271 < n) (hn' : n.Prime)
    (hp : p.Prime) (hq : q.Prime) (hw : 1 < w) (hs : n=2*p+q)
    (he : 2*p^2+q^2=3*w) (hu : w < w.minFac^3) (hb : ¬ w.Prime) :
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ n^2 < 9*r^3 ∧
      (r%8=1 ∨ r%8=3) ∧ (t%8=1 ∨ t%8=3) ∧ r*t=w := by
  obtain ⟨r,t,hr,ht,hl,h₀,h₁⟩ := prime_pair hw hb hu
  have h₂ := large_factor hn hs he h₁ h₀
  exact ⟨r,t,hr,ht,hl,h₀,h₂.1,
    residue hn' hp hq hs he hr h₂.2 ⟨t,h₁.symm⟩,
    residue hn' hp hq hs he ht (h₂.2.trans_le hl) ⟨r,by rw [mul_comm,h₁]⟩,h₁⟩

lemma shift {n p q w : ℕ} (he : n=2*p+q) (hv : 2*p^2+q^2=3*w) :
    n-2*p=q ∧ (2*p^2+(n-2*p)^2)/3=w := by
  have h : n-2*p=q := by omega
  rw [h,hv]
  omega


/-- Sieve from the primorial level up to the three cube roots. -/
def H1 : Prop :=
  ∀ n : ℕ, 271 < n → n.Prime →
    let q := fun p : ℕ => n-2*p
    let w := fun p : ℕ => (2*p^2+(q p)^2)/3
    let S := (primorial (Nat.log 4 (n/288))).primeFactors.filter (3 < ·)
    let G := {p : ℕ | 1 < p ∧ ∃ q w : ℕ, 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧
      ∀ r ∈ S, r ∣ p*q*w → p=r ∨ q=r ∨ w=r}
    (288 ≤ n → n ≤ 72*(2*S.card+1)^2*G.ncard) →
    {p ∈ G | p.minFac^3 ≤ p ∨ (q p).minFac^3 ≤ q p ∨ (w p).minFac^3 ≤ w p}.ncard < G.ncard

/-- Remove the union of the two linear semiprime events. -/
def H2 : Prop :=
  ∀ n : ℕ, 271 < n → n.Prime →
    let q := fun p : ℕ => n-2*p
    let w := fun p : ℕ => (2*p^2+(q p)^2)/3
    let T := {p : ℕ | 1 < p ∧ 1 < q p ∧ 1 < w p ∧ 2*p^2+(q p)^2=3*w p ∧
      p < p.minFac^3 ∧ q p < (q p).minFac^3 ∧ w p < (w p).minFac^3}
    T.Nonempty → {p ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=q p)}.ncard < T.ncard

/-- Remove the distinct quadratic obstruction blocks plus one for each
block with two bad shifts. -/
def H3 : Prop :=
  ∀ n : ℕ, 271 < n → n.Prime →
    let q := fun p : ℕ => n-2*p
    let w := fun p : ℕ => (2*p^2+(q p)^2)/3
    let U := {p : ℕ | p.Prime ∧ (q p).Prime ∧ 1 < w p ∧ 2*p^2+(q p)^2=3*w p ∧
      w p < (w p).minFac^3}
    let B := {p ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      n^2 < 9*r^3 ∧ (r%8=1 ∨ r%8=3) ∧ (t%8=1 ∨ t%8=3) ∧ r*t=w p}
    let f := fun p => ((w p).minFac,p/(w p).minFac)
    U.Nonempty → (f '' B).ncard + {r | ∃ x ∈ B, ∃ y ∈ B, x≠y ∧ f x=r ∧ f y=r}.ncard < U.ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a355521_R1.H2 := by
  intro h₁ h₂ h₃ n hn hp
  let q := fun p : ℕ => n-2*p
  let w := fun p : ℕ => (2*p^2+(q p)^2)/3
  let S := (primorial (Nat.log 4 (n/288))).primeFactors.filter (3 < ·)
  let G := {p : ℕ | 1 < p ∧ ∃ q w : ℕ, 1 < q ∧ 1 < w ∧
      n=2*p+q ∧ 2*p^2+q^2=3*w ∧
      ∀ r ∈ S, r ∣ p*q*w → p=r ∨ q=r ∨ w=r}
  have hf : G.Finite := by
    apply (Set.finite_Iio n).subset
    rintro p ⟨_,a,b,_,_,he,_⟩
    exact show p < n by omega
  have h₀ : 288 ≤ n → n ≤ 72*(2*S.card+1)^2*G.ncard := by
    intro h
    have hs (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 3 < r :=
      ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    have hd : (∏ r ∈ S,r) ∣ primorial (Nat.log 4 (n/288)) :=
      (prod_dvd_prod_of_subset S _ (fun r => r) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
    have hl := (Nat.le_of_dvd (primorial_pos _) hd).trans
      ((primorial_le_four_pow _).trans (Nat.pow_log_le_self 4 (by omega : n/288 ≠ 0)))
    refine (many hp S hs (by omega)).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ hf))
    rintro p ⟨a,b,c,d,e,f,g,k⟩
    exact ⟨a,b,c,d,e,f,g,fun r hr h' => (k r hr h').elim⟩
  have hg : {p ∈ G | p.minFac^3 ≤ p ∨ (q p).minFac^3 ≤ q p ∨ (w p).minFac^3 ≤ w p}.ncard < G.ncard := h₁ n hn hp h₀
  let T := {p : ℕ | 1 < p ∧ 1 < q p ∧ 1 < w p ∧ 2*p^2+(q p)^2=3*w p ∧
      p < p.minFac^3 ∧ q p < (q p).minFac^3 ∧ w p < (w p).minFac^3}
  have hne : T.Nonempty := by
    by_contra h
    have he : {p ∈ G | p.minFac^3 ≤ p ∨ (q p).minFac^3 ≤ q p ∨ (w p).minFac^3 ≤ w p} = G := by
      ext p
      refine ⟨fun h => h.1,fun h' => ⟨h',?_⟩⟩
      by_contra! hh
      obtain ⟨a,b,c,d,e,f,g,_⟩ := h'
      obtain ⟨hb,hc⟩ := shift f g
      change q p=b at hb
      change w p=c at hc
      refine h ⟨p,a,by rwa [hb],by rwa [hc],?_,hh⟩
      rwa [hb,hc]
    rw [he] at hg
    exact hg.false
  have ht : {p ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=q p)}.ncard < T.ncard := h₂ n hn hp hne
  let U := {p : ℕ | p.Prime ∧ (q p).Prime ∧ 1 < w p ∧ 2*p^2+(q p)^2=3*w p ∧
      w p < (w p).minFac^3}
  have hu : U.Nonempty := by
    by_contra h
    have he : {p ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=q p)} = T := by
      ext p
      refine ⟨fun h => h.1,fun h' => ⟨h',?_⟩⟩
      obtain ⟨a,b,c,d,e,f,g⟩ := h'
      by_cases hpr : p.Prime
      · exact Or.inr (prime_pair b (fun hq => h ⟨p,hpr,hq,c,d,g⟩) f)
      exact Or.inl (prime_pair a hpr e)
    rw [he] at ht
    exact ht.false
  let B := {p ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      n^2 < 9*r^3 ∧ (r%8=1 ∨ r%8=3) ∧ (t%8=1 ∨ t%8=3) ∧ r*t=w p}
  let f := fun p => ((w p).minFac,p/(w p).minFac)
  have hl : (f '' B).ncard + {r | ∃ x ∈ B, ∃ y ∈ B, x≠y ∧ f x=r ∧ f y=r}.ncard < U.ncard := h₃ n hn hp hu
  have hd : B.ncard = (f '' B).ncard + {r | ∃ x ∈ B, ∃ y ∈ B, x≠y ∧ f x=r ∧ f y=r}.ncard := residual_count hn
  rw [← hd] at hl
  by_contra h
  have he : B = U := by
    ext p
    refine ⟨fun h => h.1,fun h' => ⟨h',?_⟩⟩
    obtain ⟨a,b,c,d,e⟩ := h'
    have hb : 2 ≤ n-2*p := b.two_le
    have hs : n=2*p+q p := by unfold q; omega
    exact bad_quadratic hn hp a b c hs d e (fun hw => h ⟨p,q p,w p,a,b,hw,hs,d⟩)
  rw [he] at hl
  exact hl.false


theorem equivalence : OMA.R_oeis_a355521_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn hp q w S G _
    obtain ⟨p,a,b,c,d,e,f,g⟩ := h n hn hp
    have hf : G.Finite := by
      apply (Set.finite_Iio n).subset
      rintro p ⟨_,a,b,_,_,he,_⟩
      exact show p < n by omega
    have hg : p ∈ G := by
      refine ⟨c.one_lt,a,b,d.one_lt,e.one_lt,f,g,?_⟩
      intro r hr hd
      have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1
      rcases hpr.dvd_mul.mp hd with hl|hl
      · rcases hpr.dvd_mul.mp hl with ha|ha
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr c).mp ha).symm
        exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr d).mp ha).symm)
      exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hpr e).mp hl).symm)
    obtain ⟨ha,hb⟩ := shift f g
    change q p=a at ha
    change w p=b at hb
    apply Set.ncard_lt_ncard _ hf
    refine ⟨fun _ h => h.1,fun hh => ?_⟩
    have hx := (hh hg).2
    rw [ha,hb] at hx
    exact hx.elim (prime_survives c).not_ge
      (fun h' => h'.elim (prime_survives d).not_ge (prime_survives e).not_ge)
  · intro n hn hp q w T _
    obtain ⟨p,a,b,c,d,e,f,g⟩ := h n hn hp
    have hf : T.Finite := (Set.finite_Iio n).subset fun p ht => by
      have : 1 < n-2*p := ht.2.1
      exact show p < n by omega
    obtain ⟨ha,hb⟩ := shift f g
    change q p=a at ha
    change w p=b at hb
    have ht : p ∈ T := by
      change 1 < p ∧ 1 < q p ∧ 1 < w p ∧ 2*p^2+(q p)^2=3*w p ∧
        p < p.minFac^3 ∧ q p < (q p).minFac^3 ∧ w p < (w p).minFac^3
      rw [ha,hb]
      exact ⟨c.one_lt,d.one_lt,e.one_lt,g,prime_survives c,prime_survives d,prime_survives e⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh =>
      (hh ht).2.elim (no_product c) (no_product (show (q p).Prime by rwa [ha]))⟩
  intro n hn hp q w U B f _
  obtain ⟨p,a,b,c,d,e,h₁,h₂⟩ := h n hn hp
  have hf : U.Finite := (Set.finite_Iio n).subset fun p hu => by
    have : 2 ≤ n-2*p := hu.2.1.two_le
    exact show p < n by omega
  obtain ⟨ha,hb⟩ := shift h₁ h₂
  change q p=a at ha
  change w p=b at hb
  have hu : p ∈ U := by
    change p.Prime ∧ (q p).Prime ∧ 1 < w p ∧ 2*p^2+(q p)^2=3*w p ∧ w p < (w p).minFac^3
    rw [ha,hb]
    exact ⟨c,d,e.one_lt,h₂,prime_survives e⟩
  have hd : B.ncard = (f '' B).ncard + {r | ∃ x ∈ B, ∃ y ∈ B, x≠y ∧ f x=r ∧ f y=r}.ncard := residual_count hn
  rw [← hd]
  apply Set.ncard_lt_ncard _ hf
  refine ⟨fun _ h => h.1,fun hh => ?_⟩
  obtain ⟨r,t,hr,ht,hl,hs,_,_,_,he⟩ := (hh hu).2
  exact no_product e ⟨r,t,hr,ht,hl,hs,he.trans hb⟩

end OMA.R_oeis_a355521_R1_H2_R2
