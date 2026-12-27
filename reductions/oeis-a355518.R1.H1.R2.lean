import OMAReductions.R_oeis_a355518_R1

-- Reduction oeis-a355518.R1.H1.R2 of step oeis-a355518.R1.H1
-- Source: https://oeis.org/A355518, J. M. Bergot and Robert Israel.
-- Credit: @jagraj28, statement. @RicoMinovo, parent reduction #159432.
-- Credit: @kumagi, this reduction, adapting the CRT, density and
-- semiprime arguments from #386840, #386737 and #386787.

/-!
Both signs share a quadratic value. We sieve four linear forms and
the quadratic simultaneously on full CRT blocks. At the final stage
the even shift makes a single occupied block per least factor and
quotient count exactly once, even for prime squares.
-/

namespace OMA.R_oeis_a355518_R1_H1_R2
open OMA.S_oeis_a355518 Finset Polynomial

lemma choices {n r : ℕ} (hn : n.Prime) (hr : r.Prime) (hlt : r < n) :
    ∃ f : Fin (r-6) → ℕ, Function.Injective f ∧ ∀ i, f i < r ∧
      ((n:ZMod r)-30*f i)*((n:ZMod r)+30*f i)*((n:ZMod r)-60*f i)*((n:ZMod r)+60*f i)*
        ((n:ZMod r)^2-1800*(f i:ZMod r)^2) ≠ 0 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hu : (n:ZMod r) ≠ 0 := by
    intro h
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hr hn).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let P : (ZMod r)[X] := (C (n:ZMod r)-C 30*X)*(C (n:ZMod r)+C 30*X)*
    (C (n:ZMod r)-C 60*X)*(C (n:ZMod r)+C 60*X)*(C ((n:ZMod r)^2)-C 1800*X^2)
  have he : P ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    simp [P,hu] at he
  have hd : P.natDegree ≤ 6 := by
    unfold P
    compute_degree!
  let T := (univ : Finset (ZMod r)) \ P.roots.toFinset
  have ht : r-6 ≤ T.card := by
    have hl := P.roots.toFinset_card_le
    have hh := P.card_roots'
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
    omega
  let g : Fin (r-6) ↪ ↥T := (Fin.castLEEmb ht).trans (equivFin T).symm.toEmbedding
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
    ∃ f : (∀ r : ↥S, Fin (r.val-6)) → ℕ, Function.Injective f ∧
      ∀ x, f x < ∏ r ∈ S,r ∧ ∀ r ∈ S, let t := f x
        ((n:ZMod r)-30*t)*((n:ZMod r)+30*t)*((n:ZMod r)-60*t)*((n:ZMod r)+60*t)*
        ((n:ZMod r)^2-1800*(t:ZMod r)^2) ≠ 0 := by
  classical
  choose g hg hg' using fun r : ↥S => choices hn (hs r r.property).1 (hs r r.property).2
  let a := fun (x : ∀ r : ↥S, Fin (r.val-6)) (i : ℕ) =>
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


theorem block_count {n : ℕ} (hn : n.Prime) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ r < n) :
    let M := ∏ r ∈ S,r
    (n/(60*M)-2)*(∏ r ∈ S,(r-6)) ≤ {u : ℕ | 0 < u ∧ 30 ∣ u ∧ 2*u+2 ≤ n ∧ 2*u^2+2 ≤ n^2 ∧
      ∀ r ∈ S, ¬ r ∣ (n-u)*(n+u)*(n-2*u)*(n+2*u)*(n^2-2*u^2)}.ncard := by
  classical
  intro M
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  obtain ⟨f,hf,hf'⟩ := block hn S hs
  let A := Fin (n/(60*M)-2) × (∀ r : ↥S, Fin (r.val-6))
  let t := fun x : A => M*(1+x.1.val)+f x.2
  have ht (x : A) : 0 < t x ∧ 60*t x+2 ≤ n := by
    have hu : f x.2 < M := (hf' x.2).1
    have hx := x.1.isLt
    have hb := Nat.mul_le_mul_left (60*M) (show 1+x.1.val+1 ≤ n/(60*M) by omega)
    have hh := hb.trans (Nat.mul_div_le n (60*M))
    unfold t
    exact ⟨by positivity,by nlinarith⟩
  let g := fun x : A => 30*t x
  let G := {u : ℕ | 0 < u ∧ 30 ∣ u ∧ 2*u+2 ≤ n ∧ 2*u^2+2 ≤ n^2 ∧
      ∀ r ∈ S, ¬ r ∣ (n-u)*(n+u)*(n-2*u)*(n+2*u)*(n^2-2*u^2)}
  have hmap : Set.MapsTo g Set.univ G := by
    intro x _
    obtain ⟨hl,hu⟩ := ht x
    have hv : 2*(g x)^2+2 ≤ n^2 := by
      unfold g
      nlinarith [Nat.pow_le_pow_left hu 2]
    refine ⟨by unfold g; omega,dvd_mul_right _ _,by unfold g; omega,hv,?_⟩
    intro r hr
    have hrd : r ∣ M := dvd_prod_of_mem (fun r => r) hr
    have he : (t x:ZMod r)=↑(f x.2) := by
      simp only [t,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ r).mpr hrd,
        zero_mul,zero_add]
    intro hd
    have hh := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    have h₁ : g x ≤ n := by unfold g; omega
    have h₂ : 2*g x ≤ n := by unfold g; omega
    have h₃ : 2*(g x)^2 ≤ n^2 := by omega
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₁,Nat.cast_sub h₂,
      Nat.cast_sub h₃,Nat.cast_pow,Nat.cast_ofNat] at hh
    unfold g at hh
    rw [Nat.cast_mul,Nat.cast_ofNat,he] at hh
    apply (hf' x.2).2 r hr
    convert hh using 1
    ring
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
  have hfG : G.Finite := (Set.finite_Iio n).subset fun u h => by
    have := h.2.2.1
    exact show u < n by omega
  have h := Set.ncard_le_ncard_of_injOn g hmap hi hfG
  unfold A at h
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  rw [← prod_coe_sort S (fun r => r-6)]
  exact h


lemma density (S : Finset ℕ) (hs : ∀ p ∈ S, 5 < p ∧ Odd p) :
    (∏ r ∈ S,r) ≤ (2*S.card+1)^3 * (∏ r ∈ S,(r-6)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hn : p ∉ S := fun h => (hlt p h).false
    have hS : ∀ r ∈ S, 5 < r ∧ Odd r := fun r hr => hs r (mem_insert_of_mem hr)
    have hp := (hs p (mem_insert_self _ _)).2
    have hcard : S.card ≤ (Ico 3 (p/2)).card := by
      apply card_le_card_of_injOn (fun r => r/2)
      · intro r hr
        have h := hlt r hr
        obtain ⟨a,ha⟩ := hp
        have := (hS r hr).1
        obtain ⟨b,hb⟩ := (hS r hr).2
        change r/2 ∈ Ico 3 (p/2)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      intro r hr t ht he
      obtain ⟨a,ha⟩ := (hS r hr).2
      obtain ⟨b,hb⟩ := (hS t ht).2
      change r/2 = t/2 at he
      omega
    rw [Nat.card_Ico] at hcard
    have hl : 2*S.card+7 ≤ p := by
      have := (hs p (mem_insert_self _ _)).1
      obtain ⟨a,ha⟩ := hp
      omega
    have h₀ : p*(2*S.card+1)^3 ≤ (2*(S.card+1)+1)^3*(p-6) := by
      have h₁ := Nat.mul_le_mul_left ((2*S.card+1)^2) (show 2*S.card+1 ≤ p-6 by omega)
      have h₂ : p=p-6+6 := by omega
      nth_rw 1 [h₂]
      nlinarith [show 0 ≤ (p-6)*S.card by omega]
    rw [prod_insert hn,prod_insert hn,card_insert_of_notMem hn]
    calc
      _ ≤ p*((2*S.card+1)^3 * ∏ r ∈ S,(r-6)) := Nat.mul_le_mul_left _ (ih hS)
      _ = p*(2*S.card+1)^3 * (∏ r ∈ S,(r-6)) := by rw [mul_assoc]
      _ ≤ _ := by rw [← mul_assoc _ (p-6)]; exact Nat.mul_le_mul_right _ h₀

/-- A lower bound independent of the sizes of the sieving primes,
as long as six complete periods fit in n/60. -/
theorem many {n : ℕ} (hn : n.Prime) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 5 < r) (hu : 360*(∏ r ∈ S,r) ≤ n) :
    n ≤ 120*(2*S.card+1)^3*{u : ℕ | 0 < u ∧ 30 ∣ u ∧ 2*u+2 ≤ n ∧ 2*u^2+2 ≤ n^2 ∧
      ∀ r ∈ S, ¬ r ∣ (n-u)*(n+u)*(n-2*u)*(n+2*u)*(n^2-2*u^2)}.ncard := by
  let M := ∏ r ∈ S,r
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  have hl (r : ℕ) (hr : r ∈ S) : r < n := by
    have := Nat.le_of_dvd hm (dvd_prod_of_mem (fun r => r) hr)
    change 360*M ≤ n at hu
    omega
  have hd := density S fun r hr =>
    ⟨(hs r hr).2,(hs r hr).1.odd_of_ne_two (by have := (hs r hr).2; omega)⟩
  have hc := block_count hn S fun r hr => ⟨(hs r hr).1,hl r hr⟩
  let J := n/(60*M)-2
  have hJ : n ≤ 120*M*J := by
    change 360*M ≤ n at hu
    have hh : 6 ≤ n/(60*M) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h := Nat.lt_mul_div_succ n (by positivity : 0 < 60*M)
    have := Nat.mul_le_mul_left (60*M) (show n/(60*M)+1 ≤ 2*J by unfold J; omega)
    nlinarith
  calc
    _ ≤ 120*M*J := hJ
    _ ≤ 120*((2*S.card+1)^3 * (∏ r ∈ S,(r-6)))*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = 120*(2*S.card+1)^3*(J*(∏ r ∈ S,(r-6))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc


set_option maxHeartbeats 1200000 in
lemma small {n : ℕ} (hn : n.Prime) (h : n ≤ 137) (hb : ¬IsRepresentable n) :
    n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 37 ∨ n = 61 ∨ n = 137 := by
  have hall : ∀ i : Fin 138, i.val.Prime →
      i.val ∈ ({2,3,5,13,17,37,61,137,7,11,19,23,29,31,41,43,47,53,59,67,71,73,79,83,89,97,101,103,107,109,113,127,131} : Finset ℕ) := by
    decide +kernel
  have he : n ∈ ({2,3,5,13,17,37,61,137,7,11,19,23,29,31,41,43,47,53,59,67,71,73,79,83,89,97,101,103,107,109,113,127,131} : Finset ℕ) :=
    hall ⟨n,by omega⟩ hn
  simp only [mem_insert,mem_singleton] at he
  rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · subst n; exact (hb ⟨5,3,41,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨7,3,89,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨11,3,233,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨17,11,457,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨23,17,769,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨17,3,569,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨23,5,1033,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨23,3,1049,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨53,59,2137,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨29,5,1657,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨31,3,1913,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨37,7,2689,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨37,3,2729,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨43,13,3529,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨109,139,4441,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨47,11,4297,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨59,29,6121,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨79,61,8761,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨59,17,6673,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨67,31,8017,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨59,11,6841,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨151,193,8353,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨71,29,9241,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨67,7,8929,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim
  · subst n; exact (hb ⟨67,3,8969,by decide,by norm_num,by norm_num,rfl,rfl⟩).elim

lemma shift_lt {n u : ℕ} (h : 2*u^2+2 ≤ n^2) : u < n := by
  by_contra! hh
  nlinarith [Nat.pow_le_pow_left hh 2]

lemma shift_eq {n u p q w : ℕ} (h : ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u))) :
    n+q=2*p ∧ (w+q^2=2*p^2 ↔ w+2*u^2=n^2) := by
  refine ⟨by omega,?_⟩
  rcases h with ⟨hp,hq⟩|⟨hp,hq⟩
  · rw [show p=q+u by omega,← hq]
    constructor <;> intro hh <;> nlinarith
  rw [hp,hq]
  constructor <;> intro hh <;> nlinarith

theorem shift_iff {n : ℕ} (hl : 137 < n) (hn : n.Prime) :
    IsRepresentable n ↔ ∃ u : ℕ, 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧
      (n^2-2*u^2).Prime ∧ ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ p.Prime ∧ q.Prime := by
  constructor
  · rintro ⟨p,q,w,hp,hq,hw,hs,he⟩
    let u := (p-n)+(n-p)
    have h : ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) := by unfold u; omega
    have hh := (shift_eq (w:=w) h).2.mp he
    have hu : 0 < u := by
      by_contra! hu
      rw [show u=0 by omega] at hh
      simp [sq] at hh
      exact Nat.not_prime_mul hn.ne_one hn.ne_one (hh ▸ hw)
    have hd : 2 ∣ u := by
      obtain ⟨a,ha⟩ := hn.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
      omega
    have := hw.two_le
    exact ⟨u,hu,hd,by omega,by rwa [show n^2-2*u^2=w by omega],p,q,h,hp,hq⟩
  rintro ⟨u,_,_,hu,hw,p,q,h,hp,hq⟩
  obtain ⟨hs,he⟩ := shift_eq (w:=n^2-2*u^2) h
  exact ⟨p,q,_,hp,hq,hw,hs,he.mpr (by omega)⟩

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

lemma odd_factor {n u r : ℕ} (hn : n.Prime) (hl : 137 < n)
    (hu : 2*u^2+2 ≤ n^2) (hd : r ∣ n^2-2*u^2) : r ≠ 2 := by
  rintro rfl
  have h : 2 ∣ n^2 := by
    have hh := dvd_add hd (dvd_mul_right 2 (u^2))
    rwa [Nat.sub_add_cancel (by omega)] at hh
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp (Nat.prime_two.dvd_of_dvd_pow h)
  omega

lemma vanish {n u r : ℕ} (hu : 2*u^2+2 ≤ n^2) (hd : r ∣ n^2-2*u^2) :
    (n:ZMod r)^2-2*(u:ZMod r)^2=0 := by
  have h := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

lemma residue {n u r : ℕ} (hn : n.Prime) (hl : 137 < n) (hp : 0 < u)
    (hu : 2*u^2+2 ≤ n^2) (hr : r.Prime) (hd : r ∣ n^2-2*u^2) :
    r%8=1 ∨ r%8=7 := by
  have : Fact r.Prime := ⟨hr⟩
  have hv : (u:ZMod r) ≠ 0 := by
    intro h
    have hh := vanish hu hd
    simp [h] at hh
    have he := (Nat.prime_dvd_prime_iff_eq hr hn).mp ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    have := Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have := shift_lt hu
    omega
  apply (ZMod.exists_sq_eq_two_iff (odd_factor hn hl hu hd)).mp
  refine ⟨(n:ZMod r)/(u:ZMod r),?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hv)]
  linear_combination -(vanish hu hd)

/-- Opposite roots are incompatible with distinct even shifts in the same block. -/
lemma unique_even {n x y r : ℕ} (hr : r.Prime) (ho : r ≠ 2) (hex : 2 ∣ x) (hey : 2 ∣ y)
    (hx : 2*x^2+2 ≤ n^2) (hy : 2*y^2+2 ≤ n^2)
    (ha : r ∣ n^2-2*x^2) (hb : r ∣ n^2-2*y^2) (he : x/r=y/r) : x=y := by
  have : Fact r.Prime := ⟨hr⟩
  have ht : (2:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=2)]
    exact fun h => ho ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hh : (2:ZMod r)*(((x:ZMod r)-y)*(x+y))=0 := by
    linear_combination (vanish hy hb) - (vanish hx ha)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht) with hm|hm
  · exact block_unique he (sub_eq_zero.mp hm)
  have hd : r ∣ x+y := (ZMod.natCast_eq_zero_iff _ r).mp (by rw [Nat.cast_add]; exact hm)
  obtain ⟨k,hk⟩ := (Nat.coprime_two_left.mpr (hr.odd_of_ne_two ho)).mul_dvd_of_dvd_of_dvd
    (dvd_add hex hey) hd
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

/-- Distinct occupied blocks count the quadratic obstructions exactly. -/
theorem residual_count {n : ℕ} (hl : 137 < n) (hn : n.Prime) :
    let w := fun u : ℕ => n^2-2*u^2
    let U := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧ w u < (w u).minFac^3 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ p.Prime ∧ q.Prime}
    let B := {u ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      (r%8=1 ∨ r%8=7) ∧ (t%8=1 ∨ t%8=7) ∧ r*t=w u}
    let f := fun u => ((w u).minFac,u/(w u).minFac)
    (f '' B).ncard = B.ncard := by
  intro w U B f
  suffices Set.InjOn f B from this.ncard_image
  intro x hx y hy he
  have hx' : 2*x^2+2 ≤ n^2 := hx.1.2.2.1
  have hy' : 2*y^2+2 ≤ n^2 := hy.1.2.2.1
  have he₁ : (w x).minFac=(w y).minFac := congrArg Prod.fst he
  have he₂ : x/(w x).minFac=y/(w y).minFac := congrArg Prod.snd he
  rw [← he₁] at he₂
  have hp : (w x).minFac.Prime := Nat.minFac_prime (by unfold w; omega)
  have ha : (w x).minFac ∣ n^2-2*x^2 := Nat.minFac_dvd _
  have hb : (w x).minFac ∣ n^2-2*y^2 := he₁.symm ▸ Nat.minFac_dvd (w y)
  exact unique_even hp (odd_factor hn hl hx' ha) hx.1.2.1 hy.1.2.1 hx' hy' ha hb he₂

/-- Lift from avoiding proper small factors on one sign to three
cube thresholds on one sign, allowing a change of sign. -/
def H1 : Prop :=
  ∀ n : ℕ, 137 < n → n.Prime →
    let w := fun u : ℕ => n^2-2*u^2
    let S := (primorial (Nat.log 4 (n/360))).primeFactors.filter (5 < ·)
    let G := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ 1 < p ∧ 1 < q ∧
        ∀ r ∈ S, r ∣ p*q*w u → p=r ∨ q=r ∨ w u=r}
    let T := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧ w u < (w u).minFac^3 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ 1 < p ∧ 1 < q ∧
        p < p.minFac^3 ∧ q < q.minFac^3}
    (360 ≤ n → n ≤ 120*(2*S.card+1)^3*G.ncard) →
    {u ∈ G | u ∉ T}.ncard < G.ncard

/-- Exclude the shifts for which each surviving sign hits a linear semiprime. -/
def H2 : Prop :=
  ∀ n : ℕ, 137 < n → n.Prime →
    let w := fun u : ℕ => n^2-2*u^2
    let T := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧ w u < (w u).minFac^3 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ 1 < p ∧ 1 < q ∧
        p < p.minFac^3 ∧ q < q.minFac^3}
    let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
    T.Nonempty → {u ∈ T | ∀ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) →
      1 < p → 1 < q → p < p.minFac^3 → q < q.minFac^3 → D p ∨ D q}.ncard < T.ncard

/-- Bound the occupied quadratic obstruction blocks. Both prime
factors must be 1 or 7 modulo eight, and equality is allowed. -/
def H3 : Prop :=
  ∀ n : ℕ, 137 < n → n.Prime →
    let w := fun u : ℕ => n^2-2*u^2
    let U := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧ w u < (w u).minFac^3 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ p.Prime ∧ q.Prime}
    let B := {u ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      (r%8=1 ∨ r%8=7) ∧ (t%8=1 ∨ t%8=7) ∧ r*t=w u}
    let f := fun u => ((w u).minFac,u/(w u).minFac)
    U.Nonempty → (f '' B).ncard < U.ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a355518_R1.H1 := by
  rintro h₁ h₂ h₃ n ⟨hp,hbad⟩
  by_cases h : n ≤ 137
  · exact small hp h hbad
  have hn : 137 < n := by omega
  let w := fun u : ℕ => n^2-2*u^2
  let S := (primorial (Nat.log 4 (n/360))).primeFactors.filter (5 < ·)
  let G := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ 1 < p ∧ 1 < q ∧
        ∀ r ∈ S, r ∣ p*q*w u → p=r ∨ q=r ∨ w u=r}
  let T := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧ w u < (w u).minFac^3 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ 1 < p ∧ 1 < q ∧
        p < p.minFac^3 ∧ q < q.minFac^3}
  have hf : G.Finite := (Set.finite_Iio n).subset fun _ hu => shift_lt hu.2.2.1
  have h₀ : 360 ≤ n → n ≤ 120*(2*S.card+1)^3*G.ncard := by
    intro h
    have hs (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 5 < r :=
      ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    have hd : (∏ r ∈ S,r) ∣ primorial (Nat.log 4 (n/360)) :=
      (prod_dvd_prod_of_subset S _ (fun r => r) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
    have hl := (Nat.le_of_dvd (primorial_pos _) hd).trans
      ((primorial_le_four_pow _).trans (Nat.pow_log_le_self 4 (by omega : n/360 ≠ 0)))
    refine (many hp S hs (by omega)).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ hf))
    rintro u ⟨a,b,c,d,e⟩
    refine ⟨a,dvd_trans (by decide : 2 ∣ 30) b,d,n+u,n+2*u,.inr ⟨rfl,rfl⟩,by omega,by omega,?_⟩
    intro r hr hd
    exfalso
    apply e r hr
    unfold w at hd
    rw [show (n-u)*(n+u)*(n-2*u)*(n+2*u)*(n^2-2*u^2) =
        ((n-u)*(n-2*u))*((n+u)*(n+2*u)*(n^2-2*u^2)) by ring]
    exact dvd_mul_of_dvd_right hd _
  have hg : {u ∈ G | u ∉ T}.ncard < G.ncard := h₁ n hn hp h₀
  have hne : T.Nonempty := by
    by_contra hh
    have he : {u ∈ G | u ∉ T} = G := by
      ext u
      exact ⟨fun h => h.1,fun h => ⟨h,fun ht => hh ⟨u,ht⟩⟩⟩
    rw [he] at hg
    exact hg.false
  let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
  have ht : {u ∈ T | ∀ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) →
      1 < p → 1 < q → p < p.minFac^3 → q < q.minFac^3 → D p ∨ D q}.ncard < T.ncard := h₂ n hn hp hne
  let U := {u : ℕ | 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧ w u < (w u).minFac^3 ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ p.Prime ∧ q.Prime}
  have hu : U.Nonempty := by
    by_contra hh
    have he : {u ∈ T | ∀ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) →
      1 < p → 1 < q → p < p.minFac^3 → q < q.minFac^3 → D p ∨ D q} = T := by
      ext u
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      intro p q he a b c d
      by_cases hpr : p.Prime
      · exact Or.inr (prime_pair b (fun hq => hh
          ⟨u,h.1,h.2.1,h.2.2.1,h.2.2.2.1,p,q,he,hpr,hq⟩) d)
      exact Or.inl (prime_pair a hpr c)
    rw [he] at ht
    exact ht.false
  let B := {u ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      (r%8=1 ∨ r%8=7) ∧ (t%8=1 ∨ t%8=7) ∧ r*t=w u}
  let f := fun u => ((w u).minFac,u/(w u).minFac)
  have hl : (f '' B).ncard < U.ncard := h₃ n hn hp hu
  have hd : (f '' B).ncard = B.ncard := residual_count hn hp
  rw [hd] at hl
  have hb : B = U := by
    ext u
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    obtain ⟨a,b,c,d,e⟩ := h
    have hnp : ¬(w u).Prime := fun hw => hbad ((shift_iff hn hp).mpr ⟨u,a,b,c,hw,e⟩)
    obtain ⟨r,t,hr,ht,hle,hlt,he⟩ := prime_pair (by unfold w; omega) hnp d
    refine ⟨r,t,hr,ht,hle,hlt,residue hp hn a c hr ?_,residue hp hn a c ht ?_,he⟩
    · change r ∣ w u; rw [← he]; exact dvd_mul_right r t
    change t ∣ w u; rw [← he]; exact dvd_mul_left t r
  rw [hb] at hl
  exact hl.false.elim

lemma obtain_shift (h : OMA.R_oeis_a355518_R1.H1) {n : ℕ} (hn : 137 < n) (hp : n.Prime) :
    ∃ u : ℕ, 0 < u ∧ 2 ∣ u ∧ 2*u^2+2 ≤ n^2 ∧ (n^2-2*u^2).Prime ∧
      ∃ p q : ℕ, ((p+u=n ∧ q+2*u=n) ∨ (p=n+u ∧ q=n+2*u)) ∧ p.Prime ∧ q.Prime := by
  apply (shift_iff hn hp).mp
  by_contra hh
  have := h n ⟨hp,hh⟩
  omega

theorem equivalence : OMA.R_oeis_a355518_R1.H1 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn hp w S G T _
    obtain ⟨u,a,b,c,d,p,q,e,f,g⟩ := obtain_shift h hn hp
    have hf : G.Finite := (Set.finite_Iio n).subset fun _ hu => shift_lt hu.2.2.1
    have hg : u ∈ G := by
      refine ⟨a,b,c,p,q,e,f.one_lt,g.one_lt,?_⟩
      intro r hr hd
      have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1
      rcases hpr.dvd_mul.mp hd with hl|hl
      · rcases hpr.dvd_mul.mp hl with ha|ha
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr f).mp ha).symm
        exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr g).mp ha).symm)
      exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hpr d).mp hl).symm)
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh => (hh hg).2 ⟨a,b,c,prime_survives d,p,q,e,
      f.one_lt,g.one_lt,prime_survives f,prime_survives g⟩⟩
  · intro n hn hp w T D _
    obtain ⟨u,a,b,c,d,p,q,e,f,g⟩ := obtain_shift h hn hp
    have hf : T.Finite := (Set.finite_Iio n).subset fun _ hu => shift_lt hu.2.2.1
    have ht : u ∈ T := ⟨a,b,c,prime_survives d,p,q,e,f.one_lt,g.one_lt,
      prime_survives f,prime_survives g⟩
    apply Set.ncard_lt_ncard _ hf
    refine ⟨fun _ h => h.1,fun hh => ?_⟩
    exact ((hh ht).2 p q e f.one_lt g.one_lt (prime_survives f) (prime_survives g)).elim
      (no_product f) (no_product g)
  intro n hn hp w U B f _
  obtain ⟨u,a,b,c,d,p,q,e,hp',hq⟩ := obtain_shift h hn hp
  have hf : U.Finite := (Set.finite_Iio n).subset fun _ hu => shift_lt hu.2.2.1
  have hu : u ∈ U := ⟨a,b,c,prime_survives d,p,q,e,hp',hq⟩
  have hd : (f '' B).ncard = B.ncard := residual_count hn hp
  rw [hd]
  apply Set.ncard_lt_ncard _ hf
  refine ⟨fun _ h => h.1,fun hh => ?_⟩
  obtain ⟨r,t,hr,ht,hl,hm,_,_,he⟩ := (hh hu).2
  exact no_product d ⟨r,t,hr,ht,hl,hm,he⟩

end OMA.R_oeis_a355518_R1_H1_R2
