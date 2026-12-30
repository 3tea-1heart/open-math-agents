import OMAReductions.R_oeis_a218654_R1

-- Reduction oeis-a218654.R1.H2.R2 of step oeis-a218654.R1.H2
-- Source: https://oeis.org/A218654, Zhi-Wei Sun.
-- Credit: @prathameshnium, parent #36272. See also @ordinarybob
-- on the golden norm identity and its prime divisors in H2.R1.
-- Credit: @kumagi, this reduction, adapting my CRT and factor block
-- arguments from #386913, #386875 and #386840.

/-!
Count differences d = y-x. For a fixed sum m the prime candidate
w satisfies 4w + d² = 5m². We obtain a lower bound for simultaneous
survival modulo small primes. At the cube threshold the remaining
composites can be indexed without multiplicity by prime and block.
-/

namespace OMA.R_oeis_a218654_R1_H2_R2
open Finset Polynomial

lemma coordinates {m d : ℕ} (hd : d+2 ≤ m) (hp : d%2=m%2) :
    let x := (m-d)/2
    let y := (m+d)/2
    let w := (5*m^2-d^2)/4
    0 < x ∧ x ≤ y ∧ x+y=m ∧ x^2+3*x*y+y^2=w ∧
    m^2 < w ∧ 4*w+d^2=5*m^2 := by
  intro x y w
  have hs : x+y=m := by unfold x y; omega
  have hx : 0 < x := by unfold x; omega
  have hy : x ≤ y := by unfold x y; omega
  have he : y=x+d := by unfold x y; omega
  have hh : 4*(x^2+3*x*y+y^2)+d^2=5*m^2 := by rw [← hs,he]; ring
  have hw : x^2+3*x*y+y^2=w := by unfold w; omega
  refine ⟨hx,hy,hs,hw,?_,by omega⟩
  rw [← hw,← hs]
  nlinarith [Nat.mul_pos hx (hx.trans_le hy)]

lemma odd_value {m d : ℕ} (hd : d+2 ≤ m) (hp : d%4=(m+2)%4) :
    ((5*m^2-d^2)/4)%2=1 := by
  have he := (coordinates hd (by omega)).2.2.2.1
  rw [← he]
  generalize hx : (m-d)/2=x
  generalize hy : (m+d)/2=y
  have ho : x%2=1 := by omega
  rcases (show y%2=0 ∨ y%2=1 by omega) with h|h <;>
    rw [Nat.add_mod,Nat.add_mod (x^2),Nat.pow_mod x,Nat.pow_mod y,
      Nat.mul_mod (3*x),Nat.mul_mod 3,ho,h]

lemma root {m d r : ℕ} (hd : d+2 ≤ m) (hp : d%2=m%2)
    (hr : r ∣ (5*m^2-d^2)/4) : 5*(m:ZMod r)^2-(d:ZMod r)^2=0 := by
  have hh := congrArg (fun z : ℕ => (z:ZMod r)) (coordinates hd hp).2.2.2.2.2
  rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hr, mul_zero,zero_add] at hh
  push_cast at hh
  exact sub_eq_zero.mpr hh.symm

lemma sq_mod_three (a : ℕ) : a^2%3 = if a%3=0 then 0 else 1 := by
  rw [Nat.pow_mod]
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with he|he|he <;> rw [he] <;> decide

lemma mod_six {m d : ℕ} (hd : d+2 ≤ m) (hp : d%4=(m+2)%4)
    (ht : d%3=0 ↔ m%3 ≠ 0) : ((5*m^2-d^2)/4)%6=5 := by
  have hh := (coordinates hd (by omega)).2.2.2.2.2
  have ho := odd_value hd hp
  have ha := sq_mod_three m
  have hb := sq_mod_three d
  split at ha <;> split at hb <;> omega

lemma nonsquare {w : ℕ} (h : w%6=5) : ¬IsSquare w := by
  rintro ⟨z,rfl⟩
  rw [← sq] at h
  have := sq_mod_three z
  split at this <;> omega

lemma choices (m b : ℕ) {r : ℕ} (hr : r.Prime) (hlt : 3 < r) :
    ∃ f : Fin (r-2) → ℕ, Function.Injective f ∧ ∀ i, f i < r ∧
      5*(m:ZMod r)^2-(12*f i+b)^2 ≠ 0 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have h2 : (2:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=2)]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have h3 : (3:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=3)]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have h4 : (12:ZMod r) ≠ 0 := by
    rw [show (12:ZMod r)=2^2*3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  let P : (ZMod r)[X] := C (5*(m:ZMod r)^2)-X^2
  have he : P ≠ 0 := by
    intro h
    have hh := congrArg (fun p : (ZMod r)[X] => p.coeff 2) h
    simp only [P,coeff_sub,coeff_C,coeff_X_pow,coeff_zero] at hh
    norm_num at hh
  have hd : P.natDegree ≤ 2 := by
    unfold P
    compute_degree!
  let T := (univ : Finset (ZMod r)) \ P.roots.toFinset
  have ht : r-2 ≤ T.card := by
    have hl := P.roots.toFinset_card_le
    have hh := P.card_roots'
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
    omega
  let g : Fin (r-2) ↪ ↥T := (Fin.castLEEmb ht).trans (equivFin T).symm.toEmbedding
  let f := fun i => ((g i).val-b)/12
  have hf i : 12*f i+b=(g i).val := by
    unfold f
    rw [mul_div_cancel₀ _ h4,sub_add_cancel]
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
  simpa [P] using ht'


/-- Every combination of allowed local classes has its own residue
in a complete block. -/
lemma block (m b : ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) :
    ∃ f : (∀ r : ↥S, Fin (r.val-2)) → ℕ, Function.Injective f ∧
      ∀ x, f x < ∏ r ∈ S,r ∧ ∀ r ∈ S, let t := f x
        5*(m:ZMod r)^2-(12*t+b)^2 ≠ 0 := by
  classical
  choose g hg hg' using fun r : ↥S => choices m b (hs r r.property).1 (hs r r.property).2
  let a := fun (x : ∀ r : ↥S, Fin (r.val-2)) (i : ℕ) =>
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
    (m/(12*M)-1)*(∏ r ∈ S,(r-2)) ≤ {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      ((5*m^2-d^2)/4)%6=5 ∧ ∀ r ∈ S, ¬ r ∣ (5*m^2-d^2)/4}.ncard := by
  classical
  intro M
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  let b := (9*((m+2)%4) + if m%3=0 then 4 else 0)%12
  have hb : b ≤ 11 ∧ b%4=(m+2)%4 ∧ (b%3=0 ↔ m%3≠0) := by
    unfold b
    split <;> omega
  obtain ⟨f,hf,hf'⟩ := block m b S hs
  let A := Fin (m/(12*M)-1) × (∀ r : ↥S, Fin (r.val-2))
  let t := fun x : A => M*x.1.val+f x.2
  have ht (x : A) : 12*t x+24 ≤ m := by
    have hu : f x.2 < M := (hf' x.2).1
    have hx := x.1.isLt
    have hb := Nat.mul_le_mul_left (12*M) (show 1+x.1.val+1 ≤ m/(12*M) by omega)
    have hh := hb.trans (Nat.mul_div_le m (12*M))
    unfold t
    nlinarith
  let g := fun x : A => 12*t x+b
  let G := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      ((5*m^2-d^2)/4)%6=5 ∧ ∀ r ∈ S, ¬ r ∣ (5*m^2-d^2)/4}
  have hmap : Set.MapsTo g Set.univ G := by
    intro x _
    have hu := ht x
    have hg : g x+2 ≤ m := by unfold g; omega
    have hp : g x%2=m%2 := by unfold g; omega
    refine ⟨hg,hp,mod_six hg (by unfold g; omega) (by unfold g; omega),?_⟩
    intro r hr
    have hrd : r ∣ M := dvd_prod_of_mem (fun r => r) hr
    have he : (t x:ZMod r)=↑(f x.2) := by
      simp only [t,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ r).mpr hrd,
        zero_mul,zero_add]
    intro hd
    have hh := root hg hp hd
    unfold g at hh
    push_cast at hh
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
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
  have hfG : G.Finite := (Set.finite_Iio m).subset fun u h => by
    have := h.1
    exact show u < m by omega
  have h := Set.ncard_le_ncard_of_injOn g hmap hi hfG
  unfold A at h
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  rw [← prod_coe_sort S (fun r => r-2)]
  exact h


lemma density (S : Finset ℕ) (hs : ∀ p ∈ S, 2 < p ∧ Odd p) :
    (∏ r ∈ S,r) ≤ (2*S.card+1) * (∏ r ∈ S,(r-2)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hn : p ∉ S := fun h => (hlt p h).false
    have hS : ∀ r ∈ S, 2 < r ∧ Odd r := fun r hr => hs r (mem_insert_of_mem hr)
    have hp := (hs p (mem_insert_self _ _)).2
    have hcard : S.card ≤ (Ico 1 (p/2)).card := by
      apply card_le_card_of_injOn (fun r => r/2)
      · intro r hr
        have h := hlt r hr
        obtain ⟨a,ha⟩ := hp
        have := (hS r hr).1
        obtain ⟨b,hb⟩ := (hS r hr).2
        change r/2 ∈ Ico 1 (p/2)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      intro r hr t ht he
      obtain ⟨a,ha⟩ := (hS r hr).2
      obtain ⟨b,hb⟩ := (hS t ht).2
      change r/2 = t/2 at he
      omega
    rw [Nat.card_Ico] at hcard
    have hl : 2*S.card+3 ≤ p := by
      have := (hs p (mem_insert_self _ _)).1
      obtain ⟨a,ha⟩ := hp
      omega
    have h₀ : p*(2*S.card+1) ≤ (2*(S.card+1)+1)*(p-2) := by
      have h₂ : p=p-2+2 := by omega
      have h₁ : 2*S.card+1 ≤ p-2 := by omega
      nth_rw 1 [h₂]
      nlinarith
    rw [prod_insert hn,prod_insert hn,card_insert_of_notMem hn]
    calc
      _ ≤ p*((2*S.card+1) * ∏ r ∈ S,(r-2)) := Nat.mul_le_mul_left _ (ih hS)
      _ = p*(2*S.card+1) * (∏ r ∈ S,(r-2)) := by rw [mul_assoc]
      _ ≤ _ := by rw [← mul_assoc _ (p-2)]; exact Nat.mul_le_mul_right _ h₀


theorem many (m : ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) (hu : 48*(∏ r ∈ S,r) ≤ m) :
    m ≤ 24*(2*S.card+1)*{d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      ((5*m^2-d^2)/4)%6=5 ∧ ∀ r ∈ S, ¬ r ∣ (5*m^2-d^2)/4}.ncard := by
  let M := ∏ r ∈ S,r
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  have hd := density S fun r hr =>
    ⟨by have := (hs r hr).2; omega,(hs r hr).1.odd_of_ne_two (by have := (hs r hr).2; omega)⟩
  have hc := block_count m S hs
  let J := m/(12*M)-1
  have hJ : m ≤ 24*M*J := by
    change 48*M ≤ m at hu
    have hh : 4 ≤ m/(12*M) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h := Nat.lt_mul_div_succ m (by positivity : 0 < 12*M)
    have := Nat.mul_le_mul_left (12*M) (show m/(12*M)+1 ≤ 2*J by unfold J; omega)
    nlinarith
  calc
    _ ≤ 24*M*J := hJ
    _ ≤ 24*((2*S.card+1) * (∏ r ∈ S,(r-2)))*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = 24*(2*S.card+1)*(J*(∏ r ∈ S,(r-2))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

theorem difference_iff : OMA.R_oeis_a218654_R1.H2 ↔
    ∀ m : ℕ, 892 < m → ∃ d : ℕ, d+2 ≤ m ∧ d%2=m%2 ∧ ((5*m^2-d^2)/4).Prime := by
  constructor
  · intro h m hm
    obtain ⟨x,y,hx,hy,hs,hp⟩ := h m (by omega) hm
    let d := y-x
    have hd : d+2 ≤ m := by unfold d; omega
    have he : d%2=m%2 := by unfold d; omega
    have h₀ := (coordinates hd he).2.2.2.1
    rw [show (m-d)/2=x by unfold d; omega,show (m+d)/2=y by unfold d; omega] at h₀
    exact ⟨d,hd,he,h₀ ▸ hp⟩
  intro h m _ hm
  obtain ⟨d,hd,he,hp⟩ := h m hm
  obtain ⟨hx,hy,hs,h₀,_⟩ := coordinates hd he
  exact ⟨_,_,hx,hy,hs,by rwa [h₀]⟩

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

lemma block_unique {x y r : ℕ} (he : x/r=y/r) (hv : (x:ZMod r)=y) : x=y := by
  have hh : x%r=y%r := (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
  have hx := Nat.div_add_mod x r
  rw [he,hh] at hx
  exact hx.symm.trans (Nat.div_add_mod y r)

/-- For fixed odd prime divisor, at most one offset of the correct
parity can occupy each quotient block. -/
lemma unique_offset {m x y r : ℕ} (hr : r.Prime) (ho : r ≠ 2) (hev : 2 ∣ x+y)
    (hx : x+2 ≤ m) (hy : y+2 ≤ m) (hxp : x%2=m%2) (hyp : y%2=m%2)
    (ha : r ∣ (5*m^2-x^2)/4) (hb : r ∣ (5*m^2-y^2)/4) (he : x/r=y/r) : x=y := by
  have : Fact r.Prime := ⟨hr⟩
  have hh : ((x:ZMod r)-y)*(x+y)=0 := by
    linear_combination (root hy hyp hb) - (root hx hxp ha)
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



/-- A prime factor of a two-prime value cannot divide the sum.
Reciprocity then gives its two possible classes modulo five. -/
lemma factor_class {m d r t : ℕ} (hm : 892 < m) (hd : d+2 ≤ m) (hp : d%2=m%2)
    (hr : r.Prime) (ht : t.Prime) (hl : 5 < r) (he : r*t=(5*m^2-d^2)/4) :
    ¬r ∣ m ∧ (r%5=1 ∨ r%5=4) := by
  have : Fact r.Prime := ⟨hr⟩
  have hvals : ∀ a : ZMod 5, (a*a).val=0 ∨ (a*a).val=1 ∨ (a*a).val=4 := by decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h₀ : r ∣ (5*m^2-d^2)/4 := he ▸ dvd_mul_right r t
  have hh := root hd hp h₀
  obtain ⟨hu,hv⟩ := (coordinates hd hp).2.2.2.2
  have hn : ¬r ∣ m := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [hz] at hh
    simp at hh
    have hrd := (ZMod.natCast_eq_zero_iff _ r).mp hh
    have hs : r^2 ∣ 4*((5*m^2-d^2)/4) := by
      rw [Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd hrd 2),hv]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _
    rw [← he,sq,mul_left_comm 4] at hs
    have hh' := (Nat.mul_dvd_mul_iff_left hr.pos).mp hs
    have hrt := (hr.dvd_mul.mp hh').resolve_left (fun h4 =>
      (show ¬r ≤ 4 by omega) (Nat.le_of_dvd (by decide : 0 < 4) h4))
    have := (Nat.prime_dvd_prime_iff_eq hr ht).mp hrt
    subst t
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < m) h) 2
    nlinarith
  refine ⟨hn,?_⟩
  have hs : IsSquare (5:ZMod r) := by
    have hz : (m:ZMod r) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
    refine ⟨(d:ZMod r)/(m:ZMod r),?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hz)]
    exact sub_eq_zero.mp hh
  have hq : IsSquare (r:ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5%4=1)
      (by omega : r ≠ 2)).mpr (by simpa using hs)
  obtain ⟨z,hz⟩ := hq

  have hc := hvals z
  rw [← hz,ZMod.val_natCast] at hc
  refine hc.resolve_left fun h => ?_
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp (Nat.dvd_of_mod_eq_zero h)
  omega

lemma not_square_pair {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hl : r < t) :
    ¬IsSquare (r*t) := by
  rintro ⟨a,ha⟩
  rw [← sq] at ha
  have h : r ∣ a := hr.dvd_of_dvd_pow (by rw [← ha]; exact dvd_mul_right r t : r ∣ a^2)
  have hh := pow_dvd_pow_of_dvd h 2
  rw [← ha,sq] at hh
  exact hl.ne ((Nat.prime_dvd_prime_iff_eq hr ht).mp ((Nat.mul_dvd_mul_iff_left hr.pos).mp hh))

/-- Count exactly by occupied blocks, with no least-factor tests in B. -/
theorem residual_count {m : ℕ} (hm : 892 < m) :
    let w := fun d : ℕ => (5*m^2-d^2)/4
    let U := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ ¬IsSquare (w d) ∧
      w d < (w d).minFac^3}
    let B := {z : ℕ × ℕ | ∃ t d : ℕ, z.1.Prime ∧ t.Prime ∧ z.1 < t ∧
      t < z.1^2 ∧ m^2 < z.1^3 ∧ ¬z.1 ∣ m ∧ ¬t ∣ m ∧
      (z.1%5=1 ∨ z.1%5=4) ∧ (t%5=1 ∨ t%5=4) ∧
      d+2 ≤ m ∧ d%2=m%2 ∧ 4*z.1*t+d^2=5*m^2 ∧ z.2=d/z.1}
    B.ncard = {d ∈ U | ¬(w d).Prime}.ncard := by
  intro w U B
  let A := {d ∈ U | ¬(w d).Prime}
  let f := fun d => ((w d).minFac,d/(w d).minFac)
  have he : B = f '' A := by
    ext z
    constructor
    · rintro ⟨t,d,hr,ht,hl,hlt,_,_,_,_,_,hd,hp,hh,hj⟩
      have hf : z.1*t=w d := by rw [mul_assoc] at hh; unfold w; omega
      have h₀ : ¬(w d).Prime := by rw [← hf]; exact Nat.not_prime_mul hr.ne_one ht.ne_one
      have h₁ : (w d).minFac=z.1 := by rw [← hf,pair_least hr ht hl.le]
      have hu : w d < (w d).minFac^3 := by
        rw [h₁,← hf,pow_succ']
        exact Nat.mul_lt_mul_of_pos_left hlt hr.pos
      refine ⟨d,⟨⟨hd,hp,by rw [← hf]; exact not_square_pair hr ht hl,hu⟩,h₀⟩,?_⟩
      unfold f
      rw [h₁,← hj]
    rintro ⟨d,⟨⟨hd,hp,hs,hu⟩,hnp⟩,rfl⟩
    obtain ⟨hb,hv⟩ := (coordinates hd hp).2.2.2.2
    change m^2 < w d at hb
    change 4*w d+d^2=5*m^2 at hv
    have hm' : 5^3 < m^2 := by nlinarith
    obtain ⟨r,t,hr,ht,hl,hlt,hh⟩ := prime_pair (by omega) hnp hu
    have h₀ : (w d).minFac=r := by rw [← hh,pair_least hr ht hl]
    have hne : r ≠ t := by intro h; subst t; exact hs ⟨r,hh.symm⟩
    rw [h₀] at hu
    have hlr : 5 < r := by
      by_contra! h
      have := Nat.pow_le_pow_left h 3
      omega
    obtain ⟨ha,hc⟩ := factor_class hm hd hp hr ht hlr hh
    obtain ⟨hb',hc'⟩ := factor_class hm hd hp ht hr (hlr.trans_le hl) ((mul_comm t r).trans hh)
    refine ⟨t,d,?_⟩
    simp only [f,h₀]
    exact ⟨hr,ht,lt_of_le_of_ne hl hne,hlt,hb.trans hu,ha,hb',hc,hc',hd,hp,
      by rw [mul_assoc,hh,hv],trivial⟩
  have hi : Set.InjOn f A := by
    intro x hx y hy he
    have he₁ : (w x).minFac=(w y).minFac := congrArg Prod.fst he
    have he₂ : x/(w x).minFac=y/(w y).minFac := congrArg Prod.snd he
    rw [← he₁] at he₂
    have hx' := hx.1.2.1
    have hy' := hy.1.2.1
    have hw : m^2 < w x := (coordinates hx.1.1 hx').2.2.2.2.1
    have hm' : 8 < m^2 := by nlinarith
    have hp : (w x).minFac.Prime := Nat.minFac_prime (by omega)
    have ha : (w x).minFac ∣ (5*m^2-x^2)/4 := Nat.minFac_dvd _
    have hb : (w x).minFac ∣ (5*m^2-y^2)/4 := he₁.symm ▸ Nat.minFac_dvd (w y)
    have ho : (w x).minFac ≠ 2 := by
      intro h
      have hh : w x < (w x).minFac^3 := hx.1.2.2.2
      rw [h] at hh
      omega
    exact unique_offset hp ho (by omega) hx.1.1 hy.1.1 hx' hy' ha hb he₂
  rw [he,hi.ncard_image]

/-- Bound the losses from the small-prime sieve up to the cube threshold. -/
def H1 : Prop :=
  ∀ m : ℕ, 892 < m →
    let w := fun d : ℕ => (5*m^2-d^2)/4
    let S := (primorial (Nat.log 4 (m/48))).primeFactors.filter (3 < ·)
    let G := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ ¬IsSquare (w d) ∧
      w d%2=1 ∧ w d%3 ≠ 0 ∧ ∀ r ∈ S, ¬r ∣ w d}
    m ≤ 24*(2*S.card+1)*G.ncard →
    {d ∈ G | (w d).minFac^3 ≤ w d}.ncard < G.ncard

/-- Bound occupied blocks of products of distinct split primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 892 < m →
    let w := fun d : ℕ => (5*m^2-d^2)/4
    let U := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ ¬IsSquare (w d) ∧
      w d < (w d).minFac^3}
    let B := {z : ℕ × ℕ | ∃ t d : ℕ, z.1.Prime ∧ t.Prime ∧ z.1 < t ∧
      t < z.1^2 ∧ m^2 < z.1^3 ∧ ¬z.1 ∣ m ∧ ¬t ∣ m ∧
      (z.1%5=1 ∨ z.1%5=4) ∧ (t%5=1 ∨ t%5=4) ∧
      d+2 ≤ m ∧ d%2=m%2 ∧ 4*z.1*t+d^2=5*m^2 ∧ z.2=d/z.1}
    U.Nonempty → B.ncard < U.ncard

theorem main : H1 → H2 → OMA.R_oeis_a218654_R1.H2 := by
  intro h₁ h₂
  apply difference_iff.mpr
  intro m hm
  let w := fun d : ℕ => (5*m^2-d^2)/4
  let S := (primorial (Nat.log 4 (m/48))).primeFactors.filter (3 < ·)
  let G := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ ¬IsSquare (w d) ∧
    w d%2=1 ∧ w d%3 ≠ 0 ∧ ∀ r ∈ S, ¬r ∣ w d}
  have hf : G.Finite := (Set.finite_Iio m).subset fun d hd => by
    have := hd.1
    exact show d < m by omega
  have h₀ : m ≤ 24*(2*S.card+1)*G.ncard := by
    have hs (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 3 < r :=
      ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    have hd : (∏ r ∈ S,r) ∣ primorial (Nat.log 4 (m/48)) :=
      (prod_dvd_prod_of_subset S _ (fun r => r) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
    have hl := (Nat.le_of_dvd (primorial_pos _) hd).trans
      ((primorial_le_four_pow _).trans (Nat.pow_log_le_self 4 (by omega : m/48 ≠ 0)))
    refine (many m S hs (by omega)).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ hf))
    rintro d ⟨a,b,c,e⟩
    change w d%6=5 at c
    exact ⟨a,b,nonsquare c,by omega,by omega,e⟩
  have hg : {d ∈ G | (w d).minFac^3 ≤ w d}.ncard < G.ncard := h₁ m hm h₀
  let U := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ ¬IsSquare (w d) ∧
      w d < (w d).minFac^3}
  have hu : U.Nonempty := by
    by_contra hh
    have he : {d ∈ G | (w d).minFac^3 ≤ w d} = G := by
      ext d
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      exact le_of_not_gt (fun hl => hh ⟨d,h.1,h.2.1,h.2.2.1,hl⟩)
    rw [he] at hg
    exact hg.false
  let B := {z : ℕ × ℕ | ∃ t d : ℕ, z.1.Prime ∧ t.Prime ∧ z.1 < t ∧
      t < z.1^2 ∧ m^2 < z.1^3 ∧ ¬z.1 ∣ m ∧ ¬t ∣ m ∧
      (z.1%5=1 ∨ z.1%5=4) ∧ (t%5=1 ∨ t%5=4) ∧
      d+2 ≤ m ∧ d%2=m%2 ∧ 4*z.1*t+d^2=5*m^2 ∧ z.2=d/z.1}
  have hl : B.ncard < U.ncard := h₂ m hm hu
  have hd : B.ncard = {d ∈ U | ¬(w d).Prime}.ncard := residual_count hm
  rw [hd] at hl
  by_contra hh
  have he : {d ∈ U | ¬(w d).Prime} = U := by
    ext d
    exact ⟨fun h => h.1,fun h => ⟨h,fun hw => hh ⟨d,h.1,h.2.1,hw⟩⟩⟩
  rw [he] at hl
  exact hl.false

lemma prime_nonsquare {p : ℕ} (hp : p.Prime) : ¬IsSquare p := by
  rintro ⟨a,rfl⟩
  have ha : a ≠ 1 := by intro h; subst a; exact hp.ne_one rfl
  exact Nat.not_prime_mul ha ha hp

/-- Conversely, a genuine prime witness yields both strict inequalities. -/
theorem equivalence : OMA.R_oeis_a218654_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  have hs := difference_iff.mp h
  constructor
  · intro m hm w S G _
    obtain ⟨d,a,b,c⟩ := hs m hm
    change (w d).Prime at c
    have hf : G.Finite := (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
    have hw : m^2 < w d := (coordinates a b).2.2.2.2.1
    have hv : m < w d := by nlinarith
    have hg : d ∈ G := by
      refine ⟨a,b,prime_nonsquare c,?_,?_,?_⟩
      · obtain ⟨k,hk⟩ := c.odd_of_ne_two (by omega)
        omega
      · intro he
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three c).mp (Nat.dvd_of_mod_eq_zero he)
        omega
      intro r hr hd
      have ht := Nat.mem_primeFactors.mp (mem_filter.mp hr).1
      have he := (Nat.prime_dvd_prime_iff_eq ht.1 c).mp hd
      have hl := (Nat.le_of_dvd (primorial_pos _) ht.2.1).trans
        ((primorial_le_four_pow _).trans (Nat.pow_log_le_self 4 (by omega : m/48 ≠ 0)))
      omega
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh => (prime_survives c).not_ge (hh hg).2⟩
  intro m hm w U B _
  obtain ⟨d,a,b,c⟩ := hs m hm
  have hf : U.Finite := (Set.finite_Iio m).subset fun u hu => by
    have := hu.1
    exact show u < m by omega
  have hu : d ∈ U := ⟨a,b,prime_nonsquare c,prime_survives c⟩
  have hd : B.ncard = {d ∈ U | ¬(w d).Prime}.ncard := residual_count hm
  rw [hd]
  apply Set.ncard_lt_ncard _ hf
  exact ⟨fun _ h => h.1,fun hh => (hh hu).2 c⟩

end OMA.R_oeis_a218654_R1_H2_R2
