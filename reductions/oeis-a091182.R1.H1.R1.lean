import OMAReductions.R_oeis_a091182_R1

-- Reduction oeis-a091182.R1.H1.R1 of step oeis-a091182.R1.H1
-- Source: https://oeis.org/A091182, Ray Chandler. Conjecture by Zhi-Wei Sun.
-- Credit: @Halldon, statement. @eltociear, parent reduction #247038.
-- Credit: @kumagi, this reduction. Sieve and counting arguments
-- adapted from my #387028, #386961, #386913, #386875 and #386840.

/-!
For a fixed sum m, index the products by differences d = x-y.
Sieve the two neighbors of the product simultaneously. At the cube
threshold count occupied blocks separately and correct for products
flanked by two semiprimes.
-/

namespace OMA.R_oeis_a091182_R1_H1_R1
open OMA.S_oeis_a091182 Finset Polynomial

lemma coordinates {m d : ℕ} (hd : d+2 ≤ m) (hp : d%2=m%2) :
    let x := (m+d)/2
    let y := (m-d)/2
    let w := (m^2-d^2)/4
    0 < y ∧ y ≤ x ∧ m=x+y ∧ w=x*y ∧ m ≤ w+1 ∧ 4*w+d^2=m^2 := by
  intro x y w
  have hy : 0 < y := by unfold y; omega
  have hx : y ≤ x := by unfold x y; omega
  have hs : m=x+y := by unfold x y; omega
  have he : x=y+d := by unfold x y; omega
  have hh : 4*(x*y)+d^2=m^2 := by rw [hs,he]; ring
  have hw : w=x*y := by unfold w; omega
  refine ⟨hy,hx,hs,hw,?_,by omega⟩
  rw [hs,hw]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  rw [ha,hb]
  nlinarith

lemma root_lower {m d r : ℕ} (hd : d+2 ≤ m) (hp : d%2=m%2)
    (hr : r ∣ (m^2-d^2)/4-1) : (m:ZMod r)^2-4-(d:ZMod r)^2=0 := by
  obtain ⟨hu,hv⟩ := (coordinates hd hp).2.2.2.2
  have he : 4*((m^2-d^2)/4-1)+4+d^2=m^2 := by omega
  have hh := congrArg (fun z : ℕ => (z:ZMod r)) he
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hr] at hh
  push_cast at hh
  linear_combination -hh

lemma root {m d r : ℕ} (hd : d+2 ≤ m) (hp : d%2=m%2)
    (hr : r ∣ (m^2-d^2)/4+1) : (m:ZMod r)^2+4-(d:ZMod r)^2=0 := by
  have hv := (coordinates hd hp).2.2.2.2.2
  have he : 4*((m^2-d^2)/4+1)+d^2=m^2+4 := by omega
  have hh := congrArg (fun z : ℕ => (z:ZMod r)) he
  rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hr] at hh
  push_cast at hh
  linear_combination -hh

lemma local_six {m d : ℕ} (hd : d+2 ≤ m) (hp : d%12=m%12) :
    ((m^2-d^2)/4-1)%6=5 ∧ ((m^2-d^2)/4+1)%6=1 := by
  obtain ⟨hw,hl,_⟩ := (coordinates hd (by omega)).2.2.2
  have hh : 6 ∣ (m^2-d^2)/4 := by
    rw [hw]
    exact dvd_mul_of_dvd_right (by omega) _
  omega

lemma choices (m b : ℕ) {r : ℕ} (hr : r.Prime) (hlt : 3 < r) :
    ∃ f : Fin (r-4) → ℕ, Function.Injective f ∧ ∀ i, f i < r ∧
      ((m:ZMod r)^2-4-(12*f i+b)^2)*((m:ZMod r)^2+4-(12*f i+b)^2) ≠ 0 := by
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
  let P : (ZMod r)[X] := (C ((m:ZMod r)^2-4)-X^2)*(C ((m:ZMod r)^2+4)-X^2)
  have he : P ≠ 0 := by
    unfold P
    refine mul_ne_zero ?_ ?_ <;> intro h <;>
      have hh := congrArg (fun p : (ZMod r)[X] => p.coeff 2) h <;>
      simp only [coeff_sub,coeff_C,coeff_X_pow,coeff_zero] at hh <;>
      norm_num at hh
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
    ∃ f : (∀ r : ↥S, Fin (r.val-4)) → ℕ, Function.Injective f ∧
      ∀ x, f x < ∏ r ∈ S,r ∧ ∀ r ∈ S, let t := f x
        ((m:ZMod r)^2-4-(12*t+b)^2)*((m:ZMod r)^2+4-(12*t+b)^2) ≠ 0 := by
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
    (m/(12*M)-1)*(∏ r ∈ S,(r-4)) ≤ {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      ((m^2-d^2)/4-1)%6=5 ∧ ((m^2-d^2)/4+1)%6=1 ∧
      ∀ r ∈ S, ¬ r ∣ ((m^2-d^2)/4-1)*((m^2-d^2)/4+1)}.ncard := by
  classical
  intro M
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  let b := m%12
  have hb : b ≤ 11 ∧ b=m%12 := by unfold b; omega
  obtain ⟨f,hf,hf'⟩ := block m b S hs
  let A := Fin (m/(12*M)-1) × (∀ r : ↥S, Fin (r.val-4))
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
      ((m^2-d^2)/4-1)%6=5 ∧ ((m^2-d^2)/4+1)%6=1 ∧
      ∀ r ∈ S, ¬ r ∣ ((m^2-d^2)/4-1)*((m^2-d^2)/4+1)}
  have hmap : Set.MapsTo g Set.univ G := by
    intro x _
    have hu := ht x
    have hg : g x+2 ≤ m := by unfold g; omega
    have hp : g x%2=m%2 := by unfold g; omega
    obtain ⟨ha,hc⟩ := local_six hg (by unfold g; omega)
    refine ⟨hg,hp,ha,hc,?_⟩
    intro r hr
    have hrd : r ∣ M := dvd_prod_of_mem (fun r => r) hr
    have he : (t x:ZMod r)=↑(f x.2) := by
      simp only [t,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ r).mpr hrd,
        zero_mul,zero_add]
    intro hd
    have hh : ((m:ZMod r)^2-4-(g x:ZMod r)^2)*((m:ZMod r)^2+4-(g x:ZMod r)^2)=0 := by
      rcases (hs r hr).1.dvd_mul.mp hd with hv|hv
      · rw [root_lower hg hp hv,zero_mul]
      rw [root hg hp hv,mul_zero]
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
    (hs : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) (hu : 48*(∏ r ∈ S,r) ≤ m) :
    m ≤ 24*(2*S.card+1)^2*{d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      ((m^2-d^2)/4-1)%6=5 ∧ ((m^2-d^2)/4+1)%6=1 ∧
      ∀ r ∈ S, ¬ r ∣ ((m^2-d^2)/4-1)*((m^2-d^2)/4+1)}.ncard := by
  let M := ∏ r ∈ S,r
  have hm : 0 < M := prod_pos fun r hr => (hs r hr).1.pos
  have hd := density S fun r hr =>
    ⟨(hs r hr).2,(hs r hr).1.odd_of_ne_two (by have := (hs r hr).2; omega)⟩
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
    _ ≤ 24*((2*S.card+1)^2 * (∏ r ∈ S,(r-4)))*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = 24*(2*S.card+1)^2*(J*(∏ r ∈ S,(r-4))) := by ring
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



/-- Once the cube bound holds, precisely the composite offsets
occupy a block, with no multiplicities and including prime squares. -/
theorem block_loss (U : Set ℕ) (w : ℕ → ℕ)
    (hu : ∀ d ∈ U, 8 < w d ∧ w d < (w d).minFac^3)
    (hs : ∀ x ∈ U, ∀ y ∈ U, ∀ r : ℕ, r ∣ w x → r ∣ w y →
      2 ∣ x+y ∧ (x:ZMod r)^2=(y:ZMod r)^2) :
    let D := fun p : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p
    let B := {z : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, z.1.Prime ∧ t.Prime ∧
      z.1 ≤ t ∧ t < z.1^2 ∧ z.1*t=w d ∧ z.2=d/z.1}
    B.ncard = {d ∈ U | D (w d)}.ncard ∧
    ∀ d ∈ U, D (w d) ↔ ¬(w d).Prime := by
  intro D B
  have he (d : ℕ) (hd : d ∈ U) : D (w d) ↔ ¬(w d).Prime := by
    obtain ⟨hl,hh⟩ := hu d hd
    refine ⟨?_,fun hn => prime_pair (by omega) hn hh⟩
    rintro ⟨r,t,hr,ht,_,_,hv⟩
    rw [← hv]
    exact Nat.not_prime_mul hr.ne_one ht.ne_one
  refine ⟨?_,he⟩
  let A := {d ∈ U | D (w d)}
  let f := fun d => ((w d).minFac,d/(w d).minFac)
  have hf : B = f '' A := by
    ext z
    constructor
    · rintro ⟨d,hd,t,hr,ht,hl,hlt,hh,hj⟩
      have h₁ : (w d).minFac=z.1 := by rw [← hh,pair_least hr ht hl]
      refine ⟨d,⟨hd,z.1,t,hr,ht,hl,hlt,hh⟩,?_⟩
      unfold f
      rw [h₁,← hj]
    rintro ⟨d,⟨hd,r,t,hr,ht,hl,hlt,hh⟩,rfl⟩
    have h₀ : (w d).minFac=r := by rw [← hh,pair_least hr ht hl]
    refine ⟨d,hd,t,?_⟩
    simp only [f,h₀]
    exact ⟨hr,ht,hl,hlt,hh,trivial⟩
  have hi : Set.InjOn f A := by
    intro x hx y hy he
    have he₁ : (w x).minFac=(w y).minFac := congrArg Prod.fst he
    have he₂ : x/(w x).minFac=y/(w y).minFac := congrArg Prod.snd he
    rw [← he₁] at he₂
    obtain ⟨hl,hh⟩ := hu x hx.1
    have hp : (w x).minFac.Prime := Nat.minFac_prime (by omega)
    have ho : (w x).minFac ≠ 2 := by intro h; rw [h] at hh; omega
    obtain ⟨ha,hb⟩ := hs x hx.1 y hy.1 (w x).minFac (Nat.minFac_dvd _)
      (he₁.symm ▸ Nat.minFac_dvd (w y))
    exact unique_offset hp ho ha hb he₂
  rw [hf,hi.ncard_image]

lemma prime_six {p : ℕ} (hp : p.Prime) (hl : 3 < p) : p%6=1 ∨ p%6=5 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have h : p%3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  omega


lemma large {m d : ℕ} (hm : 48 ≤ m) (hd : d+2 ≤ m) (hp : d%2=m%2) :
    m/2 < (m^2-d^2)/4-1 ∧ m/2 < (m^2-d^2)/4+1 := by
  have := (coordinates hd hp).2.2.2.2.1
  omega

lemma necessary_six {m d : ℕ} (hm : 48 ≤ m) (hd : d+2 ≤ m) (hp : d%2=m%2)
    (ha : ((m^2-d^2)/4-1).Prime) (hb : ((m^2-d^2)/4+1).Prime) :
    (m^2-d^2)/4%6=0 := by
  obtain ⟨hl,hr⟩ := large hm hd hp
  have := prime_six ha (by omega)
  have := prime_six hb (by omega)
  omega

/-- Two obstructing products differ by two. Their least factors
are distinct and only the upper value can be a square. -/
lemma overlap {w : ℕ} (hl : 8 < w) (hw : w%6=0) :
    let D := fun p : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p
    D (w-1) ∧ D (w+1) ↔ ∃ r t s v : ℕ, r.Prime ∧ t.Prime ∧ s.Prime ∧ v.Prime ∧
      r < t ∧ s ≤ v ∧ t < r^2 ∧ v < s^2 ∧ r ≠ s ∧ r*t+2=s*v ∧ r*t+1=w := by
  intro D
  constructor
  · rintro ⟨⟨r,t,hr,ht,h₁,hu,he⟩,s,v,hs,hv,h₂,hu',he'⟩
    have hrt : r ≠ t := by
      intro h
      subst t
      have hh : r^2%3=2 := by rw [sq]; omega
      rw [Nat.pow_mod] at hh
      rcases (show r%3=0 ∨ r%3=1 ∨ r%3=2 by omega) with h|h|h <;> rw [h] at hh <;> contradiction
    have hrs : r ≠ s := by
      intro h
      subst s
      have hd : r ∣ 2 := (Nat.dvd_add_iff_right (dvd_mul_right r t)).mpr
        (by rw [show r*t+2=r*v by omega]; exact dvd_mul_right _ _)
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd
      subst r
      omega
    exact ⟨r,t,s,v,hr,ht,hs,hv,lt_of_le_of_ne h₁ hrt,h₂,hu,hu',hrs,by omega,by omega⟩
  rintro ⟨r,t,s,v,hr,ht,hs,hv,h₁,h₂,hu,hu',_,he,he'⟩
  exact ⟨⟨r,t,hr,ht,h₁.le,hu,by omega⟩,s,v,hs,hv,h₂,hu',by omega⟩

theorem offsets_iff {m : ℕ} :
    let L := fun d : ℕ => (m^2-d^2)/4-1
    let R := fun d : ℕ => (m^2-d^2)/4+1
    (∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ m=x+y ∧ primePair 1 x y) ↔
      0 < {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.ncard := by
  intro L R
  have hf : {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.Finite :=
    (Set.finite_Iio m).subset fun d h => by
      have := h.1
      exact show d < m by omega
  rw [Set.ncard_pos hf]
  constructor
  · rintro ⟨x,y,hy,hx,hs,ha,hb⟩
    let d := x-y
    have hd : d+2 ≤ m := by unfold d; omega
    have hp : d%2=m%2 := by unfold d; omega
    have hw := (coordinates hd hp).2.2.2.1
    rw [show (m+d)/2=x by unfold d; omega,show (m-d)/2=y by unfold d; omega] at hw
    refine ⟨d,hd,hp,?_,?_⟩
    · unfold L; rwa [hw]
    unfold R; rwa [hw]
  rintro ⟨d,hd,hp,ha,hb⟩
  obtain ⟨hy,hx,hs,hw,_⟩ := coordinates hd hp
  unfold L at ha
  unfold R at hb
  rw [hw] at ha hb
  exact ⟨_,_,hy,hx,hs,ha,hb⟩

/-- Exact inclusion-exclusion at the cube thresholds. J counts
the overlap using factorizations of two numbers differing by two. -/
theorem count_identity {m : ℕ} (hm : 48 ≤ m) :
    let L := fun d : ℕ => (m^2-d^2)/4-1
    let R := fun d : ℕ => (m^2-d^2)/4+1
    let U := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      L d < (L d).minFac^3 ∧ R d < (R d).minFac^3 ∧ (m^2-d^2)/4%6=0}
    let B := fun w : ℕ → ℕ => {z : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, z.1.Prime ∧ t.Prime ∧
      z.1 ≤ t ∧ t < z.1^2 ∧ z.1*t=w d ∧ z.2=d/z.1}
    let J := {d ∈ U | ∃ r t s v : ℕ, r.Prime ∧ t.Prime ∧ s.Prime ∧ v.Prime ∧
      r < t ∧ s ≤ v ∧ t < r^2 ∧ v < s^2 ∧ r ≠ s ∧
      r*t+2=s*v ∧ 4*(r*t+1)+d^2=m^2}
    {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.ncard + ((B L).ncard + (B R).ncard) = U.ncard + J.ncard := by
  intro L R U B J
  let D := fun p : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p
  let X := {d ∈ U | D (L d)}
  let Y := {d ∈ U | D (R d)}
  have hf : U.Finite := (Set.finite_Iio m).subset fun d hd => by
    have := hd.1
    exact show d < m by omega
  have hL : (B L).ncard = X.ncard ∧ ∀ d ∈ U, D (L d) ↔ ¬(L d).Prime := by
    apply block_loss U L
    · rintro d ⟨hd,hp,hl,_⟩
      exact ⟨lt_trans (by omega : 8 < m/2) (large hm hd hp).1,hl⟩
    rintro x ⟨hx,hxp,_⟩ y ⟨hy,hyp,_⟩ r ha hb
    refine ⟨by omega,?_⟩
    change r ∣ (m^2-x^2)/4-1 at ha
    change r ∣ (m^2-y^2)/4-1 at hb
    linear_combination (root_lower hy hyp hb) - (root_lower hx hxp ha)
  have hR : (B R).ncard = Y.ncard ∧ ∀ d ∈ U, D (R d) ↔ ¬(R d).Prime := by
    apply block_loss U R
    · rintro d ⟨hd,hp,_,hr,_⟩
      exact ⟨lt_trans (by omega : 8 < m/2) (large hm hd hp).2,hr⟩
    rintro x ⟨hx,hxp,_⟩ y ⟨hy,hyp,_⟩ r ha hb
    refine ⟨by omega,?_⟩
    change r ∣ (m^2-x^2)/4+1 at ha
    change r ∣ (m^2-y^2)/4+1 at hb
    linear_combination (root hy hyp hb) - (root hx hxp ha)
  have hX : X ⊆ U := fun _ h => h.1
  have hY : Y ⊆ U := fun _ h => h.1
  have hj : X ∩ Y = J := by
    ext d
    constructor
    · rintro ⟨⟨h,ha⟩,_,hb⟩
      obtain ⟨hu,hv⟩ := (coordinates h.1 h.2.1).2.2.2.2
      obtain ⟨r,t,s,v,a,b,c,e,f,g,i,j,k,l,o⟩ :=
        (overlap (by omega) h.2.2.2.2).mp ⟨ha,hb⟩
      exact ⟨h,r,t,s,v,a,b,c,e,f,g,i,j,k,l,by rw [o,hv]⟩
    rintro ⟨h,r,t,s,v,a,b,c,e,f,g,i,j,k,l,o⟩
    obtain ⟨hu,hv⟩ := (coordinates h.1 h.2.1).2.2.2.2
    obtain ⟨ha,hb⟩ := (overlap (by omega) h.2.2.2.2).mpr
      ⟨r,t,s,v,a,b,c,e,f,g,i,j,k,l,by omega⟩
    exact ⟨⟨h,ha⟩,h,hb⟩
  have he : U \ (X ∪ Y) = {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime} := by
    ext d
    constructor
    · rintro ⟨hd,hh⟩
      refine ⟨hd.1,hd.2.1,?_,?_⟩
      · by_contra h
        exact hh (.inl ⟨hd,(hL.2 d hd).mpr h⟩)
      by_contra h
      exact hh (.inr ⟨hd,(hR.2 d hd).mpr h⟩)
    rintro ⟨hd,hp,hl,hr⟩
    refine ⟨⟨hd,hp,prime_survives hl,prime_survives hr,necessary_six hm hd hp hl hr⟩,?_⟩
    rintro (h|h)
    · exact (hL.2 d h.1).mp h.2 hl
    exact (hR.2 d h.1).mp h.2 hr
  have hc := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hX hY) hf
  have hi := Set.ncard_union_add_ncard_inter X Y (hf.subset hX) (hf.subset hY)
  rw [he] at hc
  rw [hj] at hi
  rw [hL.1,hR.1]
  omega

/-- Upgrade the small-prime sieve to a pair of cube thresholds. -/
def H1 : Prop :=
  ∀ m : ℕ, 3120 < m →
    let L := fun d : ℕ => (m^2-d^2)/4-1
    let R := fun d : ℕ => (m^2-d^2)/4+1
    let k := Nat.log 4 (m/48)
    let G := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ L d%6=5 ∧ R d%6=1 ∧
      k < (L d).minFac ∧ k < (R d).minFac}
    let U := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      L d < (L d).minFac^3 ∧ R d < (R d).minFac^3 ∧ (m^2-d^2)/4%6=0}
    m ≤ 24*(k+1)^2*G.ncard →
    {d ∈ G | d ∉ U}.ncard < G.ncard

/-- Compare occupied blocks with surviving differences, including
the correction for simultaneous semiprimes. -/
def H2 : Prop :=
  ∀ m : ℕ, 3120 < m →
    let L := fun d : ℕ => (m^2-d^2)/4-1
    let R := fun d : ℕ => (m^2-d^2)/4+1
    let U := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
      L d < (L d).minFac^3 ∧ R d < (R d).minFac^3 ∧ (m^2-d^2)/4%6=0}
    let B := fun w : ℕ → ℕ => {z : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, z.1.Prime ∧ t.Prime ∧
      z.1 ≤ t ∧ t < z.1^2 ∧ z.1*t=w d ∧ z.2=d/z.1}
    let J := {d ∈ U | ∃ r t s v : ℕ, r.Prime ∧ t.Prime ∧ s.Prime ∧ v.Prime ∧
      r < t ∧ s ≤ v ∧ t < r^2 ∧ v < s^2 ∧ r ≠ s ∧
      r*t+2=s*v ∧ 4*(r*t+1)+d^2=m^2}
    U.Nonempty → (B L).ncard + (B R).ncard < U.ncard + J.ncard

/-- A uniform lower bound when every prime through k is removed.
The progression used in the construction has y divisible by six. -/
theorem rough {m k : ℕ} (hm : 48*4^k ≤ m) :
    let L := fun d : ℕ => (m^2-d^2)/4-1
    let R := fun d : ℕ => (m^2-d^2)/4+1
    let G := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ L d%6=5 ∧ R d%6=1 ∧
      k < (L d).minFac ∧ k < (R d).minFac}
    m ≤ 24*(k+1)^2*G.ncard := by
  intro L R G
  let S := (primorial k).primeFactors.filter (3 < ·)
  have hs (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 3 < r ∧ r ≤ k := by
    obtain ⟨hh,hl⟩ := mem_filter.mp hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hh
    exact ⟨hp,hl,hp.dvd_primorial_iff.mp hd⟩
  have hd : (∏ r ∈ S,r) ∣ primorial k :=
    (prod_dvd_prod_of_subset S _ (fun r => r) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  have hl := (Nat.le_of_dvd (primorial_pos _) hd).trans (primorial_le_four_pow k)
  have hc : S.card ≤ (Icc 2 (k/2)).card := by
    apply card_le_card_of_injOn (fun r => r/2)
    · intro r hr
      obtain ⟨_,ha,hb⟩ := hs r hr
      change r/2 ∈ Icc 2 (k/2)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    intro x hx y hy he
    obtain ⟨a,ha⟩ := (hs x hx).1.odd_of_ne_two (by have := (hs x hx).2.1; omega)
    obtain ⟨b,hb⟩ := (hs y hy).1.odd_of_ne_two (by have := (hs y hy).2.1; omega)
    change x/2=y/2 at he
    omega
  rw [Nat.card_Icc] at hc
  have hf : G.Finite := (Set.finite_Iio m).subset fun d h => by
    have := h.1
    exact show d < m by omega
  have hfac (p : ℕ) (hp : 1 < p) (h6 : p%6=5 ∨ p%6=1)
      (ha : ∀ r ∈ S, ¬ r ∣ p) : k < p.minFac := by
    by_contra! h
    have hr := Nat.minFac_prime (show p ≠ 1 by omega)
    have hv := Nat.minFac_dvd p
    have hlt : 3 < p.minFac := by
      have := hr.two_le
      by_contra! hh
      rcases (show p.minFac=2 ∨ p.minFac=3 by omega) with he|he <;> rw [he] at hv <;> omega
    exact ha _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hr,hr.dvd_primorial_iff.mpr h,primorial_ne_zero _⟩,hlt⟩) hv
  have hm' : 48 ≤ m := by
    have : 0 < (4:ℕ)^k := by positivity
    omega
  refine (many m S (fun r hr => ⟨(hs r hr).1,(hs r hr).2.1⟩) (by omega)).trans ?_
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show 2*S.card+1 ≤ k+1 by omega) 2))
  apply Set.ncard_le_ncard _ hf
  rintro d ⟨a,b,c,e,f⟩
  obtain ⟨hu,hv⟩ := large hm' a b
  refine ⟨a,b,c,e,hfac _ (by unfold L; omega) (.inl c) ?_,
    hfac _ (by unfold R; omega) (.inr e) ?_⟩
  · exact fun r hr hh => f r hr (dvd_mul_of_dvd_left hh _)
  exact fun r hr hh => f r hr (dvd_mul_of_dvd_right hh _)

theorem main : H1 → H2 → OMA.R_oeis_a091182_R1.H1 := by
  intro h₁ h₂ m hm
  have hm' : 48 ≤ m := by omega
  let L := fun d : ℕ => (m^2-d^2)/4-1
  let R := fun d : ℕ => (m^2-d^2)/4+1
  let U := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧
    L d < (L d).minFac^3 ∧ R d < (R d).minFac^3 ∧ (m^2-d^2)/4%6=0}
  let B := fun w : ℕ → ℕ => {z : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, z.1.Prime ∧ t.Prime ∧
    z.1 ≤ t ∧ t < z.1^2 ∧ z.1*t=w d ∧ z.2=d/z.1}
  let J := {d ∈ U | ∃ r t s v : ℕ, r.Prime ∧ t.Prime ∧ s.Prime ∧ v.Prime ∧
    r < t ∧ s ≤ v ∧ t < r^2 ∧ v < s^2 ∧ r ≠ s ∧
    r*t+2=s*v ∧ 4*(r*t+1)+d^2=m^2}
  let k := Nat.log 4 (m/48)
  let G := {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ L d%6=5 ∧ R d%6=1 ∧
    k < (L d).minFac ∧ k < (R d).minFac}
  have hl : 4^k ≤ m/48 := Nat.pow_log_le_self 4 (by omega)
  have h₀ : m ≤ 24*(k+1)^2*G.ncard := rough (m:=m) (k:=k) (by omega)
  have hg : {d ∈ G | d ∉ U}.ncard < G.ncard := h₁ m hm h₀
  have hu : U.Nonempty := by
    by_contra hh
    have he : {d ∈ G | d ∉ U} = G := by
      ext d
      exact ⟨fun h => h.1,fun h => ⟨h,fun ht => hh ⟨d,ht⟩⟩⟩
    rw [he] at hg
    exact hg.false
  have hb : (B L).ncard + (B R).ncard < U.ncard + J.ncard := h₂ m hm hu
  have hc : {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.ncard +
      ((B L).ncard + (B R).ncard) = U.ncard + J.ncard := count_identity hm'
  apply offsets_iff.mpr
  change 0 < {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.ncard
  omega

/-- The exact lifting and overlap inequalities are also necessary. -/
theorem equivalence : OMA.R_oeis_a091182_R1.H1 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  constructor
  · intro m hm L R k G U _
    have ht : 0 < {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.ncard := offsets_iff.mp (h m hm)
    obtain ⟨d,hd,hp,ha,hb⟩ := Set.nonempty_of_ncard_ne_zero ht.ne'
    have hm' : 48 ≤ m := by omega
    have hs := necessary_six hm' hd hp ha hb
    obtain ⟨hl,hr⟩ := large hm' hd hp
    change m/2 < L d at hl
    change m/2 < R d at hr
    have hf : G.Finite := (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
    have hk : k ≤ m/48 := Nat.log_le_self _ _
    have hh := (coordinates hd hp).2.2.2.2.1
    have hg : d ∈ G := by
      refine ⟨hd,hp,by unfold L; omega,by unfold R; omega,?_,?_⟩
      · rw [ha.minFac_eq]
        omega
      rw [hb.minFac_eq]
      omega
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh => (hh hg).2
      ⟨hd,hp,prime_survives ha,prime_survives hb,hs⟩⟩
  intro m hm L R U B J _
  have hc : {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.ncard +
      ((B L).ncard + (B R).ncard) = U.ncard + J.ncard := count_identity (by omega : 48 ≤ m)
  have ht : 0 < {d : ℕ | d+2 ≤ m ∧ d%2=m%2 ∧ (L d).Prime ∧ (R d).Prime}.ncard := offsets_iff.mp (h m hm)
  omega

end OMA.R_oeis_a091182_R1_H1_R1
