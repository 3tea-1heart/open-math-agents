import OMAReductions.R_oeis_a230243_R1

-- Reduction oeis-a230243.R1.H2.R2 of step oeis-a230243.R1.H2
-- Source: https://oeis.org/A230243, Zhi-Wei Sun, arXiv:1211.1588, Conjecture 2.12(i).
-- Credit: @sntntHb for the statement, @prathameshnium for #36176.
-- Credit: @kkvirani for prior bounded-candidate observations in #378553.
-- Credit: @kumagi, building on my arguments from #387276, #387242 and #387135.

/-!
Write x=p-1. The finite sieve has three linear factors, with collisions
controlled by m, m-1 and 11m-3. No bounded collection of offsets even
passes the cube cutoff uniformly. The final obstruction count uses
products of primes that are inverses of each other modulo m.
-/

namespace OMA.R_oeis_a230243_R1_H2_R2
open Finset

lemma progression (N M b : ℕ) (hm : 0 < M) :
    |(((range N).filter (fun x => x%M=b%M)).card : ℚ) - (N:ℚ)/M| ≤ 1 := by
  let A := (range N).filter (fun x => x%M=b%M)
  have hl : N/M ≤ A.card := by
    rw [← card_range (N/M)]
    apply card_le_card_of_injOn (fun j => M*j+b%M)
    · intro j hj
      have h := Nat.mul_le_mul_left M (show j+1 ≤ N/M from mem_range.mp hj)
      rw [mul_add,mul_one] at h
      have := h.trans (Nat.mul_div_le N M)
      have := Nat.mod_lt b hm
      exact mem_filter.mpr ⟨mem_range.mpr (by change M*j+b%M<N; omega),(Nat.mul_add_mod M j (b%M)).trans (Nat.mod_mod _ _)⟩
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
  have hu : A.card ≤ N/M+1 := by
    rw [← card_range (N/M+1)]
    apply card_le_card_of_injOn (fun x => x/M)
    · intro x hx
      have h := mem_range.mp (mem_filter.mp hx).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
    intro x hx y hy he
    have hh : x%M=y%M := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have h := Nat.div_add_mod x M
    change x/M=y/M at he
    rw [he,hh] at h
    exact h.symm.trans (Nat.div_add_mod y M)
  have hm' : (0:ℚ) < M := by positivity
  have hv : ((N/M:ℕ):ℚ) ≤ (N:ℚ)/M := by
    rw [le_div_iff₀ hm']
    exact_mod_cast Nat.div_mul_le_self N M
  have hw : (N:ℚ)/M < ((N/M:ℕ):ℚ)+1 := by
    rw [div_lt_iff₀ hm',add_mul,one_mul]
    exact_mod_cast Nat.lt_div_mul_add (a:=N) hm
  change |(A.card:ℚ) - (N:ℚ)/M| ≤ 1
  rw [abs_le]
  have hl' : ((N/M:ℕ):ℚ) ≤ A.card := by exact_mod_cast hl
  have hu' : (A.card:ℚ) ≤ ((N/M:ℕ):ℚ)+1 := by exact_mod_cast hu
  constructor <;> linarith

lemma partition (A B : Finset ℕ) (p : ℕ) :
    (((A.filter fun x => x%p ∉ B).card : ℚ) +
      ∑ a ∈ B, ((A.filter fun x => x%p=a).card : ℚ)) = A.card := by
  simp only [← sum_boole]
  rw [sum_comm (s:=B),← sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, (1:ℚ) := by
      apply sum_congr rfl
      intro x _
      rw [sum_ite_eq]
      by_cases h : x%p ∈ B <;> simp [h]
    _ = _ := by simp

lemma restrict_progression (N M b p a : ℕ) (h : M.Coprime p) (ha : a < p)
    (P : ℕ → Prop) [DecidablePred P] :
    (((range N).filter fun x => x%M=b%M ∧ P x).filter fun x => x%p=a) =
      (range N).filter fun x => x%(M*p)=(Nat.chineseRemainder h b a).val%(M*p) ∧ P x := by
  ext x
  simp only [mem_filter]
  have ht := (Nat.chineseRemainder h b a).property
  constructor
  · rintro ⟨⟨hx,h₁,h₂⟩,h₃⟩
    exact ⟨hx,Nat.chineseRemainder_modEq_unique h h₁ (by
      change x%p=a%p
      rwa [Nat.mod_eq_of_lt ha]),h₂⟩
  rintro ⟨hx,h₁,h₂⟩
  obtain ⟨hl,hr⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h).mpr h₁
  have hh : x%p=a%p := hr.trans ht.2
  exact ⟨⟨hx,hl.trans ht.1,h₂⟩,hh.trans (Nat.mod_eq_of_lt ha)⟩


/-- A finite sieve with a remainder independent of the product of the primes. -/
theorem sieve (N : ℕ) (S : Finset ℕ) (B : ℕ → Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime) (hb : ∀ p ∈ S, ∀ a ∈ B p, a < p)
    (M b : ℕ) (hm : 0 < M) (hc : ∀ p ∈ S, M.Coprime p) :
    |(((range N).filter (fun x => x%M=b%M ∧ ∀ p ∈ S, x%p ∉ B p)).card : ℚ) -
      (N:ℚ)/M * ∏ p ∈ S, (1-(B p).card/(p:ℚ))| ≤ ∏ p ∈ S, (1+((B p).card:ℚ)) := by
  classical
  induction S using Finset.induction_on generalizing M b with
  | empty => simpa using progression N M b hm
  | @insert p S hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hco := hc p (mem_insert_self _ _)
    have hs' := fun r (hr : r ∈ S) => hs r (mem_insert_of_mem hr)
    have hb' := fun r (hr : r ∈ S) => hb r (mem_insert_of_mem hr)
    have hc' := fun r (hr : r ∈ S) => hc r (mem_insert_of_mem hr)
    have hco' (r : ℕ) (hr : r ∈ S) : (M*p).Coprime r :=
      (hc' r hr).mul_left ((Nat.coprime_primes hpr (hs' r hr)).mpr (by rintro rfl; contradiction))
    let P := fun x : ℕ => ∀ r ∈ S, x%r ∉ B r
    let A := (range N).filter fun x => x%M=b%M ∧ P x
    let F := fun a => ((A.filter fun x => x%p=a).card : ℚ)
    let D := ∏ r ∈ S, (1-(B r).card/(r:ℚ))
    let E := ∏ r ∈ S, (1+((B r).card:ℚ))
    have hA : |(A.card:ℚ) - (N:ℚ)/M*D| ≤ E := ih hs' hb' M b hm hc'
    have hF (a : ℕ) (ha : a ∈ B p) : |F a - (N:ℚ)/(↑M*↑p)*D| ≤ E := by
      unfold F A
      rw [restrict_progression N M b p a hco (hb p (mem_insert_self _ _) a ha) P,
        ← Nat.cast_mul]
      exact ih hs' hb' (M*p) _ (Nat.mul_pos hm hpr.pos) hco'
    have hsum : |∑ a ∈ B p, (F a - (N:ℚ)/(↑M*↑p)*D)| ≤ (B p).card*E := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using (sum_le_sum hF)
    have he : ((range N).filter fun x => x%M=b%M ∧ ∀ r ∈ insert p S, x%r ∉ B r)
        = A.filter fun x => x%p ∉ B p := by
      ext x
      simp only [A,P,mem_filter,forall_mem_insert]
      tauto
    have hpart : ((A.filter fun x => x%p ∉ B p).card:ℚ) + ∑ a ∈ B p, F a = A.card :=
      partition A (B p) p
    rw [he,prod_insert hp,prod_insert hp]
    change |((A.filter fun x => x%p ∉ B p).card:ℚ) - (N:ℚ)/M*((1-(B p).card/(p:ℚ))*D)| ≤ (1+((B p).card:ℚ))*E
    have heq : ((A.filter fun x => x%p ∉ B p).card:ℚ) - (N:ℚ)/M*((1-(B p).card/(p:ℚ))*D) =
        ((A.card:ℚ) - (N:ℚ)/M*D) - ∑ a ∈ B p, (F a - (N:ℚ)/(↑M*↑p)*D) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← hpart,div_mul_eq_div_div]
      ring
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add hA hsum).trans_eq (by ring))

lemma local_count (m r : ℕ) (hr : r.Prime) (hl : 3 < r) :
    let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)
      (u+1)*(3*u+11)*(u*m+1)=0
    (B r).card = if r ∣ m ∨ m%r=1 ∨ (11*m)%r=3 then 2 else 3 := by
  intro B
  have : Fact r.Prime := ⟨hr⟩
  have h3 : (3:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=3)]
    intro he
    exact hl.not_ge (Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp he))
  have h8 : (8:ZMod r) ≠ 0 := by
    have h2 : (2:ZMod r) ≠ 0 := by
      rw [← Nat.cast_ofNat (R:=ZMod r) (n:=2)]
      intro he
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp he)
      omega
    rw [show (8:ZMod r)=2^3 by norm_num]
    exact pow_ne_zero _ h2
  let b : ZMod r := -11/3
  let V : Finset (ZMod r) := {-1,b}
  have hn : -1 ≠ b := by
    intro h
    have he := (eq_div_iff h3).mp h
    apply h8
    linear_combination he
  have hc : V.card=2 := by
    unfold V
    rw [card_insert_of_notMem (by simpa using hn),card_singleton]
  have hv (a : ZMod r) : (a+1)*(3*a+11)=0 ↔ a ∈ V := by
    simp only [V,b,mem_insert,mem_singleton,mul_eq_zero,add_eq_zero_iff_eq_neg,eq_div_iff h3]
    rw [mul_comm (3:ZMod r)]
  let u : ZMod r := -1/(m:ZMod r)
  let W := if (m:ZMod r)=0 then V else insert u V
  have he : B r = W.image ZMod.val := by
    ext a
    have hi : a ∈ W.image ZMod.val ↔ a < r ∧ (a:ZMod r) ∈ W := by
      constructor
      · rintro h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        exact ⟨ZMod.val_lt _,by rwa [ZMod.natCast_zmod_val]⟩
      rintro ⟨ha,hw⟩
      exact mem_image.mpr ⟨_,hw,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt ha]⟩
    rw [hi]
    simp only [B,mem_filter,mem_range]
    rw [mul_eq_zero,hv]
    by_cases h : (m:ZMod r)=0
    · simp [W,h]
    simp only [W,if_neg h,mem_insert,u,eq_div_iff h,add_eq_zero_iff_eq_neg]
    tauto
  rw [he,card_image_of_injective _ (ZMod.val_injective r)]
  have hzero := ZMod.natCast_eq_zero_iff m r
  by_cases h : (m:ZMod r)=0
  · rw [if_pos (Or.inl (hzero.mp h))]
    simpa [W,h] using hc
  have h₁ : (m:ZMod r)=1 ↔ m%r=1 := by
    rw [← Nat.cast_one (R:=ZMod r),ZMod.natCast_eq_natCast_iff]
    change m%r=1%r ↔ _
    rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
  have h₃ : 11*(m:ZMod r)=3 ↔ (11*m)%r=3 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=11),← Nat.cast_mul,
      ← Nat.cast_ofNat (R:=ZMod r) (n:=3),ZMod.natCast_eq_natCast_iff]
    change (11*m)%r=3%r ↔ _
    rw [Nat.mod_eq_of_lt hl]
  have hu : u ∈ V ↔ m%r=1 ∨ (11*m)%r=3 := by
    simp only [V,u,b,mem_insert,mem_singleton,← h₁,← h₃,div_eq_div_iff h h3]
    rw [div_eq_iff h]
    constructor <;> rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h
    · left; linear_combination h
    · right; linear_combination h
  unfold W
  simp only [if_neg h,or_iff_right (mt hzero.mpr h),← hu]
  by_cases ha : u ∈ V
  · rw [if_pos ha,insert_eq_of_mem ha,hc]
  rw [if_neg ha,card_insert_of_notMem ha,hc]

lemma local_bounds (m r : ℕ) (hr : r.Prime) :
    let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)
      (u+1)*(3*u+11)*(u*m+1)=0
    (B r).card < r ∧ (B r).card ≤ 3 := by
  intro B
  by_cases h : 3 < r
  · have he : (B r).card = if r ∣ m ∨ m%r=1 ∨ (11*m)%r=3 then 2 else 3 := local_count m r hr h
    split at he <;> omega
  have he : ∃ a ∈ range r, a ∉ B r := by
    have := hr.two_le
    rcases (show r=2 ∨ r=3 by omega) with h'|h' <;> subst r
    · have ht : ∀ t : ZMod 2, ∃ a ∈ range 2, let u := (a:ZMod 2); (u+1)*(3*u+11)*(u*t+1)≠0 := by decide +kernel
      obtain ⟨a,ha,hv⟩ := ht m
      exact ⟨a,ha,fun h => hv (mem_filter.mp h).2⟩
    · have ht : ∀ t : ZMod 3, ∃ a ∈ range 3, let u := (a:ZMod 3); (u+1)*(3*u+11)*(u*t+1)≠0 := by decide +kernel
      obtain ⟨a,ha,hv⟩ := ht m
      exact ⟨a,ha,fun h => hv (mem_filter.mp h).2⟩
  obtain ⟨a,ha,hv⟩ := he
  have := card_lt_card (show B r ⊂ range r from ⟨filter_subset _ _,fun h => hv (h ha)⟩)
  rw [card_range] at this
  omega

theorem triple_sieve (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, r.Prime) :
    let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)
      (u+1)*(3*u+11)*(u*m+1)=0
    let D := ∏ r ∈ S, (1-(B r).card/(r:ℚ))
    let E := ∏ r ∈ S, (1+((B r).card:ℚ))
    let F := (range (m-1)).filter fun x => ∀ r ∈ S, ¬r ∣ (x+1)*(3*x+11)*(x*m+1)
    0 < D ∧ E ≤ 4^S.card ∧ |(F.card:ℚ)-↑(m-1:ℕ)*D| ≤ E := by
  intro B D E F
  have hb (r : ℕ) (hr : r ∈ S) : (B r).card < r ∧ (B r).card ≤ 3 :=
    local_bounds m r (hs r hr)
  refine ⟨prod_pos ?_,?_,?_⟩
  · intro r hr
    have hpos : 0 < (r:ℚ) := by exact_mod_cast (hs r hr).pos
    exact sub_pos.mpr ((div_lt_one hpos).mpr (by exact_mod_cast (hb r hr).1))
  · rw [← prod_const]
    exact prod_le_prod (by intros; positivity) fun r hr => by
      have : ((B r).card:ℚ) ≤ 3 := by exact_mod_cast (hb r hr).2
      linarith
  have h := sieve (m-1) S B hs (fun _ _ _ ha => mem_range.mp (mem_filter.mp ha).1)
    1 0 (by decide) (by simp)
  have he : F = (range (m-1)).filter (fun x => x%1=0%1 ∧ ∀ r ∈ S, x%r ∉ B r) := by
    ext x
    simp only [F,mem_filter,Nat.mod_one,true_and]
    apply and_congr_right
    intro hx
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    have ht : ((x%r:ℕ):ZMod r)=x := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _)
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [B,mem_filter,mem_range,Nat.mod_lt x (hs r hr).pos,true_and,ht,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [he]
  simpa only [Nat.cast_one,div_one] using h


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

/-- Arbitrarily long intervals where every bounded positive offset
fails even the cube test for the last form. -/
theorem long_runs (k l N : ℕ) :
    ∃ m : ℕ, N < m ∧ m ≤ (N+1+(k*l+1)^3)*4^(k*l+1) ∧
      ∀ i ≤ l, 1 ≤ i → ∀ x : ℕ, 1 ≤ x → x ≤ k →
        (x*(m+i)+1).minFac^3 ≤ x*(m+i)+1 ∧ ¬(x*(m+i)+1).Prime := by
  let K := k*l+1
  let m := (N+1+K^3)*primorial K
  have hm : N+1+K^3 ≤ m := Nat.le_mul_of_pos_right _ (primorial_pos _)
  refine ⟨m,by omega,Nat.mul_le_mul_left _ (primorial_le_four_pow K),?_⟩
  intro i hi hi' x hx hx'
  let a := x*i+1
  have ha : 2 ≤ a := Nat.succ_le_succ (Nat.mul_pos hx hi')
  have hK : a ≤ K := Nat.succ_le_succ (Nat.mul_le_mul hx' hi)
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  have hle : a.minFac ≤ K := (Nat.minFac_le (by omega : 0 < a)).trans hK
  have hd : a.minFac ∣ m := dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr hle) _
  have hv : a.minFac ∣ x*(m+i)+1 := by
    rw [show x*(m+i)+1=x*m+a by unfold a; ring]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (Nat.minFac_dvd a)
  have hh := Nat.minFac_le_of_dvd hp.two_le hv
  have hu := Nat.pow_le_pow_left (hh.trans hle) 3
  have := Nat.le_mul_of_pos_left (m+i) hx
  have h : (x*(m+i)+1).minFac^3 ≤ x*(m+i)+1 := by omega
  exact ⟨h,fun hpr => (prime_survives hpr).not_ge h⟩

theorem source_infinite (h : OMA.R_oeis_a230243_R1.H2) :
    {p : ℕ | p.Prime ∧ (3*p+8).Prime}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨m,hm,_,hw⟩ := long_runs k 1 1004
  obtain ⟨p,_,hp,hq,hr⟩ := h (m+1) (by omega) (by omega)
  refine ⟨p,⟨hp,hq⟩,?_⟩
  have := hp.two_le
  by_contra! hh
  exact (hw 1 le_rfl le_rfl (p-1) (by omega) (by omega)).2 hr

lemma density (S : Finset ℕ) (hs : ∀ p ∈ S, 3 < p ∧ Odd p) :
    (∏ r ∈ S,r) ≤ (S.card+1)^2 * (∏ r ∈ S,(r-3)) := by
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
    have h₀ : p*(S.card+1)^2 ≤ (S.card+1+1)^2*(p-3) := by
      have h₁ := Nat.mul_le_mul_left (2*S.card+3) (show 2*S.card+2 ≤ p-3 by omega)
      have h₂ : p=p-3+3 := by omega
      nth_rw 1 [h₂]
      nlinarith
    rw [prod_insert hn,prod_insert hn,card_insert_of_notMem hn]
    calc
      _ ≤ p*((S.card+1)^2 * ∏ r ∈ S,(r-3)) := Nat.mul_le_mul_left _ (ih hS)
      _ = p*(S.card+1)^2 * (∏ r ∈ S,(r-3)) := by rw [mul_assoc]
      _ ≤ _ := by rw [← mul_assoc _ (p-3)]; exact Nat.mul_le_mul_right _ h₀


/-- Quantitative lower bound with reduced cost at every local collision. -/
theorem many (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, r.Prime ∧ 3 < r) :
    let N := m-1
    let W := insert 2 (insert 3 S)
    let F := (range N).filter fun x => ∀ r ∈ W, ¬r ∣ (x+1)*(3*x+11)*(x*m+1)
    let E := 6 * ∏ r ∈ S, (if r ∣ m ∨ m%r=1 ∨ (11*m)%r=3 then 3 else 4 : ℕ)
    12*(S.card+1)^2*E ≤ N → N ≤ 12*(S.card+1)^2*F.card := by
  intro N W F E hN
  let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)
      (u+1)*(3*u+11)*(u*m+1)=0
  let w := fun r : ℕ => ((B r).card:ℚ)
  let f := fun r : ℕ => 1-w r/r
  have h₂w : w 2 ≤ 1 := by
    have h : (B 2).card < 2 := (local_bounds m 2 Nat.prime_two).1
    unfold w
    exact_mod_cast (show (B 2).card ≤ 1 by omega)
  have h₃w : w 3 ≤ 2 := by
    have h : (B 3).card < 3 := (local_bounds m 3 Nat.prime_three).1
    unfold w
    exact_mod_cast (show (B 3).card ≤ 2 by omega)
  have hsmall : (1:ℚ) ≤ 6*(f 2*f 3) := by
    have ha : (1:ℚ)/2 ≤ f 2 := by unfold f; norm_num; linarith
    have hb : (1:ℚ)/3 ≤ f 3 := by unfold f; norm_num; linarith
    linarith [mul_le_mul ha hb (by norm_num) (by linarith)]
  have hl : (1:ℚ) ≤ ((S.card:ℚ)+1)^2 * ∏ r ∈ S, f r := by
    have hv (r : ℕ) (hr : r ∈ S) : (0:ℚ) < r := by exact_mod_cast (hs r hr).1.pos
    have hp : (0:ℚ) < ∏ r ∈ S, (r:ℚ) := prod_pos hv
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul,mul_assoc,← prod_mul_distrib]
    calc
      _ ≤ ((S.card:ℚ)+1)^2 * ∏ r ∈ S, ((r-3:ℕ):ℚ) := by
        have ha := (Nat.cast_le (α:=ℚ)).mpr (density S (fun r hr => ⟨(hs r hr).2,
          (hs r hr).1.odd_of_ne_two (by have := (hs r hr).2; omega)⟩))
        push_cast at ha
        exact ha
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod (by intros; positivity) ?_) (by positivity)
        intro r hr
        have h₁ := (hs r hr).2
        have h₂ : w r ≤ 3 := by unfold w; exact_mod_cast (local_bounds m r (hs r hr).1).2
        unfold f
        rw [Nat.cast_sub (by omega : 3 ≤ r),sub_mul,div_mul_cancel₀ _ (hv r hr).ne']
        norm_num
        linarith
  have h₂ : 2 ∉ S := fun h => by have := (hs 2 h).2; omega
  have h₃ : 3 ∉ S := fun h => by have := (hs 3 h).2; omega
  have h₂' : 2 ∉ insert 3 S := by simp [h₂]
  have hw : ∀ r ∈ W, r.Prime := by
    simp only [W,forall_mem_insert]
    exact ⟨Nat.prime_two,Nat.prime_three,fun r hr => (hs r hr).1⟩
  have hd : (1:ℚ) ≤ 6*((S.card:ℚ)+1)^2 * ∏ r ∈ W, f r := by
    unfold W
    rw [prod_insert h₂',prod_insert h₃]
    have h := mul_le_mul hsmall hl (by norm_num) (by linarith)
    linarith
  obtain ⟨_,_,hf'⟩ := triple_sieve m W hw
  have he : (∏ r ∈ W, (1+w r)) ≤ (E:ℚ) := by
    have hg : (∏ r ∈ S, (1+w r)) =
        ↑(∏ r ∈ S, (if r ∣ m ∨ m%r=1 ∨ (11*m)%r=3 then 3 else 4 : ℕ)) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl ?_
      intro r hr
      have he : (B r).card = if r ∣ m ∨ m%r=1 ∨ (11*m)%r=3 then 2 else 3 :=
        local_count m r (hs r hr).1 (hs r hr).2
      unfold w
      rw [he]
      split <;> norm_num
    unfold W E
    rw [prod_insert h₂',prod_insert h₃,← mul_assoc,Nat.cast_mul,hg]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ w 3 := by unfold w; positivity
    norm_num
    nlinarith
  have hb : (N:ℚ)*(∏ r ∈ W, f r) ≤ F.card + (E:ℚ) := by
    have hh := (abs_le.mp hf').1
    change -(∏ r ∈ W, (1+w r)) ≤ (F.card:ℚ)-N*(∏ r ∈ W, f r) at hh
    linarith
  have ha : (12:ℚ)*((S.card:ℚ)+1)^2*E ≤ N := by exact_mod_cast hN
  have h₀ := mul_le_mul_of_nonneg_left hd (show (0:ℚ) ≤ N by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hb (show (0:ℚ) ≤ 12*((S.card:ℚ)+1)^2 by positivity)
  have hres : (N:ℚ) ≤ 12*((S.card:ℚ)+1)^2*F.card := by linarith
  exact_mod_cast hres

/-- Once the smaller prime r is given, the larger prime is in a single
residue class modulo m. Its quotient by m therefore suffices as second
coordinate, even when the two primes are equal. -/
theorem representation_count {m : ℕ} (hm : 1004 < m) :
    let p := fun x : ℕ => x+1
    let q := fun x : ℕ => 3*x+11
    let w := fun x : ℕ => x*m+1
    let U := {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ w x < (w x).minFac^3}
    let J := {j : ℕ × ℕ | ∃ x ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 ≤ t ∧
      t < j.1^2 ∧ m < j.1^3 ∧ j.1 < m ∧ j.1.Coprime m ∧ j.2*m < j.1^2 ∧
      j.1*t=w x ∧ j.2=t/m}
    {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ (w x).Prime}.ncard + J.ncard = U.ncard := by
  intro p q w U J
  let A := {x ∈ U | ¬(w x).Prime}
  let f := fun x => ((w x).minFac,w x/(w x).minFac/m)
  have hcop (x : ℕ) : m.Coprime (w x) := by
    unfold w
    rw [add_comm]
    exact (Nat.coprime_add_mul_right_right m 1 x).mpr (Nat.coprime_one_right _)
  have he : J = f '' A := by
    ext j
    constructor
    · rintro ⟨x,hx,t,hr,ht,hl,_,_,_,_,_,hh,hj⟩
      have h₀ : ¬(w x).Prime := by rw [← hh]; exact Nat.not_prime_mul hr.ne_one ht.ne_one
      have h₁ : (w x).minFac=j.1 := by rw [← hh,pair_least hr ht hl]
      refine ⟨x,⟨hx,h₀⟩,?_⟩
      unfold f
      rw [h₁,← hh,Nat.mul_div_cancel_left _ hr.pos,← hj]
    rintro ⟨x,⟨hx,hnp⟩,rfl⟩
    have h₁ : x+1 < m := hx.1
    have h₂ : 1 ≤ x := hx.2.1
    have hu : w x < (w x).minFac^3 := hx.2.2.2.2
    have hpos : m < w x := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ h₂)
    obtain ⟨r,t,hr,ht,hl,hlt,hh⟩ := prime_pair (p:=w x) (by omega) hnp hu
    have h₀ : (w x).minFac=r := by rw [← hh,pair_least hr ht hl]
    have hub : r < m := by
      by_contra! h
      have h' := Nat.mul_le_mul h (h.trans hl)
      unfold w at hh
      nlinarith
    have hd : r ∣ w x := ⟨t,hh.symm⟩
    have hc := Nat.Coprime.of_dvd_left hd (hcop x).symm
    have hq := (Nat.div_mul_le_self t m).trans_lt hlt
    have he : w x/r=t := by rw [← hh,Nat.mul_div_cancel_left _ hr.pos]
    refine ⟨x,hx,t,?_⟩
    dsimp only [f]
    rw [h₀,he]
    exact ⟨hr,ht,hl,hlt,by rw [h₀] at hu; omega,hub,hc,hq,hh,rfl⟩
  have hi : Set.InjOn f A := by
    intro x _ y _ he
    let r := (w x).minFac
    have he₁ : r=(w y).minFac := congrArg Prod.fst he
    have he₂ : w x/r/m=w y/(w y).minFac/m := congrArg Prod.snd he
    rw [← he₁] at he₂
    have hd : r ∣ w x := Nat.minFac_dvd _
    have hc := Nat.Coprime.of_dvd_left hd (hcop x).symm
    have hx : r*(w x/r)=w x := Nat.mul_div_cancel' hd
    have hy : r*(w y/r)=w y := by rw [he₁,Nat.mul_div_cancel' (Nat.minFac_dvd _)]
    have hmod : r*(w x/r) ≡ r*(w y/r) [MOD m] := by
      rw [hx,hy]
      change (x*m+1)%m=(y*m+1)%m
      rw [mul_comm x,mul_comm y,Nat.mul_add_mod,Nat.mul_add_mod]
    have hrem : w x/r%m=w y/r%m := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one hmod
    have ht := Nat.div_add_mod (w x/r) m
    rw [he₂,hrem,Nat.div_add_mod] at ht
    rw [ht,hx] at hy
    unfold w at hy
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (Nat.add_right_cancel hy)
  have hf : U.Finite := (Set.finite_Iio m).subset fun u hu => by
    have := hu.1
    exact show u < m by omega
  have hdiff : U \ A = {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ (w x).Prime} := by
    ext d
    constructor
    · rintro ⟨h,ha⟩
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,of_not_not fun hn => ha ⟨h,hn⟩⟩
    rintro ⟨a,b,c,e,g⟩
    exact ⟨⟨a,b,c,e,prime_survives g⟩,fun h => h.2 g⟩
  rw [← hdiff,he,hi.ncard_image]
  exact Set.ncard_sdiff_add_ncard_of_subset (show A ⊆ U from fun _ h => h.1) hf

theorem parameter_iff : OMA.R_oeis_a230243_R1.H2 ↔
    ∀ m : ℕ, 1004 < m →
    let p := fun x : ℕ => x+1
    let q := fun x : ℕ => 3*x+11
    let w := fun x : ℕ => x*m+1
    ∃ x : ℕ, x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ (w x).Prime := by
  constructor
  · intro H m hm p q w
    obtain ⟨a,ha,hp,hq,hw⟩ := H m (by omega) hm
    have := hp.two_le
    refine ⟨a-1,by omega,by omega,?_,?_,hw⟩
    · unfold p
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]
    unfold q
    rwa [show 3*(a-1)+11=3*a+8 by omega]
  intro H m _ hm
  obtain ⟨x,hx,_,hp,hq,hw⟩ := H m hm
  refine ⟨x+1,hx,hp,?_,hw⟩
  rwa [show 3*(x+1)+8=3*x+11 by omega]

/-- Lift the lower bound for small sieving sets to the cube tests. -/
def H1 : Prop :=
  ∀ m : ℕ, 1004 < m →
    let p := fun x : ℕ => x+1
    let q := fun x : ℕ => 3*x+11
    let w := fun x : ℕ => x*m+1
    let T := {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ p x < (p x).minFac^3 ∧
      q x < (q x).minFac^3 ∧ w x < (w x).minFac^3}
    (∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ 3 < r) →
      let N := m-1
      let W := insert 2 (insert 3 S)
      let F := (range N).filter fun x => ∀ r ∈ W, ¬r ∣ (x+1)*(3*x+11)*(x*m+1)
      let E := 6 * ∏ r ∈ S, (if r ∣ m ∨ m%r=1 ∨ (11*m)%r=3 then 3 else 4 : ℕ)
      12*(S.card+1)^2*E ≤ N → N ≤ 12*(S.card+1)^2*F.card) →
    T.Nonempty

/-- Control semiprime losses on the two source forms. -/
def H2 : Prop :=
  ∀ m : ℕ, 1004 < m →
    let p := fun x : ℕ => x+1
    let q := fun x : ℕ => 3*x+11
    let w := fun x : ℕ => x*m+1
    let T := {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ p x < (p x).minFac^3 ∧
      q x < (q x).minFac^3 ∧ w x < (w x).minFac^3}
    let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
    T.Nonempty → {x ∈ T | D (p x) ∨ D (q x)}.ncard < T.ncard

/-- Bound occupied inverse classes with their quotient indices. -/
def H3 : Prop :=
  ∀ m : ℕ, 1004 < m →
    let p := fun x : ℕ => x+1
    let q := fun x : ℕ => 3*x+11
    let w := fun x : ℕ => x*m+1
    let U := {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ w x < (w x).minFac^3}
    let J := {j : ℕ × ℕ | ∃ x ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 ≤ t ∧
      t < j.1^2 ∧ m < j.1^3 ∧ j.1 < m ∧ j.1.Coprime m ∧ j.2*m < j.1^2 ∧
      j.1*t=w x ∧ j.2=t/m}
    U.Nonempty → J.ncard < U.ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230243_R1.H2 := by
  intro h₁ h₂ h₃
  apply parameter_iff.mpr
  intro m hm p q w
  let T := {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ p x < (p x).minFac^3 ∧
      q x < (q x).minFac^3 ∧ w x < (w x).minFac^3}
  let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
  have ht : T.Nonempty := h₁ m hm (many m)
  have hd : {x ∈ T | D (p x) ∨ D (q x)}.ncard < T.ncard := h₂ m hm ht
  let U := {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ w x < (w x).minFac^3}
  let J := {j : ℕ × ℕ | ∃ x ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 ≤ t ∧
      t < j.1^2 ∧ m < j.1^3 ∧ j.1 < m ∧ j.1.Coprime m ∧ j.2*m < j.1^2 ∧
      j.1*t=w x ∧ j.2=t/m}
  have hu : U.Nonempty := by
    by_contra hh
    have he : {x ∈ T | D (p x) ∨ D (q x)} = T := by
      ext x
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      obtain ⟨a,b,c,e,g⟩ := h
      by_cases hpr : (p x).Prime
      · exact Or.inr (prime_pair (by unfold q; omega) (fun h => hh ⟨x,a,b,hpr,h,g⟩) e)
      exact Or.inl (prime_pair (by unfold p; omega) hpr c)
    rw [he] at hd
    exact hd.false
  have hi : J.ncard < U.ncard := h₃ m hm hu
  have hc : {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ (w x).Prime}.ncard +
      J.ncard = U.ncard := representation_count hm
  have hn : {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ (w x).Prime}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  exact hn

/-- The three estimates are jointly equivalent to the open tail. -/
theorem equivalence : OMA.R_oeis_a230243_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun H => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  have hs := parameter_iff.mp H
  refine ⟨?_,?_,?_⟩
  · intro m hm p q w T _
    obtain ⟨x,a,b,c,e,g⟩ := hs m hm
    exact ⟨x,a,b,prime_survives c,prime_survives e,prime_survives g⟩
  · intro m hm p q w T D _
    obtain ⟨x,a,b,c,e,g⟩ := hs m hm
    have hf : T.Finite := (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
    have ht : x ∈ T := ⟨a,b,prime_survives c,prime_survives e,prime_survives g⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun h => (h ht).2.elim (no_product c) (no_product e)⟩
  intro m hm p q w U J _
  obtain ⟨x,a,b,c,e,g⟩ := hs m hm
  have hf : {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ (w x).Prime}.Finite :=
    (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
  have ht := (Set.ncard_pos hf).mpr ⟨x,a,b,c,e,g⟩
  have hc : {x : ℕ | x+1 < m ∧ 1 ≤ x ∧ (p x).Prime ∧ (q x).Prime ∧ (w x).Prime}.ncard +
      J.ncard = U.ncard := representation_count hm
  omega

end OMA.R_oeis_a230243_R1_H2_R2
