import OMAReductions.R_oeis_a219025_R1

-- Reduction oeis-a219025.R1.H2.R2 of step oeis-a219025.R1.H2
-- Source: https://oeis.org/A219025, Zhi-Wei Sun, arXiv:1211.1588, Conjecture 2.3.
-- Credit: @prathameshnium for the parent #36201.
-- Credit: @elinalise-dragonroad for earlier notes on local classes and witness sizes.
-- Credit: @kumagi, adapting my CRT discrepancy proof in #387242
-- and the block counting argument in #387101 and #386913.

/-!
A three-form sieve with local weights depending on the prime divisors
of 6m. Long consecutive intervals can have no bounded witness at all.
After the cube cutoff, both shifted forms can be treated with a single
set of occupied blocks, using oddness to identify the two signs.
-/

namespace OMA.R_oeis_a219025_R1_H2_R2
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


lemma local_weight (m r : ℕ) (hr : r.Prime) :
    let V := fun r : ℕ => ({0,((6*m:ℕ):ZMod r),-((6*m:ℕ):ZMod r)} : Finset (ZMod r))
    let B := fun r : ℕ => (V r).image ZMod.val
    let w := fun r : ℕ => if r ∣ 6*m then (1:ℚ) else 3
    ((B r).card:ℚ)=w r ∧ (B r).card < r ∧ (B r).card ≤ 3 := by
  intro V B w
  have : Fact r.Prime := ⟨hr⟩
  have he : (B r).card=(V r).card := card_image_of_injective _ (ZMod.val_injective _)
  rw [he]
  by_cases h : r ∣ 6*m
  · have hv := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have hh : (V r).card=1 := by unfold V; rw [hv]; simp
    rw [hh]
    simpa [w,h] using hr.one_lt
  have hl : 3 < r := by
    have := hr.two_le
    by_contra! he
    exact h (dvd_mul_of_dvd_left (by
      rcases (show r=2 ∨ r=3 by omega) with e|e <;> rw [e] <;> decide) _)
  let a : ZMod r := ↑(6*m:ℕ)
  have ha : a ≠ 0 := fun he => h ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hne : a ≠ -a := by
    intro h'
    have hh : (2:ZMod r)*a=0 := by linear_combination sub_eq_zero.mpr h'
    have h₂ := (mul_eq_zero.mp hh).resolve_right ha
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=2)] at h₂
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h₂)
    omega
  have hh : (V r).card=3 := by
    change ({0,a,-a} : Finset (ZMod r)).card=3
    rw [card_insert_of_notMem (by simp [ha.symm,ha]),
      card_insert_of_notMem (by simp [hne]),card_singleton]
  rw [hh]
  simp [w,h,hl]

theorem triple_sieve (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, r.Prime) :
    let w := fun r : ℕ => if r ∣ 6*m then (1:ℚ) else 3
    let D := ∏ r ∈ S, (1-w r/r)
    let E := ∏ r ∈ S, (1+w r)
    let F := (range m).filter fun x => ∀ r ∈ S, ¬r ∣ x*(6*m-x)*(6*m+x)
    0 < D ∧ E ≤ 4^S.card ∧ |(F.card:ℚ)-m*D| ≤ E := by
  intro w D E F
  let V := fun r : ℕ => ({0,((6*m:ℕ):ZMod r),-((6*m:ℕ):ZMod r)} : Finset (ZMod r))
  let B := fun r : ℕ => (V r).image ZMod.val
  have hb (r : ℕ) (hr : r ∈ S) :
      ((B r).card:ℚ)=w r ∧ (B r).card < r ∧ (B r).card ≤ 3 :=
    local_weight m r (hs r hr)
  refine ⟨prod_pos ?_,?_,?_⟩
  · intro r hr
    have hpos : 0 < (r:ℚ) := by exact_mod_cast (hs r hr).pos
    rw [← (hb r hr).1]
    exact sub_pos.mpr ((div_lt_one hpos).mpr (by exact_mod_cast (hb r hr).2.1))
  · rw [← prod_const]
    apply prod_le_prod
    · intro r hr
      rw [← (hb r hr).1]
      positivity
    intro r hr
    rw [← (hb r hr).1]
    have : ((B r).card:ℚ) ≤ 3 := by exact_mod_cast (hb r hr).2.2
    linarith
  have hB (r : ℕ) (hr : r ∈ S) (a : ℕ) (ha : a ∈ B r) : a < r := by
    have : Fact r.Prime := ⟨hs r hr⟩
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact ZMod.val_lt _
  have h := sieve m S B hs hB 1 0 (by decide) (by simp)
  have he : F = (range m).filter (fun x => x%1=0%1 ∧ ∀ r ∈ S, x%r ∉ B r) := by
    ext x
    simp only [F,mem_filter,Nat.mod_one,true_and]
    apply and_congr_right
    intro hx
    have hx' := mem_range.mp hx
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    have : Fact r.Prime := ⟨hs r hr⟩
    have ht : x%r ∈ B r ↔ (x:ZMod r) ∈ V r := by
      rw [← ZMod.val_natCast]
      constructor
      · intro ha
        obtain ⟨u,hu,he⟩ := mem_image.mp ha
        rwa [← (ZMod.val_injective r he)]
      exact fun h => mem_image_of_mem _ h
    rw [ht,← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : x ≤ 6*m),Nat.cast_add]
    simp only [V,mem_insert,mem_singleton,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
    rw [eq_comm (a:=((6*m:ℕ):ZMod r)) (b:=(x:ZMod r))]
    have hi : (((6*m:ℕ):ZMod r) = -↑x) ↔ ((x:ZMod r) = -↑(6*m:ℕ)) := by
      constructor <;> intro h <;> rw [h,neg_neg]
    rw [hi,or_assoc]
  have hD : D = ∏ r ∈ S, (1-(B r).card/(r:ℚ)) :=
    prod_congr rfl fun r hr => by rw [(hb r hr).1]
  have hE : E = ∏ r ∈ S, (1+((B r).card:ℚ)) :=
    prod_congr rfl fun r hr => by rw [(hb r hr).1]
  rw [he,hD,hE]
  simpa only [Nat.cast_one,div_one] using h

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


/-- The product of the chosen primes need not fit inside the interval. -/
theorem many (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, r.Prime ∧ 3 < r) :
    let W := insert 2 (insert 3 S)
    let F := (range m).filter fun x => ∀ r ∈ W, ¬r ∣ x*(6*m-x)*(6*m+x)
    6*(S.card+1)^2*4^(S.card+1) ≤ m → m ≤ 6*(S.card+1)^2*F.card := by
  intro W F hN
  let w := fun r : ℕ => if r ∣ 6*m then (1:ℚ) else 3
  let f := fun r : ℕ => 1-w r/r
  have hsmall : (1:ℚ) ≤ 3*(f 2*f 3) := by
    have h₂ : 2 ∣ 6*m := dvd_mul_of_dvd_left (by decide) _
    have h₃ : 3 ∣ 6*m := dvd_mul_of_dvd_left (by decide) _
    norm_num [f,w,h₂,h₃]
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
        have h₂ : w r ≤ 3 := by unfold w; split <;> norm_num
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
  have hd : (1:ℚ) ≤ 3*((S.card:ℚ)+1)^2 * ∏ r ∈ W, f r := by
    unfold W
    rw [prod_insert h₂',prod_insert h₃]
    have h := mul_le_mul hsmall hl (by norm_num) (by linarith)
    linarith
  obtain ⟨_,_,hf'⟩ := triple_sieve m W hw
  have he : (∏ r ∈ W, (1+w r)) ≤ (4:ℚ)^(S.card+1) := by
    have hg : (∏ r ∈ S, (1+w r)) ≤ (4:ℚ)^S.card := by
      rw [← prod_const]
      apply prod_le_prod <;> intro r hr <;> unfold w <;> split <;> norm_num
    have ha : w 2=1 := if_pos (dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _)
    have hb : w 3=1 := if_pos (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _)
    unfold W
    rw [prod_insert h₂',prod_insert h₃,ha,hb,pow_succ]
    linarith
  have hb : (m:ℚ)*(∏ r ∈ W, f r) ≤ F.card + (4:ℚ)^(S.card+1) := by
    have hh := (abs_le.mp hf').1
    change -(∏ r ∈ W, (1+w r)) ≤ (F.card:ℚ)-m*(∏ r ∈ W, f r) at hh
    linarith
  have ha : (6:ℚ)*((S.card:ℚ)+1)^2*4^(S.card+1) ≤ m := by exact_mod_cast hN
  have h₀ := mul_le_mul_of_nonneg_left hd (show (0:ℚ) ≤ m by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hb (show (0:ℚ) ≤ 6*((S.card:ℚ)+1)^2 by positivity)
  have hres : (m:ℚ) ≤ 6*((S.card:ℚ)+1)^2*F.card := by linarith
  exact_mod_cast hres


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


/-- Even the cube test cannot hold for a bounded offset throughout
the tail. The obstruction persists on arbitrarily long runs, with an
explicit bound on the start of the run. -/
theorem long_runs (k l N : ℕ) :
    ∃ m : ℕ, N < m ∧ m ≤ (N+1+(6*l+k)^3)*4^(6*l+k) ∧
      ∀ i ≤ l, ∀ x : ℕ, 2 ≤ x → x ≤ k →
        (6*(m+i)+x).minFac^3 ≤ 6*(m+i)+x ∧ ¬(6*(m+i)+x).Prime := by
  let K := 6*l+k
  let m := (N+1+K^3)*primorial K
  have hm : N+1+K^3 ≤ m := Nat.le_mul_of_pos_right _ (primorial_pos _)
  refine ⟨m,by omega,Nat.mul_le_mul_left _ (primorial_le_four_pow K),?_⟩
  intro i hi x hx hx'
  let a := 6*i+x
  have ha : 2 ≤ a := by unfold a; omega
  have hK : a ≤ K := by unfold a K; omega
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  have hle : a.minFac ≤ K := (Nat.minFac_le (by omega : 0 < a)).trans hK
  have hd : a.minFac ∣ m := dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr hle) _
  have hv : a.minFac ∣ 6*(m+i)+x := by
    rw [show 6*(m+i)+x=6*m+a by unfold a; ring]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (Nat.minFac_dvd a)
  have hh := Nat.minFac_le_of_dvd hp.two_le hv
  have hu := Nat.pow_le_pow_left (hh.trans hle) 3
  have h : (6*(m+i)+x).minFac^3 ≤ 6*(m+i)+x := by omega
  exact ⟨h,fun hpr => (prime_survives hpr).not_ge h⟩

lemma necessary {m x : ℕ} (hx : x < m) (hp : x.Prime) (hr : (6*m+x).Prime) :
    3 < x ∧ ¬x ∣ 6*m := by
  have hn : ¬x ∣ 6*m := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp (dvd_add hd (dvd_refl x))
    omega
  refine ⟨?_,hn⟩
  have := hp.two_le
  by_contra! h
  apply hn
  exact dvd_mul_of_dvd_left (by
    rcases (show x=2 ∨ x=3 by omega) with e|e <;> rw [e] <;> decide) _

lemma square_residue {m x r : ℕ} (hx : x < m)
    (h : r ∣ 6*m-x ∨ r ∣ 6*m+x) : (x:ZMod r)^2 = ((6*m:ℕ):ZMod r)^2 := by
  rcases h with h|h
  · have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub (by omega : x ≤ 6*m)] at hh
    rw [sub_eq_zero.mp hh]
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add] at hh
  rw [add_eq_zero_iff_eq_neg.mp hh,neg_sq]


lemma small_factor {a b m : ℕ} (hm : 1005 < m)
    (ha : 5*m < a) (ha' : a < 7*m) (hb : 5*m < b) (hb' : b < 7*m)
    (hu : a < a.minFac^3)
    (hle : a.minFac ≤ b.minFac) (hn : ¬(a.Prime ∧ b.Prime)) :
    ∃ t : ℕ, a.minFac.Prime ∧ t.Prime ∧ a.minFac ≤ t ∧ t < a.minFac^2 ∧
      5*m < a.minFac^3 ∧ a.minFac^2 < 7*m ∧ a.minFac*t=a := by
  have h : ¬a.Prime := by
    intro hp
    have hq : ¬b.Prime := fun h => hn ⟨hp,h⟩
    have hs := Nat.minFac_sq_le_self (show 0 < b by omega) hq
    rw [hp.minFac_eq] at hle
    have := Nat.pow_le_pow_left (show 5*m ≤ b.minFac by omega) 2
    nlinarith
  obtain ⟨r,t,hr,ht,hl,h',he⟩ := prime_pair (by omega) h hu
  have hh : a.minFac=r := by rw [← he,pair_least hr ht hl]
  refine ⟨t,?_,ht,?_,?_,by omega,?_,?_⟩
  · rwa [hh]
  · rwa [hh]
  · rwa [hh]
  · exact lt_of_le_of_lt (Nat.minFac_sq_le_self (by omega) h) ha'
  rwa [hh]

/-- One common factor index accounts for either or both shifted losses.
The quotient identifies the offset even across opposite signs. -/
theorem representation_count {m : ℕ} (hm : 1005 < m) :
    let L := fun x : ℕ => 6*m-x
    let R := fun x : ℕ => 6*m+x
    let U := {x : ℕ | x < m ∧ 3 < x ∧ x.Coprime (6*m) ∧ x.Prime ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    let B := {j : ℕ × ℕ | ∃ x ∈ U, ∃ t : ℕ,
      j.1.Prime ∧ t.Prime ∧ j.1 ≤ t ∧ t < j.1^2 ∧
      5*m < j.1^3 ∧ j.1^2 < 7*m ∧ ¬j.1 ∣ 6*m ∧
      ((j.1*t=L x ∧ j.1 ≤ (R x).minFac) ∨ (j.1*t=R x ∧ j.1 ≤ (L x).minFac)) ∧
      j.2=x/j.1}
    {x : ℕ | x < m ∧ x.Prime ∧ (L x).Prime ∧ (R x).Prime}.ncard + B.ncard = U.ncard := by
  intro L R U B
  let A := {x ∈ U | ¬((L x).Prime ∧ (R x).Prime)}
  let r := fun x => min (L x).minFac (R x).minFac
  let f := fun x => (r x,x/r x)
  have hdiv (x : ℕ) : r x ∣ L x ∨ r x ∣ R x := by
    unfold r
    rcases le_total (L x).minFac (R x).minFac with h|h
    · rw [min_eq_left h]
      exact Or.inl (Nat.minFac_dvd _)
    rw [min_eq_right h]
    exact Or.inr (Nat.minFac_dvd _)
  have hr (x : ℕ) (hx : x ∈ U) : (r x).Prime := by
    have h := hx.1
    unfold r L R
    rcases le_total (6*m-x).minFac (6*m+x).minFac with h|h
    · rw [min_eq_left h]
      exact Nat.minFac_prime (by omega)
    rw [min_eq_right h]
    exact Nat.minFac_prime (by omega)
  have hcop (x : ℕ) (hx : x ∈ U) : ¬r x ∣ 6*m := by
    intro hd
    have ht : r x ∣ x := by
      have hh := hx.1
      rcases hdiv x with ha|ha
      · have hv := Nat.dvd_sub hd ha
        rwa [show 6*m-L x=x by unfold L; omega] at hv
      have hv := Nat.dvd_sub ha hd
      rwa [show R x-6*m=x by unfold R; omega] at hv
    exact (hr x hx).not_dvd_one (hx.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd ht hd)
  have he : B = f '' A := by
    ext j
    constructor
    · rintro ⟨x,hx,t,hp,ht,hl,_,_,_,_,hs,hj⟩
      have hu : ¬((L x).Prime ∧ (R x).Prime) ∧ r x=j.1 := by
        unfold r
        rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
        · rw [← ha,pair_least hp ht hl,min_eq_left hb]
          exact ⟨fun h => Nat.not_prime_mul hp.ne_one ht.ne_one h.1,rfl⟩
        rw [← ha,pair_least hp ht hl,min_eq_right hb]
        exact ⟨fun h => Nat.not_prime_mul hp.ne_one ht.ne_one h.2,rfl⟩
      refine ⟨x,⟨hx,hu.1⟩,?_⟩
      unfold f
      rw [hu.2,← hj]
    rintro ⟨x,⟨hx,h⟩,rfl⟩
    have h₀ := hx.1
    have ha : 5*m < L x := by unfold L; omega
    have ha' : L x < 7*m := by unfold L; omega
    have hb : 5*m < R x := by unfold R; omega
    have hb' : R x < 7*m := by unfold R; omega
    have hn := hcop x hx
    refine ⟨x,hx,?_⟩
    obtain ⟨_,_,_,_,hl,hu⟩ := hx
    unfold f r at *
    rcases le_total (L x).minFac (R x).minFac with he|he
    · obtain ⟨t,a,b,c,d,e,g,i⟩ := small_factor hm ha ha' hb hb' hl he h
      simp only [min_eq_left he] at hn ⊢
      exact ⟨t,a,b,c,d,e,g,hn,Or.inl ⟨i,he⟩,trivial⟩
    obtain ⟨t,a,b,c,d,e,g,i⟩ := small_factor hm hb hb' ha ha' hu he (fun hh => h hh.symm)
    simp only [min_eq_right he] at hn ⊢
    exact ⟨t,a,b,c,d,e,g,hn,Or.inr ⟨i,he⟩,trivial⟩
  have hi : Set.InjOn f A := by
    intro x hx y hy he
    have h₁ : r x=r y := congrArg Prod.fst he
    have h₂ : x/r x=y/r y := congrArg Prod.snd he
    rw [← h₁] at h₂
    have ha := hx.1.2.1
    have hb := hy.1.2.1
    obtain ⟨u,hu⟩ := hx.1.2.2.2.1.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hy.1.2.2.2.1.odd_of_ne_two (by omega)
    have hne : r x ≠ 2 := by
      intro h
      exact hcop x hx.1 (by rw [h]; exact dvd_mul_of_dvd_left (by decide) _)
    have hx' := square_residue hx.1.1 (hdiv x)
    have hy' := square_residue hy.1.1 (hdiv y)
    rw [← h₁] at hy'
    exact unique_offset (hr x hx.1) hne (by omega) (hx'.trans hy'.symm) h₂
  have hf : U.Finite := (Set.finite_Iio m).subset fun _ h => h.1
  have ht : U \ A = {x : ℕ | x < m ∧ x.Prime ∧ (L x).Prime ∧ (R x).Prime} := by
    ext x
    constructor
    · rintro ⟨hu,h⟩
      have hs : (L x).Prime ∧ (R x).Prime := of_not_not fun hh => h ⟨hu,hh⟩
      exact ⟨hu.1,hu.2.2.2.1,hs⟩
    rintro ⟨a,b,c,d⟩
    obtain ⟨hl,hn⟩ := necessary a b d
    exact ⟨⟨a,hl,b.coprime_iff_not_dvd.mpr hn,b,prime_survives c,prime_survives d⟩,
      fun h => h.2 ⟨c,d⟩⟩
  rw [he,hi.ncard_image,← ht]
  exact Set.ncard_sdiff_add_ncard_of_subset (show A ⊆ U from fun _ h => h.1) hf


/-- Simultaneous lifting for all three forms. -/
def H1 : Prop :=
  ∀ m : ℕ, 1005 < m →
    let L := fun x : ℕ => 6*m-x
    let R := fun x : ℕ => 6*m+x
    let T := {x : ℕ | x < m ∧ 3 < x ∧ x.Coprime (6*m) ∧ x < x.minFac^3 ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    (∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ 3 < r) →
      let W := insert 2 (insert 3 S)
      let F := (range m).filter fun x => ∀ r ∈ W, ¬r ∣ x*(6*m-x)*(6*m+x)
      6*(S.card+1)^2*4^(S.card+1) ≤ m → m ≤ 6*(S.card+1)^2*F.card) →
    T.Nonempty

/-- Remove offsets which are themselves semiprime. -/
def H2 : Prop :=
  ∀ m : ℕ, 1005 < m →
    let L := fun x : ℕ => 6*m-x
    let R := fun x : ℕ => 6*m+x
    let T := {x : ℕ | x < m ∧ 3 < x ∧ x.Coprime (6*m) ∧ x < x.minFac^3 ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
    T.Nonempty → {x ∈ T | D x}.ncard < T.ncard

/-- Strict upper bound for the number of occupied blocks. -/
def H3 : Prop :=
  ∀ m : ℕ, 1005 < m →
    let L := fun x : ℕ => 6*m-x
    let R := fun x : ℕ => 6*m+x
    let U := {x : ℕ | x < m ∧ 3 < x ∧ x.Coprime (6*m) ∧ x.Prime ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    let B := {j : ℕ × ℕ | ∃ x ∈ U, ∃ t : ℕ,
      j.1.Prime ∧ t.Prime ∧ j.1 ≤ t ∧ t < j.1^2 ∧
      5*m < j.1^3 ∧ j.1^2 < 7*m ∧ ¬j.1 ∣ 6*m ∧
      ((j.1*t=L x ∧ j.1 ≤ (R x).minFac) ∨ (j.1*t=R x ∧ j.1 ≤ (L x).minFac)) ∧
      j.2=x/j.1}
    U.Nonempty → B.ncard < U.ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a219025_R1.H2 := by
  intro h₁ h₂ h₃ m _ hm
  let L := fun x : ℕ => 6*m-x
  let R := fun x : ℕ => 6*m+x
  let U := {x : ℕ | x < m ∧ 3 < x ∧ x.Coprime (6*m) ∧ x.Prime ∧
    L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
  let B := {j : ℕ × ℕ | ∃ x ∈ U, ∃ t : ℕ,
    j.1.Prime ∧ t.Prime ∧ j.1 ≤ t ∧ t < j.1^2 ∧
    5*m < j.1^3 ∧ j.1^2 < 7*m ∧ ¬j.1 ∣ 6*m ∧
    ((j.1*t=L x ∧ j.1 ≤ (R x).minFac) ∨ (j.1*t=R x ∧ j.1 ≤ (L x).minFac)) ∧
    j.2=x/j.1}
  let T := {x : ℕ | x < m ∧ 3 < x ∧ x.Coprime (6*m) ∧ x < x.minFac^3 ∧
    L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
  let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
  have ht : T.Nonempty := h₁ m hm (many m)
  have hd : {x ∈ T | D x}.ncard < T.ncard := h₂ m hm ht
  have hu : U.Nonempty := by
    by_contra hh
    have he : {x ∈ T | D x} = T := by
      ext x
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      obtain ⟨a,b,c,d,e,g⟩ := h
      exact prime_pair (by omega) (fun h => hh ⟨x,a,b,c,h,e,g⟩) d
    rw [he] at hd
    exact hd.false
  have hi : B.ncard < U.ncard := h₃ m hm hu
  have hc : {x : ℕ | x < m ∧ x.Prime ∧ (L x).Prime ∧ (R x).Prime}.ncard +
      B.ncard = U.ncard := representation_count hm
  have hn : {x : ℕ | x < m ∧ x.Prime ∧ (L x).Prime ∧ (R x).Prime}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x,a,b,c,d⟩ := hn
  exact ⟨x,a,b,c,d⟩

/-- All three estimates are necessary, including the coprimality
and offset restrictions in the first two. -/
theorem equivalence : OMA.R_oeis_a219025_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun H => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro m hm L R T _
    obtain ⟨x,a,b,c,d⟩ := H m (by omega) hm
    obtain ⟨hl,hn⟩ := necessary a b d
    exact ⟨x,a,hl,b.coprime_iff_not_dvd.mpr hn,prime_survives b,prime_survives c,prime_survives d⟩
  · intro m hm L R T D _
    obtain ⟨x,a,b,c,d⟩ := H m (by omega) hm
    obtain ⟨hl,hn⟩ := necessary a b d
    have hf : T.Finite := (Set.finite_Iio m).subset fun _ h => h.1
    have ht : x ∈ T := ⟨a,hl,b.coprime_iff_not_dvd.mpr hn,prime_survives b,
      prime_survives c,prime_survives d⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun h => no_product b (h ht).2⟩
  intro m hm L R U B _
  have hf : {x : ℕ | x < m ∧ x.Prime ∧ (L x).Prime ∧ (R x).Prime}.Finite :=
    (Set.finite_Iio m).subset fun _ h => h.1
  have ht := (Set.ncard_pos hf).mpr (H m (by omega) hm)
  have hc : {x : ℕ | x < m ∧ x.Prime ∧ (L x).Prime ∧ (R x).Prime}.ncard +
      B.ncard = U.ncard := representation_count hm
  omega

end OMA.R_oeis_a219025_R1_H2_R2
