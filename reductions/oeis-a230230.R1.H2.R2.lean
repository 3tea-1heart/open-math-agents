import OMAReductions.R_oeis_a230230_R1

-- Reduction oeis-a230230.R1.H2.R2 of step oeis-a230230.R1.H2
-- Source: https://oeis.org/A230230, Zhi-Wei Sun, arXiv:1211.1588, Conjecture 2.7(i).
-- Credit: @prathameshnium for the parent #36180.
-- Credit: @BigBastid and @zainhash for prior local and finite sieve notes.
-- Credit: @kumagi, this reduction and discrepancy argument, reusing
-- my sieve and semiprime arguments from #386913, #387135 and #387101.

/-!
The finite sieve below works on any progression coprime to the
sieving primes. Its absolute error depends on the numbers of forbidden
classes and does not require an entire primorial to fit in the interval.
For the four forms use the variable x=p-4, so the range is half open.
-/

namespace OMA.R_oeis_a230230_R1_H2_R2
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


lemma forbidden (m r : ℕ) (hr : r.Prime) :
    let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)+4
      let v := 2*(m:ZMod r)-u
      u*v*(3*u-10)*(3*v+10)=0
    (B r).card < r ∧ (B r).card ≤ 4 := by
  intro B
  have hs : B r ⊆ range r := filter_subset _ _
  by_cases h : r ≤ 3
  · have he : ∃ a ∈ range r, a ∉ B r := by
      have hh := hr.two_le
      rcases (show r=2 ∨ r=3 by omega) with h'|h' <;> subst r
      · have ht : ∀ t : ZMod 2, ∃ a : ℕ, a ∈ range 2 ∧
            let u := (a:ZMod 2)+4
            let v := 2*t-u
            u*v*(3*u-10)*(3*v+10)≠0 := by decide +kernel
        obtain ⟨a,ha,hv⟩ := ht m
        exact ⟨a,ha,fun h => hv (mem_filter.mp h).2⟩
      have ht : ∀ t : ZMod 3, ∃ a : ℕ, a ∈ range 3 ∧
          let u := (a:ZMod 3)+4
          let v := 2*t-u
          u*v*(3*u-10)*(3*v+10)≠0 := by decide +kernel
      obtain ⟨a,ha,hv⟩ := ht m
      exact ⟨a,ha,fun h => hv (mem_filter.mp h).2⟩
    obtain ⟨a,ha,hv⟩ := he
    have := card_lt_card (show B r ⊂ range r from ⟨hs,fun h => hv (h ha)⟩)
    rw [card_range] at this
    omega
  have : Fact r.Prime := ⟨hr⟩
  have h3 : (3:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=3)]
    intro he
    exact h (Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp he))
  let V : Finset (ZMod r) := {-4,2*(m:ZMod r)-4,10/3-4,2*(m:ZMod r)+10/3-4}
  have hc : (B r).card ≤ V.card := by
    apply card_le_card_of_injOn (fun a : ℕ => (a:ZMod r))
    · intro a ha
      have hv : ((a:ZMod r)+4)*(2*(m:ZMod r)-((a:ZMod r)+4))*(3*((a:ZMod r)+4)-10)*(3*(2*(m:ZMod r)-((a:ZMod r)+4))+10)=0 :=
        (mem_filter.mp ha).2
      change (a:ZMod r) ∈ V
      simp only [V,mem_insert,mem_singleton]
      rcases mul_eq_zero.mp hv with h₁|h₁
      · rcases mul_eq_zero.mp h₁ with h₂|h₂
        · rcases mul_eq_zero.mp h₂ with h₃|h₃
          · exact Or.inl (by linear_combination h₃)
          exact Or.inr (Or.inl (by linear_combination -h₃))
        refine Or.inr (Or.inr (Or.inl ?_))
        field_simp
        linear_combination h₂
      refine Or.inr (Or.inr (Or.inr ?_))
      field_simp
      linear_combination -h₁
    intro a ha b hb he
    exact (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
      (mem_range.mp (hs ha)) (mem_range.mp (hs hb)))
  have hu : V.card ≤ 4 := by
    unfold V
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (card_insert_le _ _).trans (by simp)
  have hne : r ≠ 4 := by rintro rfl; norm_num at hr
  omega

theorem four_forms (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, r.Prime) :
    let N := 2*m-5
    let p := fun x : ℕ => x+4
    let q := fun x : ℕ => 2*m-p x
    let L := fun x : ℕ => 3*p x-10
    let R := fun x : ℕ => 3*q x+10
    let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)+4
      let v := 2*(m:ZMod r)-u
      u*v*(3*u-10)*(3*v+10)=0
    let D := ∏ r ∈ S, (1-(B r).card/(r:ℚ))
    let E := ∏ r ∈ S, (1+((B r).card:ℚ))
    let F := (range N).filter fun x => ∀ r ∈ S, ¬r ∣ p x*q x*L x*R x
    0 < D ∧ E ≤ 5^S.card ∧ |(F.card:ℚ)-N*D| ≤ E := by
  intro N p q L R B D E F
  have hb (r : ℕ) (hr : r ∈ S) : (B r).card < r ∧ (B r).card ≤ 4 :=
    forbidden m r (hs r hr)
  refine ⟨prod_pos ?_,?_,?_⟩
  · intro r hr
    have hpos : 0 < (r:ℚ) := by exact_mod_cast (hs r hr).pos
    exact sub_pos.mpr ((div_lt_one hpos).mpr (by exact_mod_cast (hb r hr).1))
  · rw [← prod_const]
    exact prod_le_prod (by intros; positivity) fun r hr => by
      have : ((B r).card:ℚ) ≤ 4 := by exact_mod_cast (hb r hr).2
      linarith
  have h := sieve N S B hs (fun _ _ _ ha => mem_range.mp (mem_filter.mp ha).1)
    1 0 (by decide) (by simp)
  have he : F = (range N).filter (fun x => x%1=0%1 ∧ ∀ r ∈ S, x%r ∉ B r) := by
    ext x
    simp only [F,mem_filter,Nat.mod_one,true_and]
    apply and_congr_right
    intro hx
    have hx' := mem_range.mp hx
    unfold N at hx'
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    have hp : p x ≤ 2*m := by unfold p; omega
    have hl : 10 ≤ 3*p x := by unfold p; omega
    have ht : ((x%r:ℕ):ZMod r)=x := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _)
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [B,mem_filter,mem_range,Nat.mod_lt x (hs r hr).pos,true_and,ht,
      L,R,q,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_sub hp,Nat.cast_ofNat]
    simp only [p,Nat.cast_add,Nat.cast_ofNat]
  rw [he]
  simpa only [Nat.cast_one,div_one] using h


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


/-- Quantitative survival even when the product of the sieving primes
exceeds the length of the interval. The primes 2 and 3 are included for free
in the choice of S, with their cost displayed in the bound. -/
theorem many (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, r.Prime ∧ 3 < r) :
    let N := 2*m-5
    let p := fun x : ℕ => x+4
    let q := fun x : ℕ => 2*m-p x
    let L := fun x : ℕ => 3*p x-10
    let R := fun x : ℕ => 3*q x+10
    let W := insert 2 (insert 3 S)
    let F := (range N).filter fun x => ∀ r ∈ W, ¬r ∣ p x*q x*L x*R x
    12*(2*S.card+1)^2*5^(S.card+2) ≤ N → N ≤ 12*(2*S.card+1)^2*F.card := by
  intro N p q L R W F hN
  let B := fun r : ℕ => (range r).filter fun a : ℕ =>
    let u := (a:ZMod r)+4
    let v := 2*(m:ZMod r)-u
    u*v*(3*u-10)*(3*v+10)=0
  let f := fun r : ℕ => 1-(B r).card/(r:ℚ)
  have hf (r : ℕ) (hr : r.Prime) : (1:ℚ) ≤ r * f r := by
    have hb : (B r).card < r := (forbidden m r hr).1
    have hc : ((B r).card:ℚ)+1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hb
    have hp : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    unfold f
    rw [mul_sub,mul_div_cancel₀ _ hp]
    linarith
  have hsmall : (1:ℚ) ≤ 6*(f 2*f 3) := by
    have h₂ := hf 2 Nat.prime_two
    have h₃ := hf 3 Nat.prime_three
    norm_num at h₂ h₃
    nlinarith [mul_le_mul h₂ h₃ (by norm_num) (by linarith)]
  have hl : (1:ℚ) ≤ (2*(S.card:ℚ)+1)^2 * ∏ r ∈ S, f r := by
    have hv (r : ℕ) (hr : r ∈ S) : (0:ℚ) < r := by exact_mod_cast (hs r hr).1.pos
    have hp : (0:ℚ) < ∏ r ∈ S, (r:ℚ) := prod_pos hv
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul,mul_assoc,← prod_mul_distrib]
    calc
      _ ≤ (2*(S.card:ℚ)+1)^2 * ∏ r ∈ S, ((r-4:ℕ):ℚ) := by
        have ha := (Nat.cast_le (α:=ℚ)).mpr (density S (fun r hr => ⟨(hs r hr).2,
          (hs r hr).1.odd_of_ne_two (by have := (hs r hr).2; omega)⟩))
        push_cast at ha
        exact ha
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod (by intros; positivity) ?_) (by positivity)
        intro r hr
        have h₁ := (hs r hr).2
        have h₀ : (B r).card ≤ 4 := (forbidden m r (hs r hr).1).2
        have h₂ : ((B r).card:ℚ) ≤ 4 := by exact_mod_cast h₀
        unfold f
        rw [Nat.cast_sub (by omega : 4 ≤ r),sub_mul,div_mul_cancel₀ _ (hv r hr).ne']
        norm_num
        linarith
  have h₂ : 2 ∉ S := fun h => by have := (hs 2 h).2; omega
  have h₃ : 3 ∉ S := fun h => by have := (hs 3 h).2; omega
  have h₂' : 2 ∉ insert 3 S := by simp [h₂]
  have hw : ∀ r ∈ W, r.Prime := by
    simp only [W,forall_mem_insert]
    exact ⟨Nat.prime_two,Nat.prime_three,fun r hr => (hs r hr).1⟩
  have hd : (1:ℚ) ≤ 6*(2*(S.card:ℚ)+1)^2 * ∏ r ∈ W, f r := by
    unfold W
    rw [prod_insert h₂',prod_insert h₃]
    have h := mul_le_mul hsmall hl (by norm_num) (by linarith)
    linarith
  obtain ⟨_,he,hf'⟩ := four_forms m W hw
  have hb : (N:ℚ)*(∏ r ∈ W, f r) ≤ F.card + (5:ℚ)^W.card := by
    have hh := (abs_le.mp hf').1
    change -_ ≤ (F.card:ℚ)-N*(∏ r ∈ W, f r) at hh
    linarith
  rw [show W.card=S.card+2 by unfold W; rw [card_insert_of_notMem h₂',card_insert_of_notMem h₃]] at hb
  have ha : (12:ℚ)*(2*(S.card:ℚ)+1)^2*5^(S.card+2) ≤ N := by exact_mod_cast hN
  have h₀ := mul_le_mul_of_nonneg_left hd (show (0:ℚ) ≤ N by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hb (show (0:ℚ) ≤ 12*(2*(S.card:ℚ)+1)^2 by positivity)
  have hres : (N:ℚ) ≤ 12*(2*(S.card:ℚ)+1)^2*F.card := by linarith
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


lemma residue (r t : ℕ) :
    ((r*t)%3=2 → r%3 ≠ t%3) ∧ ((r*t)%3=1 → r%3=t%3) := by
  rw [Nat.mul_mod]
  rcases (show r%3=0 ∨ r%3=1 ∨ r%3=2 by omega) with h|h|h <;> rw [h] <;>
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with k|k|k <;> rw [k] <;> decide

/-- After removing semiprimes from the two unshifted forms, the
remaining losses are complementary products with sum 6m. -/
theorem representation_count (m : ℕ) :
    let N := 2*m-5
    let p := fun x : ℕ => x+4
    let q := fun x : ℕ => 2*m-p x
    let L := fun x : ℕ => 3*p x-10
    let R := fun x : ℕ => 3*q x+10
    let U := {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    let A := {x ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r < t ∧ t < r^2 ∧
      r%3 ≠ t%3 ∧ r*t=L x}
    let C := {x ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      r%3=t%3 ∧ r*t=R x}
    let J := {x ∈ A | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      L x+r*t=6*m}
    {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧ (L x).Prime ∧ (R x).Prime}.ncard + (A.ncard+C.ncard) = U.ncard+J.ncard := by
  intro N p q L R U A C J
  have hf : U.Finite := (Set.finite_Iio N).subset fun _ h => h.1
  have hA : A ⊆ U := fun _ h => h.1
  have hC : C ⊆ U := fun _ h => h.1
  have hl (x : ℕ) (hx : x ∈ U) : x ∈ A ↔ ¬(L x).Prime := by
    constructor
    · rintro ⟨_,r,t,hr,ht,h,h',_,he⟩ hpr
      exact no_product hpr ⟨r,t,hr,ht,h.le,h',he⟩
    intro h
    obtain ⟨r,t,hr,ht,h₁,h₂,he⟩ := prime_pair (by unfold L p; omega) h hx.2.2.2.1
    have hu := (residue r t).1 (by rw [he]; unfold L p; omega)
    exact ⟨hx,r,t,hr,ht,lt_of_le_of_ne h₁ (fun h => hu (by rw [h])),h₂,hu,he⟩
  have hr (x : ℕ) (hx : x ∈ U) : x ∈ C ↔ ¬(R x).Prime := by
    constructor
    · rintro ⟨_,r,t,h₁,h₂,h,h',_,he⟩ hpr
      exact no_product hpr ⟨r,t,h₁,h₂,h,h',he⟩
    intro h
    obtain ⟨r,t,h₁,h₂,ha,hb,he⟩ := prime_pair (by unfold R; omega) h hx.2.2.2.2
    exact ⟨hx,r,t,h₁,h₂,ha,hb,(residue r t).2 (by rw [he]; unfold R; omega),he⟩
  have hj : A ∩ C = J := by
    ext x
    have hs (ha : x ∈ A) : L x+R x=6*m := by
      have hb : x < 2*m-5 := (hA ha).1
      unfold L R q p
      omega
    constructor
    · rintro ⟨ha,_,r,t,h₁,h₂,h,h',_,he⟩
      exact ⟨ha,r,t,h₁,h₂,h,h',by rw [he,hs ha]⟩
    rintro ⟨ha,r,t,h₁,h₂,h,h',he⟩
    have ht : r*t=R x := Nat.add_left_cancel (he.trans (hs ha).symm)
    exact ⟨ha,hA ha,r,t,h₁,h₂,h,h',(residue r t).2 (by rw [ht]; unfold R; omega),ht⟩
  have he : U \ (A ∪ C) = {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧ (L x).Prime ∧ (R x).Prime} := by
    ext x
    constructor
    · rintro ⟨hu,h⟩
      refine ⟨hu.1,hu.2.1,hu.2.2.1,?_,?_⟩
      · by_contra ha
        exact h (.inl ((hl x hu).mpr ha))
      by_contra hc
      exact h (.inr ((hr x hu).mpr hc))
    rintro ⟨a,b,c,d,e⟩
    refine ⟨⟨a,b,c,prime_survives d,prime_survives e⟩,?_⟩
    rintro (h|h)
    · exact (hl x (hA h)).mp h d
    exact (hr x (hC h)).mp h e
  have hc := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hA hC) hf
  have hi := Set.ncard_union_add_ncard_inter A C (hf.subset hA) (hf.subset hC)
  rw [he] at hc
  rw [hj] at hi
  omega

theorem witnesses : OMA.R_oeis_a230230_R1.H2 ↔
    ∀ m : ℕ, 1003 < m →
    let N := 2*m-5
    let p := fun x : ℕ => x+4
    let q := fun x : ℕ => 2*m-p x
    let L := fun x : ℕ => 3*p x-10
    let R := fun x : ℕ => 3*q x+10
    {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧ (L x).Prime ∧ (R x).Prime}.Nonempty := by
  constructor
  · intro H m hm N p q L R
    obtain ⟨a,b,hab,ha,hb,hc,hd⟩ := H m (by omega) hm
    have := hb.two_le
    have := hc.two_le
    have hp : p (a-4)=a := by unfold p; omega
    have hq : q (a-4)=b := by unfold q; rw [hp]; omega
    exact ⟨a-4,by unfold N; omega,by rwa [hp],by rwa [hq],by unfold L; rwa [hp],
      by unfold R; rwa [hq]⟩
  intro H m _ hm
  obtain ⟨x,hx,ha,hb,hc,hd⟩ := H m hm
  exact ⟨x+4,2*m-(x+4),by omega,ha,hb,hc,hd⟩

/-- Lift the finite sieve estimates to simultaneous cube thresholds. -/
def H1 : Prop :=
  ∀ m : ℕ, 1003 < m →
    let N := 2*m-5
    let p := fun x : ℕ => x+4
    let q := fun x : ℕ => 2*m-p x
    let L := fun x : ℕ => 3*p x-10
    let R := fun x : ℕ => 3*q x+10
    let T := {x : ℕ | x < N ∧ p x < (p x).minFac^3 ∧ q x < (q x).minFac^3 ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    (∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ 3 < r) →
      let W := insert 2 (insert 3 S)
      let F := (range N).filter fun x => ∀ r ∈ W, ¬r ∣ p x*q x*L x*R x
      12*(2*S.card+1)^2*5^(S.card+2) ≤ N → N ≤ 12*(2*S.card+1)^2*F.card) →
    T.Nonempty

/-- Discard the semiprimes among the two summands of 2m. -/
def H2 : Prop :=
  ∀ m : ℕ, 1003 < m →
    let N := 2*m-5
    let p := fun x : ℕ => x+4
    let q := fun x : ℕ => 2*m-p x
    let L := fun x : ℕ => 3*p x-10
    let R := fun x : ℕ => 3*q x+10
    let T := {x : ℕ | x < N ∧ p x < (p x).minFac^3 ∧ q x < (q x).minFac^3 ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
    T.Nonempty → {x ∈ T | D (p x) ∨ D (q x)}.ncard < T.ncard

/-- The two semiprime losses on the 6m side do not cover all
survivors once complementary products are counted only once. -/
def H3 : Prop :=
  ∀ m : ℕ, 1003 < m →
    let N := 2*m-5
    let p := fun x : ℕ => x+4
    let q := fun x : ℕ => 2*m-p x
    let L := fun x : ℕ => 3*p x-10
    let R := fun x : ℕ => 3*q x+10
    let U := {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧
      L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
    let A := {x ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r < t ∧ t < r^2 ∧
      r%3 ≠ t%3 ∧ r*t=L x}
    let C := {x ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      r%3=t%3 ∧ r*t=R x}
    let J := {x ∈ A | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
      L x+r*t=6*m}
    U.Nonempty → A.ncard+C.ncard < U.ncard+J.ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230230_R1.H2 := by
  intro h₁ h₂ h₃
  apply witnesses.mpr
  intro m hm N p q L R
  let T := {x : ℕ | x < N ∧ p x < (p x).minFac^3 ∧ q x < (q x).minFac^3 ∧
    L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
  let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
  have ht : T.Nonempty := h₁ m hm (many m)
  have hd : {x ∈ T | D (p x) ∨ D (q x)}.ncard < T.ncard := h₂ m hm ht
  let U := {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧
    L x < (L x).minFac^3 ∧ R x < (R x).minFac^3}
  have hu : U.Nonempty := by
    by_contra hh
    have he : {x ∈ T | D (p x) ∨ D (q x)} = T := by
      ext x
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      obtain ⟨a,b,c,d,e⟩ := h
      by_cases hp : (p x).Prime
      · have hq : 1 < q x := by unfold N at a; unfold q p; omega
        exact Or.inr (prime_pair hq (fun h => hh ⟨x,a,hp,h,d,e⟩) c)
      exact Or.inl (prime_pair (by unfold p; omega) hp b)
    rw [he] at hd
    exact hd.false
  let A := {x ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r < t ∧ t < r^2 ∧
    r%3 ≠ t%3 ∧ r*t=L x}
  let C := {x ∈ U | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
    r%3=t%3 ∧ r*t=R x}
  let J := {x ∈ A | ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧
    L x+r*t=6*m}
  have hi : A.ncard+C.ncard < U.ncard+J.ncard := h₃ m hm hu
  have hc : {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧ (L x).Prime ∧ (R x).Prime}.ncard
      + (A.ncard+C.ncard) = U.ncard+J.ncard := representation_count m
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- The estimates introduce no additional conjectures beyond this step. -/
theorem equivalence : OMA.R_oeis_a230230_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun H => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  have hs := witnesses.mp H
  refine ⟨?_,?_,?_⟩
  · intro m hm N p q L R T _
    obtain ⟨x,a,b,c,d,e⟩ := hs m hm
    exact ⟨x,a,prime_survives b,prime_survives c,prime_survives d,prime_survives e⟩
  · intro m hm N p q L R T D _
    obtain ⟨x,a,b,c,d,e⟩ := hs m hm
    have hf : T.Finite := (Set.finite_Iio N).subset fun _ h => h.1
    have ht : x ∈ T := ⟨a,prime_survives b,prime_survives c,prime_survives d,prime_survives e⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun h => (h ht).2.elim (no_product b) (no_product c)⟩
  intro m hm N p q L R U A C J _
  have hf : {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧ (L x).Prime ∧ (R x).Prime}.Finite :=
    (Set.finite_Iio N).subset fun _ h => h.1
  have ht := (Set.ncard_pos hf).mpr (hs m hm)
  have hc : {x : ℕ | x < N ∧ (p x).Prime ∧ (q x).Prime ∧ (L x).Prime ∧ (R x).Prime}.ncard
      + (A.ncard+C.ncard) = U.ncard+J.ncard := representation_count m
  omega

end OMA.R_oeis_a230230_R1_H2_R2
