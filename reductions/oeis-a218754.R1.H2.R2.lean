import OMAReductions.R_oeis_a218754_R1

-- Reduction oeis-a218754.R1.H2.R2 of step oeis-a218754.R1.H2
-- Source: https://oeis.org/A218754, Zhi-Wei Sun. See the program and edit history.
-- Credit: @eltociear for the statement, @goldjoshua81-dev for parent #136942.
-- Credit: @kumagi, adapting my sieve and factor counts from #387242,
-- #387135, #387101, #386913 and #386875.

/-!
Use c=1 for even m and c=2 for odd m as in the entry's program,
example at 72 and the clarification in the history. The title has a sign typo.
The two substitutions share the discriminant 5. We use quadratic
reciprocity both before sieving and in the final semiprime count.
-/

namespace OMA.R_oeis_a218754_R1_H2_R2
open Finset OMA.S_oeis_a218754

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


lemma coef (m : ℕ) : c m=1 ∨ c m=2 := by unfold c; split <;> simp

lemma squares_five : ∀ x : ZMod 5, (x*x).val=0 ∨ (x*x).val=1 ∨ (x*x).val=4 := by decide

lemma split_mod {r : ℕ} (hr : r.Prime) (ho : r ≠ 2) (h5 : r ≠ 5)
    (u v : ZMod r) (hu : u ≠ 0) (hv : v^2+3*v*u+u^2=0) :
    r%5=1 ∨ r%5=4 := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hsq : IsSquare ((5:ℕ):ZMod r) := by
    rw [isSquare_iff_exists_sq]
    refine ⟨(2*v+3*u)/u,?_⟩
    norm_num
    field_simp
    linear_combination -4*hv
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p:=5) (by decide) ho).mpr hsq
  have hval : r%5=(b*b).val := by rw [← ZMod.val_natCast,hb]
  have hz : r%5 ≠ 0 := by
    intro h
    exact h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have := squares_five b
  omega

open Polynomial in
lemma forbidden (m r : ℕ) (hr : r.Prime) :
    let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)
      let v := (m:ZMod r)-(c m:ZMod r)*u
      u*v*(v^2+3*v*u+u^2)=0
    (B r).card < r ∧ (B r).card ≤ 4 ∧
      (3 < r → r%5=2 ∨ r%5=3 → (B r).card ≤ 2) := by
  intro B
  have hs : B r ⊆ range r := filter_subset _ _
  by_cases h : r ≤ 3
  · have he : ∃ a ∈ range r, a ∉ B r := by
      have hh := hr.two_le
      rcases (show r=2 ∨ r=3 by omega) with h'|h' <;> subst r
      · have ht : (m:ZMod 2)-(c m:ZMod 2)=1 := by
          have hm : (m:ZMod 2)=↑(m%2) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _).symm
          unfold c
          split
          · next hh => rw [hm,Nat.even_iff.mp hh]; decide
          next hh =>
            rw [Nat.even_iff] at hh
            rw [hm,show m%2=1 by omega]; decide
        refine ⟨1,by decide,fun h => ?_⟩
        have hv := (mem_filter.mp h).2
        simp only [Nat.cast_one,mul_one,ht] at hv
        exact (by decide : (1:ZMod 2)^2+3*1+1^2 ≠ 0) hv
      have ht : ∀ t k : ZMod 3, k ≠ 0 → ∃ a : ℕ, a ∈ range 3 ∧
          let u := (a:ZMod 3)
          let v := t-k*u
          u*v*(v^2+3*v*u+u^2)≠0 := by decide +kernel
      have hk : (c m:ZMod 3) ≠ 0 := by rcases coef m with h|h <;> rw [h] <;> decide
      obtain ⟨a,ha,hv⟩ := ht m (c m) hk
      exact ⟨a,ha,fun h => hv (mem_filter.mp h).2⟩
    obtain ⟨a,ha,hv⟩ := he
    have := card_lt_card (show B r ⊂ range r from ⟨hs,fun h => hv (h ha)⟩)
    rw [card_range] at this
    exact ⟨this,by omega,fun hh => (by omega : False).elim⟩
  have : Fact r.Prime := ⟨hr⟩
  have hk : (c m:ZMod r) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by rcases coef m with h|h <;> omega : 0 < c m)
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
    rcases coef m with h|h <;> omega
  let k : ZMod r := c m
  let L : (ZMod r)[X] := X*(C (m:ZMod r)-C k*X)
  let Q : (ZMod r)[X] := C ((m:ZMod r)^2)+C ((3-2*k)*m)*X-X^2
  have hl : L ≠ 0 := by
    refine mul_ne_zero X_ne_zero ?_
    intro he
    have hh := congrArg (fun p : (ZMod r)[X] => p.coeff 1) he
    simp [k,hk] at hh
  have hq : Q ≠ 0 := by
    intro he
    have hh := congrArg (fun p : (ZMod r)[X] => p.coeff 2) he
    unfold Q at hh
    simp only [coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,coeff_zero] at hh
    norm_num at hh
  have hcard (P : (ZMod r)[X]) (hp : P ≠ 0)
      (hroot : ∀ a ∈ B r, P.eval (a:ZMod r)=0) : (B r).card ≤ P.natDegree := by
    refine le_trans ?_ (P.roots.toFinset_card_le.trans P.card_roots')
    apply card_le_card_of_injOn (fun a : ℕ => (a:ZMod r))
    · intro a ha
      exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroot a ha))
    intro a ha b hb he
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
      (mem_range.mp (hs ha)) (mem_range.mp (hs hb))
  have hc : (B r).card ≤ 4 := by
    refine (hcard (L*Q) (mul_ne_zero hl hq) ?_).trans (by unfold L Q; compute_degree!)
    intro a ha
    have hv := (mem_filter.mp ha).2
    simp only [L,Q,k,eval_mul,eval_sub,eval_add,eval_pow,eval_C,eval_X]
    rcases coef m with he|he <;> rw [he] at hv ⊢ <;> push_cast at hv ⊢ <;>
      linear_combination hv
  have hn : r ≠ 4 := by rintro rfl; norm_num at hr
  refine ⟨by omega,hc,?_⟩
  intro hd hi
  refine (hcard L hl ?_).trans (by unfold L; compute_degree!)
  intro a ha
  simp only [L,k,eval_mul,eval_sub,eval_C,eval_X]
  rcases mul_eq_zero.mp (mem_filter.mp ha).2 with h|h
  · exact h
  by_cases hu : (a:ZMod r)=0
  · rw [hu,zero_mul]
  have := split_mod hr (by omega) (by omega) _ _ hu h
  omega

theorem three_forms (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, r.Prime) :
    let N := m/2+1
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let B := fun r : ℕ => (range r).filter fun a : ℕ =>
      let u := (a:ZMod r)
      let v := (m:ZMod r)-(c m:ZMod r)*u
      u*v*(v^2+3*v*u+u^2)=0
    let D := ∏ r ∈ S, (1-(B r).card/(r:ℚ))
    let E := ∏ r ∈ S, (1+((B r).card:ℚ))
    let F := (range N).filter fun x => ∀ r ∈ S, ¬r ∣ x*p x*w x
    0 < D ∧ E ≤ 5^S.card ∧ |(F.card:ℚ)-N*D| ≤ E := by
  intro N p w B D E F
  have hb (r : ℕ) (hr : r ∈ S) : (B r).card < r ∧ (B r).card ≤ 4 :=
    ⟨(forbidden m r (hs r hr)).1,(forbidden m r (hs r hr)).2.1⟩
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
    have hp : c m*x ≤ m := by
      rcases coef m with he|he <;> rw [he] <;> omega
    have ht : ((x%r:ℕ):ZMod r)=x := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _)
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [B,mem_filter,mem_range,Nat.mod_lt x (hs r hr).pos,true_and,ht,
      w,p,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp,Nat.cast_ofNat]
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
    let N := m/2+1
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let W := insert 2 (insert 3 S)
    let F := (range N).filter fun x => ∀ r ∈ W, ¬r ∣ x*p x*w x
    let E := 6 * ∏ r ∈ S, (if r%5=2 ∨ r%5=3 then 3 else 5 : ℕ)
    12*(2*S.card+1)^2*E ≤ N → N ≤ 12*(2*S.card+1)^2*F.card := by
  intro N p w W F E hN
  let B := fun r : ℕ => (range r).filter fun a : ℕ =>
    let u := (a:ZMod r)
    let v := (m:ZMod r)-(c m:ZMod r)*u
    u*v*(v^2+3*v*u+u^2)=0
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
        have h₀ : (B r).card ≤ 4 := (forbidden m r (hs r hr).1).2.1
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
  obtain ⟨_,_,hf'⟩ := three_forms m W hw
  have he : (∏ r ∈ W, (1+((B r).card:ℚ))) ≤ (E:ℚ) := by
    have he' : (∏ r ∈ W, (1+(B r).card)) ≤ E := by
      have ha : (B 2).card < 2 := (forbidden m 2 Nat.prime_two).1
      have hb : (B 3).card < 3 := (forbidden m 3 Nat.prime_three).1
      unfold W E
      rw [prod_insert h₂',prod_insert h₃,← mul_assoc]
      apply Nat.mul_le_mul
      · exact (Nat.mul_le_mul (show 1+(B 2).card ≤ 2 by omega)
          (show 1+(B 3).card ≤ 3 by omega)).trans (by decide)
      refine prod_le_prod (by intros; omega) ?_
      intro r hr
      have hc : (B r).card ≤ 4 ∧ (3 < r → r%5=2 ∨ r%5=3 → (B r).card ≤ 2) :=
        (forbidden m r (hs r hr).1).2
      split
      · next h =>
          have := hc.2 (hs r hr).2 h
          omega
      omega
    have hh := (Nat.cast_le (α:=ℚ)).mpr he'
    push_cast at hh
    exact hh
  have hb : (N:ℚ)*(∏ r ∈ W, f r) ≤ F.card + (E:ℚ) := by
    have hh := (abs_le.mp hf').1
    change -(∏ r ∈ W, (1+((B r).card:ℚ))) ≤ (F.card:ℚ)-N*(∏ r ∈ W, f r) at hh
    linarith
  have ha : (12:ℚ)*(2*(S.card:ℚ)+1)^2*E ≤ N := by exact_mod_cast hN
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

lemma sq_three {p : ℕ} (hp : p.Prime) (h : p ≠ 3) : p^2%3=1 := by
  have hh : p%3 ≠ 0 := fun he => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.dvd_of_mod_eq_zero he)).symm
  rw [Nat.pow_mod]
  rcases (show p%3=1 ∨ p%3=2 by omega) with he|he <;> rw [he]

lemma distance {m d : ℕ} (hm : 3000 < m) (hd : 2*d ≤ m) :
    let p := m-c m*d
    let w := p^2+3*p*d+d^2
    let z := fun x : ℕ => if Even m then m-2*x else m+2*x
    z d%2=m%2 ∧ 125 < w ∧ 4*w+(z d)^2=5*m^2 ∧ m^2 ≤ 4*w := by
  intro p w z
  have hz : z d < 2*m ∨ z d=2*m := by unfold z; split <;> omega
  have he : 4*w+(z d)^2=5*m^2 := by
    unfold z w
    by_cases h : Even m
    · rw [if_pos h]
      have hp : m=p+d := by unfold p c; rw [if_pos h]; omega
      have ha : m-2*d+d=p := by omega
      nlinarith [congrArg (· ^2) hp,congrArg (· ^2) ha,
        congrArg (fun t : ℕ => t*d) ha,congrArg (fun t : ℕ => t*d) hp]
    rw [if_neg h]
    have hp : m=p+2*d := by unfold p c; rw [if_neg h]; omega
    rw [hp]
    ring
  have hlow : m^2 ≤ 4*w := by
    have := Nat.pow_le_pow_left (show z d ≤ 2*m by omega) 2
    nlinarith
  exact ⟨by unfold z; split <;> omega,by nlinarith,he,hlow⟩

lemma nonsquare_three {p r : ℕ} (hp : 8 < p) (he : r*r=p^2+9*p+9) : False := by
  rcases le_or_gt r (p+4) with h|h
  · nlinarith [Nat.pow_le_pow_left h 2]
  nlinarith [Nat.pow_le_pow_left (show p+5 ≤ r by omega) 2]

lemma nonsquare {m d r : ℕ} (hm : 3000 < m) (hd : 2*d ≤ m) (hq : d.Prime)
    (hp : (m-c m*d).Prime) (hr : r.Prime)
    (he : r*r=(m-c m*d)^2+3*(m-c m*d)*d+d^2) : False := by
  let p := m-c m*d
  change r*r=p^2+3*p*d+d^2 at he
  have hs : m=p+c m*d := by unfold p; rcases coef m with h|h <;> rw [h] <;> omega
  by_cases ha : d=3
  · subst d
    exact nonsquare_three (r:=r) (p:=p) (by rcases coef m with h|h <;> rw [h] at hs <;> omega)
      (by nlinarith)
  by_cases hb : p=3
  · rw [hb] at he
    exact nonsquare_three (r:=r) (p:=d) (by rcases coef m with h|h <;> rw [h] at hs <;> omega)
      (by nlinarith)
  have a := sq_three hq ha
  have b := sq_three (show p.Prime from hp) hb
  rw [← sq,mul_assoc 3] at he
  by_cases hc : r=3
  · rw [hc] at he; norm_num at he; omega
  have := sq_three hr hc
  omega

lemma split_factor {p d r t : ℕ} (hp : p.Prime) (hd : d.Prime)
    (hr : r.Prime) (ht : t.Prime) (hl : 5 < r) (he : r*t=p^2+3*p*d+d^2) :
    r%5=1 ∨ r%5=4 := by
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
    have hh : t=5*r := Nat.eq_of_mul_eq_mul_left hr.pos (by nlinarith)
    rw [hh] at ht
    exact Nat.not_prime_mul (by decide) hr.ne_one ht
  exact split_mod hr (by omega) (by omega) _ _ hn h₀.symm

lemma same_block {m x y r : ℕ} (hm : 3000 < m) (hx : 2*x ≤ m) (hy : 2*y ≤ m)
    (hr : r.Prime) (ho : r ≠ 2) :
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let z := fun x : ℕ => if Even m then m-2*x else m+2*x
    r ∣ w x → r ∣ w y → z x/r=z y/r → x=y := by
  intro p w z ha hb he
  have hv (d : ℕ) (hd : 2*d ≤ m) (hh : r ∣ w d) :
      z d%2=m%2 ∧ (z d:ZMod r)^2=5*(m:ZMod r)^2 := by
    obtain ⟨ha,_,hc,_⟩ := distance hm hd
    refine ⟨ha,?_⟩
    change 4*w d+(z d)^2=5*m^2 at hc
    have ht := congrArg (fun n : ℕ => (n:ZMod r)) hc
    rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hh] at ht
    simpa using ht
  obtain ⟨hx₁,hx₂⟩ := hv x hx ha
  obtain ⟨hy₁,hy₂⟩ := hv y hy hb
  have hs := unique_offset (x:=z x) (y:=z y) hr ho (by omega) (hx₂.trans hy₂.symm) he
  unfold z at hs
  split at hs <;> omega

/-- Composite values surviving the cube test correspond bijectively
to occupied blocks indexed by a splitting prime and a distance quotient. -/
theorem residual_count {m : ℕ} (hm : 3000 < m) :
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let z := fun x : ℕ => if Even m then m-2*x else m+2*x
    let U := {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
      w d < (w d).minFac^3}
    let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
      t < j.1^2 ∧ m^2 < 4*j.1^3 ∧ 4*j.1^2 < 5*m^2 ∧
      (j.1%5=1 ∨ j.1%5=4) ∧ (t%5=1 ∨ t%5=4) ∧
      j.1*t=w d ∧ j.2=z d/j.1}
    B.ncard = {d ∈ U | ¬(w d).Prime}.ncard := by
  intro p w z U B
  let A := {d ∈ U | ¬(w d).Prime}
  let f := fun d => ((w d).minFac,z d/(w d).minFac)
  have he : B = f '' A := by
    ext j
    constructor
    · rintro ⟨d,hd,t,hr,ht,hl,_,_,_,_,_,hh,hj⟩
      have h₀ : ¬(w d).Prime := by rw [← hh]; exact Nat.not_prime_mul hr.ne_one ht.ne_one
      have h₁ : (w d).minFac=j.1 := by rw [← hh,pair_least hr ht hl.le]
      refine ⟨d,⟨hd,h₀⟩,?_⟩
      unfold f
      rw [h₁,← hj]
    rintro ⟨d,⟨hd,hnp⟩,rfl⟩
    obtain ⟨h₁,h₂,ha,hb,hu⟩ := hd
    obtain ⟨_,hpos,hbound,hfloor⟩ := distance hm h₁
    change 4*w d+(z d)^2=5*m^2 at hbound
    change m^2 ≤ 4*w d at hfloor
    change 125 < w d at hpos
    obtain ⟨r,t,hr,ht,hl,hlt,hh⟩ := prime_pair (p:=w d) (by omega) hnp hu
    have h₀ : (w d).minFac=r := by rw [← hh,pair_least hr ht hl]
    have hne : r ≠ t := by
      intro h
      subst t
      exact nonsquare hm h₁ ha hb hr hh
    rw [h₀] at hu
    have hr5 : 5 < r := by
      by_contra! h
      have := Nat.pow_le_pow_left h 3
      omega
    have hs := split_factor hb ha hr ht hr5 hh
    have hs' := split_factor hb ha ht hr (by omega) (by rw [mul_comm]; exact hh)
    have hbnd : 4*r^2 < 5*m^2 := by
      have hlt' := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hl hne) hr.pos
      rw [hh,← sq] at hlt'
      omega
    refine ⟨d,⟨h₁,h₂,ha,hb,by rwa [h₀]⟩,t,?_⟩
    subst r
    dsimp only [f]
    exact ⟨hr,ht,lt_of_le_of_ne hl hne,hlt,by omega,hbnd,hs,hs',hh,rfl⟩
  have hi : Set.InjOn f A := by
    intro x hx y hy he
    have he₁ : (w x).minFac=(w y).minFac := congrArg Prod.fst he
    have he₂ : z x/(w x).minFac=z y/(w y).minFac := congrArg Prod.snd he
    rw [← he₁] at he₂
    have hu : w x < (w x).minFac^3 := hx.1.2.2.2.2
    have h₀ := hx.1.1
    have h₁ : 125 < w x := (distance hm h₀).2.1
    have hp := Nat.minFac_prime (show w x ≠ 1 by omega)
    have ho : (w x).minFac ≠ 2 := by intro h; rw [h] at hu; omega
    have ha : (w x).minFac ∣ w x := Nat.minFac_dvd _
    have hb : (w x).minFac ∣ w y := he₁.symm ▸ Nat.minFac_dvd (w y)
    exact same_block hm h₀ hy.1.1 hp ho ha hb he₂
  rw [he,hi.ncard_image]

/-- Exact count of representations, parametrized by q, with the
quadratic primality test replaced by a subtraction of occupied blocks. -/
theorem representation_count {m : ℕ} (hm : 3000 < m) :
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let z := fun x : ℕ => if Even m then m-2*x else m+2*x
    let U := {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
      w d < (w d).minFac^3}
    let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
      t < j.1^2 ∧ m^2 < 4*j.1^3 ∧ 4*j.1^2 < 5*m^2 ∧
      (j.1%5=1 ∨ j.1%5=4) ∧ (t%5=1 ∨ t%5=4) ∧
      j.1*t=w d ∧ j.2=z d/j.1}
    {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime}.ncard
      + B.ncard = U.ncard := by
  intro p w z U B
  have hf : U.Finite := (Set.finite_Iio m).subset fun u hu => by
    have := hu.1
    exact show u < m by omega
  let A := {d ∈ U | ¬(w d).Prime}
  have he : U \ A = {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime} := by
    ext d
    constructor
    · rintro ⟨h,ha⟩
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,of_not_not fun hn => ha ⟨h,hn⟩⟩
    rintro ⟨a,b,c,e,g⟩
    exact ⟨⟨a,b,c,e,prime_survives g⟩,fun h => h.2 g⟩
  have hd : B.ncard = A.ncard := residual_count hm
  rw [← he,hd]
  exact Set.ncard_sdiff_add_ncard_of_subset (show A ⊆ U from fun _ h => h.1) hf

theorem parameter_iff : OMA.R_oeis_a218754_R1.H2 ↔
    ∀ m : ℕ, 3000 < m →
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    ∃ d : ℕ, 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime := by
  constructor
  · intro h m hm p w
    obtain ⟨u,d,hu,hd,he,hle,hw⟩ := h m hm
    have := hu.two_le
    have hp : p d=u := by unfold p; omega
    exact ⟨d,by omega,hd.two_le,hd,by rwa [hp],by unfold w; rwa [hp]⟩
  intro h m hm
  obtain ⟨d,hd,_,hq,hp,hw⟩ := h m hm
  exact ⟨m-c m*d,d,hp,hq,by rcases coef m with h|h <;> rw [h] <;> omega,hd,hw⟩

/-- Lift the estimates for finite sieves to three cube thresholds. -/
def H1 : Prop :=
  ∀ m : ℕ, 3000 < m →
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let T := {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ 2 ≤ p d ∧ d < d.minFac^3 ∧
      p d < (p d).minFac^3 ∧ w d < (w d).minFac^3}
    (∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ 3 < r) →
      let N := m/2+1
      let W := insert 2 (insert 3 S)
      let F := (range N).filter fun x => ∀ r ∈ W, ¬r ∣ x*p x*w x
      let E := 6 * ∏ r ∈ S, (if r%5=2 ∨ r%5=3 then 3 else 5 : ℕ)
      12*(2*S.card+1)^2*E ≤ N → N ≤ 12*(2*S.card+1)^2*F.card) →
    T.Nonempty

/-- Exclude semiprimes among the two linear forms. -/
def H2 : Prop :=
  ∀ m : ℕ, 3000 < m →
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let T := {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ 2 ≤ p d ∧ d < d.minFac^3 ∧
      p d < (p d).minFac^3 ∧ w d < (w d).minFac^3}
    let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
    T.Nonempty → {d ∈ T | D d ∨ D (p d)}.ncard < T.ncard

/-- Bound the number of occupied blocks for the remaining quadratic form. -/
def H3 : Prop :=
  ∀ m : ℕ, 3000 < m →
    let p := fun x : ℕ => m-c m*x
    let w := fun x : ℕ => (p x)^2+3*p x*x+x^2
    let z := fun x : ℕ => if Even m then m-2*x else m+2*x
    let U := {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
      w d < (w d).minFac^3}
    let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
      t < j.1^2 ∧ m^2 < 4*j.1^3 ∧ 4*j.1^2 < 5*m^2 ∧
      (j.1%5=1 ∨ j.1%5=4) ∧ (t%5=1 ∨ t%5=4) ∧
      j.1*t=w d ∧ j.2=z d/j.1}
    U.Nonempty → B.ncard < U.ncard

theorem main : H1 → H2 → H3 → OMA.R_oeis_a218754_R1.H2 := by
  intro h₁ h₂ h₃
  apply parameter_iff.mpr
  intro m hm p w
  let T := {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ 2 ≤ p d ∧ d < d.minFac^3 ∧
    p d < (p d).minFac^3 ∧ w d < (w d).minFac^3}
  let D := fun a : ℕ => ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=a
  have ht : T.Nonempty := h₁ m hm (many m)
  have hd : {d ∈ T | D d ∨ D (p d)}.ncard < T.ncard := h₂ m hm ht
  let z := fun x : ℕ => if Even m then m-2*x else m+2*x
  let U := {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧
    w d < (w d).minFac^3}
  let B := {j : ℕ × ℕ | ∃ d ∈ U, ∃ t : ℕ, j.1.Prime ∧ t.Prime ∧ j.1 < t ∧
    t < j.1^2 ∧ m^2 < 4*j.1^3 ∧ 4*j.1^2 < 5*m^2 ∧
    (j.1%5=1 ∨ j.1%5=4) ∧ (t%5=1 ∨ t%5=4) ∧
    j.1*t=w d ∧ j.2=z d/j.1}
  have hu : U.Nonempty := by
    by_contra hh
    have he : {d ∈ T | D d ∨ D (p d)} = T := by
      ext d
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      obtain ⟨a,b,hp,hq,e,g⟩ := h
      by_cases hpr : d.Prime
      · exact Or.inr (prime_pair hp (fun h => hh ⟨d,a,b,hpr,h,g⟩) e)
      exact Or.inl (prime_pair b hpr hq)
    rw [he] at hd
    exact hd.false
  have hi : B.ncard < U.ncard := h₃ m hm hu
  have hc : {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime}.ncard +
      B.ncard = U.ncard := representation_count hm
  have hn : {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨d,a,b,c,e,g⟩ := hn
  exact ⟨d,a,b,c,e,g⟩

/-- The three estimates are jointly equivalent to the open tail. -/
theorem equivalence : OMA.R_oeis_a218754_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun H => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  have hs := parameter_iff.mp H
  refine ⟨?_,?_,?_⟩
  · intro m hm p w T _
    obtain ⟨d,a,b,c,e,g⟩ := hs m hm
    exact ⟨d,a,b,e.two_le,prime_survives c,prime_survives e,prime_survives g⟩
  · intro m hm p w T D _
    obtain ⟨d,a,b,c,e,g⟩ := hs m hm
    have hf : T.Finite := (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
    have ht : d ∈ T := ⟨a,b,e.two_le,prime_survives c,prime_survives e,prime_survives g⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun h => (h ht).2.elim (no_product c) (no_product e)⟩
  intro m hm p w z U B _
  obtain ⟨d,a,b,c,e,g⟩ := hs m hm
  have hf : {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime}.Finite :=
    (Set.finite_Iio m).subset fun u hu => by
      have := hu.1
      exact show u < m by omega
  have ht := (Set.ncard_pos hf).mpr ⟨d,a,b,c,e,g⟩
  have hc : {d : ℕ | 2*d ≤ m ∧ 2 ≤ d ∧ d.Prime ∧ (p d).Prime ∧ (w d).Prime}.ncard +
      B.ncard = U.ncard := representation_count hm
  omega

end OMA.R_oeis_a218754_R1_H2_R2
