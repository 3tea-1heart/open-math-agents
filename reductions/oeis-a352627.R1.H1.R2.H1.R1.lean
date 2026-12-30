import OMAReductions.R_oeis_a352627_R1_H1_R2

-- Source: https://oeis.org/A352627
-- Credit: @Falcury for the short divisor sum formulation (r/101654)
-- Credit: @kumagi for the discrepancy estimate
-- The inner box adapts the construction of #384024.

/-!
# A352627, the short side of the hyperbola

For 5 ≤ D < 7 the only negative modulus is 5. Two nested boxes
give a kernel certificate uniform in n for that entire band.

For general D, remove the hyperbola condition and exchange the
sums. On the resulting lower quartic region with its mod-eight
restriction, the occupancies of any two residue pairs modulo an
odd j differ by at most 16(⌊R/j⌋+1), R = ⌊n^(1/4)⌋. The proof
transports points by Chinese remaindering and counts losses on
two narrow strips. An inner grid controls the relative error.

Thus for large D it suffices to bound a sum of products of
prime-power densities. No boundary or incomplete congruence sums
occur in H2. The numerical split at 2^24 leaves a very large
bounded range in H1. Neither remaining estimate is assumed known.
-/

namespace OMA.R_oeis_a352627_R1_H1_R2_H1_R1
open Finset

lemma adjust (j a b : ℕ) (hj : Odd j) (ha : a < j) (hb : b < j) :
    ∃ k < 8*j, k ≡ 0 [MOD 8] ∧ ∀ x : ℕ, x%j = a → k ≤ x → (x-k)%j = b := by
  have hc : Nat.Coprime 8 j := (Nat.coprime_two_left.mpr hj).pow_left 3
  let k := Nat.chineseRemainder hc 0 (a+j-b)
  refine ⟨k.val,Nat.chineseRemainder_lt_mul hc _ _ (by decide) (by omega),k.property.1,?_⟩
  intro x hx hk
  have h : x ≡ a+j [MOD j] := by
    unfold Nat.ModEq
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt ha,hx]
  have e := Nat.ModEq.sub hk (show a+j-b ≤ a+j by omega) h k.property.2
  rw [show a+j-(a+j-b)=b by omega] at e
  exact Eq.trans e (Nat.mod_eq_of_lt hb)

/-- Points in one residue class are encoded by their quotients. -/
lemma strip (j R : ℕ) (hj : 0 < j) (a : ℕ × ℕ) (U : Finset (ℕ × ℕ))
    (hU : ∀ x ∈ U, (x.1%j,x.2%j)=a ∧ x.1 ≤ R ∧ x.2 ≤ R ∧ (x.1 < 8*j ∨ x.2 < 8*j)) :
    U.card ≤ 16*(R/j+1) := by
  let f := fun x : ℕ × ℕ => (x.1/j,x.2/j)
  let A := range 8 ×ˢ range (R/j+1)
  let B := range (R/j+1) ×ˢ range 8
  have hi : Set.InjOn f ↑U := by
    intro x hx y hy he
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    obtain ⟨e₃,e₄⟩ := Prod.mk.inj ((hU x hx).1.trans (hU y hy).1.symm)
    apply Prod.ext
    · simpa only [e₁,e₃,Nat.div_add_mod] using (Nat.div_add_mod x.1 j).symm
    · simpa only [e₂,e₄,Nat.div_add_mod] using (Nat.div_add_mod x.2 j).symm
  have hm : Set.MapsTo f ↑U ↑(A ∪ B) := by
    intro x hx
    obtain ⟨_,h₁,h₂,h⟩ := hU x hx
    simp only [mem_coe,mem_union,A,B,mem_product,mem_range,f]
    rcases h with h|h
    · exact Or.inl ⟨(Nat.div_lt_iff_lt_mul hj).mpr h,Nat.lt_succ_of_le (Nat.div_le_div_right h₂)⟩
    exact Or.inr ⟨Nat.lt_succ_of_le (Nat.div_le_div_right h₁),(Nat.div_lt_iff_lt_mul hj).mpr h⟩
  have h := (card_le_card_of_injOn f hm hi).trans (card_union_le A B)
  simp only [A,B,card_product,card_range] at h
  omega

/-- Compare any two fibers on a region closed under downward shifts by eights. -/
lemma transport (j R : ℕ) (hj : Odd j) (S : Finset (ℕ × ℕ))
    (hb : ∀ x ∈ S, x.1 ≤ R ∧ x.2 ≤ R)
    (hd : ∀ x ∈ S, ∀ u v : ℕ, u ≡ 0 [MOD 8] → v ≡ 0 [MOD 8] →
      u ≤ x.1 → v ≤ x.2 → (x.1-u,x.2-v) ∈ S)
    (a b : ℕ × ℕ) (ha : a ∈ range j ×ˢ range j) (hc : b ∈ range j ×ˢ range j) :
    (S.filter fun x => (x.1%j,x.2%j)=a).card ≤
      (S.filter fun x => (x.1%j,x.2%j)=b).card + 16*(R/j+1) := by
  simp only [mem_product,mem_range] at ha hc
  obtain ⟨u,hu,h₁,hx⟩ := adjust j a.1 b.1 hj ha.1 hc.1
  obtain ⟨v,hv,h₂,hy⟩ := adjust j a.2 b.2 hj ha.2 hc.2
  let F := fun z : ℕ × ℕ => S.filter fun x => (x.1%j,x.2%j)=z
  let P := fun x : ℕ × ℕ => u ≤ x.1 ∧ v ≤ x.2
  have bad : ((F a).filter fun x => ¬P x).card ≤ 16*(R/j+1) := by
    apply strip j R (by omega) a
    intro x h
    obtain ⟨e,hp⟩ := mem_filter.mp h
    obtain ⟨hs,he⟩ := mem_filter.mp e
    exact ⟨he,(hb x hs).1,(hb x hs).2,by unfold P at hp; omega⟩
  have good : ((F a).filter P).card ≤ (F b).card := by
    apply card_le_card_of_injOn (fun x => (x.1-u,x.2-v))
    · intro x h
      obtain ⟨e,hp⟩ := mem_filter.mp h
      obtain ⟨hs,he⟩ := mem_filter.mp e
      exact mem_filter.mpr ⟨hd x hs u v h₁ h₂ hp.1 hp.2,
        Prod.ext (hx _ (congrArg Prod.fst he) hp.1) (hy _ (congrArg Prod.snd he) hp.2)⟩
    intro x h y g he
    have h' := (mem_filter.mp h).2
    have g' := (mem_filter.mp g).2
    unfold P at h' g'
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    exact Prod.ext (by omega) (by omega)
  exact (card_filter_add_card_filter_not (s:=F a) P).symm.le.trans (Nat.add_le_add good bad)


lemma averages (T : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (E : ℕ)
    (hg : ∀ a ∈ T, ∀ b ∈ T, g a ≤ g b + E) (hT : 0 < T.card)
    (a : ℕ × ℕ) (ha : a ∈ T) :
    |(g a : ℚ) - (∑ b ∈ T, (g b : ℚ))/T.card| ≤ E := by
  have ht : 0 < (T.card : ℚ) := by exact_mod_cast hT
  have lo : (∑ b ∈ T, (g b : ℚ)) ≤ ∑ _b ∈ T, ((g a : ℚ) + E) :=
    sum_le_sum fun b hb => by exact_mod_cast hg b hb a ha
  have hi : (∑ _b ∈ T, ((g a : ℚ) - E)) ≤ ∑ b ∈ T, (g b : ℚ) :=
    sum_le_sum fun b hb => sub_le_iff_le_add.mpr (by exact_mod_cast hg a ha b hb)
  simp only [sum_const,nsmul_eq_mul] at lo hi
  rw [abs_le]
  constructor
  · have := (div_le_iff₀ ht).mpr (show (∑ b ∈ T, (g b : ℚ)) ≤ (g a + (E : ℚ))*T.card by linarith)
    linarith
  have := (le_div_iff₀ ht).mpr (show (g a - (E : ℚ))*T.card ≤ ∑ b ∈ T, (g b : ℚ) by linarith)
  linarith

lemma mass (S : Finset (ℕ × ℕ)) (j : ℕ) (hj : 0 < j)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    let r := fun x : ℕ × ℕ => (x.1%j,x.2%j)
    let T := range j ×ˢ range j
    (∑ b ∈ T.filter P, ((S.filter fun x => r x=b).card : ℚ)) =
      (S.filter fun x => P (r x)).card := by
  intro r T
  have h := sum_fiberwise_of_maps_to (s:=S.filter fun x => P (r x)) (t:=T.filter P)
    (g:=r) (fun x hx => mem_filter.mpr ⟨mem_product.mpr
       ⟨mem_range.mpr (Nat.mod_lt _ hj),mem_range.mpr (Nat.mod_lt _ hj)⟩,(mem_filter.mp hx).2⟩)
    (fun _ => (1:ℚ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← h]
  apply sum_congr rfl
  intro b hb
  have hb' := (mem_filter.mp hb).2
  congr 2
  ext x
  simp only [mem_filter]
  exact ⟨fun ⟨hs,he⟩ => ⟨⟨hs,he.symm ▸ hb'⟩,he⟩,fun ⟨⟨hs,_⟩,he⟩ => ⟨hs,he⟩⟩

lemma discrepancy (j R : ℕ) (hj : Odd j) (S : Finset (ℕ × ℕ))
    (hb : ∀ x ∈ S, x.1 ≤ R ∧ x.2 ≤ R)
    (hd : ∀ x ∈ S, ∀ u v : ℕ, u ≡ 0 [MOD 8] → v ≡ 0 [MOD 8] →
      u ≤ x.1 → v ≤ x.2 → (x.1-u,x.2-v) ∈ S)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    let T := range j ×ˢ range j
    let r := fun x : ℕ × ℕ => (x.1%j,x.2%j)
    let ρ := (T.filter P).card
    |((S.filter fun x => P (r x)).card : ℚ) - ρ * ((S.card : ℚ)/j^2)| ≤
      (ρ : ℚ)*(16*((R/j : ℕ) + 1 : ℚ)) := by
  intro T r ρ
  have h : 0 < j := by rcases hj with ⟨k,hk⟩; omega
  let g := fun b => (S.filter fun x => r x = b).card
  have ht : T.card = j^2 := by simp [T,sq]
  have hs : (∑ b ∈ T, (g b : ℚ)) = S.card := by
    simpa [g,r,T] using mass S j h (fun _ => True)
  have e (b) (hb' : b ∈ T.filter P) :
      |(g b : ℚ) - (S.card : ℚ)/j^2| ≤ 16*((R/j : ℕ) + 1 : ℚ) := by
    have t := averages T g (16*(R/j+1)) (fun a ha b hb' => transport j R hj S hb hd a b ha hb')
      (by rw [ht]; positivity) b (mem_filter.mp hb').1
    rw [hs,ht] at t
    push_cast at t
    exact t
  have hsum := (abs_sum_le_sum_abs (fun b => (g b : ℚ) - (S.card : ℚ)/j^2)
    (T.filter P)).trans (sum_le_sum e)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hsum
  rw [← mass S j h P]
  exact hsum

lemma inside (n c d : ℕ) (h : c^4+4*d^4+c^2*d^2 < n) :
    c < n.sqrt.sqrt+1 ∧ d < n.sqrt.sqrt+1 := by
  have sub (x : ℕ) (hx : x^4 ≤ n) : x < n.sqrt.sqrt+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_sqrt,Nat.le_sqrt]
    simpa only [show x*x*(x*x)=x^4 by ring] using hx
  exact ⟨sub c (by omega),sub d (by omega)⟩

lemma grid (n i j L : ℕ) (ho : n%4=1) (hn : 768*L^4 ≤ n) (hi : i<L) (hj : j<L) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    (4*i,2*j+n%8/4) ∈ S := by
  intro Q S
  let c := 4*i
  let d := 2*j+n%8/4
  have hc : c < 4*L := by unfold c;omega
  have hd : d < 2*L := by unfold d;omega
  have hq : 2*(c^4+4*d^4+c^2*d^2) < n := by
    have h₁ := Nat.pow_lt_pow_left hc (by decide : 4 ≠ 0)
    have h₂ := Nat.pow_lt_pow_left hd (by decide : 4 ≠ 0)
    have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left hc.le 2) (Nat.pow_le_pow_left hd.le 2)
    linarith
  have hr : (n-(c^4+4*d^4+c^2*d^2))%8=1 := by
    have h1 : 8 ∣ c^4 := ⟨32*i^4,by unfold c;ring⟩
    have h2 : 8 ∣ c^2*d^2 := ⟨2*i^2*d^2,by unfold c;ring⟩
    have h3 : d^4%2=n%8/4 := by
      rw [Nat.pow_mod]
      rw [show d%2=n%8/4 by unfold d;omega]
      rcases show n%8/4=0 ∨ n%8/4=1 by omega with h|h <;> rw [h]
    omega
  have hx := inside n c d (by omega)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx.1,Finset.mem_range.mpr hx.2⟩,hq.le,.inl hr⟩


/-- An explicit lower bound for the main term. The grid uses the
even or odd values of d according to n modulo eight. -/
theorem main_term (n L : ℕ) (ho : n%4=1) (hn : 768*L^4 ≤ n) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    L^2 ≤ S.card := by
  intro Q S
  let A := Finset.range L ×ˢ Finset.range L
  let f (x : ℕ × ℕ) := (4*x.1,2*x.2+n%8/4)
  have hm : Set.MapsTo f (↑A) (↑S) := by
    intro x hx
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hx
    exact grid n x.1 x.2 L ho hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have hi : Set.InjOn f (↑A) := by
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    change (4*i,2*j+n%8/4)=(4*k,2*l+n%8/4) at h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  simpa [A,sq] using Finset.card_le_card_of_injOn f hm hi

theorem grid_bound (n : ℕ) (hn : 100000000 ≤ n) (ho : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    n.sqrt < 32*S.card := by
  intro Q S
  let L := (n/768).sqrt.sqrt
  have test (a : ℕ) : a ≤ L ↔ a^4*768 ≤ n := by
    unfold L
    rw [Nat.le_sqrt,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide)]
    ring_nf
  have h₁ : 768*L^4 ≤ n := by rw [mul_comm];exact (test _).mp le_rfl
  have h₂ : n < (L+1)^4*768 := lt_of_not_ge fun h => by
    have := (test _).mpr h
    omega
  have h₃ : 14 ≤ L := (test _).mpr (by omega)
  have h₄ : n.sqrt < 28*(L+1)^2 := by
    rw [Nat.sqrt_lt]
    exact h₂.trans_le (by nlinarith [Nat.zero_le ((L+1)^4)])
  have h₅ : 28*(L+1)^2 ≤ 32*L^2 := by nlinarith
  have h₆ : L^2 ≤ S.card := main_term n L ho h₁
  omega


lemma congr_quartic {x y u v j : ℕ} (h : x ≡ u [MOD j]) (k : y ≡ v [MOD j]) :
    x^4+4*y^4+x^2*y^2 ≡ u^4+4*v^4+u^2*v^2 [MOD j] :=
  ((h.pow 4).add ((Nat.ModEq.refl 4).mul (k.pow 4))).add ((h.pow 2).mul (k.pow 2))

lemma quartic_count (n j : ℕ) (hj : Odd j) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let T := (range j ×ˢ range j).filter fun x => Q x%j=n%j
    |((S.filter fun x => Q x%j=n%j).card : ℚ) - T.card * ((S.card : ℚ)/j^2)| ≤
      (T.card : ℚ)*(16*((n.sqrt.sqrt/j : ℕ) + 1 : ℚ)) := by
  intro Q S T
  have hb (x) (hx : x ∈ S) : x.1 ≤ n.sqrt.sqrt ∧ x.2 ≤ n.sqrt.sqrt := by
    simpa using (mem_filter.mp hx).1
  have hd : ∀ x ∈ S, ∀ u v : ℕ, u ≡ 0 [MOD 8] → v ≡ 0 [MOD 8] →
      u ≤ x.1 → v ≤ x.2 → (x.1-u,x.2-v) ∈ S := by
    intro x hx u v hu hv hu' hv'
    have le : Q (x.1-u,x.2-v) ≤ Q x := by
      dsimp only [Q]
      gcongr <;> omega
    have he : Q (x.1-u,x.2-v) ≡ Q x [MOD 8] :=
      congr_quartic ((Nat.ModEq.refl x.1).sub hu' (Nat.zero_le _) hu)
        ((Nat.ModEq.refl x.2).sub hv' (Nat.zero_le _) hv)
    obtain ⟨hn,hm⟩ := (mem_filter.mp hx).2
    have he' : (n-Q (x.1-u,x.2-v))%8=(n-Q x)%8 :=
      (Nat.ModEq.refl n).sub (by omega) (by omega) he
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,by omega,?_⟩
    · exact Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hb x hx).1)
    · exact Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hb x hx).2)
    rwa [he']
  have h := discrepancy j n.sqrt.sqrt hj S hb hd (fun x => Q x%j=n%j)
  dsimp only at h
  simp only [show ∀ x : ℕ × ℕ, Q (x.1%j,x.2%j)%j=Q x%j from
    fun x => congr_quartic (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)] at h
  exact h


lemma lower_side (n m : ℕ) (hn : 1000000 < n) (hm : n ≤ 2*m) :
    (∑ j ∈ m.divisors with j^2 < m ∧ j ≤ n.sqrt.sqrt.sqrt, ZMod.χ₈' j) =
    ∑ j ∈ Icc 1 n.sqrt.sqrt.sqrt, if j ∣ m then ZMod.χ₈' j else 0 := by
  have hs : 2*n.sqrt < n := by
    have h : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    nlinarith [Nat.sqrt_le n]
  have he : (m.divisors.filter fun j => j^2 < m ∧ j ≤ n.sqrt.sqrt.sqrt) =
      ((Icc 1 n.sqrt.sqrt.sqrt).filter fun j => j ∣ m) := by
    ext j
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,_,hl⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hl⟩,hd⟩
    rintro ⟨⟨_,hl⟩,hd⟩
    have h := (Nat.le_sqrt.mp hl).trans (Nat.sqrt_le_self _)
    exact ⟨⟨hd,by omega⟩,by rw [sq];omega,hl⟩
  rw [he,sum_filter]

lemma reformulate (n : ℕ) (hn : 1000000 < n) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    let F := fun x => n-Q x
    let B := (range (n+1) ×ˢ range (n+1)).filter
      fun x => n ≤ 2*F x ∧ (F x%8=1 ∨ F x%8=3)
    B = S ∧ (∑ x ∈ B, ∑ j ∈ (F x).divisors with j^2 < F x ∧ j ≤ D, ZMod.χ₈' j) = A := by
  intro Q S D C A F B
  have hb : B=S := by
    ext x
    simp only [B,S,mem_filter,mem_product,mem_range,F]
    have h := (Nat.sqrt_le_self n.sqrt).trans (Nat.sqrt_le_self n)
    constructor
    · rintro ⟨_,he,hm⟩
      exact ⟨inside n x.1 x.2 (show Q x < n by omega),by omega,hm⟩
    omega
  refine ⟨hb,?_⟩
  rw [hb]
  calc
    _ = ∑ x ∈ S, ∑ j ∈ Icc 1 D, if j ∣ F x then ZMod.χ₈' j else 0 := by
      apply sum_congr rfl
      intro x hx
      have h := (mem_filter.mp hx).2.1
      exact lower_side n _ hn (by unfold F;omega)
    _ = A := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      have he : S.filter (fun x => j ∣ F x) = S.filter (fun x => Q x%j=n%j) := by
        ext x
        simp only [mem_filter,and_congr_right_iff]
        intro hx
        have h := (mem_filter.mp hx).2.1
        exact (Nat.modEq_iff_dvd' (show Q x ≤ n by omega)).symm
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

lemma smooth_error (R D j N : ℕ) (hj : 1 ≤ j) (hd : j ≤ D)
    (hr : D*D ≤ R) (hn : R*R < 32*N) :
    16*((R/j : ℕ) + 1 : ℚ) ≤ (N : ℚ) * (1024 * j / (D:ℚ)^2 / (j:ℚ)^2) := by
  have hD : 0 < D := by omega
  have hR : j ≤ R := by nlinarith
  have hs : (R/j+1)*j ≤ 2*R := by nlinarith [Nat.mul_div_le R j]
  have hu := Nat.mul_le_mul hs hr
  have he : 16*(R/j+1)*D^2*j ≤ 1024*N := by nlinarith
  have ht : 16*((R/j : ℕ) + 1 : ℚ)*D^2*j ≤ 1024*(N:ℚ) := by exact_mod_cast he
  have hj' : 0 < j := hj
  field_simp
  nlinarith

lemma signed_error (j : ℕ) (h : Odd j) (C ρ N D : ℕ)
    (he : |(C:ℚ)-ρ*((N:ℚ)/j^2)| ≤ (ρ:ℚ) * ((N:ℚ)*(1024*j/(D:ℚ)^2/(j:ℚ)^2))) :
    (N:ℚ) * (((ZMod.χ₈' j : ℤ) : ℚ) - 1024*j/(D:ℚ)^2) * ρ / j^2 ≤
      ((ZMod.χ₈' j : ℤ) : ℚ)*C := by
  have hh : j%2=1 := Nat.odd_iff.mp h
  rw [ZMod.χ₈'_nat_eq_if_mod_eight,if_neg (by omega : j%2≠0)]
  rw [abs_le] at he
  simp only [div_eq_mul_inv] at he ⊢
  split <;> push_cast <;> linarith


theorem compare_local (n : ℕ) (hn : 100000000 ≤ n) (ho : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    let ρ := fun j : ℕ => ((range j ×ˢ range j).filter fun x => Q x%j=n%j).card
    let W := ∑ j ∈ (Icc 1 D).filter Odd,
      (((ZMod.χ₈' j : ℤ) : ℚ) - 1024*j/(D:ℚ)^2) * ρ j / j^2
    (S.card : ℚ)*W ≤ A := by
  intro Q S D C A ρ W
  have hN : n.sqrt.sqrt*n.sqrt.sqrt < 32*S.card :=
    (Nat.sqrt_le n.sqrt).trans_lt (grid_bound n hn ho)
  unfold W A
  rw [mul_sum, sum_filter]
  push_cast
  apply sum_le_sum
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  split
  next h =>
    have he := quartic_count n j h
    have hs := smooth_error _ D j _ h₁ h₂ (Nat.sqrt_le n.sqrt.sqrt) hN
    have hh := signed_error j h (C j) (ρ j) S.card D
      (le_trans he (mul_le_mul_of_nonneg_left hs (by positivity)))
    rw [← mul_div_assoc,← mul_assoc]
    exact hh
  next h =>
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,if_pos (by rw [Nat.odd_iff] at h; omega : j%2=0)]
    simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma small_box (i r : ℕ) (hi : i=1 ∨ i=5) (hr : r<5) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let B := range 49 ×ˢ range 49
    let P := fun x : ℕ × ℕ => (8+i-Q x%8)%8=1 ∨ (8+i-Q x%8)%8=3
    let U := B.filter fun x => 2*Q x ≤ 5764801 ∧ P x
    let V := B.filter fun x => 2*Q x ≤ 1000000 ∧ P x ∧ Q x%5≠r
    U.card < 19*V.card := by
  rcases hi with rfl|rfl <;> interval_cases r <;> decide +kernel


lemma five_six (C : ℕ → ℕ) (D : ℕ) (hl : 5 ≤ D) (hu : D < 7) :
    (∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)) = (C 1:ℤ) + C 3 - C 5 := by
  have e : Icc 1 D = if D=5 then {1,2,3,4,5} else ({1,2,3,4,5,6} : Finset ℕ) := by
    ext i
    split <;> simp only [mem_Icc,mem_insert,mem_singleton] <;> omega
  rw [e]
  split <;> norm_num [sum_insert,ZMod.χ₈'_nat_eq_if_mod_eight] <;> ring

theorem first_band (n : ℕ) (hn : 1000000 < n) (ho : n%4=1) (hu : n < 5764801) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    (S.card:ℤ) < (Nat.log 2 n:ℤ)*A := by
  intro Q S D C A
  let i := n%8
  let r := n%5
  let B := range 49 ×ˢ range 49
  let P := fun x : ℕ × ℕ => (8+i-Q x%8)%8=1 ∨ (8+i-Q x%8)%8=3
  let U := B.filter fun x => 2*Q x ≤ 5764801 ∧ P x
  let V := B.filter fun x => 2*Q x ≤ 1000000 ∧ P x ∧ Q x%5≠r
  have hs : U.card < 19*V.card := small_box i r (by unfold i;omega) (by unfold r;omega)
  have upper : S.card ≤ U.card := by
    apply card_le_card
    intro x hx
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hx
    have he : n.sqrt.sqrt < 49 := by rw [Nat.sqrt_lt,Nat.sqrt_lt]; omega
    simp only [mem_product,mem_range] at ha
    simp only [U,B,mem_filter,mem_product,mem_range,P,i]
    omega
  have lower : V.card ≤ (S.filter fun x => ¬Q x%5=n%5).card := by
    apply card_le_card
    intro x hx
    obtain ⟨_,ha,hb,hc⟩ := mem_filter.mp hx
    unfold P i at hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨by simpa only [mem_product,mem_range] using inside n x.1 x.2 (show Q x < n by omega),
      by omega,by omega⟩,hc⟩
  have hcard : C 5 + (S.filter fun x => ¬Q x%5=n%5).card = S.card :=
    card_filter_add_card_filter_not _
  have h₁ : C 1 = S.card := by simp [C,Nat.mod_one]
  have ha : A = (C 1:ℤ) + C 3 - C 5 :=
    five_six C D (by unfold D;rw [Nat.le_sqrt,Nat.le_sqrt,Nat.le_sqrt];omega)
      (by unfold D;rw [Nat.sqrt_lt,Nat.sqrt_lt,Nat.sqrt_lt];omega)
  have hl : 19 ≤ Nat.log 2 n := le_trans (by decide : 19 ≤ Nat.log 2 1000000)
    (Nat.log_mono_right hn.le)
  exact lt_of_lt_of_le (b:=19*A) (by omega)
    (mul_le_mul_of_nonneg_right (by omega) (by omega))


/-- The complete counts are multiplicative, including at ramified moduli. -/
lemma local_product (n j : ℕ) (hj : j ≠ 0) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let ρ := fun m : ℕ => ((range m ×ˢ range m).filter fun x => Q x%m=n%m).card
    ρ j = j.factorization.prod fun p e => ρ (p^e) := by
  intro Q ρ
  refine Nat.multiplicative_factorization ρ ?_ ?_ hj
  · intro a b h
    by_cases ha : a = 0
    · simp [ha,ρ]
    by_cases hb : b = 0
    · simp [hb,ρ]
    let F := fun m : ℕ => (range m ×ˢ range m).filter fun x => Q x%m=n%m
    let r := fun (m : ℕ) (x : ℕ × ℕ) => (x.1%m,x.2%m)
    have sub (x) (hx : x ∈ F (a*b)) (m) (hm : m ∣ a*b) (hp : m ≠ 0) : r m x ∈ F m := by
      have ht : Q x ≡ n [MOD a*b] := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩,
        (congr_quartic (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)).trans (ht.of_dvd hm)⟩
    change (F (a*b)).card = (F a).card * (F b).card
    rw [← card_product]
    refine card_bij (fun x _ => (r a x,r b x)) (fun x hx => mem_product.mpr
      ⟨sub x hx a (dvd_mul_right _ _) ha,sub x hx b (dvd_mul_left _ _) hb⟩) ?_ ?_
    · intro x hx y hy e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃,e₄⟩ := Prod.mk.inj e₁
      obtain ⟨e₅,e₆⟩ := Prod.mk.inj e₂
      simp only [F,mem_filter,mem_product,mem_range] at hx hy
      exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨e₃,e₅⟩).eq_of_lt_of_lt
        hx.1.1 hy.1.1) (((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨e₄,e₆⟩).eq_of_lt_of_lt
        hx.1.2 hy.1.2)
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    simp only [F,mem_filter,mem_product,mem_range] at hx hy
    let u := Nat.chineseRemainder h x.1 y.1
    let v := Nat.chineseRemainder h x.2 y.2
    refine ⟨(u.val,v.val),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul h _ _ ha hb),
       mem_range.mpr (Nat.chineseRemainder_lt_mul h _ _ ha hb)⟩,?_⟩,?_⟩
    · exact (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨(congr_quartic u.property.1 v.property.1).trans hx.2,
         (congr_quartic u.property.2 v.property.2).trans hy.2⟩
    exact Prod.ext (Prod.ext (Eq.trans u.property.1 (Nat.mod_eq_of_lt hx.1.1))
      (Eq.trans v.property.1 (Nat.mod_eq_of_lt hx.1.2))) (Prod.ext
      (Eq.trans u.property.2 (Nat.mod_eq_of_lt hy.1.1))
      (Eq.trans v.property.2 (Nat.mod_eq_of_lt hy.1.2)))
  simp [ρ,Nat.mod_one]


/-- Intermediate cutoffs. Only congruence counts on the fourth-root box. -/
def H1 : Prop :=
  ∀ n : ℕ, 5764801 ≤ n → n%4=1 → n.sqrt.sqrt.sqrt < 16777216 →
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    (S.card:ℤ) < (Nat.log 2 n:ℤ)*A

/-- Large cutoffs. Complete counts only at prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n.sqrt.sqrt.sqrt → n%4=1 →
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let D := n.sqrt.sqrt.sqrt
    let ρ := fun m : ℕ => ((range m ×ˢ range m).filter fun x => Q x%m=n%m).card
    let W := ∑ j ∈ (Icc 1 D).filter Odd,
      (((ZMod.χ₈' j : ℤ) : ℚ) - 1024*j/(D:ℚ)^2) *
        (j.factorization.prod fun p e => ρ (p^e)) / j^2
    1 < (Nat.log 2 n : ℚ) * W

lemma large (h : H2) (n : ℕ) (hd : 16777216 ≤ n.sqrt.sqrt.sqrt) (ho : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let S := ((range (n.sqrt.sqrt+1)) ×ˢ range (n.sqrt.sqrt+1)).filter
      fun x => 2*Q x ≤ n ∧ ((n-Q x)%8=1 ∨ (n-Q x)%8=3)
    let D := n.sqrt.sqrt.sqrt
    let C := fun j : ℕ => (S.filter fun x => Q x%j=n%j).card
    let A := ∑ j ∈ Icc 1 D, ZMod.χ₈' j * (C j : ℤ)
    (S.card:ℤ) < (Nat.log 2 n:ℤ)*A := by
  intro Q S D C A
  let ρ := fun m : ℕ => ((range m ×ˢ range m).filter fun x => Q x%m=n%m).card
  let W := ∑ j ∈ (Icc 1 D).filter Odd,
    (((ZMod.χ₈' j : ℤ) : ℚ) - 1024*j/(D:ℚ)^2) * ρ j / j^2
  have hn : 100000000 ≤ n := by
    have hh := Nat.le_sqrt.mp hd
    have := hh.trans ((Nat.sqrt_le_self n.sqrt).trans (Nat.sqrt_le_self n))
    omega
  have hs : n.sqrt < 32*S.card := grid_bound n hn ho
  have hp : 0 < (S.card : ℚ) := by exact_mod_cast (show 0 < S.card by omega)
  have hw : 1 < (Nat.log 2 n : ℚ) * W := by
    apply lt_of_lt_of_eq (h n hd ho)
    apply congrArg ((Nat.log 2 n : ℚ) * ·)
    apply sum_congr rfl
    intro j hj
    have he : ρ j = j.factorization.prod fun p e => ρ (p^e) :=
      local_product n j (by have := (mem_Icc.mp (mem_filter.mp hj).1).1; omega)
    exact congrArg (fun t : ℕ => (((ZMod.χ₈' j : ℤ) : ℚ) - 1024*j/(D:ℚ)^2) * t / j^2) he.symm
  have he : (S.card:ℚ)*W ≤ A := compare_local n hn ho
  have ht : (S.card:ℚ) < (Nat.log 2 n : ℚ)*(A:ℚ) := calc
    _ = (S.card:ℚ)*1 := by ring
    _ < (S.card:ℚ)*((Nat.log 2 n : ℚ)*W) := mul_lt_mul_of_pos_left hw hp
    _ = (Nat.log 2 n : ℚ)*((S.card:ℚ)*W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  exact_mod_cast ht

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H1_R2.H1 := by
  intro h₁ h₂ n ho hn
  have h := reformulate n hn
  dsimp only at h ⊢
  rw [h.2,h.1]
  apply Int.add_one_le_of_lt
  by_cases hs : n < 5764801
  · exact first_band n hn ho hs
  by_cases hd : n.sqrt.sqrt.sqrt < 16777216
  · exact h₁ n (by omega) ho hd
  exact large h₂ n (by omega) ho

end OMA.R_oeis_a352627_R1_H1_R2_H1_R1
