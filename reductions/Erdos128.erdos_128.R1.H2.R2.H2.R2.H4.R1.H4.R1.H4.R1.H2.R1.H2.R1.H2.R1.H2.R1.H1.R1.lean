import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split the long residual odd cycle by whether each vertex meets both anchor
neighborhoods. If a cycle vertex misses one neighborhood, deleting that
vertex leaves an odd cycle of length at least the original length.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- A shortest odd closed walk is a cycle. Removing a proper closed subwalk
gives two shorter closed walks, one of which must have odd length. -/
private lemma odd_cycle_of_not_two_colorable {W : Type} (G : SimpleGraph W)
    (h : ¬ G.Colorable 2) :
    ∃ a : W, ∃ w : G.Walk a a, w.IsCycle ∧ Odd w.length := by
  classical
  have hex : ∃ k : ℕ, ∃ a : W, ∃ w : G.Walk a a, Odd w.length ∧ w.length = k := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at h
    push Not at h
    obtain ⟨a, w, hw⟩ := h
    exact ⟨w.length, a, w, Nat.not_even_iff_odd.mp hw, rfl⟩
  obtain ⟨a, w, hwOdd, hwLen⟩ := Nat.find_spec hex
  have hmin {b : W} (p : G.Walk b b) (hp : Odd p.length) : w.length ≤ p.length := by
    rw [hwLen]
    exact Nat.find_min' hex ⟨b, p, hp, rfl⟩
  have hwpos : 0 < w.length := by
    rcases hwOdd with ⟨k, hk⟩
    omega
  have hnw : ¬ w.Nil := by
    intro hw
    simp [hw.eq_nil] at hwpos
  have htail : w.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil]
    intro b p hp
    by_contra hpn
    obtain ⟨l, r, hsplit⟩ := hp
    have hlen := congrArg SimpleGraph.Walk.length hsplit
    simp only [SimpleGraph.Walk.length_append] at hlen
    have htailLen := SimpleGraph.Walk.length_tail_add_one hnw
    have hpPos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hpn
    by_cases hpOdd : Odd p.length
    · have := hmin p hpOdd
      omega
    · let q := (SimpleGraph.Walk.cons (w.adj_snd hnw) l).append r
      have hqLen : q.length = l.length + r.length + 1 := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      have hpEven := Nat.not_odd_iff_even.mp hpOdd
      have hqOdd : Odd q.length := by
        obtain ⟨i, hi⟩ := hpEven
        obtain ⟨j, hj⟩ := hwOdd
        have hjge : i ≤ j := by omega
        refine ⟨j - i, ?_⟩
        omega
      have := hmin q hqOdd
      omega
  have hwne1 : w.length ≠ 1 := by
    intro h1
    have hAdj := w.adj_snd hnw
    have hs : w.snd = a := by
      change w.getVert 1 = a
      rw [← h1]
      exact w.getVert_length
    rw [hs] at hAdj
    exact G.irrefl hAdj
  have hwCycle : w.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨htail, ?_⟩
    obtain ⟨k, hk⟩ := hwOdd
    omega
  exact ⟨a, w, hwCycle, hwOdd⟩

private lemma colorable_of_missing_side {V : Type} {G : SimpleGraph V} {u v : V}
    (hTF : G.CliqueFree 3) (z : (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V))
    (hmiss : ¬ (∃ a, G.Adj u a ∧ G.Adj z.1 a) ∨ ¬ (∃ a, G.Adj v a ∧ G.Adj z.1 a))
    (hb : ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).induce {x | x ≠ z}).Colorable 2) :
    G.Colorable 4 := by
  classical
  obtain ⟨c⟩ := hb
  let R := (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)
  let lift (i : Fin 2) : Fin 4 := ⟨i.val + 2, by have := i.isLt; omega⟩
  have lift_ne_zero (i : Fin 2) : lift i ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    change i.val + 2 = 0 at hval
    omega
  have lift_ne_one (i : Fin 2) : lift i ≠ 1 := by
    intro h
    have hval := congrArg Fin.val h
    change i.val + 2 = 1 at hval
    omega
  have lift_inj : Function.Injective lift := by
    intro a b h
    apply Fin.ext
    have hval := congrArg Fin.val h
    change a.val + 2 = b.val + 2 at hval
    omega
  let res (x : R) : Fin 4 :=
    if hx : x = z then (if (∃ a, G.Adj u a ∧ G.Adj z.1 a) then 1 else 0)
    else lift (c ⟨x, hx⟩)
  have hres0 (x : R) (h : res x = 0) : ¬ (∃ a, G.Adj u a ∧ G.Adj x.1 a) := by
    by_cases hz : x = z
    · subst x
      intro hu
      simp [res, hu] at h
    · rw [show res x = lift (c ⟨x,hz⟩) by simp [res, hz]] at h
      exact (lift_ne_zero _ h).elim
  have hres1 (x : R) (h : res x = 1) : ¬ (∃ a, G.Adj v a ∧ G.Adj x.1 a) := by
    by_cases hz : x = z
    · subst x
      rcases hmiss with hu | hv
      · simp [res, hu] at h
      · exact hv
    · rw [show res x = lift (c ⟨x,hz⟩) by simp [res, hz]] at h
      exact (lift_ne_one _ h).elim
  have hres (x y : R) (he : G.Adj x.1 y.1) : res x ≠ res y := by
    by_cases hx : x = z <;> by_cases hy : y = z
    · subst x y
      exact (G.irrefl he).elim
    · by_cases hu : (∃ a, G.Adj u a ∧ G.Adj z.1 a)
      · simpa only [res, dif_pos hx, dif_neg hy, if_pos hu] using (lift_ne_one (c ⟨y,hy⟩)).symm
      · simpa only [res, dif_pos hx, dif_neg hy, if_neg hu] using (lift_ne_zero (c ⟨y,hy⟩)).symm
    · by_cases hu : (∃ a, G.Adj u a ∧ G.Adj z.1 a)
      · simpa only [res, dif_neg hx, dif_pos hy, if_pos hu] using lift_ne_one (c ⟨x,hx⟩)
      · simpa only [res, dif_neg hx, dif_pos hy, if_neg hu] using lift_ne_zero (c ⟨x,hx⟩)
    · intro h
      have hcol : c ⟨x,hx⟩ = c ⟨y,hy⟩ := lift_inj (by simpa only [res, dif_neg hx, dif_neg hy] using h)
      have he' : ((G.induce R).induce {p | p ≠ z}).Adj ⟨x,hx⟩ ⟨y,hy⟩ := he
      exact c.valid he' hcol
  have hr (x : V) (hu : ¬ G.Adj u x) (hv : ¬ G.Adj v x) : x ∈ R :=
    ⟨Set.mem_univ x, fun h => h.elim hu hv⟩
  let color (x : V) : Fin 4 :=
    if hu : G.Adj u x then 0
    else if hv : G.Adj v x then 1
    else res ⟨x,hr x hu hv⟩
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y he
  by_cases hxu : G.Adj u x <;> by_cases hyu : G.Adj u y <;>
    by_cases hxv : G.Adj v x <;> by_cases hyv : G.Adj v y
  all_goals try exact ((G.isIndepSet_neighborSet_of_triangleFree hTF u) hxu hyu he.ne he).elim
  all_goals try exact ((G.isIndepSet_neighborSet_of_triangleFree hTF v) hxv hyv he.ne he).elim
  all_goals simp only [color, hxu, hyu, hxv, hyv, dite_true, dite_false]
  all_goals first
    | decide
    | exact hres _ _ he
    | exact fun heq => hres0 _ heq ⟨y, hyu, he⟩
    | exact fun heq => hres0 _ heq.symm ⟨x, hxu, he.symm⟩
    | exact fun heq => hres1 _ heq ⟨y, hyv, he⟩
    | exact fun heq => hres1 _ heq.symm ⟨x, hxv, he.symm⟩

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a := G.Adj
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,a x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬a x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k : ℕ, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let A := J.Adj
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m) →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∀ i<k,B u i∧B v i) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a := G.Adj
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,a x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬a x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k : ℕ, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let A := J.Adj
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m) →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∃ i<k,(¬ B u i∨¬ B v i)∧∃ x,∃ w : (J.induce {z|z≠f i}).Walk x x,
   w.IsCycle∧Odd w.length∧k≤w.length) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hmix havoid V _ G _ u v
  dsimp only
  intro ht hnV hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hweights
  by_cases hall : ∀ i < k, (∃ a, G.Adj u a ∧ G.Adj (f i).1 a) ∧ (∃ a, G.Adj v a ∧ G.Adj (f i).1 a)
  · exact hmix V G u v ht hnV hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall
      hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip (by simpa only [Nat.add_assoc] using hres)
      k hk hodd (by simpa only [Nat.add_assoc] using hsize) f hclosed hadj hinj hchord
      hmin htwo hdegrees hgap hT hall hweights
  · push Not at hall
    obtain ⟨i, hik, hfail⟩ := hall
    have hmiss : ¬ (∃ a, G.Adj u a ∧ G.Adj (f i).1 a) ∨ ¬ (∃ a, G.Adj v a ∧ G.Adj (f i).1 a) := by
      by_cases h : (∃ a, G.Adj u a ∧ G.Adj (f i).1 a)
      · exact Or.inr (fun ⟨a, ha, hf⟩ => hfail h a ha hf)
      · exact Or.inl h
    let J := G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))
    have hnot : ¬ (J.induce {x | x ≠ f i}).Colorable 2 :=
      fun hb => h4 (colorable_of_missing_side ht (f i) hmiss hb)
    obtain ⟨a,w,hw,ho⟩ := odd_cycle_of_not_two_colorable _ hnot
    have hlen : k ≤ w.length := by
      by_contra! hlt
      apply hmin w.length hlt ho
      exact ⟨fun j => (w.getVert j).1, by simp, fun j hj => w.adj_getVert_succ hj⟩
    exact havoid V G u v ht hnV hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall
      hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip (by simpa only [Nat.add_assoc] using hres)
      k hk hodd (by simpa only [Nat.add_assoc] using hsize) f hclosed hadj hinj hchord
      hmin htwo hdegrees hgap hT ⟨i,hik,hmiss,a,w,hw,ho,hlen⟩ hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
